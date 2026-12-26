module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Nested integer Horner polynomials. Both evaluation identities and the
coefficient sign test are proved in Lean. No compiled evaluation is trusted. -/
namespace Gases.Certificate

structure Ops (A : Type) where
  zero : A
  int : ℤ → A
  add : A → A → A
  mul : A → A → A
  check : A → Bool

variable {A : Type}

structure Sound (o : Ops A) (v : A → ℝ) : Prop where
  zero : v o.zero = 0
  int : ∀ i, v (o.int i) = i
  add : ∀ a b, v (o.add a b) = v a + v b
  mul : ∀ a b, v (o.mul a b) = v a * v b
  check : ∀ a, o.check a = true → 0 ≤ v a

def Z : Ops ℤ := ⟨0, id, Int.add, Int.mul, fun a => decide (0 ≤ a)⟩

lemma Z_sound : Sound Z (fun z => z) := by
  refine ⟨Int.cast_zero, fun _ => rfl, Int.cast_add, Int.cast_mul, ?_⟩
  intro i hi
  have ha : 0 ≤ i := of_decide_eq_true hi
  exact_mod_cast ha

def plus (o : Ops A) : List A → List A → List A
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => o.add a b :: plus o as bs

def times (o : Ops A) : List A → List A → List A
  | [], _ => []
  | a :: as, bs => plus o (bs.map (o.mul a)) (o.zero :: times o as bs)

def lift (o : Ops A) : Ops (List A) :=
  ⟨[], fun i => [o.int i], plus o, times o, fun l => l.all o.check⟩

noncomputable def horner (v : A → ℝ) (x : ℝ) : List A → ℝ
  | [] => 0
  | a :: as => v a + x * horner v x as

variable {o : Ops A} {v : A → ℝ}

lemma plus_sound (h : Sound o v) (x : ℝ) (a b : List A) :
    horner v x (plus o a b) = horner v x a + horner v x b := by
  induction a generalizing b with
  | nil => simp [plus, horner]
  | cons a as ih =>
    cases b with
    | nil => simp [plus, horner]
    | cons b bs => simp only [plus, horner, h.add, ih]; ring

lemma scale_sound (h : Sound o v) (x : ℝ) (a : A) (b : List A) :
    horner v x (b.map (o.mul a)) = v a * horner v x b := by
  induction b with
  | nil => simp [horner]
  | cons b bs ih => simp only [List.map_cons, horner, h.mul, ih]; ring

lemma times_sound (h : Sound o v) (x : ℝ) (a b : List A) :
    horner v x (times o a b) = horner v x a * horner v x b := by
  induction a with
  | nil => simp [times, horner]
  | cons a as ih =>
    simp only [times, plus_sound h, scale_sound h, horner, h.zero, ih]; ring

lemma lift_sound (h : Sound o v) {x : ℝ} (hx : 0 ≤ x) : Sound (lift o) (horner v x) := by
  refine ⟨rfl, ?_, plus_sound h x, times_sound h x, ?_⟩
  · intro i
    simp [lift, horner, h.int]
  · intro l hl
    change l.all o.check = true at hl
    induction l with
    | nil => exact le_rfl
    | cons a as ih =>
      rw [List.all_cons, Bool.and_eq_true] at hl
      exact add_nonneg (h.check a hl.1) (mul_nonneg hx (ih hl.2))

abbrev Poly := List (List (List ℤ))
def P : Ops Poly := lift (lift (lift Z))

noncomputable def ev (x y t : ℝ) : Poly → ℝ :=
  horner (horner (horner (fun z : ℤ => (z : ℝ)) x) y) t

theorem ev_sound {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    Sound P (ev x y t) := lift_sound (lift_sound (lift_sound Z_sound hx) hy) ht

def power (p : Poly) : ℕ → Poly
  | 0 => P.int 1
  | 1 => p
  | n + 2 => P.mul p (power p (n+1))

lemma power_sound {e : Poly → ℝ} (h : Sound P e) (p : Poly) (n : ℕ) :
    e (power p n) = e p ^ n := by
  induction n with
  | zero => simp [power, h.int]
  | succ n ih =>
    cases n with
    | zero => simp [power]
    | succ n => rw [power, h.mul, ih, pow_succ' _ (n + 1)]

/-- The box is given by three pairs of integral endpoints with positive
common denominators for each pair separately. -/
structure Edge where
  l : ℤ
  r : ℤ
  d : ℤ

abbrev Triple (α : Type) := α × α × α

def xs (l r : ℤ) : Poly := [[[l,r]]]
def ys (l r : ℤ) : Poly := [[[l],[r]]]
def ts (l r : ℤ) : Poly := [[[l]],[[r]]]

abbrev Degree := Triple ℕ
abbrev Box := Triple Edge

def numer (b : Box) : Triple Poly :=
  (xs b.1.l b.1.r, ys b.2.1.l b.2.1.r, ts b.2.2.l b.2.2.r)
def denom (b : Box) : Triple Poly :=
  (xs b.1.d b.1.d, ys b.2.1.d b.2.1.d, ts b.2.2.d b.2.2.d)

def homogenize (b : Box) (p : Poly) (a : Degree) : Poly :=
  let step := fun (q : Poly) (n : ℕ) (d : Poly) => if n == 0 then q else P.mul q (power d n)
  step (step (step p a.1 (denom b).1) a.2.1 (denom b).2.1) a.2.2 (denom b).2.2

inductive Expr
  | X | Y | T
  | c (z : ℤ)
  | plus (p q : Expr)
  | times (p q : Expr)
  | pow (p : Expr) (n : ℕ)

namespace Expr
instance : Add Expr := ⟨plus⟩
instance : Mul Expr := ⟨times⟩
instance : Neg Expr := ⟨fun p => times (c (-1)) p⟩
instance : Sub Expr := ⟨fun p q => plus p (-q)⟩
instance : Pow Expr ℕ := ⟨pow⟩
instance (n : ℕ) : OfNat Expr n := ⟨c n⟩

noncomputable def value (x y t : ℝ) : Expr → ℝ
  | X => x
  | Y => y
  | T => t
  | c z => z
  | plus p q => value x y t p + value x y t q
  | times p q => value x y t p * value x y t q
  | pow p n => value x y t p ^ n

def deg : Expr → Degree
  | X => (1,0,0)
  | Y => (0,1,0)
  | T => (0,0,1)
  | c _ => (0,0,0)
  | plus p q => (max p.deg.1 q.deg.1, max p.deg.2.1 q.deg.2.1, max p.deg.2.2 q.deg.2.2)
  | times p q => (p.deg.1+q.deg.1, p.deg.2.1+q.deg.2.1, p.deg.2.2+q.deg.2.2)
  | pow p n => (p.deg.1*n, p.deg.2.1*n, p.deg.2.2*n)

def adjust (a b : Degree) : Degree := (b.1-a.1, b.2.1-a.2.1, b.2.2-a.2.2)

def compile (b : Box) : Expr → Poly
  | X => (numer b).1
  | Y => (numer b).2.1
  | T => (numer b).2.2
  | c z => P.int z
  | plus p q => P.add (homogenize b (compile b p) (adjust p.deg q.deg))
                       (homogenize b (compile b q) (adjust q.deg p.deg))
  | times p q => P.mul (compile b p) (compile b q)
  | pow p n => power (compile b p) n

def verify (b : Box) (p : Expr) : Bool := P.check (compile b p)

end Expr
end Gases.Certificate
