module

public import Gases.Arithmetic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section
/-! A verified positivity test on closed rational boxes via the fractional
linear parametrization (l + r x)/(d + d x), 0 ≤ x. The upper faces follow
by continuity. The coefficient list is the homogeneous Bernstein expansion,
with binomial weights absorbed into the entries. -/
noncomputable section
namespace Gases.Certificate
open Set Expr

def weight (e : Poly → ℝ) (b : Box) (a : Degree) : ℝ :=
  e (denom b).1 ^ a.1 * e (denom b).2.1 ^ a.2.1 * e (denom b).2.2 ^ a.2.2

lemma homogenize_sound {e : Poly → ℝ} (h : Sound P e) (b : Box) (p : Poly) (a : Degree) :
    e (homogenize b p a) = e p * weight e b a := by
  have step (q : Poly) (n : ℕ) (d : Poly) :
      e (if n == 0 then q else P.mul q (power d n)) = e q * (e d)^n := by
    by_cases hn : n = 0
    · simp [hn]
    simp [hn, h.mul, power_sound h]
  simp only [homogenize, step, weight, mul_assoc]

lemma weight_adjust (e : Poly → ℝ) (b : Box) (p q : Expr) :
    weight e b p.deg * weight e b (adjust p.deg q.deg) = weight e b (Expr.plus p q).deg := by
  have hs (x : ℝ) (i j : ℕ) : x ^ (max i j) = x ^ i * x ^ (j - i) := by
    rw [← pow_add]; congr 1; omega
  simp only [weight, adjust, deg, hs]; ring

lemma compile_sound {e : Poly → ℝ} (h : Sound P e) (b : Box)
    (h₁ : 0 < e (denom b).1) (h₂ : 0 < e (denom b).2.1) (h₃ : 0 < e (denom b).2.2) (p : Expr) :
    e (compile b p) = value (e (numer b).1 / e (denom b).1)
      (e (numer b).2.1 / e (denom b).2.1) (e (numer b).2.2 / e (denom b).2.2) p * weight e b p.deg := by
  induction p with
  | X => simp [compile, value, weight, deg, h₁.ne']
  | Y => simp [compile, value, weight, deg, h₂.ne']
  | T => simp [compile, value, weight, deg, h₃.ne']
  | c z => simp [compile, h.int, value, weight, deg]
  | plus p q ip iq =>
    rw [compile, h.add, homogenize_sound h, homogenize_sound h, ip, iq,
      mul_assoc, weight_adjust, mul_assoc, weight_adjust, value, add_mul]
    simp only [weight, deg, max_comm]
  | times p q ip iq =>
    rw [compile, h.mul, ip, iq, value]
    simp only [weight, deg, pow_add]; ring
  | pow p n ip =>
    rw [compile, power_sound h, ip, value]
    simp only [weight, deg, pow_mul, mul_pow]

def Edge.good (a : Edge) : Prop := 0 < a.d ∧ a.l < a.r
def Edge.lo (a : Edge) := (a.l : ℝ) / a.d
def Edge.hi (a : Edge) := (a.r : ℝ) / a.d
def Edge.val (a : Edge) (x : ℝ) := ((a.l : ℝ) + x * a.r) / (a.d + x * a.d)

lemma Edge.lt {a : Edge} (g : a.good) : a.lo < a.hi := by
  have hd : (0 : ℝ) < a.d := by exact_mod_cast g.1
  exact (div_lt_div_iff_of_pos_right hd).mpr (by exact_mod_cast g.2)

lemma Edge.exists_val {a : Edge} (g : a.good) {z : ℝ} (hz : z ∈ Ioo a.lo a.hi) :
    ∃ x : ℝ, 0 ≤ x ∧ a.val x = z := by
  have hd : (0 : ℝ) < a.d := by exact_mod_cast g.1
  have hl := (div_lt_iff₀ hd).mp hz.1
  have hr := (lt_div_iff₀ hd).mp hz.2
  let x := (z*a.d - a.l) / (a.r - z*a.d)
  have hx : 0 < x := div_pos (sub_pos.mpr hl) (sub_pos.mpr hr)
  have he : x * (a.r - z*a.d) = z*a.d - a.l := div_mul_cancel₀ _ (sub_ne_zero.mpr hr.ne')
  exact ⟨x, hx.le, (div_eq_iff (by positivity : (a.d:ℝ) + x*a.d ≠ 0)).mpr (by linarith)⟩

lemma verify_sound {b : Box} (g₁ : b.1.good) (g₂ : b.2.1.good) (g₃ : b.2.2.good)
    {p : Expr} (cert : p.verify b = true) {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 ≤ value (b.1.val x) (b.2.1.val y) (b.2.2.val t) p := by
  have h := ev_sound hx hy ht
  have hp := h.check (compile b p) cert
  have hd₁ : (0:ℝ) < b.1.d := by exact_mod_cast g₁.1
  have hd₂ : (0:ℝ) < b.2.1.d := by exact_mod_cast g₂.1
  have hd₃ : (0:ℝ) < b.2.2.d := by exact_mod_cast g₃.1
  have h₁ : 0 < ev x y t (denom b).1 := by simp [denom, xs, ev, horner]; positivity
  have h₂ : 0 < ev x y t (denom b).2.1 := by simp [denom, ys, ev, horner]; positivity
  have h₃ : 0 < ev x y t (denom b).2.2 := by simp [denom, ts, ev, horner]; positivity
  rw [compile_sound h b h₁ h₂ h₃] at hp
  have hw : 0 < weight (ev x y t) b p.deg := by unfold weight; positivity
  have H := nonneg_of_mul_nonneg_left hp hw
  simpa [numer, denom, xs, ys, ts, ev, horner, Edge.val] using! H

lemma value_cont (p : Expr) : Continuous (fun z : Triple ℝ => value z.1 z.2.1 z.2.2 p) := by
  induction p with
  | X | Y | T | c => simp only [value]; fun_prop
  | plus _ _ h h' => exact h.add h'
  | times _ _ h h' => exact h.mul h'
  | pow _ n h => exact h.pow n

theorem on_box {i j k : Edge} (hi : i.good) (hj : j.good) (hk : k.good)
    {p : Expr} (h : p.verify (i,j,k) = true) {u v t : ℝ}
    (hu : u ∈ Icc i.lo i.hi) (hv : v ∈ Icc j.lo j.hi) (ht : t ∈ Icc k.lo k.hi) :
    0 ≤ value u v t p := by
  have hm : (u,v,t) ∈ closure (Ioo i.lo i.hi ×ˢ Ioo j.lo j.hi ×ˢ Ioo k.lo k.hi) := by
    rw [closure_prod_eq, closure_prod_eq, closure_Ioo (Edge.lt hi).ne,
      closure_Ioo (Edge.lt hj).ne, closure_Ioo (Edge.lt hk).ne]
    exact ⟨hu,hv,ht⟩
  refine closure_minimal ?_ (isClosed_le (continuous_const (y := (0:ℝ))) (value_cont p)) hm
  rintro ⟨a,b,c⟩ ⟨ha,hb,hc⟩
  obtain ⟨x,hx,rfl⟩ := Edge.exists_val hi (z := a) ha
  obtain ⟨y,hy,rfl⟩ := Edge.exists_val hj (z := b) hb
  obtain ⟨w,hw,rfl⟩ := Edge.exists_val hk (z := c) hc
  exact verify_sound (b := (i,j,k)) hi hj hk h hx hy hw

end Gases.Certificate
