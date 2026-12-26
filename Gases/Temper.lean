module

public import Gases.Pulse

@[expose] public section
/-! From sublinear gaps to bounds between arbitrary times. Constants
are independent of both endpoints and of the Jacobi field. -/
noncomputable section
namespace Gases.BG
open Set Real

variable {k J D L E : ℝ → ℝ} {S : ℕ → Prop} {h c C : ℝ}

lemma sqNorm_pos (J D : ℝ → ℝ) (s : ℝ) : 0 ≤ sqNorm J D s := by
  unfold sqNorm
  positivity

lemma sum_field (eq : ∀ s, Field k J D s) (eq' : ∀ s, Field k L E s) :
    ∀ s, Field k (J+L) (D+E) s := by
  intro s
  refine ⟨(eq s).1.add (eq' s).1,?_⟩
  convert! (eq s).2.add (eq' s).2 using 1
  simp only [Pi.add_apply]
  ring

lemma before {a b : ℝ} (ab : a ≤ b) (eq : ∀ s, Field k J D s) (bd : ∀ s, |1-k s| ≤ C) :
    sqNorm J D a ≤ exp (C*(b-a)) * sqNorm J D b := by
  have H := (stretch ab eq bd).1
  rwa [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at H

/-- A common estimate with `r = c` in the stable case and `r = 0`
in the complementary case. -/
lemma bridge_times {A B : ℝ} (ha : 0 < A) {m n j l : ℕ} (jm : j ≤ m) (ln : l ≤ n)
    (bd : ∀ s, |1-k s| ≤ C) (eq : ∀ s, Field k J D s) (eq' : ∀ s, Field k L E s)
    (hjl : sqNorm J D l ≤ A * exp B * sqNorm L E j) :
    sqNorm J D n ≤ A * exp (C*((n:ℝ)-l) + B + C*((m:ℝ)-j)) * sqNorm L E m := by
  have x := (stretch (a := (l:ℝ)) (b := n) (by exact_mod_cast ln) eq bd).2
  have y := before (a := (j:ℝ)) (b := m) (by exact_mod_cast jm) eq' bd
  apply x.trans
  rw [exp_add,exp_add]
  calc
    _ ≤ exp (C*((n:ℝ)-l)) * (A * exp B * (exp (C*((m:ℝ)-j)) * sqNorm L E m)) :=
      mul_le_mul_of_nonneg_left (hjl.trans (mul_le_mul_of_nonneg_left y (by positivity)))
        (exp_pos _).le
    _ = _ := by ring

lemma select_times (d : Returns.DenseReturns S) (hc : 0 < c) (hC : 0 < C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m n : ℕ, m ≤ n → ∃ j l : ℕ, S j ∧ S l ∧
      j ≤ m ∧ l ≤ n ∧ j ≤ l ∧
      C*((n:ℝ)-l) - c*((l:ℝ)-j) + C*((m:ℝ)-j) ≤
        B + 2*(c/12*m - 3*(c/12)*((n:ℝ)-m)) ∧
      C*((m:ℝ)-j) + C*((n:ℝ)-l) ≤ B + 2*(c/12*n) := by
  let ε := (c/12) / (C+c)
  have he : 0 < ε := by unfold ε; positivity
  have hh : (C+c)*ε = c/12 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨D,hD,H⟩ := d ε he
  refine ⟨2*(C+c)*D,by positivity,?_⟩
  intro m n mn
  obtain ⟨j,sj,jm,aj⟩ := H m
  obtain ⟨l,sl,ln,al⟩ := H n
  let u := max j l
  have su : S u := by rcases max_choice j l with a|a <;> simpa only [u,a]
  have un := max_le (jm.trans mn) ln
  have lu : (l:ℝ) ≤ u := by exact_mod_cast le_max_right j l
  have mj : 0 ≤ (m:ℝ)-j := by exact_mod_cast sub_nonneg.mpr (show (j:ℝ) ≤ m by exact_mod_cast jm)
  have nu : 0 ≤ (n:ℝ)-u := sub_nonneg.mpr (by exact_mod_cast un)
  have nm : 0 ≤ (n:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast mn)
  have M (x y : ℝ) (z : x ≤ D + ε*y) : (C+c)*x ≤ (C+c)*D + c/12*y := by
    rw [← hh,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left z (by positivity)
  have Y := M _ _ aj
  have Z := M ((n:ℝ)-u) n (by linarith)
  refine ⟨j,u,sj,su,jm,un,le_max_left _ _,?_,?_⟩
  · linarith [mul_nonneg hc.le mj,mul_nonneg hc.le nm]
  · linarith [mul_nonneg hc.le mj,mul_nonneg hc.le nu,mul_nonneg hc.le nm]

/-- Linear hyperbolicity in the two scalar components. -/
def Estimates (k : ℝ → ℝ) (η K : ℝ) :=
  ∀ (J D L E : ℝ → ℝ), (∀ s, Field k J D s) → (∀ s, Field k L E s) →
    Below k J D → Above k L E → Ordered k J D → Ordered k L E →
      (∀ n m : ℕ, m ≤ n → sqNorm J D n ≤ K * exp (2*(η*m - 3*η*((n:ℝ)-m))) *
        sqNorm (J+L) (D+E) m) ∧
      (∀ n m : ℕ, n ≤ m → sqNorm L E n ≤ K * exp (2*(η*m)) * sqNorm (J+L) (D+E) m)

lemma enlarge {v w A B x y : ℝ} (hw : 0 ≤ w) (ha : 0 < A) (ab : A ≤ B) (xy : x ≤ y)
    (e : v ≤ A * exp x * w) : v ≤ B * exp y * w :=
  e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul ab (exp_le_exp.mpr xy) (exp_pos _).le (ha.le.trans ab)) hw)

theorem Regular.estimates (r : Regular k h c S) (hC : 0 < C) (bd : ∀ s, |1-k s| ≤ C) :
    ∃ K : ℝ, 0 < K ∧ Estimates k (c/12) K := by
  obtain ⟨B,hB,H⟩ := select_times r.dense r.rate hC
  let A := exp (2*c) / cost C h
  let R := 1 + 1 / cost C h
  have hc := cost_pos C r.pos
  have hs := splitCost_pos C r.pos
  have ha : 0 < A := by unfold A; positivity
  have hr : 0 < R := by unfold R; positivity
  let M := (A+R)*splitCost C h
  refine ⟨M*exp B,by unfold M; positivity,?_⟩
  intro J D L E eq eq' neg pos mon mon'
  have sum := sum_field eq eq'
  constructor
  · intro n m mn
    obtain ⟨j,l,sj,sl,jm,ln,jl,rate,_⟩ := H m n mn
    have step : sqNorm J D l ≤ (A * splitCost C h) * exp (-(c*((l:ℝ)-j))) *
        sqNorm (J+L) (D+E) j := by
      have hh := (le_add_of_nonneg_right (sqNorm_pos L E j) : sqNorm J D j ≤ _).trans
        (r.split bd eq neg pos sj)
      apply (r.forward bd eq neg mon sj sl jl).trans
      rw [show A*splitCost C h*exp (-(c*((l:ℝ)-j)))*sqNorm (J+L) (D+E) j =
          A*exp (-(c*((l:ℝ)-j)))*(splitCost C h * sqNorm (J+L) (D+E) j) by ring]
      exact mul_le_mul_of_nonneg_left hh (mul_pos ha (exp_pos _)).le
    rw [mul_assoc M,← exp_add]
    exact enlarge (sqNorm_pos _ _ _) (mul_pos ha hs)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr.le) hs.le)
      (by rw [← sub_eq_add_neg]; exact rate)
      (bridge_times (mul_pos ha hs) jm ln bd eq sum step)
  · intro n m nm
    obtain ⟨l,j,sl,sj,ln,jm,lj,_,rate⟩ := H n m nm
    have step : sqNorm L E l ≤ (R * splitCost C h) * exp 0 * sqNorm (J+L) (D+E) j := by
      have hh := (le_add_of_nonneg_left (sqNorm_pos J D j) : sqNorm L E j ≤ _).trans
        (r.split bd eq neg pos sj)
      rw [exp_zero,mul_one,mul_assoc]
      exact (r.backward bd eq' pos mon' sj sl lj).trans (mul_le_mul_of_nonneg_left hh hr.le)
    rw [mul_assoc M,← exp_add]
    exact enlarge (sqNorm_pos _ _ _) (mul_pos hr hs)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) hs.le)
      (by rw [add_zero]; exact rate)
      (bridge_times (mul_pos hr hs) jm ln bd eq' sum step)

end Gases.BG
