module

public import Gases.Models

public import Gases.General

@[expose] public section
/-! Regularity of both energy levels, in the momentum variables alone.
For the square the derivative must realize an arbitrary change of
total momentum and an independently prescribed change of energy.
At interval walls the accessible momenta are chosen strictly inward. -/
noncomputable section
namespace Gases.General
open Real Set Function Surface Dynamics Micro Mechanics

variable {F : ℝ → ℝ → ℝ}

private lemma inward_nonzero (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ v, inward x v ∧ v ≠ 0 ∧ v^2 = a := by
  have h := sqrt_pos.mpr ha
  by_cases hx : x = π
  · exact ⟨-√a,⟨fun hz => (pi_pos.ne (hx.symm.trans hz).symm).elim,
      fun _ => (neg_neg_of_pos h).le⟩,(neg_neg_of_pos h).ne,by rw [neg_sq,sq_sqrt ha.le]⟩
  exact ⟨√a,⟨fun _ => h.le,fun h => (hx h).elim⟩,h.ne',sq_sqrt ha.le⟩

theorem interval_accessible (F : ℝ → ℝ → ℝ) (q : Plane)
    (hx : q.1 ∈ Icc 0 π) (hy : q.2 ∈ Icc 0 π) :
    ∃ p : Plane, (q,p) ∈ intervalShell (V F) ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  obtain ⟨u,hu,un,eu⟩ := inward_nonzero q.1 (intervalB_pos F q)
  obtain ⟨v,hv,vn,ev⟩ := inward_nonzero q.2 (intervalB_pos F q)
  refine ⟨(u,v),⟨hx,hy,hu,hv,?_⟩,un,vn⟩
  simp only [norm2,eu,ev,intervalB]
  ring

theorem square_accessible (F : ℝ → ℝ → ℝ) (Q : Plane) (q : Center × Center) :
    ∃ p : Pair, (q,p) ∈ squareShell (U F) Q := by
  let v : Plane := (√(squareB F q),0)
  have he : norm2 v = squareB F q := by
    simp [norm2,v,sq_sqrt (squareB_pos F q).le]
  refine ⟨combine Q v,total_combine _ _,?_⟩
  change (norm2 (combine Q v).1 + norm2 (combine Q v).2)/2 + U_desc (U F) q = norm2 Q/4
  rw [kinetic_combine,he,squareB]
  ring

private lemma line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p v : E) :
    HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)

private lemma directional {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → H} {p v : E} {r : H}
    (h : Differentiable ℝ f) (a : HasDerivAt (fun t : ℝ => f (p+t • v)) r 0) :
    fderiv ℝ f p v = r := by
  have b := (h _).hasFDerivAt.comp_hasDerivAt 0 (line_deriv p v)
  simp only [zero_smul,add_zero] at b
  exact b.unique a

private lemma kinetic_deriv (p v : Plane) :
    HasDerivAt (fun t : ℝ => norm2 (p+t • v)) (2 * Mechanics.dot p v) 0 := by
  have H (a b : ℝ) := (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).fun_pow 2
  simp only [norm2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  convert! (H p.1 v.1).add (H p.2 v.2) using 1
  unfold Mechanics.dot
  norm_num
  ring

lemma interval_derivative (F : ℝ → ℝ → ℝ) (q p v : Plane) :
    fderiv ℝ (fun w => energy (1/2) (intervalB F) (q,w)) p v = Mechanics.dot p v := by
  apply directional
  · change Differentiable ℝ (fun w : Plane => (1:ℝ)/2 * norm2 w - intervalB F q)
    unfold norm2
    fun_prop
  convert! (((kinetic_deriv p v).const_mul ((1:ℝ)/2)).sub_const (intervalB F q)) using 1
  ring

lemma square_derivative (F : ℝ → ℝ → ℝ) (q : Center × Center) (p v : Pair) :
    fderiv ℝ (fun w => (total w,pairEnergy (squareB F) (q,w))) p v =
      (total v, Mechanics.dot p.1 v.1 + Mechanics.dot p.2 v.2) := by
  apply directional
  · change Differentiable ℝ (fun w : Pair =>
      (w.1+w.2,(norm2 w.1+norm2 w.2)/2 - squareB F q))
    unfold norm2
    fun_prop
  have et := (line_deriv p.1 v.1).add (line_deriv p.2 v.2)
  have eh := (((kinetic_deriv p.1 v.1).add (kinetic_deriv p.2 v.2)).div_const (2:ℝ)).sub_const
    (squareB F q)
  convert! et.prodMk eh using 1
  unfold total
  congr 1
  ring

theorem interval_regular {z : Plane × Plane} (hz : z ∈ intervalShell (V F)) :
    Surjective (fderiv ℝ (fun p => energy (1/2) (intervalB F) (z.1,p)) z.2) := by
  have hn : 0 < norm2 z.2 := by
    have H := intervalB_pos F z.1
    unfold intervalB at H
    linarith [hz.2.2.2.2]
  intro y
  let c := y / norm2 z.2
  refine ⟨c • z.2,?_⟩
  rw [interval_derivative]
  calc
    _ = c * norm2 z.2 := by
      simp only [Mechanics.dot,norm2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    _ = y := div_mul_cancel₀ _ hn.ne'

theorem square_regular {Q : Plane} {z : (Center × Center) × Pair}
    (hz : z ∈ squareShell (U F) Q) :
    Surjective (fderiv ℝ (fun p => (total p,pairEnergy (squareB F) (z.1,p))) z.2) := by
  have hn : 0 < norm2 (z.2.1 - z.2.2) := by
    have H := squareB_pos F z.1
    have E := hz.2
    rw [← hz.1] at E
    have S := (momentum_energy _ _ _).mp E
    simp only [squareB,norm2,half] at S H ⊢
    linarith
  rintro ⟨u,y⟩
  let c := (y - Mechanics.dot z.2.2 u) / norm2 (z.2.1-z.2.2)
  let a := c • (z.2.1-z.2.2)
  refine ⟨(a,u-a),?_⟩
  rw [square_derivative]
  refine Prod.ext (add_sub_cancel _ _) ?_
  change Mechanics.dot z.2.1 a + Mechanics.dot z.2.2 (u-a) = y
  calc
    _ = Mechanics.dot z.2.2 u + c * norm2 (z.2.1-z.2.2) := by
      simp only [a,Mechanics.dot,norm2,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul]
      ring
    _ = y := by unfold c; rw [div_mul_cancel₀ _ hn.ne',add_sub_cancel]

theorem regular_energies (F : ℝ → ℝ → ℝ) : RegularEnergies F :=
  ⟨interval_accessible F,square_accessible F,fun _ => interval_regular,fun _ _ => square_regular⟩

end Gases.General
