module

public import Gases.NullImage
public import Gases.DropsNull

@[expose] public section
/-! Two uses of the same Lipschitz comparison. A null subset of a
transversal curve projects to a volume-null set. A volume-null set
hits typical sheets in sets whose three plane projections are null. -/
noncomputable section
namespace Gases.AC
open MeasureTheory Set Real Topology Filter Surface Pole
open scoped ENNReal NNReal

def Controlled (R : State → State → Prop) (K : ℝ) :=
  ∀ x y, R x y → ∀ u v, R u v →
    ‖x-u‖ ≤ K * max ‖x.1-u.1‖ ‖y-v‖

variable {R : State → State → Prop} {K : ℝ}

lemma curve_null (hk : 1 ≤ K) (h : Controlled R K)
    {D : Set ℝ} (hd : volume D = 0) {γ : ℝ → State} {L : ℝ}
    (hl : 1 ≤ L) (lip : ∀ s ∈ D, ∀ t ∈ D, ‖γ s-γ t‖ ≤ L*|s-t|) :
    ∀ᵐ x ∂spaceVol, ∀ t ∈ D, ¬ R x (γ t) := by
  let C := {z : State × ℝ | z.2 ∈ D ∧ R z.1 (γ z.2)}
  let f (z : State × ℝ) : State := (z.1.1,z.2)
  have hn : spaceVol (f '' C) = 0 := by
    apply measure_mono_null (t := (univ : Set Point) ×ˢ D)
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨trivial,hz.1⟩
    rw [spaceVol,Measure.prod_prod,hd,mul_zero]
  have kp := zero_lt_one.trans_le hk
  have lp := zero_lt_one.trans_le hl
  have H := relation_null spaceVol C f Prod.fst (mul_pos kp lp) hn (by
    rintro ⟨x,s⟩ ⟨hs,hx⟩ ⟨u,t⟩ ⟨ht,hu⟩
    change ‖x-u‖ ≤ K*L*‖((x.1,s):State) - (u.1,t)‖
    rw [mul_assoc,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    refine (h x _ hx u _ hu).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) kp.le)
    · exact (le_max_left _ _).trans (le_mul_of_one_le_left
        (le_trans (norm_nonneg _) (le_max_left _ _)) hl)
    · exact (lip s hs t ht).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) lp.le))
  filter_upwards [(Hopf.null_iff_out.mp H)] with x hx t ht hr
  exact hx ⟨(x,t),⟨ht,hr⟩,rfl⟩

lemma projection_null (hk : 1 ≤ K) (h : Controlled R K)
    {D : Set State} (hd : spaceVol D = 0)
    (ρ : State → Point) (hp : ∀ y v, ‖ρ y-ρ v‖ ≤ ‖y-v‖) :
    ∀ᵐ x ∂spaceVol, planeVol (ρ '' {y | y ∈ D ∧ R x y}) = 0 := by
  let C := {z : State × State | z.2 ∈ D ∧ R z.1 z.2}
  let f (z : State × State) := (z.2,z.1.1)
  let g (z : State × State) := (z.1,ρ z.2)
  have hn : slabVol (f '' C) = 0 := by
    apply measure_mono_null (t := D ×ˢ (univ : Set Point))
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨hz.1,trivial⟩
    rw [slabVol,Measure.prod_prod,hd,zero_mul]
  have kp := zero_lt_one.trans_le hk
  haveI : slabVol.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure spaceVol planeVol
  have H := relation_null slabVol C f g kp hn (by
    rintro ⟨x,y⟩ ⟨_,hx⟩ ⟨u,v⟩ ⟨_,hu⟩
    change ‖(x,ρ y) - (u,ρ v)‖ ≤ K*‖(y,x.1) - (v,u.1)‖
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
    exact max_le (by simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_comm] using! h x y hx u v hu)
      (by simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_comm] using!
        (hp y v).trans ((le_max_left ‖y-v‖ ‖x.1-u.1‖).trans
          (le_mul_of_one_le_left ((norm_nonneg _).trans (le_max_left _ _)) hk))))
  filter_upwards [Measure.ae_ae_of_ae_prod (Hopf.null_iff_out.mp H)] with x hx
  rw [Hopf.null_iff_out]
  filter_upwards [hx] with y hy
  rintro ⟨v,hv,rfl⟩
  exact hy ⟨(x,v),hv,rfl⟩

lemma sheets_null (hk : 1 ≤ K) (h : Controlled R K)
    {D : Set State} (hd : spaceVol D = 0) :
    ∀ᵐ x ∂spaceVol, DropsNull {y | y ∈ D ∧ R x y} := by
  have h1 (y v : State) : ‖y.1-v.1‖ ≤ ‖y-v‖ := le_max_left _ _
  have h2 (y v : State) : ‖(y.1.1,y.2)-(v.1.1,v.2)‖ ≤ ‖y-v‖ :=
    max_le_max (le_max_left _ _) le_rfl
  have h3 (y v : State) : ‖(y.1.2,y.2)-(v.1.2,v.2)‖ ≤ ‖y-v‖ :=
    max_le_max (le_max_right _ _) le_rfl
  exact (projection_null hk h hd _ h1).and
    ((projection_null hk h hd (fun y => (y.1.1,y.2)) h2).and
      (projection_null hk h hd (fun y => (y.1.2,y.2)) h3))

end Gases.AC
