module

public import Gases.AnalyticOutside
public import Gases.Exterior

@[expose] public section
/-! A continuous periodic marker for the region where we apply the
cone criterion, and its topology on all compact covers. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface
open scoped Interval
variable {e t : ℝ} {P : Scalar}

def marker (e : ℝ) (p : State) : ℝ :=
  min (-(cos p.1.1*cos p.1.2)) (1 + width e - 4*radius e p.1.1 p.1.2)

lemma marker_cont (e : ℝ) : Continuous (marker e) :=
  (product_cont.comp continuous_fst).neg.min
    (continuous_const.sub (continuous_const.mul ((radius_cont e).comp continuous_fst)))

lemma marker_deck (e : ℝ) : Deck (marker e) := by
  constructor <;> intro p <;> simp [marker,Surface.px,Surface.py,radius,localCoord]

lemma marker_neg (d : Data P t e) (p : State) : marker e p < 0 ↔ outside e p.1 := by
  rw [marker,min_lt_iff,neg_lt_zero,sub_neg,outside_iff d]
  constructor
  · rintro (ha|hb) ⟨hl,hr⟩
    · exact ha.not_ge hl.le
    exact hb.not_ge hr
  intro h
  rcases lt_or_ge (1+width e) (4 * radius e p.1.1 p.1.2) with H|H
  · exact Or.inr H
  have hw : width e ≤ 1/2 := min_le_left _ _
  have hn := product_ne d (show radius e p.1.1 p.1.2 ≤ 4 by linarith)
  exact Or.inl ((le_of_not_gt (fun hl => h ⟨hl,H⟩)).lt_of_ne hn.symm)

def exteriorSet (e : ℝ) (N : ℕ) : Set (Bundle N) := proj N '' {p | outside e p.1}

lemma exterior_preimage (d : Data P t e) (N : ℕ) (p : State) :
    proj N p ∈ exteriorSet e N ↔ outside e p.1 := by
  constructor
  · rintro ⟨q,hq,eq⟩
    rw [← marker_neg d,← (marker_deck e).compatible eq,marker_neg d]
    exact hq
  exact fun hp => ⟨p,hp,rfl⟩

lemma exterior_open (d : Data P t e) (N : ℕ) : IsOpen (exteriorSet e N) :=
  proj_open N _ ((outside_open d).preimage continuous_fst)

private lemma far_line (d : Data P t e) (x y θ : ℝ) (h : cos x = 0 ∨ cos y = 0) :
    ((x,y),θ) ∈ {p : State | outside e p.1} := by
  rcases h with hx|hy <;> simp [outside_iff d, *]

private lemma cross_grid (d : Data P t e) (x y θ : ℝ) (h : cos x = 0) :
    JoinedIn {p : State | outside e p.1} ((x,y),θ) ((π/2,π/2),0) := by
  have a := join_range (a := y) (b := π/2) (f := fun z => ((x,z),θ)) (by fun_prop)
    (fun z _ => far_line d x z θ (Or.inl h))
  have b := join_range (a := x) (b := π/2) (f := fun z => ((z,π/2),θ)) (by fun_prop)
    (fun z _ => far_line d z _ θ (Or.inr cos_pi_div_two))
  have c := join_range (a := θ) (b := 0) (f := fun z => ((π/2,π/2),z)) (by fun_prop)
    (fun z _ => far_line d _ _ z (Or.inr cos_pi_div_two))
  exact a.trans (b.trans c)

private lemma move_out (d : Data P t e) (x y θ : ℝ) (h : outside e (x,y)) :
    JoinedIn {p : State | outside e p.1} ((x,y),θ) ((π/2,π/2),0) := by
  by_cases hx : cos x = 0
  · exact cross_grid d x y θ hx
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos x (-(π/2))
  rw [show -(π/2)+π = π/2 by ring,zsmul_eq_mul] at hn
  let a := x-n*π
  have eq : a+n*π = x := sub_add_cancel _ _
  obtain ⟨b,hb,hb'⟩ := move_choice hn
  have g := cross_grid d (b+n*π) y θ (by rw [cos_add_int_mul_pi,hb,mul_zero])
  refine JoinedIn.trans ?_ g
  have ini : ((a+n*π,y),θ) = ((x,y),θ) := by rw [eq]
  rw [← ini]
  apply join_range (f := fun z => ((z+n*π,y),θ)) (by fun_prop)
  intro z hz
  obtain ⟨hz',lt⟩ := hb' z hz
  change outside e (z+n*π,y)
  rw [outside_iff d]
  rintro ⟨h₁,h₂⟩
  change cos (z+n*π) * cos y < 0 at h₁
  have old : cos x * cos y < 0 := by
    have hc : 0 < cos a := (cos_nonneg_of_mem_Icc (Ico_subset_Icc_self hn)).lt_of_ne (by
      intro e
      apply hx
      rw [← eq,cos_add_int_mul_pi,← e,mul_zero])
    rw [cos_add_int_mul_pi,mul_right_comm] at h₁
    rw [← eq,cos_add_int_mul_pi,mul_right_comm]
    exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left h₁ (cos_nonneg_of_mem_Icc hz')) hc
  have rad : radius e x y ≤ radius e (z+n*π) y := by
    unfold radius r2
    rw [← eq,coord_sq n e (Ico_subset_Icc_self hn),coord_sq n e hz']
    exact add_le_add_left (div_le_div_of_nonneg_right lt (sq_nonneg _)) _
  exact (outside_iff d _).mp h ⟨old,
    (mul_le_mul_of_nonneg_left rad (show (0:ℝ) ≤ 4 by norm_num)).trans h₂⟩

theorem lifted_path (d : Data P t e) : IsPathConnected {p : State | outside e p.1} := by
  refine ⟨((π/2,π/2),0),far_line d _ _ _ (Or.inl cos_pi_div_two),?_⟩
  rintro ⟨⟨x,y⟩,θ⟩ h
  exact (move_out d x y θ h).symm

theorem exterior_path (d : Data P t e) (N : ℕ) :
    IsPathConnected (exteriorSet e N) :=
  (lifted_path d).image (proj_cont N)

end Gases.Approx.Grid
