module

public import Gases.AdaptCovers
public import Gases.AdaptTaylor

@[expose] public section
/-! Compact blocks of marked holonomy control, and transfer through
the covering map. -/
noncomputable section
namespace Gases.Adaptive
open MeasureTheory Set Real Topology Filter Surface Pole ODE Metric AC
open Returns (width width_pos)
open scoped ENNReal NNReal

variable [Mask] {Φ : ℝ → State → State} {F : ℝ → ℝ → ℝ} {σ ε B k : ℝ}
  {p v w x y : State} {N : ℕ}

lemma step_smooth (g : Geo F Φ) (dir : σ^2 = 1) (n : ℕ) :
    ContDiff ℝ 1 ((Φ σ)^[n]) := by
  obtain ⟨L,hL,h⟩ := geodesic_unit_bounds g
  have H := (h σ (signed_unit_abs dir).le).2.2
  have hf : ContDiff ℝ 1 (Φ σ) := contDiff_one_iff_fderiv.mpr
    ⟨g.flow.diff _,(LipschitzWith.of_dist_le_mul (K := ⟨L,hL.le⟩)
       (fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact H x y)).continuous⟩
  induction n with
  | zero => exact contDiff_id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp hf

abbrev Record := State × (ℕ → ℝ)

def Chi (T : State → State) (F : ℝ → ℝ → ℝ) (B ε : ℝ) : State → Record → Prop := fun (x : State) (z : Record) =>
    z.2 0 = 1 ∧
    (∀ n j : ℕ, j ≤ n → z.2 j ≤ B * exp (ε*j) * z.2 n) ∧
    (∀ j : ℕ, z.2 j / B ≤ z.2 (j+1)) ∧
    (∀ n j : ℕ, j ≤ n → ‖fderiv ℝ (T^[n-j]) (T^[j] z.1)‖ * z.2 j ≤ B * exp (ε*j) * z.2 n) ∧
    (∀ (n : ℕ) (s : ℝ), z.2 n * ‖x-z.1‖ / B ≤
      ‖fderiv ℝ (T^[n]) z.1 (x-z.1) + s • vector F unitRate (T^[n] z.1)‖)

set_option maxHeartbeats 450000 in
lemma chi_closed (g : Geo F Φ) (dir : σ^2 = 1)
    (B ε : ℝ) (x : State) : IsClosed {z : Record | Chi (Φ σ) F B ε x z} := by
  let T := Φ σ
  have ht (n : ℕ) : Continuous (T^[n]) := (step_smooth g dir n).continuous
  have hd (n : ℕ) : Continuous (fderiv ℝ (T^[n])) :=
    (step_smooth g dir n).continuous_fderiv one_ne_zero
  have ha (n : ℕ) : Continuous (fun z : Record => z.2 n) := (continuous_apply n).comp continuous_snd
  simp only [Chi,setOf_and,setOf_forall]
  refine (isClosed_eq (ha _) continuous_const).inter
    ((isClosed_iInter fun n => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (ha _) (continuous_const.mul (ha _))).inter
    ((isClosed_iInter fun j => isClosed_le ((ha j).div_const _) (ha _)).inter
    ((isClosed_iInter fun n => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (((hd _).comp ((ht _).comp continuous_fst)).norm.mul (ha _))
        (continuous_const.mul (ha _))).inter ?_)))
  refine isClosed_iInter fun n => isClosed_iInter fun s => isClosed_le
    (((ha _).mul (continuous_const.sub continuous_fst).norm).div_const _) ?_
  exact ((((hd n).comp (continuous_fst (Y := ℕ → ℝ))).clm_apply ((continuous_const (y := x)).sub continuous_fst)).add
    ((continuous_const (y := s)).smul (g.field_smooth.continuous.comp ((ht n).comp continuous_fst)))).norm

set_option maxHeartbeats 600000 in
lemma control_closed (g : Geo F Φ) (dir : σ^2 = 1)
    (hb : 1 ≤ B) (ε : ℝ) :
    IsClosed {z : Record | (∀ n, B⁻¹ ≤ z.2 n) ∧ ∀ x : State,
      ‖x-z.1‖ ≤ B * ‖x.1-z.1.1‖ ∨ ShiftControl B ε F (Φ σ) z.1 x z.2} := by
  let T := Φ σ
  have pos := zero_lt_one.trans_le hb
  have ha (n : ℕ) : Continuous (fun z : Record => z.2 n) := (continuous_apply n).comp continuous_snd
  let C := Chi T F B ε
  have hc := chi_closed g dir B ε
  have eq : {z : Record | (∀ n, B⁻¹ ≤ z.2 n) ∧ ∀ x : State,
      ‖x-z.1‖ ≤ B * ‖x.1-z.1.1‖ ∨ ShiftControl B ε F T z.1 x z.2} =
      {z : Record | ∀ n, B⁻¹ ≤ z.2 n} ∩ ⋂ x : State,
        ({z : Record | ‖x-z.1‖ ≤ B * ‖x.1-z.1.1‖} ∪ {z | C x z}) := by
    ext z
    simp only [mem_setOf_eq,mem_inter_iff,mem_iInter,mem_union]
    apply and_congr_right
    intro low
    have H (j) := (inv_pos.mpr pos).trans_le (low j)
    apply forall_congr'
    intro x
    apply or_congr_right
    constructor
    · intro a
      exact ⟨a.start,a.scale,a.step,fun n j jn => (le_div_iff₀ (H j)).mp (a.growth n j jn),a.transverse⟩
    · rintro ⟨a,b,c,d,e⟩
      exact ⟨H,a,b,c,fun n j jn => (le_div_iff₀ (H j)).mpr (d n j jn),e⟩
  have low : IsClosed {z : Record | ∀ n, B⁻¹ ≤ z.2 n} := by
    rw [setOf_forall]
    exact isClosed_iInter fun n => isClosed_le continuous_const (ha n)
  have cond (x : State) : IsClosed {z : Record | ‖x-z.1‖ ≤ B * ‖x.1-z.1.1‖} :=
    isClosed_le (continuous_const.sub continuous_fst).norm
      (continuous_const.mul (continuous_const.sub continuous_fst.fst).norm)
  exact (congrArg IsClosed eq).mpr (low.inter
    (isClosed_iInter fun x => (cond x).union (hc x)))

theorem compact_ready (g : Geo F Φ) (dir : σ^2 = 1)
    (hb : 1 ≤ B) (ε : ℝ) {D : Set State} (hd : IsCompact D) :
    IsCompact (D ∩ {x | Ready F Φ σ ε B x}) := by
  have h (n : ℕ) := hd.exists_bound_of_continuousOn
    ((step_smooth g dir n).continuous_fderiv one_ne_zero).continuousOn
  choose L hl using h
  let A := fun n => Icc B⁻¹ (L n * B)
  have hA : IsCompact (univ.pi A) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have k := ((hd.prod hA).inter_right (control_closed g dir hb ε)).image continuous_fst
  convert! k using 1
  ext x
  constructor
  · rintro ⟨hx,a,lo,good⟩
    refine ⟨(x,a),⟨⟨hx,?_⟩,lo,good⟩,rfl⟩
    intro n _
    have H := (good (x+(0,1))).resolve_left (by simp [Prod.norm_def])
    have X := H.transverse n 0
    simp only [add_sub_cancel_left,zero_smul,add_zero] at X
    have one : ‖((0,1) : State)‖ = 1 := by simp [Prod.norm_def]
    rw [one,mul_one] at X
    have M := (fderiv ℝ ((Φ σ)^[n]) x).le_of_opNorm_le (hl n x hx) ((0,1) : State)
    rw [one,mul_one] at M
    exact ⟨lo n,(div_le_iff₀ (zero_lt_one.trans_le hb)).mp (X.trans M)⟩
  · rintro ⟨⟨x,a⟩,⟨⟨hx,_⟩,lo,good⟩,rfl⟩
    exact ⟨hx,a,lo,good⟩

local instance adaptCirc : Fact (0 < 2*π) := ⟨by positivity⟩

lemma every_iterate [Fact (0 < side N)] (g : Geo F Φ)
    (hk : 0 < k) (σ : ℝ) {A : State → Prop} (h : ∀ᵐ p ∂spaceVol, A p) :
    ∀ᵐ x ∂geoVolume F k N, ∀ n : ℕ, ∀ p : State,
      proj N p = descend N Φ (σ*n) x → A p :=
  ae_all_iff.mpr fun n => (g.preserves N k hk (σ*n)).quasiMeasurePreserving.ae (all_lifts h)

lemma translated (g : Geo F Φ) {w : State} (hw : proj N w = 0)
    (s : ℝ) (x : State) : Φ s (x+w) = Φ s x + w :=
  g.flow.period (v := w) (fun y => g.periods.compatible (by rw [proj_add N,hw,add_zero])) s x

end Gases.Adaptive
