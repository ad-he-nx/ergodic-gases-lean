module

public import Gases.Models

public import Gases.New.RingModes
public import Gases.Transfer
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section
/-! The physical quotient and the obstruction in §2. The descended flow solves
the equations at every phase, with no choice of velocity fundamental domain. -/
noncomputable section
namespace Gases.RingGas
open Real Set Filter MeasureTheory Dynamics Topology
open scoped ENNReal

variable {n : ℕ} {κ : ℝ}

lemma lift_meas : Measurable (lift (n := n)) :=
  Measurable.of_eval fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (2*π) 0).measurable.comp (measurable_pi_apply i))

@[simp] lemma wrap_lift (x : Positions n) : wrap (lift x) = x := by
  funext i
  exact (AddCircle.measurableEquivIco (2*π) 0).symm_apply_apply (x i)

@[simp] lemma cover_section (p : Gas n) : cover (sectionMap p) = p := by simp [cover,sectionMap]

lemma cover_onto : Function.Surjective (cover (n := n)) := fun p => ⟨_,cover_section p⟩
lemma wrap_cont : Continuous (wrap (n := n)) :=
  continuous_pi fun i => (show Continuous (fun x : ℝ => (x : Angle)) from
    QuotientAddGroup.continuous_mk).comp (continuous_apply i)
lemma cover_cont : Continuous (cover (n := n)) :=
  (wrap_cont.comp continuous_fst).prodMk continuous_snd
lemma cover_open : IsOpenMap (cover (n := n)) := by
  have hw : IsOpenMap (wrap (n := n)) :=
    IsOpenMap.piMap (f := fun _ => fun a : ℝ => (a : Angle))
      (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  exact hw.prodMap IsOpenMap.id

lemma cover_add (x y : State n) : cover (x+y) = cover x + cover y := rfl
lemma cover_sub (x y : State n) : cover (x-y) = cover x - cover y := rfl

lemma trig_eq {x y : ℝ} (h : (x : Angle) = y) : sin x = sin y ∧ cos x = cos y := by
  obtain ⟨l,hl⟩ := (AddCircle.coe_eq_zero_iff (2*π) (x := x-y)).mp
    (by rw [AddCircle.coe_sub,h,sub_self])
  rw [zsmul_eq_mul] at hl
  rw [show x = y + l*(2*π) by linarith]
  exact ⟨Real.sin_add_int_mul_two_pi _ _, Real.cos_add_int_mul_two_pi _ _⟩

lemma K_eq_of_wrap {x y : ℝ} (h : (x : Angle) = y) : K κ x = K κ y := by
  rw [K_eq,K_eq,(trig_eq h).1,(trig_eq h).2]

lemma W_eq_of_wrap {x y : ℝ} (h : (x : Angle) = y) : W x = W y := by
  simp only [W,cos_two_mul,(trig_eq h).2]

lemma field_compatible {p q : State n} (h : cover p = cover q) : field κ p = field κ q := by
  refine Prod.ext (congrArg (fun z : Gas n => z.2) h) ?_
  change acc κ p.1 = acc κ q.1
  funext i
  unfold acc
  apply congrArg ((n:ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro j _
  apply K_eq_of_wrap
  rw [AddCircle.coe_sub,AddCircle.coe_sub]
  exact congrArg₂ (·-·) (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.fst h) j)

lemma potential_translate {x y : Vec n} {a : Angle} (h : ∀ i, wrap x i = a + wrap y i) :
    potential κ x = potential κ y := by
  have he (i j : Fin n) : W (x i - x j) = W (y i - y j) := by
    apply W_eq_of_wrap
    rw [AddCircle.coe_sub,AddCircle.coe_sub]
    change wrap x i - wrap x j = wrap y i - wrap y j
    rw [h,h,add_sub_add_left_eq_sub]
  simp only [potential,he]

lemma energy_compatible {p q : State n} (h : cover p = cover q) : energy κ p = energy κ q := by
  have hv : p.2 = q.2 := congrArg (fun z : Gas n => z.2) h
  have he : wrap p.1 = wrap q.1 := congrArg Prod.fst h
  unfold energy
  rw [hv,potential_translate (y := q.1) (a := 0) (fun i => by simp [he])]

lemma J_cover (p : State n) : J (cover p) = (phase p : Angle) := by
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2*π))) p.1 Finset.univ).symm

lemma J_cont : Continuous (J (n := n)) := by unfold J; fun_prop

lemma level_cover_iff (p : State n) : cover p ∈ level κ n ↔ p ∈ shell κ n := by
  change momentum p = 0 ∧ energy κ (sectionMap (cover p)) = _ ↔ _
  rw [energy_compatible (cover_section (cover p))]
  rfl

lemma level_meas : MeasurableSet (level κ n) := by
  have h : Measurable (sectionMap (n := n)) :=
    (lift_meas.comp measurable_fst).prodMk measurable_snd
  apply h
  have hc : Continuous (energy (n := n) κ) := by unfold energy potential W; fun_prop
  have hp : Continuous (momentum (n := n)) := by unfold momentum; fun_prop
  exact (measurableSet_eq_fun hp.measurable measurable_const).inter
    (measurableSet_eq_fun hc.measurable measurable_const)

variable [NeZero n]

def physical (hk : Small κ) (s : ℝ) (p : Gas n) : Gas n :=
  cover (flow hk s (sectionMap p))

theorem physical_cover (hk : Small κ) (s : ℝ) (p : State n) :
    physical hk s (cover p) = cover (flow hk s p) := by
  let q := sectionMap (cover p)
  have he : cover q = cover p := cover_section _
  have per : Function.Periodic (field κ) (q-p) := by
    intro z
    apply field_compatible
    rw [cover_add,cover_sub,he,sub_self,add_zero]
  have e := (flow_complete hk).period per s p
  rw [add_sub_cancel] at e
  change cover (flow hk s q) = _
  rw [e,cover_add,cover_sub,he,sub_self,add_zero]

theorem physical_action (hk : Small κ) :
    (∀ p : Gas n, physical hk 0 p = p) ∧
    (∀ s t (p : Gas n), physical hk s (physical hk t p) = physical hk (s+t) p) ∧
    Continuous (fun z : ℝ × Gas n => physical hk z.1 z.2) := by
  refine ⟨fun p => by simp [physical],?_,?_⟩
  · intro s t p
    obtain ⟨p,rfl⟩ := cover_onto p
    rw [physical_cover,physical_cover,physical_cover,flow_add]
  · have q : IsQuotientMap (Prod.map (id : ℝ → ℝ) (cover (n := n))) :=
      (IsOpenMap.id.prodMap cover_open).isQuotientMap
        (continuous_id.prodMap cover_cont) (Function.surjective_id.prodMap cover_onto)
    apply q.continuous_iff.mpr
    simp only [Function.comp_def,Prod.map,id_eq,physical_cover]
    exact cover_cont.comp (flow_complete hk).joint

theorem physical_level (hk : Small κ) {p : Gas n} (hp : p ∈ level κ n) (s : ℝ) :
    physical hk s p ∈ level κ n :=
  (level_cover_iff _).mpr (flow_shell hk s hp)

theorem conserved_angle (hk : Small κ) {p : Gas n} (hp : p ∈ level κ n) (s : ℝ) :
    J (physical hk s p) = J p := by
  have he := (trajectory hk (sectionMap p)).phase_eq s 0
  have hz : momentum (sectionMap p) = 0 := hp.1
  simp only [flow_zero,hz,mul_zero,add_zero] at he
  rw [physical,J_cover,he,← J_cover,cover_section]

/-- Every ergodic measure on the shell concentrates on a single level of J.
This also applies to ergodic components, whether or not they have smooth densities. -/
theorem ergodic_angle (hk : Small κ) {μ : Measure (Gas n)}
    (hs : ∀ᵐ p ∂μ, p ∈ level κ n) (he : SetErgodic μ (physical hk)) :
    ∃ a : Angle, ∀ᵐ p ∂μ, J p = a := by
  refine exists_eventuallyEq_const_of_eventually_mem_of_forall_separating
    (f := J) (s := univ) MeasurableSet (Eventually.of_forall (fun _ => trivial)) ?_
  intro U hU
  refine he.2 (J ⁻¹' U) (J_cont.measurable hU) ?_
  intro t
  filter_upwards [hs] with p hp
  simp only [mem_preimage,conserved_angle hk hp]

end Gases.RingGas
