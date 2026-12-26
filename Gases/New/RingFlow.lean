module

public import Gases.Models

public import Gases.New.RingCore

@[expose] public section
/-! Global autonomous flow on the lifts. Although velocities are unbounded,
accelerations have a bound independent of particle number. We solve with an
auxiliary velocity cutoff, prove consistency, and remove it completely. -/
noncomputable section
namespace Gases.RingGas
open Real Set Filter ODE
open scoped NNReal Topology

variable {n : ℕ} [NeZero n] {κ : ℝ}

lemma Small.abs_le (hk : Small κ) : |κ| ≤ 1/100 := by
  rw [abs_of_pos hk.1]; exact hk.2

lemma Small.acc_lip (hk : Small κ) (x y : Vec n) :
    ‖acc κ x - acc κ y‖ ≤ ‖x-y‖ := by
  refine (RingGas.acc_lip κ x y).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hk.abs_le])

lemma Small.field_lip (hk : Small κ) : LipschitzWith 1 (field (n := n) κ) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,field]
  exact max_le (le_max_right _ _) ((hk.acc_lip _ _).trans (le_max_left _ _))

def clip (b : ℝ) (v : Vec n) : Vec n :=
  fun i => min (max (v i) (-b)) b

omit [NeZero n] in
lemma clip_bound {b : ℝ} (hb : 0 ≤ b) (v : Vec n) : ‖clip b v‖ ≤ b := by
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩

omit [NeZero n] in
lemma clip_lip (b : ℝ) (v w : Vec n) : ‖clip b v - clip b w‖ ≤ ‖v-w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply]
  simp only [clip]
  apply (abs_min_sub_min_le_max _ b _ b).trans
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  exact
    ((abs_max_sub_max_le_abs _ _ (-b)).trans (abs_coord (v-w) i))

omit [NeZero n] in
lemma clip_eq {b : ℝ} {v : Vec n} (hb : ‖v‖ ≤ b) : clip b v = v := by
  funext i
  have he := abs_le.mp ((abs_coord v i).trans hb)
  exact (congrArg (fun z => min z b) (max_eq_left he.1)).trans (min_eq_left he.2)

def boundedField (κ b : ℝ) (p : State n) : State n := (clip b p.2,acc κ p.1)

lemma controlled (hk : Small κ) (b : ℝ≥0) :
    Controlled (boundedField (n := n) κ b) := by
  refine ⟨⟨b + 3*‖κ‖₊,fun p => ?_⟩,⟨1,?_⟩⟩
  · simp only [Prod.norm_def,boundedField,NNReal.coe_add,NNReal.coe_mul,
      NNReal.coe_ofNat,coe_nnnorm,Real.norm_eq_abs]
    exact max_le ((clip_bound b.coe_nonneg p.2).trans (le_add_of_nonneg_right (by positivity)))
      ((acc_bound κ p.1).trans (le_add_of_nonneg_left b.coe_nonneg))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,boundedField]
  exact max_le ((clip_lip _ _ _).trans (le_max_right _ _))
    ((hk.acc_lip _ _).trans (le_max_left _ _))

noncomputable def boundedFlow (hk : Small κ) (b : ℝ≥0) : ℝ → State n → State n :=
  (controlled hk b).global.choose

lemma bounded_ok (hk : Small κ) (b : ℝ≥0) :
    CompleteFlow (boundedField (n := n) κ b) (boundedFlow hk b) :=
  (controlled hk b).global.choose_spec

lemma pre_motion (hk : Small κ) {b : ℝ≥0} {p : State n} {t : ℝ}
    (h : ‖p.2‖ + 3*|κ| * |t| ≤ b) :
    HasDerivAt (fun s => boundedFlow hk b s p)
      (field κ (boundedFlow hk b t p)) t := by
  let v (s : ℝ) := (boundedFlow hk b s p).2
  have hd (s : ℝ) : HasDerivAt v (acc κ (boundedFlow hk b s p).1) s :=
    (ContinuousLinearMap.snd ℝ (Vec n) (Vec n)).hasFDerivAt.comp_hasDerivAt s
      ((bounded_ok hk b).motion p s)
  have he : ‖v t - v 0‖ ≤ 3*|κ| * ‖t-0‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a _ => (hd a).hasDerivWithinAt) (fun _ _ => acc_bound _ _) trivial trivial
  have hz : v 0 = p.2 := congrArg Prod.snd ((bounded_ok hk b).start p)
  rw [hz,sub_zero,Real.norm_eq_abs] at he
  have hb : ‖v t‖ ≤ b := by linarith [norm_sub_norm_le (v t) p.2]
  have hm := (bounded_ok hk b).motion p t
  unfold boundedField at hm
  rw [clip_eq hb] at hm
  exact hm

def radius (κ t : ℝ) (p : State n) : ℝ≥0 := ‖p.2‖₊ + 3*‖κ‖₊*‖t‖₊ + 1

/-- State at arbitrary scaled time from the given lifted initial state. -/
def flow (hk : Small κ) (t : ℝ) (p : State n) : State n :=
  boundedFlow hk (radius κ t p) t p

lemma flow_agree (hk : Small κ) {b : ℝ≥0} {p : State n} {t : ℝ}
    (h : ‖p.2‖ + 3*|κ| * |t| < b) : flow hk t p = boundedFlow hk b t p := by
  let r := radius κ t p
  let I := {s : ℝ | ‖p.2‖ + 3*|κ| * |s| < min (b:ℝ) (r:ℝ)}
  have hr : ‖p.2‖ + 3*|κ| * |t| < min (b:ℝ) (r:ℝ) := by
    refine lt_min h ?_
    simp [r,radius,Real.norm_eq_abs]
  obtain ⟨R,hR,he⟩ : ∃ R : ℝ, |t| < R ∧ ‖p.2‖ + 3*|κ| * R < min (b:ℝ) (r:ℝ) := by
    have hc : Continuous (fun s : ℝ => ‖p.2‖ + 3*|κ| * s) := by fun_prop
    have ev := (hc.continuousAt (x := |t|)).eventually (gt_mem_nhds hr)
    exact by
      have hr : ∀ᶠ R in 𝓝[>] |t|, |t| < R := self_mem_nhdsWithin
      exact (hr.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  have hI (s : ℝ) (hs : s ∈ Ioo (-R) R) : s ∈ I :=
    lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_lt.mpr hs).le
      (by positivity : 0 ≤ 3*|κ|))) he
  have h0 := (abs_nonneg t).trans_lt hR
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => field κ) (s := fun _ => univ)
    (fun _ _ => hk.field_lip.lipschitzOnWith)
    (show (0:ℝ) ∈ Ioo (-R) R from ⟨neg_lt_zero.mpr h0,h0⟩)
    (f := fun s => boundedFlow hk r s p) (g := fun s => boundedFlow hk b s p)
    (fun s hs => ⟨pre_motion hk ((lt_min_iff.mp (hI s hs)).2.le),trivial⟩)
    (fun s hs => ⟨pre_motion hk ((lt_min_iff.mp (hI s hs)).1.le),trivial⟩)
    (((bounded_ok hk r).start p).trans ((bounded_ok hk b).start p).symm) (abs_lt.mp hR)

theorem flow_complete (hk : Small κ) : CompleteFlow (field (n := n) κ) (flow hk) := by
  have starts (p : State n) : flow hk 0 p = p := (bounded_ok hk _).start p
  have local_eq (t : ℝ) (p : State n) :
      ∀ᶠ z : ℝ × State n in 𝓝 (t,p), flow hk z.1 z.2 = boundedFlow hk (radius κ t p) z.1 z.2 := by
    have hc : Continuous (fun z : ℝ × State n => ‖z.2.2‖ + 3*|κ| * |z.1|) := by fun_prop
    have h : ‖p.2‖ + 3*|κ| * |t| < (radius κ t p : ℝ) := by simp [radius, Real.norm_eq_abs]
    exact (hc.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hz => flow_agree hk hz
  have hm (p : State n) (t : ℝ) : HasDerivAt (fun s => flow hk s p) (field κ (flow hk t p)) t := by
    have hl := local_eq t p
    rw [hl.self_of_nhds]
    refine (pre_motion hk (show ‖p.2‖ + 3*|κ| * |t| ≤ (radius κ t p:ℝ) from
      by simp [radius, Real.norm_eq_abs])).congr_of_eventuallyEq ?_
    exact (continuousAt_id.prodMk_nhds continuousAt_const).eventually hl
  have unique {γ : ℝ → State n} (hg : ∀ t, HasDerivAt γ (field κ (γ t)) t) :
      ∀ t, γ t = flow hk t (γ 0) := by
    have e := ODE_solution_unique_univ (v := fun _ => field κ) (s := fun _ => univ)
      (f := γ) (g := fun t => flow hk t (γ 0))
      (fun _ => hk.field_lip.lipschitzOnWith) (fun s => ⟨hg s,trivial⟩)
      (fun s => ⟨hm _ s,trivial⟩) (starts _).symm
    exact fun t => congrFun e t
  refine ⟨starts,hm,?_,?_,unique⟩
  · intro s t p
    have g (a : ℝ) : HasDerivAt (fun r => flow hk (r+t) p) (field κ (flow hk (a+t) p)) a := by
      simpa using! (hm p (a+t)).scomp a ((hasDerivAt_id' a).add_const t)
    simpa using! (unique g s).symm
  · exact continuous_iff_continuousAt.mpr fun ⟨t,p⟩ =>
      (bounded_ok hk (radius κ t p)).joint.continuousAt.congr ((local_eq t p).mono (fun _ hz => hz.symm))

lemma trajectory (hk : Small κ) (p : State n) :
    Motion κ (fun t => flow hk t p) := motion_iff.mpr ((flow_complete hk).motion p)

@[simp] lemma flow_zero (hk : Small κ) (p : State n) : flow hk 0 p = p :=
  (flow_complete hk).start p

lemma flow_add (hk : Small κ) (s t : ℝ) (p : State n) :
    flow hk s (flow hk t p) = flow hk (s+t) p := (flow_complete hk).action s t p

theorem flow_shell (hk : Small κ) (s : ℝ) {p : State n} (hp : p ∈ shell κ n) :
    flow hk s p ∈ shell κ n :=
  (trajectory hk p).conserve_shell (t := 0) (by simpa) s

theorem flow_stability (hk : Small κ) {s : ℝ} (hs : 0 ≤ s) (p q : State n) :
    ‖flow hk s p - flow hk s q‖ ≤ ‖p-q‖ * exp s := by
  have g : CompleteFlow (field κ) (flow (n := n) hk) := flow_complete hk
  have h := dist_le_of_trajectories_ODE (v := fun _ => field κ)
    (a := 0) (b := s) (f := fun t => flow hk t p) (g := fun t => flow hk t q)
    (fun _ => hk.field_lip) (fun t _ => (g.motion p t).continuousAt.continuousWithinAt)
    (fun t _ => (g.motion p t).hasDerivWithinAt)
    (fun t _ => (g.motion q t).continuousAt.continuousWithinAt)
    (fun t _ => (g.motion q t).hasDerivWithinAt) le_rfl s ⟨hs,le_rfl⟩
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul,sub_zero,flow_zero] using! h

end Gases.RingGas
