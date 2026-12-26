module

public import Gases.AdaptFiberStart
public import Gases.AdaptPerron

@[expose] public section
/-! Compact blocks of bases carrying uniformly sized stable arcs.
We retain all closed inequalities (including the quadratic Taylor bound)
in the product topology. Differentiability is recovered in the interior
before the radius is reduced by half. -/
noncomputable section
namespace Gases.Adaptive
open Surface Set Real ODE Metric Topology Filter
open Returns (width width_pos)

namespace ArcBlocks

variable [Mask]

abbrev Sample := (State × State) × (ℝ → State) × (ℝ → State)

def conditions (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (σ R c C : ℝ)
    (z : Sample) :=
  contact F z.1.1 z.1.2 = 0 ∧ OpenStays F Φ z.1.1 z.1.2 σ ∧
  z.2.1 0 = z.1.1 ∧ z.2.2 0 = z.1.2 ∧
  ∀ s t : ℝ, |s| ≤ R → |t| ≤ R →
    |s-t|/2 ≤ ‖z.2.1 s - z.2.1 t‖ ∧
    ‖(z.2.1 s - z.2.1 t) - (s-t) • z.1.2‖ ≤ C * max |s| |t| * |s-t| ∧
    ‖z.2.2 s - z.2.2 t‖ ≤ C * |s-t| ∧
    ‖(z.2.1 s - z.2.1 t) - (s-t) • z.2.2 t‖ ≤ C * |s-t|^2 ∧
    ∀ u : ℝ, 0 ≤ u →
      ‖Φ (σ*u) (z.2.1 s) - Φ (σ*u) (z.2.1 t)‖ ≤ C * exp (-(c*u)) * |s-t|

def ambient (p : State) (r R C : ℝ) : Set Sample :=
  (closedBall p r ×ˢ sphere (0:State) 1) ×ˢ
    (Set.pi univ (fun _ : ℝ => closedBall p (r+C*R)) ×ˢ
      Set.pi univ (fun _ : ℝ => closedBall (0:State) (1+C*R)))

def block (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (σ : ℝ) (p : State) (r R c C : ℝ) :=
  (fun z : Sample => z.1.1) '' (ambient p r R C ∩ {z | conditions F Φ σ R c C z})

variable {P F : ℝ → ℝ → ℝ} {e t σ R c C r : ℝ}
    {Φ : ℝ → State → State} {p q : State}

set_option maxHeartbeats 1500000 in
lemma conditions_closed (g : Geo F Φ) (σ R c C : ℝ)
    (ho : IsClosed {z : State × State | OpenStays F Φ z.1 z.2 σ}) :
    IsClosed {z | conditions F Φ σ R c C z} := by
  have ha (s : ℝ) : Continuous (fun z : Sample => z.2.1 s) :=
    (continuous_apply s).comp continuous_snd.fst
  have hv (s : ℝ) : Continuous (fun z : Sample => z.2.2 s) :=
    (continuous_apply s).comp continuous_snd.snd
  simp only [conditions,setOf_and,setOf_forall]
  refine (isClosed_eq (g.frame.1.comp continuous_fst) continuous_const).inter
    ((ho.preimage continuous_fst).inter
      ((isClosed_eq (ha 0) continuous_fst.fst).inter
        ((isClosed_eq (hv 0) continuous_fst.snd).inter ?_)))
  refine isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  have h := (ha s).sub (ha t)
  refine (isClosed_le continuous_const h.norm).inter
    ((isClosed_le (h.sub ((continuous_const (y := s-t)).smul continuous_fst.snd)).norm continuous_const).inter
      ((isClosed_le ((hv s).sub (hv t)).norm continuous_const).inter
        ((isClosed_le (h.sub ((continuous_const (y := s-t)).smul (hv t))).norm continuous_const).inter ?_)))
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_le ((((g.flow.diff (σ*u)).continuous.comp (ha s)).sub
      ((g.flow.diff (σ*u)).continuous.comp (ha t))).norm) continuous_const

theorem compact (g : Geo F Φ) (σ : ℝ) (p : State) (r R c C : ℝ)
    (ho : IsClosed {z : State × State | OpenStays F Φ z.1 z.2 σ}) :
    IsCompact (block F Φ σ p r R c C) := by
  have ha : IsCompact (ambient p r R C) :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).prod
      ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
        (isCompact_univ_pi fun _ => isCompact_closedBall _ _))
  exact (ha.inter_right (conditions_closed g σ R c C ho)).image continuous_fst.fst

lemma recover (hR : 0 < R) (hc : 0 < c) (hC : 0 < C)
    (h : q ∈ block F Φ σ p r R c C) :
    q ∈ closedBall p r ∧ ArcStart F Φ σ q (R/2) c C := by
  obtain ⟨⟨⟨q,v⟩,γ,V⟩,⟨⟨⟨hq,hv⟩,_⟩,h⟩,rfl⟩ := h
  obtain ⟨ht,ho,hb,h0,hq'⟩ := h
  have hk : R/2 ≤ R := (half_lt_self hR).le
  have eq := fun s t hs ht => hq' s t (le_trans hs hk) (le_trans ht hk)
  refine ⟨hq,half_pos hR,hc,hC,v,γ,V,by simpa only [mem_sphere,dist_zero_right] using! hv,
    ht,ho,?_,?_,h0⟩
  · exact ⟨half_pos hR,hc,hC,hb,fun s t hs ht => (eq s t hs ht).1,
      fun s t hs ht => (eq s t hs ht).2.1,fun s t hs ht => (eq s t hs ht).2.2.2.2⟩
  · have H : ∀ s t, |s| ≤ R → |t| ≤ R → ‖γ s - γ t - (s-t) • V t‖ ≤ C * |s-t|^2 :=
      fun s t hs ht => (hq' s t hs ht).2.2.2.1
    exact ⟨fun s hs => derive_remainder hC H (hs.trans_lt (half_lt_self hR)),
      fun s t hs ht => (eq s t hs ht).2.2.1,
      fun s t hs ht => (eq s t hs ht).2.2.2.1⟩

lemma mem_of_start (g : Geo F Φ) (hq : q ∈ closedBall p r)
    {R₀ c₀ C₀ : ℝ} (h : ArcStart F Φ σ q R₀ c₀ C₀)
    (hR : 0 < R) (hR' : R ≤ R₀) (hc : c ≤ c₀) (hC : C₀ ≤ C) :
    q ∈ block F Φ σ p r R c C := by
  obtain ⟨v,γ,V,hv,ht,ho,ha,hv',h₀⟩ := h.data
  let f (s : ℝ) := if |s| ≤ R then s else 0
  have hf (s : ℝ) : |f s| ≤ R := by
    unfold f
    split
    · assumption
    · simpa using! hR.le
  have hz : |(0:ℝ)| ≤ R₀ := by simpa using! h.rr.le
  have hC' := h.cc.trans_le hC
  refine ⟨((q,v),γ ∘ f,V ∘ f),⟨⟨⟨hq,by simpa only [mem_sphere,dist_zero_right] using! hv⟩,
    ?_,?_⟩,ht,ho,?_,?_,?_⟩,rfl⟩
  · intro s _
    have H := ha.tracking (f s) 0 ((hf s).trans hR') hz 0 le_rfl
    simp only [ha.base,sub_zero,mul_zero,neg_zero,exp_zero,mul_one,g.flow.start] at H
    rw [mem_closedBall]
    refine (dist_triangle _ q p).trans ?_
    have he := H.trans (mul_le_mul hC (hf s) (abs_nonneg _) hC'.le)
    rw [dist_eq_norm]
    exact (add_le_add he (mem_closedBall.mp hq)).trans_eq (add_comm _ _)
  · intro s _
    have H := hv'.lip (f s) 0 ((hf s).trans hR') hz
    rw [h₀,sub_zero] at H
    rw [mem_closedBall_zero_iff]
    change ‖V (f s)‖ ≤ _
    have he := H.trans (mul_le_mul hC (hf s) (abs_nonneg _) hC'.le)
    linarith [norm_sub_norm_le (V (f s)) v]
  · simpa only [Function.comp_apply,show f 0 = 0 by simp [f]] using! ha.base
  · simpa only [Function.comp_apply,show f 0 = 0 by simp [f]] using! h₀
  · intro s t hs ht
    have Hs := hs.trans hR'
    have Ht := ht.trans hR'
    simp only [Function.comp_apply,f,if_pos hs,if_pos ht]
    refine ⟨ha.lower s t Hs Ht,?_,?_,?_,?_⟩
    · exact (ha.tangent s t Hs Ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (by positivity)) (abs_nonneg _))
    · exact (hv'.lip s t Hs Ht).trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
    · exact (hv'.rem s t Hs Ht).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
    · intro u hu
      exact (ha.tracking s t Hs Ht u hu).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hC (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc hu)))
          (exp_pos _).le hC'.le) (abs_nonneg _))

omit [Mask] in
lemma choose_index (hR : 0 < R) (hc : 0 < c) (C : ℝ) :
    ∃ i : ℕ, width i ≤ R ∧ width i ≤ c ∧ C ≤ (i:ℝ)+1 := by
  have h : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi,hj,hk⟩ := ((h.eventually (gt_mem_nhds hR)).and
    ((h.eventually (gt_mem_nhds hc)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)))).exists
  exact ⟨i,hi.le,hj.le,le_trans hk (le_add_of_nonneg_right zero_le_one)⟩

variable {N : ℕ}

lemma chain (g : Geo F Φ) {B : Set State}
    {x : Bundle N} (hq : q ∈ B) (hp : proj N q = x)
    (h : ∀ M : ℕ, ∃ n ≥ M, descend N Φ (σ*n) x ∈ proj N '' B) :
    ∃ y : ℕ → State, y 0 = q ∧ (∀ i, y i ∈ B) ∧
      ∀ i, ∃ T : ℝ, 1 ≤ T ∧ proj N (Φ (σ*T) (y i)) = proj N (y (i+1)) := by
  let ψ := fun n : ℕ => descend N Φ (σ*n) x
  have ex (M : ℕ) : ∃ z : ℕ × State, M ≤ z.1 ∧ z.2 ∈ B ∧ proj N z.2 = ψ z.1 := by
    obtain ⟨n,hn,p,hm,he⟩ := h M
    exact ⟨(n,p),hn,hm,he⟩
  let step := fun z : ℕ × State => (ex (z.1+1)).choose
  let a := fun i : ℕ => step^[i] (0,q)
  have he (i : ℕ) : (a i).1+1 ≤ (a (i+1)).1 ∧
      (a (i+1)).2 ∈ B ∧ proj N (a (i+1)).2 = ψ (a (i+1)).1 := by
    unfold a
    rw [Function.iterate_succ_apply']
    exact (ex _).choose_spec
  have hm (i : ℕ) : (a i).2 ∈ B ∧ proj N (a i).2 = ψ (a i).1 := by
    cases i with
    | zero =>
      change q ∈ B ∧ proj N q = descend N Φ (σ*(0:ℕ)) x
      rw [Nat.cast_zero,mul_zero,(g.action N).start]
      exact ⟨hq,hp⟩
    | succ i => exact (he i).2
  refine ⟨fun i => (a i).2,rfl,fun i => (hm i).1,fun i => ?_⟩
  refine ⟨((a (i+1)).1:ℝ) - (a i).1,?_,?_⟩
  · have H : ((a i).1:ℝ) + 1 ≤ (a (i+1)).1 := by exact_mod_cast (he i).1
    linarith
  · rw [← proj_flow g.periods g.flow.toCompleteFlow,(hm i).2,(hm (i+1)).2]
    unfold ψ
    rw [(g.action N).action,mul_sub,sub_add_cancel]

end ArcBlocks
end Gases.Adaptive
