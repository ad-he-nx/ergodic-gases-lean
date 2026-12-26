module

public import Gases.FiberGraph

@[expose] public section
/-! Gluing two halves in opposite orientations gives one arc
parametrized by the principal frame coordinate. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter MeasureTheory

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p : State} {d h ε α r b c L M κ : ℝ} {γ V δ W' : ℝ → State}

def joinSides (γ δ : ℝ → State) (t : ℝ) := if 0 ≤ t then γ t else δ (-t)

lemma join_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : State →L[ℝ] E) (same : γ 0 = δ 0)
    (a : ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r, ‖A (γ s - γ t)‖ ≤ κ * |s-t|)
    (b : ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r, ‖A (δ s - δ t)‖ ≤ κ * |s-t|)
    (u v : ℝ) (hu : |u| ≤ r) (hv : |v| ≤ r) :
    ‖A (joinSides γ δ u - joinSides γ δ v)‖ ≤ κ * |u-v| := by
  have z : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl,(abs_nonneg _).trans hu⟩
  have H (s t : ℝ) (hs : s ∈ Icc (0:ℝ) r) (ht : t ∈ Icc (0:ℝ) r) :
      ‖A (γ s - δ t)‖ ≤ κ * (s+t) := by
    have e := a s hs 0 z
    have h := b 0 z t ht
    rw [sub_zero,abs_of_nonneg hs.1,same] at e
    rw [zero_sub,abs_neg,abs_of_nonneg ht.1] at h
    rw [show γ s - δ t = (γ s - δ 0) + (δ 0 - δ t) by abel,map_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add e h)
  unfold joinSides
  split_ifs with h k k
  · exact a u ⟨h,(abs_le.mp hu).2⟩ v ⟨k,(abs_le.mp hv).2⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ u-v),sub_eq_add_neg u]
    exact H _ _ ⟨h,(abs_le.mp hu).2⟩ ⟨by linarith,(neg_le.mp (abs_le.mp hv).1)⟩
  · rw [abs_of_nonpos (by linarith : u-v ≤ 0),neg_sub,sub_eq_add_neg v,
      ← neg_sub (γ v),map_neg,norm_neg]
    exact H _ _ ⟨k,(abs_le.mp hv).2⟩ ⟨by linarith,(neg_le.mp (abs_le.mp hu).1)⟩
  · have hh := b (-u) ⟨by linarith,neg_le.mp (abs_le.mp hu).1⟩
      (-v) ⟨by linarith,neg_le.mp (abs_le.mp hv).1⟩
    rwa [show -u - -v = -(u-v) by ring,abs_neg] at hh

lemma join_cone (a : SideGraph F p d 1 κ ε M r γ)
    (b : SideGraph F p d (-1) κ ε M r δ) (same : γ 0 = δ 0) (he : 0 ≤ ε) :
    ConeArc F p d κ ε M r (joinSides γ δ) := by
  have e (u : ℝ) (hu : |u| ≤ r) : coord F p d (joinSides γ δ u - γ 0) = u := by
    unfold joinSides
    split
    · rename_i h
      rw [a.own _ ⟨h,(abs_le.mp hu).2⟩,one_mul]
    · rename_i h
      rw [same,b.own _ ⟨by linarith,neg_le.mp (abs_le.mp hu).1⟩,neg_one_mul,neg_neg]
  refine ⟨fun u v hu hv => ?_,fun u v hu hv => ?_,fun u v hu hv => ?_,fun u v hu hv => ?_⟩
  · rw [show joinSides γ δ u - joinSides γ δ v =
        (joinSides γ δ u - γ 0) - (joinSides γ δ v - γ 0) by abel,map_sub,e u hu,e v hv,
        sub_self,abs_zero]
    exact mul_nonneg he (abs_nonneg _)
  · rw [←Real.norm_eq_abs]
    exact join_bound (coord F p (-d)) same (fun x hx y hy => by rw [Real.norm_eq_abs]; exact a.cross x hx y hy)
      (fun x hx y hy => by rw [Real.norm_eq_abs]; exact b.cross x hx y hy) u v hu hv
  · rw [←Real.norm_eq_abs]
    exact join_bound (contactLin F p) same (fun x hx y hy => by rw [Real.norm_eq_abs]; exact a.center x hx y hy)
      (fun x hx y hy => by rw [Real.norm_eq_abs]; exact b.center x hx y hy) u v hu hv
  · exact join_bound (ContinuousLinearMap.id ℝ State) same a.lip b.lip u v hu hv

theorem ordered_cone_arc (g : GeometricConclusions F Φ) (a : Narrow F Φ p h α ε r)
    (dir : d^2 = 1) (s : LongSide F Φ p d h r b L γ V) (t : LongSide F Φ p d h r c L δ W')
    (same : γ 0 = δ 0) (opp : V 0 = -W' 0) (pos : 0 < coord F p d (V 0))
    {R₀ : ℝ} (hr : 0 < R₀) (hL : R₀ ≤ α*L) :
    ∃ Γ : ℝ → State, ConeArc F p d (1-α) ε (α⁻¹) R₀ Γ ∧ Γ 0 = γ 0 ∧
      ∀ u, |u| ≤ R₀ → (∃ i ∈ Icc (0:ℝ) b, Γ u = γ i) ∨ ∃ i ∈ Icc (0:ℝ) c, Γ u = δ i := by
  obtain ⟨G,hG,eG,iG⟩ := s.projected g a dir (j:=1) (by simp) (by simpa using! pos) hr hL
  have neg : 0 < -1 * coord F p d (W' 0) := by rwa [opp,map_neg,←neg_one_mul] at pos
  obtain ⟨D,hD,eD,iD⟩ := t.projected g a dir (j:=-1) (by simp) neg hr hL
  refine ⟨joinSides G D,join_cone hG hD (by rw [eG,eD,same]) a.tolerance.le,
    by simp [joinSides,eG],fun u hu => ?_⟩
  unfold joinSides
  split
  · rename_i h
    exact .inl (iG u ⟨h,(abs_le.mp hu).2⟩)
  · rename_i h
    exact .inr (iD (-u) ⟨by linarith,neg_le.mp (abs_le.mp hu).1⟩)

theorem paired_cone_arc (g : GeometricConclusions F Φ) (a : Narrow F Φ p h α ε r)
    (dir : d^2 = 1) (s : LongSide F Φ p d h r b L γ V) (t : LongSide F Φ p d h r c L δ W')
    (same : γ 0 = δ 0) (opp : V 0 = -W' 0) {R₀ : ℝ} (hr : 0 < R₀) (hL : R₀ ≤ α*L) :
    ∃ Γ : ℝ → State, ConeArc F p d (1-α) ε (α⁻¹) R₀ Γ ∧ Γ 0 = γ 0 ∧
      ∀ u, |u| ≤ R₀ → (∃ i ∈ Icc (0:ℝ) b, Γ u = γ i) ∨ ∃ i ∈ Icc (0:ℝ) c, Γ u = δ i := by
  have hz := left_mem_Icc.mpr s.stop.le
  have hn := (a.cone _ (s.image _ hz) _ (s.regular _ hz) d dir
    (s.contact_zero _ hz) (s.future _ hz)).1.1
  have h := abs_pos.mp ((mul_pos a.margin.1 (norm_pos_iff.mpr (s.regular _ hz))).trans hn)
  rcases h.lt_or_gt with h|h
  · rw [opp,map_neg,neg_lt_zero] at h
    obtain ⟨Γ,hΓ,e,i⟩ := ordered_cone_arc g a dir t s same.symm (by rw [opp,neg_neg]) h hr hL
    exact ⟨Γ,hΓ,e.trans same.symm,fun u hu => (i u hu).symm⟩
  exact ordered_cone_arc g a dir s t same opp h hr hL

end Gases.Surface
