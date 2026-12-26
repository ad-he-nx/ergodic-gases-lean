module

public import Gases.FiberRegular
public import Gases.FiberReparam
public import Gases.FiberIteration

@[expose] public section
/-! A common neighborhood of any negative-curvature point. Through two
points of its inner ball with continued arcs, the chosen pair of stable
halves meets the flow saturation of the chosen pair of unstable halves.
The intersection is recorded in the original arc parameters. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter MeasureTheory

def OnSides (γ δ : ℝ → State) (b c : ℝ) (x : State) :=
  (∃ i ∈ Icc (0:ℝ) b, x = γ i) ∨ ∃ i ∈ Icc (0:ℝ) c, x = δ i

def CrossingBall (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p : State)
    (h α _ε r ρ : ℝ) : Prop :=
  ∀ (b₁ b₂ c₁ c₂ : ℝ) (γ₁ V₁ γ₂ V₂ δ₁ W₁ δ₂ W₂ : ℝ → State),
    γ₁ 0 ∈ closedBall p ρ → δ₁ 0 ∈ closedBall p ρ →
    LongSide F Φ p 1 h r b₁ (α*(r/2)) γ₁ V₁ →
    LongSide F Φ p 1 h r b₂ (α*(r/2)) γ₂ V₂ →
    γ₁ 0 = γ₂ 0 → V₁ 0 = -V₂ 0 →
    LongSide F Φ p (-1) h r c₁ (α*(r/2)) δ₁ W₁ →
    LongSide F Φ p (-1) h r c₂ (α*(r/2)) δ₂ W₂ →
    δ₁ 0 = δ₂ 0 → W₁ 0 = -W₂ 0 →
    ∃ t : ℝ, |t| ≤ 1 ∧ ∃ x y, x = Φ t y ∧
      OnSides γ₁ γ₂ b₁ b₂ x ∧ OnSides δ₁ δ₂ c₁ c₂ y

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p x y : State} {d h ε α r ρ : ℝ}

theorem crossing_neighborhood (g : GeometricConclusions F Φ) (hp : p ∈ outside F) :
    ∃ h α ε r ρ : ℝ, Narrow F Φ p h α ε r ∧ 0 < ρ ∧ ρ ≤ r/2 ∧
      CrossingBall F Φ p h α ε r ρ := by
  obtain ⟨h,α,_,ha,narrow⟩ := narrow_around g hp
  have hk : 1-α ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ha.2.le,sub_lt_self _ ha.1⟩
  obtain ⟨ε,R,κ,K,he,hR,hk',_,cross⟩ := cone_crossing g p hk (inv_pos.mpr ha.1)
  obtain ⟨r,a⟩ := narrow ε he
  let L := α*(r/2)
  let s := min 1 (min R (α*L))
  have hs : 0 < s := lt_min zero_lt_one (lt_min hR (mul_pos ha.1
    (mul_pos ha.1 (half_pos a.radius))))
  have sr : s ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have sl : s ≤ α*L := (min_le_right _ _).trans (min_le_right _ _)
  let ρ := min (r/2) (κ*s)
  refine ⟨h,α,ε,r,ρ,a,lt_min (half_pos a.radius) (mul_pos hk' hs),min_le_left _ _,?_⟩
  intro b₁ b₂ c₁ c₂ γ₁ V₁ γ₂ V₂ δ₁ W₁ δ₂ W₂ hγ hδ A B AB e C D CD f
  obtain ⟨γ,hG,eG,iG⟩ := paired_cone_arc g a (by norm_num) A B AB e hs sl
  obtain ⟨δ,hD,eD,iD⟩ := paired_cone_arc g a (by norm_num) C D CD f hs sl
  have a₁ : ‖γ 0 - p‖ ≤ κ*s := by rw [eG,← dist_eq_norm]; exact (mem_closedBall.mp hγ).trans (min_le_right _ _)
  have a₂ : ‖δ 0 - p‖ ≤ κ*s := by rw [eD,← dist_eq_norm]; exact (mem_closedBall.mp hδ).trans (min_le_right _ _)
  obtain ⟨z,hz,hz'⟩ := (cross s hs sr γ δ hG hD a₁ a₂).exists_crossing
  obtain ⟨u,v,t⟩ := state_norm_le.mp hz
  exact ⟨z.2,t.trans (min_le_left _ _),γ z.1.1,δ z.1.2,hz',iG _ u,iD _ v⟩

lemma OnSides.shifted_leaf (g : GeometricConclusions F Φ) (N : ℕ) (dir : d^2 = 1)
    {γ δ : ℝ → State} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (a : Tracks Φ d b γ) (B : Tracks Φ d c δ) (base : γ 0 = p) (base' : δ 0 = p)
    (h : OnSides γ δ b c x) (t : ℝ) :
    Hopf.leaf (descend N Φ) d (proj N p) (proj N (Φ t x)) := by
  rcases h with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · rw [←base]
    exact a.shifted_leaf g N dir (left_mem_Icc.mpr hb.le) hi t
  · rw [←base']
    exact B.shifted_leaf g N dir (left_mem_Icc.mpr hc.le) hi t

theorem CrossingBall.leaves (g : GeometricConclusions F Φ) (N : ℕ)
    (H : CrossingBall F Φ p h α ε r ρ)
    (hx : x ∈ closedBall p ρ) (hy : y ∈ closedBall p ρ)
    (a : PushedPair F Φ p 1 h r (α*(r/2)) x)
    (b : PushedPair F Φ p (-1) h r (α*(r/2)) y) :
    ∃ z : State, Hopf.leaf (descend N Φ) 1 (proj N x) (proj N z) ∧
      Hopf.leaf (descend N Φ) (-1) (proj N y) (proj N z) := by
  obtain ⟨b₁,b₂,γ₁,V₁,γ₂,V₂,A,B,e,f,o,h₁,h₂⟩ := a
  obtain ⟨c₁,c₂,δ₁,W₁,δ₂,W₂,C,D,e',f',o',h₃,h₄⟩ := b
  obtain ⟨t,_,z,w,eq,sz,uw⟩ := H b₁ b₂ c₁ c₂ γ₁ V₁ γ₂ V₂ δ₁ W₁ δ₂ W₂
    (by rwa [e]) (by rwa [e']) A B (e.trans f.symm) o C D (e'.trans f'.symm) o'
  refine ⟨z,?_,?_⟩
  · simpa only [g.flow.start] using! sz.shifted_leaf g N (by norm_num) A.stop B.stop h₁ h₂ e f 0
  · rw [eq]
    exact uw.shifted_leaf g N (by norm_num) C.stop D.stop h₃ h₄ e' f' t

end Gases.Surface
