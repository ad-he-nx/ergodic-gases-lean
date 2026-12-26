module

public import Gases.FiberBall
public import Gases.ArcRecurrence
public import Gases.Follow
public import Gases.CommonCover

@[expose] public section
/-! Local Hopf bridges from the two absolute-continuity assertions.
A typical stable pair sees the prescribed conull invariant set at
almost all its parameters. A typical unstable pair cannot intersect
the omitted parameters, even after an arbitrary shift. A further shift
puts the crossing in the original (possibly nonmeasurable) conull set. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter MeasureTheory Dynamics

variable {F P : ℝ → ℝ → ℝ} {e t k : ℝ} {Φ : ℝ → State → State}
  {p x y : State} {h ε α r ρ b L : ℝ} {N : ℕ} {γ V : ℝ → State}

local instance bridgeCirc : Fact (0 < 2*π) := ⟨by positivity⟩

abbrev StableAC (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (k : ℝ) (N : ℕ) :=
  ∀ {G : Set (Bundle N)}, MeasurableSet G → (∀ᵐ x ∂geoVolume F k N, x ∈ G) →
    (∀ s x, descend N Φ s x ∈ G ↔ x ∈ G) →
    ∀ᵐ x ∂geoVolume F k N, x ∈ exterior F N →
      ∀ p h r b L γ V, LongSide F Φ p 1 h r b L γ V →
        Surface.Tracks Φ 1 b γ → proj N (γ 0) = x →
        volume {s ∈ Icc 0 b | proj N (γ s) ∉ G} = 0

abbrev UnstableAC (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (k : ℝ) (N : ℕ) :=
  ∀ (γ : ℝ → State) (D : Set ℝ), volume D = 0 →
    (∃ K : ℝ, 0<K ∧ ∀ u ∈ D, ∀ v ∈ D, ‖γ u-γ v‖ ≤ K*|u-v|) →
    ∀ᵐ x ∂geoVolume F k N, x ∈ exterior F N → ∀ p : State, proj N p = x →
      ∀ y, AC.Follows Φ (-1) p y → ∀ s ∈ D, ∀ t : ℝ, Φ t y ≠ γ s

lemma good_side (unstable : UnstableAC F Φ k N) (a : Narrow F Φ p h α ε r)
    (s : LongSide F Φ p 1 h r b L γ V) {H : Set (Bundle N)}
    (bad : volume {s ∈ Icc 0 b | proj N (γ s) ∉ H} = 0) :
    ∀ᵐ x ∂geoVolume F k N, x ∈ exterior F N → ∀ q : State, proj N q = x →
      ∀ y, AC.Follows Φ (-1) q y → ∀ t : ℝ, ∀ i ∈ Icc (0:ℝ) b, Φ t y = γ i →
        proj N (Φ t y) ∈ H := by
  obtain ⟨K,hK,bil⟩ := s.biLip a (by norm_num)
  have ae := unstable γ _ bad ⟨K,hK,fun u hu v hv => (bil u hu.1 v hv.1).1⟩
  filter_upwards [ae] with x hx ho q hq y hy t i hi eq
  by_contra hn
  rw [eq] at hn
  exact hx ho q hq y hy i ⟨hi,hn⟩ t eq

lemma conull_core [Fact (0 < side N)] (g : GeometricConclusions F Φ) (hk : 0 < k)
    [IsFiniteMeasure (geoVolume F k N)] {G : Set (Bundle N)}
    (hG : ∀ᵐ x ∂geoVolume F k N, x ∈ G) :
    ∃ H : Set (Bundle N), MeasurableSet H ∧ (∀ᵐ x ∂geoVolume F k N, x ∈ H) ∧
      (∀ s x, descend N Φ s x ∈ H ↔ x ∈ H) ∧
      ∀ x ∈ H, ∃ t, descend N Φ t x ∈ G := by
  let μ := geoVolume F k N
  let B := (toMeasurable μ Gᶜ)ᶜ
  have hB : MeasurableSet B := (measurableSet_toMeasurable μ Gᶜ).compl
  have sb : B ⊆ G := compl_subset_comm.mp (subset_toMeasurable μ Gᶜ)
  have ae : ∀ᵐ x ∂μ, x ∈ B := by
    have H : μ Gᶜ = 0 := ae_iff.mp hG
    exact Hopf.null_iff_out.mp ((measure_toMeasurable Gᶜ).trans H)
  have inv (s : ℝ) : ∀ᵐ x ∂μ, descend N Φ s x ∈ B ↔ x ∈ B := by
    have H := (g.preserves N k hk s).quasiMeasurePreserving.ae ae
    filter_upwards [H,ae] with x hx hy using iff_of_true hx hy
  have H := Hopf.core_ae (g.action N) hB inv
  refine ⟨Hopf.core (descend N Φ) B,Hopf.core_meas (g.action N) hB,
    (H.and ae).mono (fun x hx => hx.1.mpr hx.2),Hopf.core_invariant (g.action N) B,?_⟩
  intro x hx
  change ∀ᵐ t : ℝ ∂volume, descend N Φ t x ∈ B at hx
  obtain ⟨t,ht⟩ := hx.exists
  exact ⟨t,sb ht⟩

lemma exterior_of_small_lift (a : Narrow F Φ p h α ε r) (g : GeometricConclusions F Φ)
    (hs : ρ ≤ r/2) {u : Bundle N} (hu : u ∈ proj N '' ball p ρ) :
    u ∈ exterior F N := by
  obtain ⟨x,hx,rfl⟩ := hu
  have b : ρ ≤ r := hs.trans (half_lt_self a.radius).le
  exact (g.preimage N x).mpr (a.outside g (closedBall_subset_closedBall b (ball_subset_closedBall hx)))

theorem accessible_of_ac [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ)
    (stable : StableAC (metricLog P t e) Φ k N)
    (unstable : UnstableAC (metricLog P t e) Φ k N) :
    Hopf.Accessible (geoVolume (metricLog P t e) k N) (descend N Φ)
      (exterior (metricLog P t e) N) := by
  let F := metricLog P t e
  let μ := geoVolume F k N
  haveI : IsFiniteMeasure μ := weighted_finite (density_cont d k N) (density_pos _ hk)
  haveI : μ.IsOpenPosMeasure := (flat_ac d hk).isOpenPosMeasure
  intro u hu
  obtain ⟨p,hp⟩ := proj_onto N u
  have ho : p ∈ outside F := (g.preimage N p).mp (hp.symm ▸ hu)
  obtain ⟨h,α,ε,r,ρ,a,hρ,hρ',cross⟩ := crossing_neighborhood g ho
  let V := proj N '' ball p ρ
  have o : IsOpen V := proj_open N _ isOpen_ball
  have uv : u ∈ V := ⟨p,mem_ball_self hρ,hp⟩
  refine ⟨V,o,uv,fun G hG => ?_⟩
  obtain ⟨H,mH,ae,inv,shift⟩ := conull_core g hk hG
  have A := typical_pushed_pairs (N:=N) d hk g a (σ:=1) (by norm_num)
  have B := typical_pushed_pairs (N:=N) d hk g a (σ:=-1) (by norm_num)
  have both := hG.and (A.and (stable mH ae inv))
  obtain ⟨X,hX,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show μ V ≠ 0 from (o.measure_pos μ ⟨u,uv⟩).ne') (ae_restrict_of_ae both)
  obtain ⟨gx,pair,sv⟩ := hgood
  have ox := exterior_of_small_lift a g hρ' hX
  obtain ⟨x,hx,ex⟩ := hX
  have xρ : x ∈ closedBall p ρ := ball_subset_closedBall hx
  obtain ⟨b₁,b₂,γ₁,V₁,γ₂,V₂,A₁,A₂,x₁,x₂,op,τ₁,τ₂⟩ :=
    pair x ex (closedBall_subset_closedBall hρ' xρ)
  have avoid₁ := good_side unstable a A₁ (sv ox _ _ _ _ _ _ _ A₁ τ₁ (by rw [x₁,ex]))
  have avoid₂ := good_side unstable a A₂ (sv ox _ _ _ _ _ _ _ A₂ τ₂ (by rw [x₂,ex]))
  refine ⟨X,gx,?_⟩
  filter_upwards [B,avoid₁,avoid₂] with Y Ypair j₁ j₂ hY
  have oy := exterior_of_small_lift a g hρ' hY
  obtain ⟨y,hy,ey⟩ := hY
  have yρ : y ∈ closedBall p ρ := ball_subset_closedBall hy
  obtain ⟨c₁,c₂,δ₁,W₁,δ₂,W₂,B₁,B₂,y₁,y₂,op',ω₁,ω₂⟩ :=
    Ypair y ey (closedBall_subset_closedBall hρ' yρ)
  obtain ⟨s,_,z,w,eq,sz,uw⟩ := cross _ _ _ _ _ _ _ _ _ _ _ _
    (by rwa [x₁]) (by rwa [y₁]) A₁ A₂ (x₁.trans x₂.symm) op B₁ B₂ (y₁.trans y₂.symm) op'
  have fw : AC.Follows Φ (-1) y w := by
    rcases uw with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · rw [←y₁]
      exact AC.follows_of_tracks ω₁ hi
    · rw [←y₂]
      exact AC.follows_of_tracks ω₂ hi
  have good : proj N z ∈ H := by
    rw [eq]
    rcases sz with ⟨i,hi,zi⟩|⟨i,hi,zi⟩
    · exact j₁ oy y ey w fw s i hi (eq.symm.trans zi)
    · exact j₂ oy y ey w fw s i hi (eq.symm.trans zi)
  obtain ⟨t,ht⟩ := shift _ good
  rw [proj_flow g.periods g.flow.toCompleteFlow] at ht
  refine ⟨_,ht,?_,?_⟩
  · rw [←ex]
    exact sz.shifted_leaf g N (by norm_num) A₁.stop A₂.stop τ₁ τ₂ x₁ x₂ t
  · rw [←ey,eq,g.flow.action]
    exact uw.shifted_leaf g N (by norm_num) B₁.stop B₂.stop ω₁ ω₂ y₁ y₂ (t+s)

end Gases.Surface
