module

public import Gases.Covers

@[expose] public section
/-! Disintegration along a chosen full stable side. We use a countable
family of transfers into Lipschitz comparison domains. Each bad parameter
gives a whole short time interval in one of the exceptional sheets. -/
noncomputable section
namespace Gases.AC
open MeasureTheory Set Real Topology Filter Surface Pole ODE Metric
open scoped ENNReal NNReal

variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ k h r b L : ℝ}
  {p : State} {N : ℕ} {G : Set (Bundle N)} {γ V : ℝ → State}

local instance stableCirc : Fact (0 < 2*π) := ⟨by positivity⟩

def badSheet (G : Set (Bundle N)) (R : Relation) (x : State) :=
  {y | proj N y ∉ G ∧ R x y}

lemma side_null_of_cover (g : GeometricConclusions F Φ)
    (hi : ∀ s x, descend N Φ s x ∈ G ↔ x ∈ G)
    {R : ℕ → ℕ → Relation}
    (side : LongSide F Φ p σ h r b L γ V) (ht : Tracks Φ σ b γ)
    (hc : Covers Φ σ N R (fun i j x => DropsNull (badSheet G (R i j) x)) (proj N (γ 0))) :
    volume {s ∈ Icc 0 b | proj N (γ s) ∉ G} = 0 := by
  let A (i j n : ℕ) (w : Surface.lattice N) :=
    badSheet G (R i j) (transfer Φ σ n w (γ 0))
  have ok (i j n : ℕ) (w : Surface.lattice N) :
      ∀ᵐ s ∂volume, DropsNull (A i j n w) → s ∈ Icc 0 b →
        ¬ ∃ d : ℝ, 0 < d ∧ ∀ u : ℝ, |u| ≤ d →
          Φ u (transfer Φ σ n w (γ s)) ∈ A i j n w := by
    by_cases h : DropsNull (A i j n w)
    · filter_upwards [Hopf.null_iff_out.mp (parameter_null g side n w.property h)]
        with s hs _ hs' ex
      exact hs ⟨hs',ex⟩
    exact Eventually.of_forall fun _ h' => (h h').elim
  have K (i j n) := ae_all_iff.mpr (ok i j n)
  have J (i j) := ae_all_iff.mpr (K i j)
  have I (i) := ae_all_iff.mpr (J i)
  rw [Hopf.null_iff_out]
  filter_upwards [ae_all_iff.mpr I] with s hs
  rintro ⟨hb,hbad⟩
  obtain ⟨i,j,n,w,d,hd,ha,H⟩ := hc (γ 0) rfl (γ s) (follows_of_tracks ht hb)
  refine hs i j n w ha hb ⟨d,hd,fun u hu => ⟨?_,H u hu⟩⟩
  rw [← proj_flow g.periods g.flow.toCompleteFlow,hi,transfer,proj_add,
    show proj N (w : State) = 0 from w.property,add_zero,
    ← proj_flow g.periods g.flow.toCompleteFlow,hi]
  exact hbad

theorem stable_sides (g : GeometricConclusions F Φ) {G : Set (Bundle N)}
    (covering : HasCover F Φ 1 k N) (hz : spaceVol {p | proj N p ∉ G} = 0)
    (hi : ∀ s x, descend N Φ s x ∈ G ↔ x ∈ G) :
    ∀ᵐ x ∂geoVolume F k N, x ∈ exterior F N →
      ∀ p h r b L γ V, LongSide F Φ p 1 h r b L γ V →
        Tracks Φ 1 b γ → proj N (γ 0) = x → volume {s ∈ Icc 0 b | proj N (γ s) ∉ G} = 0 := by
  obtain ⟨R,H,cover⟩ := covering
  let A := fun i j x => DropsNull (badSheet G (R i j) x)
  have ha (i j : ℕ) : ∀ᵐ x ∂spaceVol, A i j x := by
    obtain ⟨C,hC,h⟩ := H i j
    exact sheets_null hC h hz
  filter_upwards [cover A ha] with x hx ho p h r b L γ V side ht he
  apply side_null_of_cover g hi side ht (R := R)
  rw [he]
  exact hx ho

end Gases.AC
