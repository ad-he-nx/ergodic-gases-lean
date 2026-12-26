module

public import Gases.GeneralVolume
public import Gases.Orbit

@[expose] public section
/-! A version of the argument for a selected open section of negative
curvature. This allows perturbations for which the return estimate is
only available outside slightly enlarged disks. -/
noncomputable section
namespace Gases.Adaptive
open Set Real Pole ODE Topology MeasureTheory Filter Surface

open scoped ContDiff

structure Criterion (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (M : State → ℝ) : Prop where
  cont : Continuous M
  periodic : Deck M
  negative : ∀ p : State, M p < 0 → gaussian F p.1.1 p.1.2 < 0
  connected : IsPathConnected (proj 2 '' {p | M p < 0})
  visits : ∀ᵐ x ∂geoVolume F pairK 2, ∃ s, descend 2 Φ s x ∈ proj 2 '' {p | M p < 0}
  increase : ∀ p : State, ∀ σ : ℝ, σ^2 = 1 → ∀ J D : ℝ → ℝ,
    (∀ s, BG.Field (orbitK F Φ p σ) J D s) → ∀ a b, a < b →
    M (Φ (σ*a) p) < 0 → M (Φ (σ*b) p) < 0 → J a * D a ≤ J b * D b

class Mask where
  m : State → ℝ

variable [Mask] {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State} {N : ℕ} {σ : ℝ}

def gate (F : ℝ → ℝ → ℝ) (p : State) :=
  max (Mask.m p) (asMap (gaussian F) p.1)
def zone (F : ℝ → ℝ → ℝ) := {p : State | gate F p < 0}
def sectionOn (F : ℝ → ℝ → ℝ) (N : ℕ) := proj N '' zone F
def orbitU (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p : State) (σ s : ℝ) :=
  gate F (Φ (σ*s) p)

structure Geo (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) : Prop where
  smooth : Smooth₂ F
  field_smooth : ContDiff ℝ ∞ (vector F unitRate)
  periods : Deck (vector F unitRate)
  flow : TangentFlow (vector F unitRate) Φ
  frame : Continuous (fun z : State × State => contact F z.1 z.2) ∧
    Continuous (fun z : State × State => quadratic F z.1 z.2)
  equivariant : ∀ u, Deck (fun z : State => (contact F z u,J F z u,R F z u))
  normal : ∀ p, contact F p (vector F unitRate p) = 1
  invariant : ∀ p v s, contact F (Φ s p) (liftT Φ p v s) = contact F p v
  action : ∀ N, TorusAction (descend N Φ)
  open_set : ∀ N, IsOpen (sectionOn F N)
  preimage : ∀ N p, proj N p ∈ sectionOn F N ↔ p ∈ zone F
  preserves : ∀ (N : ℕ) [Fact (0 < side N)] (k : ℝ), 0 < k →
    Dynamics.Preserves (geoVolume F k N) (descend N Φ)
  continuous : Continuous (gate F)
  deck : Deck (gate F)
  inc : ∀ p : State, ∀ σ : ℝ, σ^2 = 1 → ∀ J D : ℝ → ℝ,
    (∀ s, BG.Field (orbitK F Φ p σ) J D s) → ∀ a b, a ≤ b →
    orbitU F Φ p σ a < 0 → orbitU F Φ p σ b < 0 → J a * D a ≤ J b * D b

lemma lower (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p : State) (σ s : ℝ) :
    orbitK F Φ p σ s ≤ orbitU F Φ p σ s := le_max_right _ _

omit [Mask] in
lemma symmetric_deck (d : General.Symmetric F) :
    Deck (fun p : State => asMap (gaussian F) p.1) :=
  ⟨fun z => periodic_curvature d.smooth d.x z.1,
    fun z => periodic_curvature d.smooth d.y z.1,fun z => by simp⟩

omit [Mask] in
lemma frames (d : General.Symmetric F) (u : State) :
    Deck (fun z : State => (contact F z u,J F z u,R F z u)) :=
  ⟨frame_periodic d.smooth d.x u,frame_periodic d.smooth d.y u,
    fun z => by simp [contact,scale,J,R,X,Y]⟩

lemma zone_eq (h : Criterion F Φ Mask.m) : zone F = {p | Mask.m p < 0} := by
  ext p
  change max (Mask.m p) (gaussian F p.1.1 p.1.2) < 0 ↔ Mask.m p < 0
  exact ⟨fun a => (max_lt_iff.mp a).1,fun a => max_lt a (h.negative p a)⟩

lemma geo (d : General.Symmetric F) (f : TangentFlow (vector F unitRate) Φ)
    (h : Criterion F Φ Mask.m) : Geo F Φ := by
  have hc : Continuous (gate F) := h.cont.max ((gaussian_continuous d.smooth).comp continuous_fst)
  have hd : Deck (gate F) := by
    have H := h.periodic
    have G := symmetric_deck d
    exact ⟨fun z => congrArg₂ max (H.x z) (G.x z),fun z => congrArg₂ max (H.y z) (G.y z),
      fun z => congrArg₂ max (H.dir z) (G.dir z)⟩
  have per := General.deck_vector d unitRate
  refine ⟨d.smooth,vector_smooth d.smooth unit_smooth,per,f,frame_continuous d.smooth,frames d,
    transverse _,contact_preserved d.smooth f,action_descend per f.toCompleteFlow,
    fun N => proj_open N _ (isOpen_lt hc continuous_const),?_,
    fun _ _ _ hk => General.geo_preserves d hk f,hc,hd,?_⟩
  · intro N p
    refine ⟨?_,fun a => ⟨p,a,rfl⟩⟩
    rintro ⟨q,hq,e⟩
    exact (hd.compatible e).symm.trans_lt hq
  · intro p σ sq J D eq a b ab ha hb
    rcases ab.eq_or_lt with rfl|ab
    · exact le_rfl
    exact h.increase p σ sq J D eq a b ab (max_lt_iff.mp ha).1 (max_lt_iff.mp hb).1

end Gases.Adaptive
