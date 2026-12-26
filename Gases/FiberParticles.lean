module

public import Gases.Models

public import Gases.FiberSquare

@[expose] public section
/-! Reconstruction of square trajectories in the original one-particle
coordinates. Both paths live on the Euclidean cover of the π-torus.
The drift of the center and the lifted relative flow give the prescribed
quotient orbit, with the original positions and momenta at every time. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Dynamics
open Cap (Path)
open Mechanics (half)

variable {P F : ℝ → ℝ → ℝ} {e t : ℝ} {S : ℝ → State → State}

lemma project_add (a b : Point) : projectRel (a+b) = projectRel a + projectRel b := by
  ext i
  simp only [projectRel,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_div,AddCircle.coe_add]
  split <;> rfl

lemma project_sub (a b : Point) : projectRel (a-b) = projectRel a - projectRel b := by
  ext i
  simp only [projectRel,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sub_div,AddCircle.coe_sub]
  split <;> rfl

lemma project_offset (p : State) : projectRel (half (relPos p)) = offsetPair p := by
  have hp := Real.pi_ne_zero
  ext i
  simp only [projectRel,half,relPos,offsetPair]
  split <;> congr 1 <;> field_simp <;> ring

lemma particle_identification (a : Point) (Q : Momentum) (p : State) (s : ℝ) :
    let q := relativeSquare F S p
    particleView (particle a (Q 0,Q 1) q 1) (particle a (Q 0,Q 1) q (-1)) s =
      squarePhysical F (Q 0,Q 1) (S s p) (drift Q s + projectRel a) := by
  let v : Point := (s*(Q 0/2),s*(Q 1/2))
  have hv : projectRel v = drift Q s := by
    have hp := Real.pi_ne_zero
    ext i
    fin_cases i <;> simp [projectRel,v,drift] <;> congr 1 <;> field_simp
  let m := Mechanics.rotate (momentum F pairK (S s p))
  let w := half (relPos (S s p))
  have hc : projectRel (a+v) = drift Q s + projectRel a := by rw [project_add,hv,add_comm]
  dsimp only [particleView,particle]
  simp only [one_mul,neg_one_mul,neg_div,←sub_eq_add_neg]
  change ((projectRel ((a+v)+w),projectRel ((a+v)-w)),half (Q 0,Q 1)+m,half (Q 0,Q 1)-m) = _
  rw [project_add,project_sub,hc,show projectRel w = _ from project_offset (S s p)]
  rfl

theorem physical_particles (d : Data P t e) (g : Mech (metricLog P t e) pairK S)
    (Q : Momentum) (x : SquareSpace) : ∃ p q : Path, ∀ s,
      PairMotion (U P t e) (Q 0,Q 1) p q s ∧
      particleView p q s = squareProject d (Q 0,Q 1) ((translation_respects d g Q).flow s x) := by
  refine Quotient.inductionOn x (fun ⟨y,b⟩ => ?_)
  obtain ⟨p,rfl⟩ := proj_onto 2 y
  let a := displacement b 0
  have ha : projectRel a = b := by unfold a; rw [projectRel_displacement,sub_zero]
  let r := relativeSquare (metricLog P t e) S p
  refine ⟨particle a (Q 0,Q 1) r 1,particle a (Q 0,Q 1) r (-1),
    fun s => ⟨square_particles d g p a _ s,?_⟩⟩
  change _ = squareProject d (Q 0,Q 1)
    ((translation_respects d g Q).flow s (identify TranslateRel (proj 2 p,b)))
  rw [Respects.flow_mk,productAction]
  dsimp only
  rw [proj_flow (deck_vector d _) g,squareProject_mk]
  exact (particle_identification (F := metricLog P t e) (S := S) a Q p s).trans (by rw [ha])

end Gases.Surface
