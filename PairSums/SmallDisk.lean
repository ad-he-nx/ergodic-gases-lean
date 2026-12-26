module

public import PairSums.Taylor
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PairSums
open Real Set
open scoped ContDiff
set_option maxHeartbeats 600000
variable {a C : ℝ} {u v w : Plane}

variable {m : ℝ} {B : Plane →ₗ[ℝ] Triple}

lemma small_diff {x y z : ℝ} (hm : 0 < m) (h : m*(x^2 + y^2 + z^2) < m/2) :
    x-y ∈ Ioo (-1:ℝ) 1 := by
  have he : x^2 + y^2 + z^2 < 1/2 :=
    (mul_lt_mul_iff_right₀ hm).mp (by linarith)
  constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg z,sq_nonneg (x-y+1),sq_nonneg (x-y-1)]

theorem local_quartic (hm : 0 < m) (hB : Frame m m m B) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Ioo (-1:ℝ) 1, g x = poly C a m x)
    (X : Plane) (hx : dot X X < m/2) : pairFactor B 0 0 g g g X = approx C a X := by
  rw [← quartic hm hB]
  rw [← hB.isometric] at hx
  unfold massDot at hx
  have h₁ := small_diff (x:=(B X).2.1) (y:=(B X).2.2) (z:=(B X).1) hm (by linarith)
  have h₂ := small_diff (x:=(B X).2.2) (y:=(B X).1) (z:=(B X).2.1) hm (by linarith)
  have h₃ := small_diff (x:=(B X).1) (y:=(B X).2.1) (z:=(B X).2.2) hm (by linarith)
  simp only [pairFactor,Prod.fst_zero,Prod.snd_zero,zero_add,hg _ h₁,hg _ h₂,hg _ h₃]

open Filter Topology in
theorem local_matching (hm : 0 < m) (hB : Frame m m m B) (ha : 0 < a) (hs : a < m/2)
    {g : ℝ → ℝ} (hg : ∀ x ∈ Ioo (-1:ℝ) 1, g x = poly C a m x) :
    Through 2 (pairFactor B 0 0 g g g) C a := by
  intro k hk p hp
  have hc : Continuous (fun x : Plane => dot x x) := by unfold dot; fun_prop
  have he : pairFactor B 0 0 g g g =ᶠ[𝓝 p] approx C a := by
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (hp.trans_lt hs))]
      with x hx using local_quartic hm hB hg x hx
  exact (he.iteratedFDeriv ℝ k).eq_of_nhds.trans (taylor ha C k hk p hp)

end PairSums
