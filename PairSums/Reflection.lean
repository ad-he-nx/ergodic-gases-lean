module

public import PairSums.Cubic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PairSums
open Real Set
open scoped ContDiff
set_option maxHeartbeats 600000
variable {a C : ℝ} {u v w : Plane}

lemma cross_ne (hs : u+v+w = 0)
    (huv : dot u v < 0) (hvw : dot v w < 0) (hwu : dot w u < 0) :
    dot (rot v) u ≠ 0 := by
  have H : w = -(u+v) := eq_neg_of_add_eq_zero_right hs
  subst w
  have hu : -dot u v < dot u u := by
    simp only [dot,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add] at hwu ⊢
    linarith
  have hv : -dot u v < dot v v := by
    simp only [dot,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add] at hvw ⊢
    linarith
  have hm := mul_lt_mul_of_pos_left hv (neg_pos.mpr huv)
  have hn := mul_lt_mul_of_pos_right hu ((neg_pos.mpr huv).trans hv)
  have he : dot (rot v) u ^ 2 = dot u u * dot v v - dot u v ^ 2 := by
    simp only [rot,dot]
    ring
  exact fun H' => by rw [H'] at he; linarith

def mirror (u : Plane) (d : ℝ) : Plane := d • (u + rot u)
def reflected (u : Plane) (d : ℝ) : Plane := d • (u - rot u)

lemma reflect_length (u : Plane) (d : ℝ) :
    dot (mirror u d) (mirror u d) = d^2 * (2 * dot u u) ∧
    dot (reflected u d) (reflected u d) = d^2 * (2 * dot u u) ∧
    dot u (mirror u d) = dot u (reflected u d) := by
  simp only [mirror,reflected,rot,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor
  · ring
  constructor <;> ring

lemma mirror_difference (hs : u+v+w = 0) (d : ℝ) :
    dot (rot v) (mirror u d)*dot (rot w) (mirror u d) -
      dot (rot v) (reflected u d)*dot (rot w) (reflected u d) =
        2*d^2*dot (rot v) u*(dot w u-dot u v) := by
  have H : w = -(u+v) := eq_neg_of_add_eq_zero_right hs
  subst w
  simp only [mirror,reflected,rot,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma reflected_test (ha : 0 < a) (hs : u+v+w = 0)
    (huv : dot u v < 0) (hvw : dot v w < 0) (hwu : dot w u < 0)
    (e : ∀ p q, dot p p = a → dot q q = a → dot u p = dot u q →
      dot (rot v) p * dot (rot w) p = dot (rot v) q * dot (rot w) q) :
    dot w u = dot u v := by
  have hu : u ≠ 0 := fun h => by simp [h,dot] at huv
  have hp := dot_pos hu
  let d := √(a/(2*dot u u))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨hl,hr,he⟩ := reflect_length u d
  have ht : d^2 * (2*dot u u) = a := by
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have eq := mirror_difference hs d
  rw [e _ _ (hl.trans ht) (hr.trans ht) he,sub_self] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left
    (mul_ne_zero (by positivity) (cross_ne hs huv hvw hwu)))

end PairSums
