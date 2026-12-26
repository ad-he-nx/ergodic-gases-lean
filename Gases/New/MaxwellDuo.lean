module

public import Gases.New.MaxwellPhases

@[expose] public section
/-! The contribution of eight particles. Pairing opposite velocities
and reflected, shifted angles cancels the second harmonic exactly. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (F : Probe) (t v : ℝ)

def stream (F : Probe) (t v : ℝ) (x : Angle) := F.eval (x + ((t*v:ℝ):Angle),v)
def duo (F : Probe) (t v : ℝ) (x : Angle) :=
  (rack (stream F t v) x + rack (stream F t (-v)) x)/2

lemma stream_cont : Continuous (stream F t v) :=
  F.cont.comp ((continuous_id.add continuous_const).prodMk continuous_const)
lemma duo_cont : Continuous (duo F t v) :=
  ((rack_cont (stream_cont F t v)).add (rack_cont (stream_cont F t (-v)))).div_const _

lemma pair_le {a b c d B : ℝ} (h : |a-c| ≤ B) (h' : |b-d| ≤ B) :
    |(a+b)/2 - (c+d)/2| ≤ B := by
  rw [abs_le] at *
  constructor <;> linarith

lemma duo_bdd (x : Angle) : |duo F t v x| ≤ 4 + |v| := by
  have H (w : ℝ) : |rack (stream F t w) x| ≤ 4+|w| :=
    rack_bound (fun _ => F.bound _ _) _
  simpa only [duo,sub_zero,add_zero,zero_div,abs_neg]
    using pair_le (c := 0) (d := 0) (by simpa using! H v) (by simpa using! H (-v))
      (a := rack (stream F t v) x) (b := rack (stream F t (-v)) x) (B := 4 + |v|)

lemma duo_x (x y : Angle) : |duo F t v x - duo F t v y| ≤ dist x y := by
  have h (u : ℝ) : |rack (stream F t u) x - rack (stream F t u) y| ≤ dist x y := by
    apply rack_diff
    intro a b he
    apply (F.lip _ _).trans
    simp [cost,he]
  exact pair_le (h v) (h (-v))

lemma duo_v (w : ℝ) (x : Angle) :
    |duo F t v x - duo F t w x| ≤ (1+|t|)*|v-w| := by
  have h (u z : ℝ) :
      |rack (stream F t u) x - rack (stream F t z) x| ≤ (1+|t|)*|u-z| := by
    apply rack_diff
    intro a b he
    rw [dist_self,dist_eq_zero] at he
    subst b
    apply (F.lip _ _).trans
    simp only [cost]
    rw [dist_add_left,dist_eq_norm,← AddCircle.coe_sub,Real.dist_eq]
    rw [← mul_sub]
    linarith [show ‖((t*(u-z):ℝ):Angle)‖ ≤ |t| *|u-z| by rw [← abs_mul]; exact short _]
  apply pair_le (h v w)
  simpa only [neg_sub_neg,abs_sub_comm] using! h (-v) (-w)

lemma shift_neg : -(π:Angle) = π := by
  rw [← AddCircle.coe_neg,← sub_eq_zero,← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff (2*π)).mpr ⟨-1,by simp; ring⟩

lemma duo_half {a : ℝ} (ha : t*a = π) (x : Angle) :
    |duo F t (v+a) (x+(π:Angle)) - duo F t v x| ≤ |a| := by
  have h (u z : ℝ) (hz : ((t*z:ℝ):Angle) = π) :
      |rack (stream F t (u+z)) (x+(π:Angle)) - rack (stream F t u) x| ≤ |z| := by
    have hg (b : Angle) :
        stream F t (u+z) (b+(π:Angle)) = F.eval (b + ((t*u:ℝ):Angle),u+z) := by
      unfold stream
      rw [mul_add,AddCircle.coe_add,hz]
      congr 2
      rw [show b + (π:Angle) + (((t*u:ℝ):Angle) + (π:Angle)) =
        b + ((t*u:ℝ):Angle) + ((π:Angle)+(π:Angle)) by abel,
        show (π:Angle)+(π:Angle)=0 by exact eq_neg_iff_add_eq_zero.mp shift_neg.symm,add_zero]
    unfold rack
    dsimp only
    rw [neg_add,shift_neg]
    simp only [add_right_comm _ (π:Angle),add_sub_right_comm _ (π:Angle),hg]
    let f := fun y : Angle => F.eval (y + ((t*u:ℝ):Angle),u+z)
    change |rack f x - rack (stream F t u) x| ≤ _
    apply rack_diff
    intro b c he
    rw [dist_self,dist_eq_zero] at he
    subst c
    apply (F.lip _ _).trans
    simp [cost]
  apply pair_le (h v a (by rw [ha]))
  simpa only [neg_add,abs_neg] using! h (-v) (-a) (by rw [mul_neg,ha,AddCircle.coe_neg,shift_neg])

end Gases.RingGas.Maxwell
