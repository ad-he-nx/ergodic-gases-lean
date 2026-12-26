module

public import Gases.New.MaxwellDyadicSetup

@[expose] public section
/-! Exact finite convolution identities. Equal resulting velocities
are combined before the integer allocation of particles. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Design
variable {s : Design} (D : s.Noise)

def base (s : Design) (f : ℝ → ℝ) :=
  ∑ j ∈ s.box s.q, Long.wt s.g j * f (step s.h j)

def truncated (s : Design) (j : ℤ) := if j ∈ s.box s.q then Long.wt s.g j else 0
def Noise.wt (D : s.Noise) (j : ℤ) := D.K.avg (fun i => s.truncated (j-i))
def Noise.sum (D : s.Noise) (f : ℝ → ℝ) :=
  ∑ j ∈ s.box (2*s.q), D.wt j * f (step s.h j)

lemma Noise.wt_nonneg (j : ℤ) : 0 ≤ D.wt j := by
  apply D.K.positive
  intro i _
  unfold truncated
  split
  · exact (Long.wtpos s.g _).le
  exact le_rfl

lemma Noise.shift_sum (f : ℝ → ℝ) (i : ℤ) (hi : |step s.h i| ≤ D.K.radius) :
    (∑ j ∈ s.box (2*s.q), s.truncated (j-i) * f (step s.h j)) =
      s.base (fun v => f (v + step s.h i)) := by
  let e : ℤ ↪ ℤ := ⟨fun j => j+i,fun _ _ h => add_right_cancel h⟩
  have he : (s.box s.q).map e ⊆ s.box (2*s.q) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    rw [s.box_iff]
    change |step s.h (k+i)| ≤ _
    rw [step_add]
    apply (abs_add_le _ _).trans
    nlinarith [(s.box_iff _ _).mp hk,D.rad,s.big]
  rw [←Finset.sum_subset he,Finset.sum_map,base]
  · apply Finset.sum_congr rfl
    intro j hj
    change s.truncated (j+i-i) * f (step s.h (j+i)) = _
    rw [add_sub_cancel_right,truncated,if_pos hj,step_add]
  intro j _ hj
  have hx : j-i ∉ s.box s.q := fun h =>
    hj (Finset.mem_map.mpr ⟨j-i,h,sub_add_cancel _ _⟩)
  rw [truncated,if_neg hx,zero_mul]

lemma Noise.convolution (f : ℝ → ℝ) :
    D.sum f = D.K.avg (fun i => s.base (fun v => f (v + step s.h i))) := by
  let G (j i : ℤ) := s.truncated (j-i)*f (step s.h j)
  have he (j : ℤ) : D.wt j*f (step s.h j) = D.K.avg (G j) := by
    rw [mul_comm,wt,← smul_eq_mul,←map_smul]
    exact congrArg D.K.avg (funext fun _ => mul_comm _ _)
  rw [Noise.sum]
  simp_rw [he,←map_sum]
  apply D.K.congr
  intro i hi
  rw [Finset.sum_apply]
  exact D.shift_sum f i hi

lemma Noise.pair (f : ℝ → ℝ) :
    D.sum f = D.K.avg (fun i =>
      s.base (fun v => (f (v+step s.h i)+f (v-step s.h i))/2)) := by
  rw [D.convolution]
  let G (i : ℤ) := s.base (fun v => f (v+step s.h i))
  have he (i : ℤ) :
      s.base (fun v => (f (v+step s.h i)+f (v-step s.h i))/2) =
      (G i + G (-i))/2 := by
    simp only [base,G,step_neg,←sub_eq_add_neg,←mul_div_assoc,mul_add,
      ← Finset.sum_div,Finset.sum_add_distrib]
  simp_rw [he]
  have h : (fun i => (G i + G (-i))/2) = (2:ℝ)⁻¹ • (G + fun i => G (-i)) := by
    ext; simp [div_eq_inv_mul]
  rw [h,map_smul,map_add,D.K.even,smul_eq_mul]
  change D.K.avg G = _
  ring

lemma Noise.energy :
    D.sum (fun v => v^2) = s.base (fun v => v^2) + s.base (fun _ => 1)*D.K.energy := by
  rw [D.pair]
  have he (i : ℤ) : s.base (fun v => ((v+step s.h i)^2 + (v-step s.h i)^2)/2) =
      s.base (fun v => v^2) + s.base (fun _ => 1)*(step s.h i)^2 := by
    simp_rw [show ∀ x y : ℝ, ((x+y)^2+(x-y)^2)/2=x^2+y^2 by intros;ring]
    simp only [base,mul_add,mul_one,Finset.sum_add_distrib,Finset.sum_mul]
  simp_rw [he]
  let C := s.base (fun _ => 1)
  let A := s.base (fun v => v^2)
  change D.K.avg ((fun _ => A) + C • fun i => (step s.h i)^2) = _
  rw [map_add,map_smul,D.K.const,smul_eq_mul]
  rfl

lemma Noise.profile (t : ℝ) :
    D.sum (fun v => cos (t*v)) = s.base (fun v => cos (t*v)) * D.K.mode t := by
  rw [D.pair]
  have he (i : ℤ) : s.base (fun v => (cos (t*(v+step s.h i))+cos (t*(v-step s.h i)))/2) =
      s.base (fun v => cos (t*v))*cos (t*step s.h i) := by
    rw [base,base,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_add,mul_sub,cos_add,cos_sub]
    ring
  simp_rw [he]
  exact map_smul D.K.avg (s.base (fun v => cos (t*v))) (fun i => cos (t*step s.h i))

end Design
end Gases.RingGas.Maxwell.Dyadic

