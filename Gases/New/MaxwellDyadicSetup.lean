module

public import Gases.New.MaxwellDyadicStack

@[expose] public section
/-! Quadrature and the smaller velocity cutoff. The scale g supplies
the Gaussian quadrature mesh. Its nominal population is auxiliary.
The actual population M is only charged for the short support of
the convolved distribution. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

structure Design where
  g : Long.Scale
  M : ℝ
  moment : moment₁₀ ≤ g.R
  fine : g.q ≤ g.R
  room : 32*g.q^5 * g.R^2 ≤ M
  late : log M ≤ Long.horizon g
  count : 1024*log M ≤ g.q

namespace Design

variable (s : Design)

abbrev q := s.g.q
abbrev R := s.g.R
abbrev h := Long.mesh s.g
abbrev T := Long.horizon s.g
def L := s.q^2/8
lemma qp : 0 < s.q := Long.qp s.g
lemma Rp : 0 < s.R := Long.Rp s.g
lemma Mp : 0 < s.M :=
  lt_of_lt_of_le (by have := s.Rp;have := s.qp; positivity : 0 < 32*s.q^5*s.R^2) s.room
lemma big : 100000 ≤ s.q := s.g.largeq
lemma q1 : 1 ≤ s.q := Long.q1 s.g
lemma R1 : 1 ≤ s.R := Long.R1 s.g
lemma qR : s.q ≤ s.R := s.fine
lemma RT : s.T ≤ s.M := by
  have hh : s.T = s.R^2/8 := rfl
  have hu : 32*s.q^5*s.R^2 ≤ s.M := s.room
  exact le_trans (by linarith [sq_nonneg s.R] : s.T ≤ s.R^2)
    ((le_mul_of_one_le_left (sq_nonneg _) (by
      linarith [one_le_pow₀ s.q1 (n:=5)] : 1 ≤ 32*s.q^5)).trans hu)

lemma hp : 0 < s.h := Long.mp s.g
lemma hT : s.T * s.h ≤ 1/4 := by
  have hh := s.qp
  have hu := s.Rp
  change s.R^2/8 * (1/(s.q*s.R^2)) ≤ _
  field_simp
  linarith [s.q1]

lemma hL : 100 ≤ s.L := by unfold L; nlinarith [s.big]
lemma LT : s.L ≤ s.T := div_le_div_of_nonneg_right
  (pow_le_pow_left₀ s.qp.le s.qR 2) (by norm_num)

def box (r : ℝ) := Finset.Icc (-⌊r/s.h⌋) ⌊r/s.h⌋
lemma box_iff (r : ℝ) (i : ℤ) : i ∈ s.box r ↔ |step s.h i| ≤ r := by
  rw [box,Finset.mem_Icc,step,abs_mul,abs_of_pos s.hp,←le_div_iff₀ s.hp,
    abs_le,neg_le (a:=⌊r/s.h⌋),neg_le (a:=r/s.h),←Int.cast_neg,Int.le_floor,Int.le_floor]

lemma box_sub : s.box s.q ⊆ Long.cells s.g := by
  intro i hi
  rw [Long.cell_iff]
  exact ((s.box_iff _ _).mp hi).trans s.qR

lemma card : ((s.box (2*s.q)).card:ℝ) ≤ 5*s.q^2*s.R^2 := by
  have hh := s.hp
  have hq := s.qp
  have h₀ : 0 ≤ 2*s.q/s.h := by positivity
  rw [box,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by
    have := Int.floor_nonneg.mpr h₀;omega)]
  push_cast
  have hr := s.Rp
  have hu : 2*s.q/s.h = 2*s.q^2*s.R^2 := by
    change 2*s.q/(1/(s.q*s.R^2)) = _
    field_simp
  linarith [Int.floor_le (2*s.q/s.h),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.q1 (n:=2)) (one_le_pow₀ s.R1 (n:=2))]

/-- A second quadrature scale used only for angular allocation. -/
def angular : Long.Scale where
  N := (2*s.q)^7
  R := 2*s.q
  q := s.q
  largeR := by linarith [s.big]
  largeq := s.big
  upper := by nlinarith [s.big]
  room := by
    rw [show (7:ℕ) = 2+5 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.qp.le
      (by linarith [s.qp] : s.q ≤ 2*s.q) 2) (by have := s.qp;positivity)
  late := by
    rw [Real.log_pow]
    norm_num
    have hh := s.qp
    nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2*s.q),s.big]

structure Noise where
  K : Kernel s.h
  rad : K.radius ≤ s.q
  var : K.energy ≤ 1024/s.q^2
  damp : ∀ t ∈ Icc s.L s.T, |K.mode t| ≤ exp (-t)

lemma noise : Nonempty s.Noise := by
  obtain ⟨K,hr,he,hc⟩ := kernel_exists s.hp (by linarith [s.hL] : 1 ≤ s.L) s.LT s.hT
  have hl := log_le_log (by linarith [s.hL,s.LT]) s.RT
  have hh : 1024*log s.M ≤ s.q := s.count
  exact ⟨K,by linarith [s.big],he.trans_eq (by unfold L;ring),hc⟩

end Design
end Gases.RingGas.Maxwell.Dyadic

