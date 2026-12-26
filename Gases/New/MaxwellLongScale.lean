module

public import Gases.New.MaxwellResults

@[expose] public section
/-! Independent scales for the longer windows. R is the symmetric
velocity cutoff, q the reciprocal target precision, and N the particle
count as a real number. The inequalities retain the full error budget
after rounding and projecting to the exact shell. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

structure Scale where
  N : ℝ
  R : ℝ
  q : ℝ
  largeR : 100000 ≤ R
  largeq : 100000 ≤ q
  upper : q ≤ R^2
  room : q^2 * R^5 ≤ N
  late : log N ≤ R^2 / 8

variable (g : Scale)

def mesh := 1/(g.q*g.R^2)
def vel (j : ℤ) := (j:ℝ)*mesh g
def cells := Finset.Icc (-⌊g.q*g.R^3⌋) ⌊g.q*g.R^3⌋
def wt (j : ℤ) := mesh g * gauss (vel g j)
def profile (t : ℝ) := ∑ j ∈ cells g, wt g j * cos (t * vel g j)
def horizon := g.R^2/8
def spare := g.N / g.q

lemma Rp : 0 < g.R := by linarith [g.largeR]
lemma qp : 0 < g.q := by linarith [g.largeq]
lemma R1 : 1 ≤ g.R := by linarith [g.largeR]
lemma q1 : 1 ≤ g.q := by linarith [g.largeq]
lemma q10 : 10 ≤ g.q := by linarith [g.largeq]
lemma Np : 0 < g.N :=
  lt_of_lt_of_le (by have := Rp g;have := qp g; positivity) g.room
lemma xlarge : g.q ≤ g.N := by
  refine le_trans ?_ g.room
  exact (show g.q ≤ g.q^2 by nlinarith [q1 g]).trans
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (R1 g)))

lemma reserve : g.q * g.R^5 ≤ spare g := by
  rw [spare,le_div_iff₀ (qp g)]
  linarith [g.room]

lemma Sp : 100000 ≤ spare g :=
  g.largeq.trans ((le_mul_of_one_le_right (qp g).le (one_le_pow₀ (R1 g))).trans (reserve g))

lemma mp : 0 < mesh g := by unfold mesh;have := Rp g;have := qp g; positivity
lemma ml : mesh g ≤ 1 := by
  unfold mesh
  exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le (q1 g) (one_le_pow₀ (R1 g))) (by have := qp g; positivity)
lemma wtpos (j : ℤ) : 0 < wt g j := mul_pos (mp g) (gauss_pos _)
lemma large : 100 ≤ horizon g := by unfold horizon; nlinarith [g.largeR]

lemma cell_iff (j : ℤ) : j ∈ cells g ↔ |vel g j| ≤ g.R := by
  have hh := Rp g
  have hq := qp g
  rw [cells,Finset.mem_Icc,vel,abs_mul,abs_of_pos (mp g),mesh,mul_one_div,
    div_le_iff₀ (by positivity),show g.R * (g.q*g.R^2)=g.q*g.R^3 by ring,
    abs_le,neg_le (a:=⌊g.q*g.R^3⌋),neg_le (a:=g.q*g.R^3),← Int.cast_neg,
    Int.le_floor,Int.le_floor]

lemma cell_card : ((cells g).card:ℝ) ≤ 3*g.q*g.R^3 := by
  have hh := Rp g
  have hq := qp g
  rw [cells,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by
    have := Int.floor_nonneg.mpr (show 0 ≤ g.q*g.R^3 by positivity); omega)]
  push_cast
  linarith [Int.floor_le (g.q*g.R^3),
    one_le_mul_of_one_le_of_one_le (q1 g) (one_le_pow₀ (R1 g) (n:=3))]

lemma exp_end : exp (-horizon g) ≤ 1/g.N := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (Np g) ((Real.log_le_iff_le_exp (Np g)).mp g.late)

lemma rel : g.q*g.R ≤ g.N := by
  apply le_trans _ g.room
  have hu : g.R ≤ g.R^5 := by simpa using! pow_le_pow_right₀ (R1 g) (by decide : 1 ≤ 5)
  exact mul_le_mul (by nlinarith [q1 g]) hu (Rp g).le (sq_nonneg _)

lemma tiny : 1/(g.q*g.R) ≤ 1/1000 :=
  one_div_le_one_div_of_le (by norm_num)
    ((by linarith [g.largeq] : (1000:ℝ) ≤ g.q).trans (le_mul_of_one_le_right (qp g).le (R1 g)))

end Gases.RingGas.Maxwell.Long
