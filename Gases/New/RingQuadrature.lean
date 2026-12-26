module

public import Gases.New.RingWeights

@[expose] public section
/-! Exact equal-mass quadrature for both spatial harmonics. Four phases at a
common velocity prescribe an arbitrary first projection in [0,1/2], with second
harmonic zero. Two groups at opposite velocities cancel their momenta. -/
noncomputable section
namespace Gases.RingGas
open Real Set Finset
variable {n l : ℕ}

def raw (z : State n) (k s θ : ℝ) :=
  ∑ i, cos (k*(z.1 i + s*z.2 i) + θ)

def join (z : State n) (y : State l) : State (n+l) :=
  (Fin.append z.1 y.1, Fin.append z.2 y.2)

lemma join_sum (z : State n) (y : State l) (f : ℝ → ℝ → ℝ) :
    (∑ i, f ((join z y).1 i) ((join z y).2 i)) =
    (∑ i, f (z.1 i) (z.2 i)) + ∑ i, f (y.1 i) (y.2 i) := by
  rw [Fin.sum_univ_add]
  simp only [join,Fin.append_left,Fin.append_right]

lemma raw_join (z : State n) (y : State l) (k s θ : ℝ) :
    raw (join z y) k s θ = raw z k s θ + raw y k s θ :=
  join_sum z y (fun x v => cos (k*(x+s*v)+θ))

lemma polar_pair (a b : ℝ) : cos (a+b)+cos (a-b) = 2*cos a*cos b := by
  rw [cos_add, cos_sub]; ring

private def quad (a v : ℝ) : State 4 :=
  (![a+π/4,a-π/4,-a+π/4,-a-π/4],fun _ => v)

private lemma quad_raw (a v k s θ : ℝ) :
    raw (quad a v) k s θ = 4*cos (k*a)*cos (k*(π/4))*cos (θ+k*s*v) := by
  let c := θ+k*s*v
  have he (u : ℝ) :
      cos (k*(u+π/4+s*v)+θ) + cos (k*(u-π/4+s*v)+θ) =
        2 * cos (c+k*u) * cos (k*(π/4)) := by
    rw [← polar_pair]
    congr 2 <;> unfold c <;> ring
  simp [raw,quad,Fin.sum_univ_four]
  rw [add_assoc (_+_) _ _,he a,he (-a),mul_neg,← sub_eq_add_neg]
  change _ = 4*cos (k*a)*cos (k*(π/4))*cos c
  linear_combination 2 * cos (k*(π/4)) * polar_pair c (k*a)

/-- All quantities are sums, prior to dividing by the particle number. -/
structure Beam (z : State n) (E : ℝ) (A : ℝ → ℝ) : Prop where
  mom : momentum z = 0
  sq : (∑ i, z.2 i ^ 2) = E
  one : ∀ s θ, raw z 1 s θ = A s * cos θ
  two : ∀ s θ, raw z 2 s θ = 0

lemma Beam.joined {z : State n} {y : State l} {E F : ℝ} {A B : ℝ → ℝ}
    (hz : Beam z E A) (hy : Beam y F B) :
    Beam (join z y) (E+F) (fun s => A s+B s) := by
  constructor
  · exact (join_sum z y (fun _ v => v)).trans (by
      change momentum z + momentum y = _
      rw [hz.mom,hy.mom,zero_add])
  · exact (join_sum z y (fun _ v => v^2)).trans (by rw [hz.sq,hy.sq])
  · intro s θ
    rw [raw_join,hz.one,hy.one,add_mul]
  · intro s θ
    rw [raw_join,hz.two,hy.two,zero_add]

lemma packet (b v : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1/2) :
    ∃ z : State 8, Beam z (8*v^2) (fun s => 8*b*cos (s*v)) := by
  have hs : 1 ≤ √(2:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  have hc : 1/2 ≤ cos (π/4) := by rw [Real.cos_pi_div_four]; linarith
  have hc' : 0 < cos (π/4) := by linarith
  let a := arccos (b/cos (π/4))
  have ha : cos a * cos (π/4) = b := by
    rw [show cos a = _ from cos_arccos (x := b/cos (π/4))
        (by linarith [div_nonneg h0 hc'.le]) ((div_le_iff₀ hc').mpr (by linarith)),
      div_mul_cancel₀ _ hc'.ne']
  have he : cos (2*(π/4)) = 0 := by rw [show 2*(π/4) = π/2 by ring,cos_pi_div_two]
  refine ⟨join (quad a v) (quad a (-v)),?_⟩
  constructor
  · exact (join_sum (quad a v) (quad a (-v)) (fun _ v => v)).trans (by simp [quad])
  · exact (join_sum (quad a v) (quad a (-v)) (fun _ v => v^2)).trans (by simp [quad]; ring)
  · intro s θ
    rw [raw_join,quad_raw,quad_raw,one_mul,one_mul,one_mul,mul_neg,← sub_eq_add_neg]
    rw [← ha]
    linear_combination 4 * cos a * cos (π/4) * polar_pair θ (s*v)
  · intro s θ
    rw [raw_join,quad_raw,quad_raw,he]
    ring

private lemma empty : Beam (0 : State 0) 0 (fun _ => 0) := by
  constructor <;> simp [momentum,raw]

lemma packet_many (b v : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1/2) (r : ℕ) :
    ∃ z : State (8*r), Beam z (8*r*v^2) (fun s => 8*r*b*cos (s*v)) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul]
    exact ⟨_,empty⟩
  | succ r ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨y,hy⟩ := packet b v h0 h1
    rw [Nat.mul_succ]
    refine ⟨join z y,?_⟩
    convert! hz.joined hy using 1
    · push_cast; ring
    · funext; push_cast; ring

lemma assemble (r : ℕ → ℕ) (b v : ℕ → ℝ)
    (hb : ∀ j, b j ∈ Icc (0:ℝ) (1/2)) (m : ℕ) :
    ∃ z : State (8 * ∑ j ∈ range m, r j),
      Beam z (∑ j ∈ range m, 8*r j*(v j)^2)
        (fun s => ∑ j ∈ range m, 8*r j*b j*cos (s*v j)) := by
  induction m with
  | zero =>
    simp only [range_zero,sum_empty]
    exact ⟨_,empty⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨y,hy⟩ := packet_many (b m) (v m) (hb m).1 (hb m).2 (r m)
    rw [show 8 * ∑ j ∈ range (m+1), r j = (8 * ∑ j ∈ range m, r j) + 8 * r m by rw [sum_range_succ,Nat.mul_add]]
    simp only [sum_range_succ]
    exact ⟨_,hz.joined hy⟩

end Gases.RingGas
