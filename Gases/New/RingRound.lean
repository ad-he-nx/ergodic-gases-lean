module

public import Gases.New.RingQuadrature

@[expose] public section
/-! Rounding the simple-walk frequencies and adding stationary particles.
There is no divisibility condition on N. -/
noncomputable section
namespace Gases.RingGas
open Real Set Finset
variable {n m : ℕ}

private lemma stationary3 :
    ∃ z : State 3, Beam z 0 (fun _ => 0) := by
  let a := 2*π/3
  have hc : cos a = -1/2 := by
    rw [show a = π-π/3 by unfold a; ring,cos_pi_sub,cos_pi_div_three]; ring
  have hd : cos (2*a) = -1/2 := by rw [cos_two_mul,hc]; ring
  refine ⟨(![0,a,-a],0),?_⟩
  have e (k s θ : ℝ) (h : cos (k*a) = -1/2) : raw (![0,a,-a],0) k s θ = 0 := by
    simp [raw,Fin.sum_univ_three]
    rw [show k*a+θ = θ+k*a by ring, show -(k*a)+θ = θ-k*a by ring,add_assoc,
      polar_pair,h]; ring
  exact ⟨by simp [momentum],by simp,fun s θ => by simpa using! e 1 s θ (by simpa using! hc),
    fun s θ => e 2 s θ hd⟩

private lemma stationary4 :
    ∃ z : State 4, Beam z 0 (fun _ => 0) := by
  refine ⟨(![0,π,π/2,-π/2],0),?_⟩
  have h (k s θ : ℝ) :
      raw (![0,π,π/2,-π/2],0) k s θ = cos θ + cos (k*π+θ) + 2*cos θ*cos (k*(π/2)) := by
    simp [raw,Fin.sum_univ_four]
    rw [add_assoc (_+_) _ _,← polar_pair]
    congr 3 <;> ring
  constructor
  · simp [momentum]
  · simp
  · intro s θ; rw [h]; simp [add_comm π θ,cos_add_pi]
  · intro s θ
    rw [h,show 2*(π/2)=π by ring,Real.cos_pi,add_comm (2*π) θ,Real.cos_add_two_pi]
    ring

private lemma stationary_add {a b : ℕ} (za : ∃ z : State a, Beam z 0 (fun _ => 0))
    (zb : ∃ z : State b, Beam z 0 (fun _ => 0)) :
    ∃ z : State (a+b), Beam z 0 (fun _ => 0) := by
  obtain ⟨z,hz⟩ := za
  obtain ⟨y,hy⟩ := zb
  exact ⟨_,by simpa using! hz.joined hy⟩

lemma stationary (hn : 6 ≤ n) : ∃ z : State n, Beam z 0 (fun _ => 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 9 ≤ n
    · have h' := stationary_add (ih (n-3) (by omega) (by omega)) stationary3
      rwa [Nat.sub_add_cancel (by omega : 3 ≤ n)] at h'
    have h' : n=6 ∨ n=7 ∨ n=8 := by omega
    rcases h' with rfl|rfl|rfl
    · exact stationary_add stationary3 stationary3
    · exact stationary_add stationary3 stationary4
    · exact stationary_add stationary4 stationary4

lemma fill {l : ℕ} {z : State l} {E : ℝ} {F : ℝ → ℝ} (hb : Beam z E F)
    (h : l+6 ≤ n) : ∃ y : State n, Beam y E F := by
  obtain ⟨w,hw⟩ := stationary (n := n-l) (by omega)
  have he : ∃ y : State (l+(n-l)), Beam y E F :=
    ⟨join z w,by simpa using! hb.joined hw⟩
  rwa [Nat.add_sub_of_le (by omega : l ≤ n)] at he

lemma step_sq (j : ℕ) (hj : j ∈ range (m+1)) : (stepVal m j)^2 ≤ (m:ℝ)^2 := by
  have h : (j:ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
  have he : |stepVal m j| ≤ m := by
    rw [stepVal,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg _) he 2

def counts (n : ℕ) (p : ℕ → ℝ) (j : ℕ) := ⌊(n:ℝ)/12 * p j⌋₊ + 1

lemma count_bounds {p : ℕ → ℝ} (h : Walk m p) (j : ℕ) :
    (n:ℝ)/12 * p j < counts n p j ∧
    (counts n p j : ℝ) ≤ (n:ℝ)/12 * p j + 1 := by
  simp only [counts,Nat.cast_add,Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le
    (mul_nonneg (by positivity) (h.pos _))) _⟩

lemma counts_space (hm : 1 ≤ m) (hn : 128*m^2 ≤ n) {p : ℕ → ℝ} (hp : Walk m p) :
    8 * (∑ j ∈ range (m+1), counts n p j) + 6 ≤ n := by
  have hb : ∑ j ∈ range (m+1), (counts n p j : ℝ) ≤
      ∑ j ∈ range (m+1), ((n:ℝ)/12 * p j + 1) :=
    sum_le_sum (fun j _ => (count_bounds hp j).2)
  rw [sum_add_distrib,← Finset.mul_sum,hp.total] at hb
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at hb
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : 128*(m:ℝ)^2 ≤ n := by exact_mod_cast hn
  have he : 8*(∑ j ∈ range (m+1), (counts n p j : ℝ)) + 6 ≤ n := by nlinarith
  exact_mod_cast he

def rawSquare (n m : ℕ) (p : ℕ → ℝ) :=
  ∑ j ∈ range (m+1), 8 * (counts n p j:ℝ) * stepVal m j ^ 2

lemma rawSquare_bounds (hm : 1 ≤ m) (hn : 128*m^2 ≤ n) {p : ℕ → ℝ} (hp : Walk m p) :
    (n:ℝ)*m/2 ≤ rawSquare n m p ∧ rawSquare n m p ≤ 2*(n:ℝ)*m := by
  let f (j : ℕ) := 8*((n:ℝ)/12 * p j)*stepVal m j ^ 2
  have hs : ∑ j ∈ range (m+1), f j = 8*((n:ℝ)/12)*m := by
    rw [← hp.square,Finset.mul_sum]
    exact sum_congr rfl fun j _ => by unfold f; ring
  have hl : ∑ j ∈ range (m+1), f j ≤ rawSquare n m p := by
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (count_bounds hp j).1.le (by norm_num)) (sq_nonneg _)
  have hu : rawSquare n m p ≤ ∑ j ∈ range (m+1), (f j + 8*(m:ℝ)^2) := by
    apply sum_le_sum
    intro j hj
    have hc := mul_le_mul_of_nonneg_right (count_bounds (n := n) hp j).2
      (sq_nonneg (stepVal m j))
    unfold f
    linarith [step_sq j hj]
  rw [sum_add_distrib,hs,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hu
  rw [hs] at hl
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : 128*(m:ℝ)^2 ≤ n := by exact_mod_cast hn
  have he := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg m)
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg m)]

theorem profile (hm : 1 ≤ m) (hn : 128*m^2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ b : ℝ, 0 < b ∧ (m:ℝ)/2 ≤ b^2 ∧ b^2 ≤ 2*m ∧
    ∃ z : State n, Beam z n (fun s => n * (ε/2) * cos (s/b)^m) := by
  obtain ⟨p,hp⟩ := walk_exists m
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hl,hu⟩ := rawSquare_bounds hm hn hp
  let b := √(rawSquare n m p / n)
  have hd : 0 < rawSquare n m p := lt_of_lt_of_le (by positivity) hl
  have hb : 0 < b := Real.sqrt_pos.mpr (div_pos hd hn0)
  have hb2 : b^2 = rawSquare n m p / n := sq_sqrt (div_pos hd hn0).le
  refine ⟨b,hb,?_,?_,?_⟩
  · rw [hb2,le_div_iff₀ hn0]; linarith
  · rw [hb2,div_le_iff₀ hn0]; linarith
  let v (j : ℕ) := stepVal m j / b
  let a (j : ℕ) := (n:ℝ)*(ε/2)*p j/(8*counts n p j)
  have hc (j : ℕ) : 0 < (counts n p j:ℝ) :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (hp.pos j)) (count_bounds hp j).1
  have ha (j : ℕ) : a j ∈ Icc (0:ℝ) (1/2) := by
    have hp0 := hp.pos j
    have hpos := hc j
    constructor
    · unfold a; positivity
    rw [show a j = _ from rfl,div_le_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_right hε' (mul_nonneg hn0.le hp0)
    linarith [(count_bounds (n := n) hp j).1]
  obtain ⟨z,hz⟩ := assemble (counts n p) a v ha (m+1)
  have hs : (∑ j ∈ range (m+1), 8 * (counts n p j:ℝ) * v j ^ 2) = (n:ℝ) := by
    calc
      _ = rawSquare n m p / b^2 := by
        unfold rawSquare v
        rw [sum_div]
        apply sum_congr rfl
        intro j _
        rw [div_pow,mul_div_assoc]
      _ = (n:ℝ) := by rw [hb2]; field_simp
  have ht : (fun s : ℝ => ∑ j ∈ range (m+1), 8 * (counts n p j:ℝ) * a j * cos (s*v j)) =
      (fun s => (n:ℝ)*(ε/2)*cos (s/b)^m) := by
    funext s
    have he := hp.transform (s/b) 0
    simp only [add_zero,cos_zero,mul_one] at he
    rw [← he,mul_sum]
    apply sum_congr rfl
    intro j _
    have hj := hc j
    unfold a v
    rw [show s * (stepVal m j / b) = s/b * stepVal m j by ring]
    field_simp
  rw [hs,ht] at hz
  exact fill hz (counts_space hm hn hp)

end Gases.RingGas
