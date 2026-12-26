module

public import Gases.New.MaxwellResidual

@[expose] public section
/-! Composition rules for finite particle groups with an exact force
profile and a bound on all dual observations along their free orbits. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {n m : ℕ} {E E' d d' : ℝ} {A A' : ℝ → ℝ} {H H' : Probe → ℝ → ℝ}

def score (z : State n) (F : Probe) (t : ℝ) :=
  ∑ i, F.eval (((z.1 i + t*z.2 i:ℝ):Angle),z.2 i)

def Block (n : ℕ) (E : ℝ) (A : ℝ → ℝ) (H : Probe → ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ z : State n, Beam z E A ∧ ∀ F t, |score z F t - H F t| ≤ d

lemma Block.add (h : Block n E A H d) (h' : Block m E' A' H' d') :
    Block (n+m) (E+E') (fun t => A t + A' t) (fun F t => H F t + H' F t) (d+d') := by
  obtain ⟨z,hz,h₁⟩ := h
  obtain ⟨y,hy,h₂⟩ := h'
  refine ⟨join z y,hz.joined hy,fun F t => ?_⟩
  have he : score (join z y) F t = score z F t + score y F t :=
    join_sum z y (fun x v => F.eval (((x+t*v:ℝ):Angle),v))
  rw [he,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h₁ _ _) (h₂ _ _))

lemma Block.weaken (h : Block n E A H d) (he : ∀ F t, d + |H F t - H' F t| ≤ d') :
    Block n E A H' d' := by
  obtain ⟨z,hz,hh⟩ := h
  exact ⟨z,hz,fun F t => (abs_sub_le _ (H F t) _).trans
    ((add_le_add (hh _ _) le_rfl).trans (he F t))⟩

lemma Block.nil : Block 0 0 (fun _ => 0) (fun _ _ => 0) 0 := by
  refine ⟨0,?_,by simp [score]⟩
  constructor <;> simp [momentum,raw]

lemma Block.copies (h : Block n E A H d) (k : ℕ) :
    Block (n*k) (k*E) (fun t => k*A t) (fun F t => k*H F t) (k*d) := by
  induction k with
  | zero => simpa using! Block.nil
  | succ k ih =>
    convert! ih.add h using 1
    · push_cast; ring
    · funext; push_cast; ring
    · funext; push_cast; ring
    · push_cast; ring

lemma Block.sum {ι : Type*} (s : Finset ι) {N : ι → ℕ} {K δ : ι → ℝ}
    {B : ι → ℝ → ℝ} {L : ι → Probe → ℝ → ℝ}
    (h : ∀ i ∈ s, Block (N i) (K i) (B i) (L i) (δ i)) :
    Block (∑ i ∈ s, N i) (∑ i ∈ s, K i) (fun t => ∑ i ∈ s, B i t)
      (fun F t => ∑ i ∈ s, L i F t) (∑ i ∈ s, δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! Block.nil
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

def quad (a v : ℝ) : State 4 :=
  (![a+π/4,a-π/4,-a+π/4,-a-π/4],fun _ => v)

lemma quad_score (a v : ℝ) (F : Probe) (t : ℝ) :
    score (quad a v) F t = 4*rack (stream F t v) a := by
  simp only [score,quad,Fin.sum_univ_four,rack,stream]
  simp
  ring

lemma quad_raw (a v k s θ : ℝ) :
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


lemma squad (x v : ℝ) : Block 8 (8*v^2) (fun t => 8*cos x*cos (π/4)*cos (t*v))
    (fun F t => 8*duo F t v x) 0 := by
  have he : cos (2*(π/4)) = 0 := by rw [show 2*(π/4) = π/2 by ring,cos_pi_div_two]
  refine ⟨join (quad x v) (quad x (-v)),?_,?_⟩
  · constructor
    · exact (join_sum (quad x v) (quad x (-v)) (fun _ v => v)).trans (by simp [quad])
    · exact (join_sum (quad x v) (quad x (-v)) (fun _ v => v^2)).trans (by simp [quad]; ring)
    · intro s θ
      rw [raw_join,quad_raw,quad_raw,one_mul,one_mul,one_mul,mul_neg,← sub_eq_add_neg]
      linear_combination 4 * cos x * cos (π/4) * polar_pair θ (s*v)
    · intro s θ
      rw [raw_join,quad_raw,quad_raw,he]
      ring
  · intro F t
    have hh : score (join (quad x v) (quad x (-v))) F t =
        score (quad x v) F t + score (quad x (-v)) F t :=
      join_sum _ _ (fun x v => F.eval (((x+t*v:ℝ):Angle),v))
    rw [hh,quad_score,quad_score]
    simp only [duo]
    rw [show ∀ x y : ℝ, 4*x+4*y-8*((x+y)/2)=0 by intros; ring,abs_zero]

lemma squads (k : ℕ) (x v : ℝ) :
    Block (8*k) (8*(k:ℝ)*v^2) (fun t => 8*((k:ℝ)*cos x)*cos (π/4)*cos (t*v))
      (fun F t => 8*((k:ℝ)*duo F t v x)) 0 := by
  convert! (squad x v).copies k using 1
  · ring
  · funext; ring
  · funext; ring
  · ring

lemma roster (s : Finset ℕ) (k : ℕ → ℕ) (x : ℕ → ℝ) (v : ℝ) :
    Block (8*∑ i ∈ s, k i) (8*((∑ i ∈ s,k i : ℕ):ℝ)*v^2)
      (fun t => 8*(∑ i ∈ s,(k i:ℝ)*cos (x i))*cos (π/4)*cos (t*v))
      (fun F t => 8*∑ i ∈ s,(k i:ℝ)*duo F t v (x i)) 0 := by
  have h := Block.sum s (fun i _ => squads (k i) (x i) v)
  simp only [Nat.cast_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_const_zero] at h ⊢
  exact h

end Gases.RingGas.Maxwell
