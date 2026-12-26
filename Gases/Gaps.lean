module

public import Gases.Recurrence

@[expose] public section
/-! Sublinear gaps between visits to a measurable set. The tail of the
first return time has finite sum by a finite form of Kac's argument.
Borel–Cantelli applied to arithmetic progressions then controls every
sufficiently late gap, with an arbitrarily small relative error. -/
noncomputable section
namespace Gases.Returns
open MeasureTheory Set Real Topology Filter Function
open scoped ENNReal

variable {X : Type*} {T : X → X} {U : Set X}

/-- A visit followed by at least n consecutive missed visits. -/
def delay (T : X → X) (U : Set X) (n : ℕ) :=
  {x | x ∈ U ∧ ∀ j : ℕ, 0 < j → j ≤ n → T^[j] x ∉ U}

lemma delay_disjoint (T : X → X) (U : Set X) (N : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
      (fun n => T^[N-n] ⁻¹' delay T U n) := by
  have H (i j : ℕ) (h : i < j) (hj : j < N) :
      Disjoint (T^[N-i] ⁻¹' delay T U i) (T^[N-j] ⁻¹' delay T U j) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    apply hy.2 (j-i) (by omega) (by omega)
    rw [← iterate_add_apply,show j-i+(N-j) = N-i by omega]
    exact hx.1
  intro i hi j hj hij
  simp only [Finset.mem_coe,Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact H i j h hj
  · exact (H j i h hi).symm

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma delay_meas (ht : Measurable T) (hu : MeasurableSet U) (n : ℕ) :
    MeasurableSet (delay T U n) := by
  change MeasurableSet (U ∩ {x | ∀ j : ℕ, 0 < j → j ≤ n → T^[j] x ∉ U})
  apply hu.inter
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => hu.compl.preimage (ht.iterate j)

omit [IsFiniteMeasure μ] in
theorem delay_tsum (ht : MeasurePreserving T μ μ) (hu : MeasurableSet U) :
    (∑' n, μ (delay T U n)) ≤ μ univ := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  have hm (n : ℕ) := delay_meas ht.measurable hu n
  have he (n : ℕ) := (ht.iterate (N-n)).measure_preimage (hm n).nullMeasurableSet
  calc
    _ = ∑ n ∈ Finset.range N, μ (T^[N-n] ⁻¹' delay T U n) :=
      Finset.sum_congr rfl fun n _ => (he n).symm
    _ = μ (⋃ n ∈ Finset.range N, T^[N-n] ⁻¹' delay T U n) :=
      (measure_biUnion_finset (delay_disjoint T U N) fun n _ =>
        (hm n).preimage (ht.iterate (N-n)).measurable).symm
    _ ≤ _ := measure_mono (subset_univ _)

theorem delay_eventually (ht : MeasurePreserving T μ μ) (hu : MeasurableSet U) :
    ∀ᵐ x ∂μ, ∀ m i : ℕ, ∀ᶠ k : ℕ in atTop, T^[m*k+i] x ∉ delay T U k := by
  simp only [ae_all_iff]
  intro m i
  apply ae_eventually_notMem (s := fun k => T^[m*k+i] ⁻¹' delay T U k)
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (measure_lt_top μ univ)
  simp_rw [fun k => (ht.iterate (m*k+i)).measure_preimage
    (delay_meas ht.measurable hu k).nullMeasurableSet]
  exact delay_tsum ht hu

omit [MeasurableSpace X] in
lemma late_visit {x : X} {d : ℝ} (hd : 0 < d)
    (hv : ∀ n : ℕ, d * n ≤ visits T U x n) (N : ℕ) :
    ∃ n ≥ N, T^[n] x ∈ U := by
  by_contra! h
  have E (n : ℕ) : visits T U x (N+n) = visits T U x N := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc,visits_succ,ih,indicator_of_notMem (h _ (Nat.le_add_right _ _)),
        add_zero]
  obtain ⟨n,hn⟩ := exists_nat_gt (visits T U x N / d)
  have he := hv (N+n)
  rw [E,Nat.cast_add] at he
  nlinarith [(div_lt_iff₀ hd).mp hn,show 0 ≤ (N:ℝ) from Nat.cast_nonneg _]

omit [MeasurableSpace X] in
lemma next_visit {x : X} {m : ℕ} (hm : 0 < m)
    (h : ∀ i : ℕ, ∀ᶠ k : ℕ in atTop, T^[m*k+i] x ∉ delay T U k) :
    ∀ᶠ n : ℕ in atTop, T^[n] x ∈ U → ∃ j : ℕ, 0 < j ∧ j*m ≤ n ∧ T^[n+j] x ∈ U := by
  have ha : ∀ᶠ k : ℕ in atTop, ∀ i ∈ Finset.range m, T^[m*k+i] x ∉ delay T U k :=
    (eventually_all_finset _).mpr fun i _ => h i
  obtain ⟨K,hK⟩ := eventually_atTop.1 ha
  filter_upwards [eventually_ge_atTop (K*m)] with n hn
  intro hu
  have H := hK (n/m) ((Nat.le_div_iff_mul_le hm).mpr hn) (n%m)
    (Finset.mem_range.mpr (Nat.mod_lt n hm))
  rw [Nat.div_add_mod] at H
  by_contra! hb
  apply H
  refine ⟨hu,fun j hj hle => ?_⟩
  rw [← iterate_add_apply,add_comm]
  exact hb j hj ((Nat.mul_le_mul_right _ hle).trans (Nat.div_mul_le_self _ _))

theorem gaps (ht : MeasurePreserving T μ μ) (hu : MeasurableSet U) :
    ∀ᵐ x ∂μ, x ∈ U → ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in atTop,
      ∃ n : ℕ, T^[n] x ∈ U ∧ (n : ℝ) ≤ s ∧ s - n ≤ ε * s := by
  classical
  filter_upwards [delay_eventually ht hu,frequency ht hu] with x hx hf
  intro xu ε hε
  obtain ⟨d,hd,hv⟩ := hf xu
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hm' : 0 < m := by exact_mod_cast (div_pos one_pos hε).trans hm
  obtain ⟨K,hK⟩ := eventually_atTop.1 (next_visit hm' (hx m))
  obtain ⟨N,hN,hr⟩ := late_visit hd hv K
  filter_upwards [eventually_ge_atTop (N:ℝ)] with s hs
  have hp := (Nat.cast_nonneg N).trans hs
  let P (n : ℕ) := T^[n] x ∈ U
  let n := Nat.findGreatest P ⌊s⌋₊
  have hs' : N ≤ ⌊s⌋₊ := (Nat.le_floor_iff hp).mpr hs
  have hns : (n : ℝ) ≤ s := (Nat.le_floor_iff hp).mp (Nat.findGreatest_le (P := P) _)
  have hn : N ≤ n := Nat.le_findGreatest (P := P) hs' hr
  have hvn : T^[n] x ∈ U := Nat.findGreatest_spec (P := P) hs' hr
  refine ⟨n,hvn,hns,?_⟩
  obtain ⟨j,hj,hjm,hjv⟩ := hK n (hN.trans hn) hvn
  have hsj : s < ((n+j : ℕ) : ℝ) := by
    by_contra! h
    exact Nat.findGreatest_is_greatest (P := P) (n := ⌊s⌋₊) (k := n+j)
      (Nat.lt_add_of_pos_right hj) ((Nat.le_floor_iff hp).mpr h) hjv
  rw [Nat.cast_add] at hsj
  have hle : (j:ℝ) * m ≤ n := by exact_mod_cast hjm
  have he : (j:ℝ) ≤ ε * s := calc
    _ = (j:ℝ)*1 := (mul_one _).symm
    _ ≤ (j:ℝ)*(m*ε) := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hε).mp hm).le (by positivity)
    _ = (j:ℝ)*m*ε := (mul_assoc _ _ _).symm
    _ ≤ s*ε := mul_le_mul_of_nonneg_right (hle.trans hns) hε.le
    _ = _ := mul_comm _ _
  linarith

end Gases.Returns
