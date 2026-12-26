module

public import Gases.AnalyticConstruction
public import Gases.Hessian

@[expose] public section
/-! Quantitative estimates from matching second jets. The radial projection
is Euclidean and the constants are independent of the chosen lift. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig
open scoped ContDiff
set_option maxHeartbeats 600000
variable {a D B ε : ℝ} {F : Point → ℝ} {p b : Point}

private lemma radius_distance (ha : 0 < a) (hu : a ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    |√r - √a| ≤ |r/a - 1| := by
  have ha' := sq_sqrt ha.le
  have hr' := sq_sqrt hr
  have hh : a ≤ √r+√a := by nlinarith [sqrt_nonneg r,sqrt_nonneg a]
  rw [div_sub_one ha.ne',abs_div,abs_of_pos ha,le_div_iff₀ ha]
  calc
    _ ≤ |√r-√a| * (√r+√a) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ = _ := by
      nth_rw 1 [← abs_of_pos (ha.trans_le hh)]
      rw [← abs_mul,mul_comm,← sq_sub_sq,hr',ha']

lemma project (ha : 0 < a) (hu : a ≤ 1) (j : Index) (p : Point) :
    ∃ b, r j b = a ∧ ‖p-b‖ ≤ |r j p/a-1| := by
  let R := √(r j p)
  let ρ := √a
  let c : Point := (cx j,cy j)
  have he : ∃ v : Point, v.1^2+v.2^2 = 1 ∧ p = c + R • v := by
    have hr : R^2 = r j p := sq_sqrt (r_nn j p)
    by_cases hz : R = 0
    · have h : p = c := by
        unfold r at hr
        apply Prod.ext
        · change p.1 = cx j; nlinarith [sq_nonneg (p.2-cy j)]
        change p.2 = cy j; nlinarith [sq_nonneg (p.1-cx j)]
      exact ⟨(1,0),by norm_num,by simp [hz,h]⟩
    refine ⟨((p.1-cx j)/R,(p.2-cy j)/R),?_,?_⟩
    · dsimp; rw [div_pow,div_pow,← add_div,div_eq_one_iff_eq (pow_ne_zero 2 hz)]; exact hr.symm
    ext <;> simp [c,mul_div_cancel₀ _ hz]
  obtain ⟨v,hv,hp⟩ := he
  have hv' : ‖v‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨by nlinarith [sq_abs v.1,sq_nonneg v.2],by nlinarith [sq_abs v.2,sq_nonneg v.1]⟩
  refine ⟨c+ρ • v,?_,?_⟩
  · simp only [r,c,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      add_sub_cancel_left,mul_pow,← mul_add,hv,mul_one,ρ,sq_sqrt ha.le]
  have hsub : p - (c+ρ • v) = (R-ρ) • v := by rw [hp,add_sub_add_left_eq_sub,sub_smul]
  rw [hsub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv').trans (radius_distance ha hu (r_nn _ _))

def axis (i : Bool) : Point := if i then e₁ else e₂

lemma line_bound (hf : Reg F) (_hb : 0 ≤ B) (hz : F b = 0)
    (hp : ‖p-b‖ ≤ D) (hl : ∀ z, ‖z-b‖ ≤ D → ∀ i, |dir (axis i) F z| ≤ B) :
    |F p| ≤ 2*D*B := by
  let q := p-b
  obtain ⟨x,hx,he⟩ := BG.slope (by norm_num : (0:ℝ) < 1)
    (fun x _ => has_dir hf q b x)
  simp only [one_smul,zero_smul,add_zero,sub_zero,div_one,hz] at he
  have hq : b + q = p := add_sub_cancel _ _
  rw [hq] at he
  let z := b+x • q
  have hz' : ‖z-b‖ ≤ D := by
    unfold z
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2.le).trans hp
  have he' : q = q.1 • axis true + q.2 • axis false := by ext <;> simp [axis,e₁,e₂]
  have hp' : |q.1| ≤ D ∧ |q.2| ≤ D := by
    change ‖q‖ ≤ D at hp
    rwa [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hp
  have eq : F p = q.1*dir (axis true) F z + q.2*dir (axis false) F z := by
    rw [dir_eq hf,dir_eq hf]
    change fderiv ℝ F z q = F p at he
    rw [← he]
    exact (congrArg (fderiv ℝ F z) he').trans (by rw [map_add,map_smul,map_smul];rfl)
  rw [eq]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,show 2*D*B = D*B + D*B by ring]
  exact add_le_add (mul_le_mul hp'.1 (hl z hz' true) (abs_nonneg _) (by linarith [abs_nonneg q.1,hp'.1]))
    (mul_le_mul hp'.2 (hl z hz' false) (abs_nonneg _) (by linarith [abs_nonneg q.2,hp'.2]))

structure Third (F : Func) (ε : ℝ) : Prop where
  bound : ∀ i j k, ∀ p : Point, |dir (axis k) (dir (axis j) (dir (axis i) F)) p| ≤ ε

theorem vanishing_third {U : ℕ → Func} (h : Vanishes U) (he : 0 < ε) :
    ∀ᶠ n in atTop, Third (U n) ε := by
  have H : ∀ᶠ n in atTop, ∀ i j k, ∀ p, |jet [axis i,axis j,axis k] (U n) p| < ε :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => h _ _ he
  filter_upwards [H] with n hn using ⟨fun i j k p => (hn i j k p).le⟩

lemma taylor (hf : Reg F) (he : 0 < ε) (hd : Third F ε)
    (hz : F b = 0 ∧ (∀ v, dir v F b = 0) ∧ ∀ v w, dir w (dir v F) b = 0)
    (hp : ‖p-b‖ ≤ D) :
    |F p| ≤ 8*ε*D^3 ∧ (∀ i, |dir (axis i) F p| ≤ 4*ε*D^2) ∧
    ∀ i j, |dir (axis j) (dir (axis i) F) p| ≤ 2*ε*D := by
  have hn := (norm_nonneg _).trans hp
  have second (i j : Bool) (z : Point) (hu : ‖z-b‖ ≤ D) :
      |dir (axis j) (dir (axis i) F) z| ≤ 2*ε*D :=
    (line_bound (dir_reg (dir_reg hf _) _) he.le (hz.2.2 _ _) hu
      (fun z _ k => hd.bound i j k z)).trans_eq (by ring)
  have first (i : Bool) (z : Point) (hu : ‖z-b‖ ≤ D) :
      |dir (axis i) F z| ≤ 4*ε*D^2 :=
    (line_bound (dir_reg hf _) (by positivity : 0 ≤ 2*ε*D) (hz.2.1 _) hu
      (fun z hz' j => second i j z hz')).trans_eq (by ring)
  exact ⟨(line_bound hf (by positivity : 0 ≤ 4*ε*D^2) hz.1 hp
    (fun z hz' i => first i z hz')).trans_eq (by ring),fun i => first i p hp,
    fun i j => second i j p hp⟩

end Gases.Approx.Grid

