module

public import Gases.AnalyticTrial

@[expose] public section
/-! A uniform rescaled crossing-time bound obtained from the scalar radial
equations. It does not divide by the grazing angle. -/
noncomputable section
namespace Gases.Approx.Limit
open Set Filter Topology Real
set_option maxHeartbeats 600000
variable {a C c ε : ℝ}

def jump (a C : ℝ) := min (1/40) (1/(2*hi a C))
def duration (a C : ℝ) := 1 + 2/(lo a C * jump a C)
lemma jump_pos (ha : 0 < a) (C : ℝ) : 0 < jump a C := by
  have := hi_pos ha C
  unfold jump; positivity
lemma duration_ge (ha : 0 < a) (C : ℝ) : 1 ≤ duration a C :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (mul_pos (lo_pos ha _) (jump_pos ha _)).le)
lemma duration_pos (ha : 0 < a) (C : ℝ) : 0 < duration a C :=
  one_pos.trans_le (duration_ge ha C)

private lemma one_side {T b : ℝ} {w u X V : Curve}
    (ha : 0 < a) (ht : 0 < T)
    (w0 : w 0 = -1) (u0 : u 0 = 0)
    (hw : ∀ x ∈ Icc 0 b, |w x| ≤ 1) (hu : MonotoneOn u (Icc 0 b))
    (hX : ∀ x ∈ Icc 0 b, lo a C ≤ X x ∧ X x ≤ hi a C)
    (hV : ∀ x ∈ Icc 0 b, w x ^ 2/10 ≤ V x)
    (pw : ∀ x ∈ Icc 0 b, HasDerivAt w (T*X x*u x) x)
    (pu : ∀ x ∈ Icc 0 b, HasDerivAt u (T*V x) x) :
    T*b ≤ duration a C := by
  let z := 1/T
  have hz : 0 < z := by unfold z; positivity
  have he : T*z = 1 := mul_one_div_cancel ht.ne'
  rcases le_or_gt b z with h|h
  · exact (mul_le_mul_of_nonneg_left h ht.le).trans (he.trans_le (duration_ge ha C))
  have hz' : z ∈ Icc 0 b := ⟨hz.le,h.le⟩
  have h0 : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hz.le.trans h.le⟩
  have lower : jump a C ≤ u z := by
    obtain ⟨x,hx,H⟩ := BG.slope hz (fun t ht => pu t ⟨ht.1,ht.2.trans h.le⟩)
    have hx' : x ∈ Icc 0 b := ⟨hx.1.le,hx.2.le.trans h.le⟩
    rw [u0,sub_zero,sub_zero,eq_div_iff hz.ne',mul_right_comm,he,one_mul] at H
    rcases le_or_gt (w x) (-1/2) with small|large
    · exact (min_le_left _ _).trans (by nlinarith [hV x hx'])
    obtain ⟨y,hy,H'⟩ := BG.slope hx.1 (fun t ht => pw t ⟨ht.1,ht.2.trans hx'.2⟩)
    have hy' : y ∈ Icc 0 b := ⟨hy.1.le,hy.2.le.trans hx'.2⟩
    have hu' : 0 ≤ u y := u0 ▸ hu h0 hy' hy.1.le
    have hu'' := hu hy' hz' (hy.2.trans hx.2).le
    have hl := (lo_pos ha C).trans_le (hX y hy').1
    have he' : (w x + 1) = T*x*(X y * u y) := by
      rw [w0,sub_zero,eq_div_iff hx.1.ne'] at H'
      linarith
    have H₁ : T*x * (X y * u y) ≤ 1*(hi a C * u z) :=
      mul_le_mul ((mul_le_mul_of_nonneg_left hx.2.le ht.le).trans_eq he)
        (mul_le_mul (hX y hy').2 hu'' hu' (hi_pos ha C).le) (by positivity) zero_le_one
    exact (min_le_right _ _).trans ((div_le_iff₀
      (mul_pos (by norm_num : (0:ℝ)<2) (hi_pos ha C))).mpr (by linarith))
  obtain ⟨x,hx,H⟩ := BG.slope h (fun t ht => pw t ⟨hz.le.trans ht.1,ht.2⟩)
  have hx' : x ∈ Icc 0 b := ⟨hz.le.trans hx.1.le,hx.2.le⟩
  have hm := lower.trans (hu hz' hx' hx.1.le)
  have H' := mul_le_mul (hX x hx').1 hm (jump_pos ha C).le
    ((lo_pos ha C).le.trans (hX x hx').1)
  have Hb := mul_le_mul_of_nonneg_left H' (mul_pos ht (sub_pos.mpr h)).le
  rw [eq_div_iff (sub_pos.mpr h).ne'] at H
  have key : (T*b - 1) * (lo a C * jump a C) ≤ 2 := by
    have w₁ := (abs_le.mp (hw b ⟨hz.le.trans h.le,le_rfl⟩)).2
    have w₂ := (abs_le.mp (hw z hz')).1
    linarith only [Hb,H,w₁,w₂,congrArg (fun v => v*(lo a C*jump a C)) he]
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ (mul_pos (lo_pos ha C) (jump_pos ha C))).mpr key)

lemma Trial.time_bound (s : Trial a C c ε) (h : Parameters a c ε) : s.T ≤ 2*duration a C := by
  obtain ⟨m,hm,hw,hu⟩ := s.center
  have plus (t : ℝ) (ht : t ∈ Icc 0 (1-m)) : m+t ∈ I :=
    ⟨by linarith [hm.1,ht.1],by linarith [ht.2]⟩
  have minus (t : ℝ) (ht : t ∈ Icc 0 m) : m-t ∈ I :=
    ⟨by linarith [ht.2],by linarith [ht.1,hm.2]⟩
  have l : s.T*(1-m) ≤ duration a C := by
    refine one_side (w := fun t => s.w (m+t)) (u := fun t => s.u (m+t))
      (X := fun t => speed a (s.L (m+t))) (V := fun t => s.V (m+t))
      h.size s.time (by simpa using! hw) (by simpa using! hu)
      (fun t ht => abs_le_one h.reach.2 (s.span _ (plus t ht)))
      (fun x hx y hy hxy => s.u_inc h (plus x hx) (plus y hy) (by linarith))
      (fun t ht => s.speed_range h (plus t ht))
      (fun t ht => (s.rangeV _ (plus t ht)).1) ?_ ?_
    · intro t ht
      simpa [Function.comp_def] using! (s.pos _ (plus t ht)).comp t ((hasDerivAt_id' t).const_add m)
    intro t ht
    simpa [Function.comp_def] using! (s.mom _ (plus t ht)).comp t ((hasDerivAt_id' t).const_add m)
  have r : s.T*m ≤ duration a C := by
    refine one_side (w := fun t => s.w (m-t)) (u := fun t => -s.u (m-t))
      (X := fun t => speed a (s.L (m-t))) (V := fun t => s.V (m-t))
      h.size s.time (by simpa using! hw) (by simp [hu])
      (fun t ht => abs_le_one h.reach.2 (s.span _ (minus t ht)))
      (fun x hx y hy hxy => neg_le_neg (s.u_inc h (minus y hy) (minus x hx) (by linarith)))
      (fun t ht => s.speed_range h (minus t ht))
      (fun t ht => (s.rangeV _ (minus t ht)).1) ?_ ?_
    · intro t ht
      simpa [Function.comp_def] using! (s.pos _ (minus t ht)).comp t ((hasDerivAt_id' t).const_sub m)
    intro t ht
    simpa [Function.comp_def] using! ((s.mom _ (minus t ht)).comp t ((hasDerivAt_id' t).const_sub m)).neg
  linarith

end Gases.Approx.Limit

