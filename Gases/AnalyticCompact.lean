module

public import Gases.AnalyticBounds
public import Gases.AnalyticShapeCone

@[expose] public section
/-! Compactness of complete crossings including Jacobi data. Even in the
zero-depth limit the rescaled crossing has positive duration. -/
noncomputable section
namespace Gases.Approx.Limit
open Set Filter Topology Real
set_option maxHeartbeats 800000
variable {a C c : ℝ} {η : ℕ → ℝ} {f g : Family} {F : Curve}

lemma near_of_error (he : Tendsto η atTop (𝓝 0)) (hg : Near g F)
    (h : ∀ n x, x ∈ I → |f n x - g n x| ≤ η n) : Near f F := by
  intro x hx
  have hh := hg x hx
  have hh' : Tendsto (fun z : ℕ × ℝ => η z.1) (tube x) (𝓝 0) :=
    (he.mono_left U_le).comp tendsto_fst
  rw [Metric.tendsto_nhds] at hh ⊢
  intro ε hp
  filter_upwards [hh (ε/2) (by positivity), hh'.eventually
    (gt_mem_nhds (by positivity : 0 < ε/2)),in_tube hx] with z h₁ h₂ h₃
  rw [Real.dist_eq] at h₁ ⊢
  exact (abs_sub_le _ (g z.1 z.2) _).trans_lt (by linarith [h z.1 z.2 h₃])

lemma Trial.time_lower {ε : ℝ} (s : Trial a C c ε) (h : Parameters a c ε) :
    1 ≤ s.T*hi a C*(4*duration a C) := by
  obtain ⟨m,hm,hw,_⟩ := s.center
  have h₀ : 0 < m := hm.1.lt_of_ne (by
    rintro rfl; linarith [s.start,h.reach.1])
  obtain ⟨x,hx,H⟩ := BG.slope h₀ (fun x hx => s.pos x ⟨hx.1,hx.2.trans hm.2⟩)
  have ix : x ∈ I := ⟨hx.1.le,hx.2.le.trans hm.2⟩
  have hd := duration_pos h.size C
  have ht := s.time
  have hs := speed_pos h.size (s.L x)
  have h₁ : |s.T*speed a (s.L x)*s.u x| ≤ s.T*hi a C*(4*duration a C) := by
    rw [abs_mul,abs_of_pos (mul_pos ht hs)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (s.speed_range h ix).2 ht.le) (s.sizeU h ix)
      (abs_nonneg _) (mul_pos ht (hi_pos h.size C)).le
  rw [H,hw,s.start,sub_zero,abs_div,abs_of_pos h₀] at h₁
  refine le_trans ?_ h₁
  rw [le_div_iff₀ h₀]
  exact le_trans (by linarith [hm.2,h.reach.1]) (neg_le_abs _)

lemma stable_limit (s : ∀ n, Trial a C c (η n)) (h : ∀ n, Parameters a c (η n))
    (he : Tendsto η atTop (𝓝 0))
    (bad : ∀ n, (s n).J 1 * (s n).D 1 ≤ (s n).J 0 * (s n).D 0) : False := by
  let d := pick (fun n => (s n).d)
  let T := pick (fun n => (s n).T)
  let W := take (fun n => (s n).w)
  let A := take (fun n => (s n).u)
  let J := take (fun n => (s n).J)
  let D := take (fun n => (s n).D)
  have ha := (h 0).size
  have hc := (h 0).reach
  have h₀ : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  obtain ⟨hd,depth⟩ : Tendsto (fun n => (s n).d) U (𝓝 d) ∧ d ∈ I :=
    pick_Icc (fun n => Ioc_subset_Icc_self (s n).depth)
  obtain ⟨ht,dur⟩ : Tendsto (fun n => (s n).T) U (𝓝 T) ∧ T ∈ Icc 0 (2*duration a C) :=
    pick_Icc (fun n => ⟨(s n).time.le,(s n).time_bound (h n)⟩)
  have time : 0 < T := by
    have H := ge_of_tendsto ((ht.mul_const (hi a C)).mul_const (4*duration a C))
      (Eventually.of_forall (fun n => (s n).time_lower (h n)))
    exact dur.1.lt_of_ne (by intro eq; rw [← eq,zero_mul,zero_mul] at H; norm_num at H)
  have hw := compactW s h
  have hu := compactU s h
  have hj := compactJ s h
  have hr := compactD s h
  have span (x : ℝ) (hx : x ∈ I) : W x ∈ Icc (-1) c :=
    isClosed_Icc.mem_of_tendsto (hw.point hx)
      (Eventually.of_forall (fun n => (s n).span _ hx))
  have start : W 0 = c := tendsto_nhds_unique (hw.point h₀)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (s n).start.symm)))
  have finish : W 1 = c := tendsto_nhds_unique (hw.point h₁)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (s n).finish.symm)))
  have normal : J 0 ^ 2 + D 0 ^ 2 = 1 :=
    tendsto_nhds_unique (((hj.point h₀).pow 2).add ((hr.point h₀).pow 2))
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (s n).normal.symm)))
  have denom (x : ℝ) (hx : x ∈ Io) : 0 < 1+(1+d*W x) := add_pos_of_pos_of_nonneg
    one_pos (radius_nn depth (span _ (Ioo_subset_Icc_self hx)).1)
  have db (x : ℝ) : Tendsto (fun z : ℕ × ℝ => (s z.1).d) (tube x) (𝓝 d) :=
    hd.comp tendsto_fst
  have tb (x : ℝ) : Tendsto (fun z : ℕ × ℝ => (s z.1).T) (tube x) (𝓝 T) :=
    ht.comp tendsto_fst
  have den : Near (fun n x => 1+(1+(s n).d*(s n).w x)) (fun x => 1+(1+d*W x)) :=
    fun x hx => tendsto_const_nhds.add (tendsto_const_nhds.add ((db x).mul (hw.near x hx)))
  have nl : Near (fun n => (s n).L) (fun x => profile C d (W x)) := by
    refine near_of_error (g := fun n x => profile C (s n).d ((s n).w x)) he ?_
      (fun n => (s n).metric)
    exact fun x hx => tendsto_const_nhds.add
      (tendsto_const_nhds.div (den x hx) (denom x hx).ne')
  have nv : Near (fun n => (s n).V) (fun x => rate d (W x)) := by
    refine near_of_error (g := fun n x => rate (s n).d ((s n).w x))
      (η := fun n => 4*η n) (by simpa using! he.const_mul 4) ?_ (fun n => (s n).slope)
    exact fun x hx => ((hw.near x hx).pow 2).div ((den x hx).pow 2)
      (pow_ne_zero _ (denom x hx).ne')
  have nr : Near (fun n => (s n).R) (fun x => signedK a d (W x)) := by
    refine near_of_error (g := fun n x => signedK a (s n).d ((s n).w x))
      he ?_ (fun n => (s n).curvature)
    exact fun x hx => ((hw.near x hx).const_mul (-8)).div (((den x hx).pow 3).const_mul a)
      (mul_ne_zero ha.ne' (pow_ne_zero _ (denom x hx).ne'))
  have cw : ContinuousOn W Io := hw.cont.mono Ioo_subset_Icc_self
  have cdn : ContinuousOn (fun x => 1+(1+d*W x)) Io :=
    continuousOn_const.add (continuousOn_const.add (continuousOn_const.mul cw))
  have cl : ContinuousOn (fun x => profile C d (W x)) Io :=
    continuousOn_const.add (continuousOn_const.div cdn (fun x hx => (denom x hx).ne'))
  have cv : ContinuousOn (fun x => rate d (W x)) Io :=
    (cw.pow 2).div (cdn.pow 2) (fun x hx => pow_ne_zero _ (denom x hx).ne')
  have cr : ContinuousOn (fun x => signedK a d (W x)) Io :=
    (continuousOn_const.mul cw).div (continuousOn_const.mul (cdn.pow 3))
      (fun x hx => mul_ne_zero ha.ne' (pow_ne_zero _ (denom x hx).ne'))
  have p (x : ℝ) (hx : x ∈ Io) :
      HasDerivAt W (T*speed a (profile C d (W x))*A x) x := by
    refine hw.deriv (g := fun n y => (s n).T*speed a ((s n).L y)*(s n).u y)
      (D := fun y => T*speed a (profile C d (W y))*A y) ?_ ?_ (fun n => (s n).pos) hx
    · exact fun y hy => ((tb y).mul ((((nl y hy).const_mul (-2)).rexp.const_mul 2).div_const a)).mul
        (hu.near y hy)
    exact (continuousOn_const.mul ((continuousOn_const.mul
      (continuousOn_const.mul cl).rexp).div_const a)).mul (hu.cont.mono Ioo_subset_Icc_self)
  have m (x : ℝ) (hx : x ∈ Io) : HasDerivAt A (T*rate d (W x)) x :=
    hu.deriv (g := fun n y => (s n).T*(s n).V y) (D := fun y => T*rate d (W y))
      (fun y hy => (tb y).mul (nv y hy)) (continuousOn_const.mul cv) (fun n => (s n).mom) hx
  have field (x : ℝ) (hx : x ∈ Io) : BG.Field (fun z => curvature a C d T (W z)) J D x := by
    refine ⟨hj.deriv hr.near (hr.cont.mono Ioo_subset_Icc_self) (fun n => (s n).jacobi) hx,?_⟩
    refine hr.deriv (g := fun n y => -((s n).T^2*exp (-2*(s n).L y)*(s n).R y*(s n).J y))
      (D := fun y => -(curvature a C d T (W y)*J y)) ?_ ?_ (fun n => (s n).response) hx
    · exact fun y hy => (((((tb y).pow 2).mul ((nl y hy).const_mul (-2)).rexp).mul
        (nr y hy)).mul (hj.near y hy)).neg
    exact (((continuousOn_const.mul (continuousOn_const.mul cl).rexp).mul cr).mul
      (hj.cont.mono Ioo_subset_Icc_self)).neg
  let lim : Exact a C c := ⟨d,T,W,A,J,D,ha,hc,depth,time,span,start,finish,
    hw.cont,hu.cont,hj.cont,hr.cont,p,m,field,normal⟩
  exact lim.strict.not_ge (le_of_tendsto_of_tendsto ((hj.point h₁).mul (hr.point h₁))
    ((hj.point h₀).mul (hr.point h₀)) (Eventually.of_forall bad))

theorem stable (ha : 0 < a) (hc : c ∈ Ioc (0:ℝ) 1) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/100 ∧ ∀ s : Trial a C c ε, s.J 0*s.D 0 < s.J 1*s.D 1 := by
  by_contra! h
  let η := fun n : ℕ => min (1/100 : ℝ) (1/(n+1 : ℝ))
  have he : Tendsto η atTop (𝓝 0) := by
    simpa [η] using! (tendsto_const_nhds (x := (1/100:ℝ))).min
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs using fun n => h (η n) (by unfold η; positivity) (min_le_left _ _)
  exact stable_limit s (fun n => ⟨ha,hc,(min_le_left _ _).trans (by norm_num)⟩) he hs

end Gases.Approx.Limit

