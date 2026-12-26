module

public import Gases.Clock

@[expose] public section
/-! Compact angle-coordinate flows on the tori of sides 2πN. N = 1 is
the unfolded interval, and N = 2 gives a common finite cover for the square. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory
open scoped ContDiff

def side (N : ℕ) : ℝ := N • (2*π)
abbrev Bundle (N : ℕ) := (AddCircle (side N) × AddCircle (side N)) × AddCircle (2*π)
def proj (N : ℕ) (p : State) : Bundle N := ((p.1.1,p.1.2),p.2)

variable {N : ℕ} {f : State → State} {Φ : ℝ → State → State}
  {F P : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {k t e : ℝ}

lemma proj_onto (N : ℕ) : Function.Surjective (proj N) :=
  (Function.Surjective.prodMap
    (show Function.Surjective (fun x : ℝ => (x : AddCircle (side N))) from
      QuotientAddGroup.mk_surjective)
    QuotientAddGroup.mk_surjective).prodMap QuotientAddGroup.mk_surjective

lemma proj_cont (N : ℕ) : Continuous (proj N) := by
  have hc (p : ℝ) : Continuous (fun x : ℝ => (x : AddCircle p)) := QuotientAddGroup.continuous_mk
  exact (((hc _).comp continuous_fst.fst).prodMk ((hc _).comp continuous_fst.snd)).prodMk
    ((hc _).comp continuous_snd)

lemma proj_open (N : ℕ) : IsOpenMap (proj N) := by
  have ho (p : ℝ) : IsOpenMap (fun x : ℝ => (x : AddCircle p)) := QuotientAddGroup.isOpenMap_coe
  exact ((ho _).prodMap (ho _)).prodMap (ho _)

lemma proj_quot (N : ℕ) : IsQuotientMap (proj N) :=
  (proj_open N).isQuotientMap (proj_cont N) (proj_onto N)

lemma Deck.compatible {E : Type*} {g : State → E} (h : Deck g)
    {x y : State} (eq : proj N x = proj N y) : g x = g y := by
  have rep {p a b : ℝ} (e : (a : AddCircle p) = (b : AddCircle p)) :
      ∃ n : ℤ, n • p = a-b :=
    (AddCircle.coe_eq_zero_iff p).mp (by rw [AddCircle.coe_sub,e,sub_self])
  obtain ⟨i,hi⟩ := rep (congrArg (fun u => u.1.1) eq)
  obtain ⟨j,hj⟩ := rep (congrArg (fun u => u.1.2) eq)
  obtain ⟨r,hr⟩ := rep (congrArg Prod.snd eq)
  have ex := ((h.x.nsmul N).zsmul i).add_period ((h.y.nsmul N).zsmul j)
  have p := ex.add_period (h.dir.zsmul r)
  have he : x-y = i • N • (px,(0:ℝ)) + j • N • (py,(0:ℝ)) + r • ((0:Point),2*π) := by
    change i • (N • (2*π)) = x.1.1 - y.1.1 at hi
    change j • (N • (2*π)) = x.1.2 - y.1.2 at hj
    change r • (2*π) = x.2 - y.2 at hr
    ext <;> simp only [px,py,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,zero_add,add_zero,smul_zero]
    · exact hi.symm
    · exact hj.symm
    · exact hr.symm
  have hv := p y
  rwa [← he,add_sub_cancel] at hv

def representative (N : ℕ) (x : Bundle N) := (proj_onto N x).choose
@[simp] lemma proj_rep (x : Bundle N) : proj N (representative N x) = x :=
  (proj_onto N x).choose_spec
def descend (N : ℕ) (Φ : ℝ → State → State) (s : ℝ) (x : Bundle N) :=
  proj N (Φ s (representative N x))

lemma proj_flow (hf : Deck f) (h : CompleteFlow f Φ)
    (N : ℕ) (s : ℝ) (x : State) :
    descend N Φ s (proj N x) = proj N (Φ s x) := by
  let y := representative N (proj N x)
  have eq : proj N y = proj N x := proj_rep _
  have per : Function.Periodic f (y-x) := by
    intro z
    apply hf.compatible (N := N)
    have add (a b : State) : proj N (a+b) = proj N a + proj N b := by
      simp [proj]
    have sub (a b : State) : proj N (a-b) = proj N a - proj N b := by
      simp [proj]
    rw [add,sub,eq,sub_self,add_zero]
  have e := h.period per s x
  rw [add_sub_cancel] at e
  change proj N (Φ s y) = _
  rw [e]
  simp only [proj,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,
    AddCircle.coe_add,AddCircle.coe_sub,Prod.mk.injEq] at eq ⊢
  simp [eq.1.1,eq.1.2,eq.2]

structure TorusAction {X : Type*} [TopologicalSpace X] (ψ : ℝ → X → X) : Prop where
  start : ∀ x, ψ 0 x = x
  action : ∀ s t x, ψ s (ψ t x) = ψ (s+t) x
  joint : Continuous (fun z : ℝ × X => ψ z.1 z.2)

theorem action_descend (hf : Deck f) (h : CompleteFlow f Φ) (N : ℕ) :
    TorusAction (descend N Φ) := by
  constructor
  · intro x
    simp [descend,h.start]
  · intro s u x
    obtain ⟨p,rfl⟩ := proj_onto N x
    rw [proj_flow hf h,proj_flow hf h,proj_flow hf h,h.action]
  · have q : IsQuotientMap (Prod.map (id : ℝ → ℝ) (proj N)) :=
      (IsOpenMap.id.prodMap (proj_open N)).isQuotientMap
        (continuous_id.prodMap (proj_cont N)) (Function.surjective_id.prodMap (proj_onto N))
    apply q.continuous_iff.mpr
    simp only [Function.comp_def,Prod.map,id_eq,proj_flow hf h]
    exact (proj_cont N).comp h.joint

theorem descended_orbits {Ψ : ℝ → State → State} (d : Data P t e) (hk : 0 < k)
    (hg : CompleteFlow (vector (metricLog P t e) unitRate) Φ)
    (hm : CompleteFlow (vector (metricLog P t e) (physicalRate k)) Ψ)
    (x : Bundle N) : ∃ τ : ℝ → ℝ, Differentiable ℝ τ ∧ (∃ c > (0:ℝ), ∀ s, c ≤ deriv τ s) ∧
        ∀ s, descend N Ψ s x = descend N Φ (τ s) x := by
  obtain ⟨τ,hτ,hl,_,he⟩ := orbit_clock d hk hg hm (representative N x)
  exact ⟨τ,hτ,hl,fun s => congrArg (proj N) (he s)⟩

end Gases.Surface
