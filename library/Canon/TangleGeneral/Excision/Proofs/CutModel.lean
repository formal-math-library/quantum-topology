import Canon.Other.Proofs.HigherCategory.Bordism.Interval
import Canon.TangleGeneral.Continuous.Proofs.Selection
import Canon.TangleGeneral.Local.Proofs.Deformations

/-!
# Models of members which may be cut

A cut model is a kind of members of families of bordisms in `N` directions of times, possibly
with more data on their points, which can be given new intervals: the data are kept on the points
inside the new box.  Its families over simplices form a diagram of spaces, whose maps select
intervals and whose spaces have pullbacks along all continuous maps of parameters.

## Main definitions

* `TangleGeneral.Excision.regridMember lo hi μ`: the part of a member in a new box.
* `TangleGeneral.Excision.CutModel n N`: models of members which may be cut.
* `TangleGeneral.Excision.CutModel.diagram`: the diagram of families of a model.
* `TangleGeneral.Excision.CutModel.intervals`: the intervals of a family in one direction.
* `TangleGeneral.Excision.CutModel.pullbacks`: pullbacks of families.

## Main results

* `TangleGeneral.Excision.isMemberFamily_regridMember`: new intervals on families of members.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision

variable {n N m : ℕ} {K K' K'' : Fin N → ℕ} {P : Type} [TopologicalSpace P]

/-- The points with times strictly inside the outer ends of intervals. -/
def timesInside (lo hi : ∀ i, Fin (K i + 1) → ℝ) : Set (Canon.Bordism.Ambient N) :=
  {e | ∀ i, e.2 i ∈ Ioo (lo i 0) (hi i (Fin.last _))}

/-- The points inside form an open set. -/
theorem isOpen_timesInside (lo hi : ∀ i, Fin (K i + 1) → ℝ) : IsOpen (timesInside lo hi) := by
  simp only [timesInside, ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage ((continuous_apply i).comp continuous_snd)

/-- The part of a member in a new box, with the new intervals. -/
def regridMember (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : FamilyMember N m K) :
    FamilyMember N m K' where
  lo := lo
  hi := hi
  part β := μ.part β ∩ timesInside lo hi

/-- New intervals inside the boxes, at which the members submerse, make a family of members. -/
theorem isMemberFamily_regridMember {v : P → FamilyMember N m K} (hv : IsMemberFamily n v)
    (J : ParamGrid K' P) (hbox : ∀ i s, (v s).lo i 0 ≤ J.lo i 0 s ∧
      J.hi i (Fin.last _) s ≤ (v s).hi i (Fin.last _))
    (hreg : ∀ s β, ∀ e ∈ (v s).part β, e ∈ timesInside (J.lo · · s) (J.hi · · s) → ∀ i j,
      e.2 i ∈ Icc (J.lo i j s) (J.hi i j s) →
        SurjectsOntoTimesFrom (Submodule.span ℝ (tangentConeAt ℝ ((v s).part β) e)) i) :
    IsMemberFamily n fun s ↦ regridMember (J.lo · · s) (J.hi · · s) (v s) := by
  obtain ⟨F, rfl⟩ := hv
  have hB : IsOpen (paramTime (d := N) (P := P) ⁻¹' J.box) :=
    (TangleGeneral.Continuous.isOpen_paramBox J).preimage continuous_paramTime
  refine ⟨⟨J, fun β ↦ F.part β ∩ paramTime ⁻¹' J.box, fun β ↦ ?_, fun β γ h ↦
    (F.disjoint h).mono inter_subset_left inter_subset_left⟩, rfl⟩
  obtain ⟨M, hM⟩ := F.isFamily β
  refine ⟨M, ⟨fun _ hp ↦ hp.2, fun p hp ↦ hM.eq_zero p hp.1, ?_, fun p hp hb ↦ ⟨?_, hb⟩,
    hM.bounded.subset (image_mono inter_subset_left), fun p hp i j hj ↦ ?_⟩⟩
  · exact IsFibrewiseSubmanifold.of_local fun q hq ↦ ⟨_, paramIncl M ⁻¹' (paramTime ⁻¹' J.box),
      hM.isFibrewiseSubmanifold, hq.1, hB.preimage (continuous_paramIncl M), hq.2,
      fun q' hq' ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq'⟩⟩⟩
  · exact hM.isClosed p (closure_mono inter_subset_left hp) fun i ↦
      ⟨(hbox i p.2).1.trans_lt (hb i).1, (hb i).2.trans_le (hbox i p.2).2⟩
  · have h := hreg p.2 β p.1 hp.1 hp.2 i j hj
    rwa [← tangentConeAt_inter_nhds ((isOpen_timesInside (J.lo · · p.2) (J.hi · · p.2)).mem_nhds
      (show p.1 ∈ timesInside (J.lo · · p.2) (J.hi · · p.2) from hp.2))] at h

/-- A model of members which may be cut: kinds of members of families of bordisms in `N`
directions, with families, pullbacks and new intervals. -/
structure CutModel (n N : ℕ) where
  /-- The members over each multi-index. -/
  Member : (Fin N → ℕ) → Type
  /-- The underlying member. -/
  base : ∀ {K : Fin N → ℕ}, Member K → FamilyMember N 1 K
  /-- The continuous families. -/
  IsFamily : ∀ {K : Fin N → ℕ} {P : Type} [TopologicalSpace P], (P → Member K) → Prop
  isMemberFamily : ∀ {K : Fin N → ℕ} {P : Type} [TopologicalSpace P] {v : P → Member K},
    IsFamily v → IsMemberFamily n fun s ↦ base (v s)
  isFamily_comp : ∀ {K : Fin N → ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    {v : P → Member K}, IsFamily v → ∀ φ : C(Q, P), IsFamily (v ∘ φ)
  /-- The part of a member in a new box, with the new intervals. -/
  regrid : ∀ {K K' : Fin N → ℕ}, (∀ i, Fin (K' i + 1) → ℝ) → (∀ i, Fin (K' i + 1) → ℝ) →
    Member K → Member K'
  base_regrid : ∀ {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : Member K),
    base (regrid lo hi μ) = regridMember lo hi (base μ)
  regrid_regrid : ∀ {K K' K'' : Fin N → ℕ} {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    {lo' hi' : ∀ i, Fin (K'' i + 1) → ℝ} (μ : Member K),
    (∀ i, lo i 0 ≤ lo' i 0 ∧ hi' i (Fin.last _) ≤ hi i (Fin.last _)) →
      regrid lo' hi' (regrid lo hi μ) = regrid lo' hi' μ
  regrid_self : ∀ {K : Fin N → ℕ} {P : Type} [TopologicalSpace P] {v : P → Member K},
    IsFamily v → ∀ s, regrid (base (v s)).lo (base (v s)).hi (v s) = v s
  isFamily_regrid : ∀ {K K' : Fin N → ℕ} {P : Type} [TopologicalSpace P] {v : P → Member K}
    {lo hi : P → ∀ i, Fin (K' i + 1) → ℝ}, IsFamily v →
      IsMemberFamily n (fun s ↦ regridMember (lo s) (hi s) (base (v s))) →
        IsFamily fun s ↦ regrid (lo s) (hi s) (v s)

namespace CutModel

variable (M : CutModel n N)

/-- The space of families of members over one multi-index. -/
def level (K : Fin N → ℕ) : SSet.{0} where
  obj L := {v : Canon.TopologicalSimplex L.unop.len → M.Member K // M.IsFamily v}
  map α := ↾fun v ↦ ⟨v.1 ∘ Canon.TopologicalSimplex.map α.unop, M.isFamily_comp v.2 _⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (congrFun (congrArg DFunLike.coe (Canon.TopologicalSimplex.map_id L.unop)) s)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (congrFun (congrArg DFunLike.coe
      (Canon.TopologicalSimplex.map_comp β.unop α.unop)) s)

/-- Pullbacks of families along continuous maps of parameters. -/
def pullbacks (K : Fin N → ℕ) : Local.Pullbacks (M.level K) where
  pull u v := ⟨v.1 ∘ u, M.isFamily_comp v.2 u⟩
  pull_map _ _ := rfl
  pull_pull _ _ _ := rfl

variable {M} {L : SimplexCategoryᵒᵖ}

/-- The intervals of a family in one direction. -/
def intervals (v : (M.level K).obj L) (i : Fin N) : IntervalFamily (K i) L.unop.len where
  lo j s := (M.base (v.1 s)).lo i j
  hi j s := (M.base (v.1 s)).hi i j
  continuous_lo j := by
    obtain ⟨F, hF⟩ := M.isMemberFamily v.2
    simp only [← congrFun hF]
    exact (F.grid.lo i j).continuous
  continuous_hi j := by
    obtain ⟨F, hF⟩ := M.isMemberFamily v.2
    simp only [← congrFun hF]
    exact (F.grid.hi i j).continuous
  lo_lt_hi j s := by
    obtain ⟨F, hF⟩ := M.isMemberFamily v.2
    simp only [← congrFun hF]
    exact F.grid.lo_lt_hi i j s
  monotone_lo s := by
    obtain ⟨F, hF⟩ := M.isMemberFamily v.2
    simp only [← congrFun hF]
    exact F.grid.monotone_lo i s
  monotone_hi s := by
    obtain ⟨F, hF⟩ := M.isMemberFamily v.2
    simp only [← congrFun hF]
    exact F.grid.monotone_hi i s

/-- The selected intervals of a member. -/
abbrev select (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (μ : M.Member K) : M.Member K' :=
  M.regrid (fun i j ↦ (M.base μ).lo i (g i j)) (fun i j ↦ (M.base μ).hi i (g i j)) μ

/-- Selection of intervals keeps families. -/
theorem isFamily_select {v : P → M.Member K} (hv : M.IsFamily v)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) : M.IsFamily fun s ↦ M.select g (v s) :=
  M.isFamily_regrid hv
    (TangleGeneral.Continuous.isMemberFamily_selectMember g (M.isMemberFamily hv))

/-- Selecting in two steps is selecting along the composite. -/
theorem select_select (v : (M.level K).obj L) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (h : ∀ i, Fin (K'' i + 1) →o Fin (K' i + 1)) (s : Canon.TopologicalSimplex L.unop.len) :
    M.select h (M.select g (v.1 s)) = M.select (fun i ↦ (g i).comp (h i)) (v.1 s) := by
  unfold select
  rw [M.base_regrid]
  exact M.regrid_regrid _ fun i ↦
    ⟨(intervals v i).monotone_lo s ((g i).monotone (Fin.zero_le _)),
      (intervals v i).monotone_hi s ((g i).monotone (Fin.le_last _))⟩

variable (M) in
/-- **The diagram of families** of a cut model: its maps select intervals. -/
def diagram : Local.Diagram N where
  obj d := M.level fun i ↦ (d.unop i).len
  map g :=
    { app := fun _ ↦ ↾fun v ↦ ⟨fun s ↦ M.select (fun i ↦ (g.unop i).toOrderHom) (v.1 s),
        isFamily_select v.2 _⟩
      naturality := fun _ _ _ ↦ rfl }
  map_id d := by
    ext L v : 4
    exact Subtype.ext (funext fun s ↦ M.regrid_self v.2 s)
  map_comp g h := by
    ext L v : 4
    exact Subtype.ext (funext fun s ↦ (select_select v (fun i ↦ (g.unop i).toOrderHom)
      (fun i ↦ (h.unop i).toOrderHom) s).symm)

/-- The intervals of an image are the selected ones. -/
theorem lo_map {d d' : (Fin N → SimplexCategory)ᵒᵖ} (g : d ⟶ d') (v : (M.diagram.obj d).obj L)
    (i : Fin N) (j : Fin ((d'.unop i).len + 1)) (s : Canon.TopologicalSimplex L.unop.len) :
    (intervals ((M.diagram.map g).app L v) i).lo j s =
      (intervals v i).lo ((g.unop i).toOrderHom j) s :=
  congrArg (fun μ : FamilyMember N 1 (fun i ↦ (d'.unop i).len) ↦ μ.lo i j)
    (M.base_regrid _ _ (v.1 s))

/-- The intervals of an image are the selected ones, at the right ends. -/
theorem hi_map {d d' : (Fin N → SimplexCategory)ᵒᵖ} (g : d ⟶ d') (v : (M.diagram.obj d).obj L)
    (i : Fin N) (j : Fin ((d'.unop i).len + 1)) (s : Canon.TopologicalSimplex L.unop.len) :
    (intervals ((M.diagram.map g).app L v) i).hi j s =
      (intervals v i).hi ((g.unop i).toOrderHom j) s :=
  congrArg (fun μ : FamilyMember N 1 (fun i ↦ (d'.unop i).len) ↦ μ.hi i j)
    (M.base_regrid _ _ (v.1 s))

end CutModel

end TangleGeneral.Excision
