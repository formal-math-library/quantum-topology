import Canon.TangleGeneral.Assembly.Proofs.Filtration
import Canon.TangleGeneral.Assembly.Proofs.Induction
import Canon.TangleGeneral.Assembly.Proofs.PairsForm
import Canon.TangleGeneral.Assembly.Proofs.RightInverse

/-!
# The step of the induction on the dimension

What is carried from one dimension to the next is evaluation at the origin together with the pairs
form: for every target, theories are theories without critical points of the last time with a
universal cap.  Generators of a dimension are a filtered model over a model of its tangles.  Its
top has completed families which are all tangles up to a local map, and its first step attaches
the caps up to a local map.  Their values in a target are components of pairs which extend over
the second step, into which every map falls and on which evaluation at the origin is a weak
equivalence, the later steps changing no maps.  Values give both halves of the invariant.

## Main definitions

* `TangleGeneral.Generators k n`: generators of the tangles of dimension `n`.
* `TangleGeneral.Generators.Values G Z S`: components of pairs with these properties.
* `TangleGeneral.Generators.Theories G`: the invariant.

## Main results

* `TangleGeneral.Generators.isWeakEquivalence_evOrigin`
* `TangleGeneral.Generators.isPairsForm`
* `TangleGeneral.Generators.theories_of_values`: the step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open Canon (mapSpace componentsSubcomplex)
open TangleGeneral.Local (Diagram Sub classesOver ExtendsOver toPairs IsLocal)

noncomputable section

namespace TangleGeneral

/-- **Generators of the tangles of dimension `n`**: a filtered model over a diagram seen as the
framed tangles, which has the empty tangles and the framed point at the bottom and at its first
step the caps attached along their boundaries.  Its top need not be seen as all tangles by itself:
it is enough that families completed in it are. -/
structure Generators (k n : ℕ) where
  /-- The model. -/
  model : Diagram (k + n)
  /-- The filtration. -/
  part : ℕ → Sub model
  /-- The filtration increases. -/
  monotone_part : Monotone part
  /-- Its last step. -/
  top : ℕ
  /-- There are at least two steps. -/
  two_le_top : 2 ≤ top
  /-- A model of all tangles. -/
  tangles : Diagram (k + n)
  /-- The tangles in their model. -/
  toTangles : Tang 0 k n ⟶ tangles
  /-- The model is seen as the tangles. -/
  isLocal_toTangles : IsLocal toTangles
  /-- A model of the top. -/
  topModel : Diagram (k + n)
  /-- The top in its model. -/
  toTopModel : (part top).toDiagram ⟶ topModel
  /-- The model is seen as the top. -/
  isLocal_toTopModel : IsLocal toTopModel
  /-- The model of the top over the model of the tangles. -/
  forgetModel : topModel ⟶ tangles
  /-- The completed families. -/
  completed : Diagram (k + n)
  /-- They lie in the model of the top. -/
  completion : completed ⟶ topModel
  /-- They are seen as all tangles. -/
  isLocal_completion : IsLocal (completion ≫ forgetModel)
  /-- The empty tangles with the framed point attached, without critical points. -/
  point : pushout (representableBoundaryι (cellIndex (k + n) k) ≫
      representable.desc (Tang.pointIntervals k n))
    (representableBoundaryι (cellIndex (k + n) k)) ⟶ (part 0).toDiagram
  /-- They lie over themselves. -/
  point_forget : point ≫ Sub.homOfLE (monotone_part (Nat.zero_le top)) ≫ toTopModel ≫ forgetModel =
    pushout.desc (Tang.empty 0 k n) (representable.desc (Tang.point 0 k n))
      (Tang.cellBoundary_point 0 k n).symm ≫ toTangles
  /-- The same, completed. -/
  pointCompleted : pushout (representableBoundaryι (cellIndex (k + n) k) ≫
      representable.desc (Tang.pointIntervals k n))
    (representableBoundaryι (cellIndex (k + n) k)) ⟶ completed
  /-- They are completed as they stand. -/
  pointCompleted_completion : pointCompleted ≫ completion =
    point ≫ Sub.homOfLE (monotone_part (Nat.zero_le top)) ≫ toTopModel
  /-- The boundaries of the caps. -/
  boundary : Diagram (k + n)
  /-- The caps. -/
  cap : Diagram (k + n)
  /-- The boundaries have no critical points. -/
  boundaryMap : boundary ⟶ (part 0).toDiagram
  /-- The inclusion of the boundaries. -/
  boundaryι : boundary ⟶ cap
  /-- It is a monomorphism. -/
  mono_boundaryι : Mono boundaryι
  /-- The caps lie in the first step. -/
  capMap : cap ⟶ (part 1).toDiagram
  /-- The square of the attachment. -/
  comm : boundaryMap ≫ Sub.homOfLE (monotone_part (Nat.zero_le 1)) = boundaryι ≫ capMap
  /-- The first step is the attachment of the caps, up to a local map. -/
  isLocal_attach : IsLocal
    (pushout.desc (Sub.homOfLE (monotone_part (Nat.zero_le 1))) capMap comm)

namespace Generators

variable {k n : ℕ} (G : Generators k n)

/-- The top over the model of the tangles. -/
abbrev forget : (G.part G.top).toDiagram ⟶ G.tangles :=
  G.toTopModel ≫ G.forgetModel

/-- The caps and their boundaries in the model of the tangles. -/
theorem comm_forget : G.boundaryMap ≫
    (Sub.homOfLE (G.monotone_part (Nat.zero_le G.top)) ≫ G.forget) = G.boundaryι ≫ G.capMap ≫
      Sub.homOfLE (G.monotone_part (one_le_two.trans G.two_le_top)) ≫ G.forget := by
  rw [← reassoc_of% G.comm]
  rfl

/-- The pairs of a map without critical points and caps with the boundary it prescribes. -/
abbrev pairs (Z : Diagram (k + n)) : SSet.{0} :=
  pullback (mapSpace.precomp G.boundaryMap Z) (mapSpace.precomp G.boundaryι Z)

/-- **Values on the generators**: chosen components of pairs, the universal ones, with extension
over the second step, into which every map falls, and with evaluation at the origin; the later
steps do not change the maps. -/
structure Values (Z : Diagram (k + n)) (S : Set (SSet.π₀ (G.pairs Z))) : Prop where
  /-- Maps on the caps in the chosen components extend over the second step. -/
  extends_second : ExtendsOver Z (SSet.mapπ₀ (toPairs Z G.comm) ⁻¹' S)
    (Sub.homOfLE (G.monotone_part (Nat.le_succ 1)))
  /-- Every map out of the second step falls into them. -/
  forced : ∀ y : (mapSpace (G.part 2).toDiagram Z) _⦋0⦌, SSet.π₀.mk y ∈
    classesOver Z (Sub.homOfLE (G.monotone_part (Nat.le_succ 1)))
      (SSet.mapπ₀ (toPairs Z G.comm) ⁻¹' S)
  /-- The later steps do not change the maps. -/
  later : ∀ j, 2 ≤ j → j < G.top → Canon.IsWeakEquivalence
    (mapSpace.precomp (Sub.homOfLE (G.monotone_part j.le_succ)) Z)
  /-- On the chosen pairs evaluation at the origin is a weak equivalence. -/
  base : Canon.IsWeakEquivalence ((componentsSubcomplex _ S).ι ≫ pullback.fst _ _ ≫
    mapSpace.precomp G.point Z)

variable {G} {C : NUpleSimplicialSpace.{0} (k + n)} (hC : IsNUpleSegal C)
  (hK : ∀ d, SSet.KanComplex (C.obj d))
  {S : Set (SSet.π₀ (G.pairs (Canon.InjectiveReplacement.obj C)))}
  (h : G.Values (Canon.InjectiveReplacement.obj C) S)

include hC hK h

/-- Restriction to the framed point is a weak equivalence on the maps out of the first step over
the chosen pairs. -/
theorem isWeakEquivalence_first :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (toPairs (Canon.InjectiveReplacement.obj C) G.comm) ⁻¹' S)).ι ≫
        mapSpace.precomp (G.point ≫ Sub.homOfLE (G.monotone_part (Nat.zero_le 1)))
          (Canon.InjectiveReplacement.obj C)) := by
  have := G.mono_boundaryι
  have hT := Local.isTarget_replacement hC hK
  exact DimensionOne.isWeakEquivalence_minima_of_pairs hT.fibrant G.comm (G.isLocal_attach _ hT) S
    h.base

/-- Forgetting is seen as a weak equivalence: the completed families are seen as all tangles and
the empty tangles and the point as the maps out of the top, so two out of six applies. -/
theorem isWeakEquivalence_forget :
    Canon.IsWeakEquivalence (mapSpace.precomp G.forget (Canon.InjectiveReplacement.obj C)) := by
  have hT := Local.isTarget_replacement hC hK
  rw [forget, Canon.mapSpace.precomp_comp]
  refine (isWeakEquivalence_precomp_of_rightInverse (G.isLocal_completion _ hT)
    (p := G.pointCompleted) ?_).comp (G.isLocal_toTopModel _ hT)
  rw [G.pointCompleted_completion, ← Category.assoc, Canon.mapSpace.precomp_comp]
  exact (G.isLocal_toTopModel _ hT).comp
    (isWeakEquivalence_precomp_of_filtration hT.fibrant G.monotone_part G.two_le_top _
      h.extends_second h.forced h.later (isWeakEquivalence_first hC hK h))

/-- Restriction to the empty tangles with the framed point attached is a weak equivalence on the
maps out of the model of the tangles. -/
theorem isWeakEquivalence_point :
    Canon.IsWeakEquivalence (mapSpace.precomp (G.point ≫
      Sub.homOfLE (G.monotone_part (Nat.zero_le G.top)) ≫ G.forget)
        (Canon.InjectiveReplacement.obj C)) := by
  rw [← Category.assoc, Canon.mapSpace.precomp_comp]
  exact (isWeakEquivalence_forget hC hK h).comp (isWeakEquivalence_precomp_of_filtration
    (Local.isTarget_replacement hC hK).fibrant G.monotone_part G.two_le_top _ h.extends_second
      h.forced h.later (isWeakEquivalence_first hC hK h))

/-- **Evaluation at the origin from values on the generators.** -/
theorem isWeakEquivalence_evOrigin (x : C.Obj) : IsWeakEquivalence (evOrigin k n C x) := by
  have h' := isWeakEquivalence_point hC hK h
  rw [G.point_forget, Canon.mapSpace.precomp_comp] at h'
  have h'' := (Canon.IsWeakEquivalence.comp_iff_right
    (G.isLocal_toTangles _ (Local.isTarget_replacement hC hK))).1 h'
  refine isWeakEquivalence_evOrigin_of_attach hK ?_ x
  rw [HigherCat.Bridge.precomp_eq]
  exact (isWeakEquivalence_of_isIso _).comp
    (((HigherCat.Bridge.isWeakEquivalence_iff _).1 h'').comp (isWeakEquivalence_of_isIso _))

omit hC hK in
/-- Every theory falls into the chosen pairs. -/
theorem mk_toPairs_mem
    (y : (mapSpace G.tangles (Canon.InjectiveReplacement.obj C)) _⦋0⦌) :
    SSet.π₀.mk ((toPairs (Canon.InjectiveReplacement.obj C) G.comm_forget).app (op ⦋0⦌) y) ∈
      S := by
  have hy := h.forced ((mapSpace.precomp (Sub.homOfLE (G.monotone_part G.two_le_top) ≫ G.forget)
    (Canon.InjectiveReplacement.obj C)).app (op ⦋0⦌) y)
  rw [Local.mk_mem_classesOver, Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply] at hy
  convert hy using 5
  refine pullback.hom_ext ?_ ?_ <;>
  · simp only [toPairs, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      ← Canon.mapSpace.precomp_comp]
    rfl

/-- **Theories are pairs**, from values on the generators. -/
theorem isPairsForm : IsPairsForm (Canon.InjectiveReplacement.obj C) G.comm_forget :=
  .of_evaluation G.comm_forget (mk_toPairs_mem h) G.point h.base
    (isWeakEquivalence_point hC hK h)

omit hC hK h

variable (G) in
/-- **The invariant of the induction**: evaluation at the origin and the pairs form, in every
target. -/
def Theories : Prop :=
  EvOriginEquivalence k n ∧ ∀ C : NUpleSimplicialSpace.{0} (k + n), IsTangleTarget k C →
    IsPairsForm (Canon.InjectiveReplacement.obj C) G.comm_forget

/-- **The step**: values in every target give the invariant. -/
theorem theories_of_values
    (h : ∀ C : NUpleSimplicialSpace.{0} (k + n), IsTangleTarget k C →
      ∃ S, G.Values (Canon.InjectiveReplacement.obj C) S) : G.Theories :=
  ⟨fun C hC x ↦ (h C hC).elim fun _ hS ↦
    isWeakEquivalence_evOrigin hC.isNFoldSegal.1 (fun d ↦ hC.kanComplex d.unop) hS x,
  fun C hC ↦ (h C hC).elim fun _ hS ↦
    isPairsForm hC.isNFoldSegal.1 (fun d ↦ hC.kanComplex d.unop) hS⟩

end Generators

end TangleGeneral
