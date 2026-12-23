import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.TangleGeneral.DimensionZero.Proofs.Evaluation
import Canon.TangleGeneral.Labels.Proofs.PointFamily
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Restriction
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Values

/-!
# Theories of labelled points are families of values

In dimension zero all labels lie over the base plane.  The families of points with all labels go
to the points with all colours, so evaluation of pointed maps out of the labelled tangles at these
families is a weak equivalence for Segal spaces with Kan levels.

## Main results

* `TangleGeneral.DimensionZero.pointFamilyMap_toColoured`: families of labelled points go to the
  points with all colours.
* `TangleGeneral.DimensionZero.isWeakEquivalence_evPointFamily`: theories of labelled tangles of
  dimension zero are families of values.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat HigherCat HigherTangle
open HigherBord
open TangleGeneral.Labels (LabelledSimplex emptyLabelled pointFamilyMap evPointFamily)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionZero

variable {P : Type} [TopologicalSpace P] {k : ℕ}
  (a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))))

/-- In dimension zero every label lies over the base plane. -/
theorem apply_eq_basePoint (z : P) : a (ContinuousMap.id P z) = basePoint 0 k 0 :=
  (subsingleton_normalPlanes k).elim _ _

/-- **The families of labelled points go to the points with all colours.** -/
theorem pointFamilyMap_toColoured :
    pointFamilyMap a (.id P) (apply_eq_basePoint a) ≫ toColoured a =
      Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (extSing.toSing P)) ≫
        colouredPointMap P (k + 0) := by
  refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun z => ?_))
  obtain ⟨g, u⟩ := z
  let g' : K.unop ⟶ cellIndex (k + 0) k := ULift.down g
  let c : C(ExtSimplex L.unop.len, P) := (ContinuousMap.id P).comp u
  let σ₁ : LabelledSimplex a (fun i => (cellIndex (k + 0) k i).len) L.unop.len :=
    LabelledSimplex.pointFamily a c (fun _ => apply_eq_basePoint a _) _
  change (toColouredSpread (σ₁.reindex fun i => (g' i).toOrderHom :
      LabelledSimplex a (fun i => (K.unop i).len) L.unop.len)).restrict =
    Coloured.reindex g' (Coloured.single (colourOf P ((extSing.toSing P).app L u))
      ((SSet.const (curveOrigin (k + 0)) : colourSpace P ⟶ curveSpace (k + 0)).app L
        ((extSing.toSing P).app L u))
      (oneCell (cellIndex_len_self (k + 0))))
  refine (restrict_toColouredSpread_reindex g' σ₁).trans ?_
  refine congrArg (Coloured.reindex g') ?_
  refine Coloured.ext_uncolour ?_ fun b v w hv hw => ?_
  · refine (ColouredSpread.uncolour_restrict _).trans (Eq.trans (congrArg Spread.restrict
      ((uncolour_toColouredSpread σ₁).trans (congrArg toSpread
        (TangSimplex.eq_of_toPBordSimplex_eq (τ := TangSimplex.point 0 k 0
          (fun i => (cellIndex (k + 0) k i).len) L.unop.len) rfl)))) ?_)
    let f := L.unop.const ⦋0⦌ 0
    have e : (TangSimplex.point 0 k 0 (fun i => (cellIndex (k + 0) k i).len) L.unop.len) =
        (TangSimplex.point 0 k 0 (fun i => (cellIndex (k + 0) k i).len) 0).spatial
          f.toOrderHom :=
      TangSimplex.eq_of_toPBordSimplex_eq (PBordSimplex.ext rfl rfl)
    rw [e, toSpread_spatial, Spread.restrict_spatial]
    refine (congrArg (Labelled.pull _) (toLabelled_point k)).trans
      (Labelled.ext (Finset.ext fun b => ?_))
    simp only [Labelled.mem_pull, Coloured.mem_uncolour, Coloured.single, Labelled.single,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, hxb⟩
      obtain ⟨rfl, hb⟩ := Prod.ext_iff.1 hx
      exact ⟨_, Prod.ext rfl (Prod.ext (hxb.symm.trans rfl) hb)⟩
    · rintro ⟨v, hb⟩
      obtain ⟨-, hb⟩ := Prod.ext_iff.1 hb
      exact ⟨Curve.const 0 0, Prod.ext rfl (Prod.ext_iff.1 hb).2,
        Eq.trans rfl (Prod.ext_iff.1 hb).1.symm⟩
  · obtain ⟨⟨v', d⟩, hd, e⟩ := ColouredSpread.mem_restrict.1 hv
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 e
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (Finset.mem_singleton.1 hw)
    refine ContinuousMap.ext fun t => ?_
    have hs : d.1 ∈ sections (underTang σ₁) :=
      (mem_toSpread.1 (uncolour_toColouredSpread σ₁ ▸
        ColouredSpread.mem_uncolour.2 ⟨v', hd⟩)).fst
    refine (colour_eq_label (σ := σ₁) hd (ExtCurve.extPoint t)
      ⟨curvePoint d.1 (ExtCurve.extPoint t), mem_sections.1 hs _⟩ rfl).trans ?_
    exact (extSing.toSing_app_apply L u t).symm

variable (C : NUpleSimplicialSpace.{0} (k + 0)) (x : C.Obj)

/-- **Theories of labelled tangles of dimension zero are families of values**: evaluation at the
families of labelled points is a weak equivalence. -/
theorem isWeakEquivalence_evPointFamily (hS : IsNUpleSegal C)
    (hK : ∀ K, SSet.KanComplex (C.obj K)) :
    HigherCat.IsWeakEquivalence (evPointFamily a (.id P) (apply_eq_basePoint a) C x) := by
  have hT := isWeakEquivalence_colouredLabels a C x hK
  have hR : ∀ (X : NUpleSimplicialSpace.{0} (k + 0)) (K : (Fin (k + 0) → SimplexCategory)ᵒᵖ),
      HigherCat.IsWeakEquivalence
        ((Functor.whiskerLeft X ((tensoringRight SSet.{0}).map (extSing.toSing P))).app K) :=
    fun _ _ => (CobordismLow.isWeakEquivalence_toSing P).tensor_left _
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_of_isIso _)
  refine hT.of_comp_left ?_
  have hE : HigherCat.IsWeakEquivalence (pointedMapSpace.map (toPointDiagram _)
      (colouredPointMap P (k + 0)) (boundary_colouredPointMap P (k + 0)) C x) :=
    IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _)
      (isWeakEquivalence_evColours P C x hS hK)
  have w : Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) (k + 0)))
        (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop P)) ≫
        Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (extSing.toSing P)) =
      Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (extSing.toSing P)) ≫
        Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) (k + 0)))
          (tensorRight (colourSpace P)) := by
    ext m : 2
    exact (whisker_exchange ((representableBoundaryι.{0} (cellIndex (k + 0) (k + 0))).app m)
      (extSing.toSing P)).symm
  have h := hE.comp (Local.isWeakEquivalence_pointedMap
    (Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (extSing.toSing P)))
    (Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (extSing.toSing P)))
    w hK
    (Bridge.isWeakEquivalence_precomp (hR _) hK) (Bridge.isWeakEquivalence_precomp (hR _) hK) x)
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp h
  refine (pointedMapSpace.map_comp ..).trans (Eq.trans ?_ (pointedMapSpace.map_comp ..).symm)
  congr 1
  exact (pointFamilyMap_toColoured a).symm

end TangleGeneral.DimensionZero
