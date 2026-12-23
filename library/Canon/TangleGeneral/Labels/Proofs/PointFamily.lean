import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.TangleGeneral.Labels.Proofs.Point
import Canon.TangleGeneral.Local.Proofs.PointedTensor

/-!
# Families of labelled points

A family of labels over the base plane labels the constant family of framed points, so a space of
such labels gives a map from the cell times its singular simplices to labelled tangles, empty on
the boundary.  Pointed maps out of labelled tangles are thus evaluated at families of labelled
points.

## Main definitions

* `TangleGeneral.Labels.pointFamilyMap a ι hι`: the labelled points.
* `TangleGeneral.Labels.evPointFamily a ι hι C x`: evaluation at them.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherCat

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

open HigherBord HigherTangle TangleGeneral.Local

variable {r e n : ℕ} {P P' Q Q' : Type} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace Q] [TopologicalSpace Q']
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {k : Fin (e + n) → ℕ} {l m : ℕ}

variable (a) in
/-- The constant family of points with a varying label. -/
def LabelledSimplex.pointFamily (u : C(ExtSimplex l, P)) (hu : ∀ s, a (u s) = basePoint r e n)
    (k : Fin (e + n) → ℕ) : LabelledSimplex a k l where
  toPBordSimplex := (TangSimplex.point r e n k l).toPBordSimplex
  isSubmanifold s := ((TangSimplex.point r e n k l).framing s).isSubmanifold
  label := u.comp ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩
  toSubmodule_label q := (congrArg RealGrassmannian.toSubmodule (hu q.1.2)).trans
    (((TangSimplex.point r e n k l).framing q.1.2).map_zero ⟨q.1.1, q.2⟩)

variable (a)
variable (ι : C(Q, P)) (hι : ∀ z, a (ι z) = basePoint r e n)

/-- The families of points with labels in a space of labels over the base plane. -/
def pointFamilyMap :
    representable.{0} (cellIndex (e + n) e) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop Q) ⟶ Labelled a where
  app K :=
    { app := fun L => TypeCat.ofHom fun z =>
        (LabelledSimplex.pointFamily a
            (ι.comp (show C(ExtSimplex L.unop.len, Q) from z.2)) (fun _ => hι _)
            fun i => (cellIndex (e + n) e i).len).reindex
          fun i => ((ULift.down (α := K.unop ⟶ cellIndex (e + n) e) z.1) i).toOrderHom
      naturality := fun L L' f => by
        ext z : 3
        refine Eq.trans ?_ (LabelledSimplex.spatial_reindex f.unop.toOrderHom _ _).symm
        exact congrArg (LabelledSimplex.reindex _)
          (LabelledSimplex.ext_label (PBordSimplex.ext rfl rfl) fun _ _ _ => rfl) }
  naturality K K' g := by
    ext L z : 4
    exact (LabelledSimplex.reindex_comp _ _ _).symm

/-- The base of the families of points: the standard intervals of the boundary. -/
def pointFamilyBase (S : SSet.{0}) :
    representableBoundary.{0} (cellIndex (e + n) e) ⋙ tensorRight S ⟶ IntN (e + n) :=
  tensorFst _ S ≫ representableBoundaryι (cellIndex (e + n) e) ≫
    representable.desc (Tang.pointIntervals e n)

/-- The families of points are empty on the boundary of the cell. -/
theorem cellBoundary_pointFamilyMap :
    Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (e + n) e))
        (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop Q)) ≫ pointFamilyMap a ι hι =
      pointFamilyBase _ ≫ emptyLabelled a := by
  ext K L : 3
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨⟨f, hf'⟩, u⟩ := z
  obtain ⟨i, hi, hf⟩ := (mem_cubeBoundary_iff f).1 hf'
  change LabelledSimplex.reindex (fun i => (f.down i).toOrderHom)
      (LabelledSimplex.pointFamily a (ι.comp u) (fun _ => hι _)
        fun i => (cellIndex (e + n) e i).len) =
    LabelledSimplex.empty a fun i =>
      ((standardIntervals (cellIndex (e + n) e i).len 0).reindex
        (f.down i).toOrderHom).spatial (L.unop.const ⦋0⦌ 0).toOrderHom
  refine LabelledSimplex.eq_empty _ (Set.eq_empty_of_forall_notMem fun z hz => ?_)
  exact ((TangSimplex.point_reindex_M (r := r) _ i hi (by simp [cellIndex, hi]) hf).le hz).elim

/-- **Evaluation of pointed maps at families of labelled points.** -/
def evPointFamily (C : NUpleSimplicialSpace.{0} (e + n)) (x : C.Obj) :
    pointedMapSpace (emptyLabelled a) C x ⟶
      (ihom (ContinuousMap.yonedaPresheaf extSimplexTop Q)).obj (kEnd e C x) :=
  pointedMapSpace.map (pointFamilyBase _) (pointFamilyMap a ι hι)
      (cellBoundary_pointFamilyMap a ι hι) C x ≫
    (pointedTensorIso C x (representableBoundaryι.{0} (cellIndex (e + n) e))
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)).hom

end TangleGeneral.Labels
