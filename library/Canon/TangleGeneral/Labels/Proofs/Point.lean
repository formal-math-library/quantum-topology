import Canon.Tangle.Higher.Evaluation
import Canon.TangleGeneral.Labels.Proofs.Labelled

/-!
# Empty tangles and points with labels

The empty tangles carry only one label map, so they form the base of every space of labelled
tangles. A label over the base plane labels the framed point, whose faces in the delooping
directions are empty. Pointed maps out of labelled tangles are thus evaluated at labelled points.

## Main definitions

* `TangleGeneral.Labels.emptyLabelled a`: the empty tangles with labels.
* `TangleGeneral.Labels.labelledPoint a p hp`: the point with the label `p`.
* `TangleGeneral.Labels.evLabel a p hp C x`: evaluation of pointed maps at this point.

## Main results

* `TangleGeneral.Labels.emptyLabelled_map`, `TangleGeneral.Labels.labelledPointMap_map`: maps of
  labels keep empty tangles and carry labelled points to labelled points.
-/

open CategoryTheory Simplicial Opposite HigherCat

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

open HigherBord HigherTangle

variable {r e n : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {k : Fin (e + n) → ℕ} {l : ℕ}

variable (a) in
/-- The empty tangle with given intervals and the only label of no points. -/
def LabelledSimplex.empty (I : ∀ i, IntSimplex (k i) l) : LabelledSimplex a k l where
  toPBordSimplex := (TangSimplex.empty r I).toPBordSimplex
  isSubmanifold _ _ h := h.elim
  label := ⟨fun q => q.2.elim, continuous_of_const fun q => q.2.elim⟩
  toSubmodule_label q := q.2.elim

/-- A labelled tangle without points is the empty one on its intervals. -/
theorem LabelledSimplex.eq_empty (σ : LabelledSimplex a k l) (h : σ.M = ∅) :
    σ = LabelledSimplex.empty a σ.I :=
  LabelledSimplex.ext_label (PBordSimplex.ext rfl h) fun _ _ hq => hq.elim

variable (a) in
/-- The constant family of points with the label `p`. -/
def LabelledSimplex.point (p : P) (hp : a p = basePoint r e n) (k : Fin (e + n) → ℕ) (l : ℕ) :
    LabelledSimplex a k l where
  toPBordSimplex := (TangSimplex.point r e n k l).toPBordSimplex
  isSubmanifold s := ((TangSimplex.point r e n k l).framing s).isSubmanifold
  label := ContinuousMap.const _ p
  toSubmodule_label q := (congrArg RealGrassmannian.toSubmodule hp).trans
    (((TangSimplex.point r e n k l).framing q.1.2).map_zero ⟨q.1.1, q.2⟩)

variable (a) in
/-- The empty tangles with labels. -/
def emptyLabelled : IntN (e + n) ⟶ Labelled a where
  app K :=
    { app := fun _ => TypeCat.ofHom fun I => LabelledSimplex.empty a I
      naturality := fun L L' f => by
        ext I : 3
        exact LabelledSimplex.ext_label (PBordSimplex.ext rfl rfl) fun _ hq _ => hq.elim }
  naturality K K' g := by
    ext L I : 4
    exact LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.empty_inter _).symm)
      fun _ hq _ => hq.elim

variable (a) in
/-- The framed point with the label `p`, a vertex of the level of the cell. -/
def labelledPoint (p : P) (hp : a p = basePoint r e n) :
    ((Labelled a).obj (op (cellIndex (e + n) e))) _⦋0⦌ :=
  LabelledSimplex.point a p hp _ 0

variable (a) in
/-- The classifying map of a labelled point. -/
def labelledPointMap (p : P) (hp : a p = basePoint r e n) :
    representable.{0} (cellIndex (e + n) e) ⟶ Labelled a :=
  representable.desc (C := Labelled a) (labelledPoint a p hp)

/-- A labelled point restricts on the boundary of the cell to empty tangles. -/
theorem cellBoundary_labelledPointMap (p : P) (hp : a p = basePoint r e n) :
    representableBoundaryι (cellIndex (e + n) e) ≫ labelledPointMap a p hp =
      (representableBoundaryι (cellIndex (e + n) e) ≫
        representable.desc (Tang.pointIntervals e n)) ≫ emptyLabelled a := by
  ext m L f
  obtain ⟨f, hf'⟩ := f
  obtain ⟨i, hi, hf⟩ := (mem_cubeBoundary_iff f).1 hf'
  change LabelledSimplex.spatial (L.unop.const ⦋0⦌ 0).toOrderHom
      (LabelledSimplex.reindex (fun i => (f.down i).toOrderHom)
        (LabelledSimplex.point a p hp (fun i => (cellIndex (e + n) e i).len) 0)) =
    LabelledSimplex.empty a fun i =>
      ((standardIntervals (cellIndex (e + n) e i).len 0).reindex
        (f.down i).toOrderHom).spatial (L.unop.const ⦋0⦌ 0).toOrderHom
  refine LabelledSimplex.eq_empty _ (Set.eq_empty_of_forall_notMem fun z hz => ?_)
  exact ((TangSimplex.point_reindex_M (r := r) _ i hi (by simp [cellIndex, hi]) hf).le hz).elim

variable (a) in
/-- Evaluation of pointed maps out of labelled tangles at a labelled point. -/
def evLabel (p : P) (hp : a p = basePoint r e n) (C : NUpleSimplicialSpace.{0} (e + n))
    (x : C.Obj) : pointedMapSpace (emptyLabelled a) C x ⟶ kEnd e C x :=
  pointedMapSpace.map _ (labelledPointMap a p hp) (cellBoundary_labelledPointMap p hp) C x

variable (f : C(P, P')) (hf : ∀ z, a' (f z) = a z)

/-- A map of labels keeps the empty tangles. -/
theorem emptyLabelled_map : emptyLabelled a ≫ Labelled.map f hf = emptyLabelled a' := by
  ext K L : 3
  refine ConcreteCategory.hom_ext _ _ fun I => ?_
  exact LabelledSimplex.ext_label
    (σ := ((emptyLabelled a ≫ Labelled.map f hf).app K).app L I)
    (τ := LabelledSimplex.empty a' I) rfl fun _ hq _ => hq.elim

/-- A map of labels carries a labelled point to the point with the image of the label. -/
theorem labelledPointMap_map (p : P) (hp : a p = basePoint r e n) :
    labelledPointMap a p hp ≫ Labelled.map f hf =
      labelledPointMap a' (f p) ((hf p).trans hp) := by
  ext m L : 3
  refine ConcreteCategory.hom_ext _ _ fun g => ?_
  exact LabelledSimplex.ext_label
    (σ := ((labelledPointMap a p hp ≫ Labelled.map f hf).app m).app L g)
    (τ := ((labelledPointMap a' (f p) ((hf p).trans hp)).app m).app L g) rfl fun _ _ _ => rfl

end TangleGeneral.Labels
