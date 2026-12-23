import Canon.TangleGeneral.Assembly.Proofs.BandConfigurations
import Canon.TangleGeneral.Assembly.Proofs.BandValues
import Canon.TangleGeneral.Glued.Proofs.SingularOverVertex
import Canon.TangleGeneral.Glued.Proofs.SectionsVertexSlice
import Canon.TangleGeneral.Descent.Proofs.ConstantSimplices

/-!
# The band over its slices

The band `B` times the parameters is a space of simplices over the parameters, and the tangles
labelled over such a simplex sit in those labelled on the band over its parameter.  At a vertex
the band is the slice there, and the tangles labelled on it project by local maps to those
labelled on the slice, the simplex being contractible.

## Main definitions

* `TangleGeneral.bandPoints q`: the simplices of the band.
* `TangleGeneral.bandMembers`: the tangles labelled over them, in those on the band.
* `TangleGeneral.sliceProjection`: at a vertex, the projection to the tangles on the slice.

## Main results

* `TangleGeneral.isLocal_sliceProjection`: this projection is local in each degree.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherTangle TangleGeneral.Labels
open TangleGeneral.Glued
open TangleGeneral.Descent (Planes singularSpace singPlanes)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {r e n : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ singularSpace P)

variable (B) in
/-- The simplices of the band. -/
def bandPoints : singularSpace B ⊗ T ⟶ singularSpace (P × B) where
  app L := ↾fun z ↦ ((TopCat.of (P × B)).toSSetObjEquiv L).symm
    (((TopCat.of P).toSSetObjEquiv L (q.app L z.2)).prodMk
      ((TopCat.of B).toSSetObjEquiv L z.1))
  naturality L L' θ := by
    ext z
    refine ((TopCat.of (P × B)).toSSetObjEquiv L').injective (ContinuousMap.ext fun x ↦ ?_)
    have h : q.app L' (T.map θ z.2) = (singularSpace P).map θ (q.app L z.2) :=
      NatTrans.naturality_apply q θ z.2
    exact Prod.ext (DFunLike.congr_fun (congrArg ((TopCat.of P).toSSetObjEquiv L') h) x) rfl

variable (π : C(P × B, Planes r e n)) {X : Type} [TopologicalSpace X]
  (πX : C(X, Planes r e n)) (b : C(P × B, X)) (hb : ∀ z, πX (b z) = π z)

/-- The simplices of the band, in a space receiving it. -/
abbrev bandSimplices : singularSpace B ⊗ T ⟶ singularSpace X :=
  bandPoints B q ≫ TopCat.toSSet.map (TopCat.ofHom b)

/-- The simplices of planes of the band. -/
abbrev bandPlaneSimplices : singularSpace B ⊗ T ⟶ Descent.planeSimplices r e n :=
  bandSimplices q b ≫ singPlanes πX

/-- **The tangles labelled over the simplices of the band, in those labelled on it.** -/
def bandMembers : Descent.planeMembers (bandPlaneSimplices q πX b) ⟶
    (CategoryOfElements.map (snd (singularSpace B) T)).op ⋙ prismedOver (bandLabels q π) where
  app x := Functor.whiskerRight (Labelled.map
    (pathMap (π' := bandPlanes q π x.unop.2.2)
      ((ContinuousMap.id _).prodMk ((TopCat.of B).toSSetObjEquiv x.unop.1 x.unop.2.1))
      fun _ ↦ (hb _).symm) fun _ ↦ rfl) _
  naturality x y f := by
    refine diagram_hom_ext fun K l σ ↦ Prod.ext ?_ rfl
    refine LabelledSimplex.ext_label rfl fun p _ _ ↦ Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl)
    have h : (singularSpace B).map f.unop.1 y.unop.2.1 = x.unop.2.1 := congrArg Prod.fst f.unop.2
    exact singular_apply_affine f.unop.1 h _

/-- They keep the empty tangles. -/
theorem membersBase_bandMembers (x : (Functor.Elements (singularSpace B ⊗ T))ᵒᵖ) :
    (Descent.membersBase (bandPlaneSimplices q πX b)).app x ≫ (bandMembers q π πX b hb).app x =
      (baseOver (bandBase q π)).app
        ((CategoryOfElements.map (snd (singularSpace B) T)).op.obj x) :=
  (Functor.whiskerRight_comp _ _ _).symm.trans
    (congrArg (fun w ↦ Functor.whiskerRight w _) (emptyLabelled_map _ _))

/-- Received, they are the tangles labelled over the simplices of the space. -/
theorem bandMembers_receive {L : SimplexCategoryᵒᵖ} (z : (singularSpace B ⊗ T).obj L) :
    (bandMembers q π πX b hb).app (element z) ≫
        (receiveOver (bandReceive q π πX b hb)).app (element z.2) =
      Descent.simplexIncl πX ((bandSimplices q b).app L z) :=
  diagram_hom_ext fun _ _ _ ↦
    Prod.ext (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl) rfl

variable (B) in
/-- The slice at a vertex. -/
abbrev sliceMap (t : T _⦋0⦌) : C(B, P × B) :=
  (ContinuousMap.const B ((TopCat.of P).toSSetObjEquiv (op ⦋0⦌) (q.app (op ⦋0⦌) t)
    (stdSimplex.barycenter (X := Fin 1)))).prodMk (ContinuousMap.id B)

/-- The planes along the slice at a vertex. -/
abbrev slicePlanes (t : T _⦋0⦌) : C(B, Planes r e n) :=
  π.comp (sliceMap B q t)

/-- The band over the simplices of a vertex is the slice. -/
theorem bandMap_vertexSimplex (t : T _⦋0⦌) (L : SimplexCategoryᵒᵖ)
    (z : stdSimplex ℝ (Fin (L.unop.len + 1)) × B) :
    bandMap q (vertexSimplex t L) z = sliceMap B q t z.2 := by
  refine Prod.ext ?_ rfl
  refine (singular_apply_affine (L.unop.const ⦋0⦌ 0).op
    (x := q.app _ t) (NatTrans.naturality_apply q (L.unop.const ⦋0⦌ 0).op t).symm z.1).symm.trans ?_
  exact congrArg _ (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)

/-- **The projection to the tangles labelled on the slice.** -/
def sliceProjection (t : T _⦋0⦌) : vertexElement t ⋙ bandLabels q π ⟶
    (Functor.const _).obj (Labelled (pathStart (slicePlanes q π t))) where
  app m := Labelled.map (pathMap ContinuousMap.snd
    fun z ↦ congrArg π (bandMap_vertexSimplex q t (op m) z).symm) fun _ ↦ rfl
  naturality _ _ _ :=
    diagram_hom_ext fun _ _ _ ↦ LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl

/-- The contraction of the band over a simplex of a vertex to the slice. -/
def sliceContraction (m : ℕ) : C(unitInterval × (stdSimplex ℝ (Fin (m + 1)) × B),
    stdSimplex ℝ (Fin (m + 1)) × B) where
  toFun w := (Descent.simplexContractionMap m (w.1, w.2.1), w.2.2)
  continuous_toFun := by fun_prop

/-- **The projection is local in each degree.** -/
theorem isLocal_sliceProjection (t : T _⦋0⦌) (m : SimplexCategory) :
    Local.IsLocal ((sliceProjection q π t).app m) := by
  refine Local.isLocal_of_levelwise fun K ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2 ?_
  have hplanes : ∀ z : stdSimplex ℝ (Fin (m.len + 1)) × B,
      bandPlanes q π (vertexSimplex t (op m)) z = slicePlanes q π t z.2 := fun z ↦
    congrArg π (bandMap_vertexSimplex q t (op m) z)
  let g : C(B, stdSimplex ℝ (Fin (m.len + 1)) × B) :=
    (ContinuousMap.const B stdSimplex.barycenter).prodMk (ContinuousMap.id B)
  exact Labelled.isWeakEquivalence_map_app _ (fun _ ↦ rfl)
    (pathMap g fun y ↦ hplanes (g y)) (fun _ ↦ rfl)
    (pathHomotopy (sliceContraction m.len) fun u z ↦
      (hplanes _).trans (hplanes z).symm) (fun _ _ ↦ rfl)
    (fun z ↦ Subtype.ext (Prod.ext (Prod.ext (Subtype.ext (by
      simp [sliceContraction, Descent.simplexContractionMap, g, pathHomotopy, pathMap]; rfl)) rfl)
      rfl))
    (fun z ↦ Subtype.ext (Prod.ext (Prod.ext (Subtype.ext (by
      simp [sliceContraction, Descent.simplexContractionMap, pathHomotopy])) rfl) rfl))
    ContinuousMap.snd (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) K

end TangleGeneral
