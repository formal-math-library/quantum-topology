import Canon.TangleGeneral.Assembly.Proofs.BandConfigurations
import Canon.TangleGeneral.Labels.Proofs.ExtSimplexFaces

/-!
# The band over extended simplices of parameters

The tangles on a boundary over a family of parameters live over whole extended simplices.  So for
parameters in the extended singular simplices of `P` the band over a simplex is the product of the
extended simplex and `B`, with the planes along it.  The band over the standard simplex is part of
it by a weak equivalence on every level, natural in the simplex.

## Main definitions

* `TangleGeneral.extBandLabels q π`: the tangles labelled on the band over extended simplices.
* `TangleGeneral.stdBand q π`: those over the standard simplices among them.

## Main results

* `TangleGeneral.isWeakEquivalence_stdBand`: these are weakly equivalent on every level.
* `TangleGeneral.stdBand_receive`: labels receiving the band receive both compatibly.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherBord HigherTangle HigherCat TangleGeneral.Labels
open TangleGeneral.Local (Diagram)
open TangleGeneral.Glued
open TangleGeneral.Descent (Planes)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {r e n : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P) (π : C(P × B, Planes r e n))

/-- The band over an extended simplex of parameters, in the band. -/
abbrev extBandMap {L : SimplexCategoryᵒᵖ} (s : T.obj L) :
    C(ExtSimplex L.unop.len × B, P × B) :=
  (show C(ExtSimplex L.unop.len, P) from q.app L s).prodMap (ContinuousMap.id B)

/-- The planes along the band over an extended simplex. -/
abbrev extBandPlanes {L : SimplexCategoryᵒᵖ} (s : T.obj L) :
    C(ExtSimplex L.unop.len × B, Planes r e n) :=
  π.comp (extBandMap q s)

/-- An operator moves the band affinely. -/
abbrev extBandAffine (B : Type) [TopologicalSpace B] {m m' : SimplexCategory} (φ : m' ⟶ m) :
    C(ExtSimplex m'.len × B, ExtSimplex m.len × B) :=
  (extSimplexMap φ).prodMap (ContinuousMap.id B)

/-- The band over an image of a simplex. -/
theorem extBandMap_affine {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') {s : T.obj L} {s' : T.obj L'}
    (h : T.map θ s = s') (z : ExtSimplex L'.unop.len × B) :
    extBandMap q s (extBandAffine B θ.unop z) = extBandMap q s' z := by
  subst h
  refine Prod.ext ?_ rfl
  exact (ContinuousMap.congr_fun (NatTrans.naturality_apply q θ s :
    (show C(ExtSimplex L'.unop.len, P) from q.app L' (T.map θ s)) =
      (show C(ExtSimplex L.unop.len, P) from q.app L s).comp (extSimplexMap θ.unop)) z.1).symm

/-- The planes over an image of a simplex. -/
theorem extBandPlanes_affine {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') {s : T.obj L}
    {s' : T.obj L'} (h : T.map θ s = s') (z : ExtSimplex L'.unop.len × B) :
    extBandPlanes q π s (extBandAffine B θ.unop z) = extBandPlanes q π s' z :=
  congrArg π (extBandMap_affine q θ h z)

/-- **The tangles labelled by the paths which end on the band over an extended simplex.** -/
def extBandLabels : (Functor.Elements T)ᵒᵖ ⥤ Diagram (e + n) where
  obj x := Labelled (pathStart (extBandPlanes q π x.unop.2))
  map f := Labelled.map (pathMap (extBandAffine B f.unop.val.unop)
    fun z ↦ extBandPlanes_affine q π f.unop.val f.unop.property z) fun _ ↦ rfl
  map_id _ := diagram_hom_ext fun _ _ _ ↦ LabelledSimplex.ext_label rfl fun _ _ _ ↦
    Subtype.ext (Prod.ext (Prod.ext (ExtSimplex.map_id _) rfl) rfl)
  map_comp f g := diagram_hom_ext fun _ _ _ ↦ LabelledSimplex.ext_label rfl fun _ _ _ ↦
    Subtype.ext (Prod.ext (Prod.ext (DFunLike.congr_fun
      (extSimplexMap_comp f.unop.val.unop g.unop.val.unop) _) rfl) rfl)

/-- The band moved by a face of an extended simplex. -/
theorem extBandLabels_map_face {m : ℕ} (s : T _⦋m + 1⦌) (i : Fin (m + 2)) :
    (extBandLabels q π).map (face s i) = Labelled.map
      (pathMap (extFace B i)
        fun z ↦ extBandPlanes_affine q π (SimplexCategory.δ i).op rfl z) fun _ ↦ rfl :=
  rfl

variable {X : Type} [TopologicalSpace X] (πX : C(X, Planes r e n)) (b : C(P × B, X))
  (hb : ∀ z, πX (b z) = π z)

/-- Labels receiving the band receive the tangles labelled on it. -/
def extBandReceive : extBandLabels q π ⟶ (Functor.const _).obj (Labelled (pathStart πX)) where
  app x := Labelled.map (pathMap (b.comp (extBandMap q x.unop.2)) fun _ ↦ hb _) fun _ ↦ rfl
  naturality _ _ f := diagram_hom_ext fun _ _ _ ↦ LabelledSimplex.ext_label rfl fun _ _ _ ↦
    Subtype.ext (Prod.ext (congrArg b (extBandMap_affine q f.unop.val f.unop.property _)) rfl)

/-- The band over a standard simplex is in that over the extended one. -/
theorem extBandMap_stdPart {L : SimplexCategoryᵒᵖ} (s : T.obj L)
    (z : stdSimplex ℝ (Fin (L.unop.len + 1)) × B) :
    extBandMap q s (stdPart B L.unop.len z) = bandMap (q ≫ extSing.toSing P) s z :=
  Prod.ext (extSing.toSing_app_apply L _ z.1).symm rfl

/-- **The tangles on the band over standard simplices among those over extended ones.** -/
def stdBand : bandLabels (q ≫ extSing.toSing P) π ⟶ extBandLabels q π where
  app x := Labelled.map (pathMap (stdPart B x.unop.1.unop.len)
    fun z ↦ congrArg π (extBandMap_stdPart q x.unop.2 z)) fun _ ↦ rfl
  naturality _ _ _ := diagram_hom_ext fun _ _ _ ↦ LabelledSimplex.ext_label rfl fun _ _ _ ↦
    Subtype.ext (Prod.ext (Prod.ext (ExtSimplex.map_ofStdSimplex _ _).symm rfl) rfl)

/-- **They are weakly equivalent on every level.** -/
theorem isWeakEquivalence_stdBand (x : (Functor.Elements T)ᵒᵖ)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((stdBand q π).app x).app K) :=
  isWeakEquivalence_stdPart (fun z ↦ congrArg π (extBandMap_stdPart q x.unop.2 z)) K

/-- **Labels receiving the band receive both compatibly.** -/
theorem stdBand_receive :
    stdBand q π ≫ extBandReceive q π πX b hb = bandReceive (q ≫ extSing.toSing P) π πX b hb :=
  NatTrans.ext (funext fun x ↦ diagram_hom_ext fun _ _ _ ↦ LabelledSimplex.ext_label rfl
    fun _ _ _ ↦ Subtype.ext (Prod.ext (congrArg b (extBandMap_stdPart q x.unop.2 _)) rfl))

end TangleGeneral
