import Canon.TangleGeneral.Descent.Proofs.Reading
import Canon.TangleGeneral.Glued.Proofs.PrismedOver
import Canon.TangleGeneral.Labels.Proofs.SimplexFaces

/-!
# Configurations on a band over the parameters of the caps

Let a band `B` lie over every parameter in `P` with planes along it.  A configuration over a
simplex `s` of parameters is a family, parametrised by the simplex, of maps out of the tangles
labelled by the paths of planes that end on `s × B`.  These configurations form a simplicial set
over the parameters, those equal to a given map on the empty tangles its fibre.  A theory on
labels receiving the band gives sections of it.

## Main definitions

* `TangleGeneral.bandLabels q π`: the tangles labelled on the band over the simplices.
* `TangleGeneral.bandSpace q π Z`, `bandFibre q π c`: configurations, and those over `c`.
* `TangleGeneral.bandFibreSection`: the sections of theories.

## Main results

* `TangleGeneral.fibration_bandLabel_bandRestrict`, `fibration_bandFibreLabel`: the projections
  of configurations in a target are fibrations.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherTangle TangleGeneral.Labels
open TangleGeneral.Local (Diagram)
open TangleGeneral.Glued
open TangleGeneral.Descent (Planes singularSpace affineMap)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {r e n : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ singularSpace P) (π : C(P × B, Planes r e n))

/-- The band over a simplex of parameters, in the band. -/
abbrev bandMap {L : SimplexCategoryᵒᵖ} (s : T.obj L) :
    C(stdSimplex ℝ (Fin (L.unop.len + 1)) × B, P × B) :=
  ((TopCat.of P).toSSetObjEquiv L (q.app L s)).prodMap (ContinuousMap.id B)

/-- The planes along the band over a simplex. -/
abbrev bandPlanes {L : SimplexCategoryᵒᵖ} (s : T.obj L) :
    C(stdSimplex ℝ (Fin (L.unop.len + 1)) × B, Planes r e n) :=
  π.comp (bandMap q s)

/-- An operator moves the band affinely. -/
abbrev bandAffine (B : Type) [TopologicalSpace B] {m m' : SimplexCategory} (φ : m' ⟶ m) :
    C(stdSimplex ℝ (Fin (m'.len + 1)) × B, stdSimplex ℝ (Fin (m.len + 1)) × B) :=
  (affineMap φ).prodMap (ContinuousMap.id B)

/-- The singular simplex of an image is the simplex along the affine map. -/
theorem singular_apply_affine {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    {x : (singularSpace P).obj L} {x' : (singularSpace P).obj L'}
    (h : (singularSpace P).map θ x = x') (z : stdSimplex ℝ (Fin (L'.unop.len + 1))) :
    (TopCat.of P).toSSetObjEquiv L x (affineMap θ.unop z) =
      (TopCat.of P).toSSetObjEquiv L' x' z := by
  subst h
  rfl

/-- The band over an image of a simplex. -/
theorem bandMap_affine {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') {s : T.obj L} {s' : T.obj L'}
    (h : T.map θ s = s') (z : stdSimplex ℝ (Fin (L'.unop.len + 1)) × B) :
    bandMap q s (bandAffine B θ.unop z) = bandMap q s' z := by
  have h' : (singularSpace P).map θ (q.app L s) = q.app L' s' := by
    rw [← h]
    exact (NatTrans.naturality_apply q θ s).symm
  have key := singular_apply_affine θ h' z.1
  simp only [bandMap, bandAffine, ContinuousMap.prodMap_apply, Prod.map]
  rw [key]
  rfl

/-- The planes over an image of a simplex. -/
theorem bandPlanes_affine {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') {s : T.obj L} {s' : T.obj L'}
    (h : T.map θ s = s') (z : stdSimplex ℝ (Fin (L'.unop.len + 1)) × B) :
    bandPlanes q π s (bandAffine B θ.unop z) = bandPlanes q π s' z :=
  congrArg π (bandMap_affine q θ h z)

/-- Moving the paths affinely twice is moving them along the composite. -/
theorem pathMap_bandAffine_comp {m₀ m₁ m₂ : SimplexCategory} (φ : m₀ ⟶ m₁) (ψ : m₁ ⟶ m₂)
    {π₀ : C(stdSimplex ℝ (Fin (m₀.len + 1)) × B, Planes r e n)}
    {π₁ : C(stdSimplex ℝ (Fin (m₁.len + 1)) × B, Planes r e n)}
    {π₂ : C(stdSimplex ℝ (Fin (m₂.len + 1)) × B, Planes r e n)}
    (h₁ : ∀ z, π₁ (bandAffine B φ z) = π₀ z) (h₂ : ∀ z, π₂ (bandAffine B ψ z) = π₁ z)
    (h₃ : ∀ z, π₂ (bandAffine B (φ ≫ ψ) z) = π₀ z) :
    pathMap (bandAffine B (φ ≫ ψ)) h₃ =
      (pathMap (bandAffine B ψ) h₂).comp (pathMap (bandAffine B φ) h₁) := by
  refine ContinuousMap.ext fun w ↦ Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl)
  exact (stdSimplex.map_comp_apply (⇑φ.toOrderHom) (⇑ψ.toOrderHom) w.1.1.1).symm

/-- Equal maps of labels act equally. -/
theorem labelled_map_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {u : C(X, Planes r e n)} {w : C(Y, Planes r e n)} {f f' : C(X, Y)} (h : f = f')
    (hf : ∀ x, w (f x) = u x) (hf' : ∀ x, w (f' x) = u x) :
    Labelled.map f hf = Labelled.map f' hf' := by
  subst h
  rfl

/-- **The tangles labelled by the paths which end on the band over a simplex.** -/
def bandLabels : (Functor.Elements T)ᵒᵖ ⥤ Diagram (e + n) where
  obj x := Labelled (pathStart (bandPlanes q π x.unop.2))
  map f := Labelled.map (pathMap (bandAffine B f.unop.val.unop)
    fun z ↦ bandPlanes_affine q π f.unop.val f.unop.property z) fun _ ↦ rfl
  map_id x := by
    refine diagram_hom_ext fun K l σ ↦ ?_
    exact LabelledSimplex.ext_label rfl fun _ _ _ ↦
      Subtype.ext (Prod.ext (Prod.ext (stdSimplex.map_id_apply _) rfl) rfl)
  map_comp f g := by
    refine Eq.trans ?_ (Labelled.map_comp_map _ _ _ _).symm
    exact labelled_map_congr (pathMap_bandAffine_comp f.unop.val.unop g.unop.val.unop _ _ _) _ _

/-- The empty tangles on the band. -/
def bandBase : (Functor.const _).obj (HigherBord.IntN (e + n)) ⟶ bandLabels q π where
  app x := emptyLabelled (pathStart (bandPlanes q π x.unop.2))
  naturality _ _ _ := (Category.id_comp _).trans (emptyLabelled_map _ fun _ ↦ rfl).symm

variable {X : Type} [TopologicalSpace X] (πX : C(X, Planes r e n)) (b : C(P × B, X))
  (hb : ∀ z, πX (b z) = π z)

/-- Labels receiving the band receive the tangles labelled on it. -/
def bandReceive : bandLabels q π ⟶ (Functor.const _).obj (Labelled (pathStart πX)) where
  app x := Labelled.map (pathMap (b.comp (bandMap q x.unop.2)) fun _ ↦ hb _) fun _ ↦ rfl
  naturality x y f := by
    refine diagram_hom_ext fun K l σ ↦ ?_
    exact LabelledSimplex.ext_label rfl fun _ _ _ ↦ Subtype.ext (Prod.ext
      (congrArg b (bandMap_affine q f.unop.val f.unop.property _)) rfl)

/-- The base on the band goes to the base of the labels. -/
theorem bandBase_receive (x : (Functor.Elements T)ᵒᵖ) :
    (bandBase q π).app x ≫ (bandReceive q π πX b hb).app x = emptyLabelled (pathStart πX) :=
  emptyLabelled_map _ _

variable (Z : Diagram (e + n))

/-- **The configurations on the band.** -/
abbrev bandSpace : SSet.{0} :=
  singOver (prismedOver (bandLabels q π)) Z

/-- The parameters of a configuration. -/
abbrev bandLabel : bandSpace q π Z ⟶ T :=
  singOverLabel _ _

/-- The restriction to the empty tangles. -/
abbrev bandRestrict : bandSpace q π Z ⟶ mapSpace (HigherBord.IntN (e + n)) Z :=
  singOverValue Z (baseOver (bandBase q π))

variable {Z} (c : HigherBord.IntN (e + n) ⟶ Z)

/-- **The configurations over `c`.** -/
abbrev bandFibre : SSet.{0} :=
  pullback (bandRestrict q π Z) (SSet.const (X := Δ[0]) (mapSpace.ofHom c))

/-- They are configurations. -/
abbrev bandFibreι : bandFibre q π c ⟶ bandSpace q π Z :=
  pullback.fst _ _

/-- The parameters of a configuration over `c`. -/
abbrev bandFibreLabel : bandFibre q π c ⟶ T :=
  bandFibreι q π c ≫ bandLabel q π Z

/-- The sections of theories over `c`. -/
def bandFibreSection :
    Descent.theories c πX ⟶ sectionSpace (bandFibreLabel q π c) :=
  fibreSection (g := prismMap (emptyLabelled (pathStart πX))) Z
    (receiveOver (bandReceive q π πX b hb)) (baseOver (bandBase q π))
    (baseOver_receiveOver _ _ _ (bandBase_receive q π πX b hb)) _

/-- The band moved by a face of a simplex. -/
theorem bandLabels_map_face {m : ℕ} (s : T _⦋m + 1⦌) (i : Fin (m + 2)) :
    (bandLabels q π).map (face s i) = Labelled.map
      (pathMap (simplexFace B i) fun z ↦ bandPlanes_affine q π (SimplexCategory.δ i).op rfl z)
      fun _ ↦ rfl :=
  rfl

/-- The faces of the band meet over the empty tangles. -/
theorem meetsOver_bandBase : MeetsOver (baseOver (bandBase q π)) := by
  refine meetsOver_baseOver _ (fun x ↦ ?_) (fun m s i ↦ ?_) (fun m s i K l y ↦ ?_)
    (fun m i j hij s s' h₁ h₂ K l y y' h ↦ ?_) fun m s i ↦ ?_
  · exact (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (NatTrans.mono_iff_mono_app _).2 fun _ ↦
      (mono_iff_injective _).2 fun _ _ e ↦ (congrArg (fun σ ↦ σ.I) e :)
  · rw [bandLabels_map_face]
    exact mono_simplexFace i _
  · rw [bandLabels_map_face]
    rintro ⟨I, hI⟩
    exact ⟨I, emptyLabelled_eq_of_map _ _ y I hI.symm⟩
  · exact exists_simplexFace hij
      (fun z ↦ bandPlanes_affine q π (SimplexCategory.δ i.castSucc).op rfl z)
      (fun z ↦ bandPlanes_affine q π (SimplexCategory.δ j.succ).op rfl z)
      (fun z ↦ bandPlanes_affine q π (SimplexCategory.δ j).op h₁ z)
      (fun z ↦ bandPlanes_affine q π (SimplexCategory.δ i).op h₂ z) y y' h
  · rw [bandLabels_map_face]
    exact isLocal_simplexFace i _

variable (Z) in
/-- **The projection of the configurations and their restriction form a fibration.** -/
theorem fibration_bandLabel_bandRestrict (hZ : Local.IsTarget Z) :
    Fibration (lift (bandLabel q π Z) (bandRestrict q π Z)) :=
  (meetsOver_bandBase q π).fibration hZ

/-- **The configurations over `c` are a fibration over the parameters.** -/
theorem fibration_bandFibreLabel (hZ : Local.IsTarget Z) :
    Fibration (bandFibreLabel q π c) := by
  have := fibration_bandLabel_bandRestrict q π Z hZ
  exact fibration_fibreLabel _

end TangleGeneral
