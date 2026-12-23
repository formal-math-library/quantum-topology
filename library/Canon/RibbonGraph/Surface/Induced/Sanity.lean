import Canon.RibbonGraph.Surface.Induced
import Canon.Lemmas.RibbonGraph.Surface.Induced
import Canon.Lemmas.RibbonGraph.Surface.StackHalves

/-!
# Tests for the functor of skein categories induced by an embedding of surfaces

* The image of a figure: the differential of a dilation times the identity multiplies the part
  of a vector along the surface by the ratio and keeps its part along the line; the image of
  the figure of the vertical ribbon over a framed point is the figure of the vertical ribbon
  over the image of the framed point; the image of a figure is the figure of the image diagram.
* Existence and uniqueness: for an orientation-preserving embedding exactly one functor has the
  prescribed values, and the induced functor is that one; it sends the morphism of a diagram to
  the morphism of every diagram that draws the image of its figure.
* Objects: a boundary goes to its image; the point at `x` framed by `ξ` goes to the point at
  the image of `x` framed by the image of `ξ` under the differential, with its colour and its
  direction; the functor is injective on objects.
* Morphisms: the morphism of a diagram goes to the morphism of its image under `f × id`, the
  vertical ribbon over a framed point to the vertical ribbon over its image, and a linear
  combination of diagrams to the combination of the images with the same coefficients; the
  functor is additive and commutes with multiples.
* The functor is well defined: the image keeps the four relations of the skein category, which
  are isotopy, stacking, vertical ribbons and the linear combinations that vanish in a cube.
* Dependence on the embedding: the identity induces the functor of the inclusion of an open
  subset in a larger one, and a composite induces the composite of the induced functors.
* Uniqueness: a linear functor that has the same values on the objects and on the morphisms of
  diagrams is the induced functor.
* The plane: the translations and the dilations of non-zero ratio, among them the half turn,
  are orientation-preserving embeddings; the functor of a translation moves a point and keeps
  its framing vector, the functor of a dilation multiplies the framing vector by the ratio, and
  the functor of a translation by a non-zero vector is not the functor of the inclusion.
* The halves of the stacking embedding of the square, which retract it onto its lower and its
  upper half: the functor of a half moves a point and halves the vertical part of its framing
  vector, and the two functors send boundaries to boundaries without a common position, whose
  union is the product of the two boundaries on objects.
-/

namespace RibbonGraphB

namespace SkeinCat

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] [T2Space N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (ℝ × ℝ) P] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ P]
  [IsOrientedAtlas P] [T2Space P]
  (f : M → N) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hinj : Function.Injective f)
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
  {U : Opens M} {V : Opens N} (hV : ∀ p ∈ U, f p ∈ V)

/-! ### The image of a figure -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] in
/-- The differential of the dilation of the plane with ratio `c`, times the identity of the
line, multiplies the part of a vector along the plane by `c` and keeps its part along the
line. -/
theorem surfaceMapDeriv_dilation (c : ℝ) (p : ℝ × ℝ) (v : ℝ × ℝ × ℝ) :
    surfaceMapDeriv (fun q : ℝ × ℝ => c • q) p v = (c * v.1, c * v.2.1, v.2.2) := by
  unfold surfaceMapDeriv
  rw [mfderiv_const_smul_plane_apply]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] [T2Space N] in
/-- The differential of `f × id` on vectors is the linear map `RibbonGraphB.mapDeriv`, which
the images of diagrams use. -/
theorem surfaceMapDeriv_eq_mapDeriv (p : M) (v : ℝ × ℝ × ℝ) :
    surfaceMapDeriv f p v = mapDeriv f p v :=
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] [T2Space N] in
/-- The image of a figure is its image `RibbonGraphB.SurfaceFigure.map` by the differentials
as linear maps. -/
theorem image_eq_map (T : SurfaceFigure M C) : T.image f = T.map f :=
  rfl

omit [BraidedCategory C] [Preadditive C] [T2Space N] in
include hf hinj in
/-- The image of the figure of the vertical ribbon over a framed point is the figure of the
vertical ribbon over the image of the framed point: the point is moved by the embedding, and
its framing vector by the differential. -/
theorem image_figure_vertical (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (X : C) (ε : Bool) :
    (SurfaceDiagram.vertical U ξ hξ hv X ε).figure.image f =
      (SurfaceDiagram.vertical V (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f ξ) (hV _ hξ)
        ((map_ne_zero_iff _ (injective_of_det_pos (hdet _))).2 hv) X ε).figure :=
  ((SurfaceDiagram.vertical U ξ hξ hv X ε).figure_map f V hf hV hinj.injOn
      fun p _ => hdet p).symm.trans
    (SurfaceDiagram.figure_eq_of_heq (SurfaceBoundary.map_single ξ hξ hv X ε f V hV hinj.injOn _)
      (SurfaceBoundary.map_single ξ hξ hv X ε f V hV hinj.injOn _)
      (SurfaceDiagram.map_vertical_heq ξ hξ hv X ε f V hf hV hinj.injOn _))

omit [BraidedCategory C] [Preadditive C] [T2Space N] in
/-- The image of a diagram under `f × id`: its figure is the image of the figure, its points
are the images `(f p, t)` of the points `(p, t)`, and its graph is the same. -/
theorem map_figure_support_graph {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (T : SurfaceDiagram U X Y) :
    (T.map f V hf hV hinj.injOn fun p _ => hdet p).figure = T.figure.image f ∧
      (T.map f V hf hV hinj.injOn fun p _ => hdet p).support =
        (fun p : M × ℝ => (f p.1, p.2)) '' T.support ∧
      (T.map f V hf hV hinj.injOn fun p _ => hdet p).graph = T.graph :=
  ⟨T.figure_map f V hf hV hinj.injOn _, T.support_map f V hf hV hinj.injOn _, rfl⟩

/-! ### Existence and uniqueness -/

include hf in
/-- For an orientation-preserving embedding exactly one functor of skein categories has the
values that the embedding prescribes, and the induced functor is that one. -/
theorem isInduced_induced_of_embedding :
    (∃! F : SkeinCat k θ U ⥤ SkeinCat k θ V,
        IsInduced k θ f hV hinj.injOn (fun p _ => hdet p) F) ∧
      IsInduced k θ f hV hinj.injOn (fun p _ => hdet p)
        (induced k θ f hV hinj.injOn fun p _ => hdet p) :=
  ⟨existsUnique_isInduced k θ f hf hinj hdet hV, isInduced_induced k θ f hf hinj hdet hV⟩

include hf in
/-- The induced functor sends the morphism of a diagram to the morphism of every diagram over
`V` that draws the image of its figure: which of these diagrams is taken does not matter. -/
theorem induced_map_homMk_of_figure {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (T : SurfaceDiagram U X Y)
    (T' : SurfaceDiagram V (X.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p))
      (Y.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p)))
    (h : T'.figure = T.figure.image f) :
    HEq ((induced k θ f hV hinj.injOn fun p _ => hdet p).map (homMk k θ T)) (homMk k θ T') :=
  (induced_map_homMk k θ f hf hinj hdet hV T).trans (heq_of_eq
    (homMk_eq_of_figure_eq k θ (h.trans (T.figure_map f V hf hV hinj.injOn _).symm)))

/-! ### Objects -/

include hf in
/-- On objects the induced functor sends a boundary, a finite set of framed, coloured, directed
points of `U`, to its image under the embedding. -/
theorem induced_obj_eq (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (induced k θ f hV hinj.injOn fun p _ => hdet p).obj (obj k θ X) =
      obj k θ (X.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p)) :=
  induced_obj k θ f hf hinj hdet hV X

include hf in
/-- The induced functor sends the object with the single point framed by the tangent vector
`ξ`, of colour `X` and direction `ε`, to the object with the single point framed by the image
of `ξ` under the tangent map of the embedding, of the same colour and direction: the point is
moved by the embedding and its framing by the differential. -/
theorem induced_obj_single (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0)
    (X : C) (ε : Bool) :
    (induced k θ f hV hinj.injOn fun p _ => hdet p).obj
        (obj k θ (SurfaceBoundary.single U ξ hξ hv X ε)) =
      obj k θ (SurfaceBoundary.single V (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f ξ) (hV _ hξ)
        ((map_ne_zero_iff _ (injective_of_det_pos (hdet _))).2 hv) X ε) :=
  (induced_obj k θ f hf hinj hdet hV _).trans
    (congrArg (obj k θ) (SurfaceBoundary.map_single ξ hξ hv X ε f V hV hinj.injOn _))

include hf in
/-- The induced functor is injective on objects: distinct sets of framed points of `U` have
distinct images. -/
theorem induced_obj_injective_of_embedding :
    Function.Injective (induced k θ f hV hinj.injOn fun p _ => hdet p).obj :=
  induced_obj_injective k θ f hf hinj hdet hV

/-! ### Morphisms -/

/-- On morphisms the induced functor sends the morphism of a diagram to the morphism of its
image under `f × id`, the diagram `RibbonGraphB.SurfaceDiagram.map` whose figure is the image
of the figure. The two are morphisms between equal objects, by `induced_obj_eq`. -/
theorem induced_map_homMk_eq {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (T : SurfaceDiagram U X Y) :
    (T.map f V hf hV hinj.injOn fun p _ => hdet p).figure = T.figure.image f ∧
      HEq ((induced k θ f hV hinj.injOn fun p _ => hdet p).map (homMk k θ T))
        (homMk k θ (T.map f V hf hV hinj.injOn fun p _ => hdet p)) :=
  ⟨T.figure_map f V hf hV hinj.injOn _, induced_map_homMk k θ f hf hinj hdet hV T⟩

include hf in
/-- The induced functor sends the morphism of the vertical ribbon over a framed point to the
morphism of the vertical ribbon over the image of the framed point. -/
theorem induced_map_vertical (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (X : C) (ε : Bool) :
    HEq ((induced k θ f hV hinj.injOn fun p _ => hdet p).map
        (homMk k θ (SurfaceDiagram.vertical U ξ hξ hv X ε)))
      (homMk k θ (SurfaceDiagram.vertical V (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f ξ)
        (hV _ hξ) ((map_ne_zero_iff _ (injective_of_det_pos (hdet _))).2 hv) X ε)) :=
  (induced_map_homMk k θ f hf hinj hdet hV _).trans
    (homMk_heq k θ (SurfaceBoundary.map_single ξ hξ hv X ε f V hV hinj.injOn _)
      (SurfaceBoundary.map_single ξ hξ hv X ε f V hV hinj.injOn _)
      (SurfaceDiagram.map_vertical_heq ξ hξ hv X ε f V hf hV hinj.injOn _))

/-- The induced functor sends a linear combination of diagrams to the linear combination of
their images with the same coefficients. -/
theorem induced_map_sum_eq {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} (c : Fin n → k)
    (T : Fin n → SurfaceDiagram U X Y) :
    HEq ((induced k θ f hV hinj.injOn fun p _ => hdet p).map (∑ i, c i • homMk k θ (T i)))
      (∑ i, c i • homMk k θ ((T i).map f V hf hV hinj.injOn fun p _ => hdet p)) :=
  induced_map_sum k θ f hf hinj hdet hV c T

include hf in
/-- The induced functor is additive and commutes with multiples. -/
theorem induced_map_add_and_smul {A B : SkeinCat k θ U} (a : k) (g h : A ⟶ B) :
    (induced k θ f hV hinj.injOn fun p _ => hdet p).map (g + h) =
        (induced k θ f hV hinj.injOn fun p _ => hdet p).map g +
          (induced k θ f hV hinj.injOn fun p _ => hdet p).map h ∧
      (induced k θ f hV hinj.injOn fun p _ => hdet p).map (a • g) =
        a • (induced k θ f hV hinj.injOn fun p _ => hdet p).map g :=
  ⟨induced_map_add k θ f hf hinj hdet hV g h, induced_map_smul k θ f hf hinj hdet hV a g⟩

/-! ### The functor is well defined -/

omit [BraidedCategory C] [Preadditive C] in
/-- The images of isomorphic diagrams are isomorphic, the image of a stack of two diagrams is a
stack of their images, and the image of a diagram of vertical ribbons is one. -/
theorem map_isomorphic_isStack_isVertical {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} :
    (∀ {T T' : SurfaceDiagram U X Y}, T.Isomorphic T' →
      (T.map f V hf hV hinj.injOn fun p _ => hdet p).Isomorphic
        (T'.map f V hf hV hinj.injOn fun p _ => hdet p)) ∧
    (∀ {F : SurfaceDiagram U X Y} {G : SurfaceDiagram U Y Z} {H : SurfaceDiagram U X Z},
      F.IsStack G H → (F.map f V hf hV hinj.injOn fun p _ => hdet p).IsStack
        (G.map f V hf hV hinj.injOn fun p _ => hdet p)
        (H.map f V hf hV hinj.injOn fun p _ => hdet p)) ∧
    ∀ {E : SurfaceDiagram U X X}, E.IsVertical →
      (E.map f V hf hV hinj.injOn fun p _ => hdet p).IsVertical :=
  ⟨fun h => h.map f V hf hV hinj hdet, fun h => h.map f V hf hV hinj.injOn fun p _ => hdet p,
    fun h => h.map f V hf hV hinj.injOn fun p _ => hdet p⟩

omit [T2Space N] in
/-- The images of the diagrams of a linear combination that vanishes in a cube form, with the
same coefficients, a linear combination that vanishes in a cube. -/
theorem map_isCubeRelation {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} {c : Fin n → k}
    {T : Fin n → SurfaceDiagram U X Y} (h : SurfaceDiagram.IsCubeRelation k θ c T) :
    SurfaceDiagram.IsCubeRelation k θ c fun i =>
      (T i).map f V hf hV hinj.injOn fun p _ => hdet p :=
  h.map f V hf hV hinj.injOn (fun p _ => hdet p) k θ

/-! ### Dependence on the embedding -/

/-- The identity of a surface induces, from the skein category of an open subset `U` to that of
a larger open subset `W`, the functor of the inclusion. -/
theorem induced_id_eq_inclusion [T2Space M] {W : Opens M} (h : U ≤ W) :
    induced k θ (id : M → M) (fun _ hp => h hp) Function.injective_id.injOn
      (fun p _ => det_mfderiv_id_pos p) = inclusion k θ (C := C) h :=
  induced_id k θ h contMDiff_id Function.injective_id det_mfderiv_id_pos _

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] [T2Space N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ P] [IsOrientedAtlas P]
  [T2Space P] in
include hf hinj hdet in
/-- A composite of orientation-preserving embeddings is one: it is smooth and injective, and
its differentials have a positive determinant. -/
theorem comp_embedding (g : N → P) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g)
    (hinj' : Function.Injective g)
    (hdet' : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (g ∘ f) ∧ Function.Injective (g ∘ f) ∧
      ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (g ∘ f) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det :=
  ⟨hg.comp hf, hinj'.comp hinj, fun p =>
    (mul_pos (hdet' (f p)) (hdet p)).trans_eq (det_mfderiv_comp (hg.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))).symm⟩

include hf in
/-- A composite of embeddings induces the composite of the induced functors. -/
theorem induced_comp_eq (g : N → P) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g)
    (hinj' : Function.Injective g)
    (hdet' : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    {W : Opens P} (hW : ∀ p ∈ V, g p ∈ W) :
    (induced k θ f hV hinj.injOn fun p _ => hdet p) ⋙
        (induced k θ (C := C) g hW hinj'.injOn fun p _ => hdet' p) =
      induced k θ (g ∘ f) (fun p hp => hW _ (hV p hp)) (hinj'.comp hinj).injOn
        fun p _ => (comp_embedding f hf hinj hdet g hg hinj' hdet').2.2 p :=
  induced_comp k θ f hf hinj hdet hV g hg hinj' hdet' hW
    (comp_embedding f hf hinj hdet g hg hinj' hdet').1 (hinj'.comp hinj)
    (comp_embedding f hf hinj hdet g hg hinj' hdet').2.2 _

/-! ### Uniqueness -/

/-- The induced functor is the only linear functor of skein categories that sends every
boundary to its image and the morphism of every diagram to the morphism of its image. -/
theorem eq_induced_of_values {G : SkeinCat k θ U ⥤ SkeinCat k θ V} [G.Additive] [G.Linear k]
    (hobj : ∀ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, G.obj (obj k θ X) =
      obj k θ (X.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p)))
    (hmap : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
      HEq (G.map (homMk k θ T)) (homMk k θ (T.map f V hf hV hinj.injOn fun p _ => hdet p))) :
    G = (induced k θ f hV hinj.injOn fun p _ => hdet p) :=
  eq_induced k θ f hf hinj hdet hV (fun _ _ => G.map_add) (fun a g => G.map_smul a g) hobj hmap

/-! ### The plane -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] in
/-- The translations of the plane and its dilations with non-zero ratio are
orientation-preserving embeddings: they are smooth and injective, and their differentials have
a positive determinant. -/
theorem translation_dilation_embedding (a : ℝ × ℝ) (c : ℝ) (hc : c ≠ 0) :
    (ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ => q + a) ∧
      Function.Injective (fun q : ℝ × ℝ => q + a) ∧
      ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => q + a) p :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det) ∧
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ => c • q) ∧
      Function.Injective (fun q : ℝ × ℝ => c • q) ∧
      ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q) p :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det :=
  ⟨⟨contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const), add_left_injective a,
      det_mfderiv_add_const_plane_pos a⟩,
    contMDiff_iff_contDiff.2 (contDiff_id.const_smul c),
    smul_right_injective (ℝ × ℝ) hc, det_mfderiv_const_smul_plane_pos hc⟩

/-- The functor induced by a translation of the plane moves a point and keeps its framing
vector: the object with the single point at `p` framed by `v` goes to the object with the
single point at `p + a` framed by `v`. -/
theorem induced_translation_obj_single (a p v : ℝ × ℝ) (hv : v ≠ 0) (X : C) (ε : Bool)
    {U V : Opens (ℝ × ℝ)} (hp : p ∈ U) (hV : ∀ q ∈ U, q + a ∈ V) :
    (induced k θ (fun q : ℝ × ℝ => q + a) hV (add_left_injective a).injOn
        fun q _ => det_mfderiv_add_const_plane_pos a q).obj (obj k θ
        (SurfaceBoundary.single U (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hp hv X ε)) =
      obj k θ (SurfaceBoundary.single V (⟨p + a, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        (hV p hp) hv X ε) :=
  (induced_obj k θ _ (contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const))
    (add_left_injective a) (det_mfderiv_add_const_plane_pos a) hV _).trans (congrArg (obj k θ)
    (SurfaceBoundary.map_single_add_const a p v hv X ε U V hp hV (add_left_injective a).injOn _))

/-- The functor induced by the dilation of the plane with non-zero ratio `c`, which for `c = -1`
is the half turn, carries the framing by the differential: the object with the single point at
`p` framed by `v` goes to the object with the single point at `c • p` framed by `c • v`. -/
theorem induced_dilation_obj_single (c : ℝ) (hc : c ≠ 0) (p v : ℝ × ℝ) (hv : v ≠ 0) (X : C)
    (ε : Bool) {U V : Opens (ℝ × ℝ)} (hp : p ∈ U) (hV : ∀ q ∈ U, c • q ∈ V) :
    (induced k θ (fun q : ℝ × ℝ => c • q) hV (smul_right_injective (ℝ × ℝ) hc).injOn
        fun q _ => det_mfderiv_const_smul_plane_pos hc q).obj (obj k θ
        (SurfaceBoundary.single U (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hp hv X ε)) =
      obj k θ (SurfaceBoundary.single V (⟨c • p, c • v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        (hV p hp) (smul_ne_zero hc hv) X ε) :=
  (induced_obj k θ _ (contMDiff_iff_contDiff.2 (contDiff_id.const_smul c))
    (smul_right_injective (ℝ × ℝ) hc) (det_mfderiv_const_smul_plane_pos hc) hV _).trans
    (congrArg (obj k θ) (SurfaceBoundary.map_single_const_smul c p v hv (smul_ne_zero hc hv) X ε
      U V hp hV (smul_right_injective (ℝ × ℝ) hc).injOn _))

/-- The functor induced by a translation of the plane by a non-zero vector, from the skein
category of a non-empty open subset to that of a larger one, is not the functor of the
inclusion. -/
theorem induced_translation_ne_inclusion (a p : ℝ × ℝ) (ha : a ≠ 0) (X : C)
    {U V : Opens (ℝ × ℝ)} (hp : p ∈ U) (h : U ≤ V) (hV : ∀ q ∈ U, q + a ∈ V) :
    (induced k θ (fun q : ℝ × ℝ => q + a) hV (add_left_injective a).injOn
        fun q _ => det_mfderiv_add_const_plane_pos a q) ≠ inclusion k θ (C := C) h := by
  intro e
  have hv : ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.fst h0 : (1 : ℝ) = 0)
  have e1 := congrArg (fun G : SkeinCat k θ U ⥤ SkeinCat k θ V => G.obj (obj k θ
    (SurfaceBoundary.single U (⟨p, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      hp hv X true))) e
  have e2 : obj k θ (SurfaceBoundary.single V
      (⟨p + a, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (hV p hp) hv X true) =
      obj k θ ((SurfaceBoundary.single U
        (⟨p, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hp hv X true).inclusion h) :=
    (induced_translation_obj_single k θ a p _ hv X true hp hV).symm.trans e1
  have e3 := congrArg SurfaceBoundary.pts ((obj_bijective k θ).1 e2)
  have e4 : ((⟨p + a, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, true) =
      ((⟨p, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, true) :=
    singleton_eq_singleton_iff.1 e3
  have e5 : p + a = p :=
    congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool => z.1.proj) e4
  exact ha (add_eq_left.1 e5)

/-! ### The halves of the stacking embedding -/

/-- The functor induced by the map `(x, y) ↦ (x, c * y + d)` of the plane, an
orientation-preserving embedding of the open square in itself when `0 < c`, `0 ≤ d` and
`c + d ≤ 1`. For `c = 1 / 2` and `d = 0` or `d = 1 / 2` these are the two halves of the stacking
embedding of the square, which retract it onto its lower and its upper half. The object with
the single point at `p` framed by `v` goes to the object with the single point at
`(p.1, c * p.2 + d)` framed by `(v.1, c * v.2)`. -/
theorem induced_stack_half_obj_single (c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (hcd : c + d ≤ 1)
    (p v : ℝ × ℝ) (hv : v ≠ 0) (X : C) (ε : Bool) (hp : p ∈ openSquareOpens) :
    (induced k θ (fun q : ℝ × ℝ => (q.1, c * q.2 + d))
        (fun _ hq => mul_snd_add_mem_openSquare hc hd hcd hq)
        (injective_mul_snd_add_plane hc.ne' d).injOn
        fun q _ => det_mfderiv_mul_snd_add_plane_pos hc d q).obj (obj k θ
        (SurfaceBoundary.single openSquareOpens
          (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hp hv X ε)) =
      obj k θ (SurfaceBoundary.single openSquareOpens
        (⟨(p.1, c * p.2 + d), (v.1, c * v.2)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
        (mul_snd_add_mem_openSquare hc hd hcd hp) (mul_snd_ne_zero hc.ne' hv) X ε) :=
  (induced_obj k θ _ (contMDiff_mul_snd_add_plane c d) (injective_mul_snd_add_plane hc.ne' d)
    (det_mfderiv_mul_snd_add_plane_pos hc d)
    (fun _ hq => mul_snd_add_mem_openSquare hc hd hcd hq) _).trans (congrArg (obj k θ)
    (SurfaceBoundary.map_single_mul_snd_add c d p v hv (mul_snd_ne_zero hc.ne' hv) X ε
      openSquareOpens openSquareOpens hp (fun _ hq => mul_snd_add_mem_openSquare hc hd hcd hq)
      (injective_mul_snd_add_plane hc.ne' d).injOn _))

/-- The stacking product on objects, through the functors induced by two maps
`(x, y) ↦ (x, c * y + d)` and `(x, y) ↦ (x, c' * y + d')` of the open square in itself of which
the first ends below the height where the second begins, as the lower half `c = 1 / 2`, `d = 0`
and the upper half `c' = 1 / 2`, `d' = 1 / 2` of the stacking embedding. The first functor
sends the object of a boundary `A` and the second that of a boundary `B` to the objects of
boundaries without a common position: their union is a boundary, which has as many points as
`A` and `B` together. -/
theorem induced_stack_obj (c d c' d' : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (hcd : c + d ≤ d')
    (hc' : 0 < c') (hcd' : c' + d' ≤ 1)
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C) :
    ∃ A' B' Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C,
      (induced k θ (fun q : ℝ × ℝ => (q.1, c * q.2 + d))
        (fun _ hq => mul_snd_add_mem_openSquare hc hd (by linarith) hq)
        (injective_mul_snd_add_plane hc.ne' d).injOn
        fun q _ => det_mfderiv_mul_snd_add_plane_pos hc d q).obj (obj k θ A) = obj k θ A' ∧
      (induced k θ (fun q : ℝ × ℝ => (q.1, c' * q.2 + d'))
        (fun _ hq => mul_snd_add_mem_openSquare hc' (by linarith) hcd' hq)
        (injective_mul_snd_add_plane hc'.ne' d').injOn
        fun q _ => det_mfderiv_mul_snd_add_plane_pos hc' d' q).obj (obj k θ B) = obj k θ B' ∧
      Z.pts = A'.pts ∪ B'.pts ∧ Z.pts.ncard = A.pts.ncard + B.pts.ncard := by
  have hd' : 0 ≤ d' := by linarith
  have hcd1 : c + d ≤ 1 := by linarith
  have hV : ∀ q ∈ openSquareOpens, ((q.1, c * q.2 + d) : ℝ × ℝ) ∈ openSquareOpens :=
    fun _ hq => mul_snd_add_mem_openSquare hc hd hcd1 hq
  have hV' : ∀ q ∈ openSquareOpens, ((q.1, c' * q.2 + d') : ℝ × ℝ) ∈ openSquareOpens :=
    fun _ hq => mul_snd_add_mem_openSquare hc' hd' hcd' hq
  set A' := A.map (fun q : ℝ × ℝ => (q.1, c * q.2 + d)) openSquareOpens hV
    (injective_mul_snd_add_plane hc.ne' d).injOn
    (fun p _ => injective_of_det_pos (det_mfderiv_mul_snd_add_plane_pos hc d p))
  set B' := B.map (fun q : ℝ × ℝ => (q.1, c' * q.2 + d')) openSquareOpens hV'
    (injective_mul_snd_add_plane hc'.ne' d').injOn
    (fun p _ => injective_of_det_pos (det_mfderiv_mul_snd_add_plane_pos hc' d' p))
  have hne : ∀ a ∈ A'.pts, ∀ b ∈ B'.pts, a.1.proj ≠ b.1.proj := by
    rintro _ ⟨a₀, ha₀, rfl⟩ _ ⟨b₀, hb₀, rfl⟩
    exact mul_snd_add_ne_of_mem_openSquare hc hc' hcd (A.mem_surface a₀ ha₀)
      (B.mem_surface b₀ hb₀)
  have hdisj : Disjoint A'.pts B'.pts := by
    rw [Set.disjoint_left]
    intro a ha hb
    exact hne a ha a hb rfl
  refine ⟨A', B', ⟨A'.pts ∪ B'.pts, A'.finite.union B'.finite, ?_, ?_, ?_⟩, ?_, ?_, rfl, ?_⟩
  · rintro a (ha | ha)
    · exact A'.mem_surface a ha
    · exact B'.mem_surface a ha
  · rintro a (ha | ha)
    · exact A'.framing_ne_zero a ha
    · exact B'.framing_ne_zero a ha
  · rintro a (ha | ha) b (hb | hb) h
    · exact A'.position_injective a ha b hb h
    · exact absurd h (hne a ha b hb)
    · exact absurd h.symm (hne b hb a ha)
    · exact B'.position_injective a ha b hb h
  · exact induced_obj k θ _ (contMDiff_mul_snd_add_plane c d)
      (injective_mul_snd_add_plane hc.ne' d) (det_mfderiv_mul_snd_add_plane_pos hc d) hV A
  · exact induced_obj k θ _ (contMDiff_mul_snd_add_plane c' d')
      (injective_mul_snd_add_plane hc'.ne' d') (det_mfderiv_mul_snd_add_plane_pos hc' d') hV' B
  · exact (Set.ncard_union_eq hdisj A'.finite B'.finite).trans (congrArg₂ (· + ·)
      (SurfaceBoundary.ncard_map A _ _ _ _ _) (SurfaceBoundary.ncard_map B _ _ _ _ _))

end SkeinCat

end RibbonGraphB
