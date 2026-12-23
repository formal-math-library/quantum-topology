import Canon.RibbonGraph.Surface.Punctured
import Canon.Lemmas.RibbonGraph.Surface.CouponFunctor
import Canon.Lemmas.RibbonGraph.Surface.SkeinWeight

/-!
# Tests for the functor from a ribbon category to the skein category of a punctured surface

* The functor of points and coupons: for a ribbon structure exactly one functor has the values
  that define it, and it has them.
* Values of the functor `P`: the object `P(V)` has the single point `x(-2, 0)` of colour `V`,
  framed by the image of the first coordinate direction; the morphism `P(f)` is the morphism of
  the image, in the collar, of every drawing of every expression in elementary graphs whose
  value under the functor of Reshetikhin and Turaev is `f`, and such drawings exist: of the
  coupon of colour `f`, and of the ribbon with a full twist for the twist of a colour.
* Properties: `P` is linear, injective on objects, does not take the empty object as a value,
  is the only functor with its values on the coupons, and is natural in the surface.
* No choice and the default: every functor with the values of the functor of points and coupons
  gives `P`, and where not exactly one functor has them `P` is constant at the empty object.
* Examples: for the plane without the closed unit disk the point is `(-2, 0)`, framed by
  `(1, 0)`; with coefficients in graded lines over the field with two elements `P` is faithful.
-/

namespace RibbonGraphB

namespace SkeinCat

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Manifold

universe w v u

/-! ### The functor of points and coupons -/

section Coupon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {U : Opens (ℝ × ℝ)}

/-- For a ribbon structure, over an open subset of the plane that contains the closed unit
square, exactly one functor has the values that define the functor of points and coupons. -/
theorem existsUnique_isCouponFunctor (hθ : TensorCat.IsRibbon θ) (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hc : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U) :
    ∃! F : C ⥤ SkeinCat k θ U, IsCouponFunctor k θ hc F := by
  obtain ⟨F, hF⟩ : ∃ F : C ⥤ SkeinCat k θ U, IsCouponFunctor k θ hc F :=
    exists_functor_point_coupon k θ hθ hU (openSquareOpens_le_of_Icc_subset hU) hc _
  exact ⟨F, hF, fun G hG =>
    functor_point_coupon_unique k θ (openSquareOpens_le_of_Icc_subset hU) hG.2 hF.2⟩

/-- For a ribbon structure, over an open subset of the plane that contains the closed unit
square, the functor of points and coupons has the values that define it. -/
theorem isCouponFunctor_couponFunctor (hθ : TensorCat.IsRibbon θ) (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hc : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U) : IsCouponFunctor k θ hc (couponFunctor k θ hc) := by
  have h := existsUnique_isCouponFunctor k θ hθ hU hc
  unfold couponFunctor
  rw [dif_pos h]
  exact h.exists.choose_spec

/-- Over an open subset of the plane that contains the closed unit square, every functor with
the values that define the functor of points and coupons is that functor. -/
theorem couponFunctor_eq (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) {hc : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U}
    {F : C ⥤ SkeinCat k θ U} (hF : IsCouponFunctor k θ hc F) : couponFunctor k θ hc = F := by
  have h : ∃! F : C ⥤ SkeinCat k θ U, IsCouponFunctor k θ hc F := ⟨F, hF, fun G hG =>
    functor_point_coupon_unique k θ (openSquareOpens_le_of_Icc_subset hU) hG.2 hF.2⟩
  unfold couponFunctor
  rw [dif_pos h]
  exact functor_point_coupon_unique k θ (openSquareOpens_le_of_Icc_subset hU)
    h.exists.choose_spec.2 hF.2

end Coupon

/-! ### The functor `P` -/

section Punctured

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] [T2Space N]
  (x : ℝ × ℝ → N) (hx : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ x) (hinj : Function.Injective x)
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)

/-- The value of `P` on objects, `P(V) = 1 ◁ V`. For a ribbon structure, the object `P(V)` of
the skein category of the punctured surface has exactly one point: the point `x(-2, 0)` of the
collar, on the negative first axis, framed by the image of the first coordinate direction under
the differential of `x`, of colour `V` and direction `+`. -/
theorem puncturedFunctor_obj (hθ : TensorCat.IsRibbon θ) (V : C) :
    ∃ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (puncture x hx.continuous) C,
      X.pts = {((⟨x (-2, 0),
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x (-2, 0) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0)⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) N), V, true)} ∧
      (puncturedFunctor k θ x hx hinj hdet).obj V = obj k θ X := by
  have hmem : x (-2, 0) ∈ puncture x hx.continuous :=
    notMem_image_unitDisk hinj (by norm_num)
  have hv : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x (-2, 0) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) ≠ 0 :=
    (map_ne_zero_iff _ (injective_of_det_pos (hdet _))).2
      fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℝ) = 0)
  refine ⟨SurfaceBoundary.single _ ⟨x (-2, 0), _⟩ hmem hv V true, rfl, ?_⟩
  have hF := isCouponFunctor_couponFunctor k θ hθ Icc_subset_collarDisk centre_mem_collarDisk
  unfold puncturedFunctor
  rw [Functor.comp_obj, hF.1 V]
  exact induced_comp_add_const_obj_point k θ x hx hinj hdet collarShift (-2, 0)
    (by unfold collarShift; ext <;> norm_num) _ _ _ _ V true hmem hv

/-- The value of `P` on morphisms, `P(f) = id ◁ f`. For a ribbon structure, let `D` be an
expression in elementary graphs, from the point of colour `V` to the point of colour `W`, whose
value under the functor of Reshetikhin and Turaev is `f`. Then `P(f)` is the morphism of the
image of every diagram over the disk that acts, from the point of colour `V` to the point of
colour `W` at its centre, that has the figure of `D`: the image under the embedding of the disk
into the punctured surface, the translation followed by `x`. The two morphisms lie between
equal objects and are compared as arrows. -/
theorem puncturedFunctor_map_of_eval (hθ : TensorCat.IsRibbon θ) {V W : C} (f : V ⟶ W)
    (D : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)))
    (hD : RibbonDiagramB.eval θ D = f)
    (T : SurfaceDiagram collarDisk (centrePoint centre_mem_collarDisk V)
      (centrePoint centre_mem_collarDisk W))
    (hT : T.figure = (RibbonDiagramB.figure D).toSurface) :
    Arrow.mk ((puncturedFunctor k θ x hx hinj hdet).map f) = Arrow.mk (homMk k θ
      (T.map (fun p : ℝ × ℝ => x (p + collarShift)) (puncture x hx.continuous)
        (contMDiff_comp_add_const hx collarShift)
        (add_collarShift_mem_puncture x hx.continuous hinj)
        (injective_comp_add_const hinj collarShift).injOn
        fun p _ => det_mfderiv_comp_add_const_pos hx hdet collarShift p)) := by
  have hF := isCouponFunctor_couponFunctor k θ hθ Icc_subset_collarDisk centre_mem_collarDisk
  have h := functor_point_coupon_map_of_eval k θ hθ Icc_subset_collarDisk
    (openSquareOpens_le_of_Icc_subset Icc_subset_collarDisk) hF.2 f D hD T hT
  exact (congrArg (induced k θ (fun p : ℝ × ℝ => x (p + collarShift)) (U := collarDisk)
      (V := puncture x hx.continuous) (add_collarShift_mem_puncture x hx.continuous hinj)
      (injective_comp_add_const hinj collarShift).injOn
      fun p _ => det_mfderiv_comp_add_const_pos hx hdet collarShift p).mapArrow.obj h).trans
    (arrow_mk_induced_map_homMk k θ _ (contMDiff_comp_add_const hx collarShift)
      (injective_comp_add_const hinj collarShift)
      (det_mfderiv_comp_add_const_pos hx hdet collarShift) _ _)

/-- The diagrams of the value of `P` on morphisms exist. For a ribbon structure and an
expression `D` in elementary graphs whose value under the functor of Reshetikhin and Turaev is
`f`, some diagram over the disk that acts, between the points of colours `V` and `W` at its
centre, has the figure of `D`, and `P(f)` is the morphism of its image under the translation
followed by `x`. -/
theorem exists_puncturedFunctor_map_eq (hθ : TensorCat.IsRibbon θ) {V W : C} (f : V ⟶ W)
    (D : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)))
    (hD : RibbonDiagramB.eval θ D = f) :
    ∃ T : SurfaceDiagram collarDisk (centrePoint centre_mem_collarDisk V)
        (centrePoint centre_mem_collarDisk W),
      T.figure = (RibbonDiagramB.figure D).toSurface ∧
      Arrow.mk ((puncturedFunctor k θ x hx hinj hdet).map f) = Arrow.mk (homMk k θ
        (T.map (fun p : ℝ × ℝ => x (p + collarShift)) (puncture x hx.continuous)
        (contMDiff_comp_add_const hx collarShift)
        (add_collarShift_mem_puncture x hx.continuous hinj)
        (injective_comp_add_const hinj collarShift).injOn
        fun p _ => det_mfderiv_comp_add_const_pos hx hdet collarShift p)) := by
  obtain ⟨E, hE⟩ : ∃ E : Diagram (RibbonDiagramB.point (V, true))
      (RibbonDiagramB.point (W, true)), E.figure = RibbonDiagramB.figure D :=
    RibbonDiagramB.isDrawn D
  obtain ⟨T, hT⟩ := exists_surfaceDiagram_single
    (openSquareOpens_le_of_Icc_subset Icc_subset_collarDisk) centre_mem_collarDisk
    (fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℝ) = 0)) E
  have hT' : T.figure = (RibbonDiagramB.figure D).toSurface :=
    hT.trans (congrArg Figure.toSurface hE)
  exact ⟨T, hT', puncturedFunctor_map_of_eval k θ x hx hinj hdet hθ f D hD T hT'⟩

/-- The value of `P` on a morphism is its coupon in the collar. For a ribbon structure, some
diagram over the disk that acts draws the coupon of colour `f` with a leg from the point of
colour `V` and a leg to the point of colour `W`, and `P(f)` is the morphism of its image under
the translation followed by `x`. -/
theorem puncturedFunctor_map_coupon (hθ : TensorCat.IsRibbon θ) {V W : C} (f : V ⟶ W) :
    ∃ T : SurfaceDiagram collarDisk (centrePoint centre_mem_collarDisk V)
        (centrePoint centre_mem_collarDisk W),
      T.figure = (RibbonDiagramB.figure (RibbonDiagramB.coupon
        (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)) f)).toSurface ∧
      Arrow.mk ((puncturedFunctor k θ x hx hinj hdet).map f) = Arrow.mk (homMk k θ
        (T.map (fun p : ℝ × ℝ => x (p + collarShift)) (puncture x hx.continuous)
        (contMDiff_comp_add_const hx collarShift)
        (add_collarShift_mem_puncture x hx.continuous hinj)
        (injective_comp_add_const hinj collarShift).injOn
        fun p _ => det_mfderiv_comp_add_const_pos hx hdet collarShift p)) :=
  exists_puncturedFunctor_map_eq k θ x hx hinj hdet hθ f _ rfl

/-- The value of `P` on the twist. For a ribbon structure `θ`, some diagram over the disk that
acts draws the ribbon of colour `V` with one full twist, and the morphism `P(θ_V)` is the
morphism of its image under the translation followed by `x`. -/
theorem puncturedFunctor_map_twist (hθ : TensorCat.IsRibbon θ) (V : C) :
    ∃ T : SurfaceDiagram collarDisk (centrePoint centre_mem_collarDisk V)
        (centrePoint centre_mem_collarDisk V),
      T.figure = (RibbonDiagramB.figure
        (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)))).toSurface ∧
      Arrow.mk ((puncturedFunctor k θ x hx hinj hdet).map (θ.hom.app V)) = Arrow.mk (homMk k θ
        (T.map (fun p : ℝ × ℝ => x (p + collarShift)) (puncture x hx.continuous)
        (contMDiff_comp_add_const hx collarShift)
        (add_collarShift_mem_puncture x hx.continuous hinj)
        (injective_comp_add_const hinj collarShift).injOn
        fun p _ => det_mfderiv_comp_add_const_pos hx hdet collarShift p)) :=
  exists_puncturedFunctor_map_eq k θ x hx hinj hdet hθ _ _ rfl

/-- The functor `P` is linear. For a ribbon structure, it sends the combination `a • f + g` of
two morphisms of the coefficients to the same combination of their images. -/
theorem puncturedFunctor_map_smul_add (hθ : TensorCat.IsRibbon θ) {V W : C} (a : k)
    (f g : V ⟶ W) :
    (puncturedFunctor k θ x hx hinj hdet).map (a • f + g) =
      a • (puncturedFunctor k θ x hx hinj hdet).map f +
        (puncturedFunctor k θ x hx hinj hdet).map g := by
  have hF := isCouponFunctor_couponFunctor k θ hθ Icc_subset_collarDisk centre_mem_collarDisk
  unfold puncturedFunctor
  rw [Functor.comp_map, Functor.comp_map, Functor.comp_map,
    functor_point_coupon_map_smul_add k θ hθ Icc_subset_collarDisk
      (openSquareOpens_le_of_Icc_subset Icc_subset_collarDisk) hF.2,
    induced_map_add k θ _ (contMDiff_comp_add_const hx collarShift)
      (injective_comp_add_const hinj collarShift)
      (det_mfderiv_comp_add_const_pos hx hdet collarShift),
    induced_map_smul k θ _ (contMDiff_comp_add_const hx collarShift)
      (injective_comp_add_const hinj collarShift)
      (det_mfderiv_comp_add_const_pos hx hdet collarShift)]

/-- The functor `P` is injective on objects: for a ribbon structure, the objects `P(V)` and
`P(W)` of two different colours are different, since their points have different colours. -/
theorem puncturedFunctor_obj_injective (hθ : TensorCat.IsRibbon θ) :
    Function.Injective (puncturedFunctor k θ x hx hinj hdet).obj := by
  intro V W h
  obtain ⟨X, hX, eX⟩ := puncturedFunctor_obj k θ x hx hinj hdet hθ V
  obtain ⟨Y, hY, eY⟩ := puncturedFunctor_obj k θ x hx hinj hdet hθ W
  rw [eX, eY] at h
  rw [(obj_bijective k θ).1 h, hY] at hX
  exact (congrArg (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool => a.2.1)
    (singleton_eq_singleton_iff.1 hX)).symm

/-- The action is not trivial: for a ribbon structure, the object `P(V) = 1 ◁ V` is not the
empty object `1` of the skein category of the punctured surface. -/
theorem puncturedFunctor_obj_ne_empty (hθ : TensorCat.IsRibbon θ) (V : C) :
    (puncturedFunctor k θ x hx hinj hdet).obj V ≠
      obj k θ (SurfaceBoundary.empty (puncture x hx.continuous) C) := by
  obtain ⟨X, hX, eX⟩ := puncturedFunctor_obj k θ x hx hinj hdet hθ V
  rw [eX]
  intro h
  have e := congrArg SurfaceBoundary.pts ((obj_bijective k θ).1 h)
  rw [hX, SurfaceBoundary.empty_pts] at e
  exact singleton_ne_empty _ e

/-- The constant functor at the empty object is not `P`, for a ribbon structure. -/
theorem puncturedFunctor_ne_const (hθ : TensorCat.IsRibbon θ) :
    puncturedFunctor k θ x hx hinj hdet ≠
      (Functor.const C).obj (obj k θ (SurfaceBoundary.empty (puncture x hx.continuous) C)) :=
  fun h => puncturedFunctor_obj_ne_empty k θ x hx hinj hdet hθ (𝟙_ C)
    (congrArg (fun F : C ⥤ SkeinCat k θ (puncture x hx.continuous) => F.obj (𝟙_ C)) h)

/-- The functor `P` is determined by its values on the coupons. For a ribbon structure, a
functor from the coefficients to the skein category of the punctured surface that sends every
morphism `f` to the morphism of the image, under the translation followed by `x`, of every
diagram over the disk that acts which draws the coupon of colour `f` is the functor `P`. -/
theorem eq_puncturedFunctor (hθ : TensorCat.IsRibbon θ)
    (Q : C ⥤ SkeinCat k θ (puncture x hx.continuous))
    (hQ : ∀ (V W : C) (f : V ⟶ W)
      (T : SurfaceDiagram collarDisk (centrePoint centre_mem_collarDisk V)
        (centrePoint centre_mem_collarDisk W)),
      T.figure = (RibbonDiagramB.figure (RibbonDiagramB.coupon
        (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)) f)).toSurface →
      Arrow.mk (Q.map f) = Arrow.mk (homMk k θ
        (T.map (fun p : ℝ × ℝ => x (p + collarShift)) (puncture x hx.continuous)
        (contMDiff_comp_add_const hx collarShift)
        (add_collarShift_mem_puncture x hx.continuous hinj)
        (injective_comp_add_const hinj collarShift).injOn
        fun p _ => det_mfderiv_comp_add_const_pos hx hdet collarShift p))) :
    Q = puncturedFunctor k θ x hx hinj hdet :=
  functor_eq_of_arrow_mk_eq fun {V W} f => by
    obtain ⟨T, hT, h⟩ := puncturedFunctor_map_coupon k θ x hx hinj hdet hθ f
    exact (hQ V W f T hT).trans h.symm

/-- No choice enters the definition: for every functor `F` that has the values of the functor
of points and coupons over the disk that acts, the functor `P` is `F` followed by the functor
that the embedding of the disk into the punctured surface induces. -/
theorem puncturedFunctor_eq_of_isCouponFunctor {F : C ⥤ SkeinCat k θ collarDisk}
    (hF : IsCouponFunctor k θ centre_mem_collarDisk F) :
    puncturedFunctor k θ x hx hinj hdet =
      F ⋙ induced k θ (fun p : ℝ × ℝ => x (p + collarShift))
        (add_collarShift_mem_puncture x hx.continuous hinj)
        (injective_comp_add_const hinj collarShift).injOn
        fun p _ => det_mfderiv_comp_add_const_pos hx hdet collarShift p := by
  unfold puncturedFunctor
  rw [couponFunctor_eq k θ Icc_subset_collarDisk hF]

/-- The default. If not exactly one functor has the values of the functor of points and coupons
over the disk that acts, as can happen only if `θ` is not a ribbon structure, the functor `P`
sends every colour to the empty object of the skein category of the punctured surface. -/
theorem puncturedFunctor_obj_of_not_existsUnique
    (h : ¬ ∃! F : C ⥤ SkeinCat k θ collarDisk, IsCouponFunctor k θ centre_mem_collarDisk F)
    (V : C) :
    (puncturedFunctor k θ x hx hinj hdet).obj V =
      obj k θ (SurfaceBoundary.empty (puncture x hx.continuous) C) := by
  unfold puncturedFunctor couponFunctor
  rw [dif_neg h, Functor.comp_obj, Functor.const_obj_obj,
    induced_obj k θ _ (contMDiff_comp_add_const hx collarShift)
      (injective_comp_add_const hinj collarShift)
      (det_mfderiv_comp_add_const_pos hx hdet collarShift)]
  exact congrArg (obj k θ) (SurfaceBoundary.ext_pts (image_empty _))

/-- The functor `P` is natural in the surface. An orientation-preserving embedding `φ` of the
surface `Σ` into a surface `Σ'` sends the complement of the disk `x(D)` into the complement of
the disk `φ(x(D))`, and the functor that it induces between the skein categories of the two
punctured surfaces carries the functor `P` of the embedding `x` to the functor `P` of the
embedding `φ ∘ x`. -/
theorem puncturedFunctor_comp_induced {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (ℝ × ℝ) N'] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N'] [IsOrientedAtlas N'] [T2Space N']
    (φ : N → N') (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ) (hφinj : Function.Injective φ)
    (hφdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hdet' : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (φ ∘ x) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hV : ∀ p ∈ puncture x hx.continuous, φ p ∈ puncture (φ ∘ x) (hφ.comp hx).continuous) :
    puncturedFunctor k θ x hx hinj hdet ⋙
        induced k θ φ hV hφinj.injOn (fun p _ => hφdet p) =
      puncturedFunctor k θ (φ ∘ x) (hφ.comp hx) (hφinj.comp hinj) hdet' := by
  unfold puncturedFunctor
  rw [Functor.assoc]
  exact congrArg (couponFunctor k θ centre_mem_collarDisk ⋙ ·)
    (induced_comp k θ (fun p : ℝ × ℝ => x (p + collarShift))
      (contMDiff_comp_add_const hx collarShift) (injective_comp_add_const hinj collarShift)
      (det_mfderiv_comp_add_const_pos hx hdet collarShift)
      (add_collarShift_mem_puncture x hx.continuous hinj) φ hφ hφinj hφdet hV
      (contMDiff_comp_add_const (hφ.comp hx) collarShift)
      (injective_comp_add_const (hφinj.comp hinj) collarShift)
      (det_mfderiv_comp_add_const_pos (hφ.comp hx) hdet' collarShift)
      (add_collarShift_mem_puncture (φ ∘ x) (hφ.comp hx).continuous (hφinj.comp hinj)))

end Punctured

/-! ### The plane without the closed unit disk -/

section Plane

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The plane with the closed unit disk removed. For the identity of the plane the punctured
surface is the set of the points `p` with `1 < p.1 ^ 2 + p.2 ^ 2`, and for a ribbon structure
the object `P(V)` has exactly one point: the point `(-2, 0)`, framed by the vector `(1, 0)`, of
colour `V` and direction `+`. -/
theorem puncturedFunctor_id_obj (hθ : TensorCat.IsRibbon θ) (V : C) :
    ((puncture (id : ℝ × ℝ → ℝ × ℝ) continuous_id : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) =
        {p | 1 < p.1 ^ 2 + p.2 ^ 2} ∧
      ∃ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (puncture (id : ℝ × ℝ → ℝ × ℝ) continuous_id) C,
        X.pts = {((⟨(-2, 0), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), V, true)} ∧
        (puncturedFunctor k θ (id : ℝ × ℝ → ℝ × ℝ) contMDiff_id Function.injective_id
          det_mfderiv_id_pos).obj V = obj k θ X := by
  refine ⟨?_, ?_⟩
  · ext p
    change p ∉ id '' {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} ↔ _
    rw [image_id]
    exact not_le (a := p.1 ^ 2 + p.2 ^ 2) (b := (1 : ℝ))
  · obtain ⟨X, hX, eX⟩ := puncturedFunctor_obj k θ (id : ℝ × ℝ → ℝ × ℝ) contMDiff_id
      Function.injective_id det_mfderiv_id_pos hθ V
    refine ⟨X, ?_, eX⟩
    rw [hX, mfderiv_id]
    rfl

end Plane

/-! ### Coefficients in graded lines -/

section Lines

open CategoryTheory.SphericalStructureSanity

variable {G : Type} [CommGroup G] {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] [T2Space N]
  (x : ℝ × ℝ → N) (hx : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ x) (hinj : Function.Injective x)
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)

/-- The functor `P` is not zero. Let the coefficients be the lines graded by a commutative
group, over the field with two elements, with the identity as twist. For every punctured
surface the functor `P` is faithful: two different morphisms of graded lines have different
images in the skein category. -/
theorem lines_puncturedFunctor_faithful :
    (puncturedFunctor (ZMod 2) (Iso.refl (𝟭 (Ln (ZMod 2) G))) x hx hinj hdet).Faithful := by
  refine ⟨fun {X Y} f g h => ?_⟩
  have hlin : (puncturedFunctor (ZMod 2) (Iso.refl (𝟭 (Ln (ZMod 2) G))) x hx hinj hdet).map
      ((-1 : ZMod 2) • g + f) = 0 := by
    rw [puncturedFunctor_map_smul_add (ZMod 2) (Iso.refl (𝟭 (Ln (ZMod 2) G))) x hx hinj hdet
      isRibbon_refl, h, neg_smul, one_smul, neg_add_cancel]
  have hd : (-1 : ZMod 2) • g + f = 0 := by
    by_contra hne
    have hv : v ((-1 : ZMod 2) • g + f) ≠ 0 := fun e => hne ((eq_zero_iff_v _).2 e)
    have hXY : X.as = Y.as := by
      by_contra hXY
      exact hv (v_eq_zero _ hXY)
    have e1 : ((-1 : ZMod 2) • g + f) ≫ ofEq hXY.symm 1 = 𝟙 X :=
      hom_ext (by rw [v_comp, v_ofEq, mul_one, v_id]; exact RibbonDiagramB.zmod_two_eq_one hv)
    have e2 := congrArg
      (puncturedFunctor (ZMod 2) (Iso.refl (𝟭 (Ln (ZMod 2) G))) x hx hinj hdet).map e1
    rw [Functor.map_comp, hlin, Limits.zero_comp, CategoryTheory.Functor.map_id] at e2
    exact id_ne_zero_of_lines _ _ e2.symm
  rw [neg_smul, one_smul, neg_add_eq_zero] at hd
  exact hd.symm

end Lines

end SkeinCat

end RibbonGraphB
