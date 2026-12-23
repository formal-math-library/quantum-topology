import Canon.Published2.SkeinPoint
import Canon.RibbonGraph.Surface.Punctured.Sanity

/-!
# Tests for the functor from a ribbon category to its skein category over a disc

* A colour goes to its point, and a morphism to the class of every drawing whose value is this
  morphism: of its coupon, and the twist of a colour to the ribbon with one full twist.
* The functor is linear, it is the only one with its values on coupons, and followed by the map that
  carries a disc into a punctured surface it is the functor of Gunningham, Jordan and Safronov.
* Example: with coefficients in graded lines over the field with two elements it is faithful.
-/

namespace Published2.SkeinPointTests

universe w v u

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.SkeinCat TopologicalSpace SkeinPoint
open scoped ContDiff Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (r : TensorCat.RibbonStructure C)
  {U : Opens (ℝ × ℝ)} (hU : Set.Icc (0 : ℝ × ℝ) 1 ⊆ U)

/-- The region contains the centre of the unit square. -/
theorem centre_mem {U : Opens (ℝ × ℝ)} (hU : Set.Icc (0 : ℝ × ℝ) 1 ⊆ U) :
    ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U :=
  hU ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

theorem isCouponFunctor : IsCouponFunctor k r.twist (centre_mem hU) (functor k r hU) :=
  isCouponFunctor_couponFunctor k r.twist r.isRibbon hU _

/-- The value at a colour is its point. -/
theorem functor_obj (V : C) :
    (functor k r hU).obj V = obj k r.twist (centrePoint (centre_mem hU) V) :=
  (isCouponFunctor k r hU).1 V

/-- A ribbon graph from one point to another is the value at the morphism which it evaluates to. -/
theorem functor_map {V W : C} (f : V ⟶ W)
    (D : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)))
    (hD : RibbonDiagramB.eval r.twist D = f)
    (T : SurfaceDiagram U (centrePoint (centre_mem hU) V) (centrePoint (centre_mem hU) W))
    (hT : T.figure = (RibbonDiagramB.figure D).toSurface) :
    Arrow.mk ((functor k r hU).map f) = Arrow.mk (homMk k r.twist T) :=
  functor_point_coupon_map_of_eval k r.twist r.isRibbon hU (openSquareOpens_le_of_Icc_subset hU)
    (isCouponFunctor k r hU).2 f D hD T hT

/-- Every morphism between the values at two colours that a ribbon graph gives is in the image: the
value at the morphism which the graph evaluates to. -/
theorem exists_functor_map {V W : C}
    (D : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true))) :
    ∃ T : SurfaceDiagram U (centrePoint (centre_mem hU) V) (centrePoint (centre_mem hU) W),
      T.figure = (RibbonDiagramB.figure D).toSurface ∧
      Arrow.mk ((functor k r hU).map (RibbonDiagramB.eval r.twist D)) =
        Arrow.mk (homMk k r.twist T) := by
  obtain ⟨E, hE⟩ : ∃ E : Diagram (RibbonDiagramB.point (V, true)) (RibbonDiagramB.point (W, true)),
      E.figure = RibbonDiagramB.figure D := RibbonDiagramB.isDrawn D
  obtain ⟨T, hT⟩ := exists_surfaceDiagram_single (openSquareOpens_le_of_Icc_subset hU)
    (centre_mem hU) (fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℝ) = 0)) E
  have hT' := hT.trans (congrArg Figure.toSurface hE)
  exact ⟨T, hT', functor_map k r hU _ D rfl T hT'⟩

/-- The ribbon with a full twist is the value at the twist. -/
theorem exists_functor_map_twist (V : C) :
    ∃ T : SurfaceDiagram U (centrePoint (centre_mem hU) V) (centrePoint (centre_mem hU) V),
      T.figure = (RibbonDiagramB.figure
        (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)))).toSurface ∧
      Arrow.mk ((functor k r hU).map (r.twist.hom.app V)) = Arrow.mk (homMk k r.twist T) :=
  exists_functor_map k r hU (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)))

/-- The functor is linear. -/
theorem functor_map_smul_add {V W : C} (a : k) (f g : V ⟶ W) :
    (functor k r hU).map (a • f + g) = a • (functor k r hU).map f + (functor k r hU).map g :=
  functor_point_coupon_map_smul_add k r.twist r.isRibbon hU (openSquareOpens_le_of_Icc_subset hU)
    (isCouponFunctor k r hU).2 a f g

/-- The functor is the only one with its values. -/
theorem eq_functor {F : C ⥤ SkeinCat k r.twist U}
    (hF : IsCouponFunctor k r.twist (centre_mem hU) F) : F = functor k r hU :=
  (couponFunctor_eq k r.twist hU hF).symm

/-- Followed by the functor which carries a disc into the collar of a punctured surface it is the
functor `P` of Gunningham, Jordan and Safronov. -/
theorem functor_comp_induced {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] [T2Space N] (x : ℝ × ℝ → N)
    (hx : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ x) (hinj : Function.Injective x)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    functor k r Icc_subset_collarDisk ⋙ induced k r.twist (fun p : ℝ × ℝ => x (p + collarShift))
        (add_collarShift_mem_puncture x hx.continuous hinj)
        (injective_comp_add_const hinj collarShift).injOn
        (fun p _ => det_mfderiv_comp_add_const_pos hx hdet collarShift p) =
      puncturedFunctor k r.twist x hx hinj hdet :=
  rfl

section Lines

open CategoryTheory.SphericalStructureSanity

/-- With coefficients in graded lines over the field with two elements the functor is faithful. -/
theorem faithful_functor : (functor (ZMod 2)
    (⟨Iso.refl _, isRibbon_refl⟩ : TensorCat.RibbonStructure (Ln (ZMod 2) (Multiplicative ℤ)))
    Icc_subset_collarDisk).Faithful := by
  have := lines_puncturedFunctor_faithful (G := Multiplicative ℤ) (id : ℝ × ℝ → ℝ × ℝ) contMDiff_id
    Function.injective_id det_mfderiv_id_pos
  exact Functor.Faithful.of_comp_eq (functor_comp_induced (ZMod 2) ⟨Iso.refl _, isRibbon_refl⟩
    (id : ℝ × ℝ → ℝ × ℝ) contMDiff_id Function.injective_id det_mfderiv_id_pos)

end Lines

end Published2.SkeinPointTests
