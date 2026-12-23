/-
The functor from the coefficients to the skein category of a punctured surface, after
Gunningham, Jordan and Safronov, The finiteness conjecture for skein modules, Section 2.4.
-/
import Canon.RibbonGraph.Surface.Induced
import Canon.RibbonDiagram.Figure
import Canon.Lemmas.RibbonGraph.Surface.Collar

/-!
# The functor from a ribbon category to the skein category of a punctured surface

Let `Σ` be an oriented surface with an embedded disk `D` and `Σ* = Σ \ D` the punctured
surface. A disk of the collar of `D` in `Σ*` is a copy of the standard disk, and the skein
category of the standard disk receives the ribbon category `A` of coefficients: a colour goes to
the point of that colour and a morphism to the coupon of that colour. Moving these points and
coupons into the collar is the action of `A` on the empty object of the skein category of `Σ*`,
the functor `P : A ⥤ SkCat_A(Σ*)` of Gunningham, Jordan and Safronov.

## Main definitions

* `RibbonGraphB.SkeinCat.puncturedFunctor`: the functor `P` from the coefficients to the skein
  category of a punctured surface.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- The disk that acts, before it is moved into the collar: the open square of side `2` of the
plane with the centre `(1 / 2, 1 / 2)` of the unit square, which contains the closed unit
square. -/
def collarDisk : Opens (ℝ × ℝ) :=
  ⟨Ioo (-1 / 2 : ℝ) (3 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2), isOpen_Ioo.prod isOpen_Ioo⟩

/-- The closed unit square lies in the disk that acts. -/
theorem Icc_subset_collarDisk : Icc (0 : ℝ × ℝ) 1 ⊆ collarDisk := by
  intro p hp
  have h1 : (0 : ℝ) ≤ p.1 := hp.1.1
  have h2 : (0 : ℝ) ≤ p.2 := hp.1.2
  have h3 : p.1 ≤ 1 := hp.2.1
  have h4 : p.2 ≤ 1 := hp.2.2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The centre of the unit square lies in the disk that acts. -/
theorem centre_mem_collarDisk : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ collarDisk :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- The vector of the plane by which the disk that acts is moved off the closed unit disk: its
centre `(1 / 2, 1 / 2)` goes to the point `(-2, 0)` of the negative first axis. -/
def collarShift : ℝ × ℝ :=
  (-5 / 2, -1 / 2)

/-- The translation by `RibbonGraphB.collarShift` moves the disk that acts off the closed unit
disk. -/
theorem one_lt_sq_add_collarShift (p : ℝ × ℝ) (hp : p ∈ collarDisk) :
    1 < (p + collarShift).1 ^ 2 + (p + collarShift).2 ^ 2 := by
  have h1 : -1 / 2 < p.1 := hp.1.1
  have h2 : p.1 < 3 / 2 := hp.1.2
  have h3 : (1 : ℝ) < (p + collarShift).1 ^ 2 := by
    change (1 : ℝ) < (p.1 + collarShift.1) ^ 2
    unfold collarShift
    nlinarith [h1, h2]
  nlinarith [sq_nonneg (p + collarShift).2]

variable {N : Type*} [TopologicalSpace N]

/-- The punctured surface: the complement, in the Hausdorff surface `N`, of the image of the
closed unit disk of the plane under the continuous map `x`. -/
def puncture [T2Space N] (x : ℝ × ℝ → N) (hx : Continuous x) : Opens N :=
  ⟨(x '' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1})ᶜ, (isClosed_image_unitDisk hx).isOpen_compl⟩

/-- An injective map of the plane, after the translation by `RibbonGraphB.collarShift`, sends
the disk that acts into the punctured surface. -/
theorem add_collarShift_mem_puncture [T2Space N] (x : ℝ × ℝ → N) (hx : Continuous x)
    (hinj : Function.Injective x) : ∀ p ∈ collarDisk, x (p + collarShift) ∈ puncture x hx :=
  fun p hp => notMem_image_unitDisk hinj (one_lt_sq_add_collarShift p hp)

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C] in
/-- The point of colour `V` at the centre of the unit square: the boundary, over an open subset
`U` of the plane that contains the centre `(1 / 2, 1 / 2)`, with this single point, framed by
the first coordinate direction `(1, 0)`, of colour `V` and direction `+`. -/
def centrePoint {U : Opens (ℝ × ℝ)} (hU : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U) (V : C) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C :=
  SurfaceBoundary.single U (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hU
    (fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℝ) = 0)) V true

/-- The functor `F` from the coefficients to the skein category of an open subset `U` of the
plane that contains the centre of the unit square is the functor of points and coupons.

It sends a colour `V` to the object with the one point `RibbonGraphB.SkeinCat.centrePoint` of
colour `V`. It sends a morphism `f : V ⟶ W` to the morphism of every diagram over `U`, from the
point of colour `V` to the point of colour `W`, that draws the coupon of colour `f` with one leg
from the bottom and one leg to the top: a diagram whose figure is the figure
`RibbonDiagramB.figure` of the elementary graph `RibbonDiagramB.coupon`, read in the plane
times the line. The two morphisms lie between equal objects and are compared as arrows. -/
def IsCouponFunctor {U : Opens (ℝ × ℝ)} (hU : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U)
    (F : C ⥤ SkeinCat k θ U) : Prop :=
  (∀ V : C, F.obj V = obj k θ (centrePoint hU V)) ∧
    ∀ (V W : C) (f : V ⟶ W) (T : SurfaceDiagram U (centrePoint hU V) (centrePoint hU W)),
      T.figure = (RibbonDiagramB.figure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true)) f)).toSurface →
      Arrow.mk (F.map f) = Arrow.mk (homMk k θ T)

/-- The functor of points and coupons from the coefficients to the skein category of an open
subset `U` of the plane that contains the centre of the unit square: the one functor that
satisfies `RibbonGraphB.SkeinCat.IsCouponFunctor`. Exactly one functor does when `θ` is a ribbon
structure and `U` contains the closed unit square. Where not exactly one does, the value is the
constant functor at the empty object. -/
def couponFunctor {U : Opens (ℝ × ℝ)} (hU : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U) :
    C ⥤ SkeinCat k θ U :=
  open Classical in
  if h : ∃! F : C ⥤ SkeinCat k θ U, IsCouponFunctor k θ hU F then h.exists.choose
  else (Functor.const C).obj (obj k θ (SurfaceBoundary.empty U C))

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] [T2Space N]

/-- The functor `P : A ⥤ SkCat_A(Σ*)` from a ribbon category `A` to the skein category of the
punctured surface `Σ* = Σ \ D`, with coefficients in `A`: the action of `A`, as the skein
category of the standard disk, on the empty object `1` of the skein category of `Σ*`.

The disk `D` is the image of the closed unit disk under an orientation-preserving embedding `x`
of the plane into the oriented surface `Σ`, and `Σ*` is the complement of `D`. The image of the
complement of the closed unit disk is a collar of `D` in `Σ*`, and a disk in it acts: the open
square `RibbonGraphB.collarDisk` of side `2` around the unit square is translated onto the open
square of side `2` with the centre `(-2, 0)` on the negative first axis, which lies off the
closed unit disk, and then embedded by `x`. The value `P(V) = 1 ◁ V` at a colour `V` is the
object of the skein category of `Σ*` with the single point `x(-2, 0)`, framed by the image of
the first coordinate direction under the differential of `x`, of colour `V` and direction `+`.
The value `P(f) = id ◁ f` at a morphism `f : V ⟶ W` is the morphism of the image, under `x`
after the translation, of a diagram that draws the coupon of colour `f` with a leg from the
point of colour `V` and a leg to the point of colour `W`.

It is the composite of two functors. The functor of points and coupons
`RibbonGraphB.SkeinCat.couponFunctor` goes from `A` to the skein category of the disk that
acts: it places a colour as a point and a morphism as a coupon at the centre of the disk, as
the identification of `A` with the skein category of the standard disk does. The functor
`RibbonGraphB.SkeinCat.induced` of the embedding of the disk that acts into `Σ*`, the
translation followed by `x`, carries them into the collar.

See more: gjs-finiteness-skein-modules p.19
See more: gjs-finiteness-skein-modules p.19
Convention: `D` is the image of the closed unit disk under an embedding `x` of the plane, as every smoothly embedded closed disk is. For a ribbon structure `θ` exactly one functor of points and coupons exists (theorem `existsUnique_isCouponFunctor`), so nothing is chosen; for other `θ`, `P` may be constant. -/
def puncturedFunctor (x : ℝ × ℝ → N) (hx : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ x)
    (hinj : Function.Injective x)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) x p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    C ⥤ SkeinCat k θ (puncture x hx.continuous) :=
  couponFunctor k θ centre_mem_collarDisk ⋙
    induced k θ (fun p : ℝ × ℝ => x (p + collarShift)) (U := collarDisk)
      (V := puncture x hx.continuous) (add_collarShift_mem_puncture x hx.continuous hinj)
      (injective_comp_add_const hinj collarShift).injOn
      fun p _ => det_mfderiv_comp_add_const_pos hx hdet collarShift p

end SkeinCat

end RibbonGraphB

end
