/-
The closure of a knot that comes with the angle of an open book.
-/
import Canon.Sutured.KnotClosure
import Canon.Sutured.KnotClosure.Models.TorusBook
import Canon.Sutured.KnotClosure.Models.TurnedClosure

/-!
# Closures of open books

An angle about a knot of a closed oriented 3-manifold gives the closure of the exterior by an
annulus, with the closed fibre of the angle as Seifert surface.  The open book of the torus with a
hole has such an angle, and its closure is the product of a surface of genus two and the circle.  A
knot that bounds no surface has a closure without a capped surface.
-/

noncomputable section

open Set
open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff

namespace Supplements

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

section Page

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {θ : M → ℂ}
  (hθ : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0)
  (hT : ∀ j t (w : ℂ), w ≠ 0 → θ (T j (t, w)) = w / (‖w‖ : ℂ))
  {oM : Manifold.Orientation (𝓡 3) M} (ho : T.PreservesOrientation oM) {g : ℕ}
  (hg : Surface.IsOfType ↥(K.carrier ∪ {x | θ x = 1}) g 1 0)

/-- The closure by an annulus, with the closed fibre of the angle capped off. -/
def pageClosure : Sutured.KnotClosure K oM where
  M := Shell T
  orientationM := shellOrientation T oM
  sutures := meridianSutures T oM ho
  inclusion := Shell.val
  Y := Closed T
  orientation := (exists_orientation T oM).choose
  closure := annulusClosure ho (exists_orientation T oM).choose_spec
  seifertSurface := K.carrier ∪ {x | θ x = 1}
  cappedDual := cappedFun T (fun y => collapse 1 (θ y)) (collapse 1)
  isKnotExterior := isKnotExterior_meridianSutures ho
  genus_pos := by rw [genus_annulusClosure]; exact one_pos
  hasNonseparatingCurve := hasNonseparatingCurve_annulusClosure ho _
  isSeifertCapping := isSeifertCapping_collapse hθ hT ho _ hg
  eq_empty h := absurd (isSeifertSurface_page hθ hT ⟨g, hg⟩) (h _)

end Page

section Bare

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {oM : Manifold.Orientation (𝓡 3) M} (ho : T.PreservesOrientation oM)
  (h : ∀ F, ¬ Knot.IsSeifertSurface K F)

/-- The closure by an annulus of a knot that bounds no surface. -/
def bareClosure : Sutured.KnotClosure K oM where
  M := Shell T
  orientationM := shellOrientation T oM
  sutures := meridianSutures T oM ho
  inclusion := Shell.val
  Y := Closed T
  orientation := (exists_orientation T oM).choose
  closure := annulusClosure ho (exists_orientation T oM).choose_spec
  seifertSurface := ∅
  cappedDual _ := -1
  isKnotExterior := isKnotExterior_meridianSutures ho
  genus_pos := by rw [genus_annulusClosure]; exact one_pos
  hasNonseparatingCurve := hasNonseparatingCurve_annulusClosure ho _
  isSeifertCapping {hK} := hK.out.elim fun F hF => absurd hF (h F)
  eq_empty _ := ⟨rfl, fun _ => rfl⟩

end Bare

namespace TorusBook

/-- The orientation of the open book for which its tube is positive. -/
def orientation : Manifold.Orientation (𝓡 3) carrier :=
  exists_preservesOrientation.choose

/-- The tube is positive. -/
theorem preservesOrientation_tube : tube.PreservesOrientation orientation :=
  exists_preservesOrientation.choose_spec

/-- The rotation by `1` is the identity. -/
theorem rotate_one (p : carrier) : rotate 1 p = p :=
  Subtype.ext (by simp [rotate])

/-- The rotations act. -/
theorem rotate_mul (b c : Circle) (p : carrier) : rotate (b * c) p = rotate b (rotate c p) :=
  Subtype.ext (by simp [rotate, mul_assoc])

/-- **The closure of the open book**, with the page capped off. -/
def bookClosure : Sutured.KnotClosure knot orientation :=
  pageClosure (fun _ hp => ⟨(contMDiffAt_angle hp).1, (contMDiffAt_angle hp).2,
    mfderiv_angle_ne_zero contMDiff_rotate rotate_one (fun _ => contMDiffAt_angle) angle_rotate hp⟩)
    (fun _ t w _ => angle_tube t w) preservesOrientation_tube isOfType_page

/-- **The closure is a product** of a surface of genus two and the circle. -/
theorem exists_isTwistedProduct : ∃ (_ : ConnectedSpace (Closed tube))
    (hE : IsOddSurface (range (middleCircle tube .id)) (cappedFun tube angle id) 2),
    (hE.marked bookClosure.orientation).IsTwistedProduct 2 :=
  Supplements.exists_isTwistedProduct contMDiff_rotate rotate_one rotate_mul rotate_tube
    (fun _ => contMDiffAt_angle) angle_rotate (fun _ t w _ => angle_tube t w)
    preservesOrientation_tube (exists_orientation tube orientation).choose_spec isOfType_page

end TorusBook

end Supplements

end
