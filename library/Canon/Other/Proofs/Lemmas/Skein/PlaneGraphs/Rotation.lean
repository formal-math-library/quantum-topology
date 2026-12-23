import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.HeightPath
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph.Juxtaposition

/-!
# Rotations of the plane and of the two halves of a juxtaposition

The plane turns counterclockwise about the origin. The two halves onto which a juxtaposition
squeezes the plane circle each other when both are turned, and each turns about its own middle
when the plane is turned before it is squeezed: half a turn of the first kind undone by half a
turn of the second exchanges the two squeezes.

## Main definitions

* `Canon.Skein.PlaneGraphs.rotatePlane`: the rotation by an angle.
* `Canon.Skein.PlaneGraphs.pairMotion`: the motion of one half of a juxtaposition by two angles.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.Skein.PlaneGraphs

/-- The rotation of the plane about the origin by the angle `θ`, counterclockwise. -/
def rotatePlane (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[cos θ * z 0 - sin θ * z 1, sin θ * z 0 + cos θ * z 1]

/-- The turn by no angle rests. -/
@[simp]
lemma rotatePlane_zero : rotatePlane 0 = id := by
  funext z; ext i; fin_cases i <;> simp [rotatePlane]

/-- A full turn brings the plane back. -/
@[simp]
lemma rotatePlane_two_pi : rotatePlane (2 * π) = id := by
  funext z; ext i; fin_cases i <;> simp [rotatePlane]

/-- A full turn the other way brings the plane back. -/
@[simp]
lemma rotatePlane_neg_two_pi : rotatePlane (-(2 * π)) = id := by
  funext z; ext i; fin_cases i <;> simp [rotatePlane]

/-- Half a turn changes the signs. -/
lemma rotatePlane_pi (z : EuclideanSpace ℝ (Fin 2)) : rotatePlane π z = -z := by
  ext i; fin_cases i <;> simp [rotatePlane]

/-- Half a turn the other way changes the signs. -/
lemma rotatePlane_neg_pi (z : EuclideanSpace ℝ (Fin 2)) : rotatePlane (-π) z = -z := by
  ext i; fin_cases i <;> simp [rotatePlane]

/-- Turns compose by adding the angles. -/
lemma rotatePlane_add (θ φ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotatePlane (θ + φ) z = rotatePlane θ (rotatePlane φ z) := by
  ext i; fin_cases i <;> simp [rotatePlane, cos_add, sin_add] <;> ring

/-- A turn is undone by the opposite one. -/
lemma leftInverse_rotatePlane (θ : ℝ) : LeftInverse (rotatePlane (-θ)) (rotatePlane θ) :=
  fun z => by
  rw [← rotatePlane_add, neg_add_cancel, rotatePlane_zero, id_eq]

/-- A turn as a linear map. -/
def rotatePlaneL (θ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := rotatePlane θ
      map_add' := fun a b => by ext i; fin_cases i <;> simp [rotatePlane] <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [rotatePlane] <;> ring }

/-- The derivative of a turn is the turn. -/
lemma hasFDerivAt_rotatePlane (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (rotatePlane θ) (rotatePlaneL θ) z :=
  (rotatePlaneL θ).hasFDerivAt

/-- Turns are smooth in the angle and the point. -/
lemma contDiff_rotatePlane :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => rotatePlane p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  have hc : ∀ j : Fin 2, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
  fin_cases i <;> simp [rotatePlane]
  · exact ((contDiff_cos.comp contDiff_fst).mul (hc 0)).sub
      ((contDiff_sin.comp contDiff_fst).mul (hc 1))
  · exact ((contDiff_sin.comp contDiff_fst).mul (hc 0)).add
      ((contDiff_cos.comp contDiff_fst).mul (hc 1))

/-- The turns form a family of injective immersions. -/
lemma isImmersionFamily_rotatePlane : IsImmersionFamily (I := 𝓡 2) rotatePlane where
  smooth := contDiff_rotatePlane.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  injective θ := (leftInverse_rotatePlane θ).injective
  immersion θ z := by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_rotatePlane θ z).fderiv]
    exact (leftInverse_rotatePlane θ).injective

/-- The squeezes are smooth. -/
lemma contDiff_squeezePlane (right : Bool) : ContDiff ℝ ∞ (squeezePlane right) := by
  refine contDiff_euclidean.2 fun i => ?_
  have hc : ∀ j : Fin 2, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  fin_cases i <;> simp [squeezePlane]
  · cases right
    exacts [(contDiff_exp.comp (hc 0).neg).neg, contDiff_exp.comp (hc 0)]
  · exact hc 1

/-- One half of a juxtaposition moved by two angles: the plane is turned by the second, squeezed
onto that half and turned by the first. -/
def pairMotion (right : Bool) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  rotatePlane q.1 ∘ squeezePlane right ∘ rotatePlane q.2

/-- The motions of one half are smooth in the angles and the point. -/
lemma contDiff_pairMotion (right : Bool) :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) => pairMotion right p.1 p.2 := by
  have g1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) => (p.1.2, p.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have h1 := contDiff_rotatePlane.comp g1
  have h2 := (contDiff_squeezePlane right).comp h1
  have g2 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) => p.1.1 :=
    contDiff_fst.comp contDiff_fst
  have h3 := contDiff_rotatePlane.comp (g2.prodMk h2)
  simpa only [pairMotion, Function.comp_def] using h3

/-- The differential of a motion of one half is one-to-one. -/
lemma injective_fderiv_pairMotion (right : Bool) (q : ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Injective (fderiv ℝ (pairMotion right q) z) := by
  have h1 := (hasFDerivAt_squeezePlane right (rotatePlane q.2 z)).comp z
    (hasFDerivAt_rotatePlane q.2 z)
  have h2 : HasFDerivAt (pairMotion right q) ((rotatePlaneL q.1).comp
      ((squeezePlaneDeriv right (rotatePlane q.2 z)).comp (rotatePlaneL q.2))) z :=
    (hasFDerivAt_rotatePlane q.1 (squeezePlane right (rotatePlane q.2 z))).comp z h1
  rw [h2.fderiv]
  exact ((leftInverse_rotatePlane q.1).injective).comp
    ((injective_squeezePlaneDeriv right _).comp (leftInverse_rotatePlane q.2).injective)

/-- The motions of one half form a family of injective immersions. -/
lemma isImmersionFamily_pairMotion (right : Bool) :
    IsImmersionFamily (I := 𝓡 2) (pairMotion right) where
  smooth := (contDiff_pairMotion right).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  injective q z z' h := by
    have h1 : squeezePlane right (rotatePlane q.2 z) = squeezePlane right (rotatePlane q.2 z') :=
      (leftInverse_rotatePlane q.1).injective h
    have h2 := squeezePlane_injective (a₁ := (right, rotatePlane q.2 z))
      (a₂ := (right, rotatePlane q.2 z')) h1
    exact (leftInverse_rotatePlane q.2).injective (congrArg Prod.snd h2)
  immersion q z := by
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_pairMotion right q z

/-- At equal angles of the first kind the two halves are apart. -/
lemma pairMotion_ne (q q' : ℝ × ℝ) (h : q.1 = q'.1) (z z' : EuclideanSpace ℝ (Fin 2)) :
    pairMotion false q z ≠ pairMotion true q' z' := fun he => by
  have h1 := (leftInverse_rotatePlane q.1).injective (he.trans (by rw [pairMotion, h]; rfl))
  have h2 := squeezePlane_injective (a₁ := (false, _)) (a₂ := (true, _)) h1
  exact Bool.false_ne_true (congrArg Prod.fst h2)

/-- Without turns the motion is the squeeze. -/
@[simp]
lemma pairMotion_zero (right : Bool) : pairMotion right (0, 0) = squeezePlane right := by
  simp [pairMotion]

/-- Half a turn undone by half a turn exchanges the squeezes. -/
@[simp]
lemma pairMotion_pi (right : Bool) : pairMotion right (π, -π) = squeezePlane (!right) := by
  funext z
  ext i
  cases right <;> fin_cases i <;>
    simp [pairMotion, rotatePlane_pi, rotatePlane_neg_pi, squeezePlane]

/-- A full turn of both kinds brings the squeeze back. -/
@[simp]
lemma pairMotion_two_pi (right : Bool) :
    pairMotion right (2 * π, -(2 * π)) = squeezePlane right := by
  simp [pairMotion]

/-- A full turn about the own middle brings the squeeze back. -/
@[simp]
lemma pairMotion_zero_two_pi (right : Bool) :
    pairMotion right (0, 2 * π) = squeezePlane right := by
  simp [pairMotion]

/-- A full turn of the whole plane brings the squeeze back. -/
@[simp]
lemma pairMotion_two_pi_zero (right : Bool) :
    pairMotion right (2 * π, 0) = squeezePlane right := by
  simp [pairMotion]

/-- Half a turn of both kinds more moves a half as the other one was moved. -/
lemma pairMotion_add_pi (right : Bool) (α φ : ℝ) :
    pairMotion right (α + π, φ - π) = pairMotion (!right) (α, φ) := by
  funext z
  have h : pairMotion right (π, -π) (rotatePlane φ z) = squeezePlane (!right) (rotatePlane φ z) :=
    congrFun (pairMotion_pi right) _
  calc pairMotion right (α + π, φ - π) z
      = rotatePlane α (pairMotion right (π, -π) (rotatePlane φ z)) := by
        simp only [pairMotion, Function.comp_apply]
        rw [rotatePlane_add α π, sub_eq_neg_add, rotatePlane_add (-π) φ]
    _ = pairMotion (!right) (α, φ) z := by rw [h]; rfl

/-- A full turn of both kinds more moves a half alike. -/
lemma pairMotion_add_two_pi (right : Bool) (α φ : ℝ) :
    pairMotion right (α + 2 * π, φ - 2 * π) = pairMotion right (α, φ) := by
  rw [show α + 2 * π = α + π + π by ring, show φ - 2 * π = φ - π - π by ring, pairMotion_add_pi,
    pairMotion_add_pi, Bool.not_not]

end Canon.Skein.PlaneGraphs
