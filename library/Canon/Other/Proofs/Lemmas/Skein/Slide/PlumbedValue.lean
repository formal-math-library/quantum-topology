import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.CrossingLinks
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator

/-!
# Coloured values of a pair of curves in a plumbing

An orientation preserving embedding `Ψ` of a thickened surface into a manifold carries the flat
lifts of two curves, the first above the second, to a pair of framed knots. In the thickened
surface, threading polynomials along the two lifts gives the product of their values at the two
curves in the skein algebra.

## Main results

* `Canon.Skein.Slide.plumbedPair`
* `Canon.Skein.Slide.plumbedPair_band`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Slide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J N}
  {Ψ : F × openUnitInterval → N}

/-- The two curves `γ`, `δ` lifted flat, `γ` at height `3/4` and `δ` at height `1/4`, and carried
by the embedding `Ψ`. -/
def plumbedPair (hΨ : ContMDiff (I.prod 𝓘(ℝ)) J ∞ Ψ) (hinj : Injective Ψ)
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) J Ψ x)) (γ δ : SimpleClosedCurve I F) :
    FramedLink J N :=
  (γ.flatLift.stack δ.flatLift).map hΨ hinj himm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The pair has two components. -/
@[simp]
theorem numComponents_plumbedPair (hΨ : ContMDiff (I.prod 𝓘(ℝ)) J ∞ Ψ) (hinj : Injective Ψ)
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) J Ψ x)) (γ δ : SimpleClosedCurve I F) :
    (plumbedPair hΨ hinj himm γ δ).numComponents = 2 := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The pair lies in the range of the embedding. -/
theorem image_plumbedPair_subset (hΨ : ContMDiff (I.prod 𝓘(ℝ)) J ∞ Ψ) (hinj : Injective Ψ)
    (himm : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) J Ψ x)) (γ δ : SimpleClosedCurve I F) :
    (plumbedPair hΨ hinj himm γ δ).image ⊆ range Ψ := by
  rw [plumbedPair, FramedLink.image_map]
  exact image_subset_range _ _

variable [I.Boundaryless] [T2Space F] [J.Boundaryless] [T2Space N]
  {R : Type*} [CommRing R] {A : Rˣ}

/-- Threading two polynomials along the flat lifts of two curves, one above the other, gives the
product of their values at the curves. -/
theorem threadEach_stack_flatLift (γ δ : SimpleClosedCurve I F) (P Q : Polynomial R) :
    SkeinModule.threadEach (thickeningOrientation o) A (γ.flatLift.stack δ.flatLift) ![P, Q] =
      (show SkeinAlgebra o R A from
        Polynomial.aeval (SkeinAlgebra.mk o R A γ.flatLift) P *
          Polynomial.aeval (SkeinAlgebra.mk o R A δ.flatLift) Q) := by
  have hPQ : (![P, Q] : Fin (1 + 1) → Polynomial R) =
      Fin.append (fun _ : Fin 1 => P) fun _ : Fin 1 => Q := by
    funext i
    fin_cases i <;> rfl
  refine (congrArg (SkeinModule.threadEach (thickeningOrientation o) A _) hPQ).trans ?_
  refine (SkeinModule.threadEach_union_map γ.flatLift δ.flatLift (fun _ => P) (fun _ => Q)
    contMDiff_raise raise_injective (isOrientationPreserving_raise o) contMDiff_lower
    lower_injective (isOrientationPreserving_lower o) disjoint_range_raise_lower _).trans ?_
  rw [← SkeinModule.isThreading_iff_eq_threadEach.1 (SkeinAlgebra.isThreading_flatLift γ),
    ← SkeinModule.isThreading_iff_eq_threadEach.1 (SkeinAlgebra.isThreading_flatLift δ)]
  rfl

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space N] in
/-- In the punctured torus the components of the pair are the images of the two curves at the
heights `3/4` and `1/4`, framed by half the upward unit vector. -/
theorem plumbedPair_band {Φ : Skein.Torus.punctured × openUnitInterval → N}
    (hΦ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J ∞ Φ) (hinj : Injective Φ)
    (himm : ∀ x, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J Φ x))
    (γ δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Skein.Torus.punctured) (t : ℝ) {v w : ℝ × ℝ}
    (hv : (γ t : Canon.Torus) = Skein.Torus.angleMap 1 v)
        (hw : (δ t : Canon.Torus) = Skein.Torus.angleMap 1 w) :
    (plumbedPair hΦ hinj himm γ δ).band (Fin.castAdd 1 (0 : Fin 1)) t =
        tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J Φ (Skein.Torus.puncturedPoint (1 / 2) v (3 / 4))
            ∧
      (plumbedPair hΦ hinj himm γ δ).band (Fin.natAdd 1 (0 : Fin 1)) t =
        tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J Φ (Skein.Torus.puncturedPoint (1 / 2) w (1 / 4))
            :=
  ⟨congrArg (tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J Φ)
      (Plumbing.stack_flatLift_band γ δ t hv hw).1,
    congrArg (tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J Φ)
        (Plumbing.stack_flatLift_band γ δ t hv hw).2⟩

end Canon.Skein.Slide

end
