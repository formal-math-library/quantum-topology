import Canon.Topology.Knot.Khovanov.Complex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Additive


noncomputable section

open CategoryTheory Limits
open scoped TensorProduct ChangeOfRings

namespace Khovanov

def GroundRing.specializeZero (R : Type) [CommRing R] : GroundRing →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) fun _ => 0

namespace PlaneDiagram

namespace CubeOfResolutions

variable {D : PlaneDiagram} (Q : D.CubeOfResolutions)

def markedCircle (p : ℝ × ℝ) (hp : ∀ J, p ∈ Q.resolutions.res J) (L : Finset D.crossingFinset) :
    ConnectedComponents (Q.resolutions.res fun x => decide (x ∈ L)) :=
  ConnectedComponents.mk ⟨p, hp _⟩

def baseChangedComplex (R : Type) [CommRing R] : CochainComplex (ModuleCat.{0} R) ℤ :=
  ((ModuleCat.extendScalars (GroundRing.specializeZero R)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj Q.shiftedCubeComplex

def IsReducedGenerator (p : ℝ × ℝ) (hp : ∀ J, p ∈ Q.resolutions.res J) (i : ℤ)
    (m : Q.shiftedCubeComplex.X i) : Prop :=
  ∃ (L : {L : Finset D.crossingFinset // (L.card : ℤ) = i + D.numNeg})
    (w : ConnectedComponents (Q.resolutions.res fun x => decide (x ∈ L.1)) →
      DualNumber GroundRing),
    (∀ k, w k = 1 ∨ w k = DualNumber.eps) ∧ w (Q.markedCircle p hp L.1) = DualNumber.eps ∧
    m = (biproduct.ι (fun L : {L : Finset D.crossingFinset // (L.card : ℤ) = i + D.numNeg} =>
      Q.signedCube.obj L.1) L).hom ((Q.vertexEquiv L.1).symm (⨂ₜ[GroundRing] k, w k))

def reducedChains (R : Type) [CommRing R] (p : ℝ × ℝ) (hp : ∀ J, p ∈ Q.resolutions.res J)
    (i : ℤ) : Submodule R ((Q.baseChangedComplex R).X i) :=
  Submodule.span R ((fun m => ((1 : R) ⊗ₜ[GroundRing, GroundRing.specializeZero R] m :
    (ModuleCat.extendScalars (GroundRing.specializeZero R)).obj (Q.shiftedCubeComplex.X i))) ''
      {m | Q.IsReducedGenerator p hp i m})

def reducedGrading (R : Type) [CommRing R] (p : ℝ × ℝ) (hp : ∀ J, p ∈ Q.resolutions.res J)
    (i j : ℤ) : Submodule R ((Q.baseChangedComplex R).X i) :=
  Submodule.span R ((fun m => ((1 : R) ⊗ₜ[GroundRing, GroundRing.specializeZero R] m :
    (ModuleCat.extendScalars (GroundRing.specializeZero R)).obj (Q.shiftedCubeComplex.X i))) ''
      {m | Q.IsReducedGenerator p hp i m ∧ m ∈ Q.shiftedGrading i (j - 1)})

abbrev reducedCohomology (R : Type) [CommRing R] (p : ℝ × ℝ)
    (hp : ∀ J, p ∈ Q.resolutions.res J) (i : ℤ) : Type :=
  ↥(Q.reducedChains R p hp i ⊓ LinearMap.ker ((Q.baseChangedComplex R).d i (i + 1)).hom) ⧸
    ((Q.reducedChains R p hp (i - 1)).map ((Q.baseChangedComplex R).d (i - 1) i).hom).comap
      (Q.reducedChains R p hp i ⊓ LinearMap.ker ((Q.baseChangedComplex R).d i (i + 1)).hom).subtype

def reducedCohomologyGrading (R : Type) [CommRing R] (p : ℝ × ℝ)
    (hp : ∀ J, p ∈ Q.resolutions.res J) (i j : ℤ) :
    Submodule R (Q.reducedCohomology R p hp i) :=
  ((Q.reducedGrading R p hp i j).comap
    (Q.reducedChains R p hp i ⊓
      LinearMap.ker ((Q.baseChangedComplex R).d i (i + 1)).hom).subtype).map (Submodule.mkQ _)

end CubeOfResolutions

end PlaneDiagram

end Khovanov
