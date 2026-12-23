import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Assembly
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.BraceletExpansion
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.ModelTransfer
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.ThetaCriterion

/-!
# The bracelet of a lamination is a theta function

In the seed of each triangulation the bracelet and the bangle of a lamination are pointed at the
exponent of its colouring, and the degrees of the bangle witness the key inequalities of the
bracelet. As this holds in every seed that models a triangulation, the bracelet is the theta
function of that exponent.

## Main results

* `Canon.MarkedSurface.IntegerLamination.isThetaFunction_quantumBracelet_of_pointed`;
* `Canon.MarkedSurface.IntegerLamination.isThetaFunction_quantumBracelet`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.MarkedSurface.IntegerLamination

open IdealTriangulation QuantumSeed

variable {S : MarkedSurface} {D : Type} [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
  {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}

/-- If in the seed of every triangulation the bracelet of a lamination and its bangle are pointed
at the exponent of the colouring, with the key inequalities for the bracelet witnessed by the two,
then the bracelet is the theta function of that exponent. -/
theorem isThetaFunction_quantumBracelet_of_pointed (X : IntegerLamination S) (hb : S.BoundaryMarked)
    (hι : IsFractionDivisionRing ι) {B : ShiftBoxes S}
    (hdata : ∀ (U : IdealTriangulation S) (Q : QuantumSeed halfVariable D U.gluing.interiorEdges),
      U.IsTriangulationSeed ι Q → ∀ c : Fin X.numCurves → Fin U.numFaces × Fin 3 → ℕ,
      (∀ i, B.HasNormalColour U (X.single i) (c i)) → ∃ P R,
        Q.IsPointedExpansion (X.colouredExponent U c) P (ι (X.quantumBracelet _ halfVariable)) ∧
        Q.IsPointedExpansion (X.colouredExponent U c) R (ι (X.quantumBangle _ halfVariable)) ∧
        Q.IsKeySupport (X.colouredExponent U c) P {κ | P κ ≠ 0 ∨ R κ ≠ 0})
    {T : IdealTriangulation S} {Q : QuantumSeed halfVariable D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) {c : Fin X.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hc : ∀ i, B.HasNormalColour T (X.single i) (c i)) :
    Q.IsThetaFunction (X.colouredExponent T c) (ι (X.quantumBracelet _ halfVariable)) := by
  obtain ⟨e, -, hcomp, hle⟩ := exists_localized_embedding hb hι hQ
  have hmem : ∀ x, ι x ∈ Q.quantumUpperClusterAlgebra := fun x =>
    hle ⟨MullerAlgebra.toLocalized _ _ x, AlgHom.congr_fun hcomp x⟩
  obtain ⟨P, R, hP, hR, -⟩ := hdata T Q hQ c hc
  refine isThetaFunction_of_keySupports hb hι hQ hP (hmem _) fun T' σ Q' hm _ => ?_
  obtain ⟨Q₁, h₁⟩ := exists_isTriangulationSeed hb hι T'
  have hcol : ∀ i, ∃ c', B.HasNormalColour T' (X.single i) c' := fun i =>
    ShiftBoxes.exists_hasNormalColour
      ⟨fun a b s hs t ht h => ⟨Subsingleton.elim (α := Fin 1) a b,
        (X.isIrreducible.1 i i s hs t ht h).2⟩, fun _ => X.isIrreducible.2 i⟩
  choose c' hc' using hcol
  obtain ⟨P', R', hP', hR', hkey⟩ := hdata T' Q₁ h₁ c' hc'
  refine ⟨_, _, _, R, _, hm.isPointedExpansion h₁ hP', hmem _, hR, hm.isPointedExpansion h₁ hR',
    ((hm.haveRelabelledMatrices h₁).isKeySupport hkey).mono ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  simpa using hκ

/-- **The bracelet is a theta function.** In the seed of a triangulation the bracelet of a
lamination is the theta function of the exponent of the colouring of its curves. -/
theorem isThetaFunction_quantumBracelet (X : IntegerLamination S) (hb : S.BoundaryMarked)
    (hι : IsFractionDivisionRing ι) {B : ShiftBoxes S} {T : IdealTriangulation S}
    {Q : QuantumSeed halfVariable D T.gluing.interiorEdges} (hQ : T.IsTriangulationSeed ι Q)
    {c : Fin X.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hc : ∀ i, B.HasNormalColour T (X.single i) (c i)) :
    Q.IsThetaFunction (X.colouredExponent T c) (ι (X.quantumBracelet _ halfVariable)) :=
  X.isThetaFunction_quantumBracelet_of_pointed hb hι
    (fun _ _ hQ' _ hcs => X.exists_isKeySupport_quantumBracelet hb hι hQ' hcs) hQ hc

end Canon.MarkedSurface.IntegerLamination

end
