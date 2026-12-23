/-
Proof: Lê's cutting-based quantum trace equals the quantum trace of Bonahon and Wong.
-/
import Canon.QuantumTrace.CuttingTrace.Statements
import Canon.Lemmas.QuantumTrace.BonahonWongEqLe
import Canon.Lemmas.QuantumTrace.TraceExists

/-!
# The cutting-based quantum trace is the quantum trace of Bonahon and Wong

The quantum trace exists over every commutative ring
(`Skein.IsQuantumTrace.exists_isQuantumTrace`), every smooth ideal triangulation has a triangular
decomposition, and the trace of a stated skein, split over the faces, is the tensor power of the
trace of the triangle applied to the decomposition
(`Skein.IsQuantumTrace.faceHom_apply_eq_map_triangularDecomposition`); the homomorphism of the
triangle of Lê is that trace, read in the Chekhov–Fock algebra.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

universe u v t

noncomputable section

namespace Skein

variable {R : Type*} [CommRing R] {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : Surface.IdealTriangulation D Unit (Fin 3)}

/-- Lê's homomorphism of the triangle is the quantum trace of the triangle, read in the
Chekhov–Fock algebra. -/
theorem coe_eq_cuttingTriangleMap (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    {trT : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}
    (htr : IsStatedQuantumTrace.TriangleValues w τ
      fun K => (trT (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side)) :
    (ChekhovFock.balanced w τ.side).val.comp trT = cuttingTriangleMap w hτ :=
  (existsUnique_algHom_op_cornerValue w hτ).unique
    (fun k ε ε' K p₁ p₂ hK h₁ h₂ => htr K p₁ p₂ ε ε' k hK h₁ h₂)
    (Classical.choose_spec (existsUnique_algHom_op_cornerValue w hτ)).1

/-- **Lê's cutting-based quantum trace equals the quantum trace of Bonahon and Wong.**

Route: Lê, Theorem 5.2.  On a triangle, where he compares the two maps on generators, they agree by
`Skein.coe_eq_cuttingTriangleMap`: a homomorphism is fixed by its values at the corner arcs
(`Skein.existsUnique_algHom_op_cornerValue`, his Proposition 5.1).  Theorem 11 of Bonahon and Wong
gives the trace and its values on a triangle: `Skein.IsQuantumTrace.exists_isQuantumTrace` and
`Skein.IsStatedQuantumTrace.existsUnique_triangleValues`.  The triangular decomposition by cutting
is `Skein.exists_isTriangularDecomposition_of_isSmooth`.  Departure: their uniqueness of the trace
is replaced by the face state sum of a quantum trace (`Skein.IsQuantumTrace.isFaceTrace`, inside
`Skein.IsQuantumTrace.faceHom_apply_eq_map_triangularDecomposition`). -/
theorem cuttingTrace_eq_quantumTrace_proved {R : Type*} [CommRing R] (w : Rˣ) :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
        [IsManifold (𝓡∂ 2) ∞ D] (o' : Manifold.Orientation (𝓡∂ 2) D)
        (τ : Surface.IdealTriangulation D Unit (Fin 3)) (hτ : Surface.IsIdealTriangle o' τ)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o),
        Surface.IsPuncturedBordered o →
        ∀ x : CoarseStatedSkein o R (w⁻¹ ^ 2),
          cuttingTrace w h hτ.2.2 (op (StatedSkein.ofTangleSkein o R w⁻¹ x)) =
            ChekhovFock.toFaceTori w lam τ
              (Tr S o F E lam h (op x) : ChekhovFock R w lam.side) := by
  refine ⟨IsQuantumTrace.exists_isQuantumTrace w,
    fun Tr hTr S _ _ _ o D _ _ _ o' τ hτ F E _ lam h _ x => ?_⟩
  have hρ := (Classical.choose_spec
    (existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ.2.2)).1
  obtain ⟨trT, htr, -⟩ := IsStatedQuantumTrace.existsUnique_triangleValues (R := R) w hτ.2.2
  have key := congrArg (PiTensorProduct.map
      fun _ : F => (ChekhovFock.balanced (R := R) w τ.side).val.toLinearMap)
    (hTr.faceHom_apply_eq_map_triangularDecomposition h hρ htr x)
  rw [IsStatedQuantumTrace.map_val_faceHom, ← LinearMap.comp_apply,
    ← PiTensorProduct.map_comp] at key
  refine Eq.trans ?_ key.symm
  change PiTensorProduct.map _ (Classical.choose
    (existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ.2.2)
    (StatedSkein.ofTangleSkein o R w⁻¹ x)) = _
  rw [← coe_eq_cuttingTriangleMap w hτ.2.2 htr]
  rfl

end Skein
