/-
The quantum trace homomorphism of Bonahon and Wong.
-/
import Canon.Lemmas.QuantumTrace.BaseChange.Laurent
import Canon.Lemmas.QuantumTrace.Classical.ClassicalLimit
import Canon.Lemmas.QuantumTrace.Injective
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.QuantumTrace.Trace.Statements

/-!
# The quantum trace homomorphism of Bonahon and Wong

`Skein.exists_injective_algHom_skeinAlgebra_chekhovFock_proved`: the injective homomorphism from
the Kauffman bracket skein algebra to the Chekhov–Fock algebra.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

attribute [local instance 2000] ContMDiffAdd.toIsManifold

/-- **The quantum trace homomorphism** (Bonahon–Wong, *Representations of the Kauffman bracket skein
algebra II*, Theorem 4): for an oriented punctured surface without boundary with an ideal
triangulation `lam`, a nonzero complex number `w` and `A = w⁻²`, there is an injective algebra
homomorphism from the Kauffman bracket skein algebra at `A` to the Chekhov–Fock algebra of `lam`
with parameter `w`.

Route: the source states the theorem with a reference to *Quantum traces* and gives no proof. The
homomorphism is the quantum trace of Theorem 11 there, here a member of the family of
`Skein.IsQuantumTrace.exists_isQuantumTrace`, which is a face trace
(`Skein.IsQuantumTrace.isFaceTrace`). Its injectivity is Proposition 29 there, here
`Skein.IsFaceTrace.injective_comp_bridge`, with the same proof. The multicurves are a basis of the
skein algebra (`Skein.exists_basis_curveClass_smoothMulticurveClass`), and each is isotopic to one
in normal position (`Surface.IdealTriangulation.IsNormalCurve.exists_mem`). There the numbers of its
points on the edges are the exponents of the leading monomial of its trace
(`Skein.IsFaceTrace.repr_apply_mk_of_isNormalCurve`) and determine its isotopy class
(`Surface.IdealTriangulation.IsNormalCurve.mk_eq_mk`), so `LinearMap.injective_of_leading` applies.
Lê's second construction of the homomorphism (Theorem 1 of *Quantum Teichmüller spaces and quantum
trace map*), in the skein algebra of Muller, is not used.

Departure: the quantum trace of this library is defined on the skein algebra of stated tangles and
takes its values in the balanced Chekhov–Fock algebra. The homomorphism of the statement is the
composite of the bridge map `Skein.exists_algHom_skeinModule_coarseStatedSkein` from the Kauffman
bracket skein algebra, of the quantum trace and of the inclusion of the balanced subalgebra; it is
defined on the opposite algebra because the first factor of a product is stacked above the second
here and below it in the source. -/
theorem exists_injective_algHom_skeinAlgebra_chekhovFock_proved {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (_hS : Surface.IsPuncturedBordered o) {F E : Type*} [Fintype F]
    (lam : Surface.IdealTriangulation S F E) (hlam : lam.IsSmooth (𝓡∂ 2) o) (w : ℂˣ) :
    ∃ f : (SkeinModule (thickenedOrientation o) ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
        ChekhovFock ℂ w lam.side,
      Function.Injective f := by
  obtain ⟨Tr, hTr⟩ := IsQuantumTrace.exists_isQuantumTrace (R := ℂ) w
  obtain ⟨B, -, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o ℂ (w⁻¹ ^ 2)
  refine ⟨(ChekhovFock.balanced w lam.side).val.comp
    ((Tr S o F E lam hlam).comp (AlgHom.op B)), ?_⟩
  intro x y hxy
  exact unop_injective ((hTr.isFaceTrace hlam).injective_comp_bridge hlam B hB hxy)

end Skein
