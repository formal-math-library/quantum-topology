/-
The quantum representation of the mapping class group of a surface at an odd level, as a
homomorphism.
-/
import Canon.QuantumRep.Basic
import Canon.Lemmas.QuantumRep.Homomorphism
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The quantum representation of the mapping class group at an odd level

For an odd integer `r` and a primitive `2 r`-th root of unity `A`, the Reshetikhin–Turaev theory
of `SO(3)` gives every closed oriented surface `Σ` a finite-dimensional vector space `V_r(Σ)`
and every mapping class `φ` of `Σ` an invertible operator `ρ_r(φ)` on it, the vector of the
mapping cylinder of `φ`, up to a scalar: a projective representation of the mapping class group.
Here it is recorded by the conjugations `C ↦ ρ_r(φ) C ρ_r(φ)⁻¹` of the operators, which form a
homomorphism into the linear automorphisms of the operator space `End(V_r(Σ))`.

## Main definition

* `QuantumRep.so3Rep o r A`: the quantum representation of the mapping class group of the
  oriented surface `S` at the primitive `2 r`-th root of unity `A`, as a group homomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The **quantum representation of the mapping class group** of the oriented surface `S` at
the odd level `r`, for a primitive `2 r`-th root of unity `A`: the projective representation
`ρ_r` of the mapping class group of `S` on the vector space `V_r(S)` of the theory, as the group
homomorphism from the mapping class group to the linear automorphisms of the operator space
`End(V_r(S))` that sends a mapping class `φ` to the conjugation by `ρ_r(φ)`.  This automorphism
maps the operator of every framed link to the operator of its image under the representatives
of `φ`.  For a connected closed surface and `r ≥ 3` the operator space is the space of endomorphisms
of `V_r(S)`, and `φ` acts by the conjugation with its operator
(`FurtherNotions.QuantumAction.exists_equiv_end_rep_eq_conj`).

See more: detcherry-kalfagianni-gromov-norm p.10
See more: detcherry-kalfagianni-gromov-norm p.9
See more: detcherry-kalfagianni-gromov-norm p.10
Convention: `ρ_r(φ)` in `PEnd(V_r(Σ))` is recorded by its conjugation on `End(V_r(Σ))`, the operator space of the surface without marked points at the parameter `A`, as in `QuantumRep.rep`; the same formula is kept for even `r`, and for a surface with boundary, whose boundary components get the colour `0`. -/
def so3Rep [T2Space S] (o : Manifold.Orientation I S) (r : ℕ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (2 * r)}) :
    Surface.Mod o (∅ : Set S) →*
      (OperatorSpace o (∅ : Set S) (A : ℂˣ) 0 0 ≃ₗ[ℂ] OperatorSpace o (∅ : Set S) (A : ℂˣ) 0 0) :=
  repHom o ∅ A 0 0 (preservesColours_empty 0)

end QuantumRep
