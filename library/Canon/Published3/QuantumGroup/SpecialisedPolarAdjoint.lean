/-
The antiinvolution of the polarization on Lusztig's integral form and on its specialisations.
-/
import Canon.Lemmas.Links3.QuantumGroup.PolarAdjoint
import Canon.QuantumGroup.Restricted

/-!
# The antiinvolution of the polarization at a value of the parameter

Lusztig's integral form of a quantum group is stable under the antiinvolution `φ` of the
polarization, so that `φ` acts on the specialisations of the integral form, also at a root of unity.

## Main definitions

* `Published3.QuantumGroup.lusztigPolarAdjoint R`: the restriction of `φ` to the integral form.
* `Published3.QuantumGroup.specialisedPolarAdjoint R B ζ`: its base change to the specialisation of
  the integral form at a unit `ζ` of a commutative ring `B`.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The antiinvolution `φ` of the polarization on **Lusztig's integral form** over `ℤ[q, q⁻¹]`: the
restriction of that of the generic quantum group over `ℚ(q)`.  On the divided powers it has the
values `φ (E_i^(n)) = q_i^(n²) F_i^(n) K̃_{-i}^n` and `φ (F_i^(n)) = q_i^(n²) E_i^(n) K̃_i^n`, and
it fixes the `K_μ`.

See more: standard notion (Beck, Nakajima, Crystal bases and two-sided cells of quantum affine algebras,
arXiv:math/0212253, Section 2.2 and (2.19); Habiro, Lê, Unified quantum invariants for integral
homology spheres associated with simple Lie algebras, arXiv:1503.03549, Section 5.2 (after
Kashiwara, 1991)) -/
def lusztigPolarAdjoint : Uq.lusztigForm ℤ ℚ R →ₗ[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R where
  toFun x := ⟨polarAdjoint (RatFunc ℚ) (genericParameter ℚ) R x,
    PolarAdjoint.polarAdjoint_mem R x.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext ((polarAdjoint _ _ R).map_smul (a : RatFunc ℚ) x.1)

/-- The antiinvolution `φ` of the polarization on the **specialisation** of Lusztig's integral form
at a unit `ζ` of a commutative ring `B`, for example a root of unity: the base change of that of the
integral form along `q ↦ ζ`.  With `ζ_i = ζ ^ (d i)` its values are
`φ (E_i^(n)) = ζ_i^(n²) F_i^(n) K̃_{-i}^n`, `φ (F_i^(n)) = ζ_i^(n²) E_i^(n) K̃_i^n` and
`φ (K_μ) = K_μ`.

See more: standard notion (Lusztig, Quantum groups at roots of 1) -/
def specialisedPolarAdjoint (B : Type*) [CommRing B] (ζ : Bˣ) :
    RestrictedUq R B ζ →ₗ[B] RestrictedUq R B ζ :=
  letI := specializationAlgebra B ζ
  (lusztigPolarAdjoint R).baseChange B

end Published3.QuantumGroup

end
