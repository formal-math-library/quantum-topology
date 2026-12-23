/-
The L²-signature of a hermitian matrix over the skew field of fractions of a group algebra.
-/
import Canon.TopManifold.RhoInvariant
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.RingTheory.OreLocalization.NonZeroDivisors
import Mathlib.RingTheory.OreLocalization.Ring

/-!
# `L²`-signatures over the skew field of fractions

For a group `Γ` whose group algebra `ℂ[Γ]` satisfies the Ore condition, as it does for a PTFA
group, its ring of fractions `K` is Mathlib's Ore localisation at the non-zero-divisors.  A
hermitian matrix over `K` is congruent to a matrix over `ℂ[Γ]`: clear the denominators by a
matrix `B` over `ℂ[Γ]` that is invertible over `K`.  The `L²`-signature of the latter is the
`L²`-signature of the former.

## Main definitions

* `TopologicalFour.LTwo.IsLocalizedL2Signature h s`: `s` is the `L²`-signature of the matrix `h`
  over the ring of fractions of `ℂ[Γ]`.
-/

noncomputable section

open scoped nonZeroDivisors
open OreLocalization

namespace TopologicalFour.LTwo

variable {Γ : Type*} [Group Γ] {k : ℕ}

/-- The real number `s` is the **`L²`-signature** of the matrix `h` over the ring of fractions `K`
of the group algebra `ℂ[Γ]`: for some matrices `B` and `C` over `ℂ[Γ]`, with `B` invertible over
`K`, the matrix `B* h B` is `C`, and `s` is the `L²`-signature of `C`.  So `h` is hermitian and
for PTFA `Γ` and invertible `h`, `s` is the value of `σ⁽²⁾ : L⁰(K) → ℝ`.

See more: cot-knot-concordance-whitney p.34
See more: cot-knot-concordance-whitney p.24
Convention: the source takes the signature over the algebra of affiliated operators, which contains `K` for PTFA `Γ`, the intended groups; clearing denominators by a congruence replaces it, and for these groups independence of `B` is the invariance of the signature under congruence; for other groups the same words are used, nothing claimed. -/
def IsLocalizedL2Signature [OreSet (MonoidAlgebra ℂ Γ)⁰]
    (h : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)[(MonoidAlgebra ℂ Γ)⁰⁻¹]) (s : ℝ) : Prop :=
  ∃ B C : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ),
    IsUnit (B.map (numeratorRingHom (S := (MonoidAlgebra ℂ Γ)⁰))) ∧
      (Matrix.of fun i j => GroupRing.adjointElement (B j i)).map
            (numeratorRingHom (S := (MonoidAlgebra ℂ Γ)⁰)) * h *
          B.map (numeratorRingHom (S := (MonoidAlgebra ℂ Γ)⁰)) =
        C.map (numeratorRingHom (S := (MonoidAlgebra ℂ Γ)⁰)) ∧
      GroupRing.IsL2Signature C s

end TopologicalFour.LTwo

end
