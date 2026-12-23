/-
The standard coproduct of Lusztig's quantum group at a parameter.
-/
import Canon.RepresentationTheory.QuantumGroup.LusztigForm
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# The standard Hopf structure on Lusztig's quantum group

A Hopf structure on `LusztigAt k A d q` has the standard coproduct when it extends the algebra
structure of the presentation, every `K_i` is grouplike and the divided powers follow the
divided-power formulas of `Δ E = E ⊗ 1 + K ⊗ E` and `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`.  This is Jantzen's
convention, the opposite of the coproduct of Chari and Pressley.
-/

noncomputable section

open TensorProduct

universe u

namespace QuantumGroup

variable (k : Type u) [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

/-- The Hopf structure on `LusztigAt k A d q` extends its algebra structure, makes each `K_i`
grouplike and has, on the divided powers, the coproduct determined by `Δ E = E ⊗ 1 + K ⊗ E`,
`Δ F = F ⊗ K⁻¹ + 1 ⊗ F` and the counit that kills every positive divided power (Jantzen's
convention). -/
class LusztigAt.HasStandardHopf (q : kˣ) [HopfAlgebra k (LusztigAt k A d q)] : Prop where
  algebra_eq : (Bialgebra.toAlgebra : Algebra k (LusztigAt k A d q)) = RingQuot.instAlgebra _
  isGroupLikeElem_K (i : I) : letI : Algebra k (LusztigAt k A d q) := Bialgebra.toAlgebra
    IsGroupLikeElem k (LusztigAt.gen k A d q (.K i) 1)
  comul_E (i : I) (r : ℕ) : letI : Algebra k (LusztigAt k A d q) := Bialgebra.toAlgebra
    Coalgebra.comul (R := k) (LusztigAt.gen k A d q (.E i) r) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, (((q ^ d i) ^ (p.1 * p.2) : kˣ) : k) •
      ((LusztigAt.gen k A d q (.E i) p.1 * LusztigAt.gen k A d q (.K i) p.2) ⊗ₜ[k]
        LusztigAt.gen k A d q (.E i) p.2)
  comul_F (i : I) (r : ℕ) : letI : Algebra k (LusztigAt k A d q) := Bialgebra.toAlgebra
    Coalgebra.comul (R := k) (LusztigAt.gen k A d q (.F i) r) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, (((q ^ d i) ^ (p.1 * p.2) : kˣ) : k) •
      (LusztigAt.gen k A d q (.F i) p.2 ⊗ₜ[k]
        (LusztigAt.gen k A d q (.F i) p.1 * LusztigAt.gen k A d q (.Kinv i) p.2))
  counit_E (i : I) (r : ℕ) : letI : Algebra k (LusztigAt k A d q) := Bialgebra.toAlgebra
    0 < r → Coalgebra.counit (R := k) (LusztigAt.gen k A d q (.E i) r) = 0
  counit_F (i : I) (r : ℕ) : letI : Algebra k (LusztigAt k A d q) := Bialgebra.toAlgebra
    0 < r → Coalgebra.counit (R := k) (LusztigAt.gen k A d q (.F i) r) = 0

end QuantumGroup
