import Canon.Skein.Cluster.Double.Basic

noncomputable section

open ClusterAlgebra

namespace ClusterAlgebra.DoubleFurtherChecks

open Finset

variable {I : Type}

/-- `d log` of a character is additive: `d log χ^{m+n} = d log χ^m + d log χ^n`.
See more: fock-goncharov-quantum-dilogarithm, §2.2, unnumbered, formula (22).
Catalogue: qt-con-the-k2-class-w-i-of-the-symplectic-double. -/
theorem dlog_add [DecidableEq I] (m n : (I → ℤ) × (I → ℤ)) :
    DoubleTorusRing.dlog (m + n) = DoubleTorusRing.dlog m + DoubleTorusRing.dlog n := by
  unfold DoubleTorusRing.dlog
  have hmul : (AddMonoidAlgebra.single (m + n) (1 : ℚ) : DoubleTorusRing I) =
      AddMonoidAlgebra.single m 1 * AddMonoidAlgebra.single n 1 := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hmul, Derivation.leibniz, smul_add, smul_smul, smul_smul,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    show -(m + n) + m = -n by abel, show -(m + n) + n = -m by abel, add_comm]
  try simp only [mul_one]

end ClusterAlgebra.DoubleFurtherChecks
