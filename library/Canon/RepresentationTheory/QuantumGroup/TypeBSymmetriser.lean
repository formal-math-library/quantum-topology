import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup
import Mathlib.LinearAlgebra.Matrix.Cartan

namespace CartanMatrix

/-- The symmetriser `d = (2, …, 2, 1)` of the type `B_n` Cartan matrix in the convention
`⁅h_i, e_j⁆ = a_ij • e_j` (Mathlib's `CartanMatrix.C n`): `d_i = (α_i, α_i)/2` for the invariant
form with `(α, α) = 2` on short roots; the last node (the short root `α_n`) has `d = 1`, every
other node `d = 2`. At `n = 1` (type `B_1`, `so_3 ≅ sl_2`) the one root is short and `d = (1)`.

See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.1 and Table 1, pdf p. 36.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def typeBSymmetriser (n : ℕ) : (C n).Symmetriser where
  toFun i := if i.val + 1 = n then 1 else 2
  pos i := by split_ifs <;> norm_num
  symm i j := by
    simp only [C, Matrix.of_apply]
    split_ifs <;> push_cast <;> grind

/-- The value of `typeBSymmetriser n` at a node: `1` at the last (short) node, `2` elsewhere.

See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.1 and Table 1, pdf p. 36.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem typeBSymmetriser_apply (n : ℕ) (i : Fin n) :
    typeBSymmetriser n i = if i.val + 1 = n then 1 else 2 :=
  rfl

/-- The symmetriser's defining identity, stated against `(CartanMatrix.B n)ᵀ`.

See more: Habiro, Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.1 and Table 1, pdf p. 36.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem typeBSymmetriser_symm_transpose_B (n : ℕ) (i j : Fin n) :
    (typeBSymmetriser n i : ℤ) * (B n).transpose i j =
      typeBSymmetriser n j * (B n).transpose j i := by
  rw [B_transpose]
  exact (typeBSymmetriser n).symm i j

end CartanMatrix
