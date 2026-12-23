import Canon.Other.Proofs.HopfAlgebra.Comodule.Degree
import Canon.Other.Proofs.QuantumGroup.CoordinateSL

/-!
# Comodules of the quantum SL(n)

The category `C_q` of finite-dimensional comodules over `O_q(SL(n))`, which at `q = 1` is the
category of rational representations of `SL(n)`, and its grading by the characters of the centre
`ℤ/n`, read off from the central homomorphism to the group algebra of `ℤ/n`.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Canon

universe u

variable {k : Type u} [Field k]

/-- The category `C_q` of finite-dimensional right comodules over `O_q(SL(n))`, an abelian
`k`-linear monoidal category.


-/
abbrev QuantumSLComodule (n : ℕ) (q : kˣ) : Type (u + 1) :=
  FDComodule k (CoordinateSL n q)

namespace CoordinateSL

variable (n : ℕ) [NeZero n] (q : kˣ)

/-- The homomorphism to the group algebra of `ℤ/n` as a map of bialgebras. -/
def centralBialgHom : CoordinateSL n q →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod n)) :=
  BialgHom.ofAlgHom (centralCharacter n q)
    (algHom_ext fun i j => by
      change Coalgebra.counit (R := k) (centralCharacter n q (gen n q i j)) =
        counit n q (gen n q i j)
      rw [centralCharacter_gen, counit_gen]
      split_ifs <;> simp)
    (algHom_ext fun i j => by
      change Algebra.TensorProduct.map (centralCharacter n q) (centralCharacter n q)
          (comul n q (gen n q i j)) =
        Coalgebra.comul (R := k) (centralCharacter n q (gen n q i j))
      simp only [comul_gen, map_sum, Algebra.TensorProduct.map_tmul, centralCharacter_gen,
        TensorProduct.ite_tmul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      split_ifs <;> simp)

theorem isCentralHom_centralBialgHom : FDComodule.IsCentralHom (centralBialgHom n q) :=
  centralCharacter_central n q

/-- The grading of `C_q` by the characters of the centre `ℤ/n` of `SL(n)`.


-/
def centralGrading :
    DegreeDecomposition (QuantumSLComodule n q) (Multiplicative (ZMod n)) :=
  FDComodule.degreeDecomposition (isCentralHom_centralBialgHom n q)

end CoordinateSL

end Canon
