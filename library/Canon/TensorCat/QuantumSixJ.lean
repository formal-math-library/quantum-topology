/-
The 6j-symbols of a semisimple monoidal category as numbers: the entries of the matrix that
relates the two bases of the morphisms from a simple object to a triple tensor product.
-/
import Canon.TensorCat.SixJSymbol
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Quantum 6j-symbols

Let `C` be a semisimple monoidal category over a field `k`, with a simple object `V_i` chosen in
each isomorphism class `i`, and let a basis be chosen in each multiplicity space
`H^c_{a,b} = Hom(V_c, V_a ⊗ V_b)`.  The morphisms from `V_l` to `V_i ⊗ V_j ⊗ V_k` then have two
bases: the composites `V_l ⟶ V_n ⊗ V_k ⟶ (V_i ⊗ V_j) ⊗ V_k` of basis vectors, and the composites
`V_l ⟶ V_i ⊗ V_m ⟶ V_i ⊗ (V_j ⊗ V_k)` of basis vectors.  The associativity isomorphism carries
the first family to a family of morphisms into `V_i ⊗ (V_j ⊗ V_k)`, and the 6j-symbols are the
entries of the matrix that expresses it in the second basis.  For the categories of
representations of a quantum group at a root of unity these are the quantum 6j-symbols.

## Main definition

* `TensorCat.quantumSixJ k C β i j k l n m A B C D`: the 6j-symbol with labels `i`, `j`, `k`, `l`,
  `m`, `n` and basis vectors `A`, `B`, `C`, `D`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory TensorProduct

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq (SimpleClass C)]

/-- The quantum 6j-symbol of a semisimple monoidal category `C` over `k` with labels `i₁`, `i₂`,
`i₃`, `i₄`, `m`, `n` (isomorphism classes of simple objects, with `V_i` the simple object chosen
in the class `i`) and basis vectors `A` of `H^{i₄}_{n,i₃}`, `B` of `H^n_{i₁,i₂}`, `C` of
`H^{i₄}_{i₁,m}`, `D` of `H^m_{i₂,i₃}`, where `H^c_{a,b} = Hom(V_c, V_a ⊗ V_b)` is the
multiplicity space of `V_c` in `V_a ⊗ V_b` and `β` is a choice of a basis of each of these
spaces.  The composites `V_{i₄} ⟶ V_n ⊗ V_{i₃} ⟶ (V_{i₁} ⊗ V_{i₂}) ⊗ V_{i₃}` of basis vectors,
labelled by the triples `(n, A, B)`, and the composites
`V_{i₄} ⟶ V_{i₁} ⊗ V_m ⟶ V_{i₁} ⊗ (V_{i₂} ⊗ V_{i₃})`, labelled by the triples `(m, C, D)`, are
two bases of the morphisms from `V_{i₄}` to the triple product, compared through the
associativity isomorphism; the symbol is the entry of the matrix relating them: the coefficient
of the vector `(m, C, D)` when the vector `(n, A, B)`, followed by the associativity isomorphism
`(V_{i₁} ⊗ V_{i₂}) ⊗ V_{i₃} ⟶ V_{i₁} ⊗ (V_{i₂} ⊗ V_{i₃})`, is expanded in the second basis.

See more: ohtsuki-problems-invariants p.135
See more: ohtsuki-problems-invariants p.134
See more: ohtsuki-problems-invariants p.134
Convention: defined for any `k`-linear monoidal category and bases `β` (the source's normalisation is a condition on `β`); `V_i` is the representative `i.out` of the class `i`; the matrix expresses the first basis, after the associator, in the second; the value is `0` if the second family is no basis. -/
noncomputable def quantumSixJ
    {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
    (β : ∀ a b c : SimpleClass C, Module.Basis (ι a b c) k (fusionSpace k C a b c))
    (i₁ i₂ i₃ i₄ n m : SimpleClass C) (A : ι n i₃ i₄) (B : ι i₁ i₂ n) (C' : ι i₁ m i₄)
    (D : ι i₂ i₃ m) : k :=
  ((β i₁ m i₄).tensorProduct (β i₂ i₃ m)).repr
    (sixJSymbol k C i₁ i₂ i₃ i₄ n m (β i₁ i₂ n B ⊗ₜ[k] β n i₃ i₄ A)) (C', D)

end TensorCat
