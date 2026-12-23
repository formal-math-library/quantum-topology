/-
Isomorphisms of quasitriangular topological Hopf algebras over a power series ring.
-/
import Canon.Hadic.Completion

/-!
# Isomorphisms of quasitriangular topological Hopf algebras

A quasitriangular topological Hopf algebra over the power series ring `k⟦X⟧`, `h = X`, is an
algebra `A` with a coproduct `Δ : A → A ⊗̂ A` into the completed tensor square, a counit
`ε : A → k⟦X⟧` and a universal R-matrix `R` in `A ⊗̂ A`.  An isomorphism of two of them is an
isomorphism of algebras that carries the coproduct, the counit and the R-matrix of the one to those
of the other.

## Main definition

* `Published3.IsQuasitriangularIso k Δ ε R Δ' ε' R' φ`: the algebra isomorphism `φ` is an
  isomorphism of quasitriangular topological Hopf algebras.
-/

namespace Published3

open PowerSeries Hadic

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- The isomorphism `φ : A → B` of algebras over `k⟦X⟧` is an **isomorphism of quasitriangular
topological Hopf algebras**, from `A` with the coproduct `Δ`, the counit `ε` and the universal
R-matrix `R` to `B` with `Δ'`, `ε'` and `R'`: it satisfies `(φ ⊗̂ φ) (Δ x) = Δ' (φ x)` and
`ε' (φ x) = ε x` for all `x` in `A`, and `(φ ⊗̂ φ) R = R'`.  It then also respects the antipodes,
which the coproducts and counits determine.

Original citation: Kassel, Quantum Groups.
See more: standard notion (Habiro, Lê, Unified quantum invariants for integral homology spheres,
arXiv:1503.03549)
Convention: the laws of a quasitriangular Hopf algebra are not part of the predicate; if they hold on one side, they hold on the other. -/
structure IsQuasitriangularIso (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧)
    (R : completedTensor k A A) (Δ' : B →ₐ[k⟦X⟧] completedTensor k B B) (ε' : B →ₐ[k⟦X⟧] k⟦X⟧)
    (R' : completedTensor k B B) (φ : A ≃ₐ[k⟦X⟧] B) : Prop where
  /-- `φ` respects the coproducts. -/
  map_comul : ∀ x : A, completedTensorMap k φ.toAlgHom φ.toAlgHom (Δ x) = Δ' (φ x)
  /-- `φ` respects the counits. -/
  map_counit : ∀ x : A, ε' (φ x) = ε x
  /-- `φ` carries the R-matrix of `A` to that of `B`. -/
  map_rMatrix : completedTensorMap k φ.toAlgHom φ.toAlgHom R = R'

end Published3
