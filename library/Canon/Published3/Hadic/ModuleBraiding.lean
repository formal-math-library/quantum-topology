/-
The standard braided monoidal structure on topologically free modules.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.Hadic.ModuleCategory
import Canon.Hadic.Quasitriangular

/-!
# The braided monoidal category of a quasitriangular topological Hopf algebra

Let `A` be a topological bialgebra over the power series ring `k⟦X⟧`, `h = X`, with a universal
R-matrix `R` in `A ⊗̂ A`.  Its topologically free modules form a braided monoidal category: `A` acts
on a tensor product through the coproduct and on the unit `k⟦X⟧` through the counit, the constraints
are those of `k`-modules, and the braiding is the action of `R` followed by the exchange of the two
factors.

## Main definition

* `Published3.IsRMatrixBraiding hΔ R M B`: the braided monoidal structure given by `M` and `B` is
  this one.
-/

universe u v

namespace Published3

open CategoryTheory PowerSeries Hadic

/-- A braided monoidal structure on the category of topologically free modules over a topological
bialgebra `A` over `k⟦X⟧`, with coproduct `Δ` and counit `ε`, is **the standard one for the
universal R-matrix `R`** when

* `R` is a universal R-matrix in `A ⊗̂ A`: it is invertible, `R Δ(a) R⁻¹ = Δᵒᵖ(a)` for all `a`,
  `(Δ ⊗̂ id)(R) = R₁₃ R₂₃` and `(id ⊗̂ Δ)(R) = R₁₃ R₁₂`;
* the tensor product of `V[[h]]` and `W[[h]]` is `(V ⊗ W)[[h]]` with `A` acting through `Δ`, the
  unit is `k[[h]]` with `A` acting through `ε`, and the associativity and unit constraints are those
  of `k`-modules;
* the braiding `V ⊗ W → W ⊗ V` is the action of `R` followed by the exchange of the two factors.

For every universal R-matrix there is exactly one such structure.

See more: etingof-kazhdan-quantization-lie-bialgebras p.21
See more: habiro-le-unified-simple-lie p.15
See more: egno-tensor-categories p.216
Convention: the sources take Hopf algebras; the antipode has no part in the braided structure, so `A` is any topological bialgebra. -/
def IsRMatrixBraiding {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (hΔ : IsBialgebra k Δ ε)
    (R : completedTensor k A A) (M : MonoidalCategory (TopologicallyFreeModule k A))
    (B : BraidedCategory (TopologicallyFreeModule k A)) : Prop :=
  IsUniversalRMatrix k Δ R ∧
    M.toMonoidalCategoryStruct = TopologicallyFreeModule.monoidalStruct hΔ ∧
    ∀ V W : TopologicallyFreeModule k A,
      HEq (B.braiding V W).hom (TopologicallyFreeModule.braidHom Δ R V W)

end Published3
