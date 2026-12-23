/-
Bimodules over two p-DG algebras.
-/
import Canon.Algebra.PDG.Module

/-!
# p-DG bimodules

A p-DG bimodule over `A` and `B` is a p-DG module over `A` on which `B` also acts, from the right.
The differential obeys the Leibniz rule for both actions.

## Main definitions

* `Published3.PDG.Bimodule A B`: the p-DG `(A, B)`-bimodules.
-/

open MulOpposite

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

/-- A **p-DG `(A, B)`-bimodule** `X`: a graded `(A, B)`-bimodule with a `k`-linear endomorphism `∂`
of degree `δ` such that `∂ (a x) = ∂ a x + a ∂ x`, `∂ (x b) = ∂ x b + x ∂ b` and `∂ᵖ = 0`.

See more: khovanov-qi-approach-categorification-some p.21
Convention: the right action of `B` is written as a left action of the opposite ring; with the left action of `A` it is the source's action of `A ⊗ Bᵒᵖ`. -/
structure Bimodule (A B : PDG.Alg k p δ) extends PDG.Mod A where
  [isRightModule : Module B.carrierᵐᵒᵖ carrier]
  [isScalarTowerRight : IsScalarTower k B.carrierᵐᵒᵖ carrier]
  [smulCommClass : SMulCommClass A.carrier B.carrierᵐᵒᵖ carrier]
  /-- Degrees add under the right action. -/
  op_smul_mem : ∀ ⦃i j : ℤ⦄ ⦃x : carrier⦄ ⦃b : B.carrier⦄,
    x ∈ grading i → b ∈ B.grading j → op b • x ∈ grading (i + j)
  /-- The Leibniz rule for the right action. -/
  leibniz_op : ∀ (x : carrier) (b : B.carrier), d (op b • x) = op b • d x + op (B.d b) • x

namespace Bimodule

variable {A B : PDG.Alg k p δ} (X : Bimodule A B)

instance : Module B.carrierᵐᵒᵖ X.carrier :=
  X.isRightModule

instance : IsScalarTower k B.carrierᵐᵒᵖ X.carrier :=
  X.isScalarTowerRight

instance : SMulCommClass A.carrier B.carrierᵐᵒᵖ X.carrier :=
  X.smulCommClass

end Bimodule

end Published3.PDG
