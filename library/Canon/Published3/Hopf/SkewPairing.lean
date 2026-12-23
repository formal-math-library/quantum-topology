/-
Skew pairings of two bialgebras, and the representations of the first that they make of the
comodules over the second.
-/
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Skew pairings of bialgebras

A skew pairing of two bialgebras `A` and `B` is a bilinear form `σ` on `A × B` that turns the
product of either bialgebra into the coproduct of the other one, the order of the factors being
kept on one side and reversed on the other, and the units into the counits.  It makes every
comodule over `B` a module over `A`.

## Main definitions

* `Published3.IsSkewPairing σ`: the bilinear form `σ` is a skew pairing.
* `Published3.IsSkewPairing.comoduleRep hσ P`: the representation of `A` on a right comodule
  over `B`.
-/

open TensorProduct Coalgebra

namespace Published3

variable {k A B M : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B]
  [Bialgebra k B] [AddCommMonoid M] [Module k M]

/-- A bilinear form `σ` on a pair of bialgebras `A` and `B` is a **skew pairing** when

* `σ (a a') b = ∑ σ a b₁ * σ a' b₂` and `σ a (b b') = ∑ σ a₁ b' * σ a₂ b`,
* `σ 1 b = ε b` and `σ a 1 = ε a`,

for all `a`, `a'` in `A` and `b`, `b'` in `B`, where `Δ b = ∑ b₁ ⊗ b₂` and `Δ a = ∑ a₁ ⊗ a₂`.
For `A = B` it is a skew pairing of a bialgebra with itself; a universal `r`-form of a
coquasitriangular bialgebra is one.

Original citation: Klimyk, Schmüdgen, Quantum Groups and Their Representations.
See more: standard notion (Beattie, Bulacu, Braided Hopf algebras obtained from coquasitriangular Hopf
algebras, arXiv:math/0702337, Definition 2.1; Remarks 2.2(i): skew-paired bialgebras)
Convention: over a commutative semiring; the order of the factors is kept for a product in `A` and reversed for a product in `B`, so that `σ` is a pairing of `A` with `B` with the opposite product. -/
structure IsSkewPairing (σ : A →ₗ[k] B →ₗ[k] k) : Prop where
  /-- A product in the first bialgebra pairs with the coproduct of the second. -/
  mul_left : ∀ a a' b,
    σ (a * a') b = LinearMap.mul' k k (TensorProduct.map (σ a) (σ a') (comul b))
  /-- A product in the second bialgebra pairs with the coproduct of the first, the factors being
  exchanged. -/
  mul_right : ∀ a b b',
    σ a (b * b') = LinearMap.mul' k k (TensorProduct.map (σ.flip b') (σ.flip b) (comul a))
  /-- The unit of the first bialgebra pairs as the counit of the second. -/
  one_left : ∀ b, σ 1 b = counit b
  /-- The unit of the second bialgebra pairs as the counit of the first. -/
  one_right : ∀ a, σ a 1 = counit a

/-- The map `m ↦ ∑ σ a m₁ • m₀` on a right comodule, for a product `a = x y`, is the composite of
those for `y` and then `x`. -/
private theorem IsSkewPairing.rid_coact_mul {σ : A →ₗ[k] B →ₗ[k] k} (hσ : IsSkewPairing σ)
    (P : RightComodule k B M) (x y : A) (m : M) :
    TensorProduct.rid k M ((σ (x * y)).lTensor M (P.coact m)) =
      TensorProduct.rid k M ((σ x).lTensor M
        (P.coact (TensorProduct.rid k M ((σ y).lTensor M (P.coact m))))) := by
  have key : ∀ t : M ⊗[k] B,
      TensorProduct.rid k M ((LinearMap.mul' k k ∘ₗ TensorProduct.map (σ x) (σ y)).lTensor M
          (TensorProduct.assoc k M B B (P.coact.rTensor B t))) =
        TensorProduct.rid k M ((σ x).lTensor M
          (P.coact (TensorProduct.rid k M ((σ y).lTensor M t)))) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul n b =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, rid_tmul, map_smul]
      induction P.coact n using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero, smul_zero]
      | add t s ht hs => simp only [add_tmul, map_add, ht, hs, smul_add]
      | tmul n' c =>
        simp only [assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply, map_tmul,
          LinearMap.mul'_apply, rid_tmul, smul_smul, mul_comm]
  have h : σ (x * y) = (LinearMap.mul' k k ∘ₗ TensorProduct.map (σ x) (σ y)) ∘ₗ comul :=
    LinearMap.ext (hσ.mul_left x y)
  rw [← key, h, LinearMap.lTensor_comp, LinearMap.comp_apply]
  exact congrArg _ (congrArg _ (LinearMap.congr_fun P.coassoc m).symm)

/-- The **representation of `A` on a right comodule `M` over `B`** given by a skew pairing `σ` of
the bialgebras `A` and `B`: if the coaction sends `m` to `∑ m₀ ⊗ m₁`, then `a` acts on `M` by
`m ↦ ∑ σ a m₁ • m₀`.  If `M` has a basis `e` with `e j ↦ ∑ i, e i ⊗ u i j` under the coaction,
then the matrix of the action of `a` has the entries `σ a (u i j)`.

Original citation: Klimyk, Schmüdgen, Quantum Groups and Their Representations.
See more: standard notion (Beattie and Bulacu, Braided Hopf algebras obtained from coquasitriangular Hopf
algebras, arXiv:math/0702337, Definition 2.1, Remarks 2.2; Isaev, Lectures on quantum groups and
Yang-Baxter equations, arXiv:2206.08902, Section 3.2.2: the representation by L-functionals)
Convention: for a skew pairing of any two bialgebras and any right comodule; a standard treatment takes the universal r-form of a coquasitriangular bialgebra. -/
noncomputable def IsSkewPairing.comoduleRep {σ : A →ₗ[k] B →ₗ[k] k} (hσ : IsSkewPairing σ)
    (P : RightComodule k B M) : A →ₐ[k] Module.End k M :=
  AlgHom.ofLinearMap
    { toFun := fun a => TensorProduct.rid k M ∘ₗ (σ a).lTensor M ∘ₗ P.coact
      map_add' := fun a a' => by
        rw [map_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := fun c a => by
        rw [map_smul, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul,
          RingHom.id_apply] }
    (by
      have h : σ 1 = counit (R := k) (A := B) := LinearMap.ext hσ.one_left
      change TensorProduct.rid k M ∘ₗ (σ 1).lTensor M ∘ₗ P.coact = LinearMap.id
      rw [h, P.coact_counit])
    fun a a' => LinearMap.ext fun m => hσ.rid_coact_mul P a a' m

end Published3
