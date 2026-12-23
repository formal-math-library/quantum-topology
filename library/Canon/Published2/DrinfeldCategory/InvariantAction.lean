/-
Invertible invariant series acting on topologically free modules of a Lie algebra.
-/
import Canon.DrinfeldCategory.Braiding
import Mathlib.CategoryTheory.Iso

/-!
# Invariant series acting on topologically free modules

Let `g` be a Lie algebra over `k`.  The tensor power `U(g)^{⊗ n}` acts on a tensor product of `n`
modules, one factor on each of them, while `g` acts on it through the diagonal.  An invertible
series in `ℏ` whose coefficients are invariant elements of `U(g)^{⊗ n}` therefore acts on the
tensor product by an automorphism of `g`-modules.  The constraints of Drinfeld's categories are
built from such automorphisms and from the flip of two factors.

## Main definitions

* `Published2.DrinfeldCategory.invariantIso`: the automorphism given by an invertible invariant
  series in `U(g)^{⊗ n}[[ℏ]]`.
* `Published2.DrinfeldCategory.pairIso`: the automorphism of `V ⊗ W` given by an invertible
  invariant series in `U(g)^{⊗ 2}[[ℏ]]`.
* `Published2.DrinfeldCategory.twistIso`: the comparison map of tensor products that belongs to
  an invariant twist.
* `Published2.DrinfeldCategory.flipIso`: the flip `V ⊗ W ≅ W ⊗ V`.
-/

universe u

open CategoryTheory TopologicallyFreeLieModule
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.DrinfeldCategory

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

section Invariant

variable {n : ℕ} (X : TopologicallyFreeLieModule k g)
  (a : (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →ₐ[k] PowerSeries (Module.End k X.V))

private theorem isEquivariant_extend
    (ha : ∀ x : g, a (UniversalEnvelopingAlgebra.diag k g n x) = X.ρ x)
    {Ψ : PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)}
    (hΨ : ∀ i, PowerSeries.coeff i Ψ ∈ UniversalEnvelopingAlgebra.invariants k g n) :
    IsEquivariant X X (FormalHom.ofSeries (PowerSeries.extend a.toRingHom Ψ)) := fun x => by
  have h : Commute (PowerSeries.extend a.toRingHom Ψ) (X.ρ x) := by
    rw [← ha]
    refine PowerSeries.extend_commute a.toRingHom fun i => ?_
    have hi := hΨ i
    rw [UniversalEnvelopingAlgebra.invariants, Subalgebra.mem_centralizer_iff] at hi
    exact hi _ ⟨x, rfl⟩
  rw [← FormalHom.ofSeries_mul, ← FormalHom.ofSeries_mul, h.eq]

/-- The automorphism of the module `X` by which an invertible series `Ψ` in `U(g)^{⊗ n}[[ℏ]]`
with `g`-invariant coefficients acts.  Here `a` is an action of `U(g)^{⊗ n}` on the topologically
free module of `X`, that is, `n` actions of `g` that commute with each other, and `g` acts on `X`
diagonally, by the sum of these `n` actions.  The main case is a tensor product of `n` modules, on
which the factor number `i` of `U(g)^{⊗ n}` acts through the module number `i`.  The inverse of the
automorphism is the action of `Ψ⁻¹`.

See more: egno-tensor-categories p.128
Convention: the source lets the associator `Φ`, `n = 3`, act on `U ⊗ V ⊗ W`; here any number `n` of factors is allowed, the algebra is `U(g)[[ℏ]]` with its usual coproduct, for which (5.21) says that the coefficients of `Φ` are invariant, and the modules are topologically free. -/
noncomputable def invariantIso
    (ha : ∀ x : g, a (UniversalEnvelopingAlgebra.diag k g n x) = X.ρ x)
    (Ψ : (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ)
    (hΨ : ∀ i, PowerSeries.coeff i
      (Ψ : PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) ∈
        UniversalEnvelopingAlgebra.invariants k g n) : X ≅ X where
  hom := ⟨FormalHom.ofSeries (PowerSeries.extend a.toRingHom Ψ), isEquivariant_extend X a ha hΨ⟩
  inv := ⟨FormalHom.ofSeries (PowerSeries.extend a.toRingHom (Ψ⁻¹ : (PowerSeries _)ˣ)), fun x =>
    FormalHom.comp_eq_comp_of_inverse (isEquivariant_extend X a ha hΨ x)
      (by rw [← FormalHom.ofSeries_mul, ← map_mul, Units.inv_mul, map_one, FormalHom.ofSeries_one])
      (by rw [← FormalHom.ofSeries_mul, ← map_mul, Units.mul_inv, map_one, FormalHom.ofSeries_one])⟩
  hom_inv_id := Subtype.ext <| by
    change FormalHom.comp (FormalHom.ofSeries _) (FormalHom.ofSeries _) = _
    rw [← FormalHom.ofSeries_mul, ← map_mul, Units.inv_mul, map_one, FormalHom.ofSeries_one]
    rfl
  inv_hom_id := Subtype.ext <| by
    change FormalHom.comp (FormalHom.ofSeries _) (FormalHom.ofSeries _) = _
    rw [← FormalHom.ofSeries_mul, ← map_mul, Units.mul_inv, map_one, FormalHom.ofSeries_one]
    rfl

end Invariant

section Pair

variable (X Y : TopologicallyFreeLieModule k g)

private theorem isEquivariant_comm : IsEquivariant (tensorObj X Y) (tensorObj Y X)
    (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap) := fun x => by
  rw [tensorObj_ρ_apply, tensorObj_ρ_apply]
  exact FormalHom.comm_intertwines (X.ρ x) (Y.ρ x)

private theorem const_comm_comp_const_comm :
    FormalHom.comp (FormalHom.const (TensorProduct.comm k Y.V X.V).toLinearMap)
      (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap) =
        FormalHom.const LinearMap.id := by
  rw [FormalHom.const_comp_const]
  congr 1
  ext v w
  rfl

/-- The flip `X ⊗ Y ≅ Y ⊗ X` of two topologically free modules of the Lie algebra `g`, which
exchanges the two tensor factors, `v ⊗ w ↦ w ⊗ v`, and is constant in `ℏ`.

See more: etingof-kazhdan-quantization-lie-bialgebras p.6 -/
noncomputable def flipIso : tensorObj X Y ≅ tensorObj Y X where
  hom := ⟨FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap, isEquivariant_comm X Y⟩
  inv := ⟨FormalHom.const (TensorProduct.comm k Y.V X.V).toLinearMap, isEquivariant_comm Y X⟩
  hom_inv_id := Subtype.ext (const_comm_comp_const_comm X Y)
  inv_hom_id := Subtype.ext (const_comm_comp_const_comm Y X)

/-- The automorphism of the tensor product `X ⊗ Y` of two topologically free modules by which an
invertible series `Ψ` in `U(g)^{⊗ 2}[[ℏ]]` with `g`-invariant coefficients acts, the first factor
acting on `X` and the second on `Y`.  For `Ψ = exp(ℏ t / 2)`, with an invariant tensor `t` in
`g ⊗ g`, it is the braiding of Drinfeld's category before the flip.

See more: egno-tensor-categories p.285
Convention: the source's case is `Ψ = exp(ℏ t / 2)`. -/
noncomputable def pairIso
    (Ψ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hΨ : ∀ i, PowerSeries.coeff i
      (Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
        UniversalEnvelopingAlgebra.invariants k g 2) : tensorObj X Y ≅ tensorObj X Y :=
  invariantIso (tensorObj X Y) (act₂ X Y) (fun x => (LieHom.congr_fun (tensorObj_ρ X Y) x).symm)
    Ψ hΨ

/-- The comparison map of tensor products that belongs to an invariant twist `F` in
`U(g)^{⊗ 2}[[ℏ]]`: the automorphism of the module `X ⊗ Y` by which `F⁻¹` acts.  Twisting by `F`
replaces the coproduct `Δ` by `F Δ F⁻¹`, which is `Δ` again as `F` is invariant, and an associator
`Φ` by `F₂₃ (id ⊗ Δ)(F) Φ (Δ ⊗ id)(F)⁻¹ F₁₂⁻¹`.  With these maps from `X ⊗ Y` to `X ⊗ Y` the
identity is a monoidal functor from the category with the associativity constraint of `Φ` to the
one with that of the twisted associator.

See more: egno-tensor-categories p.132 ; egno-tensor-categories p.128
Convention: the source's twist is `J = F⁻¹`, with the coproduct `J⁻¹ Δ J`, and `J` acts; any invertible invariant series `F` is allowed, without the conditions on the counit that make it a twist. -/
noncomputable def twistIso
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hF : ∀ i, PowerSeries.coeff i
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
        UniversalEnvelopingAlgebra.invariants k g 2) : tensorObj X Y ≅ tensorObj X Y :=
  (pairIso X Y F hF).symm

end Pair

end Published2.DrinfeldCategory
