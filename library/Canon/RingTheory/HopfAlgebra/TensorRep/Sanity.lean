import Canon.RingTheory.HopfAlgebra.TensorRep
import Canon.Hopf.Representation
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.SweedlerRep
import Canon.RingTheory.HopfAlgebra.Reconstruction
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for `HopfAlgebra.tensorRep`

* The same construction is in the library for bialgebras over a commutative semiring, as
  `Hopf.tensorRep` and as `Bialgebra.tensorRep`; the three agree.
* Formulas: if `Δ ξ = ∑ aᵢ ⊗ bᵢ` then `ξ (v ⊗ v') = ∑ aᵢ v ⊗ bᵢ v'`; a group-like element acts
  by `ξ v ⊗ ξ v'`, a primitive one by `ξ v ⊗ v' + v ⊗ ξ v'`; on the tensor square of the
  regular representation, `ξ` sends `1 ⊗ 1` to `Δ ξ`, so the coproduct can be read off.
* It is a representation: products act by composites, `1` by the identity, scalars by scalars.
* The counit, as a representation on `k`, is a unit for it on either side, and it is
  associative, in each case along the canonical isomorphism of the tensor products.
* Examples: for a group algebra it is the tensor product of representations of the group
  (Mathlib's `Representation.tprod`); for the field as a Hopf algebra over itself a scalar `c`
  acts by `c`, not by `c²`; for Sweedler's four-dimensional Hopf algebra, which is not
  cocommutative, `x` sends `1 ⊗ 1` to `x ⊗ g + 1 ⊗ x`, which is not `g ⊗ x + x ⊗ 1`.
-/

namespace HopfAlgebra

open scoped TensorProduct

section General

variable {k G V V' V'' : Type*} [Field k] [Ring G] [HopfAlgebra k G]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] [AddCommGroup V''] [Module k V'']
  (τ : G →ₐ[k] Module.End k V) (τ' : G →ₐ[k] Module.End k V') (τ'' : G →ₐ[k] Module.End k V'')

/-! ### The copies of the construction in the library -/

/-- The tensor product of representations of a Hopf algebra over a field is the case of
`Hopf.tensorRep`, which is defined for bialgebras over a commutative semiring. -/
theorem tensorRep_eq_hopf_tensorRep : tensorRep τ τ' = Hopf.tensorRep τ τ' :=
  rfl

/-- It is also the case of `Bialgebra.tensorRep`. -/
theorem tensorRep_eq_bialgebra_tensorRep : tensorRep τ τ' = Bialgebra.tensorRep τ τ' :=
  rfl

/-! ### Formulas -/

/-- If `Δ ξ = ∑ aᵢ ⊗ bᵢ`, then `ξ` sends `v ⊗ v'` to `∑ aᵢ v ⊗ bᵢ v'`. -/
theorem tensorRep_apply_tmul {ι : Type*} (s : Finset ι) (a b : ι → G) {ξ : G}
    (h : Coalgebra.comul (R := k) ξ = ∑ i ∈ s, a i ⊗ₜ[k] b i) (v : V) (v' : V') :
    tensorRep τ τ' ξ (v ⊗ₜ v') = ∑ i ∈ s, τ (a i) v ⊗ₜ[k] τ' (b i) v' := by
  change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map τ τ' (Coalgebra.comul ξ)) (v ⊗ₜ v') = _
  rw [h, map_sum, map_sum, LinearMap.sum_apply]
  rfl

/-- A group-like element `ξ` (one with `Δ ξ = ξ ⊗ ξ`) sends `v ⊗ v'` to `ξ v ⊗ ξ v'`. -/
theorem tensorRep_of_isGroupLikeElem {ξ : G} (hξ : IsGroupLikeElem k ξ) (v : V) (v' : V') :
    tensorRep τ τ' ξ (v ⊗ₜ v') = τ ξ v ⊗ₜ[k] τ' ξ v' := by
  have h := tensorRep_apply_tmul τ τ' {()} (fun _ => ξ) (fun _ => ξ)
    (by rw [Finset.sum_singleton]; exact hξ.comul_eq_tmul_self) v v'
  rwa [Finset.sum_singleton] at h

/-- A primitive element `ξ` (one with `Δ ξ = ξ ⊗ 1 + 1 ⊗ ξ`) acts by the Leibniz rule: it sends
`v ⊗ v'` to `ξ v ⊗ v' + v ⊗ ξ v'`. -/
theorem tensorRep_of_primitive {ξ : G}
    (hξ : Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ξ) (v : V) (v' : V') :
    tensorRep τ τ' ξ (v ⊗ₜ v') = τ ξ v ⊗ₜ[k] v' + v ⊗ₜ[k] τ' ξ v' := by
  have h := tensorRep_apply_tmul τ τ' Finset.univ (fun i : Bool => cond i ξ 1)
    (fun i : Bool => cond i 1 ξ) (by simpa using hξ) v v'
  simpa using h

/-- The regular representation of `G` on itself is by left multiplication. In its tensor square
`ξ` sends `1 ⊗ 1` to `Δ ξ`: the tensor product of representations determines the coproduct. -/
theorem tensorRep_lmul_one_tmul_one (ξ : G) :
    tensorRep (Algebra.lmul k G) (Algebra.lmul k G) ξ (1 ⊗ₜ 1) = Coalgebra.comul (R := k) ξ := by
  have key : ∀ t : G ⊗[k] G, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (Algebra.lmul k G) (Algebra.lmul k G) t) (1 ⊗ₜ 1) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Module.endTensorEndAlgHom_apply]
    | add s t hs ht => rw [map_add, map_add, LinearMap.add_apply, hs, ht]
  exact key _

/-! ### It is a representation -/

/-- A product acts by the composite of the actions. -/
theorem tensorRep_mul (ξ η : G) (x : V ⊗[k] V') :
    tensorRep τ τ' (ξ * η) x = tensorRep τ τ' ξ (tensorRep τ τ' η x) := by
  rw [map_mul]
  rfl

/-- The unit acts by the identity. -/
theorem tensorRep_one (x : V ⊗[k] V') : tensorRep τ τ' 1 x = x := by
  rw [map_one]
  rfl

/-- A scalar acts by scalar multiplication. -/
theorem tensorRep_algebraMap (c : k) (x : V ⊗[k] V') :
    tensorRep τ τ' (algebraMap k G c) x = c • x := by
  rw [AlgHom.commutes]
  rfl

/-! ### The unit and associativity -/

/-- The counit `ε`, as a representation of `G` on `k`, is a left unit: under `k ⊗ V ≅ V` the
action of `ξ` in `ε ⊠ τ` is `τ ξ`. -/
theorem lid_tensorRep_counit (ξ : G) (x : k ⊗[k] V) :
    TensorProduct.lid k V
        (tensorRep ((Algebra.lmul k k).comp (Bialgebra.counitAlgHom k G)) τ ξ x) =
      τ ξ (TensorProduct.lid k V x) :=
  LinearMap.congr_fun (Hopf.isRepHom_lid τ ξ) x

/-- The counit is a right unit: under `V ⊗ k ≅ V` the action of `ξ` in `τ ⊠ ε` is `τ ξ`. -/
theorem rid_tensorRep_counit (ξ : G) (x : V ⊗[k] k) :
    TensorProduct.rid k V
        (tensorRep τ ((Algebra.lmul k k).comp (Bialgebra.counitAlgHom k G)) ξ x) =
      τ ξ (TensorProduct.rid k V x) :=
  LinearMap.congr_fun (Hopf.isRepHom_rid τ ξ) x

/-- Associativity: under `(V ⊗ V') ⊗ V'' ≅ V ⊗ (V' ⊗ V'')` the representation `(τ ⊠ τ') ⊠ τ''`
is `τ ⊠ (τ' ⊠ τ'')`. -/
theorem assoc_tensorRep (ξ : G) (x : (V ⊗[k] V') ⊗[k] V'') :
    TensorProduct.assoc k V V' V'' (tensorRep (tensorRep τ τ') τ'' ξ x) =
      tensorRep τ (tensorRep τ' τ'') ξ (TensorProduct.assoc k V V' V'' x) :=
  LinearMap.congr_fun (Hopf.isRepHom_assoc τ τ' τ'' ξ) x

end General

/-! ### Group algebras -/

section GroupAlgebra

variable {k Γ V V' : Type*} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V']

/-- For the group algebra of a group `Γ`, whose representations are those of `Γ`, the tensor
product is the tensor product of representations of `Γ`. -/
theorem tensorRep_asAlgebraHom (ρ : Representation k Γ V) (ρ' : Representation k Γ V') :
    tensorRep ρ.asAlgebraHom ρ'.asAlgebraHom = (ρ.tprod ρ').asAlgebraHom :=
  Hopf.tensorRep_asAlgebraHom ρ ρ'

/-- In the group algebra an element `γ` of the group acts by `γ v ⊗ γ v'`. -/
theorem tensorRep_of (ρ : Representation k Γ V) (ρ' : Representation k Γ V') (γ : Γ) (v : V)
    (v' : V') :
    tensorRep ρ.asAlgebraHom ρ'.asAlgebraHom (MonoidAlgebra.of k Γ γ) (v ⊗ₜ v') =
      ρ γ v ⊗ₜ[k] ρ' γ v' := by
  rw [tensorRep_of_isGroupLikeElem _ _ (MonoidAlgebra.isGroupLikeElem_of γ),
    Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]

/-- In the group algebra a sum `γ + δ` of two elements of the group acts by
`γ v ⊗ γ v' + δ v ⊗ δ v'`: the two factors are not acted on independently. -/
theorem tensorRep_of_add_of (ρ : Representation k Γ V) (ρ' : Representation k Γ V') (γ δ : Γ)
    (v : V) (v' : V') :
    tensorRep ρ.asAlgebraHom ρ'.asAlgebraHom (MonoidAlgebra.of k Γ γ + MonoidAlgebra.of k Γ δ)
        (v ⊗ₜ v') =
      ρ γ v ⊗ₜ[k] ρ' γ v' + ρ δ v ⊗ₜ[k] ρ' δ v' := by
  rw [map_add, LinearMap.add_apply, tensorRep_of, tensorRep_of]

end GroupAlgebra

/-! ### The field as a Hopf algebra over itself -/

section Field

/-- The field `ℚ` is a Hopf algebra over itself, and acts on itself by multiplication. In the
tensor square of this representation the scalar `2` multiplies `1 ⊗ 1` by `2`. -/
theorem tensorRep_rat_two :
    tensorRep (Algebra.lmul ℚ ℚ) (Algebra.lmul ℚ ℚ) 2 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
      (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  have h := tensorRep_algebraMap (Algebra.lmul ℚ ℚ) (Algebra.lmul ℚ ℚ) (2 : ℚ)
    ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  exact h

/-- An element does not act by its two actions on the factors at once: the scalar `2` does not
send `1 ⊗ 1` to `2 ⊗ 2`, which is four times `1 ⊗ 1`. -/
theorem tensorRep_rat_two_ne :
    tensorRep (Algebra.lmul ℚ ℚ) (Algebra.lmul ℚ ℚ) 2 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ≠
      Algebra.lmul ℚ ℚ 2 1 ⊗ₜ[ℚ] Algebra.lmul ℚ ℚ 2 1 := by
  rw [tensorRep_rat_two]
  intro h
  have h' := congrArg (TensorProduct.lid ℚ ℚ) h
  norm_num at h'

end Field

/-! ### Sweedler's Hopf algebra -/

section Sweedler

open Hopf Hopf.Sweedler

/-- In Sweedler's four-dimensional Hopf algebra, generated by a group-like `g` and an element
`x` with `Δ x = x ⊗ g + 1 ⊗ x`, the element `g` sends `1 ⊗ 1`, in the tensor square of the
regular representation, to `g ⊗ g`. -/
theorem tensorRep_sweedler_g :
    tensorRep (Algebra.lmul ℚ (Sweedler ℚ)) (Algebra.lmul ℚ (Sweedler ℚ)) g
        ((1 : Sweedler ℚ) ⊗ₜ[ℚ] (1 : Sweedler ℚ)) =
      (g : Sweedler ℚ) ⊗ₜ[ℚ] (g : Sweedler ℚ) := by
  rw [tensorRep_lmul_one_tmul_one, comul_g]

/-- And `x` sends `1 ⊗ 1` to `x ⊗ g + 1 ⊗ x`. -/
theorem tensorRep_sweedler_x :
    tensorRep (Algebra.lmul ℚ (Sweedler ℚ)) (Algebra.lmul ℚ (Sweedler ℚ)) x
        ((1 : Sweedler ℚ) ⊗ₜ[ℚ] (1 : Sweedler ℚ)) =
      (x : Sweedler ℚ) ⊗ₜ[ℚ] (g : Sweedler ℚ) + (1 : Sweedler ℚ) ⊗ₜ[ℚ] (x : Sweedler ℚ) := by
  rw [tensorRep_lmul_one_tmul_one, comul_x]

/-- The order of the two factors matters: `x` does not send `1 ⊗ 1` to `g ⊗ x + x ⊗ 1`, the
image of `x ⊗ g + 1 ⊗ x` under the exchange of the factors. -/
theorem tensorRep_sweedler_x_ne :
    tensorRep (Algebra.lmul ℚ (Sweedler ℚ)) (Algebra.lmul ℚ (Sweedler ℚ)) x
        ((1 : Sweedler ℚ) ⊗ₜ[ℚ] (1 : Sweedler ℚ)) ≠
      (g : Sweedler ℚ) ⊗ₜ[ℚ] (x : Sweedler ℚ) + (x : Sweedler ℚ) ⊗ₜ[ℚ] (1 : Sweedler ℚ) := by
  rw [tensorRep_sweedler_x]
  intro h
  have h' := congrArg (tensorCoeff coeffXLin coeffGLin) h
  simp at h'

/-- Let Sweedler's algebra act on the plane `ℚ²` by `g ↦ diag(1, -1)` and `x ↦ E₀₁` (the matrix
with a single entry `1`, in the upper right corner), and on `ℚ` by the character `g ↦ -1`,
`x ↦ 0`. In the tensor product of the first with the second, `x` sends `e₁ ⊗ 1` to
`-(e₀ ⊗ 1)`: the sign is the action of the factor `g` in `Δ x = x ⊗ g + 1 ⊗ x`. -/
theorem tensorRep_sweedler_rep_signChar :
    tensorRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ))
        ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ)) x
        ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
      -((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  have h := tensorRep_apply_tmul (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ))
    ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ)) Finset.univ
    (fun i : Bool => cond i x 1) (fun i : Bool => cond i g x) (ξ := x) (by simp)
    (Pi.single 1 1) 1
  rw [h]
  have hx : rep (x : Sweedler ℚ) (Pi.single 1 1 : Fin 2 → ℚ) = Pi.single 0 1 := by
    rw [rep_apply, repMatrix_x]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [hx, TensorProduct.tmul_neg]

end Sweedler

end HopfAlgebra
