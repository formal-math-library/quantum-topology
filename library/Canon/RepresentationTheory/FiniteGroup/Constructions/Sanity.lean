import Canon.RepresentationTheory.FiniteGroup.Constructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open scoped TensorProduct

namespace Representation.ConstructionsSanity

open Representation

/-- The first standard basis vector of `ℚ²`. -/
def u₁ : Fin 2 → ℚ := ![1, 0]

/-- The second standard basis vector of `ℚ²`. -/
def u₂ : Fin 2 → ℚ := ![0, 1]

/-- `ℚˣ` acting on `ℚ²` by scalar multiplication. -/
abbrev scalar2 : Representation ℚ ℚˣ (Fin 2 → ℚ) := ofDistribMulAction ℚ ℚˣ (Fin 2 → ℚ)

/-- `GL₂(ℚ)` acting on `ℚ²` by matrices. -/
abbrev std : Representation ℚ (Matrix (Fin 2) (Fin 2) ℚ)ˣ (Fin 2 → ℚ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)).toRingEquiv
    |>.toMonoidHom.comp (Units.coeHom _)

/-- Webb's Example 4.4.1 generator `x`, of order `3`, with inverse `x² = [[-1, 1], [-1, 0]]`. -/
def c3 : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨!![0, -1; 1, -1], !![-1, 1; -1, 0], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- The coordinate `v ⊗ w ↦ v a * w b` on `ℚ² ⊗ ℚ²`. -/
def coord (a b : Fin 2) : (⨂[ℚ] _ : Fin 2, Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    ![(LinearMap.proj a : (Fin 2 → ℚ) →ₗ[ℚ] ℚ), LinearMap.proj b])

/-- The coordinate of a pure tensor. -/
theorem coord_tprod (a b : Fin 2) (v w : Fin 2 → ℚ) :
    coord a b (PiTensorProduct.tprod ℚ ![v, w]) = v a * w b := by
  rw [coord, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]
  rfl

/-- An element `x` of `ᵍH` acts on `ᵍV` as `xᵍ = g⁻¹ x g ∈ H` acts on `V`. -/
theorem conjugate_apply_eq {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    {H : Subgroup G} (g : G) (ρ : Representation R H V) :
    ∀ x, ∃ h : H, conjugate g ρ x = ρ h ∧ (h : G) = g⁻¹ * x * g := fun x =>
  ⟨(MulEquiv.subgroupMap (MulAut.conj g) H).symm x, rfl, MulAut.conj_symm_apply g x⟩

/-- Conjugating by `g = 1` changes nothing: `x ∈ ¹H` acts as `x` itself does. -/
theorem conjugate_one {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    {H : Subgroup G} (ρ : Representation R H V) :
    ∀ x, ∃ h : H, conjugate 1 ρ x = ρ h ∧ (h : G) = x := fun x =>
  ⟨(MulEquiv.subgroupMap (MulAut.conj 1) H).symm x, rfl, by
    show (MulAut.conj (1 : G)).symm x = x
    rw [MulAut.conj_symm_apply, inv_one, one_mul, mul_one]⟩

/-- The scalar `c ∈ ℚˣ` acts on `Λⁿ(ℚ²)` by `cⁿ`. -/
theorem exteriorPower_scalar (n : ℕ) (c : ℚˣ) (v : Fin n → Fin 2 → ℚ) :
    Representation.exteriorPower n scalar2 c (_root_.exteriorPower.ιMulti ℚ n v) =
      ((c : ℚ) ^ n) • _root_.exteriorPower.ιMulti ℚ n v := by
  have hv : scalar2 c ∘ v = fun i => (c : ℚ) • v i := funext fun i => rfl
  show _root_.exteriorPower.map n (scalar2 c) _ = _
  rw [_root_.exteriorPower.map_apply_ιMulti, hv, AlternatingMap.map_smul_univ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Webb's Example 4.4.1: the order-`3` element `x` acts trivially on `Λ²(ℚ²)`, so
`x · (u₁ ∧ u₂) = u₁ ∧ u₂`. -/
theorem exteriorPower_two_c3 :
    Representation.exteriorPower 2 std c3 (_root_.exteriorPower.ιMulti ℚ 2 ![u₁, u₂]) =
      _root_.exteriorPower.ιMulti ℚ 2 ![u₁, u₂] := by
  have h1 : std c3 u₁ = u₂ := by
    show Matrix.toLinAlgEquiv' c3.val u₁ = u₂
    rw [Matrix.toLinAlgEquiv'_apply]
    ext i
    fin_cases i <;> simp [c3, u₁, u₂]
  have h2 : std c3 u₂ = -u₁ - u₂ := by
    show Matrix.toLinAlgEquiv' c3.val u₂ = -u₁ - u₂
    rw [Matrix.toLinAlgEquiv'_apply]
    ext i
    fin_cases i <;> simp [c3, u₁, u₂]
  have hv : std c3 ∘ ![u₁, u₂] = ![u₂, -u₁ - u₂] := by
    funext i
    fin_cases i
    · exact h1
    · exact h2
  show _root_.exteriorPower.map 2 (std c3) _ = _
  rw [_root_.exteriorPower.map_apply_ιMulti, hv]
  apply Subtype.ext
  show ExteriorAlgebra.ι ℚ u₂ * (ExteriorAlgebra.ι ℚ (-u₁ - u₂) * 1) =
    ExteriorAlgebra.ι ℚ u₁ * (ExteriorAlgebra.ι ℚ u₂ * 1)
  rw [mul_one, mul_one, map_sub, map_neg, mul_sub, mul_neg, ExteriorAlgebra.ι_sq_zero, sub_zero]
  exact neg_eq_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := ℚ) u₂ u₁)

/-- Webb's example: `(1 2)(α ⊗ β ⊗ γ) = β ⊗ α ⊗ γ`. -/
theorem placePermutation_swap {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (α β γ : V) :
    placePermutation R V (Fin 3) (Equiv.swap 0 1) (PiTensorProduct.tprod R ![α, β, γ]) =
      PiTensorProduct.tprod R ![β, α, γ] := by
  show PiTensorProduct.reindex R (fun _ => V) (Equiv.swap 0 1) _ = _
  rw [PiTensorProduct.reindex_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Webb's example: `(1 2 3)(α ⊗ β ⊗ γ) = γ ⊗ α ⊗ β`, where `(1 2 3) = (1 2)(2 3)` (0-indexed
here), so the two transpositions must compose as functions, right factor first. -/
theorem placePermutation_cycle {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (α β γ : V) :
    placePermutation R V (Fin 3) (Equiv.swap 0 1 * Equiv.swap 1 2)
        (PiTensorProduct.tprod R ![α, β, γ]) = PiTensorProduct.tprod R ![γ, α, β] := by
  rw [map_mul, Module.End.mul_apply]
  show PiTensorProduct.reindex R (fun _ => V) (Equiv.swap 0 1)
    (PiTensorProduct.reindex R (fun _ => V) (Equiv.swap 1 2) _) = _
  rw [PiTensorProduct.reindex_tprod, PiTensorProduct.reindex_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- For `n = 1` the group `S₁` is trivial, so every tensor is symmetric. -/
theorem symmetricTensors_fin_one (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :
    symmetricTensors R V (Fin 1) = ⊤ :=
  eq_top_iff.2 fun w _ => (mem_invariants _ w).2 fun σ => by
    rw [Subsingleton.elim σ 1, map_one]
    rfl

/-- `v ⊗ v` is a symmetric tensor. -/
theorem tprod_self_mem_symmetricTensors {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (v : V) :
    PiTensorProduct.tprod R ![v, v] ∈ symmetricTensors R V (Fin 2) :=
  (mem_invariants _ _).2 fun σ => by
    have hv : ∀ j : Fin 2, ![v, v] j = v := by
      intro j
      fin_cases j <;> rfl
    show PiTensorProduct.reindex R (fun _ => V) σ _ = _
    rw [PiTensorProduct.reindex_tprod]
    congr 1
    funext i
    rw [hv, hv]

/-- Non-instance: `u₁ ⊗ u₂` is not symmetric, because `(1 2)` sends it to `u₂ ⊗ u₁`. -/
theorem tprod_not_mem_symmetricTensors :
    PiTensorProduct.tprod ℚ ![u₁, u₂] ∉ symmetricTensors ℚ (Fin 2 → ℚ) (Fin 2) := by
  intro h
  have hs : placePermutation ℚ (Fin 2 → ℚ) (Fin 2) (Equiv.swap 0 1)
      (PiTensorProduct.tprod ℚ ![u₁, u₂]) = PiTensorProduct.tprod ℚ ![u₂, u₁] := by
    show PiTensorProduct.reindex ℚ (fun _ => Fin 2 → ℚ) (Equiv.swap 0 1) _ = _
    rw [PiTensorProduct.reindex_tprod]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h' : coord 0 1 (PiTensorProduct.tprod ℚ ![u₂, u₁]) =
      coord 0 1 (PiTensorProduct.tprod ℚ ![u₁, u₂]) := by
    rw [← hs]
    exact congrArg (coord 0 1) ((mem_invariants _ _).1 h _)
  rw [coord_tprod, coord_tprod] at h'
  norm_num [u₁, u₂] at h'

/-- For `n = 1` the sign character of `S₁` is trivial, so every tensor is skew-symmetric. -/
theorem skewSymmetricTensors_fin_one (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :
    skewSymmetricTensors R V (Fin 1) = ⊤ :=
  eq_top_iff.2 fun w _ σ => by
    rw [Subsingleton.elim σ 1, map_one, Equiv.Perm.sign_one]
    simp

/-- Following Webb, over `ℚ` (characteristic `≠ 2`): `u₁ ⊗ u₁` is not skew-symmetric, because
`(1 2)` fixes it while `sign (1 2) = -1`. -/
theorem tprod_self_not_mem_skewSymmetricTensors :
    PiTensorProduct.tprod ℚ ![u₁, u₁] ∉ skewSymmetricTensors ℚ (Fin 2 → ℚ) (Fin 2) := by
  intro h
  have hs : placePermutation ℚ (Fin 2 → ℚ) (Fin 2) (Equiv.swap 0 1)
      (PiTensorProduct.tprod ℚ ![u₁, u₁]) = PiTensorProduct.tprod ℚ ![u₁, u₁] := by
    show PiTensorProduct.reindex ℚ (fun _ => Fin 2 → ℚ) (Equiv.swap 0 1) _ = _
    rw [PiTensorProduct.reindex_tprod]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h2 := h (Equiv.swap 0 1)
  rw [hs, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h2
  have h3 := congrArg (coord 0 0) h2
  rw [map_smul, coord_tprod] at h3
  norm_num [u₁] at h3

/-- The dual of the trivial representation `R` is the trivial representation. -/
theorem dual_trivial (R G : Type*) [CommRing R] [Group G] :
    dual (trivial R G R) = trivial R G (Module.Dual R R) :=
  MonoidHom.ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

/-- If `G` acts trivially on `V` then `V^G = V`. -/
theorem invariants_trivial (R G V : Type*) [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] : (trivial R G V).invariants = ⊤ :=
  invariants_eq_top _

/-- Conjugate of the permutation representation `ℚ[Fin 3]` of `S₃` by the `3`-cycle
`g = (0 1)(1 2)`: `x ∈ ᵍS₃` sends `e₀` to `e_{(g⁻¹ x g) 0}`. Fails if `conjugate` conjugates by
`g⁻¹`: `e₀` would go to `e_{(g x g⁻¹) 0}`, and for `x = (0 1)` these are `e₂` and `e₀`.
Catalogue: rt-def-conjugate-representation. -/
theorem conjugate_swap_cycle :
    ∀ x, conjugate (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
        ((ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3)).comp
          (⊤ : Subgroup (Equiv.Perm (Fin 3))).subtype) x (MonoidAlgebra.single 0 (1 : ℚ)) =
      MonoidAlgebra.single (((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ *
        (x : Equiv.Perm (Fin 3)) * (Equiv.swap 0 1 * Equiv.swap 1 2) :
          Equiv.Perm (Fin 3)) 0) 1 := by
  intro x
  show ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3)
    ((MulAut.conj (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)).symm x)
    (MonoidAlgebra.single 0 1) = _
  rw [ofMulAction_single, MulAut.conj_symm_apply]
  rfl

/-- The scalar `-1 ∈ ℚˣ` acts on `Λ¹(ℚ)` by `-1`. Fails if `G` acts trivially on `Λⁿ(V)`.
Catalogue: rt-def-exterior-power-representation. -/
theorem exteriorPower_one_neg :
    Representation.exteriorPower 1 (ofDistribMulAction ℚ ℚˣ ℚ) (-1)
        (_root_.exteriorPower.ιMulti ℚ 1 ![(1 : ℚ)]) =
      -_root_.exteriorPower.ιMulti ℚ 1 ![(1 : ℚ)] := by
  have hv : ofDistribMulAction ℚ ℚˣ ℚ (-1) ∘ ![(1 : ℚ)] = fun i => (-1 : ℚ) • ![(1 : ℚ)] i :=
    funext fun _ => rfl
  show _root_.exteriorPower.map 1 (ofDistribMulAction ℚ ℚˣ ℚ (-1)) _ = _
  rw [_root_.exteriorPower.map_apply_ιMulti, hv, AlternatingMap.map_smul_univ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, neg_one_smul]

/-- `(1 2)(u₁ ⊗ u₂) = u₂ ⊗ u₁` in `ℚ² ⊗ ℚ²`, with the vectors written out. Fails if the
permutation is forgotten.
Catalogue: rt-con-symmetric-group-action-tensor-powers-place-permutation. -/
theorem placePermutation_swap_basis :
    placePermutation ℚ (Fin 2 → ℚ) (Fin 2) (Equiv.swap 0 1)
        (PiTensorProduct.tprod ℚ ![![1, 0], ![0, 1]]) =
      PiTensorProduct.tprod ℚ ![![0, 1], ![1, 0]] := by
  show PiTensorProduct.reindex ℚ (fun _ => Fin 2 → ℚ) (Equiv.swap 0 1) _ = _
  rw [PiTensorProduct.reindex_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `1 ⊗ 1 ∈ ℚ ⊗ ℚ` is a symmetric tensor. Fails if the symmetric tensors are twisted by the
sign, which would force `1 ⊗ 1 = -(1 ⊗ 1)`. Catalogue: rt-def-symmetric-tensors. -/
theorem tprod_one_one_mem_symmetricTensors :
    PiTensorProduct.tprod ℚ ![(1 : ℚ), 1] ∈ symmetricTensors ℚ ℚ (Fin 2) :=
  tprod_self_mem_symmetricTensors 1

/-- Over `ℚ`, `1 ⊗ 1 ∈ ℚ ⊗ ℚ` is not skew-symmetric: `(1 2)` fixes it and `sign (1 2) = -1`.
Fails if the sign is dropped. Catalogue: rt-def-skew-symmetric-tensors. -/
theorem tprod_one_one_not_mem_skewSymmetricTensors :
    PiTensorProduct.tprod ℚ ![(1 : ℚ), 1] ∉ skewSymmetricTensors ℚ ℚ (Fin 2) := by
  intro h
  have hs : placePermutation ℚ ℚ (Fin 2) (Equiv.swap 0 1)
      (PiTensorProduct.tprod ℚ ![(1 : ℚ), 1]) = PiTensorProduct.tprod ℚ ![(1 : ℚ), 1] := by
    show PiTensorProduct.reindex ℚ (fun _ => ℚ) (Equiv.swap 0 1) _ = _
    rw [PiTensorProduct.reindex_tprod]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h2 := h (Equiv.swap 0 1)
  rw [hs, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h2
  have h3 := congrArg (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ)) h2
  rw [map_smul, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply,
    Fin.prod_univ_two] at h3
  norm_num at h3

end Representation.ConstructionsSanity
