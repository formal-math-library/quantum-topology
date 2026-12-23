/-
Tests for Lusztig's braid automorphisms of the quantized enveloping algebra: on the rational
form over `k(v)` and on the h-adic algebra.
-/
import Canon.QuantumGroup.BraidAutomorphism
import Canon.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.UhBraid.BraidRelation
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.Lemmas.QuantumGroup.Sl3VectorModule
import Canon.Lemmas.RootSystem.RankOne

/-!
# Tests for the braid automorphisms `T_α`

For the automorphism `UhB.braidAut` of `U_h(𝔤)`:

* the automorphism is the braid operator built from the relations (`UhB.braidEquiv`), and an
  algebra endomorphism with its values on the generators is equal to it;
* values that are not part of the definition: `T_α (K_β) = K_{s_α β}`, the reflection in the
  source's normalisation of the Cartan generators, `T_α (E_α F_α) = F_α E_α`,
  `T_α² (E_α) = K_α⁻¹ E_α K_α⁻¹`, and the values of the inverse, Lusztig's `T'_{i,-1}`;
* the root vectors `UhB.posRootVector`, `UhB.negRootVector` of a word are the iterated images of
  the generators, and on polynomials in the generators the automorphism is the substitution
  `braidSubst`;
* on the image of the quantum group `U_q(𝔤)` over the field of fractions of `k⟦X⟧` the
  automorphism is Lusztig's braid automorphism of `U_q(𝔤)`;
* the braid relations in rank two: `T_α T_β T_α = T_β T_α T_β` for `a_αβ = a_βα = -1` and
  `T_α T_β = T_β T_α` for `a_αβ = a_βα = 0`;
* rank one: `T (H) = -H`, `T (K) = K⁻¹`; the identity has not Lusztig's values;
* type `A₂`: `T_1 (E_0) = E_1 E_0 - v⁻¹ E_0 E_1`, `T_1 (F_0) = F_0 F_1 - v F_1 F_0`,
  `T_0 T_1 (E_0) = E_1`, and the inverse of `T_1` has not Lusztig's values.

For the automorphism `UhB.rationalBraidAut` of the rational form `𝒰` over `k(v)`:

* it is the restriction to `𝒰` of the extension of scalars of the automorphism of `U_h(𝔤)`, on
  `𝒰 ∩ U_h(𝔤)` it is the automorphism of `U_h(𝔤)`, and so is its inverse; an endomorphism of the
  `k(v)`-algebra `𝒰` with its values on the generators `E_j`, `F_j`, `K_j` is equal to it;
* values that are not part of the definition: `T_α (K_β) = K_β K_α^(-a_αβ)` on the generators,
  `T_α (K_α) = K_α⁻¹`, `T_α (E_α F_α) = F_α E_α`, `T_α² (E_α) = K_α⁻¹ E_α K_α⁻¹`,
  `T_α⁻¹ (E_α) = -K_α⁻¹ F_α`, and the two-term values for `a_αβ = -1` with coefficients in `k(v)`;
* the braid relations in rank two, on `𝒰`;
* the algebra `𝒰`: `v` is transcendental over `k`, so that `k(v)` is a field of rational
  functions; `K_γ` at a simple root is the generator; the relations
  `K_i E_j = v_i^(a_ij) E_j K_i` and `(v_i - v_i⁻¹) [E_i, F_i] = K_i - K_i⁻¹` hold in `𝒰` with
  coefficients in `k(v)`, and the divided powers formed in `𝒰` are those of `U_h(𝔤)`;
* rank one, the source's example: `T (K_μ) = K_{-μ}`, `T (E) = -F K`, `T (F) = -K⁻¹ E`; the
  identity of `𝒰` has not Lusztig's values;
* type `A₂`: `T_1 (E_0) = E_1 E_0 - v⁻¹ E_0 E_1`, `T_1 (F_0) = F_0 F_1 - v F_1 F_0`,
  `T_0 T_1 (E_0) = E_1`, the braid relation, and the inverse of `T_1` has not Lusztig's values.
-/

namespace QuantumGroup

namespace BraidAutomorphismSanity

open PowerSeries TensorProduct UhB

section General

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)

/-- The braid automorphism has Lusztig's values on the generators. -/
theorem isBraidAut_braidAut (i : I) : IsBraidAut k C t i (braidAut k C t hC ht i) :=
  (existsUnique_isBraidAut k C t hC ht i).choose_spec.1

/-- The braid operator built from the defining relations has Lusztig's values. -/
theorem isBraidAut_braidEquiv (i : I) : IsBraidAut k C t i (braidEquiv k C t hC ht i) :=
  ⟨fun j => braidHom_H hC ht i j, braidHom_E_self hC ht i, braidHom_F_self hC ht i,
    fun _ hj => braidHom_E_of_ne hC ht hj, fun _ hj => braidHom_F_of_ne hC ht hj⟩

/-- The braid automorphism is the braid operator built from the defining relations of
`U_h(𝔤)`. -/
theorem braidAut_eq_braidEquiv (i : I) : braidAut k C t hC ht i = braidEquiv k C t hC ht i :=
  (existsUnique_isBraidAut k C t hC ht i).unique (isBraidAut_braidAut hC ht i)
    (isBraidAut_braidEquiv hC ht i)

/-- The braid automorphism on elements. -/
theorem braidAut_apply (i : I) (x : UhB k C t) :
    braidAut k C t hC ht i x = braidHom k C t hC ht i x := by
  rw [braidAut_eq_braidEquiv, braidEquiv_apply]

/-- **Uniqueness among endomorphisms**: an algebra endomorphism of `U_h(𝔤)` that agrees with
`T_α` on the generators `E_j`, `F_j`, `H_j` is `T_α`. -/
theorem eq_braidAut_of_generators (i : I) (φ : UhB k C t →ₐ[k⟦X⟧] UhB k C t)
    (hE : ∀ j, φ (E k C t j) = braidAut k C t hC ht i (E k C t j))
    (hF : ∀ j, φ (F k C t j) = braidAut k C t hC ht i (F k C t j))
    (hH : ∀ j, φ (H k C t j) = braidAut k C t hC ht i (H k C t j)) (x : UhB k C t) :
    φ x = braidAut k C t hC ht i x := by
  have h : φ = ((braidAut k C t hC ht i : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t) :
      UhB k C t →ₐ[k⟦X⟧] UhB k C t) := hom_ext hE hF hH
  rw [h]
  rfl

/-- `T_α (K_β) = K_{s_α β}` on the simple roots: `T_i (K_j) = K_j K_i^(-a i j)`. -/
theorem map_braidAut_K (i j : I) :
    Units.map ((braidAut k C t hC ht i : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t) : UhB k C t →* UhB k C t)
        (K k C t j) =
      K k C t j * K k C t i ^ (-C.cartan i j) := by
  rw [← map_braidHom_K hC ht i j]
  refine Units.ext ?_
  simp only [Units.coe_map, MonoidHom.coe_coe]
  exact braidAut_apply hC ht i _

/-- `T_α (K_α) = K_α⁻¹`. -/
theorem braidAut_K_self (i : I) :
    braidAut k C t hC ht i (K k C t i : UhB k C t) =
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have h := congrArg (fun u : (UhB k C t)ˣ => (u : UhB k C t)) (map_braidAut_K hC ht i i)
  simp only [Units.coe_map, MonoidHom.coe_coe] at h
  rw [h, C.cartan_diag]
  have h2 : K k C t i * K k C t i ^ (-2 : ℤ) = (K k C t i)⁻¹ := by
    rw [zpow_neg, zpow_ofNat, sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [h2]

/-- The reflection in the source's normalisation `H_α = d_α • H_α` of the Cartan generators:
`T_α (d_β H_β) = d_β H_β - a_αβ • (d_α H_α)`, the element attached to `s_α β = β - a_αβ α`. -/
theorem braidAut_d_smul_H (i j : I) :
    braidAut k C t hC ht i (C.d j • H k C t j) =
      C.d j • H k C t j - C.cartan i j • (C.d i • H k C t i) := by
  rw [map_nsmul, (isBraidAut_braidAut hC ht i).1 j, nsmul_sub, ← natCast_zsmul (H k C t i) (C.d i),
    ← natCast_zsmul (C.cartan j i • H k C t i) (C.d j), smul_smul, smul_smul, ← C.symm i j,
    mul_comm]

/-- The inverse on `E_α`: `T_α⁻¹ (E_α) = -K_α⁻¹ F_α`, the value of Lusztig's `T'_{i,-1}`. -/
theorem braidAut_symm_E_self (i : I) :
    (braidAut k C t hC ht i).symm (E k C t i) =
      -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * F k C t i) := by
  rw [braidAut_eq_braidEquiv, braidEquiv_symm_E_self]

/-- The inverse on `F_α`: `T_α⁻¹ (F_α) = -E_α K_α`. -/
theorem braidAut_symm_F_self (i : I) :
    (braidAut k C t hC ht i).symm (F k C t i) = -(E k C t i * (K k C t i : UhB k C t)) := by
  rw [braidAut_eq_braidEquiv, braidEquiv_symm_F_self]

/-- The inverse on `E_β`, `β ≠ α`: the divided powers stand in the opposite order,
`T_α⁻¹ (E_β) = ∑_{s=0}^{r} (-1)^s v_α^(-s) E_α^(s) E_β E_α^(r-s)`. -/
theorem braidAut_symm_E_of_ne {i j : I} (hj : j ≠ i) :
    (braidAut k C t hC ht i).symm (E k C t j) =
      ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k⟦X⟧) ^ s * (((q k t ^ C.d i) ^ (-(s : ℤ)) : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (dividedPowerB (q k t ^ C.d i) (E k C t i) s * E k C t j *
            dividedPowerB (q k t ^ C.d i) (E k C t i) ((-C.cartan i j).toNat - s)) := by
  rw [braidAut_eq_braidEquiv, braidEquiv_symm_E_of_ne hC ht hj]

/-- The inverse is the conjugate of `T_α` by the anti-involution `σ` of `U_h(𝔤)` that fixes the
`E_j`, `F_j` and changes the sign of the `H_j`. -/
theorem braidAut_symm_apply (i : I) (x : UhB k C t) :
    (braidAut k C t hC ht i).symm x =
      sigma k C t (braidAut k C t hC ht i (sigma k C t x)) := by
  rw [braidAut_apply, braidAut_eq_braidEquiv, braidEquiv_symm_apply]

/-- `T_α` exchanges the two products of `E_α` and `F_α`: `T_α (E_α F_α) = F_α E_α`. -/
theorem braidAut_E_mul_F (i : I) :
    braidAut k C t hC ht i (E k C t i * F k C t i) = F k C t i * E k C t i := by
  rw [map_mul, (isBraidAut_braidAut hC ht i).2.1, (isBraidAut_braidAut hC ht i).2.2.1, neg_mul_neg,
    mul_assoc, ← mul_assoc (K k C t i : UhB k C t), Units.mul_inv, one_mul]

/-- The square of `T_α` is not the identity: `T_α (T_α (E_α)) = K_α⁻¹ E_α K_α⁻¹`. -/
theorem braidAut_braidAut_E_self (i : I) :
    braidAut k C t hC ht i (braidAut k C t hC ht i (E k C t i)) =
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i *
        (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [(isBraidAut_braidAut hC ht i).2.1, map_neg, map_mul, (isBraidAut_braidAut hC ht i).2.2.1,
    braidAut_K_self, neg_mul, neg_neg]

/-- **The root vectors `E_γ` of `U_h(𝔤)`** are the iterated images of the generators under the
braid automorphisms: at position `r` of a word `w`, `E_γ = T_(w_0) (T_(w_1) (⋯ (E_(w_r))))`. -/
theorem posRootVector_eq_foldr_braidAut (w : List I) (r : Fin w.length) :
    UhB.posRootVector k C t w r =
      (w.take r).foldr (fun i y => braidAut k C t hC ht i y) (E k C t (w.get r)) := by
  rw [posRootVector_eq_foldr_braidHom hC ht]
  congr 1
  funext i y
  exact (braidAut_apply hC ht i y).symm

/-- **The root vectors `F_γ` of `U_h(𝔤)`** are the iterated images of the generators under the
braid automorphisms. -/
theorem negRootVector_eq_foldr_braidAut (w : List I) (r : Fin w.length) :
    UhB.negRootVector k C t w r =
      (w.take r).foldr (fun i y => braidAut k C t hC ht i y) (F k C t (w.get r)) := by
  rw [negRootVector_eq_foldr_braidHom hC ht]
  congr 1
  funext i y
  exact (braidAut_apply hC ht i y).symm

/-- **The substitution on symbols.**  On the value at the elements `E_j`, `F_j`, `K_j`, `K_j⁻¹`
of `U_h(𝔤)` of a noncommutative polynomial in four families of symbols, `T_α` is the substitution
`braidSubst` of Lusztig's values for the symbols, from which the root vectors are built. -/
theorem braidAut_lift_braidSubst (i : I) (x : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I)) :
    braidAut k C t hC ht i (FreeAlgebra.lift k⟦X⟧
        (Sum.elim (E k C t) (Sum.elim (F k C t)
          (Sum.elim (fun j => (K k C t j : UhB k C t))
            (fun j => (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t))))) x) =
      FreeAlgebra.lift k⟦X⟧
        (Sum.elim (E k C t) (Sum.elim (F k C t)
          (Sum.elim (fun j => (K k C t j : UhB k C t))
            (fun j => (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t)))))
        (braidSubst k⟦X⟧ (q k t) C i x) := by
  rw [braidAut_apply, braidHom_lift]

/-- **On the quantum group.**  The comparison map from the quantum group `U_q(𝔤)` over the field
of fractions of `k⟦X⟧`, which sends `E_j`, `F_j`, `K_j` to the elements of the same name,
intertwines Lusztig's braid automorphism of `U_q(𝔤)`, the automorphism with
`K_μ ↦ K_{s_α μ}` and the same values on the `E_j`, `F_j`, with the extension of scalars of
`T_α`: `T_α` maps the image of `U_q(𝔤)` to itself, by the braid automorphism of `U_q(𝔤)`. -/
theorem fracMap_braidAut_ofUq (i : I)
    (x : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)) :
    Hadic.fracMap k
        ((braidAut k C t hC ht i : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t) :
          UhB k C t →ₐ[k⟦X⟧] UhB k C t)
        (ofUq k C t ht x) =
      ofUq k C t ht
        (Uq.braid (FractionRing k⟦X⟧) (qFrac k t) hC (qFrac_pow_ne_one k t ht) i x) := by
  have h : ((braidAut k C t hC ht i : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t) :
      UhB k C t →ₐ[k⟦X⟧] UhB k C t) = braidHom k C t hC ht i :=
    AlgHom.ext fun y => braidAut_apply hC ht i y
  rw [h, fracMap_braidHom_ofUq, Uq.braid_apply]

/-- **The braid relation** `T_α T_β T_α = T_β T_α T_β`, for a Cartan datum of rank two with
`a_αβ = a_βα = -1`. -/
theorem braidAut_braid_three {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (hl : ∀ l : I, l = i ∨ l = j) (x : UhB k C t) :
    braidAut k C t hC ht i (braidAut k C t hC ht j (braidAut k C t hC ht i x)) =
      braidAut k C t hC ht j (braidAut k C t hC ht i (braidAut k C t hC ht j x)) := by
  simp only [braidAut_apply]
  exact DFunLike.congr_fun (braidHom_braid_three hC ht hij h h' hl) x

/-- **The braid relation** `T_α T_β = T_β T_α`, for a Cartan datum of rank two with
`a_αβ = a_βα = 0`. -/
theorem braidAut_comm {i j : I} (hij : i ≠ j) (h : C.cartan i j = 0) (h' : C.cartan j i = 0)
    (hl : ∀ l : I, l = i ∨ l = j) (x : UhB k C t) :
    braidAut k C t hC ht i (braidAut k C t hC ht j x) =
      braidAut k C t hC ht j (braidAut k C t hC ht i x) := by
  simp only [braidAut_apply]
  exact DFunLike.congr_fun (braidHom_comm hC ht hij h h' hl) x

/-- For `a_αβ = -1` the value on `E_β` has two terms: `T_α (E_β) = E_α E_β - v_α⁻¹ E_β E_α`. -/
theorem braidAut_E_of_cartan_eq_neg_one {i j : I} (hj : j ≠ i) (h : C.cartan i j = -1) :
    braidAut k C t hC ht i (E k C t j) =
      E k C t i * E k C t j -
        (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t j * E k C t i) := by
  rw [(isBraidAut_braidAut hC ht i).2.2.2.1 j hj, h]
  simp [Finset.sum_range_succ, dividedPower_zero, dividedPower_one, sub_eq_add_neg]

/-- For `a_αβ = -1` the value on `F_β` has two terms: `T_α (F_β) = F_β F_α - v_α F_α F_β`. -/
theorem braidAut_F_of_cartan_eq_neg_one {i j : I} (hj : j ≠ i) (h : C.cartan i j = -1) :
    braidAut k C t hC ht i (F k C t j) =
      F k C t j * F k C t i -
        ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t i * F k C t j) := by
  rw [(isBraidAut_braidAut hC ht i).2.2.2.2 j hj, h]
  simp [Finset.sum_range_succ, dividedPower_zero, dividedPower_one, sub_eq_add_neg]

/-- For `a_αβ = -1` the inverse has the two factors in the other order:
`T_α⁻¹ (E_β) = E_β E_α - v_α⁻¹ E_α E_β`. -/
theorem braidAut_symm_E_of_cartan_eq_neg_one {i j : I} (hj : j ≠ i) (h : C.cartan i j = -1) :
    (braidAut k C t hC ht i).symm (E k C t j) =
      E k C t j * E k C t i -
        (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) • (E k C t i * E k C t j) := by
  rw [braidAut_symm_E_of_ne hC ht hj, h]
  simp [Finset.sum_range_succ, dividedPower_zero, dividedPower_one, sub_eq_add_neg]

/-- `T_α T_β (E_α) = E_β` when `a_αβ = a_βα = -1`. -/
theorem braidAut_braidAut_E {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) :
    braidAut k C t hC ht i (braidAut k C t hC ht j (E k C t i)) = E k C t j := by
  rw [braidAut_apply, braidAut_apply, braidHom_braidHom_E hC ht hji h h']

/-- `T_α T_β (F_α) = F_β` when `a_αβ = a_βα = -1`. -/
theorem braidAut_braidAut_F {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) :
    braidAut k C t hC ht i (braidAut k C t hC ht j (F k C t i)) = F k C t j := by
  rw [braidAut_apply, braidAut_apply, braidHom_braidHom_F hC ht hji h h']

end General

section Rational

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)

/-- The braid automorphism of `𝒰` has Lusztig's values on the generators. -/
theorem isRationalBraidAut_rationalBraidAut (i : I) :
    IsRationalBraidAut k C t i (rationalBraidAut k C t hC ht i) :=
  (existsUnique_isRationalBraidAut k C t hC ht i).choose_spec.1

/-- The braid automorphism of `𝒰` is the restriction to `𝒰` of the extension of scalars of the
braid operator of `U_h(𝔤)`. -/
theorem rationalBraidAut_eq_rationalBraidEquiv (i : I) :
    rationalBraidAut k C t hC ht i = rationalBraidEquiv k C t hC ht i :=
  (existsUnique_isRationalBraidAut k C t hC ht i).unique
    (isRationalBraidAut_rationalBraidAut hC ht i)
    ⟨fun γ => rationalBraidEquiv_rootK hC ht i γ, rationalBraidEquiv_E_self hC ht i,
      rationalBraidEquiv_F_self hC ht i, fun _ hj => rationalBraidEquiv_E_of_ne hC ht hj,
      fun _ hj => rationalBraidEquiv_F_of_ne hC ht hj⟩

/-- **Extension to `U_h`.**  The braid automorphism of `𝒰` is the restriction of the extension of
scalars to `U_h(𝔤)[h⁻¹]` of the braid automorphism of `U_h(𝔤)`. -/
theorem coe_rationalBraidAut (i : I) (x : rationalForm k C t) :
    ((rationalBraidAut k C t hC ht i x : rationalForm k C t) :
        FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) =
      Hadic.fracMap k
        ((braidAut k C t hC ht i : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t) :
          UhB k C t →ₐ[k⟦X⟧] UhB k C t)
        (x : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) := by
  have h : ((braidAut k C t hC ht i : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t) :
      UhB k C t →ₐ[k⟦X⟧] UhB k C t) = braidHom k C t hC ht i :=
    AlgHom.ext fun y => braidAut_apply hC ht i y
  rw [h, rationalBraidAut_eq_rationalBraidEquiv, coe_rationalBraidEquiv]

/-- **On `𝒰 ∩ U_h`.**  On an element `1 ⊗ a` of `𝒰` that comes from `U_h(𝔤)`, the braid
automorphism of `𝒰` is the braid automorphism of `U_h(𝔤)`: `T_α (1 ⊗ a) = 1 ⊗ T_α (a)`. -/
theorem coe_rationalBraidAut_fracMk (i : I) {a : UhB k C t}
    (ha : Hadic.fracMk k (UhB k C t) a ∈ rationalForm k C t) :
    ((rationalBraidAut k C t hC ht i ⟨Hadic.fracMk k (UhB k C t) a, ha⟩ : rationalForm k C t) :
        FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) =
      Hadic.fracMk k (UhB k C t) (braidAut k C t hC ht i a) := by
  rw [coe_rationalBraidAut, Hadic.fracMap_fracMk]
  rfl

/-- **Uniqueness among endomorphisms**: an endomorphism of the `k(v)`-algebra `𝒰` that agrees
with `T_α` on the generators `E_j`, `F_j`, `K_j` is `T_α`. -/
theorem eq_rationalBraidAut_of_generators (i : I)
    (φ : rationalForm k C t →ₐ[rationalField k t] rationalForm k C t)
    (hE : ∀ j, φ (rationalE k C t j) = rationalBraidAut k C t hC ht i (rationalE k C t j))
    (hF : ∀ j, φ (rationalF k C t j) = rationalBraidAut k C t hC ht i (rationalF k C t j))
    (hK : ∀ j, φ (rationalK k C t j : rationalForm k C t) =
      rationalBraidAut k C t hC ht i (rationalK k C t j : rationalForm k C t))
    (x : rationalForm k C t) : φ x = rationalBraidAut k C t hC ht i x := by
  have h : φ = (rationalBraidAut k C t hC ht i).toAlgHom := rationalForm_algHom_ext hE hF hK
  rw [h]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- At a simple root, `K_γ` is the generator `K_j` of `𝒰`. -/
theorem rationalRootK_single_one (j : I) :
    rationalRootK k C t (Finsupp.single j 1) = rationalK k C t j := by
  rw [rationalRootK_single, zpow_one]

/-- `T_α (K_β) = K_{s_α β}` on the generators: `T_i (K_j) = K_j K_i^(-a i j)`. -/
theorem rationalBraidAut_K (i j : I) :
    rationalBraidAut k C t hC ht i (rationalK k C t j : rationalForm k C t) =
      ((rationalK k C t j * rationalK k C t i ^ (-C.cartan i j) : (rationalForm k C t)ˣ) :
        rationalForm k C t) := by
  have h := (isRationalBraidAut_rationalBraidAut hC ht i).1 (Finsupp.single j 1)
  rwa [rationalRootK_single_one, C.rootLatticeReflection_single, sub_eq_add_neg,
    ← Finsupp.single_neg, rationalRootK_add, rationalRootK_single_one, rationalRootK_single,
    one_mul] at h

/-- `T_α (K_α) = K_α⁻¹`. -/
theorem rationalBraidAut_K_self (i : I) :
    rationalBraidAut k C t hC ht i (rationalK k C t i : rationalForm k C t) =
      (((rationalK k C t i)⁻¹ : (rationalForm k C t)ˣ) : rationalForm k C t) := by
  have h := (isRationalBraidAut_rationalBraidAut hC ht i).1 (Finsupp.single i 1)
  rwa [rationalRootK_single_one, C.rootLatticeReflection_single_self, rationalRootK_single,
    zpow_neg_one] at h

/-- `T_α` exchanges the two products of `E_α` and `F_α` in `𝒰`: `T_α (E_α F_α) = F_α E_α`. -/
theorem rationalBraidAut_E_mul_F (i : I) :
    rationalBraidAut k C t hC ht i (rationalE k C t i * rationalF k C t i) =
      rationalF k C t i * rationalE k C t i := by
  rw [map_mul, (isRationalBraidAut_rationalBraidAut hC ht i).2.1,
    (isRationalBraidAut_rationalBraidAut hC ht i).2.2.1, neg_mul_neg, mul_assoc,
    ← mul_assoc (rationalK k C t i : rationalForm k C t), Units.mul_inv, one_mul]

/-- The square of `T_α` is not the identity of `𝒰`: `T_α (T_α (E_α)) = K_α⁻¹ E_α K_α⁻¹`. -/
theorem rationalBraidAut_rationalBraidAut_E_self (i : I) :
    rationalBraidAut k C t hC ht i (rationalBraidAut k C t hC ht i (rationalE k C t i)) =
      (((rationalK k C t i)⁻¹ : (rationalForm k C t)ˣ) : rationalForm k C t) *
        rationalE k C t i *
          (((rationalK k C t i)⁻¹ : (rationalForm k C t)ˣ) : rationalForm k C t) := by
  rw [(isRationalBraidAut_rationalBraidAut hC ht i).2.1, map_neg, map_mul,
    (isRationalBraidAut_rationalBraidAut hC ht i).2.2.1, rationalBraidAut_K_self, neg_mul, neg_neg]

/-- The inverse of the braid automorphism of `𝒰` is the restriction of the extension of scalars
of the inverse of the braid automorphism of `U_h(𝔤)`. -/
theorem coe_rationalBraidAut_symm (i : I) (x : rationalForm k C t) :
    (((rationalBraidAut k C t hC ht i).symm x : rationalForm k C t) :
        FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) =
      Hadic.fracMap k
        (((braidAut k C t hC ht i).symm : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t) :
          UhB k C t →ₐ[k⟦X⟧] UhB k C t)
        (x : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) := by
  rw [rationalBraidAut_eq_rationalBraidEquiv, braidAut_eq_braidEquiv, coe_rationalBraidEquiv_symm]

/-- The inverse on `E_α` in `𝒰`: `T_α⁻¹ (E_α) = -K_α⁻¹ F_α`. -/
theorem rationalBraidAut_symm_E_self (i : I) :
    (rationalBraidAut k C t hC ht i).symm (rationalE k C t i) =
      -((((rationalK k C t i)⁻¹ : (rationalForm k C t)ˣ) : rationalForm k C t) *
        rationalF k C t i) := by
  refine Subtype.ext ?_
  rw [coe_rationalBraidAut_symm, coe_rationalE, Hadic.fracMap_fracMk, AlgEquiv.coe_toAlgHom,
    braidAut_symm_E_self, map_neg, map_mul]
  rfl

/-- For `a_αβ = -1` the value on `E_β` has two terms, with a coefficient in `k(v)`:
`T_α (E_β) = E_α E_β - v_α⁻¹ E_β E_α`. -/
theorem rationalBraidAut_E_of_cartan_eq_neg_one {i j : I} (hj : j ≠ i) (h : C.cartan i j = -1) :
    rationalBraidAut k C t hC ht i (rationalE k C t j) =
      rationalE k C t i * rationalE k C t j -
        (((rationalParameter k t ^ C.d i)⁻¹ : (rationalField k t)ˣ) : rationalField k t) •
          (rationalE k C t j * rationalE k C t i) := by
  rw [(isRationalBraidAut_rationalBraidAut hC ht i).2.2.2.1 j hj, h]
  simp [Finset.sum_range_succ, dividedPower_zero, dividedPower_one, sub_eq_add_neg]

/-- For `a_αβ = -1` the value on `F_β` has two terms: `T_α (F_β) = F_β F_α - v_α F_α F_β`. -/
theorem rationalBraidAut_F_of_cartan_eq_neg_one {i j : I} (hj : j ≠ i) (h : C.cartan i j = -1) :
    rationalBraidAut k C t hC ht i (rationalF k C t j) =
      rationalF k C t j * rationalF k C t i -
        ((rationalParameter k t ^ C.d i : (rationalField k t)ˣ) : rationalField k t) •
          (rationalF k C t i * rationalF k C t j) := by
  rw [(isRationalBraidAut_rationalBraidAut hC ht i).2.2.2.2 j hj, h]
  simp [Finset.sum_range_succ, dividedPower_zero, dividedPower_one, sub_eq_add_neg]

/-- **The braid relation** `T_α T_β T_α = T_β T_α T_β` on `𝒰`, for a Cartan datum of rank two
with `a_αβ = a_βα = -1`. -/
theorem rationalBraidAut_braid_three {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (hl : ∀ l : I, l = i ∨ l = j) (x : rationalForm k C t) :
    rationalBraidAut k C t hC ht i
        (rationalBraidAut k C t hC ht j (rationalBraidAut k C t hC ht i x)) =
      rationalBraidAut k C t hC ht j
        (rationalBraidAut k C t hC ht i (rationalBraidAut k C t hC ht j x)) := by
  refine Subtype.ext ?_
  simp only [rationalBraidAut_eq_rationalBraidEquiv, coe_rationalBraidEquiv]
  rw [← fracMap_comp_apply, ← fracMap_comp_apply, ← fracMap_comp_apply, ← fracMap_comp_apply,
    AlgHom.comp_assoc, AlgHom.comp_assoc, braidHom_braid_three hC ht hij h h' hl]

/-- **The braid relation** `T_α T_β = T_β T_α` on `𝒰`, for a Cartan datum of rank two with
`a_αβ = a_βα = 0`. -/
theorem rationalBraidAut_comm {i j : I} (hij : i ≠ j) (h : C.cartan i j = 0)
    (h' : C.cartan j i = 0) (hl : ∀ l : I, l = i ∨ l = j) (x : rationalForm k C t) :
    rationalBraidAut k C t hC ht i (rationalBraidAut k C t hC ht j x) =
      rationalBraidAut k C t hC ht j (rationalBraidAut k C t hC ht i x) := by
  refine Subtype.ext ?_
  simp only [rationalBraidAut_eq_rationalBraidEquiv, coe_rationalBraidEquiv]
  rw [← fracMap_comp_apply, ← fracMap_comp_apply, braidHom_comm hC ht hij h h' hl]

/-- `T_α T_β (E_α) = E_β` in `𝒰` when `a_αβ = a_βα = -1`. -/
theorem rationalBraidAut_rationalBraidAut_E {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) :
    rationalBraidAut k C t hC ht i (rationalBraidAut k C t hC ht j (rationalE k C t i)) =
      rationalE k C t j := by
  refine Subtype.ext ?_
  rw [coe_rationalBraidAut, coe_rationalBraidAut, coe_rationalE, Hadic.fracMap_fracMk,
    Hadic.fracMap_fracMk, coe_rationalE]
  exact congrArg _ (braidAut_braidAut_E hC ht hji h h')

omit [Fintype I] [DecidableEq I] in
/-- **The relations of the quantized enveloping algebra hold in `𝒰` over `k(v)`**:
`K_i E_j = v_i^(a i j) E_j K_i`, with the coefficient in the field `k(v)`. -/
theorem rationalK_mul_rationalE (i j : I) :
    (rationalK k C t i : rationalForm k C t) * rationalE k C t j =
      (((rationalParameter k t ^ C.d i) ^ C.cartan i j : (rationalField k t)ˣ) :
          rationalField k t) •
        (rationalE k C t j * (rationalK k C t i : rationalForm k C t)) := by
  refine Subtype.ext ?_
  have hx : ((rationalE k C t j * (rationalK k C t i : rationalForm k C t) :
      rationalForm k C t) : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) =
        Hadic.fracMk k (UhB k C t) (E k C t j * (K k C t i : UhB k C t)) := by
    rw [Subalgebra.coe_mul, coe_rationalE, coe_rationalK, map_mul]
  rw [coe_rationalParameter_zpow_smul (C.d i) (C.cartan i j) hx, ← K_mul_E, Subalgebra.coe_mul,
    coe_rationalE, coe_rationalK, map_mul]

omit [Fintype I] [DecidableEq I] in
/-- **The relations of the quantized enveloping algebra hold in `𝒰` over `k(v)`**:
`(v_i - v_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`, with the coefficient in the field `k(v)`. -/
theorem smul_rationalE_mul_rationalF_sub (i : I) :
    (((rationalParameter k t ^ C.d i : (rationalField k t)ˣ) : rationalField k t) -
        (((rationalParameter k t ^ C.d i)⁻¹ : (rationalField k t)ˣ) : rationalField k t)) •
        (rationalE k C t i * rationalF k C t i - rationalF k C t i * rationalE k C t i) =
      (rationalK k C t i : rationalForm k C t) -
        (((rationalK k C t i)⁻¹ : (rationalForm k C t)ˣ) : rationalForm k C t) := by
  refine Subtype.ext ?_
  have hx : ((rationalE k C t i * rationalF k C t i - rationalF k C t i * rationalE k C t i :
      rationalForm k C t) : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) =
        Hadic.fracMk k (UhB k C t)
          (E k C t i * F k C t i - F k C t i * E k C t i) := by
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul, coe_rationalE, coe_rationalF,
      map_sub, map_mul, map_mul]
  have h1 := coe_rationalParameter_zpow_smul (C.d i) 1 hx
  have h2 := coe_rationalParameter_zpow_smul (C.d i) (-1) hx
  simp only [zpow_one] at h1
  simp only [zpow_neg_one] at h2
  rw [sub_smul, Subalgebra.coe_sub, h1, h2, ← map_sub, ← sub_smul, smul_E_mul_F_sub,
    Subalgebra.coe_sub, coe_rationalK, coe_rationalK_inv, map_sub]

include ht in
/-- **The parameter is an indeterminate.**  For `t` with nonzero constant coefficient,
`v = e^{t h}` is transcendental over `k`, so that the subfield `k(v)` generated by `v` is a
field of rational functions in `v`, as in the source. -/
theorem transcendental_rationalParameter :
    Transcendental k ((rationalParameter k t : (rationalField k t)ˣ) : rationalField k t) := by
  have h : Transcendental k
      (algebraMap (rationalField k t) (FractionRing k⟦X⟧)
        ((rationalParameter k t : (rationalField k t)ˣ) : rationalField k t)) :=
    (transcendental_algebraMap_iff
      (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧))).mpr (transcendental_q k t ht)
  exact (transcendental_algebraMap_iff
    (algebraMap (rationalField k t) (FractionRing k⟦X⟧)).injective).mp h

omit [Fintype I] [DecidableEq I] in
/-- **Divided powers in `𝒰`**: the divided power `E_j^(n) = E_j^n / [n]_{v_j}!` formed in `𝒰`
over `k(v)` is the image of the divided power formed in `U_h(𝔤)`. -/
theorem coe_dividedPower_rationalE (j : I) (n : ℕ) :
    ((dividedPowerB (rationalParameter k t ^ C.d j) (rationalE k C t j) n : rationalForm k C t) :
        FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) =
      Hadic.fracMk k (UhB k C t) (dividedPowerB (q k t ^ C.d j) (E k C t j) n) := by
  rw [coe_dividedPower, coe_rationalE, map_dividedPower_of_commRing]

end Rational

section RankOne

variable {k : Type*} [Field k] [Algebra ℚ k] (C : CartanDatum (Fin 1)) {t : k⟦X⟧}
  (ht : constantCoeff t ≠ 0)

/-- **Quantum `𝔰𝔩₂`.**  The braid automorphism of `U_h(𝔰𝔩₂)` sends `H` to `-H`, `K` to `K⁻¹`,
`E` to `-F K` and `F` to `-K⁻¹ E`. -/
theorem rankOne_braidAut :
    braidAut k C t (CartanDatum.isFiniteType_fin_one C) ht 0 (H k C t 0) = -H k C t 0 ∧
      braidAut k C t (CartanDatum.isFiniteType_fin_one C) ht 0 (K k C t 0 : UhB k C t) =
        (((K k C t 0)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ∧
      braidAut k C t (CartanDatum.isFiniteType_fin_one C) ht 0 (E k C t 0) =
        -(F k C t 0 * (K k C t 0 : UhB k C t)) ∧
      braidAut k C t (CartanDatum.isFiniteType_fin_one C) ht 0 (F k C t 0) =
        -((((K k C t 0)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t 0) := by
  refine ⟨?_, braidAut_K_self _ ht 0, (isBraidAut_braidAut _ ht 0).2.1,
    (isBraidAut_braidAut _ ht 0).2.2.1⟩
  rw [(isBraidAut_braidAut _ ht 0).1 0, C.cartan_diag]
  module

/-- **The identity has not Lusztig's values**: in `U_h(𝔰𝔩₂)` the element `E` is not `-F K`, as
the vector representation shows. -/
theorem rankOne_not_isBraidAut_refl : ¬ IsBraidAut k C t 0 AlgEquiv.refl := by
  intro h
  have h1 := congrArg (rankOneRep k C t) h.2.1
  rw [AlgEquiv.coe_refl, id_eq, map_neg, map_mul, rankOneRep_E, rankOneRep_F, rankOneRep_K] at h1
  have h2 := congrFun (congrFun h1 0) 1
  simp at h2

/-- In rank one the simple reflection of the root lattice is `γ ↦ -γ`. -/
theorem rankOne_rootLatticeReflection (γ : Fin 1 →₀ ℤ) : C.rootLatticeReflection 0 γ = -γ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, γ = Finsupp.single 0 n :=
    ⟨γ 0, Finsupp.ext fun a => by rw [Fin.eq_zero a, Finsupp.single_eq_same]⟩
  rw [C.rootLatticeReflection_single_self, Finsupp.single_neg]

/-- **Quantum `𝔰𝔩₂` over `k(v)`.**  The braid automorphism of the rational form of `U_h(𝔰𝔩₂)`
sends `K_μ` to `K_{-μ}`, `E` to `-F K` and `F` to `-K⁻¹ E`. -/
theorem rankOne_rationalBraidAut (γ : Fin 1 →₀ ℤ) :
    rationalBraidAut k C t (CartanDatum.isFiniteType_fin_one C) ht 0
        (rationalRootK k C t γ : rationalForm k C t) =
      (rationalRootK k C t (-γ) : rationalForm k C t) ∧
      rationalBraidAut k C t (CartanDatum.isFiniteType_fin_one C) ht 0 (rationalE k C t 0) =
        -(rationalF k C t 0 * (rationalK k C t 0 : rationalForm k C t)) ∧
      rationalBraidAut k C t (CartanDatum.isFiniteType_fin_one C) ht 0 (rationalF k C t 0) =
        -((((rationalK k C t 0)⁻¹ : (rationalForm k C t)ˣ) : rationalForm k C t) *
          rationalE k C t 0) := by
  refine ⟨?_, (isRationalBraidAut_rationalBraidAut _ ht 0).2.1,
    (isRationalBraidAut_rationalBraidAut _ ht 0).2.2.1⟩
  rw [(isRationalBraidAut_rationalBraidAut _ ht 0).1 γ, rankOne_rootLatticeReflection]

include ht in
/-- **The identity of `𝒰` has not Lusztig's values**: in the rational form of `U_h(𝔰𝔩₂)` the
element `E` is not `-F K`, as the vector representation of `U_h(𝔰𝔩₂)` shows. -/
theorem rankOne_not_isRationalBraidAut_refl : ¬ IsRationalBraidAut k C t 0 AlgEquiv.refl := by
  intro h
  have h0 : Hadic.fracMk k (UhB k C t) (E k C t 0) =
      Hadic.fracMk k (UhB k C t) (-(F k C t 0 * (K k C t 0 : UhB k C t))) := by
    rw [map_neg, map_mul]
    exact congrArg Subtype.val h.2.1
  have h1 := congrArg (rankOneRep k C t)
    (fracMk_injective (CartanDatum.isFiniteType_fin_one C) ht h0)
  rw [map_neg, map_mul, rankOneRep_E, rankOneRep_F, rankOneRep_K] at h1
  have h2 := congrFun (congrFun h1 0) 1
  simp at h2

end RankOne

section TypeA2

variable {k : Type*} [Field k] [Algebra ℚ k] {t : k⟦X⟧} (ht : constantCoeff t ≠ 0)

/-- **Type `A₂`**: `T_1 (E_0) = E_1 E_0 - v⁻¹ E_0 E_1`. -/
theorem typeA2_braidAut_one_E_zero :
    braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
        (E k (CartanDatum.typeA 2) t 0) =
      E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0 -
        (((q k t)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1) := by
  have h := braidAut_E_of_cartan_eq_neg_one Sl3Vector.isFiniteType_typeA_two ht
    (i := (1 : Fin 2)) (j := 0) (by decide) (by decide)
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rwa [hd, pow_one] at h

/-- **Type `A₂`**: `T_1 (F_0) = F_0 F_1 - v F_1 F_0`. -/
theorem typeA2_braidAut_one_F_zero :
    braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
        (F k (CartanDatum.typeA 2) t 0) =
      F k (CartanDatum.typeA 2) t 0 * F k (CartanDatum.typeA 2) t 1 -
        ((q k t : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (F k (CartanDatum.typeA 2) t 1 * F k (CartanDatum.typeA 2) t 0) := by
  have h := braidAut_F_of_cartan_eq_neg_one Sl3Vector.isFiniteType_typeA_two ht
    (i := (1 : Fin 2)) (j := 0) (by decide) (by decide)
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rwa [hd, pow_one] at h

/-- **Type `A₂`**: `T_0 T_1 (E_0) = E_1`, and the braid relation `T_0 T_1 T_0 = T_1 T_0 T_1`. -/
theorem typeA2_braidAut_braid (x : UhB k (CartanDatum.typeA 2) t) :
    braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 0
        (braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
          (E k (CartanDatum.typeA 2) t 0)) = E k (CartanDatum.typeA 2) t 1 ∧
      braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 0
          (braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
            (braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 0 x)) =
        braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
          (braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 0
            (braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1 x)) :=
  ⟨braidAut_braidAut_E Sl3Vector.isFiniteType_typeA_two ht (i := (0 : Fin 2)) (j := 1)
      (by decide) (by decide) (by decide),
    braidAut_braid_three Sl3Vector.isFiniteType_typeA_two ht (i := (0 : Fin 2)) (j := 1)
      (by decide) (by decide) (by decide) (by decide) x⟩

/-- **The inverse differs from `T_α`**: in type `A₂` the inverse of `T_1` sends `E_0` to
`E_0 E_1 - v⁻¹ E_1 E_0`, which differs from `T_1 (E_0) = E_1 E_0 - v⁻¹ E_0 E_1` in the vector
representation. -/
theorem typeA2_braidAut_symm_E_zero_ne :
    (braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1).symm
        (E k (CartanDatum.typeA 2) t 0) ≠
      braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
        (E k (CartanDatum.typeA 2) t 0) := by
  intro h1
  have hc : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rw [braidAut_symm_E_of_cartan_eq_neg_one Sl3Vector.isFiniteType_typeA_two ht
      (i := (1 : Fin 2)) (j := 0) (by decide) hc,
    braidAut_E_of_cartan_eq_neg_one Sl3Vector.isFiniteType_typeA_two ht
      (i := (1 : Fin 2)) (j := 0) (by decide) hc, hd, pow_one] at h1
  have h2 := congrArg (vectorRepA2 k t) h1
  simp only [map_sub, map_mul, map_smul, vectorRepA2_E_zero, vectorRepA2_E_one] at h2
  have h3 := congrFun (congrFun h2 0) 2
  simp [Matrix.mul_apply, Matrix.single] at h3
  have hq : constantCoeff ((q k t : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact q_coeff_zero k t
  have hqi := congrArg constantCoeff (Units.mul_inv (q k t))
  rw [map_mul, hq, one_mul, map_one] at hqi
  have h4 := congrArg constantCoeff h3
  rw [map_one, map_neg, hqi] at h4
  have : CharZero k := algebraRat.charZero k
  norm_num at h4

/-- **The inverse has not Lusztig's values**: in type `A₂` the inverse of `T_1` and `T_1` have
different values on `E_0`. -/
theorem typeA2_not_isBraidAut_symm :
    ¬ IsBraidAut k (CartanDatum.typeA 2) t 1
      (braidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1).symm :=
  fun h => typeA2_braidAut_symm_E_zero_ne ht ((h.2.2.2.1 0 (by decide)).trans
    ((isBraidAut_braidAut Sl3Vector.isFiniteType_typeA_two ht 1).2.2.2.1 0 (by decide)).symm)

/-- **Type `A₂` over `k(v)`**: `T_1 (E_0) = E_1 E_0 - v⁻¹ E_0 E_1` in `𝒰`. -/
theorem typeA2_rationalBraidAut_one_E_zero :
    rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
        (rationalE k (CartanDatum.typeA 2) t 0) =
      rationalE k (CartanDatum.typeA 2) t 1 * rationalE k (CartanDatum.typeA 2) t 0 -
        (((rationalParameter k t)⁻¹ : (rationalField k t)ˣ) : rationalField k t) •
          (rationalE k (CartanDatum.typeA 2) t 0 * rationalE k (CartanDatum.typeA 2) t 1) := by
  have h := rationalBraidAut_E_of_cartan_eq_neg_one Sl3Vector.isFiniteType_typeA_two ht
    (i := (1 : Fin 2)) (j := 0) (by decide) (by decide)
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rwa [hd, pow_one] at h

/-- **Type `A₂` over `k(v)`**: `T_1 (F_0) = F_0 F_1 - v F_1 F_0` in `𝒰`. -/
theorem typeA2_rationalBraidAut_one_F_zero :
    rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
        (rationalF k (CartanDatum.typeA 2) t 0) =
      rationalF k (CartanDatum.typeA 2) t 0 * rationalF k (CartanDatum.typeA 2) t 1 -
        ((rationalParameter k t : (rationalField k t)ˣ) : rationalField k t) •
          (rationalF k (CartanDatum.typeA 2) t 1 * rationalF k (CartanDatum.typeA 2) t 0) := by
  have h := rationalBraidAut_F_of_cartan_eq_neg_one Sl3Vector.isFiniteType_typeA_two ht
    (i := (1 : Fin 2)) (j := 0) (by decide) (by decide)
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rwa [hd, pow_one] at h

/-- **Type `A₂` over `k(v)`**: `T_0 T_1 (E_0) = E_1` in `𝒰`, and the braid relation
`T_0 T_1 T_0 = T_1 T_0 T_1` on `𝒰`. -/
theorem typeA2_rationalBraidAut_braid (x : rationalForm k (CartanDatum.typeA 2) t) :
    rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 0
        (rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
          (rationalE k (CartanDatum.typeA 2) t 0)) = rationalE k (CartanDatum.typeA 2) t 1 ∧
      rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 0
          (rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
            (rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 0
              x)) =
        rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
          (rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 0
            (rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1
              x)) :=
  ⟨rationalBraidAut_rationalBraidAut_E Sl3Vector.isFiniteType_typeA_two ht (i := (0 : Fin 2))
      (j := 1) (by decide) (by decide) (by decide),
    rationalBraidAut_braid_three Sl3Vector.isFiniteType_typeA_two ht (i := (0 : Fin 2)) (j := 1)
      (by decide) (by decide) (by decide) (by decide) x⟩

/-- **The inverse has not Lusztig's values on `𝒰`**: in type `A₂` the inverse of `T_1` and `T_1`
have different values on `E_0`, because they have in `U_h(𝔤)`. -/
theorem typeA2_not_isRationalBraidAut_symm :
    ¬ IsRationalBraidAut k (CartanDatum.typeA 2) t 1
      (rationalBraidAut k (CartanDatum.typeA 2) t Sl3Vector.isFiniteType_typeA_two ht 1).symm := by
  intro h
  have h1 := congrArg Subtype.val ((h.2.2.2.1 0 (by decide)).trans
    ((isRationalBraidAut_rationalBraidAut Sl3Vector.isFiniteType_typeA_two ht 1).2.2.2.1 0
      (by decide)).symm)
  rw [coe_rationalBraidAut_symm, coe_rationalBraidAut, coe_rationalE, Hadic.fracMap_fracMk,
    Hadic.fracMap_fracMk] at h1
  exact typeA2_braidAut_symm_E_zero_ne ht (fracMk_injective Sl3Vector.isFiniteType_typeA_two ht h1)

end TypeA2

end BraidAutomorphismSanity

end QuantumGroup
