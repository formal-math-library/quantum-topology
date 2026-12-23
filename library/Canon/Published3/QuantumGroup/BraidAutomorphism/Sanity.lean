/-
Tests for Lusztig's braid automorphisms of the quantized enveloping algebra of finite type.
-/
import Canon.Published3.QuantumGroup.BraidAutomorphism
import Canon.QuantumGroup.BraidAutomorphism
import Canon.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.GeneratorSeparation
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidInverse
import Canon.Lemmas.QuantumGroup.Sl3VectorModule
import Canon.Lemmas.QuantumGroup.UhBraid.BraidRelation
import Canon.Lemmas.RootSystem.RankOne

/-!
# Tests for the braid automorphisms `T_i` of `U_q(𝔤)`

* The automorphism has Lusztig's values on the generators, and an endomorphism with its values on
  the generators is equal to it.
* Values that are not part of the definition: `T_i (K_j) = K_j K_i^(-a_ij)`,
  `T_i (E_i F_i) = F_i E_i`, `T_i² (E_i) = K_i⁻¹ E_i K_i⁻¹`, the two-term values for `a_ij = -1`.
* The inverse is `σ T_i σ` for the anti-involution `σ` that fixes the `E_j`, `F_j` and inverts the
  `K_γ`, with the values `T_i⁻¹ (E_i) = -K_i⁻¹ F_i`, `T_i⁻¹ (F_i) = -E_i K_i`.
* Root vectors are the images of the generators under the automorphisms of words.
* The braid relations of length two and three in rank two, and `T_i T_j (E_i) = E_j` for
  `a_ij = a_ji = -1`.
* The comparison with the braid automorphism of the `h`-adic algebra `U_h(𝔤)`.
* Type `A₁`: `K_γ ↦ K_{-γ}`, `E ↦ -F K`, `F ↦ -K⁻¹ E`; the identity has not Lusztig's values.
* Type `A₂`: `T_1 (E_0) = E_1 E_0 - q⁻¹ E_0 E_1`; for the longest word `T_{w₀} (E_0) = -F_1 K_1`;
  the inverse of `T_1` has not Lusztig's values.
-/

namespace Published3.QuantumGroup.BraidAutomorphismSanity

open _root_.QuantumGroup Finsupp

section General

variable {I : Type*} [Fintype I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The braid automorphism has Lusztig's values on the generators. -/
theorem isBraidAut_braidAut (i : I) : IsBraidAut i (braidAut k q hC hq i) :=
  (existsUnique_isBraidAut hC hq i).choose_spec.1

/-- The braid automorphism is the braid operator built from the defining relations of `U_q(𝔤)`. -/
theorem braidAut_eq_braid [DecidableEq I] (i : I) :
    braidAut k q hC hq i = Uq.braid k q hC hq i := by
  refine (existsUnique_isBraidAut hC hq i).unique (isBraidAut_braidAut hC hq i)
    ⟨Uq.braid_K hC hq i, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [Uq.braid_E, Uq.braidE, if_pos rfl]
  · rw [Uq.braid_F, Uq.braidF, if_pos rfl]
  · rw [Uq.braid_E, Uq.braidE_eq_sum hq hj]
  · rw [Uq.braid_F, Uq.braidF_eq_sum hq hj]

/-- **Uniqueness among endomorphisms**: an algebra endomorphism of `U_q(𝔤)` that agrees with `T_i`
on the generators is `T_i`. -/
theorem eq_braidAut_of_generators (i : I)
    (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hE : ∀ j, φ (Uq.E k q _ j) = braidAut k q hC hq i (Uq.E k q _ j))
    (hF : ∀ j, φ (Uq.F k q _ j) = braidAut k q hC hq i (Uq.F k q _ j))
    (hK : ∀ μ, φ (Uq.K k q _ μ) = braidAut k q hC hq i (Uq.K k q _ μ))
    (x : Uq k q (RootDatum.rootLattice C)) : φ x = braidAut k q hC hq i x := by
  have h : φ = ((braidAut k q hC hq i : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] _) :
      Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) :=
    Uq.hom_ext hE hF hK
  rw [h]
  rfl

/-- `T_i (K_j) = K_j K_i^(-a_ij)`: the generator `K_{α_j}` goes to `K_{α_j} K_{-a_ij α_i}`. -/
theorem braidAut_K_single (i j : I) :
    braidAut k q hC hq i (Uq.K k q _ (single j 1)) =
      Uq.K k q _ (single j 1) * Uq.K k q _ (single i (-C.cartan i j)) := by
  rw [(isBraidAut_braidAut hC hq i).1, C.rootLatticeReflection_single, one_mul, sub_eq_add_neg,
    ← single_neg, Uq.K_mul_K]

/-- `T_i (K_i) = K_i⁻¹`. -/
theorem braidAut_K_self (i : I) (n : ℤ) :
    braidAut k q hC hq i (Uq.K k q _ (single i n)) = Uq.K k q _ (single i (-n)) := by
  rw [(isBraidAut_braidAut hC hq i).1, C.rootLatticeReflection_single_self]

/-- `T_i` exchanges the two products of `E_i` and `F_i`: `T_i (E_i F_i) = F_i E_i`. -/
theorem braidAut_E_mul_F (i : I) :
    braidAut k q hC hq i (Uq.E k q _ i * Uq.F k q _ i) = Uq.F k q _ i * Uq.E k q _ i := by
  rw [map_mul, (isBraidAut_braidAut hC hq i).2.1, (isBraidAut_braidAut hC hq i).2.2.1, neg_mul_neg,
    mul_assoc, ← mul_assoc (Uq.K k q _ (single i 1)), Uq.K_mul_K, ← single_add, add_neg_cancel,
    single_zero, Uq.K_zero, one_mul]

/-- The square of `T_i` is not the identity: `T_i (T_i (E_i)) = K_i⁻¹ E_i K_i⁻¹`. -/
theorem braidAut_braidAut_E_self (i : I) :
    braidAut k q hC hq i (braidAut k q hC hq i (Uq.E k q _ i)) =
      Uq.K k q _ (single i (-1)) * Uq.E k q _ i * Uq.K k q _ (single i (-1)) := by
  rw [(isBraidAut_braidAut hC hq i).2.1, map_neg, map_mul, (isBraidAut_braidAut hC hq i).2.2.1,
    braidAut_K_self, neg_mul, neg_neg]

/-- **The inverse**: `T_i⁻¹ = σ T_i σ`, where `σ` is the anti-involution of `U_q(𝔤)` that fixes the
`E_j`, `F_j` and inverts the `K_γ`. -/
theorem braidAut_symm_apply (i : I) (x : Uq k q (RootDatum.rootLattice C)) :
    (braidAut k q hC hq i).symm x =
      Uq.sigma k q _ (braidAut k q hC hq i (Uq.sigma k q _ x)) := by
  classical
  rw [braidAut_eq_braid, Uq.braid_symm_apply]

/-- `T_i⁻¹ (K_γ) = K_{s_i γ}`. -/
theorem braidAut_symm_K (i : I) (γ : I →₀ ℤ) :
    (braidAut k q hC hq i).symm (Uq.K k q _ γ) =
      Uq.K k q _ (C.rootLatticeReflection i γ) := by
  classical
  rw [braidAut_eq_braid, Uq.braid_symm_K]

/-- `T_i⁻¹ (E_i) = -K_i⁻¹ F_i`. -/
theorem braidAut_symm_E_self (i : I) :
    (braidAut k q hC hq i).symm (Uq.E k q _ i) =
      -(Uq.K k q _ (single i (-1)) * Uq.F k q _ i) := by
  classical
  rw [braidAut_eq_braid, Uq.braid_symm_E_self]

/-- `T_i⁻¹ (F_i) = -E_i K_i`. -/
theorem braidAut_symm_F_self (i : I) :
    (braidAut k q hC hq i).symm (Uq.F k q _ i) = -(Uq.E k q _ i * Uq.K k q _ (single i 1)) := by
  classical
  rw [braidAut_eq_braid, Uq.braid_symm_F_self]

/-- For `a_ij = -1` the value on `E_j` has two terms: `T_i (E_j) = E_i E_j - q_i⁻¹ E_j E_i`. -/
theorem braidAut_E_of_cartan_eq_neg_one {i j : I} (hj : j ≠ i) (h : C.cartan i j = -1) :
    braidAut k q hC hq i (Uq.E k q _ j) =
      Uq.E k q _ i * Uq.E k q _ j -
        (((q ^ C.d i)⁻¹ : kˣ) : k) • (Uq.E k q _ j * Uq.E k q _ i) := by
  rw [(isBraidAut_braidAut hC hq i).2.2.2.1 j hj, h]
  simp [Finset.sum_range_succ, dividedPower_zero, dividedPower_one, sub_eq_add_neg]

/-- For `a_ij = -1` the value on `F_j` has two terms: `T_i (F_j) = F_j F_i - q_i F_i F_j`. -/
theorem braidAut_F_of_cartan_eq_neg_one {i j : I} (hj : j ≠ i) (h : C.cartan i j = -1) :
    braidAut k q hC hq i (Uq.F k q _ j) =
      Uq.F k q _ j * Uq.F k q _ i -
        ((q ^ C.d i : kˣ) : k) • (Uq.F k q _ i * Uq.F k q _ j) := by
  rw [(isBraidAut_braidAut hC hq i).2.2.2.2 j hj, h]
  simp [Finset.sum_range_succ, dividedPower_zero, dividedPower_one, sub_eq_add_neg]

/-- `T_i (E_j) = E_j` when `a_ij = 0`. -/
theorem braidAut_E_of_cartan_eq_zero {i j : I} (hj : j ≠ i) (h : C.cartan i j = 0) :
    braidAut k q hC hq i (Uq.E k q _ j) = Uq.E k q _ j := by
  rw [(isBraidAut_braidAut hC hq i).2.2.2.1 j hj, h]
  simp [dividedPower_zero]

/-- `T_i (F_j) = F_j` when `a_ij = 0`. -/
theorem braidAut_F_of_cartan_eq_zero {i j : I} (hj : j ≠ i) (h : C.cartan i j = 0) :
    braidAut k q hC hq i (Uq.F k q _ j) = Uq.F k q _ j := by
  rw [(isBraidAut_braidAut hC hq i).2.2.2.2 j hj, h]
  simp [dividedPower_zero]

/-- `T_i T_j (E_i) = E_j` when `a_ij = a_ji = -1`. -/
theorem braidAut_braidAut_E {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) :
    braidAut k q hC hq i (braidAut k q hC hq j (Uq.E k q _ i)) = Uq.E k q _ j := by
  classical
  rw [braidAut_eq_braid, braidAut_eq_braid]
  exact Uq.braidHom_braidHom_E hC hq hji h h'

/-- `T_i T_j (F_i) = F_j` when `a_ij = a_ji = -1`. -/
theorem braidAut_braidAut_F {i j : I} (hji : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) :
    braidAut k q hC hq i (braidAut k q hC hq j (Uq.F k q _ i)) = Uq.F k q _ j := by
  classical
  rw [braidAut_eq_braid, braidAut_eq_braid]
  exact Uq.braidHom_braidHom_F hC hq hji h h'

/-- **The braid relation** `T_i T_j T_i = T_j T_i T_j`, for a Cartan datum of rank two with
`a_ij = a_ji = -1`. -/
theorem braidAut_braid_three {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (hl : ∀ l : I, l = i ∨ l = j)
    (x : Uq k q (RootDatum.rootLattice C)) :
    braidAut k q hC hq i (braidAut k q hC hq j (braidAut k q hC hq i x)) =
      braidAut k q hC hq j (braidAut k q hC hq i (braidAut k q hC hq j x)) := by
  classical
  simp only [braidAut_eq_braid]
  exact Uq.braidHom_braid_three hC hq hij h h' hl x

/-- **The braid relation** `T_i T_j = T_j T_i`, for a Cartan datum of rank two with
`a_ij = a_ji = 0`. -/
theorem braidAut_comm {i j : I} (hij : i ≠ j) (h : C.cartan i j = 0) (h' : C.cartan j i = 0)
    (hl : ∀ l : I, l = i ∨ l = j) (x : Uq k q (RootDatum.rootLattice C)) :
    braidAut k q hC hq i (braidAut k q hC hq j x) =
      braidAut k q hC hq j (braidAut k q hC hq i x) := by
  have hK : ∀ {a b : I}, C.cartan a b = 0 → ∀ n : ℤ,
      braidAut k q hC hq a (Uq.K k q _ (single b n)) = Uq.K k q _ (single b n) := by
    intro a b hab n
    rw [(isBraidAut_braidAut hC hq a).1, C.rootLatticeReflection_single, hab, mul_zero,
      single_zero, sub_zero]
  have key : ((braidAut k q hC hq i : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] _) :
        Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)).comp
        (braidAut k q hC hq j : Uq k q (RootDatum.rootLattice C) →ₐ[k] _) =
      ((braidAut k q hC hq j : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] _) :
        Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)).comp
        (braidAut k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _) := by
    refine Uq.hom_ext (fun l => ?_) (fun l => ?_) fun μ => ?_
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rcases hl l with rfl | rfl
      · rw [braidAut_E_of_cartan_eq_zero hC hq hij h', (isBraidAut_braidAut hC hq l).2.1, map_neg,
          map_mul, braidAut_F_of_cartan_eq_zero hC hq hij h', hK h']
      · rw [braidAut_E_of_cartan_eq_zero hC hq hij.symm h, (isBraidAut_braidAut hC hq l).2.1,
          map_neg, map_mul, braidAut_F_of_cartan_eq_zero hC hq hij.symm h, hK h]
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rcases hl l with rfl | rfl
      · rw [braidAut_F_of_cartan_eq_zero hC hq hij h', (isBraidAut_braidAut hC hq l).2.2.1, map_neg,
          map_mul, braidAut_E_of_cartan_eq_zero hC hq hij h', hK h']
      · rw [braidAut_F_of_cartan_eq_zero hC hq hij.symm h, (isBraidAut_braidAut hC hq l).2.2.1,
          map_neg, map_mul, braidAut_E_of_cartan_eq_zero hC hq hij.symm h, hK h]
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [(isBraidAut_braidAut hC hq j).1, (isBraidAut_braidAut hC hq i).1,
        (isBraidAut_braidAut hC hq i).1, (isBraidAut_braidAut hC hq j).1,
        C.rootLatticeReflection_braid_two h]
  exact DFunLike.congr_fun key x

/-- **Root vectors**: the root vectors `E_γ`, `F_γ` at position `r` of a word `w` are the images of
the generators of the letter at `r` under the automorphism of the word of the letters before. -/
theorem rootVector_eq_braidWordAut [DecidableEq I] (w : List I) (r : Fin w.length) :
    Uq.posRootVector k q C w r = braidWordAut k q hC hq (w.take r) (Uq.E k q _ (w.get r)) ∧
      Uq.negRootVector k q C w r = braidWordAut k q hC hq (w.take r) (Uq.F k q _ (w.get r)) := by
  have h : ∀ (u : List I) (x : Uq k q (RootDatum.rootLattice C)),
      braidWordAut k q hC hq u x = Uq.braidWord k q hC hq u x := by
    intro u x
    induction u generalizing x with
    | nil => rfl
    | cons i u ih =>
      rw [Uq.braidWord_cons, ← ih, ← braidAut_eq_braid]
      rfl
  exact ⟨(Uq.rootVectorE_eq_braidWord hC hq w r).trans (h _ _).symm,
    (Uq.rootVectorF_eq_braidWord hC hq w r).trans (h _ _).symm⟩

/-- The automorphism of the empty word is the identity, and that of `i :: w` is `T_i T_w`. -/
theorem braidWordAut_nil_cons (i : I) (w : List I) (x : Uq k q (RootDatum.rootLattice C)) :
    braidWordAut k q hC hq [] x = x ∧
      braidWordAut k q hC hq (i :: w) x = braidAut k q hC hq i (braidWordAut k q hC hq w x) :=
  ⟨rfl, rfl⟩

/-- The automorphism of a concatenation is the composite. -/
theorem braidWordAut_append (u w : List I) (x : Uq k q (RootDatum.rootLattice C)) :
    braidWordAut k q hC hq (u ++ w) x =
      braidWordAut k q hC hq u (braidWordAut k q hC hq w x) := by
  rw [braidWordAut, List.map_append, List.prod_append]
  rfl

/-- `T_w (K_γ) = K_{w γ}`, for the element `s_{i_1} ⋯ s_{i_r}` of the Weyl group that the word
spells. -/
theorem braidWordAut_K (w : List I) (γ : I →₀ ℤ) :
    braidWordAut k q hC hq w (Uq.K k q _ γ) = Uq.K k q _ (C.wordProd w γ) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [(braidWordAut_nil_cons hC hq i w _).2, ih, (isBraidAut_braidAut hC hq i).1]
    rfl

end General

section Formal

open PowerSeries TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)

/-- **The `h`-adic algebra.**  The comparison map from `U_q(𝔤)` over the field of fractions of
`k⟦X⟧`, at `q = e^{t h}`, to the extension of scalars of `U_h(𝔤)` intertwines the braid
automorphism of `U_q(𝔤)` with the one of `U_h(𝔤)`. -/
theorem fracMap_braidAut_ofUq (i : I)
    (x : Uq (FractionRing k⟦X⟧) (UhB.qFrac k t) (RootDatum.rootLattice C)) :
    Hadic.fracMap k
        ((UhB.braidAut k C t hC ht i : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t) :
          UhB k C t →ₐ[k⟦X⟧] UhB k C t)
        (UhB.ofUq k C t ht x) =
      UhB.ofUq k C t ht
        (braidAut (FractionRing k⟦X⟧) (UhB.qFrac k t) hC (UhB.qFrac_pow_ne_one k t ht) i x) := by
  have h1 : UhB.braidAut k C t hC ht i = UhB.braidEquiv k C t hC ht i :=
    (UhB.existsUnique_isBraidAut k C t hC ht i).unique
      (UhB.existsUnique_isBraidAut k C t hC ht i).choose_spec.1
      ⟨fun j => UhB.braidHom_H hC ht i j, UhB.braidHom_E_self hC ht i, UhB.braidHom_F_self hC ht i,
        fun _ hj => UhB.braidHom_E_of_ne hC ht hj, fun _ hj => UhB.braidHom_F_of_ne hC ht hj⟩
  have h2 : ((UhB.braidAut k C t hC ht i : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t) :
      UhB k C t →ₐ[k⟦X⟧] UhB k C t) = UhB.braidHom k C t hC ht i :=
    AlgHom.ext fun y => by rw [h1]; exact UhB.braidEquiv_apply hC ht i y
  rw [h2, UhB.fracMap_braidHom_ofUq, braidAut_eq_braid, Uq.braid_apply]

/-- **The rational form.**  On an element of the rational form of `U_h(𝔤)` that comes from
`U_q(𝔤)`, the braid automorphism of the rational form is the one of `U_q(𝔤)`. -/
theorem coe_rationalBraidAut_ofUq (i : I)
    (x : Uq (FractionRing k⟦X⟧) (UhB.qFrac k t) (RootDatum.rootLattice C))
    (y : UhB.rationalForm k C t)
    (hxy : (y : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) = UhB.ofUq k C t ht x) :
    ((UhB.rationalBraidAut k C t hC ht i y : UhB.rationalForm k C t) :
        FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) =
      UhB.ofUq k C t ht
        (braidAut (FractionRing k⟦X⟧) (UhB.qFrac k t) hC (UhB.qFrac_pow_ne_one k t ht) i x) := by
  have h1 : UhB.rationalBraidAut k C t hC ht i = UhB.rationalBraidEquiv k C t hC ht i :=
    (UhB.existsUnique_isRationalBraidAut k C t hC ht i).unique
      (UhB.existsUnique_isRationalBraidAut k C t hC ht i).choose_spec.1
      ⟨fun γ => UhB.rationalBraidEquiv_rootK hC ht i γ, UhB.rationalBraidEquiv_E_self hC ht i,
        UhB.rationalBraidEquiv_F_self hC ht i, fun _ hj => UhB.rationalBraidEquiv_E_of_ne hC ht hj,
        fun _ hj => UhB.rationalBraidEquiv_F_of_ne hC ht hj⟩
  rw [h1, UhB.coe_rationalBraidEquiv, hxy, UhB.fracMap_braidHom_ofUq, braidAut_eq_braid,
    Uq.braid_apply]

end Formal

section RankOne

variable {k : Type*} [Field k] {q : kˣ} (C : CartanDatum (Fin 1))
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- **Quantum `𝔰𝔩₂`.**  The braid automorphism sends `K_γ` to `K_{-γ}`, `E` to `-F K` and `F` to
`-K⁻¹ E`. -/
theorem rankOne_braidAut (γ : Fin 1 →₀ ℤ) :
    braidAut k q (CartanDatum.isFiniteType_fin_one C) hq 0 (Uq.K k q _ γ) = Uq.K k q _ (-γ) ∧
      braidAut k q (CartanDatum.isFiniteType_fin_one C) hq 0 (Uq.E k q _ 0) =
        -(Uq.F k q _ 0 * Uq.K k q _ (single 0 1)) ∧
      braidAut k q (CartanDatum.isFiniteType_fin_one C) hq 0 (Uq.F k q _ 0) =
        -(Uq.K k q _ (single 0 (-1)) * Uq.E k q _ 0) := by
  refine ⟨?_, (isBraidAut_braidAut _ hq 0).2.1, (isBraidAut_braidAut _ hq 0).2.2.1⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, γ = single 0 n :=
    ⟨γ 0, Finsupp.ext fun a => by rw [Fin.eq_zero a, single_eq_same]⟩
  rw [braidAut_K_self, single_neg]

include hq in
/-- **The identity has not Lusztig's values**: `E` is not `-F K`. -/
theorem rankOne_not_isBraidAut_refl :
    ¬ IsBraidAut (k := k) (q := q) (C := C) 0 AlgEquiv.refl := fun h =>
  Uq.E_ne_neg_F_mul_K_of_isFiniteType (CartanDatum.isFiniteType_fin_one C) hq 0 0 _ h.2.1

end RankOne

section TypeA2

variable {k : Type*} [Field k] {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- **Type `A₂`**: `T_1 (E_0) = E_1 E_0 - q⁻¹ E_0 E_1`. -/
theorem typeA2_braidAut_one_E_zero :
    braidAut k q Sl3Vector.isFiniteType_typeA_two hq 1
        (Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) =
      Uq.E k q _ 1 * Uq.E k q _ 0 - ((q⁻¹ : kˣ) : k) • (Uq.E k q _ 0 * Uq.E k q _ 1) := by
  have h := braidAut_E_of_cartan_eq_neg_one Sl3Vector.isFiniteType_typeA_two hq
    (i := (1 : Fin 2)) (j := 0) (by decide) (by decide)
  have hd : (CartanDatum.typeA 2).d 1 = 1 := rfl
  rwa [hd, pow_one] at h

/-- **Type `A₂`, the longest word**: the automorphism of the word `[0, 1, 0]` sends `E_0` to
`-F_1 K_1` and `E_1` to `-F_0 K_0`, because the longest element of the Weyl group exchanges the
simple roots up to sign. -/
theorem typeA2_braidWordAut_longest :
    braidWordAut k q Sl3Vector.isFiniteType_typeA_two hq [0, 1, 0]
          (Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) =
        -(Uq.F k q _ 1 * Uq.K k q _ (single 1 1)) ∧
      braidWordAut k q Sl3Vector.isFiniteType_typeA_two hq [0, 1, 0]
          (Uq.E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 1) =
        -(Uq.F k q _ 0 * Uq.K k q _ (single 0 1)) := by
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have e : ∀ x : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 2)),
      braidWordAut k q Sl3Vector.isFiniteType_typeA_two hq [0, 1, 0] x =
        braidAut k q Sl3Vector.isFiniteType_typeA_two hq 0
          (braidAut k q Sl3Vector.isFiniteType_typeA_two hq 1
            (braidAut k q Sl3Vector.isFiniteType_typeA_two hq 0 x)) := fun _ => rfl
  constructor
  · rw [e, (isBraidAut_braidAut Sl3Vector.isFiniteType_typeA_two hq 0).2.1, map_neg, map_mul,
      map_neg, map_mul, braidAut_braidAut_F _ hq (by decide) h01 h10,
      (isBraidAut_braidAut Sl3Vector.isFiniteType_typeA_two hq 1).1,
      (isBraidAut_braidAut Sl3Vector.isFiniteType_typeA_two hq 0).1]
    congr 3
    simp only [CartanDatum.rootLatticeReflection_single, map_sub, h01, h10, CartanDatum.cartan_diag]
    ext a
    fin_cases a <;> simp
  · rw [e, braidAut_braid_three Sl3Vector.isFiniteType_typeA_two hq (i := 0) (j := 1) (by decide)
      h01 h10 (by decide), (isBraidAut_braidAut Sl3Vector.isFiniteType_typeA_two hq 1).2.1, map_neg,
      map_mul, map_neg, map_mul, braidAut_braidAut_F _ hq (by decide) h10 h01,
      (isBraidAut_braidAut Sl3Vector.isFiniteType_typeA_two hq 0).1,
      (isBraidAut_braidAut Sl3Vector.isFiniteType_typeA_two hq 1).1]
    congr 3
    simp only [CartanDatum.rootLatticeReflection_single, map_sub, h01, h10, CartanDatum.cartan_diag]
    ext a
    fin_cases a <;> simp

/-- **The inverse has not Lusztig's values**: in type `A₂` the inverse of `T_1` sends `E_0` to
`E_0 E_1 - q⁻¹ E_1 E_0`, which is not `T_1 (E_0)`, as the vector representation shows. -/
theorem typeA2_not_isBraidAut_symm :
    ¬ IsBraidAut 1 (braidAut k q Sl3Vector.isFiniteType_typeA_two hq 1).symm := by
  intro h
  have h1 : (braidAut k q Sl3Vector.isFiniteType_typeA_two hq 1).symm =
      braidAut k q Sl3Vector.isFiniteType_typeA_two hq 1 :=
    (existsUnique_isBraidAut Sl3Vector.isFiniteType_typeA_two hq 1).unique h
      (isBraidAut_braidAut _ hq 1)
  have hq' : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
    intro h0
    refine hq 2 two_ne_zero ?_
    have h2 : q = q⁻¹ := Units.ext (sub_eq_zero.mp h0)
    rw [pow_two]
    nth_rewrite 2 [h2]
    exact mul_inv_cancel q
  have h2 := braidAut_symm_apply Sl3Vector.isFiniteType_typeA_two hq 1 (Uq.E k q _ 0)
  rw [h1, Uq.sigma_E, typeA2_braidAut_one_E_zero, map_sub, map_smul, Uq.sigma_mul, Uq.sigma_mul,
    Uq.sigma_E, Uq.sigma_E] at h2
  have h3 := congrFun (congrFun (congrArg (Sl3Vector.rep q hq') h2) 0) 2
  simp only [map_sub, map_smul, map_mul, Sl3Vector.rep_E, Sl3Vector.E_one_mul_E_zero] at h3
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Sl3Vector.E_zero_mul_E_one_apply] at h3
  simp only [Matrix.zero_apply, zero_sub, smul_eq_mul, mul_one, mul_zero, sub_zero] at h3
  refine hq 2 two_ne_zero (Units.ext ?_)
  have h4 : (q : k) = -1 := by
    have h5 : ((q⁻¹ : kˣ) : k) = -1 := by rw [← h3, neg_neg]
    have h6 := congrArg (fun x => (q : k) * x) h5
    simp only [Units.mul_inv, mul_neg, mul_one] at h6
    rw [h6, neg_neg]
  rw [Units.val_pow_eq_pow_val, h4]
  simp

end TypeA2

end Published3.QuantumGroup.BraidAutomorphismSanity
