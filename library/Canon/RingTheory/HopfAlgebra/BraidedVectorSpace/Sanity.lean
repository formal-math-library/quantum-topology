import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace
import Canon.Models.TypeACubeRoot

open TensorProduct BraidedVectorSpace

section Helpers

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V]

/-- The flip `x ⊗ y ↦ y ⊗ x` as a braided vector space. -/
noncomputable def flipBraided : BraidedVectorSpace k V where
  braiding := TensorProduct.comm k V V
  braid_eq := TensorProduct.ext_threefold fun x y z => by
    simp [braidingOneTwo, braidingTwoThree]

/-- The braiding `c = -id` as a braided vector space. -/
noncomputable def negBraided : BraidedVectorSpace k V where
  braiding := LinearEquiv.neg k
  braid_eq := TensorProduct.ext_threefold fun x y z => by
    simp [braidingOneTwo, braidingTwoThree, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

end Helpers

/-- `c = g ⊗ id`, for `g` the swap of the coordinates of `ℚ²`, violates the braid equation. -/
theorem not_exists_braiding_swap_tmul_id :
    ¬ ∃ B : BraidedVectorSpace ℚ (Fin 2 →₀ ℚ),
      B.braiding = TensorProduct.congr (Finsupp.domLCongr (Equiv.swap (0 : Fin 2) 1))
        (LinearEquiv.refl ℚ (Fin 2 →₀ ℚ)) := by
  rintro ⟨B, hB⟩
  have h := LinearMap.congr_fun B.braid_eq
    ((Finsupp.single 0 1 ⊗ₜ[ℚ] Finsupp.single 0 1) ⊗ₜ[ℚ] Finsupp.single (0 : Fin 2) (1 : ℚ))
  simp [hB, braidingOneTwo, braidingTwoThree] at h
  have h2 := congrArg (fun t => finsuppTensorFinsupp' ℚ (Fin 2 × Fin 2) (Fin 2)
    ((finsuppTensorFinsupp' ℚ (Fin 2) (Fin 2)).toLinearMap.rTensor _ t)) h
  simp [Finsupp.single_eq_single_iff] at h2

/-- The flip is a symmetry: of Hecke type with label `1`. -/
theorem flipBraided_isSymmetry (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    (flipBraided k V).IsSymmetry :=
  ⟨one_ne_zero, TensorProduct.ext' fun x y => by simp [flipBraided, add_comm]⟩

/-- `c = -id` is of Hecke type with every nonzero label `q`. -/
theorem negBraided_isHeckeType {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {q : k}
    (hq : q ≠ 0) : (negBraided k V).IsHeckeType q :=
  ⟨hq, TensorProduct.ext' fun x y => by simp [negBraided]⟩

/-- The label `0` is excluded: `c = -id` satisfies `(c - 0)(c + 1) = 0` but is not of Hecke type
with label `0`. -/
theorem not_negBraided_isHeckeType_zero (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    ¬ (negBraided k V).IsHeckeType 0 :=
  fun h => h.1 rfl

/-- If `(V, c)` is of Hecke type with label `q` and `c x = a x`, then `(a - q)(a + 1) x = 0`. -/
theorem IsHeckeType.smul_eq_zero {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {B : BraidedVectorSpace k V} {q a : k} (h : B.IsHeckeType q) {x : V ⊗[k] V}
    (hx : B.braiding x = a • x) : ((a - q) * (a + 1)) • x = 0 := by
  have h2 := LinearMap.congr_fun h.2 x
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearEquiv.coe_coe, hx,
    Module.End.one_apply, LinearMap.sub_apply, map_add, map_smul, Module.algebraMap_end_apply,
    LinearMap.zero_apply] at h2
  rw [← h2]
  module

/-- The quantum line `V_1` of type `A_1` is not a symmetry: `c = q · id` with `q` of order
`N > 2`, so `(c - 1)(c + 1) = (q² - 1) · id ≠ 0` although the label `1` is nonzero. -/
theorem not_typeA_one_isSymmetry {k : Type*} [Field k] (d : TypeAData k 1) :
    ¬ (typeA d).IsSymmetry := by
  intro h
  have hc : (typeA d).braiding (Finsupp.single 0 1 ⊗ₜ Finsupp.single 0 1) =
      (d.q : k) • (Finsupp.single 0 1 ⊗ₜ Finsupp.single (0 : Fin 1) (1 : k)) := by
    simp [typeA, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul, -Finsupp.smul_single,
      d.scalar_self]
  have hne : Finsupp.single (0 : Fin 1) (1 : k) ⊗ₜ[k] Finsupp.single (0 : Fin 1) (1 : k) ≠ 0 := by
    intro h0
    have := congrArg (finsuppTensorFinsupp' k (Fin 1) (Fin 1)) h0
    simp at this
  have hq2 := (smul_eq_zero_iff_left hne).1 (IsHeckeType.smul_eq_zero h hc)
  have hsq : d.q ^ 2 = 1 := by
    ext
    push_cast
    linear_combination hq2
  have := Nat.le_of_dvd two_pos ((d.isPrimitiveRoot.pow_eq_one_iff_dvd 2).1 hsq)
  have := d.two_lt_order
  omega

/-- The braiding of type `A_n` is `c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i`. -/
theorem typeA_braiding_single {k : Type*} [Field k] {n : ℕ} (d : TypeAData k n) (i j : Fin n) :
    (typeA d).braiding (Finsupp.single i 1 ⊗ₜ Finsupp.single j 1) =
      (d.scalar i j : k) • (Finsupp.single j 1 ⊗ₜ Finsupp.single i 1) := by
  simp [typeA, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul, -Finsupp.smul_single]

/-- For `n = 1`, `V_1` is the quantum line: `c(x_1 ⊗ x_1) = q x_1 ⊗ x_1`. -/
theorem typeA_one {k : Type*} [Field k] (d : TypeAData k 1) :
    (typeA d).braiding (Finsupp.single 0 1 ⊗ₜ Finsupp.single 0 1) =
      (d.q : k) • (Finsupp.single 0 1 ⊗ₜ Finsupp.single 0 1) := by
  rw [typeA_braiding_single, d.scalar_self]

namespace BraidGroup

/-- `τ_1 = toPerm 2 σ_1` is the transposition `(0 1)` of `Fin 2`. -/
theorem toPerm_two_sigma : toPerm 2 (sigma 0) = Equiv.swap 0 1 := by
  simp only [toPerm, sigma, CoxeterMatrix.braidGenerator]
  rfl

/-- The Matsumoto section sends the identity to the trivial braid: the reduced word of `1` is
empty. -/
theorem matsumotoSection_one (n : ℕ) : matsumotoSection (1 : Equiv.Perm (Fin n)) = 1 := by
  have h : permWord (1 : Equiv.Perm (Fin n)) = [] := by
    simp only [permWord, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, List.range_eq_nil,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _ x _ hx
    simp only [Equiv.Perm.one_apply] at hx
    exact lt_asymm hx.1 hx.2
  rw [matsumotoSection, inv_one, permBraid, h, List.map_nil, List.prod_nil]

/-- The Matsumoto section sends the transposition `τ_1 ∈ S_2` to the generator `σ_1 ∈ B_2`. -/
theorem matsumotoSection_two : matsumotoSection (toPerm 2 (sigma 0)) = sigma 0 := by
  have h : permWord (Equiv.swap (0 : Fin 2) 1) = [0] := by decide
  rw [matsumotoSection, toPerm_two_sigma, Equiv.swap_inv, permBraid, h]
  rfl

/-- `S_0 = 1`. -/
theorem quantumSymmetrizer_zero (k : Type*) [CommRing k] : quantumSymmetrizer k 0 = 1 := by
  rw [quantumSymmetrizer, Fintype.sum_subsingleton _ 1, matsumotoSection_one, map_one]

/-- `S_2 = 1 + σ_1` in `k B_2`. -/
theorem quantumSymmetrizer_two (k : Type*) [CommRing k] :
    quantumSymmetrizer k 2 = 1 + MonoidAlgebra.of k _ (sigma 0) := by
  rw [quantumSymmetrizer,
    (by decide : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1}),
    Finset.sum_pair (by decide), matsumotoSection_one, ← toPerm_two_sigma, matsumotoSection_two,
    map_one]

/-- Every permutation of `Fin 2` is a `(1, 1)`-shuffle, so `S_{1,1} = S_2`. -/
theorem shuffleSum_one_one (k : Type*) [CommRing k] :
    shuffleSum k 1 1 = quantumSymmetrizer k 2 := by
  rw [shuffleSum, quantumSymmetrizer, (by decide : shuffles 1 1 = Finset.univ)]
  all_goals exact Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl

/-- The only `(2, 0)`-shuffle is the identity, so `S_{2,0} = 1`. -/
theorem shuffleSum_two_zero (k : Type*) [CommRing k] : shuffleSum k 2 0 = 1 := by
  rw [shuffleSum, (by decide : shuffles 2 0 = {1}), Finset.sum_singleton]
  simp only [inv_one, matsumotoSection_one, map_one]

/-- `S_{1,2} = 1 + σ_1 + σ_1 σ_2` in `ℚ B_3` (source indexing): the three summands are `s(ω⁻¹)`
for the shuffles `ω = 1`, `(0 1)` and `0 ↦ 2, 1 ↦ 0, 2 ↦ 1`. The last term is `σ_1 σ_2`, not
`σ_2 σ_1`. -/
theorem shuffleSum_one_two :
    shuffleSum ℚ 1 2 = 1 + MonoidAlgebra.of ℚ _ (sigma 0) +
      MonoidAlgebra.of ℚ _ (sigma 0 * sigma 1) := by
  have h1 : permWord (Equiv.swap (0 : Fin (1 + 2)) 1) = [0] := by decide
  have h2 : permWord (finRotate (1 + 2)).symm = [0, 1] := by decide
  rw [shuffleSum, (by decide : shuffles 1 2 = {1, Equiv.swap 0 1, (finRotate (1 + 2)).symm}),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    inv_one, matsumotoSection_one, map_one, matsumotoSection, matsumotoSection, inv_inv, inv_inv,
    permBraid, permBraid, h1, h2, add_assoc]
  rfl

/-- `S_3 = (S_2 ⊗ 1) · S_{2,1}` in `ℚ B_3`, with `S_2 ⊗ 1 = 1 + σ_1` on the first two strands:
both sides are `1 + σ_1 + σ_2 + σ_1 σ_2 + σ_2 σ_1 + σ_1 σ_2 σ_1` (source indexing). -/
theorem quantumSymmetrizer_three_eq_mul_shuffleSum :
    quantumSymmetrizer ℚ (2 + 1) = (1 + MonoidAlgebra.of ℚ _ (sigma 0)) * shuffleSum ℚ 2 1 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (2 + 1)))) = {1, Equiv.swap 0 1,
      Equiv.swap 1 2, finRotate (2 + 1), (finRotate (2 + 1)).symm, Equiv.swap 0 2} := by decide
  have w0 : permWord (1 : Equiv.Perm (Fin (2 + 1)))⁻¹ = [] := by decide
  have w1 : permWord (Equiv.swap (0 : Fin (2 + 1)) 1)⁻¹ = [0] := by decide
  have w2 : permWord (Equiv.swap (1 : Fin (2 + 1)) 2)⁻¹ = [1] := by decide
  have w3 : permWord (finRotate (2 + 1))⁻¹ = [0, 1] := by decide
  have w4 : permWord (finRotate (2 + 1)).symm⁻¹ = [1, 0] := by decide
  have w5 : permWord (Equiv.swap (0 : Fin (2 + 1)) 2)⁻¹ = [0, 1, 0] := by decide
  have v0 : permWord (1 : Equiv.Perm (Fin (2 + 1))) = [] := by decide
  have v1 : permWord (Equiv.swap (1 : Fin (2 + 1)) 2) = [1] := by decide
  have v2 : permWord (finRotate (2 + 1)) = [1, 0] := by decide
  have s0 : sigmaOfNat (n := 2 + 1) 0 = sigma 0 := by
    rw [sigmaOfNat, dif_pos (by decide)]
    rfl
  have s1 : sigmaOfNat (n := 2 + 1) 1 = sigma 1 := by
    rw [sigmaOfNat, dif_pos (by decide)]
    rfl
  have hS : shuffleSum ℚ 2 1 = 1 + MonoidAlgebra.of ℚ _ (sigma 1) +
      MonoidAlgebra.of ℚ _ (sigma 1 * sigma 0) := by
    rw [shuffleSum, (by decide : shuffles 2 1 = {1, Equiv.swap 1 2, finRotate (2 + 1)}),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      matsumotoSection, matsumotoSection, matsumotoSection, inv_inv, inv_inv, inv_inv,
      permBraid, permBraid, permBraid, v0, v1, v2]
    simp only [List.map_nil, List.map_cons, List.prod_nil, List.prod_cons, mul_one, s0, s1,
      map_one, add_assoc]
  have hQ : quantumSymmetrizer ℚ (2 + 1) = 1 + MonoidAlgebra.of ℚ _ (sigma 0) +
      MonoidAlgebra.of ℚ _ (sigma 1) + MonoidAlgebra.of ℚ _ (sigma 0 * sigma 1) +
      MonoidAlgebra.of ℚ _ (sigma 1 * sigma 0) +
      MonoidAlgebra.of ℚ _ (sigma 0 * (sigma 1 * sigma 0)) := by
    rw [quantumSymmetrizer, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, matsumotoSection, matsumotoSection, matsumotoSection,
      matsumotoSection, matsumotoSection, matsumotoSection, permBraid, permBraid, permBraid,
      permBraid, permBraid, permBraid, w0, w1, w2, w3, w4, w5]
    simp only [List.map_nil, List.map_cons, List.prod_nil, List.prod_cons, mul_one, s0, s1,
      map_one, add_assoc]
  rw [hQ, hS]
  simp only [mul_add, add_mul, one_mul, mul_one, ← map_mul]
  abel

end BraidGroup

namespace HeckeAlgebraTypeA

/-- The quadratic relation `(T_i - q)(T_i + 1) = 0` holds in `H_q(n)`. -/
theorem T_quadratic {k : Type*} [CommRing k] {q : k} {n : ℕ} (i : Fin (n - 1)) :
    (T i - algebraMap k (HeckeAlgebraTypeA k q n) q) * (T i + 1) = 0 := by
  have h := RingQuot.mkAlgHom_rel k
    (s := fun a b : MonoidAlgebra k (BraidGroup n) => ∃ i : Fin (n - 1),
      a = (MonoidAlgebra.of k _ (BraidGroup.sigma i) - algebraMap k _ q) *
        (MonoidAlgebra.of k _ (BraidGroup.sigma i) + 1) ∧ b = 0) ⟨i, rfl, rfl⟩
  rw [map_zero, map_mul, map_sub, map_add, map_one, AlgHom.commutes] at h
  exact h

/-- At `q = 1` the Hecke algebra maps to `k[S_n]` by `T_i ↦ τ_i` (the quadratic relation becomes
`τ_i² = 1`). -/
theorem exists_algHom_one_toPerm (k : Type*) [CommRing k] (n : ℕ) :
    ∃ f : HeckeAlgebraTypeA k 1 n →ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin n)),
      ∀ i, f (T i) = MonoidAlgebra.of k _ (BraidGroup.toPerm n (BraidGroup.sigma i)) := by
  refine ⟨RingQuot.liftAlgHom k ⟨MonoidAlgebra.lift k (MonoidAlgebra k (Equiv.Perm (Fin n)))
    (BraidGroup n) ((MonoidAlgebra.of k _).comp (BraidGroup.toPerm n)), ?_⟩, fun i => ?_⟩
  · rintro _ _ ⟨i, rfl, rfl⟩
    have hsq : MonoidAlgebra.of k _ (BraidGroup.toPerm n (BraidGroup.sigma i)) *
        MonoidAlgebra.of k _ (BraidGroup.toPerm n (BraidGroup.sigma i)) = 1 := by
      have hτ : BraidGroup.toPerm n (BraidGroup.sigma i) * BraidGroup.toPerm n (BraidGroup.sigma i)
          = 1 := by
        rw [show BraidGroup.toPerm n (BraidGroup.sigma i) =
          Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ from PresentedGroup.toGroup.of _]
        exact Equiv.swap_mul_self _ _
      rw [← map_mul, hτ, map_one]
    simp only [map_mul, map_sub, map_add, map_one, map_zero, MonoidAlgebra.lift_of,
      MonoidHom.coe_comp, Function.comp_apply, sub_mul, mul_add, one_mul, mul_one, hsq]
    abel
  · rw [T, RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of]
    rfl

/-- At `q = 1` and `n = 2` the map `T_1 ↦ τ_1` is an isomorphism `H_1(2) ≃ k[S_2]`: the inverse
sends `1 ↦ 1` and `τ_1 ↦ T_1`, which is multiplicative because `T_1² = 1`. -/
theorem exists_algEquiv_one_two_toPerm (k : Type*) [CommRing k] :
    ∃ f : HeckeAlgebraTypeA k 1 2 ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 2)),
      ∀ i, f (T i) = MonoidAlgebra.of k _ (BraidGroup.toPerm 2 (BraidGroup.sigma i)) := by
  obtain ⟨f, hf⟩ := exists_algHom_one_toPerm k 2
  have hT : (T 0 : HeckeAlgebraTypeA k 1 2) * T 0 = 1 := by
    have h := T_quadratic (k := k) (q := 1) (n := 2) 0
    simp only [map_one] at h
    calc (T 0 : HeckeAlgebraTypeA k 1 2) * T 0 = (T 0 - 1) * (T 0 + 1) + 1 := by
          simp only [sub_mul, mul_add, one_mul, mul_one]; abel
      _ = 1 := by rw [h, zero_add]
  have hperm : ∀ ω : Equiv.Perm (Fin 2), ω = 1 ∨ ω = Equiv.swap 0 1 := by decide
  let φ : Equiv.Perm (Fin 2) →* HeckeAlgebraTypeA k 1 2 :=
    { toFun := fun ω => if ω = 1 then 1 else T 0
      map_one' := if_pos rfl
      map_mul' := fun a b => by
        rcases hperm a with rfl | rfl <;> rcases hperm b with rfl | rfl <;>
          simp [hT, Equiv.swap_mul_self] }
  have hφ : φ (Equiv.swap 0 1) = T 0 := by
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk]
    exact if_neg (by decide)
  let g := MonoidAlgebra.lift k (HeckeAlgebraTypeA k 1 2) (Equiv.Perm (Fin 2)) φ
  have hsig : BraidGroup.toPerm 2 (BraidGroup.sigma 0) = Equiv.swap 0 1 :=
    BraidGroup.toPerm_two_sigma
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · refine MonoidAlgebra.algHom_ext (fun ω => ?_) (Subsingleton.elim _ _)
    rcases hperm ω with rfl | rfl
    · simp [g, φ, MonoidAlgebra.one_def]
    · simp [g, hφ, hf, hsig, MonoidAlgebra.of_apply]
  · refine RingQuot.ringQuot_ext' _ _ _ (MonoidAlgebra.algHom_ext' ?_ (Subsingleton.elim _ _))
    refine MonoidHom.ext fun b => congrArg Units.val (DFunLike.congr_fun
      (PresentedGroup.ext (rels := (CoxeterMatrix.A (2 - 1)).braidRelationsSet)
        (φ := MonoidHom.toHomUnits _) (ψ := MonoidHom.toHomUnits _) fun i => Units.ext ?_) b)
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    change g (f (T 0)) = T 0
    rw [hf, hsig, MonoidAlgebra.lift_of, hφ]

/-- The sign character: for every `q` there is a `k`-algebra map `H_q(n) → k` with `T_i ↦ -1`
(through `sign ∘ toPerm`; `(-1 - q)(-1 + 1) = 0`). -/
theorem exists_algHom_T_eq_neg_one (k : Type*) [CommRing k] (q : k) (n : ℕ) :
    ∃ χ : HeckeAlgebraTypeA k q n →ₐ[k] k, ∀ i, χ (T i) = -1 := by
  let f : BraidGroup n →* k := ((Int.castRingHom k : ℤ →+* k) : ℤ →* k).comp
    ((Units.coeHom ℤ).comp (Equiv.Perm.sign.comp (BraidGroup.toPerm n)))
  have hf : ∀ i, f (BraidGroup.sigma i) = -1 := by
    intro i
    simp only [f, MonoidHom.coe_comp, Function.comp_apply]
    rw [show BraidGroup.toPerm n (BraidGroup.sigma i) =
        Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ from PresentedGroup.toGroup.of _,
      Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    simp
  refine ⟨RingQuot.liftAlgHom k ⟨MonoidAlgebra.lift k k (BraidGroup n) f, ?_⟩, fun i => ?_⟩
  · rintro _ _ ⟨i, rfl, rfl⟩
    simp only [map_mul, map_sub, map_add, map_one, map_zero, MonoidAlgebra.lift_of, hf,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, neg_add_cancel, mul_zero]
  · rw [T, RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of, hf]

/-- The trivial character: for a unit `q` there is a `k`-algebra map `H_q(n) → k` with `T_i ↦ q`
(`(q - q)(q + 1) = 0`). -/
theorem exists_algHom_T_eq_of_isUnit {k : Type*} [CommRing k] {q : k} (hq : IsUnit q) (n : ℕ) :
    ∃ χ : HeckeAlgebraTypeA k q n →ₐ[k] k, ∀ i, χ (T i) = q := by
  let g : BraidGroup n →* kˣ := PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => hq.unit) <| by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
      map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of, mul_inv_eq_one]
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, (CoxeterMatrix.A (n - 1)).symmetric j i,
      List.map_const', List.map_const', List.prod_replicate, List.prod_replicate,
      CoxeterSystem.length_alternatingWord, CoxeterSystem.length_alternatingWord]
  let f : BraidGroup n →* k := (Units.coeHom k).comp g
  have hf : ∀ i, f (BraidGroup.sigma i) = q := fun i => by
    have hg : g (BraidGroup.sigma i) = hq.unit := PresentedGroup.toGroup.of _
    rw [MonoidHom.comp_apply, hg, Units.coeHom_apply, IsUnit.unit_spec]
  refine ⟨RingQuot.liftAlgHom k ⟨MonoidAlgebra.lift k k (BraidGroup n) f, ?_⟩, fun i => ?_⟩
  · rintro _ _ ⟨i, rfl, rfl⟩
    simp only [map_mul, map_sub, map_add, map_one, map_zero, MonoidAlgebra.lift_of, hf,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self, zero_mul]
  · rw [T, RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of, hf]

/-- `H_2(2)` over `ℚ` does not collapse: `T_1 ≠ 1`, since the sign character sends `T_1` to `-1`. -/
theorem T_zero_ne_one : (T 0 : HeckeAlgebraTypeA ℚ 2 2) ≠ 1 := by
  obtain ⟨χ, hχ⟩ := exists_algHom_T_eq_neg_one ℚ 2 2
  intro h
  have := congrArg χ h
  rw [hχ, map_one] at this
  norm_num at this

/-- `T_1 ↦ 3` is not a character of `H_2(2)` over `ℚ`: it would need `(3 - 2)(3 + 1) = 0`. Without
the quadratic relation (in `ℚ B_2` itself) the character `σ_1 ↦ 3` exists. -/
theorem not_exists_algHom_T_eq_three : ¬ ∃ χ : HeckeAlgebraTypeA ℚ 2 2 →ₐ[ℚ] ℚ, χ (T 0) = 3 := by
  rintro ⟨χ, hχ⟩
  have h := congrArg χ (T_quadratic (k := ℚ) (q := 2) (n := 2) 0)
  simp only [map_mul, map_sub, map_add, map_one, map_zero, AlgHom.commutes, hχ,
    Algebra.algebraMap_self, RingHom.id_apply] at h
  norm_num at h

end HeckeAlgebraTypeA

namespace HopfAlgebraBraidedVectorSpaceFallback

open HeckeAlgebraTypeA

/-- `HeckeAlgebraTypeA ℚ 0 2` is not the fallback `RingQuot` with the empty relation. In the Hecke
algebra, `(T_1 - 0)(T_1 + 1) = 0`. In the fallback quotient the same element is nonzero, because
the trivial character `σ_1 ↦ 1` sends it to `(1 - 0)(1 + 1) = 2`. -/
theorem heckeAlgebraTypeA_two_ne_fallback :
    ((T 0 - algebraMap ℚ (HeckeAlgebraTypeA ℚ 0 2) 0) * (T 0 + 1) = 0) ∧
      RingQuot.mkAlgHom ℚ (fun _ _ : MonoidAlgebra ℚ (BraidGroup 2) => False)
        ((MonoidAlgebra.of ℚ _ (BraidGroup.sigma 0) - algebraMap ℚ _ 0) *
          (MonoidAlgebra.of ℚ _ (BraidGroup.sigma 0) + 1)) ≠ 0 := by
  refine ⟨T_quadratic 0, fun h => ?_⟩
  have h' := congrArg (RingQuot.liftAlgHom ℚ
    ⟨MonoidAlgebra.lift ℚ ℚ (BraidGroup 2) 1, fun _ _ hf => hf.elim⟩) h
  rw [RingQuot.liftAlgHom_mkAlgHom_apply] at h'
  simp only [map_mul, map_sub, map_add, map_one, map_zero, MonoidAlgebra.lift_of,
    MonoidHom.one_apply] at h'
  norm_num at h'

/-- `HeckeAlgebraTypeA.T` at `n = 2` is not the fallback `0`: the sign character sends `T_1` to
`-1 ≠ 0`. -/
theorem T_two_ne_fallback (q : ℚ) : (T 0 : HeckeAlgebraTypeA ℚ q 2) ≠ 0 := by
  obtain ⟨χ, hχ⟩ := exists_algHom_T_eq_neg_one ℚ q 2
  intro h
  have := congrArg χ h
  rw [hχ, map_zero] at this
  norm_num at this

end HopfAlgebraBraidedVectorSpaceFallback

namespace BraidedVectorSpaceSanity

open TypeACubeRoot

/-- The scalars of type `A_2` over `ℂ`: `N = 3`, `q = ζ = exp(2πi/3)`, `q_00 = q_11 = ζ`,
`q_01 = ζ⁻¹`, `q_10 = 1`. At `n = 2` no pair has `|i - j| ≥ 2`, so that clause is empty here.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §6.1, eq. (6.1), printed and pdf
pages 45–46, where the conditions on the scalars `q_ij` of type `A` are stated: the diagonal
clause, the clause for adjacent `i, j`, and the clause for `|i - j| ≥ 2`. -/
noncomputable def typeATwoData : TypeAData ℂ 2 where
  order := 3
  two_lt_order := by norm_num
  q := zeta
  isPrimitiveRoot := zeta_isPrimitiveRoot
  scalar := typeATwoScalar
  exists_pow_eq_one i j := ⟨3, by norm_num, typeATwoScalar_pow_three i j⟩
  scalar_self := typeATwoScalar_self
  scalar_mul_adjacent := typeATwoScalar_mul_adjacent
  scalar_mul_far := typeATwoScalar_mul_far

/-- Index fact behind the degenerate row of `typeATwoData`:
in `Fin 2` no pair `i, j` has `i + 1 < j`, so the clause `q_ij q_ji = 1` for `|i - j| ≥ 2` holds
vacuously; so `scalar_mul_far` is vacuous for every `TypeAData k 2`, `typeATwoData` included. -/
theorem typeATwoData_far_vacuous : ∀ i j : Fin 2, ¬ ((i : ℕ) + 1 < j) := by
  decide

/-- The scalars of type `A_3` over `ℂ`: `N = 3`, `q = ζ = exp(2πi/3)`, `q_ii = ζ`,
`q_01 = q_12 = ζ⁻¹`, `q_10 = q_21 = 1`, and for the far pair `q_02 = ζ`, `q_20 = ζ⁻¹`.
The source gives the family (6.1); this particular member is chosen here. The values
`q_10 = q_21 = 1`, `q_02 = ζ` are this file's choice inside the source's family.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §6.1, eq. (6.1), printed and pdf
pages 45–46, where the conditions on the scalars `q_ij` of type `A` are stated: the diagonal
clause, the clause for adjacent `i, j`, and the clause for `|i - j| ≥ 2`. -/
noncomputable def typeAThreeData : TypeAData ℂ 3 where
  order := 3
  two_lt_order := by norm_num
  q := zeta
  isPrimitiveRoot := zeta_isPrimitiveRoot
  scalar := typeAThreeScalar
  exists_pow_eq_one i j := ⟨3, by norm_num, typeAThreeScalar_pow_three i j⟩
  scalar_self := typeAThreeScalar_self
  scalar_mul_adjacent := typeAThreeScalar_mul_adjacent
  scalar_mul_far := typeAThreeScalar_mul_far

/-- Some values of `typeAThreeData` (unfolding of the definition; identification, not evidence):
`q = ζ = exp(2πi/3)`, `q_00 = ζ`, `q_01 = ζ⁻¹`, `q_10 = 1`,
`q_02 = ζ`, `q_20 = ζ⁻¹`. -/
theorem typeAThreeData_values :
    ((typeAThreeData.q : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) ∧
      typeAThreeData.scalar 0 0 = zeta ∧ typeAThreeData.scalar 0 1 = zeta⁻¹ ∧
      typeAThreeData.scalar 1 0 = 1 ∧ typeAThreeData.scalar 0 2 = zeta ∧
      typeAThreeData.scalar 2 0 = zeta⁻¹ := by
  refine ⟨coe_zeta, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [typeAThreeData, typeAThreeScalar]

/-- The source's identity (6.4) for every `d : TypeAData k 3`, for `i = 1`, `j = 3` (1-indexed):
`q_13 q_23 q_31 q_32 = q⁻¹`, i.e. `q_02 q_12 q_20 q_21 = q⁻¹` 0-indexed; it uses the far clause
`q_02 q_20 = 1` and the adjacent clause `q_12 q_21 = q⁻¹`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §6.1, eq. (6.4), printed and pdf
page 46, where this product identity is stated. -/
theorem typeAThree_prod_eq_inv {k : Type*} [Field k] (d : TypeAData k 3) :
    d.scalar 0 2 * d.scalar 1 2 * (d.scalar 2 0 * d.scalar 2 1) = d.q⁻¹ := by
  rw [mul_mul_mul_comm, d.scalar_mul_far 0 2 (by decide), d.scalar_mul_adjacent 1 2 (by decide),
    one_mul]

/-- The source's identity (6.5) for every `d : TypeAData k 3`, for `i = 1`, `j = 4` (1-indexed):
the product of all nine scalars `q_ij` is `q` (three diagonal factors `q`, two adjacent products
`q⁻¹`, one far product `1`).
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §6.1, eq. (6.5), printed and pdf
page 46: ⸢Bi,j = q.⸣. -/
theorem typeAThree_prod_all {k : Type*} [Field k] (d : TypeAData k 3) :
    ∏ i : Fin 3, ∏ j : Fin 3, d.scalar i j = d.q := by
  simp only [Fin.prod_univ_three]
  exact prod_nine_eq (d.scalar_self 0) (d.scalar_self 1) (d.scalar_self 2)
    (d.scalar_mul_adjacent 0 1 (by decide)) (d.scalar_mul_adjacent 1 2 (by decide))
    (d.scalar_mul_far 0 2 (by decide))

/-- The source's identity (6.4) at `typeAThreeData`, for `i = 1`, `j = 3` (1-indexed):
`q_13 q_23 q_31 q_32 = q⁻¹`, i.e. `q_02 q_12 q_20 q_21 = q⁻¹` 0-indexed; it uses the far clause
`q_02 q_20 = 1` and the adjacent clause `q_12 q_21 = q⁻¹`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §6.1, eq. (6.4), printed and pdf
page 46, where this product identity is stated. Holds of every `d : TypeAData k 3`; the proof
uses only the fields (`typeAThree_prod_eq_inv`). -/
theorem typeAThreeData_prod_eq_inv :
    typeAThreeData.scalar 0 2 * typeAThreeData.scalar 1 2 *
      (typeAThreeData.scalar 2 0 * typeAThreeData.scalar 2 1) = typeAThreeData.q⁻¹ :=
  typeAThree_prod_eq_inv typeAThreeData

/-- The source's identity (6.5) at `typeAThreeData`, for `i = 1`, `j = 4` (1-indexed): the
product of all nine scalars `q_ij` is `q` (three diagonal factors `q`, two adjacent products
`q⁻¹`, one far product `1`).
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §6.1, eq. (6.5), printed and pdf
page 46: ⸢Bi,j = q.⸣. Holds of every `d : TypeAData k 3`; the proof uses only the fields
(`typeAThree_prod_all`). -/
theorem typeAThreeData_prod_all :
    ∏ i : Fin 3, ∏ j : Fin 3, typeAThreeData.scalar i j = typeAThreeData.q :=
  typeAThree_prod_all typeAThreeData

/-- Separation from the degenerate `typeATwoData`: in `typeAThreeData` the far clause is in
earnest, for the pair `(0, 2)` with `q_02 = ζ ≠ 1` and `q_02 q_20 = 1`. Only `q_02 ≠ 1` is
particular to the term; the first conjunct is arithmetic and the third is the field
`scalar_mul_far`. -/
theorem typeAThreeData_far_ne_one :
    (0 : ℕ) + 1 < ((2 : Fin 3) : ℕ) ∧ typeAThreeData.scalar 0 2 ≠ 1 ∧
      typeAThreeData.scalar 0 2 * typeAThreeData.scalar 2 0 = 1 := by
  refine ⟨by decide, ?_, typeAThreeData.scalar_mul_far 0 2 (by decide)⟩
  change typeAThreeScalar 0 2 ≠ 1
  rw [typeAThreeScalar_zero_two]
  exact zeta_ne_one

/-- The braided vector space `V_2` of type `A_2` over `ℂ`: basis `x_0, x_1`, braiding
`c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i` with `q = ζ = exp(2πi/3)`, `q_01 = ζ⁻¹`, `q_10 = 1`.
At `N = 3`, `ζ⁻¹ = ζ²`, so `c² = ζ² · id`: `c` is `ζ` times a symmetry (argued, not formalized).
The source gives a family of such braidings; the member used here, including the value
`q_10 = 1`, is chosen in this file.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 1.1 (p. 5), which defines
braided vector spaces; the example of §1.2 (p. 6), which introduces braidings of diagonal type
`c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i`; and §6.1 (p. 46), which treats braidings of type `A_N`.
-/
noncomputable def typeATwoBraided : BraidedVectorSpace ℂ (Fin 2 →₀ ℂ) :=
  typeA typeATwoData

/-- What `typeATwoBraided` is: `c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i` on the basis `x_i = single i 1`. -/
theorem typeATwoBraided_braiding_single (i j : Fin 2) :
    typeATwoBraided.braiding (Finsupp.single i 1 ⊗ₜ Finsupp.single j 1) =
      ((typeATwoScalar i j : ℂˣ) : ℂ) • (Finsupp.single j 1 ⊗ₜ Finsupp.single i 1) :=
  typeA_braiding_single typeATwoData i j

/-- In `V_2`, `c(x_0 ⊗ x_1) = ζ⁻¹ x_1 ⊗ x_0`. -/
theorem typeATwoBraided_braiding_zero_one :
    typeATwoBraided.braiding (Finsupp.single 0 1 ⊗ₜ Finsupp.single 1 1) =
      ((zeta⁻¹ : ℂˣ) : ℂ) • (Finsupp.single 1 1 ⊗ₜ Finsupp.single (0 : Fin 2) (1 : ℂ)) := by
  rw [typeATwoBraided, typeA_braiding_single]
  simp [typeATwoData, typeATwoScalar]

/-- The source's first example after Definition 1.1 (p. 6; its first assertion there is the
equivalence with (1.3), which is not stated in this file), at `V_2`: there is a braided vector
space on `ℂ²` with `c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i`, and every linear isomorphism `c` of `ℂ² ⊗ ℂ²`
with this basis formula is a solution of the braid equation.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §1.2, p. 6, where a braiding given on
a basis by `c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i` is observed to satisfy the braid equation. -/
theorem typeATwoBraided_diagonal_braid_eq :
    (∃ B : BraidedVectorSpace ℂ (Fin 2 →₀ ℂ), ∀ i j : Fin 2,
      B.braiding (Finsupp.single i 1 ⊗ₜ Finsupp.single j 1) =
        ((typeATwoScalar i j : ℂˣ) : ℂ) • (Finsupp.single j 1 ⊗ₜ Finsupp.single i 1)) ∧
    ∀ c : (Fin 2 →₀ ℂ) ⊗[ℂ] (Fin 2 →₀ ℂ) ≃ₗ[ℂ] (Fin 2 →₀ ℂ) ⊗[ℂ] (Fin 2 →₀ ℂ),
      (∀ i j : Fin 2, c (Finsupp.single i 1 ⊗ₜ Finsupp.single j 1) =
        ((typeATwoScalar i j : ℂˣ) : ℂ) • (Finsupp.single j 1 ⊗ₜ Finsupp.single i 1)) →
      braidingOneTwo c.toLinearMap * braidingTwoThree c.toLinearMap *
          braidingOneTwo c.toLinearMap =
        braidingTwoThree c.toLinearMap * braidingOneTwo c.toLinearMap *
          braidingTwoThree c.toLinearMap := by
  refine ⟨⟨typeATwoBraided, typeATwoBraided_braiding_single⟩, fun c hc => ?_⟩
  have h : c = typeATwoBraided.braiding := LinearEquiv.toLinearMap_injective <|
    (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).ext fun p => by
      simp only [Module.Basis.tensorProduct_apply', Finsupp.coe_basisSingleOne,
        LinearEquiv.coe_coe, hc, typeATwoBraided_braiding_single]
  rw [h]
  exact typeATwoBraided.braid_eq

/-- `V_2` is not a symmetry: `c(x_0 ⊗ x_0) = ζ x_0 ⊗ x_0` and `(ζ - 1)(ζ + 1) ≠ 0`. -/
theorem not_typeATwoBraided_isSymmetry : ¬ typeATwoBraided.IsSymmetry := by
  intro h
  have hc := typeATwoBraided_braiding_single 0 0
  rw [typeATwoScalar_self] at hc
  have hne : Finsupp.single (0 : Fin 2) (1 : ℂ) ⊗ₜ[ℂ] Finsupp.single (0 : Fin 2) (1 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg (finsuppTensorFinsupp' ℂ (Fin 2) (Fin 2)) h0
    simp at this
  have hq2 := (smul_eq_zero_iff_left hne).1 (IsHeckeType.smul_eq_zero h hc)
  apply zeta_sq_ne_one
  ext
  push_cast
  linear_combination hq2

/-- Separation from the degenerate braidings on record: `V_2` is neither the flip nor `-id`,
both of which are symmetries. It does not separate `V_2` from `ζ • id`, `ζ •` flip or the quantum
line, none of which is a symmetry. -/
theorem typeATwoBraided_ne_flip_ne_neg :
    typeATwoBraided ≠ flipBraided ℂ (Fin 2 →₀ ℂ) ∧
      typeATwoBraided ≠ negBraided ℂ (Fin 2 →₀ ℂ) := by
  refine ⟨fun h => not_typeATwoBraided_isSymmetry ?_, fun h => not_typeATwoBraided_isSymmetry ?_⟩
  · rw [h]
    exact flipBraided_isSymmetry ℂ _
  · rw [h]
    exact negBraided_isHeckeType one_ne_zero

/-- The coordinate of `c(x_i ⊗ x_j)` at `x_l ⊗ x_m` in `V_n`, in the basis `x_l ⊗ x_m`: it is
`q_ij` if `(l, m) = (j, i)` and `0` otherwise. -/
theorem typeA_braiding_single_coord {k : Type*} [Field k] {n : ℕ} (d : TypeAData k n)
    (i j l m : Fin n) :
    finsuppTensorFinsupp' k (Fin n) (Fin n)
        ((typeA d).braiding (Finsupp.single i 1 ⊗ₜ Finsupp.single j 1)) (l, m) =
      if (j, i) = (l, m) then (d.scalar i j : k) else 0 := by
  rw [typeA_braiding_single, map_smul, finsuppTensorFinsupp'_single_tmul_single, mul_one,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `V_2` is not a scalar braiding: `c ≠ a · id` for every `a`, since
`c(x_0 ⊗ x_1) = ζ⁻¹ x_1 ⊗ x_0` has no component on `x_0 ⊗ x_1`. -/
theorem not_exists_typeATwoBraided_eq_smul_id :
    ¬ ∃ a : ℂ, typeATwoBraided.braiding.toLinearMap = a • LinearMap.id := by
  rintro ⟨a, h⟩
  have h1 := congrArg (fun t => finsuppTensorFinsupp' ℂ (Fin 2) (Fin 2) t (1, 0))
    (LinearMap.congr_fun h (Finsupp.single 0 1 ⊗ₜ Finsupp.single 1 1))
  simp only [LinearEquiv.coe_coe, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    Finsupp.smul_apply, finsuppTensorFinsupp'_single_tmul_single] at h1
  rw [typeATwoBraided, typeA_braiding_single_coord] at h1
  simp only [Fin.isValue, ↓reduceIte, mul_one, ne_eq, Prod.mk.injEq, one_ne_zero, zero_ne_one,
    and_self, not_false_eq_true, Finsupp.single_eq_of_ne, smul_eq_mul, mul_zero,
    Units.ne_zero] at h1

/-- `V_2` is not a scalar multiple of the flip: `c ≠ a · τ` for every `a`, since
`c(x_0 ⊗ x_0) = ζ x_0 ⊗ x_0` forces `a = ζ`, `c(x_1 ⊗ x_0) = x_0 ⊗ x_1` forces `a = 1`, and
`ζ ≠ 1`. -/
theorem not_exists_typeATwoBraided_eq_smul_flip :
    ¬ ∃ a : ℂ, typeATwoBraided.braiding.toLinearMap =
      a • (TensorProduct.comm ℂ (Fin 2 →₀ ℂ) (Fin 2 →₀ ℂ)).toLinearMap := by
  rintro ⟨a, h⟩
  have h0 := congrArg (fun t => finsuppTensorFinsupp' ℂ (Fin 2) (Fin 2) t (0, 0))
    (LinearMap.congr_fun h (Finsupp.single 0 1 ⊗ₜ Finsupp.single 0 1))
  have h1 := congrArg (fun t => finsuppTensorFinsupp' ℂ (Fin 2) (Fin 2) t (0, 1))
    (LinearMap.congr_fun h (Finsupp.single 1 1 ⊗ₜ Finsupp.single 0 1))
  simp only [LinearEquiv.coe_coe, LinearMap.smul_apply, TensorProduct.comm_tmul, map_smul,
    Finsupp.smul_apply, finsuppTensorFinsupp'_single_tmul_single] at h0 h1
  rw [typeATwoBraided, typeA_braiding_single_coord] at h0 h1
  simp only [typeATwoData, typeATwoScalar] at h0 h1
  apply zeta_ne_one
  ext
  simp only [↓reduceIte, Fin.isValue, mul_one, Finsupp.single_eq_same, smul_eq_mul, one_ne_zero,
    not_lt_zero, Units.val_one] at h0 h1
  rw [h0, ← h1, Units.val_one]

/-- The braided vector space `V_3` of type `A_3` over `ℂ`: basis `x_0, x_1, x_2`, braiding
`c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i` with the scalars `typeAThreeData`.
The particular scalars are chosen here. -/
noncomputable def typeAThreeBraided : BraidedVectorSpace ℂ (Fin 3 →₀ ℂ) :=
  typeA typeAThreeData

/-- In `V_3` the far scalar enters the braiding: `c(x_0 ⊗ x_2) = ζ x_2 ⊗ x_0`. -/
theorem typeAThreeBraided_braiding_zero_two :
    typeAThreeBraided.braiding (Finsupp.single 0 1 ⊗ₜ Finsupp.single 2 1) =
      ((zeta : ℂˣ) : ℂ) • (Finsupp.single 2 1 ⊗ₜ Finsupp.single (0 : Fin 3) (1 : ℂ)) := by
  rw [typeAThreeBraided, typeA_braiding_single]
  change ((typeAThreeScalar 0 2 : ℂˣ) : ℂ) • _ = _
  rw [typeAThreeScalar_zero_two]

/-- In `V_3`, `c²` is not scalar: `c²(x_0 ⊗ x_0) = ζ² x_0 ⊗ x_0` while
`c²(x_0 ⊗ x_2) = q_02 q_20 x_0 ⊗ x_2 = x_0 ⊗ x_2`, and `ζ² ≠ 1`. -/
theorem not_exists_typeAThreeBraided_sq_eq_smul_id :
    ¬ ∃ a : ℂ, typeAThreeBraided.braiding.toLinearMap * typeAThreeBraided.braiding.toLinearMap =
      a • LinearMap.id := by
  rintro ⟨a, h⟩
  have h0 := congrArg (fun t => finsuppTensorFinsupp' ℂ (Fin 3) (Fin 3) t (0, 0))
    (LinearMap.congr_fun h (Finsupp.single 0 1 ⊗ₜ Finsupp.single 0 1))
  have h2 := congrArg (fun t => finsuppTensorFinsupp' ℂ (Fin 3) (Fin 3) t (0, 2))
    (LinearMap.congr_fun h (Finsupp.single 0 1 ⊗ₜ Finsupp.single 2 1))
  simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, Finsupp.smul_apply, finsuppTensorFinsupp'_single_tmul_single] at h0 h2
  rw [typeAThreeBraided, typeA_braiding_single, map_smul, map_smul, Finsupp.smul_apply,
    typeA_braiding_single_coord] at h0 h2
  simp only [if_true, smul_eq_mul, Finsupp.single_eq_same, mul_one] at h0 h2
  have hf : ((typeAThreeData.scalar 0 2 : ℂˣ) : ℂ) * (typeAThreeData.scalar 2 0 : ℂˣ) = 1 := by
    rw [← Units.val_mul, typeAThreeData.scalar_mul_far 0 2 (by decide), Units.val_one]
  have hq : typeAThreeData.q = zeta := rfl
  rw [typeAThreeData.scalar_self 0, hq] at h0
  apply zeta_sq_ne_one
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  linear_combination h0 - h2 + hf

end BraidedVectorSpaceSanity

