import Canon.RepresentationTheory.Modular.AlcoveSign


namespace AlcoveSignWideRefinements

open RootPairing

def c2Pair : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)

theorem c2Pair_apply (x y : ℤ × ℤ) : c2Pair x y = x.1 * y.1 + x.2 * y.2 := rfl

theorem isPerfPair_c2Pair : c2Pair.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_bijective _ ⟨fun x y h => ?_, fun f => ?_⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [c2Pair_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(f (1, 0), f (0, 1)), LinearMap.ext fun y => ?_⟩
    have hy : y = y.1 • ((1 : ℤ), (0 : ℤ)) + y.2 • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
    conv_rhs => rw [hy, map_add, map_smul, map_smul]
    rw [c2Pair_apply, smul_eq_mul, smul_eq_mul]; ring

def c2Root : Fin 8 → ℤ × ℤ :=
  ![(2, 0), (0, 2), (1, 1), (1, -1), (-2, 0), (0, -2), (-1, -1), (-1, 1)]

def c2Coroot : Fin 8 → ℤ × ℤ :=
  ![(1, 0), (0, 1), (1, 1), (1, -1), (-1, 0), (0, -1), (-1, -1), (-1, 1)]

def c2Refl : Fin 8 → Fin 8 → Fin 8 :=
  ![![4, 1, 7, 6, 0, 5, 3, 2], ![0, 5, 3, 2, 4, 1, 7, 6], ![5, 4, 6, 3, 1, 0, 2, 7],
    ![1, 0, 2, 7, 5, 4, 6, 3], ![4, 1, 7, 6, 0, 5, 3, 2], ![0, 5, 3, 2, 4, 1, 7, 6],
    ![5, 4, 6, 3, 1, 0, 2, 7], ![1, 0, 2, 7, 5, 4, 6, 3]]

theorem c2Refl_involutive (i : Fin 8) : Function.Involutive (c2Refl i) := by
  have h : ∀ i j : Fin 8, c2Refl i (c2Refl i j) = j := by decide
  exact h i

def c2 : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := c2Pair
  isPerfPair_toLinearMap := isPerfPair_c2Pair
  root := ⟨c2Root, by decide⟩
  coroot := ⟨c2Coroot, by decide⟩
  root_coroot_two i := by rw [c2Pair_apply]; revert i; decide
  reflectionPerm i := (c2Refl_involutive i).toPerm
  reflectionPerm_root i j := by
    rw [Function.Embedding.coeFn_mk, c2Pair_apply]; revert i j; decide
  reflectionPerm_coroot i j := by
    rw [Function.Embedding.coeFn_mk, c2Pair_apply]; revert i j; decide

theorem c2_root (i : Fin 8) : c2.root i = c2Root i := rfl

theorem c2_coroot (i : Fin 8) : c2.coroot i = c2Coroot i := rfl

theorem c2_coroot' (i : Fin 8) (x : ℤ × ℤ) : c2.coroot' i x = c2Pair x (c2Coroot i) := rfl

theorem c2_reflectionPerm (i j : Fin 8) : c2.reflectionPerm i j = c2Refl i j := rfl

def c2CoeffA : Fin 8 → ℤ := ![2, 0, 1, 1, -2, 0, -1, -1]

def c2CoeffB : Fin 8 → ℤ := ![1, 1, 1, 0, -1, -1, -1, 0]

def c2Base : c2.Base where
  support := {3, 1}
  linearIndepOn_root := by
    rw [Finset.coe_pair, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c2_root, c2Root, Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    omega
  linearIndepOn_coroot := by
    rw [Finset.coe_pair, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c2_coroot, c2Coroot, Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    omega
  root_mem_or_neg_mem i := by
    rw [Finset.coe_pair, Set.image_pair, AddSubmonoid.mem_closure_pair,
      AddSubmonoid.mem_closure_pair, c2_root, c2_root, c2_root]
    fin_cases i
    · exact Or.inl ⟨2, 1, rfl⟩
    · exact Or.inl ⟨0, 1, rfl⟩
    · exact Or.inl ⟨1, 1, rfl⟩
    · exact Or.inl ⟨1, 0, rfl⟩
    · exact Or.inr ⟨2, 1, rfl⟩
    · exact Or.inr ⟨0, 1, rfl⟩
    · exact Or.inr ⟨1, 1, rfl⟩
    · exact Or.inr ⟨1, 0, rfl⟩
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_pair, Set.image_pair, AddSubmonoid.mem_closure_pair,
      AddSubmonoid.mem_closure_pair]
    fin_cases i
    · exact Or.inl ⟨1, 1, rfl⟩
    · exact Or.inl ⟨0, 1, rfl⟩
    · exact Or.inl ⟨1, 2, rfl⟩
    · exact Or.inl ⟨1, 0, rfl⟩
    · exact Or.inr ⟨1, 1, rfl⟩
    · exact Or.inr ⟨0, 1, rfl⟩
    · exact Or.inr ⟨1, 2, rfl⟩
    · exact Or.inr ⟨1, 0, rfl⟩

theorem c2Base_height (i : Fin 8) : c2Base.height i = c2CoeffA i + c2CoeffB i := by
  have h : ∀ i : Fin 8, c2Root i = c2CoeffA i • c2Root 3 + c2CoeffB i • c2Root 1 := by decide
  rw [Base.height_eq_sum (f := fun j => if j = 3 then c2CoeffA i else c2CoeffB i)]
  · exact Finset.sum_pair (by decide)
  · change c2Root i = ∑ j ∈ ({3, 1} : Finset (Fin 8)), _
    rw [h i, Finset.sum_pair (by decide)]
    rfl

theorem c2Base_isPos_iff (i : Fin 8) : c2Base.IsPos i ↔ i.val < 4 := by
  rw [Base.isPos_iff, c2Base_height]; revert i; decide

theorem c2Base_filter_isPos {d : DecidablePred c2Base.IsPos} :
    @Finset.filter (Fin 8) c2Base.IsPos d Finset.univ = {0, 1, 2, 3} := by
  ext i
  rw [Finset.mem_filter, c2Base_isPos_iff]
  revert i; decide

theorem c2_rhoPairing (i : Fin 8) : c2Base.rhoPairing i = c2Pair (2, 1) (c2Coroot i) := by
  rw [Base.rhoPairing, c2Base_filter_isPos]
  revert i; decide

theorem c2_shiftedPairing (μ : ℤ × ℤ) (i : Fin 8) :
    c2Base.shiftedPairing μ i = c2Pair (μ + (2, 1)) (c2Coroot i) := by
  rw [Base.shiftedPairing, c2_coroot', c2_rhoPairing, map_add, LinearMap.add_apply]

theorem rootSignProd_eq_prod {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (S : Set ι) (F : Finset ι) (hS : ∀ α, α ∈ S ↔ α ∈ F) (ω : M) :
    P.rootSignProd S ω = ∏ α ∈ F, (-1 : ℤˣ) ^ P.coroot' α ω := by
  rw [RootPairing.rootSignProd]
  congr 1
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS]

theorem c2_refinements :
    c2Base.auxSignProdCSingular 2 0 1 2 (1, 0) = -1 ∧
      c2Base.auxSignProdCRegular 2 0 1 2 (1, 0) = 1 := by
  constructor
  · rw [Base.auxSignProdCSingular, rootSignProd_eq_prod c2 _ {0}, Finset.prod_singleton,
      c2_coroot']
    · rfl
    · intro α
      rw [Set.mem_ofPred_eq, Base.reflectionInversions, Set.mem_ofPred_eq, c2Base_isPos_iff,
        c2Base_isPos_iff, c2_reflectionPerm, inv_one, map_one, Equiv.Perm.one_apply,
        c2Base_isPos_iff, c2_shiftedPairing, c2Pair_apply]
      revert α; decide
  · rw [Base.auxSignProdCRegular, rootSignProd_eq_prod c2 _ {1}, Finset.prod_singleton,
      c2_coroot']
    · rfl
    · intro α
      rw [Set.mem_ofPred_eq, Base.reflectionInversions, Set.mem_ofPred_eq, c2Base_isPos_iff,
        c2Base_isPos_iff, c2_reflectionPerm, inv_one, map_one, Equiv.Perm.one_apply,
        c2Base_isPos_iff, c2_shiftedPairing, c2Pair_apply]
      revert α; decide

theorem c2_not_mem_R'_1 :
    c2Base.shiftedPairing 0 (c2.weylGroupToPerm 1⁻¹ 2) = 3 ∧
      c2Base.shiftedPairing 0 (c2.weylGroupToPerm 1⁻¹ 2) ≠ ((2 : ℕ) : ℤ) := by
  rw [inv_one, map_one, Equiv.Perm.one_apply, c2_shiftedPairing, c2Pair_apply]
  exact ⟨by decide, by decide⟩

end AlcoveSignWideRefinements
