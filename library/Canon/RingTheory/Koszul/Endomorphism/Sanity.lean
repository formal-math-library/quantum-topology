/-
Tests for the Koszul complex of a family of commuting endomorphisms.
-/
import Canon.RingTheory.Koszul.Endomorphism
import Canon.Lemmas.LinearAlgebra.ExteriorPowerStdBasis

/-!
# Tests for `Module.End.koszulDifferential`

The Koszul differential of a family `f_1, …, f_d` acts on `⋀^p Rᵈ ⊗ M`. These tests read it in the
basis of ordered wedges `e_S` (`exteriorPower.stdBasis`), where the term of degree `p` becomes
`⊕_{|S| = p} M`, and check it against the description by components:

* the term of degree `p` is zero for `p > d`;
* the component of the differential from the spot `S` to the spot `T = S ∪ {j}` is
  `(-1)^(m-1) f_j`, where `j` is the `m`-th element of `T`, and it is zero when `S ⊄ T`;
* the first map is `x ↦ (f_i x)_i`, with kernel the joint kernel of the `f_i`;
* for `d = 2` the maps are `x ↦ (f_0 x, f_1 x)` and `(a, b) ↦ f_0 b - f_1 a`;
* for `d = 2` consecutive differentials compose to zero exactly when `f_0` and `f_1` commute.
-/

noncomputable section

open TensorProduct exteriorPower

universe u

namespace Module.End.KoszulSanity

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {d : ℕ}

/-! ### The Koszul differential in the basis of ordered wedges -/

/-- The Koszul differential on `e_S ⊗ x`, for any family of endomorphisms:
`∑_{j ∉ S} (-1)^{#{i ∈ S | i < j}} e_{S ∪ {j}} ⊗ f_j x`. -/
theorem koszulDifferential_stdBasis_tmul (f : Fin d → Module.End R M) {p : ℕ}
    (S : Set.powersetCard (Fin d) p) (x : M) :
    koszulDifferential f p (stdBasis R d p S ⊗ₜ x) =
      ∑ j : {j : Fin d // j ∉ S.val}, (-1 : R) ^ (S.val.filter (· < j.1)).card •
        (stdBasis R d (p + 1) (insertIdx S j.1 j.2) ⊗ₜ f j.1 x) := by
  simp only [koszulDifferential, LinearMap.sum_apply, TensorProduct.map_tmul]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ S.val), Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [restrict_mulLeft_stdBasis_of_notMem S j.1 j.2, TensorProduct.smul_tmul']
  · intro j _
    rw [restrict_mulLeft_stdBasis_of_mem S j.1 j.2, TensorProduct.zero_tmul]

/-- The coordinate of the Koszul differential of `e_S ⊗ x` in the spot `S ∪ {j}`, `j ∉ S`. -/
theorem koszulDifferential_coord_insert (f : Fin d → Module.End R M) {p : ℕ}
    (S : Set.powersetCard (Fin d) p) (x : M) (j : Fin d) (hj : j ∉ S.val) :
    stdCoord R M d (p + 1) (koszulDifferential f p (stdBasis R d p S ⊗ₜ x)) (insertIdx S j hj) =
      (-1 : R) ^ (S.val.filter (· < j)).card • f j x := by
  rw [koszulDifferential_stdBasis_tmul, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single ⟨j, hj⟩]
  · rw [map_smul, stdCoord_stdBasis_tmul, Finsupp.smul_single, Finsupp.single_eq_same]
  · intro k _ hk
    rw [map_smul, stdCoord_stdBasis_tmul, Finsupp.smul_single]
    apply Finsupp.single_eq_of_ne
    intro h
    exact hk (Subtype.ext (insertIdx_injective S k.2 hj h.symm))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The coordinate of the Koszul differential of `e_S ⊗ x` in a spot `T` with `S ⊄ T`. -/
theorem koszulDifferential_coord_of_not_subset (f : Fin d → Module.End R M) {p : ℕ}
    (S : Set.powersetCard (Fin d) p) (x : M) (T : Set.powersetCard (Fin d) (p + 1))
    (hST : ¬ S.val ⊆ T.val) :
    stdCoord R M d (p + 1) (koszulDifferential f p (stdBasis R d p S ⊗ₜ x)) T = 0 := by
  rw [koszulDifferential_stdBasis_tmul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, stdCoord_stdBasis_tmul, Finsupp.smul_single]
  apply Finsupp.single_eq_of_ne
  intro h
  apply hST
  rw [h]
  exact Finset.subset_insert k.1 S.val

/-- The Koszul differential in degree `0`: `e_∅ ⊗ x ↦ ∑_i e_{i} ⊗ f_i x`. -/
theorem koszulDifferential_zero (f : Fin d → Module.End R M) (x : M) :
    koszulDifferential f 0 (stdBasis R d 0 (Set.powersetCard.ofCard Finset.card_empty) ⊗ₜ x) =
      ∑ i, stdBasis R d 1 (Set.powersetCard.ofCard (Finset.card_singleton i)) ⊗ₜ f i x := by
  simp only [koszulDifferential, LinearMap.sum_apply, TensorProduct.map_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i ∉ (Set.powersetCard.ofCard (n := 0) (Finset.card_empty (α := Fin d))).val :=
    Finset.notMem_empty i
  rw [restrict_mulLeft_stdBasis_of_notMem _ i hi]
  have hT : insertIdx (Set.powersetCard.ofCard Finset.card_empty) i hi =
      Set.powersetCard.ofCard (Finset.card_singleton i) :=
    Subtype.ext (show insert i (∅ : Finset (Fin d)) = {i} by simp)
  rw [hT, Set.powersetCard.val_ofCard, Finset.filter_empty, Finset.card_empty, pow_zero,
    one_smul]

/-- The Koszul differential of two endomorphisms in degree `1`, on the first copy of `M`:
`e_0 ⊗ x ↦ -e_{01} ⊗ f_1 x`. -/
theorem koszulDifferential_one_left (f : Fin 2 → Module.End R M) (x : M) :
    koszulDifferential f 1
        (stdBasis R 2 1 (Set.powersetCard.ofCard (Finset.card_singleton 0)) ⊗ₜ x) =
      -(stdBasis R 2 2 (Set.powersetCard.ofCard (Finset.card_fin 2)) ⊗ₜ f 1 x) := by
  have h0 : (0 : Fin 2) ∈ (Set.powersetCard.ofCard (Finset.card_singleton (0 : Fin 2))).val :=
    Finset.mem_singleton_self 0
  have h1 : (1 : Fin 2) ∉ (Set.powersetCard.ofCard (Finset.card_singleton (0 : Fin 2))).val := by
    decide
  have hT : insertIdx (Set.powersetCard.ofCard (Finset.card_singleton (0 : Fin 2))) 1 h1 =
      Set.powersetCard.ofCard (Finset.card_fin 2) :=
    Subtype.ext (show insert (1 : Fin 2) {0} = Finset.univ by decide)
  have hc : ((Set.powersetCard.ofCard (Finset.card_singleton (0 : Fin 2))).val.filter
      (· < (1 : Fin 2))).card = 1 := by decide
  simp only [koszulDifferential, Fin.sum_univ_two, LinearMap.add_apply, TensorProduct.map_tmul]
  rw [restrict_mulLeft_stdBasis_of_mem _ 0 h0, restrict_mulLeft_stdBasis_of_notMem _ 1 h1, hT,
    TensorProduct.zero_tmul, zero_add, hc, pow_one, ← TensorProduct.smul_tmul']
  exact neg_one_smul R (M := ⋀[R]^(1 + 1) (Fin 2 → R) ⊗[R] M) _

/-- The Koszul differential of two endomorphisms in degree `1`, on the second copy of `M`:
`e_1 ⊗ x ↦ e_{01} ⊗ f_0 x`. -/
theorem koszulDifferential_one_right (f : Fin 2 → Module.End R M) (x : M) :
    koszulDifferential f 1
        (stdBasis R 2 1 (Set.powersetCard.ofCard (Finset.card_singleton 1)) ⊗ₜ x) =
      stdBasis R 2 2 (Set.powersetCard.ofCard (Finset.card_fin 2)) ⊗ₜ f 0 x := by
  have h1 : (1 : Fin 2) ∈ (Set.powersetCard.ofCard (Finset.card_singleton (1 : Fin 2))).val :=
    Finset.mem_singleton_self 1
  have h0 : (0 : Fin 2) ∉ (Set.powersetCard.ofCard (Finset.card_singleton (1 : Fin 2))).val := by
    decide
  have hT : insertIdx (Set.powersetCard.ofCard (Finset.card_singleton (1 : Fin 2))) 0 h0 =
      Set.powersetCard.ofCard (Finset.card_fin 2) :=
    Subtype.ext (show insert (0 : Fin 2) {1} = Finset.univ by decide)
  have hc : ((Set.powersetCard.ofCard (Finset.card_singleton (1 : Fin 2))).val.filter
      (· < (0 : Fin 2))).card = 0 := by decide
  simp only [koszulDifferential, Fin.sum_univ_two, LinearMap.add_apply, TensorProduct.map_tmul]
  rw [restrict_mulLeft_stdBasis_of_mem _ 1 h1, restrict_mulLeft_stdBasis_of_notMem _ 0 h0, hT,
    TensorProduct.zero_tmul, add_zero, hc, pow_zero, one_smul]

/-- For two endomorphisms, the Koszul differential applied twice to `e_∅ ⊗ x` is the commutator:
`e_{01} ⊗ (f_0 (f_1 x) - f_1 (f_0 x))`. -/
theorem koszulDifferential_comp_zero (f : Fin 2 → Module.End R M) (x : M) :
    koszulDifferential f 1 (koszulDifferential f 0
        (stdBasis R 2 0 (Set.powersetCard.ofCard Finset.card_empty) ⊗ₜ x)) =
      stdBasis R 2 2 (Set.powersetCard.ofCard (Finset.card_fin 2)) ⊗ₜ
        (f 0 (f 1 x) - f 1 (f 0 x)) := by
  rw [koszulDifferential_zero, Fin.sum_univ_two, map_add, koszulDifferential_one_left,
    koszulDifferential_one_right, TensorProduct.tmul_sub]
  abel

/-! ### Top degree and kernel of the first map -/

/-- There are no spots above degree `d`: `⋀^p Rᵈ ⊗ M = 0` for `d < p`. -/
theorem subsingleton_of_lt {p : ℕ} (h : d < p) :
    Subsingleton (⋀[R]^p (Fin d → R) ⊗[R] M) := by
  have hE : IsEmpty (Set.powersetCard (Fin d) p) := ⟨fun S => by
    have hc := Finset.card_le_univ S.val
    rw [S.prop, Fintype.card_fin] at hc
    omega⟩
  exact (stdCoord R M d p).toEquiv.subsingleton

/-- The kernel of the first map is the joint kernel of the `f_i`. -/
theorem koszulDifferential_zero_eq_zero_iff (f : Fin d → Module.End R M) (x : M) :
    koszulDifferential f 0
        (stdBasis R d 0 (Set.powersetCard.ofCard Finset.card_empty) ⊗ₜ x) = 0 ↔
      ∀ i, f i x = 0 := by
  rw [koszulDifferential_zero]
  constructor
  · intro h i
    have h2 := congrArg (fun y => stdCoord R M d 1 y
      (Set.powersetCard.ofCard (Finset.card_singleton i))) h
    simp only [map_sum, stdCoord_stdBasis_tmul, map_zero, Finsupp.finsetSum_apply,
      Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [Finset.sum_eq_single i] at h2
    · rwa [Finsupp.single_eq_same] at h2
    · intro k _ hk
      apply Finsupp.single_eq_of_ne
      intro h3
      apply hk
      have h4 := congrArg Subtype.val h3
      simpa using h4.symm
    · intro h3
      exact absurd (Finset.mem_univ _) h3
  · intro h
    exact Finset.sum_eq_zero fun i _ => by rw [h i, TensorProduct.tmul_zero]

/-! ### Commutation -/

/-- Commutation is exactly what the complex needs: for two endomorphisms, the Koszul
differentials compose to zero if and only if `f_0` and `f_1` commute. -/
theorem koszulDifferential_comp_eq_zero_iff (f : Fin 2 → Module.End R M) :
    koszulDifferential f 1 ∘ₗ koszulDifferential f 0 = 0 ↔ Commute (f 0) (f 1) := by
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    have h2 := congrArg (fun g => stdCoord R M 2 2 (g (stdBasis R 2 0
      (Set.powersetCard.ofCard Finset.card_empty) ⊗ₜ x))
      (Set.powersetCard.ofCard (Finset.card_fin 2))) h
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h2
    rw [koszulDifferential_comp_zero] at h2
    have h3 : stdCoord R M 2 2 (stdBasis R 2 2 (Set.powersetCard.ofCard (Finset.card_fin 2)) ⊗ₜ
        (f 0 (f 1 x) - f 1 (f 0 x))) (Set.powersetCard.ofCard (Finset.card_fin 2)) =
        f 0 (f 1 x) - f 1 (f 0 x) := by
      rw [stdCoord_stdBasis_tmul, Finsupp.single_eq_same]
    exact sub_eq_zero.mp (h3.symm.trans h2)
  · intro h
    have hf : ∀ i j, Commute (f i) (f j) := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact Commute.refl _
      · exact h
      · exact h.symm
      · exact Commute.refl _
    exact koszulDifferential_comp_koszulDifferential f hf 0

/-- Without commutation there is no complex: two endomorphisms of `ℤ × ℤ` whose Koszul
differentials do not compose to zero. -/
theorem exists_koszulDifferential_comp_ne_zero :
    ∃ f : Fin 2 → Module.End ℤ (ℤ × ℤ), koszulDifferential f 1 ∘ₗ koszulDifferential f 0 ≠ 0 := by
  refine ⟨![(LinearMap.snd ℤ ℤ ℤ).prod 0, (0 : ℤ × ℤ →ₗ[ℤ] ℤ).prod (LinearMap.fst ℤ ℤ ℤ)],
    fun h => ?_⟩
  have hc := (koszulDifferential_comp_eq_zero_iff _).mp h
  have h1 := congrArg (fun g : Module.End ℤ (ℤ × ℤ) => (g (1, 0)).1) hc.eq
  simp at h1

/-- Example: for the multiplications by `2` and `3` on `ℤ` the first map is `1 ↦ (2, 3)`. -/
theorem int_example_d_zero :
    koszulDifferential (fun i => (![2, 3] : Fin 2 → ℤ) i • (1 : Module.End ℤ ℤ)) 0
        (stdBasis ℤ 2 0 (Set.powersetCard.ofCard Finset.card_empty) ⊗ₜ (1 : ℤ)) =
      stdBasis ℤ 2 1 (Set.powersetCard.ofCard (Finset.card_singleton 0)) ⊗ₜ (2 : ℤ) +
        stdBasis ℤ 2 1 (Set.powersetCard.ofCard (Finset.card_singleton 1)) ⊗ₜ (3 : ℤ) := by
  rw [koszulDifferential_zero, Fin.sum_univ_two]
  simp

/-- Example: for the multiplications by `2` and `3` on `ℤ` the second map is
`(a, b) ↦ 2 b - 3 a`. -/
theorem int_example_d_one (a b : ℤ) :
    koszulDifferential (fun i => (![2, 3] : Fin 2 → ℤ) i • (1 : Module.End ℤ ℤ)) 1
        (stdBasis ℤ 2 1 (Set.powersetCard.ofCard (Finset.card_singleton 0)) ⊗ₜ a +
          stdBasis ℤ 2 1 (Set.powersetCard.ofCard (Finset.card_singleton 1)) ⊗ₜ b) =
      stdBasis ℤ 2 2 (Set.powersetCard.ofCard (Finset.card_fin 2)) ⊗ₜ (2 * b - 3 * a) := by
  rw [map_add, koszulDifferential_one_left, koszulDifferential_one_right,
    TensorProduct.tmul_sub]
  simp
  abel

end Module.End.KoszulSanity

end
