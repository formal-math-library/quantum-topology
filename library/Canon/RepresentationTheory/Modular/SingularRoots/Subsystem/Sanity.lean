import Canon.RepresentationTheory.Modular.SingularRoots.Subsystem
import Canon.LinearAlgebra.RootSystem.Parabolic

open RootPairing

namespace SubsystemSanity

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`. -/
def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> simp

lemma sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp [sl2]

lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp [sl2]

lemma sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]; simp [sl2, mul_assoc]

/-- The base `{α}`, `α = 2`, of `sl2`. -/
def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp [sl2])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp [sl2])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by simp [sl2]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by simp [sl2]⟩)

lemma sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

lemma sl2Base_not_isPos_neg_one : ¬ sl2Base.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
    simp [sl2Base, sl2]

lemma sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rcases units_int_cases u with rfl | rfl <;>
    simp [Finset.mem_filter, sl2Base_isPos_one, sl2Base_not_isPos_neg_one]

lemma sl2Base_rhoPairing (u : ℤˣ) : sl2Base.rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing, Units.val_one]
  omega

lemma sl2Base_shiftedPairing_one (x : ℤ) : sl2Base.shiftedPairing x 1 = x + 1 := by
  rw [Base.shiftedPairing, sl2_coroot', sl2Base_rhoPairing, Units.val_one, mul_one]

lemma sl2_affineReflection_one (m x : ℤ) : sl2.affineReflection 1 m x = 2 * m - x := by
  rw [affineReflection_apply, reflection_apply, sl2_coroot', sl2_root, Units.val_one, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The dot reflection `s_{α,5n}·x = 10n - 2 - x` in `SL₂`. -/
lemma sl2_dotReflection (n x : ℤ) :
    sl2.affineReflection 1 (n * (5 : ℕ) - sl2Base.rhoPairing 1) x = 10 * n - 2 - x := by
  rw [sl2_affineReflection_one, sl2Base_rhoPairing, Units.val_one]; push_cast; ring

/-- One step `x ▷ y` of the modified order for `SL₂`, `p = 5`, `S = R`. -/
lemma sl2_step (x y n : ℤ) (hy : y = 10 * n - 2 - x) (k : ℕ) (hk : y - x = 2 * k) :
    sl2Base.ModifiedLinkage 5 Set.univ x y := by
  refine Relation.ReflTransGen.single ⟨⟨1, trivial, n, by rw [sl2_dotReflection, hy]⟩, ?_⟩
  rw [show (sl2Base.support : Set ℤˣ) = {1} from Finset.coe_singleton 1, Set.image_singleton,
    AddSubmonoid.mem_closure_singleton, sl2_root]
  exact ⟨k, by rw [hk, Units.val_one, nsmul_eq_mul]; ring⟩

/-- `x ▷ y` in `SL₂` forces `x ≤ y`. -/
lemma sl2_modifiedLinkage_le {S : Set ℤˣ} {x y : ℤ} (h : sl2Base.ModifiedLinkage 5 S x y) :
    x ≤ y := by
  unfold Base.ModifiedLinkage at h
  induction h with
  | refl => exact le_refl _
  | tail _ hst ih =>
    obtain ⟨-, hmem⟩ := hst
    rw [show (sl2Base.support : Set ℤˣ) = {1} from Finset.coe_singleton 1, Set.image_singleton,
      AddSubmonoid.mem_closure_singleton, sl2_root] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [Units.val_one, nsmul_eq_mul] at hk
    have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    linarith

/-- The dot product on `ℤ²`. -/
def c2Pair : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)

lemma c2Pair_apply (x y : ℤ × ℤ) : c2Pair x y = x.1 * y.1 + x.2 * y.2 := rfl

lemma isPerfPair_c2Pair : c2Pair.IsPerfPair := by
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

/-- The roots of `C₂`: `2e₁, 2e₂, e₁ + e₂, e₁ - e₂` and their negatives. -/
def c2Root : Fin 8 → ℤ × ℤ :=
  ![(2, 0), (0, 2), (1, 1), (1, -1), (-2, 0), (0, -2), (-1, -1), (-1, 1)]

/-- The coroots of `C₂`: `e₁, e₂, e₁ + e₂, e₁ - e₂` and their negatives. -/
def c2Coroot : Fin 8 → ℤ × ℤ :=
  ![(1, 0), (0, 1), (1, 1), (1, -1), (-1, 0), (0, -1), (-1, -1), (-1, 1)]

/-- The reflection `s_i` on root indices of `C₂`. -/
def c2Refl : Fin 8 → Fin 8 → Fin 8 :=
  ![![4, 1, 7, 6, 0, 5, 3, 2], ![0, 5, 3, 2, 4, 1, 7, 6], ![5, 4, 6, 3, 1, 0, 2, 7],
    ![1, 0, 2, 7, 5, 4, 6, 3], ![4, 1, 7, 6, 0, 5, 3, 2], ![0, 5, 3, 2, 4, 1, 7, 6],
    ![5, 4, 6, 3, 1, 0, 2, 7], ![1, 0, 2, 7, 5, 4, 6, 3]]

lemma c2Refl_involutive (i : Fin 8) : Function.Involutive (c2Refl i) := by
  have h : ∀ i j : Fin 8, c2Refl i (c2Refl i j) = j := by decide
  exact h i

/-- The root datum of `C₂ = Sp₄`. -/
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

lemma c2_root (i : Fin 8) : c2.root i = c2Root i := rfl

lemma c2_coroot (i : Fin 8) : c2.coroot i = c2Coroot i := rfl

lemma c2_coroot' (i : Fin 8) (x : ℤ × ℤ) : c2.coroot' i x = c2Pair x (c2Coroot i) := rfl

lemma c2_pairing (i j : Fin 8) : c2.pairing i j = c2Pair (c2Root i) (c2Coroot j) := by
  rw [← root_coroot_eq_pairing]; rfl

/-- The coefficients of the roots of `C₂` on the simple roots `e₁ - e₂` and `2e₂`. -/
def c2CoeffA : Fin 8 → ℤ := ![2, 0, 1, 1, -2, 0, -1, -1]

/-- See `c2CoeffA`. -/
def c2CoeffB : Fin 8 → ℤ := ![1, 1, 1, 0, -1, -1, -1, 0]

/-- The base `{e₁ - e₂, 2e₂}` of `c2`. -/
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

lemma c2Base_height (i : Fin 8) : c2Base.height i = c2CoeffA i + c2CoeffB i := by
  have h : ∀ i : Fin 8, c2Root i = c2CoeffA i • c2Root 3 + c2CoeffB i • c2Root 1 := by decide
  rw [Base.height_eq_sum (f := fun j => if j = 3 then c2CoeffA i else c2CoeffB i)]
  · exact Finset.sum_pair (by decide)
  · change c2Root i = ∑ j ∈ ({3, 1} : Finset (Fin 8)), _
    rw [h i, Finset.sum_pair (by decide)]
    rfl

lemma c2Base_isPos_iff (i : Fin 8) : c2Base.IsPos i ↔ i.val < 4 := by
  rw [Base.isPos_iff, c2Base_height]; revert i; decide

lemma c2Base_filter_isPos {d : DecidablePred c2Base.IsPos} :
    @Finset.filter (Fin 8) c2Base.IsPos d Finset.univ = {0, 1, 2, 3} := by
  ext i
  rw [Finset.mem_filter, c2Base_isPos_iff]
  revert i; decide

lemma c2_rhoPairing (i : Fin 8) : c2Base.rhoPairing i = c2Pair (2, 1) (c2Coroot i) := by
  rw [Base.rhoPairing, c2Base_filter_isPos]
  revert i; decide

lemma c2_shiftedPairing (μ : ℤ × ℤ) (i : Fin 8) :
    c2Base.shiftedPairing μ i = c2Pair (μ + (2, 1)) (c2Coroot i) := by
  rw [Base.shiftedPairing, c2_coroot', c2_rhoPairing, map_add, LinearMap.add_apply]

/-- The long roots `{±2e₁, ±2e₂}` of `C₂`, a subsystem of type `A₁ × A₁`. -/
def c2Long : Set (Fin 8) := {0, 1, 4, 5}

/-- A chain of non-orthogonal long roots starting in `{±2e₁}` stays there. -/
lemma c2Long_stay {i j : Fin 8}
    (h : Relation.ReflTransGen (fun k l => k ∈ c2Long ∧ l ∈ c2Long ∧ c2.pairing k l ≠ 0) i j)
    (hi : i = 0 ∨ i = 4) : j = 0 ∨ j = 4 := by
  have step : ∀ k l : Fin 8, (k = 0 ∨ k = 4) → (l = 0 ∨ l = 1 ∨ l = 4 ∨ l = 5) →
      c2Pair (c2Root k) (c2Coroot l) ≠ 0 → (l = 0 ∨ l = 4) := by
    simp only [c2Pair_apply]; decide
  induction h with
  | refl => exact hi
  | tail _ hkl ih =>
    obtain ⟨-, hl, hne⟩ := hkl
    rw [c2_pairing] at hne
    exact step _ _ ih (by simpa [c2Long] using hl) hne

/-- A simple root of `R` lying in `S` is not a sum of two positive roots of `S`. -/
lemma not_sum_of_mem_support {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {α : ι} (hα : α ∈ b.support) (S : Set ι) :
    ¬ ∃ β ∈ S, ∃ γ ∈ S, b.IsPos β ∧ b.IsPos γ ∧ P.root α = P.root β + P.root γ := by
  rintro ⟨β, -, γ, -, hβ, hγ, h⟩
  have h' := b.height_add h
  rw [b.height_one_of_mem_support hα] at h'
  rw [Base.isPos_iff] at hβ hγ
  omega

/-- `T = ℤ` is admissible for the roots `±2` of `SL₂`.
Catalogue: rt-def-admissible-base-ring-t. -/
theorem isAdmissibleBaseRing_int : IsAdmissibleBaseRing ℤ sl2.root where
  isDomain := inferInstance
  two_mem_nonZeroDivisors := mem_nonZeroDivisors_iff_ne_zero.2 two_ne_zero
  tmul_one_ne_zero u h := by
    have h' := congrArg (TensorProduct.lid ℤ ℤ) h
    rw [TensorProduct.lid_tmul, map_zero, sl2_root, smul_eq_mul, mul_one] at h'
    rcases units_int_cases u with rfl | rfl <;> simp at h'

/-- Non-instance: `𝔽₂` is not admissible, even for the root `1 ∈ ℤ` (`2 = 0` in `𝔽₂`).
Catalogue: rt-def-admissible-base-ring-t. -/
theorem not_isAdmissibleBaseRing_zmod_two :
    ¬ IsAdmissibleBaseRing (ZMod 2) (fun _ : Unit => (1 : ℤ)) := by
  intro h
  have h2 := h.two_mem_nonZeroDivisors
  rw [show (2 : ZMod 2) = 0 by decide] at h2
  exact zero_notMem_nonZeroDivisors h2

/-- Non-instance: `𝔽₃` (characteristic `≠ 2`) is not admissible for an affine root `α = 3`:
`3 ⊗ 1 = 0` in `ℤ ⊗_ℤ 𝔽₃ = 𝔽₃`.
Catalogue: rt-def-admissible-base-ring-t. -/
theorem not_isAdmissibleBaseRing_zmod_three :
    ¬ IsAdmissibleBaseRing (ZMod 3) (fun _ : Unit => (3 : ℤ)) := by
  intro h
  apply h.tmul_one_ne_zero ()
  apply (TensorProduct.lid ℤ (ZMod 3)).injective
  rw [TensorProduct.lid_tmul, map_zero]
  decide

/-- For `P = B` (the Levi is the torus, no roots) `Λ_P = Λ`.
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
theorem orthogonalWeights_empty {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) : P.orthogonalWeights ∅ = ⊤ := by
  simp [RootPairing.orthogonalWeights]

/-- Degenerate: for `P = G = Sp₄` (semisimple) `Λ_P = 0`.
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
theorem orthogonalWeights_c2_univ : c2.orthogonalWeights Set.univ = ⊥ := by
  ext x
  simp only [RootPairing.orthogonalWeights, Submodule.mem_iInf, LinearMap.mem_ker, Set.mem_univ,
    forall_const, Submodule.mem_bot]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [c2_coroot', c2Pair_apply] at h0 h1
    simp [c2Coroot] at h0 h1
    exact Prod.ext h0 h1
  · rintro rfl i
    simp

/-- Characterisation: for the Levi `GL₂`-type subgroup with roots `±2e₂` of `Sp₄`, `Λ_P = ℤe₁`:
`e₁ ∈ Λ_P`, `e₂ ∉ Λ_P`.
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
theorem orthogonalWeights_c2_levi :
    ((1, 0) : ℤ × ℤ) ∈ c2.orthogonalWeights {1, 5} ∧
      ((0, 1) : ℤ × ℤ) ∉ c2.orthogonalWeights {1, 5} := by
  simp only [RootPairing.orthogonalWeights, Submodule.mem_iInf, LinearMap.mem_ker,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro i (rfl | rfl) <;> rw [c2_coroot', c2Pair_apply] <;> decide
  · intro h
    have h1 := h 1 (Or.inl rfl)
    rw [c2_coroot', c2Pair_apply] at h1
    revert h1; decide

/-- Agreement: `Λ_P` is Canon's `RootPairing.rootVanishingSubspace` of the flipped pairing (the
weights on which the coroots of `L` vanish).
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
theorem orthogonalWeights_eq_flip_rootVanishingSubspace {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    (L : Set ι) : P.orthogonalWeights L = P.flip.rootVanishingSubspace L := rfl

/-- Characterisation: `R_F` is closed under non-orthogonality in `S`: a root of `S` not orthogonal
to a root `β ∈ S` with `⟨ν + ρ, β^∨⟩ ≢ 0` lies in `R_F`.
Catalogue: rt-def-root-subsystem-r-f-affine-weyl-group-w-f-attached-weight. -/
theorem mem_weightSubsystem_of_pairing_ne_zero {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Fintype ι] {P : RootPairing ι ℤ M N} (b : P.Base) (p : ℕ) (S : Set ι) (ν : M) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hij : P.pairing i j ≠ 0) (hν : ¬ (p : ℤ) ∣ b.shiftedPairing ν j) :
    i ∈ b.weightSubsystem p S ν :=
  ⟨hi, j, Relation.ReflTransGen.single ⟨hi, hj, hij⟩, hν⟩

/-- For `C₂`, `R_π = R`, `ν = (3, 0)`, `⟨ν + ρ, (2e₁)^∨⟩ = 5 ≡ 0` but `C₂` is irreducible
and `⟨ν + ρ, (2e₂)^∨⟩ = 1`, so `R_F = R`.
Catalogue: rt-def-root-subsystem-r-f-affine-weyl-group-w-f-attached-weight. -/
theorem weightSubsystem_c2_univ : c2Base.weightSubsystem 5 Set.univ (3, 0) = Set.univ := by
  ext i
  simp only [Base.weightSubsystem, Set.mem_ofPred_eq, Set.mem_univ, true_and, iff_true]
  fin_cases i
  · exact ⟨2, .single (by rw [c2_pairing, c2Pair_apply]; decide),
      by rw [c2_shiftedPairing, c2Pair_apply]; decide⟩
  all_goals first
    | exact ⟨_, .refl, by rw [c2_shiftedPairing, c2Pair_apply]; decide⟩
    | exact ⟨2, .single (by rw [c2_pairing, c2Pair_apply]; decide),
        by rw [c2_shiftedPairing, c2Pair_apply]; decide⟩

/-- For the long-root subsystem `S = {±2e₁, ±2e₂}` (type `A₁ × A₁`) and `ν = (3, 0)`, the
component `{±2e₁}` has `⟨ν + ρ, α^∨⟩ = ±5 ≡ 0`, so `R_F = {±2e₂}`.
Catalogue: rt-def-root-subsystem-r-f-affine-weyl-group-w-f-attached-weight. -/
theorem weightSubsystem_c2_long : c2Base.weightSubsystem 5 c2Long (3, 0) = {1, 5} := by
  ext i
  constructor
  · rintro ⟨hi, j, hij, hj⟩
    have hS : i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 := by simpa [c2Long] using hi
    rcases hS with rfl | rfl | rfl | rfl
    · rcases c2Long_stay hij (Or.inl rfl) with rfl | rfl <;>
        exact absurd (by rw [c2_shiftedPairing, c2Pair_apply]; decide) hj
    · simp
    · rcases c2Long_stay hij (Or.inr rfl) with rfl | rfl <;>
        exact absurd (by rw [c2_shiftedPairing, c2Pair_apply]; decide) hj
    · simp
  · rintro (rfl | rfl) <;>
      exact ⟨by simp [c2Long], _, .refl, by rw [c2_shiftedPairing, c2Pair_apply]; decide⟩

/-- Degenerate: at `ν = -ρ` every `⟨ν + ρ, α^∨⟩` vanishes, so `R_F = ∅` for every `S` and `p`.
Catalogue: rt-def-root-subsystem-r-f-affine-weyl-group-w-f-attached-weight. -/
theorem weightSubsystem_c2_neg_rho (p : ℕ) (S : Set (Fin 8)) :
    c2Base.weightSubsystem p S (-2, -1) = ∅ := by
  ext i
  simp only [Base.weightSubsystem, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, j, -, hj⟩
  apply hj
  rw [c2_shiftedPairing, show ((-2, -1) + (2, 1) : ℤ × ℤ) = 0 from Prod.ext (by norm_num)
    (by norm_num), map_zero, LinearMap.zero_apply]
  exact dvd_zero _

/-- Degenerate: at `ν = -ρ`, `W_F` is trivial for every `S` and `p`.
Catalogue: rt-def-root-subsystem-r-f-affine-weyl-group-w-f-attached-weight. -/
theorem weightAffineWeylGroup_c2_neg_rho (p : ℕ) (S : Set (Fin 8)) :
    c2Base.weightAffineWeylGroup p S (-2, -1) = ⊥ := by
  rw [Base.weightAffineWeylGroup, affineWeylGroupLevelOn, weightSubsystem_c2_neg_rho]
  simp

/-- Characterisation: for `C₂`, `R_π = R`, `ν = (3, 0)`, the affine reflection `s_{2e₁,5}` in the
root whose pairing vanishes mod `5` lies in `W_F`.
Catalogue: rt-def-root-subsystem-r-f-affine-weyl-group-w-f-attached-weight. -/
theorem affineReflection_mem_weightAffineWeylGroup_c2 :
    c2.affineReflection 0 5 ∈ c2Base.weightAffineWeylGroup 5 Set.univ (3, 0) := by
  rw [Base.weightAffineWeylGroup, weightSubsystem_c2_univ]
  exact Subgroup.subset_closure ⟨0, trivial, 1, by norm_num⟩

/-- For `R_π = R` (`C₂`, simple roots `e₁ - e₂`, `2e₂`), `(4, 4) ∈ X^π` although
`⟨(4, 4), (e₁ + e₂)^∨⟩ = 8 ≥ 5` for the non-simple positive root `e₁ + e₂`.
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
theorem mem_restrictedWeightsOn_c2_univ :
    ((4, 4) : ℤ × ℤ) ∈ c2Base.restrictedWeightsOn 5 Set.univ := by
  intro α _ hα hs
  have hα' := (c2Base_isPos_iff α).1 hα
  rw [c2_coroot', c2Pair_apply]
  fin_cases α
  · exact absurd ⟨3, trivial, 2, trivial, (c2Base_isPos_iff 3).2 (by decide),
      (c2Base_isPos_iff 2).2 (by decide), by rw [c2_root, c2_root, c2_root]; decide⟩ hs
  · decide
  · exact absurd ⟨3, trivial, 1, trivial, (c2Base_isPos_iff 3).2 (by decide),
      (c2Base_isPos_iff 1).2 (by decide), by rw [c2_root, c2_root, c2_root]; decide⟩ hs
  · decide
  all_goals exact absurd hα' (by decide)

/-- Non-instance: `(5, 0) ∉ X^π` for `R_π = R`: `⟨(5, 0), (e₁ - e₂)^∨⟩ = 5 = p` (strict bound).
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
theorem not_mem_restrictedWeightsOn_c2_univ :
    ((5, 0) : ℤ × ℤ) ∉ c2Base.restrictedWeightsOn 5 Set.univ := by
  intro h
  have h3 := h 3 trivial ((c2Base_isPos_iff 3).2 (by decide))
    (not_sum_of_mem_support c2Base (by decide) Set.univ)
  rw [c2_coroot', c2Pair_apply] at h3
  revert h3; decide

/-- Non-instance: for `R_π = {±2e₁, ±2e₂}` the simple roots are `2e₁` and `2e₂` (`2e₁` is not a
simple root of `R`), so `(7, 0) ∉ X^π`.
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
theorem not_mem_restrictedWeightsOn_c2_long :
    ((7, 0) : ℤ × ℤ) ∉ c2Base.restrictedWeightsOn 5 c2Long := by
  intro h
  have h0 := h 0 (by simp [c2Long]) ((c2Base_isPos_iff 0).2 (by decide)) (by
    rintro ⟨β, hβS, γ, hγS, -, -, hr⟩
    have hβ : β = 0 ∨ β = 1 ∨ β = 4 ∨ β = 5 := by simpa [c2Long] using hβS
    have hγ : γ = 0 ∨ γ = 1 ∨ γ = 4 ∨ γ = 5 := by simpa [c2Long] using hγS
    rw [c2_root, c2_root, c2_root] at hr
    rcases hβ with rfl | rfl | rfl | rfl <;> rcases hγ with rfl | rfl | rfl | rfl <;>
      revert hr <;> decide)
  rw [c2_coroot', c2Pair_apply] at h0
  revert h0; decide

/-- Degenerate: for `R_π = ∅` there is no condition: `X^π = X`.
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
theorem restrictedWeightsOn_empty {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    {P : RootPairing ι ℤ M N} (b : P.Base) (p : ℕ) : b.restrictedWeightsOn p ∅ = Set.univ := by
  ext μ
  simp [Base.restrictedWeightsOn]

/-- `0` lies in the first dominant alcove of `C₂` at `p = 5` (`⟨ρ, α^∨⟩ ∈ {1, 2, 3}`), so
its stabilizer subsystem is empty.
Catalogue: rt-def-stabilizer-root-subsystem-r. -/
theorem stabilizerRoots_c2_zero : c2Base.stabilizerRoots 5 0 = ∅ := by
  ext i
  simp only [Base.stabilizerRoots, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [c2_shiftedPairing, zero_add, c2Pair_apply]
  revert i; decide

/-- Characterisation (general case, AJS 13.10): `ν = (3, 0)` lies on the wall
`⟨ν + ρ, (2e₁)^∨⟩ = 5`; its stabilizer subsystem is `R' = {±2e₁}` (`R'_1 ⊔ R'_{-1}`).
Catalogue: rt-def-stabilizer-root-subsystem-r. -/
theorem stabilizerRoots_c2_wall : c2Base.stabilizerRoots 5 (3, 0) = {0, 4} := by
  ext i
  simp only [Base.stabilizerRoots, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [c2_shiftedPairing, c2Pair_apply]
  revert i; decide

/-- Characterisation: for `α ∈ R'` some dot reflection `s_{α,mp}` fixes `μ` (`R'` is the root
system of the stabilizer of `μ` in `W_p`).
Catalogue: rt-def-stabilizer-root-subsystem-r. -/
theorem exists_dotReflection_fixed_of_mem_stabilizerRoots {ι M N : Type*} [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] {P : RootPairing ι ℤ M N} (b : P.Base) (p : ℕ) (μ : M) {α : ι}
    (hα : α ∈ b.stabilizerRoots p μ) :
    ∃ m : ℤ, P.affineReflection α (m * p - b.rhoPairing α) μ = μ := by
  obtain ⟨m, hm⟩ := hα
  refine ⟨m, ?_⟩
  rw [Base.shiftedPairing] at hm
  rw [affineReflection_apply, reflection_apply,
    show P.coroot' α μ = m * p - b.rhoPairing α by linarith]
  abel

/-- For `ν = (3, 0)` on the wall of `C₂` at `p = 5`, `R'_1 = {2e₁}`.
Catalogue: rt-def-decomposition-r-r-i. -/
theorem stabilizerRootsLevel_c2_one : c2Base.stabilizerRootsLevel 5 (3, 0) 1 = {0} := by
  ext i
  simp only [Base.stabilizerRootsLevel, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [c2_shiftedPairing, c2Pair_apply]
  revert i; decide

/-- `R'_{-1} = -R'_1 = {-2e₁}` for `ν = (3, 0)`.
Catalogue: rt-def-decomposition-r-r-i. -/
theorem stabilizerRootsLevel_c2_neg_one : c2Base.stabilizerRootsLevel 5 (3, 0) (-1) = {4} := by
  ext i
  simp only [Base.stabilizerRootsLevel, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [c2_shiftedPairing, c2Pair_apply]
  revert i; decide

/-- Characterisation: `R' = ⋃_i R'_i`.
Catalogue: rt-def-decomposition-r-r-i. -/
theorem iUnion_stabilizerRootsLevel {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
    {P : RootPairing ι ℤ M N} (b : P.Base) (p : ℕ) (μ : M) :
    ⋃ i, b.stabilizerRootsLevel p μ i = b.stabilizerRoots p μ := by
  ext α
  simp only [Set.mem_iUnion, Base.stabilizerRootsLevel, Base.stabilizerRoots, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi, mul_comm]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc, mul_comm]⟩

/-- The dot reflection `s_{α,0}·x = -2 - x` of `SL₂` lies in `W_{α,5}`.
Catalogue: rt-not-rank-one-reflection-group-w-p-orbits-map. -/
theorem dotReflection_mem_rankOneDotGroup :
    sl2.affineReflection 1 (-1) ∈ sl2Base.rankOneDotGroup 5 1 :=
  Subgroup.subset_closure ⟨0, by rw [sl2Base_rhoPairing]; norm_num⟩

/-- Non-instance: the linear reflection `s_α` (`x ↦ -x`, the dot reflection in the non-wall
`⟨x + ρ, α^∨⟩ = 1`) is not in `W_{α,5}`: every element of `W_{α,5}` preserves `-1 + 10ℤ`.
Catalogue: rt-not-rank-one-reflection-group-w-p-orbits-map. -/
theorem affineReflection_zero_not_mem_rankOneDotGroup :
    sl2.affineReflection 1 0 ∉ sl2Base.rankOneDotGroup 5 1 := by
  intro h
  have key : ∀ f ∈ sl2Base.rankOneDotGroup 5 1, ∀ x : ℤ,
      ((10 : ℤ) ∣ x + 1 ↔ (10 : ℤ) ∣ f x + 1) := by
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨m, rfl⟩ := hg
      intro x
      rw [sl2_dotReflection]
      omega
    | one => intro x; rfl
    | mul g k _ _ hg hk =>
      intro x
      rw [AffineEquiv.coe_mul, Function.comp_apply]
      exact (hk x).trans (hg (k x))
    | inv g _ hg =>
      intro x
      have hx := hg (g⁻¹ x)
      rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at hx
      rw [AffineEquiv.inv_def]
      exact hx.symm
  have h1 := key _ h (-1)
  rw [sl2_affineReflection_one] at h1
  omega

/-- Characterisation: `W_{β,p}` is rank one: every `w ∈ W_{β,p}` moves each weight along `ℤβ`.
Catalogue: rt-not-rank-one-reflection-group-w-p-orbits-map. -/
theorem exists_zsmul_of_mem_rankOneDotGroup {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Fintype ι] {P : RootPairing ι ℤ M N} (b : P.Base) (p : ℕ) (β : ι) {w : M ≃ᵃ[ℤ] M}
    (hw : w ∈ b.rankOneDotGroup p β) (x : M) : ∃ n : ℤ, w x - x = n • P.root β := by
  induction hw using Subgroup.closure_induction generalizing x with
  | mem g hg =>
    obtain ⟨m, rfl⟩ := hg
    refine ⟨m * p - b.rhoPairing β - P.coroot' β x, ?_⟩
    rw [affineReflection_apply, reflection_apply]
    simp only [sub_smul]
    abel
  | one => exact ⟨0, by simp⟩
  | mul g k _ _ hg hk =>
    obtain ⟨n₁, h₁⟩ := hg (k x)
    obtain ⟨n₂, h₂⟩ := hk x
    refine ⟨n₁ + n₂, ?_⟩
    rw [AffineEquiv.coe_mul, Function.comp_apply, add_smul, ← h₁, ← h₂]
    abel
  | inv g _ hg =>
    obtain ⟨n, hn⟩ := hg (g⁻¹ x)
    refine ⟨-n, ?_⟩
    rw [AffineEquiv.inv_def] at hn ⊢
    rw [AffineEquiv.apply_symm_apply] at hn
    rw [neg_smul, ← hn]
    abel

/-- A choice `if h : ∃! μ, q μ then h.exists.choose else ν` is `μ₀` when `q μ ↔ μ = μ₀`. -/
lemma dite_existsUnique_eq {M : Type*} {q : M → Prop} {d : Decidable (∃! μ, q μ)} (μ₀ ν : M)
    (key : ∀ μ, q μ ↔ μ = μ₀) :
    @dite M (∃! μ, q μ) d (fun h => h.exists.choose) (fun _ => ν) = μ₀ := by
  have h : ∃! μ, q μ := ⟨μ₀, (key _).2 rfl, fun μ hμ => (key μ).1 hμ⟩
  rw [dif_pos h]
  exact (key _).1 h.exists.choose_spec

/-- The `W_{α,5}`-orbit `-1 + 10ℤ = W_{α,5}·(-ρ)` in `SL₂`. -/
def gammaA : Set ℤ := {x | (10 : ℤ) ∣ x + 1}

/-- The `W_{α,5}`-orbit `4 + 10ℤ = W_{α,5}·4` in `SL₂`. -/
def gammaB : Set ℤ := {x | (10 : ℤ) ∣ x + 6}

/-- For `λ = 0` (alcove `0 < x + 1 < 5`) and `Γ = -1 + 10ℤ`, `λ_Γ = -1`.
Catalogue: rt-not-rank-one-reflection-group-w-p-orbits-map. -/
theorem rankOneProjection_sl2_zero_gammaA : sl2Base.rankOneProjection 5 1 gammaA 0 = -1 := by
  unfold Base.rankOneProjection
  refine dite_existsUnique_eq _ _ fun μ => ?_
  simp only [sl2Base_shiftedPairing_one, gammaA, Set.mem_ofPred_eq, Nat.cast_ofNat]
  constructor
  · rintro ⟨h10, h⟩
    have h1 := (h 1).1 (by norm_num)
    have h0 := (h 0).2 (by norm_num)
    omega
  · rintro rfl
    exact ⟨by norm_num, fun n => ⟨fun hn => by omega, fun hn => by omega⟩⟩

/-- For `λ = 0` and `Γ = 4 + 10ℤ` (the other wall of the alcove), `λ_Γ = 4`.
Catalogue: rt-not-rank-one-reflection-group-w-p-orbits-map. -/
theorem rankOneProjection_sl2_zero_gammaB : sl2Base.rankOneProjection 5 1 gammaB 0 = 4 := by
  unfold Base.rankOneProjection
  refine dite_existsUnique_eq _ _ fun μ => ?_
  simp only [sl2Base_shiftedPairing_one, gammaB, Set.mem_ofPred_eq, Nat.cast_ofNat]
  constructor
  · rintro ⟨h10, h⟩
    have h1 := (h 1).1 (by norm_num)
    have h0 := (h 0).2 (by norm_num)
    omega
  · rintro rfl
    exact ⟨by norm_num, fun n => ⟨fun hn => by omega, fun hn => by omega⟩⟩

/-- For `λ = 7` (alcove `5 < x + 1 < 10`) and `Γ = -1 + 10ℤ`, `λ_Γ = 9`.
Catalogue: rt-not-rank-one-reflection-group-w-p-orbits-map. -/
theorem rankOneProjection_sl2_seven_gammaA : sl2Base.rankOneProjection 5 1 gammaA 7 = 9 := by
  unfold Base.rankOneProjection
  refine dite_existsUnique_eq _ _ fun μ => ?_
  simp only [sl2Base_shiftedPairing_one, gammaA, Set.mem_ofPred_eq, Nat.cast_ofNat]
  constructor
  · rintro ⟨h10, h⟩
    have h2 := (h 2).1 (by norm_num)
    have h1 := (h 1).2 (by norm_num)
    omega
  · rintro rfl
    exact ⟨by norm_num, fun n => ⟨fun hn => by omega, fun hn => by omega⟩⟩

/-- In `SL₂` at `p = 5`, `-2 ▷ 0` (`s_{α,0}·(-2) = 0`) and `-2` is `F`-close to `0`:
`-2 ▷ 0 - 5α = -10` is impossible since `▷` only goes up.
Catalogue: rt-def-f-close-weights. -/
theorem isFClose_sl2_neg_two : sl2Base.IsFClose 5 Set.univ (-2) 0 := by
  refine ⟨sl2_step (-2) 0 0 (by norm_num) 1 (by norm_num), ?_⟩
  rintro ⟨α, hα, h⟩
  have hle := sl2_modifiedLinkage_le h
  rcases units_int_cases α with rfl | rfl
  · rw [sl2_root] at hle; norm_num at hle
  · exact sl2Base_not_isPos_neg_one hα

/-- Degenerate: `0` is `F`-close to itself.
Catalogue: rt-def-f-close-weights. -/
theorem isFClose_sl2_self : sl2Base.IsFClose 5 Set.univ 0 0 := by
  refine ⟨Relation.ReflTransGen.refl, ?_⟩
  rintro ⟨α, hα, h⟩
  have hle := sl2_modifiedLinkage_le h
  rcases units_int_cases α with rfl | rfl
  · rw [sl2_root] at hle; norm_num at hle
  · exact sl2Base_not_isPos_neg_one hα

/-- Non-instance: `-12 ▷ 0` (`s_{α,-5}·(-12) = 0`) but `-12` is not `F`-close to `0`, since
`-12 ▷ 0 - 5α = -10` (`s_{α,-10}·(-12) = -10`).
Catalogue: rt-def-f-close-weights. -/
theorem not_isFClose_sl2_neg_twelve : ¬ sl2Base.IsFClose 5 Set.univ (-12) 0 := by
  rintro ⟨-, h⟩
  refine h ⟨1, sl2Base_isPos_one, sl2_step (-12) _ (-2) ?_ 1 ?_⟩ <;>
    rw [sl2_root] <;> norm_num

/-- A root pairing on `ℤˣ` with the pairing, the roots and the coroots of `sl2` is `sl2`. -/
theorem sl2_eq_of (P : RootPairing ℤˣ ℤ ℤ ℤ) (hP : P.toLinearMap = LinearMap.mul ℤ ℤ)
    (hr : ∀ u, P.root u = 2 * (u : ℤ)) (hc : ∀ u, P.coroot u = (u : ℤ)) : P = sl2 :=
  RootPairing.ext hP (Function.Embedding.ext fun u => by rw [hr, sl2_root])
    (congrArg Set.range (funext fun u => by rw [hc]; simp [sl2]))

/-- A base of `sl2` with support `{1}` is `sl2Base`. -/
theorem sl2Base_eq_of (b : sl2.Base) (hb : b.support = {1}) : b = sl2Base := by
  cases b; cases hb; rfl

/-- A root pairing on `Fin 8` with the pairing, the roots and the coroots of `c2` is
`c2`. -/
theorem c2_eq_of (P : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ))
    (hP : ∀ x y, P.toLinearMap x y = x.1 * y.1 + x.2 * y.2) (hr : ∀ i, P.root i = c2Root i)
    (hc : ∀ i, P.coroot i = c2Coroot i) : P = c2 :=
  RootPairing.ext (LinearMap.ext₂ hP) (Function.Embedding.ext hr)
    (congrArg Set.range (funext hc))

/-- A base of `c2` with support `{3, 1}` is `c2Base`. -/
theorem c2Base_eq_of (b : c2.Base) (hb : b.support = {3, 1}) : b = c2Base := by
  cases b; cases hb; rfl

/-- Example on `SL₂`, `p = 5`: `⟨4 + ρ, ±α^∨⟩ = ±5`, so
`R' = R` at `μ = 4`. Catches `R' = {α | ⟨μ + ρ, α^∨⟩ = 0}` and the dropped `ρ`-shift
`p ∣ ⟨μ, α^∨⟩`.
Catalogue: rt-def-stabilizer-root-subsystem-r. -/
theorem stabilizerRoots_sl2_four :
    ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base), P.toLinearMap = LinearMap.mul ℤ ℤ →
      (∀ u, P.root u = 2 * (u : ℤ)) → (∀ u, P.coroot u = (u : ℤ)) → b.support = {1} →
        b.stabilizerRoots 5 4 = Set.univ := by
  intro P b hP hr hc hb
  obtain rfl := sl2_eq_of P hP hr hc
  obtain rfl := sl2Base_eq_of b hb
  ext u
  simp only [Base.stabilizerRoots, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [Base.shiftedPairing, sl2_coroot', sl2Base_rhoPairing]
  exact ⟨u, by push_cast; ring⟩

/-- On `SL₂`, `p = 5`: `R'_1 = {α}` at `μ = 4`
(`⟨4 + ρ, α^∨⟩ = 5 = 1 · p`). Catches the sign flip `⟨μ + ρ, α^∨⟩ = -ip`.
Catalogue: rt-def-decomposition-r-r-i. -/
theorem stabilizerRootsLevel_sl2_four_one :
    ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base), P.toLinearMap = LinearMap.mul ℤ ℤ →
      (∀ u, P.root u = 2 * (u : ℤ)) → (∀ u, P.coroot u = (u : ℤ)) → b.support = {1} →
        b.stabilizerRootsLevel 5 4 1 = {1} := by
  intro P b hP hr hc hb
  obtain rfl := sl2_eq_of P hP hr hc
  obtain rfl := sl2Base_eq_of b hb
  ext u
  simp only [Base.stabilizerRootsLevel, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [Base.shiftedPairing, sl2_coroot', sl2Base_rhoPairing]
  rcases units_int_cases u with rfl | rfl <;> decide

/-- On `SL₂`, `p = 5`: for `λ = 0` and `Γ = -1 + 10ℤ`,
`λ_Γ = -1`, on the lower wall of the closed alcove of `0`. Catches the open alcove.
Catalogue: rt-not-rank-one-reflection-group-w-p-orbits-map. -/
theorem rankOneProjection_sl2_zero :
    ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base), P.toLinearMap = LinearMap.mul ℤ ℤ →
      (∀ u, P.root u = 2 * (u : ℤ)) → (∀ u, P.coroot u = (u : ℤ)) → b.support = {1} →
        b.rankOneProjection 5 1 {x | (10 : ℤ) ∣ x + 1} 0 = -1 := by
  intro P b hP hr hc hb
  obtain rfl := sl2_eq_of P hP hr hc
  obtain rfl := sl2Base_eq_of b hb
  exact rankOneProjection_sl2_zero_gammaA

/-- Non-instance on `SL₂`, `p = 5`: `-12 ▷ 0` but `-12` is
not `F`-close to `0`, since `-12 ▷ 0 - 5α`. Catches dropping the condition on `λ - pα`.
Catalogue: rt-def-f-close-weights. -/
theorem not_isFClose_sl2_neg_twelve_zero :
    ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base), P.toLinearMap = LinearMap.mul ℤ ℤ →
      (∀ u, P.root u = 2 * (u : ℤ)) → (∀ u, P.coroot u = (u : ℤ)) → b.support = {1} →
        ¬ b.IsFClose 5 Set.univ (-12) 0 := by
  intro P b hP hr hc hb
  obtain rfl := sl2_eq_of P hP hr hc
  obtain rfl := sl2Base_eq_of b hb
  exact not_isFClose_sl2_neg_twelve

/-- Degenerate on `SL₂`, `p = 5`: `0` is `F`-close to itself.
Catches the test `μ ▷ λ + pα` in place of `μ ▷ λ - pα`: there `0 ▷ 0 + 5α = 10`.
Catalogue: rt-def-f-close-weights. -/
theorem isFClose_sl2_zero_zero :
    ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base), P.toLinearMap = LinearMap.mul ℤ ℤ →
      (∀ u, P.root u = 2 * (u : ℤ)) → (∀ u, P.coroot u = (u : ℤ)) → b.support = {1} →
        b.IsFClose 5 Set.univ 0 0 := by
  intro P b hP hr hc hb
  obtain rfl := sl2_eq_of P hP hr hc
  obtain rfl := sl2Base_eq_of b hb
  exact isFClose_sl2_self

/-- On `SL₂`: for `P = B` (no Levi roots) `Λ_P = Λ`. Catches orthogonality to the coroots
outside the Levi, which gives `0` here.
Catalogue: rt-def-sublattice-p-weights-orthogonal-coroots-levi-l. -/
theorem orthogonalWeights_sl2_empty :
    ∀ P : RootPairing ℤˣ ℤ ℤ ℤ, P.toLinearMap = LinearMap.mul ℤ ℤ →
      (∀ u, P.root u = 2 * (u : ℤ)) → (∀ u, P.coroot u = (u : ℤ)) →
        P.orthogonalWeights ∅ = ⊤ := by
  intro P hP hr hc
  obtain rfl := sl2_eq_of P hP hr hc
  exact orthogonalWeights_empty sl2

/-- On `C₂`, `R_π = R`, `p = 5`, `ν = (3, 0)`: `R_F = R`,
although `⟨ν + ρ, (2e₁)^∨⟩ = 5`. Catches taking roots one by one instead of whole components.
Catalogue: rt-def-root-subsystem-r-f-affine-weyl-group-w-f-attached-weight. -/
theorem weightSubsystem_c2_univ_three :
    ∀ (P : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ)) (b : P.Base),
      (∀ x y, P.toLinearMap x y = x.1 * y.1 + x.2 * y.2) →
      (∀ i, P.root i = (![(2, 0), (0, 2), (1, 1), (1, -1), (-2, 0), (0, -2), (-1, -1), (-1, 1)] :
        Fin 8 → ℤ × ℤ) i) →
      (∀ i, P.coroot i = (![(1, 0), (0, 1), (1, 1), (1, -1), (-1, 0), (0, -1), (-1, -1), (-1, 1)] :
        Fin 8 → ℤ × ℤ) i) →
      b.support = {3, 1} →
        b.weightSubsystem 5 Set.univ (3, 0) = Set.univ := by
  intro P b hP hr hc hb
  obtain rfl := c2_eq_of P hP hr hc
  obtain rfl := c2Base_eq_of b hb
  exact weightSubsystem_c2_univ

/-- On `C₂`, `R_π = {±2e₁, ±2e₂}`, `p = 5`,
`ν = (3, 0)`: `R_F = {±2e₂}`. Catches components computed in `R` instead of `R_π`.
Catalogue: rt-def-root-subsystem-r-f-affine-weyl-group-w-f-attached-weight. -/
theorem weightSubsystem_c2_long_three :
    ∀ (P : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ)) (b : P.Base),
      (∀ x y, P.toLinearMap x y = x.1 * y.1 + x.2 * y.2) →
      (∀ i, P.root i = (![(2, 0), (0, 2), (1, 1), (1, -1), (-2, 0), (0, -2), (-1, -1), (-1, 1)] :
        Fin 8 → ℤ × ℤ) i) →
      (∀ i, P.coroot i = (![(1, 0), (0, 1), (1, 1), (1, -1), (-1, 0), (0, -1), (-1, -1), (-1, 1)] :
        Fin 8 → ℤ × ℤ) i) →
      b.support = {3, 1} →
        b.weightSubsystem 5 {0, 1, 4, 5} (3, 0) = {1, 5} := by
  intro P b hP hr hc hb
  obtain rfl := c2_eq_of P hP hr hc
  obtain rfl := c2Base_eq_of b hb
  exact weightSubsystem_c2_long

/-- On `C₂`, `R_π = R`, `p = 5`: `(4, 4) ∈ X^π` although
`⟨(4, 4), (e₁ + e₂)^∨⟩ = 8`. Catches bounding every positive root of `R_π`.
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
theorem mem_restrictedWeightsOn_c2_univ_four :
    ∀ (P : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ)) (b : P.Base),
      (∀ x y, P.toLinearMap x y = x.1 * y.1 + x.2 * y.2) →
      (∀ i, P.root i = (![(2, 0), (0, 2), (1, 1), (1, -1), (-2, 0), (0, -2), (-1, -1), (-1, 1)] :
        Fin 8 → ℤ × ℤ) i) →
      (∀ i, P.coroot i = (![(1, 0), (0, 1), (1, 1), (1, -1), (-1, 0), (0, -1), (-1, -1), (-1, 1)] :
        Fin 8 → ℤ × ℤ) i) →
      b.support = {3, 1} →
        ((4, 4) : ℤ × ℤ) ∈ b.restrictedWeightsOn 5 Set.univ := by
  intro P b hP hr hc hb
  obtain rfl := c2_eq_of P hP hr hc
  obtain rfl := c2Base_eq_of b hb
  exact mem_restrictedWeightsOn_c2_univ

/-- Non-instance on `C₂`, `R_π = {±2e₁, ±2e₂}`, `p = 5`:
`(7, 0) ∉ X^π` (`2e₁` is simple in `R_π`). Catches the simple roots of `R` lying in `R_π`.
Catalogue: rt-def-set-x-restricted-weights-relative-r. -/
theorem not_mem_restrictedWeightsOn_c2_long_seven :
    ∀ (P : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ)) (b : P.Base),
      (∀ x y, P.toLinearMap x y = x.1 * y.1 + x.2 * y.2) →
      (∀ i, P.root i = (![(2, 0), (0, 2), (1, 1), (1, -1), (-2, 0), (0, -2), (-1, -1), (-1, 1)] :
        Fin 8 → ℤ × ℤ) i) →
      (∀ i, P.coroot i = (![(1, 0), (0, 1), (1, 1), (1, -1), (-1, 0), (0, -1), (-1, -1), (-1, 1)] :
        Fin 8 → ℤ × ℤ) i) →
      b.support = {3, 1} →
        ((7, 0) : ℤ × ℤ) ∉ b.restrictedWeightsOn 5 {0, 1, 4, 5} := by
  intro P b hP hr hc hb
  obtain rfl := c2_eq_of P hP hr hc
  obtain rfl := c2Base_eq_of b hb
  exact not_mem_restrictedWeightsOn_c2_long

/-- Non-instance on `C₂`, `p = 5`: the dot reflection `s_{2e₁,5}` is not in
`W_{2e₂,5}`, which moves weights along `ℤ · 2e₂` only. Catches generating by the dot reflections
of all roots.
Catalogue: rt-not-rank-one-reflection-group-w-p-orbits-map. -/
theorem dotReflection_long_not_mem_rankOneDotGroup_c2 :
    ∀ (P : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ)) (b : P.Base),
      (∀ x y, P.toLinearMap x y = x.1 * y.1 + x.2 * y.2) →
      (∀ i, P.root i = (![(2, 0), (0, 2), (1, 1), (1, -1), (-2, 0), (0, -2), (-1, -1), (-1, 1)] :
        Fin 8 → ℤ × ℤ) i) →
      (∀ i, P.coroot i = (![(1, 0), (0, 1), (1, 1), (1, -1), (-1, 0), (0, -1), (-1, -1), (-1, 1)] :
        Fin 8 → ℤ × ℤ) i) →
      b.support = {3, 1} →
        P.affineReflection 0 (5 - b.rhoPairing 0) ∉ b.rankOneDotGroup 5 1 := by
  intro P b hP hr hc hb h
  obtain rfl := c2_eq_of P hP hr hc
  obtain ⟨n₀, h₀⟩ := exists_zsmul_of_mem_rankOneDotGroup b 5 1 h 0
  obtain ⟨n₁, h₁⟩ := exists_zsmul_of_mem_rankOneDotGroup b 5 1 h (1, 0)
  have h₀' := congrArg Prod.fst h₀
  have h₁' := congrArg Prod.fst h₁
  simp only [affineReflection_apply, reflection_apply, c2_coroot', c2_root, c2Pair_apply,
    c2Root, c2Coroot] at h₀' h₁'
  simp at h₀' h₁'
  omega

/-- Degenerate on `SL₂`, `R_π = R`, `p = 5`: at `ν = -ρ = -1` every `⟨ν + ρ, α^∨⟩` vanishes, so
`W_F` is trivial. Catches `W_F` generated by all of `R_π`, which contains `x ↦ -x` here.
Catalogue: rt-def-root-subsystem-r-f-affine-weyl-group-w-f-attached-weight. -/
theorem weightAffineWeylGroup_sl2_neg_rho :
    ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base), P.toLinearMap = LinearMap.mul ℤ ℤ →
      (∀ u, P.root u = 2 * (u : ℤ)) → (∀ u, P.coroot u = (u : ℤ)) → b.support = {1} →
        b.weightAffineWeylGroup 5 Set.univ (-1) = ⊥ := by
  intro P b hP hr hc hb
  obtain rfl := sl2_eq_of P hP hr hc
  obtain rfl := sl2Base_eq_of b hb
  have hF : sl2Base.weightSubsystem 5 Set.univ (-1) = ∅ := by
    ext i
    simp only [Base.weightSubsystem, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, j, -, hj⟩
    apply hj
    rw [Base.shiftedPairing, sl2_coroot', sl2Base_rhoPairing]
    exact ⟨0, by ring⟩
  rw [Base.weightAffineWeylGroup, affineWeylGroupLevelOn, hF]
  simp

/-- Non-instance on `SL₂`, `p = 5`: the linear reflection `s_α` (`x ↦ -x`) is not in
`W_{α,5}`. Catches generating by the linear-action reflections `s_{α,mp}`, of which `s_α` is
the one with `m = 0`.
Catalogue: rt-not-rank-one-reflection-group-w-p-orbits-map. -/
theorem affineReflection_zero_not_mem_rankOneDotGroup_sl2 :
    ∀ (P : RootPairing ℤˣ ℤ ℤ ℤ) (b : P.Base), P.toLinearMap = LinearMap.mul ℤ ℤ →
      (∀ u, P.root u = 2 * (u : ℤ)) → (∀ u, P.coroot u = (u : ℤ)) → b.support = {1} →
        P.affineReflection 1 0 ∉ b.rankOneDotGroup 5 1 := by
  intro P b hP hr hc hb
  obtain rfl := sl2_eq_of P hP hr hc
  obtain rfl := sl2Base_eq_of b hb
  exact affineReflection_zero_not_mem_rankOneDotGroup

end SubsystemSanity
