import Canon.RepresentationTheory.Modular.AlcoveSign
import Canon.RepresentationTheory.Modular.QuantumGroup.InducedModule
import Canon.LinearAlgebra.RootSystem.Parabolic
import Mathlib.Algebra.Field.Rat

open RootPairing

namespace AlcoveSignSanity

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- `-1 ≠ 1` in `ℤˣ`. -/
lemma units_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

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
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp only [unitsScale_apply,
      Units.val_one, mul_one, LinearMap.mul_apply_apply, Units.val_neg, Int.reduceNeg, mul_neg,
      map_neg, LinearMap.neg_apply, neg_neg]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceMul, Int.reduceSub, Equiv.neg_apply, Units.val_neg,
        Int.reduceNeg, mul_neg, map_neg, LinearMap.neg_apply, neg_mul, sub_neg_eq_add,
        Int.reduceAdd, neg_neg]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceSub, Equiv.neg_apply, Units.val_neg, Int.reduceNeg, mul_neg,
        sub_neg_eq_add, Int.reduceAdd, neg_neg, map_neg, LinearMap.neg_apply]

lemma sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp only [sl2, unitsScale_apply]

lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp only [sl2,
    LinearMap.flip_apply, unitsScale_apply, one_mul, LinearMap.mul_apply_apply]

lemma sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]; simp only [sl2, unitsScale_apply, one_mul,
      LinearMap.mul_apply_apply, mul_assoc]

lemma sl2_reflectionPerm (u v : ℤˣ) : sl2.reflectionPerm u v = -v := rfl

/-- The base `{α}`, `α = 2`, of `sl2`. -/
def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)

lemma sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

lemma sl2Base_not_isPos_neg_one : ¬ sl2Base.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
    simp only [sl2, sl2Base, Int.reduceNeg, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one, mul_one, Int.neg_pos, Int.reduceLT,
        not_false_eq_true, unitsScale_apply, Units.val_neg, Units.val_one, mul_neg,
        Int.zsmul_eq_mul, neg_mul, one_mul, Finset.sum_singleton]

lemma sl2Base_isPos_iff (u : ℤˣ) : sl2Base.IsPos u ↔ u = 1 := by
  rcases units_int_cases u with rfl | rfl
  · exact iff_of_true sl2Base_isPos_one rfl
  · exact iff_of_false sl2Base_not_isPos_neg_one units_neg_one_ne_one

lemma sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, sl2Base_isPos_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma sl2_rhoPairing (u : ℤˣ) : sl2Base.rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

lemma sl2_shiftedPairing (μ : ℤ) (u : ℤˣ) : sl2Base.shiftedPairing μ u = (μ + 1) * u := by
  rw [Base.shiftedPairing, sl2_coroot', sl2_rhoPairing]; ring

/-- The reflection `s = s_α` as an element of the Weyl group of `sl2`. -/
def sl2S : sl2.weylGroup := weylGroup.ofIdx sl2 1

lemma sl2_weylGroupToPerm_s_inv (u : ℤˣ) : sl2.weylGroupToPerm sl2S⁻¹ u = -u := by
  rw [map_inv]; rfl

lemma sl2_weylGroupToPerm_one_inv (u : ℤˣ) : sl2.weylGroupToPerm 1⁻¹ u = u := by
  rw [inv_one, map_one, Equiv.Perm.one_apply]

/-- A product over the roots of `sl2` satisfying `q`, when `q` holds exactly at `1`. -/
lemma prod_filter_units_single {K : Type*} [CommMonoid K] (q : ℤˣ → Prop)
    {_ : DecidablePred q} (f : ℤˣ → K) (hq : ∀ u, q u ↔ u = 1) :
    ∏ u ∈ Finset.univ.filter q, f u = f 1 := by
  rw [Finset.prod_filter, Fintype.prod_eq_single 1 fun u hu => if_neg (by rwa [hq]),
    if_pos ((hq 1).2 rfl)]

/-- A product over the roots of `sl2` satisfying `q`, when `q` never holds. -/
lemma prod_filter_units_empty {K : Type*} [CommMonoid K] (q : ℤˣ → Prop)
    {_ : DecidablePred q} (f : ℤˣ → K) (hq : ∀ u, ¬ q u) :
    ∏ u ∈ Finset.univ.filter q, f u = 1 := by
  rw [Finset.prod_filter]; exact Finset.prod_eq_one fun u _ => if_neg (hq u)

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

/-- The root datum of `C₂ = Sp₄`: `X = Y = ℤ²`, roots `±2eᵢ` with coroots `±eᵢ` and
roots `±e₁ ± e₂` with coroots `±e₁ ± e₂`. -/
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

lemma c2_reflectionPerm (i j : Fin 8) : c2.reflectionPerm i j = c2Refl i j := rfl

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

/-- The reflection `s_{2e₁}` as an element of the Weyl group of `c2`. -/
def c2S : c2.weylGroup := weylGroup.ofIdx c2 0

lemma c2_weylGroupToPerm_ofIdx_inv (i j : Fin 8) :
    c2.weylGroupToPerm (weylGroup.ofIdx c2 i)⁻¹ j = c2Refl i j := by
  rw [map_inv]; rfl

/-- The rotation `w = s_{2e₁} s_{e₁ - e₂}` of order 4 in the Weyl group of `c2` (not an
involution: `w⁻¹(2e₁) = -2e₂`, `w(2e₁) = 2e₂`). -/
noncomputable def c2W : c2.weylGroup := weylGroup.ofIdx c2 0 * weylGroup.ofIdx c2 3

lemma c2W_inv_apply (j : Fin 8) : c2.weylGroupToPerm c2W⁻¹ j = c2Refl 3 (c2Refl 0 j) := by
  rw [c2W, mul_inv_rev, map_mul, Equiv.Perm.mul_apply, c2_weylGroupToPerm_ofIdx_inv,
    c2_weylGroupToPerm_ofIdx_inv]

/-- A product over the `α` satisfying `q` equals the product over a finset `F`. -/
lemma prod_filter_eq' {ι K : Type*} [Fintype ι] [CommMonoid K] (q : ι → Prop)
    {_ : DecidablePred q} (F : Finset ι) (f : ι → K) (hq : ∀ a, q a ↔ a ∈ F) :
    ∏ a ∈ Finset.univ.filter q, f a = ∏ a ∈ F, f a := by
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq]

/-- A sign product over a set of roots that is a given finset. -/
lemma rootSignProd_eq_prod {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (S : Set ι) (F : Finset ι) (hS : ∀ α, α ∈ S ↔ α ∈ F) (ω : M) :
    P.rootSignProd S ω = ∏ α ∈ F, (-1 : ℤˣ) ^ P.coroot' α ω := by
  rw [RootPairing.rootSignProd]
  congr 1
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS]

/-- If `S ⊆ {γ}` and every root in `ℤ root γ` has index in `F`, at most `F.card` roots
`α` satisfy `root (e α) ∈ ℤ(root '' S)`. -/
lemma c2_ncard_preimage_le {S : Finset (Fin 8)} {γ : Fin 8} (hS : S ⊆ {γ}) (F : Finset (Fin 8))
    (hF : ∀ (a : ℤ) (β : Fin 8), a • c2Root γ = c2Root β → β ∈ F) (e : Equiv.Perm (Fin 8)) :
    (e ⁻¹' {β | c2.root β ∈ Submodule.span ℤ (c2.root '' (S : Set (Fin 8)))}).ncard ≤ F.card := by
  calc _ ≤ (e ⁻¹' (F : Set (Fin 8))).ncard := Set.ncard_le_ncard (Set.preimage_mono fun β hβ => ?_)
    _ = F.card := by
      rw [Set.ncard_preimage_of_injective_subset_range e.injective
        (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _), Set.ncard_coe_finset]
  have hle : Submodule.span ℤ (c2.root '' (S : Set (Fin 8))) ≤ Submodule.span ℤ {c2Root γ} := by
    rw [← Set.image_singleton]
    exact Submodule.span_mono (Set.image_mono (by rw [← Finset.coe_singleton]; exact hS))
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hle hβ)
  exact hF a β ha

/-- For `SL₂`, `⟨μ + ρ, u^∨⟩ = 0` at `μ = -ρ = -1` for every root `u`, so `R_{-ρ} = R`
(the shift is by `+ρ`, the dot-action convention).
Catalogue: rt-def-good-wp-orbit. -/
theorem sl2_shiftedPairing_neg_rho (u : ℤˣ) : sl2Base.shiftedPairing (-1) u = 0 := by
  rw [Base.shiftedPairing, sl2_coroot', sl2_rhoPairing]; ring

/-- The integer `⟨μ + ρ, α^∨⟩` written out in `IsGoodOrbit` is the shifted pairing
`b.shiftedPairing μ α = ⟨μ, α^∨⟩ + b.rhoPairing α` of the neighbouring notions: a set `Γ` of
weights is good for `p` exactly when each `μ ∈ Γ` has
`{α | p ∣ b.shiftedPairing μ α} = w(ℤΣ' ∩ R)` for some `w` and some set `Σ'` of simple roots. -/
theorem isGoodOrbit_iff_shiftedPairing {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) (p : ℕ) (Γ : Set M) :
    b.IsGoodOrbit p Γ ↔ ∀ μ ∈ Γ, ∃ w : P.weylGroup, ∃ S ⊆ b.support,
      {α | (p : ℤ) ∣ b.shiftedPairing μ α} =
        {α | P.root (P.weylGroupToPerm w⁻¹ α) ∈ Submodule.span ℤ (P.root '' (S : Set ι))} :=
  Iff.rfl

/-- Characterisation (AJS 13.3, regular orbits are good): a set of weights `μ` with `R_μ = ∅` is
good, with `w = 1`, `Σ' = ∅`.
Catalogue: rt-def-good-wp-orbit. -/
theorem isGoodOrbit_of_regular {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (p : ℕ) (Γ : Set M)
    (hΓ : ∀ μ ∈ Γ, ∀ α, ¬ (p : ℤ) ∣ b.shiftedPairing μ α) : b.IsGoodOrbit p Γ := by
  intro μ hμ
  refine ⟨1, ∅, Finset.empty_subset _, ?_⟩
  ext α
  simp only [Set.mem_ofPred_eq, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
    Submodule.mem_bot, inv_one, map_one, Equiv.Perm.one_apply]
  exact iff_of_false (hΓ μ hμ α) (P.ne_zero (i := α))

/-- For `SL₂` the orbit of `-ρ = -1` (all roots singular, `R_μ = R`) is good, with `w = 1`,
`Σ' = Σ`: `R_μ = ℤα ∩ R`.
Catalogue: rt-def-good-wp-orbit. -/
theorem sl2_isGoodOrbit_neg_rho (p : ℕ) : sl2Base.IsGoodOrbit p {-1} := by
  rintro μ rfl
  refine ⟨1, {1}, subset_rfl, ?_⟩
  ext α
  have hL : (p : ℤ) ∣ sl2Base.shiftedPairing (-1) α := by
    rw [sl2_shiftedPairing]; simp only [Int.reduceNeg, neg_add_cancel, zero_mul, dvd_zero]
  have hR : sl2.root (sl2.weylGroupToPerm 1⁻¹ α) ∈
      Submodule.span ℤ (sl2.root '' (({1} : Finset ℤˣ) : Set ℤˣ)) := by
    rw [sl2_weylGroupToPerm_one_inv, Finset.coe_singleton, Set.image_singleton,
      Submodule.mem_span_singleton, sl2_root, sl2_root]
    exact ⟨(α : ℤ), by rw [smul_eq_mul, Units.val_one]; ring⟩
  exact iff_of_true hL hR

/-- For `SL₂` and every `p` the set `R_μ` of the weight `μ = -ρ = -1` is the whole root system,
as `⟨-ρ + ρ, α^∨⟩ = 0`, and the orbit of `-ρ` is good. -/
theorem sl2_isGoodOrbit_neg_rho_univ (p : ℕ) :
    {α | (p : ℤ) ∣ sl2Base.shiftedPairing (-1) α} = Set.univ ∧ sl2Base.IsGoodOrbit p {-1} :=
  ⟨Set.eq_univ_of_forall fun u => by
    rw [Set.mem_ofPred_eq, sl2_shiftedPairing_neg_rho]
    exact dvd_zero _, sl2_isGoodOrbit_neg_rho p⟩

/-- For `C₂`, a weight `μ` whose `R_μ` for `p` consists of the four short roots
`±(e₁ + e₂), ±(e₁ - e₂)` is not good: every `w(ℤΣ' ∩ R)` has 0, 2 or 8 roots. -/
lemma c2_not_isGoodOrbit_of_short (p : ℕ) (μ : ℤ × ℤ)
    (hA : {α | (p : ℤ) ∣ c2Base.shiftedPairing μ α} =
      ((({2, 3, 6, 7} : Finset (Fin 8))) : Set (Fin 8))) : ¬ c2Base.IsGoodOrbit p {μ} := by
  intro h
  obtain ⟨w, S, hS, hset⟩ := (isGoodOrbit_iff_shiftedPairing _ _ _).1 h μ rfl
  change _ = c2.weylGroupToPerm w⁻¹ ⁻¹'
    {β | c2.root β ∈ Submodule.span ℤ (c2.root '' (S : Set (Fin 8)))} at hset
  rw [hA] at hset
  have h4 := congrArg Set.ncard hset
  rw [Set.ncard_coe_finset] at h4
  by_cases h1 : (1 : Fin 8) ∈ S
  · by_cases h3 : (3 : Fin 8) ∈ S
    · have h0 : (0 : Fin 8) ∈ c2.weylGroupToPerm w⁻¹ ⁻¹'
          {β | c2.root β ∈ Submodule.span ℤ (c2.root '' (S : Set (Fin 8)))} := by
        refine Submodule.span_mono (Set.image_mono ?_) (c2Base.root_mem_span_int _)
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h3
        · rw [Finset.mem_singleton.mp hj]; exact h1
      rw [← hset] at h0
      exact absurd h0 (by decide)
    · have hS1 : S ⊆ {1} := fun j hj => by
        rcases Finset.mem_insert.mp (hS hj) with rfl | hj'
        · exact absurd hj h3
        · exact hj'
      have := c2_ncard_preimage_le hS1 {1, 5} (fun a β hβ => by
        have key : (c2Root β).1 = 0 := by
          rw [← hβ, Prod.smul_fst, smul_eq_mul]
          exact mul_eq_zero_of_right a rfl
        clear hβ; revert β; decide) (c2.weylGroupToPerm w⁻¹)
      rw [← hset, Set.ncard_coe_finset] at this
      exact absurd this (by decide)
  · have hS3 : S ⊆ {3} := fun j hj => by
      rcases Finset.mem_insert.mp (hS hj) with hj' | hj'
      · exact Finset.mem_singleton.mpr hj'
      · exact absurd (Finset.mem_singleton.mp hj' ▸ hj) h1
    have := c2_ncard_preimage_le hS3 {3, 7} (fun a β hβ => by
      have key : (c2Root β).1 + (c2Root β).2 = 0 := by
        rw [← hβ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
        change a * 1 + a * (-1) = 0
        ring
      clear hβ; revert β; decide) (c2.weylGroupToPerm w⁻¹)
    rw [← hset, Set.ncard_coe_finset] at this
    exact absurd this (by decide)

/-- For `C₂`, `p = 2` and `μ = e₁` (`μ + ρ = (3, 1)`), `R_μ = {±(e₁ + e₂), ±(e₁ - e₂)}` has
4 roots, while every `w(ℤΣ' ∩ R)` has 0, 2 or 8; so `{μ}` is not good.
Catalogue: rt-def-good-wp-orbit. -/
theorem c2_not_isGoodOrbit : ¬ c2Base.IsGoodOrbit 2 {(1, 0)} :=
  c2_not_isGoodOrbit_of_short 2 (1, 0) (by
    ext α
    rw [Set.mem_ofPred_eq, Finset.mem_coe, c2_shiftedPairing, c2Pair_apply]
    revert α; decide)

/-- For `C₂`, `p = 4` and `μ = e₂` the shift is by `+ρ`: `μ + ρ = (2, 2)`, so `R_μ` consists of
the four short roots `±(e₁ + e₂), ±(e₁ - e₂)` and `{μ}` is not good. With `μ - ρ = (-2, 0)` in
place of `μ + ρ` it would be `{±2e₂}`, and `{μ}` would be good. -/
theorem c2_not_isGoodOrbit_four : ¬ c2Base.IsGoodOrbit 4 {(0, 1)} :=
  c2_not_isGoodOrbit_of_short 4 (0, 1) (by
    ext α
    rw [Set.mem_ofPred_eq, Finset.mem_coe, c2_shiftedPairing, c2Pair_apply]
    revert α; decide)

/-- For `C₂`, `p = 4` and `μ = -e₂` (`μ + ρ = (2, 0)`), `R_μ = {±2e₂} = ℤΣ' ∩ R` for
`Σ' = {2e₂}`, so `{μ}` is good. With `μ - ρ = (-2, -2)` in place of `μ + ρ` it would consist of
the four short roots, and `{μ}` would not be good. -/
theorem c2_isGoodOrbit_four : c2Base.IsGoodOrbit 4 {(0, -1)} := by
  rw [isGoodOrbit_iff_shiftedPairing]
  rintro μ rfl
  refine ⟨1, {1}, by decide, ?_⟩
  ext α
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, c2_shiftedPairing, c2Pair_apply, inv_one, map_one,
    Equiv.Perm.one_apply, Finset.coe_singleton, Set.image_singleton,
    Submodule.mem_span_singleton, c2_root, c2_root]
  constructor
  · intro h
    have h15 : α = 1 ∨ α = 5 := by revert α; decide
    rcases h15 with rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨-1, by decide⟩
  · rintro ⟨a, ha⟩
    have key : (c2Root α).1 = 0 := by
      rw [← ha, Prod.smul_fst, smul_eq_mul]
      exact mul_eq_zero_of_right a rfl
    clear ha; revert α; decide

/-- Every weight of `Γ` has to satisfy the condition: for `C₂` and `p = 4` the set `{e₂, -e₂}` is
not good, because `e₂` is not (`c2_not_isGoodOrbit_four`), although `-e₂` is
(`c2_isGoodOrbit_four`). The two weights do not lie in one orbit of `W_p`. -/
theorem c2_not_isGoodOrbit_four_pair : ¬ c2Base.IsGoodOrbit 4 {(0, 1), (0, -1)} := fun h =>
  c2_not_isGoodOrbit_four fun μ hμ => h μ (by
    rw [Set.mem_singleton_iff.1 hμ]
    exact Set.mem_insert _ _)

/-- For `C₂`, `p = 3` and `μ = e₁` (`μ + ρ = (3, 1)`), `R_μ = {±2e₁}`; `2e₁` is not simple,
but `R_μ = w(ℤΣ' ∩ R)` for `w = s_{e₁ - e₂}` and `Σ' = {2e₂}`, so `{μ}` is good: the same weight
that is bad for `p = 2` (`c2_not_isGoodOrbit`), and an orbit that needs `w ≠ 1`.
Catalogue: rt-def-good-wp-orbit. -/
theorem c2_isGoodOrbit_three : c2Base.IsGoodOrbit 3 {(1, 0)} := by
  rw [isGoodOrbit_iff_shiftedPairing]
  rintro μ rfl
  refine ⟨weylGroup.ofIdx c2 3, {1}, by decide, ?_⟩
  ext α
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, c2_shiftedPairing, c2Pair_apply,
    c2_weylGroupToPerm_ofIdx_inv, Finset.coe_singleton, Set.image_singleton,
    Submodule.mem_span_singleton, c2_root, c2_root]
  constructor
  · intro h
    have h04 : α = 0 ∨ α = 4 := by revert α; decide
    rcases h04 with rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨-1, by decide⟩
  · rintro ⟨a, ha⟩
    have key : (c2Root (c2Refl 3 α)).1 = 0 := by
      rw [← ha, Prod.smul_fst, smul_eq_mul]
      exact mul_eq_zero_of_right a rfl
    clear ha; revert α; decide

/-- `w = s_β` acts on root indices through `reflectionPerm β`. -/
lemma weylGroupToPerm_ofIdx_inv {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (β α : ι) :
    P.weylGroupToPerm (weylGroup.ofIdx P β)⁻¹ α = P.reflectionPerm β α := by
  rw [map_inv]
  change (P.reflectionPerm β)⁻¹ α = _
  rw [P.reflectionPerm_inv]

/-- Characterisation (the dot action of `s_{β,np}` on `R_μ`): with `ρ ∈ X` pairing with every
coroot as `b.rhoPairing`, the weight `s_{β,np}·μ = μ - (⟨μ + ρ, β^∨⟩ - np)β` pairs with `α^∨` as
`μ` does with `(s_β α)^∨`, up to a multiple of `p`.
Catalogue: rt-def-good-wp-orbit. -/
theorem shiftedPairing_dotReflection {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) (ρ : M)
    (hρ : ∀ α, P.coroot' α ρ = b.rhoPairing α) (p : ℕ) (β : ι) (n : ℤ) (μ : M) (α : ι) :
    b.shiftedPairing (μ - (b.shiftedPairing μ β - n * p) • P.root β) α =
      b.shiftedPairing μ (P.reflectionPerm β α) + n * p * P.pairing β α := by
  have hs : ∀ (ν : M) (γ : ι), b.shiftedPairing ν γ = P.coroot' γ (ν + ρ) := fun ν γ => by
    rw [Base.shiftedPairing, map_add, hρ]
  rw [hs, hs, hs, ← P.coroot'_reflection, P.reflection_apply, sub_add_eq_add_sub, map_sub, map_sub,
    map_smul, map_smul, P.root_coroot'_eq_pairing, smul_eq_mul, smul_eq_mul]
  ring

/-- Characterisation (AJS 13.3, last sentence): goodness passes from `μ` to its image under the
dot action of an affine reflection `s_{β,np}`, since `R_{s·μ} = s_β(R_μ)`; so along a `W_p`-orbit
it is enough to check one weight.
Catalogue: rt-def-good-wp-orbit. -/
theorem isGoodOrbit_dotReflection {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) (ρ : M)
    (hρ : ∀ α, P.coroot' α ρ = b.rhoPairing α) (p : ℕ) (β : ι) (n : ℤ) (μ : M)
    (h : b.IsGoodOrbit p {μ}) :
    b.IsGoodOrbit p {μ - (b.shiftedPairing μ β - n * p) • P.root β} := by
  rw [isGoodOrbit_iff_shiftedPairing] at h ⊢
  rintro ν rfl
  obtain ⟨w, S, hS, hset⟩ := h μ rfl
  refine ⟨weylGroup.ofIdx P β * w, S, hS, ?_⟩
  ext α
  have hα : P.reflectionPerm β α ∈ {α | (p : ℤ) ∣ b.shiftedPairing μ α} ↔
      P.reflectionPerm β α ∈ {α | P.root (P.weylGroupToPerm w⁻¹ α) ∈
        Submodule.span ℤ (P.root '' (S : Set ι))} := by rw [hset]
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hα
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, shiftedPairing_dotReflection b ρ hρ, mul_inv_rev,
    map_mul, Equiv.Perm.mul_apply, weylGroupToPerm_ofIdx_inv, ← hα,
    mul_comm n, mul_assoc]
  exact Int.dvd_add_left (Dvd.intro _ rfl)

/-- Characterisation (AJS 13.3, last sentence): a set of weights reached from one good weight
`μ₀` by successive dot actions of affine reflections `s_{β,np}` (a subset of the `W_p`-orbit of
`μ₀`) is good.
Catalogue: rt-def-good-wp-orbit. -/
theorem isGoodOrbit_of_dotOrbit {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) (ρ : M)
    (hρ : ∀ α, P.coroot' α ρ = b.rhoPairing α) (p : ℕ) (μ₀ : M) (Γ : Set M)
    (hΓ : ∀ μ ∈ Γ, Relation.ReflTransGen
      (fun x y : M => ∃ (β : ι) (n : ℤ), y = x - (b.shiftedPairing x β - n * p) • P.root β) μ₀ μ)
    (h : b.IsGoodOrbit p {μ₀}) : b.IsGoodOrbit p Γ := by
  intro μ hμ
  have key : ∀ ν, Relation.ReflTransGen
      (fun x y : M => ∃ (β : ι) (n : ℤ), y = x - (b.shiftedPairing x β - n * p) • P.root β) μ₀ ν →
      b.IsGoodOrbit p {ν} := by
    intro ν hν
    induction hν with
    | refl => exact h
    | tail _ hstep ih =>
      obtain ⟨β, n, rfl⟩ := hstep
      exact isGoodOrbit_dotReflection b ρ hρ p β n _ ih
  exact key μ (hΓ μ hμ) μ rfl

/-- Characterisation (AJS 13.3; agreement with `RootPairing.stabilizerRoots`): when `ρ ∈ X` pairs
with every coroot as `b.rhoPairing`, the set `{α | p ∣ ⟨μ + ρ, α^∨⟩}` inlined in `IsGoodOrbit`
is `R_μ = P.stabilizerRoots ρ p μ`.
Catalogue: rt-def-good-wp-orbit. -/
theorem setOf_dvd_shiftedPairing_eq_stabilizerRoots {ι M N : Type*} [Fintype ι]
    [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) (ρ : M)
    (hρ : ∀ α, P.coroot' α ρ = b.rhoPairing α) (p : ℕ) (μ : M) :
    {α | (p : ℤ) ∣ b.shiftedPairing μ α} = P.stabilizerRoots ρ p μ := by
  ext α
  rw [Set.mem_ofPred_eq, RootPairing.stabilizerRoots, Set.mem_ofPred_eq, Base.shiftedPairing,
    ← hρ, map_add]
  rfl

/-- For `SL₂`, `σ - μ = 1`: `R(1) = {α}` and `R(-1) = {-α}`.
Catalogue: rt-def-sets-r-r-relative-auxiliary-weight. -/
theorem sl2_auxSignRoots :
    sl2.auxSignRoots (1 : ℤ) 0 1 = {1} ∧ sl2.auxSignRoots (1 : ℤ) 0 (-1) = {-1} := by
  constructor <;> ext u <;>
    simp only [RootPairing.auxSignRoots, Set.mem_ofPred_eq, sl2_coroot', Set.mem_singleton_iff] <;>
    rcases units_int_cases u with rfl | rfl <;> norm_num [units_neg_one_ne_one.symm]

/-- Degenerate: for `σ = μ` both `R(1)` and `R(-1)` are empty (the inequality is strict).
Catalogue: rt-def-sets-r-r-relative-auxiliary-weight. -/
theorem auxSignRoots_self {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (μ : M) (ε : ℤˣ) : P.auxSignRoots μ μ ε = ∅ := by
  ext α; simp only [auxSignRoots, sub_self, map_zero, mul_zero, lt_self_iff_false,
    Set.ofPred_false, Set.mem_empty_iff_false]

/-- Characterisation (AJS 13.11): if `⟨σ - μ, γ^∨⟩ = 0` (e.g. `γ ∈ R'`), then `s_γ R(ε) = R(ε)`.
Catalogue: rt-def-sets-r-r-relative-auxiliary-weight. -/
theorem reflectionPerm_mem_auxSignRoots_iff {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (σ μ : M) (ε : ℤˣ) {γ : ι} (hγ : P.coroot' γ (σ - μ) = 0)
    (α : ι) : P.reflectionPerm γ α ∈ P.auxSignRoots σ μ ε ↔ α ∈ P.auxSignRoots σ μ ε := by
  simp only [RootPairing.auxSignRoots, Set.mem_ofPred_eq, ← P.coroot'_reflection,
    P.reflection_apply, hγ, zero_smul, sub_zero]

/-- For `SL₂`, `p = 3`, `μ = -1` (`R' = R`), `w = 1`, `β = α`:
`z_a(1, α) = (-1)^{⟨1, α^∨⟩} = -1`, while for `μ = 0` (`R' = ∅`) `z_a(1, α) = 1`.
Catalogue: rt-not-auxiliary-sign-products-z-z-b-z-c. -/
theorem sl2_auxSignProdA :
    sl2Base.auxSignProdA 3 (-1) 1 1 1 = -1 ∧ sl2Base.auxSignProdA 3 0 1 1 1 = 1 := by
  constructor
  · rw [Base.auxSignProdA, RootPairing.rootSignProd, prod_filter_units_single, sl2_coroot']
    · simp only [Units.val_one, mul_one, zpow_ofNat, pow_one]
    · intro u
      rcases units_int_cases u with rfl | rfl <;>
        simp only [sl2Base_isPos_iff, sl2_reflectionPerm, Nat.cast_ofNat, Int.reduceNeg, inv_one,
            MonoidHom.domRestrict_apply, OneMemClass.coe_one, Equiv.indexHom_apply,
            Equiv.toHom_one, Hom.indexEquiv_one, Equiv.refl_apply, sl2_shiftedPairing,
            neg_add_cancel, zero_mul, dvd_zero, and_true, Set.mem_ofPred_eq, neg_units_ne_self,
            not_false_eq_true, and_self, neg_neg, not_true_eq_false]
  · rw [Base.auxSignProdA, RootPairing.rootSignProd, prod_filter_units_empty]
    intro u
    rcases units_int_cases u with rfl | rfl <;>
      simp only [sl2Base_isPos_iff, sl2_reflectionPerm, Nat.cast_ofNat, inv_one,
          MonoidHom.domRestrict_apply, OneMemClass.coe_one, Equiv.indexHom_apply, Equiv.toHom_one,
          Hom.indexEquiv_one, Equiv.refl_apply, sl2_shiftedPairing, zero_add, one_mul,
          Set.mem_ofPred_eq, neg_units_ne_self, not_false_eq_true, Units.val_one, Int.reduceDvd,
          and_false, neg_neg, not_true_eq_false, Units.val_neg, Int.reduceNeg, dvd_neg, and_self]

/-- For `SL₂`, `p = 3`, `w = 1`, `β = α`: for `μ = 2` (`⟨μ + ρ, α^∨⟩ = 3`, `α ∈ R'_1`)
`z_b(1, α) = -1`; for `μ = -1` (`α ∈ R'_0`, not `R'_1`) `z_b(1, α) = 1`.
Catalogue: rt-not-auxiliary-sign-products-z-z-b-z-c. -/
theorem sl2_auxSignProdB :
    sl2Base.auxSignProdB 3 2 1 1 1 = -1 ∧ sl2Base.auxSignProdB 3 (-1) 1 1 1 = 1 := by
  constructor
  · rw [Base.auxSignProdB, RootPairing.rootSignProd, prod_filter_units_single, sl2_coroot']
    · simp only [Units.val_one, mul_one, zpow_ofNat, pow_one]
    · intro u
      rcases units_int_cases u with rfl | rfl <;>
        simp only [sl2Base_isPos_iff, sl2_reflectionPerm, inv_one, MonoidHom.domRestrict_apply,
            OneMemClass.coe_one, Equiv.indexHom_apply, Equiv.toHom_one, Hom.indexEquiv_one,
            Equiv.refl_apply, sl2_shiftedPairing, Int.reduceAdd, Nat.cast_ofNat, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, mul_eq_left₀, Units.val_eq_one,
            Set.mem_ofPred_eq, neg_units_ne_self, and_self, neg_neg, not_true_eq_false]
  · rw [Base.auxSignProdB, RootPairing.rootSignProd, prod_filter_units_empty]
    intro u
    rcases units_int_cases u with rfl | rfl <;>
      simp only [sl2Base_isPos_iff, sl2_reflectionPerm, Int.reduceNeg, inv_one,
          MonoidHom.domRestrict_apply, OneMemClass.coe_one, Equiv.indexHom_apply, Equiv.toHom_one,
          Hom.indexEquiv_one, Equiv.refl_apply, sl2_shiftedPairing, neg_add_cancel, zero_mul,
          Nat.cast_ofNat, OfNat.zero_ne_ofNat, and_false, Set.ofPred_false,
          Set.mem_empty_iff_false, not_false_eq_true]

/-- For `SL₂`, `R(α) = ∅` (`β = α` itself is excluded), so `z_c(ω, α) = 1` for every
`w` and `ω`, although `(-1)^{⟨ω, α^∨⟩} = -1` for `ω = 1`.
Catalogue: rt-not-auxiliary-sign-products-z-z-b-z-c. -/
theorem sl2_auxSignProdC (w : sl2.weylGroup) (ω : ℤ) : sl2Base.auxSignProdC w 1 ω = 1 := by
  rw [Base.auxSignProdC, RootPairing.rootSignProd, prod_filter_units_empty]
  intro u hu
  simp only [Set.mem_ofPred_eq, Base.reflectionInversions, sl2Base_isPos_iff] at hu
  exact hu.1.1 hu.1.2.1

/-- Characterisation (AJS 13.19): `z_c(ω + ω', β) = z_c(ω, β) z_c(ω', β)`.
Catalogue: rt-not-auxiliary-sign-products-z-z-b-z-c. -/
theorem auxSignProdC_add {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (w : P.weylGroup) (β : ι) (ω ω' : M) :
    b.auxSignProdC w β (ω + ω') = b.auxSignProdC w β ω * b.auxSignProdC w β ω' := by
  simp only [Base.auxSignProdC, RootPairing.rootSignProd, map_add, zpow_add,
    Finset.prod_mul_distrib]

/-- For `C₂`, `β = e₁ + e₂`: `R(β) = {2e₁, 2e₂}`; at `w = s_{2e₁}` only `w⁻¹(2e₂) > 0`, so
`z_c(e₁, β) = (-1)^{⟨e₁, e₂⟩} = 1` (dropping `w⁻¹α > 0` would give `-1`).
Catalogue: rt-not-auxiliary-sign-products-z-z-b-z-c. -/
theorem c2_auxSignProdC : c2Base.auxSignProdC c2S 2 (1, 0) = 1 := by
  rw [Base.auxSignProdC, rootSignProd_eq_prod c2 _ {1}, Finset.prod_singleton, c2_coroot']
  · rfl
  · intro α
    rw [Set.mem_ofPred_eq, Base.reflectionInversions, Set.mem_ofPred_eq, c2Base_isPos_iff,
      c2Base_isPos_iff, c2_reflectionPerm, c2S, c2_weylGroupToPerm_ofIdx_inv, c2Base_isPos_iff]
    revert α; decide

/-- For `C₂`, `β = e₁ + e₂` (`R(β) = {2e₁, 2e₂}`), at the rotation `w = s_{2e₁} s_{e₁ - e₂}`
only `w⁻¹(2e₂) = 2e₁ > 0`, so `z_c(e₁, β) = (-1)^{⟨e₁, e₂⟩} = 1`; reading `wα` would give `-1`.
Catalogue: rt-not-auxiliary-sign-products-z-z-b-z-c. -/
theorem c2_auxSignProdC_rotation : c2Base.auxSignProdC c2W 2 (1, 0) = 1 := by
  rw [Base.auxSignProdC, rootSignProd_eq_prod c2 _ {1}, Finset.prod_singleton, c2_coroot']
  · rfl
  · intro α
    rw [Set.mem_ofPred_eq, Base.reflectionInversions, Set.mem_ofPred_eq, c2Base_isPos_iff,
      c2Base_isPos_iff, c2_reflectionPerm, c2W_inv_apply, c2Base_isPos_iff]
    revert α; decide

/-- For `C₂`, `p = 2`, `μ = (-3, -3)`, `β = 2e₁`, at the rotation `w`: the index set is
`{2e₁}`, so `z_a(e₁, 2e₁) = -1`; reading `α ∈ R'` in place of `w⁻¹α ∈ R'` gives `1`.
Catalogue: rt-not-auxiliary-sign-products-z-z-b-z-c. -/
theorem c2_auxSignProdA_rotation : c2Base.auxSignProdA 2 (-3, -3) c2W 0 (1, 0) = -1 := by
  rw [Base.auxSignProdA, rootSignProd_eq_prod c2 _ {0}, Finset.prod_singleton, c2_coroot']
  · rfl
  · intro α
    rw [Set.mem_ofPred_eq, c2Base_isPos_iff, c2Base_isPos_iff, c2_reflectionPerm, c2W_inv_apply,
      c2_shiftedPairing, c2Pair_apply]
    revert α; decide

/-- For `C₂`, `p = 2`, `μ = (-3, -3)`, `β = 2e₁`, at the rotation `w`: the index set is
`{2e₁}`, so `z_b(e₁, 2e₁) = -1`; reading `α ∈ R'_1` or `wα ∈ R'_1` gives `1`.
Catalogue: rt-not-auxiliary-sign-products-z-z-b-z-c. -/
theorem c2_auxSignProdB_rotation : c2Base.auxSignProdB 2 (-3, -3) c2W 0 (1, 0) = -1 := by
  rw [Base.auxSignProdB, rootSignProd_eq_prod c2 _ {0}, Finset.prod_singleton, c2_coroot']
  · rfl
  · intro α
    rw [Set.mem_ofPred_eq, c2Base_isPos_iff, c2Base_isPos_iff, c2_reflectionPerm, c2W_inv_apply,
      c2_shiftedPairing, c2Pair_apply]
    revert α; decide

/-- Characterisation (agreement with `RootPairing.Base.inversionSet` of
`Canon.LinearAlgebra.RootSystem.Parabolic`): `R(β) = {α > 0 | s_β⁻¹α < 0} \ {β}`, the inversion
set of `s_β` with `β` removed.
Catalogue: rt-not-auxiliary-sign-products-z-z-b-z-c. -/
theorem reflectionInversions_eq_inversionSet_diff {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) (β : ι) :
    b.reflectionInversions β = b.inversionSet (weylGroup.ofIdx P β) \ {β} := by
  ext α
  have h : P.weylGroupToPerm (weylGroup.ofIdx P β)⁻¹ α = P.reflectionPerm β α := by
    rw [map_inv, ← P.reflectionPerm_inv β]; rfl
  simp only [Base.reflectionInversions, Base.inversionSet, Set.mem_sdiff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, h]
  tauto

/-- Characterisation (AJS 13.21(3)): `z_c(ω, β) = z'_c(ω, β) z''_c(ω, β)`.
Catalogue: rt-not-refinement-z-c-z-c-z-c-w-r-1. -/
theorem auxSignProdC_eq_mul {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (p : ℕ) (μ : M) (w : P.weylGroup) (β : ι) (ω : M) :
    b.auxSignProdC w β ω = b.auxSignProdCSingular p μ w β ω * b.auxSignProdCRegular p μ w β ω := by
  simp only [Base.auxSignProdC, Base.auxSignProdCSingular, Base.auxSignProdCRegular,
    RootPairing.rootSignProd, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> simp_all only [Finset.mem_univ, MonoidHom.domRestrict_apply, InvMemClass.coe_inv,
      Equiv.indexHom_apply, Equiv.indexEquiv_inv, Equiv.Perm.coe_inv, true_and, not_true_eq_false,
      and_false, not_false_eq_true, LinearMap.flip_apply, mul_one, and_self, and_true, one_mul,
      false_and, not_and, implies_true]

/-- For `SL₂`, `p = 3`, `μ = -1`: `z'_c(ω, α) = z''_c(ω, α) = 1` (`R(α) = ∅`).
Catalogue: rt-not-refinement-z-c-z-c-z-c-w-r-1. -/
theorem sl2_auxSignProdC_refinements (w : sl2.weylGroup) (ω : ℤ) :
    sl2Base.auxSignProdCSingular 3 (-1) w 1 ω = 1 ∧
      sl2Base.auxSignProdCRegular 3 (-1) w 1 ω = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Base.auxSignProdCSingular, RootPairing.rootSignProd, prod_filter_units_empty]
    intro u hu
    simp only [Set.mem_ofPred_eq, Base.reflectionInversions, sl2Base_isPos_iff] at hu
    exact hu.1.1 hu.1.2.1
  · rw [Base.auxSignProdCRegular, RootPairing.rootSignProd, prod_filter_units_empty]
    intro u hu
    simp only [Set.mem_ofPred_eq, Base.reflectionInversions, sl2Base_isPos_iff] at hu
    exact hu.1.1 hu.1.2.1

/-- For `C₂`, `p = 2`, `μ = 0`, `w = 1`, `β = e₁ + e₂`: `R(β) = {2e₁, 2e₂}` with shifted
pairings `2` (in `R'`) and `1` (not in `R'`), so `z'_c(e₁, β) = (-1)^{⟨e₁, e₁⟩} = -1` and
`z''_c(e₁, β) = (-1)^{⟨e₁, e₂⟩} = 1`.
Catalogue: rt-not-refinement-z-c-z-c-z-c-w-r-1. -/
theorem c2_auxSignProdC_refinements :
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

/-- For `C₂`, `p = 2`, `μ = (-2, -3)`, `β = e₁ + e₂`, at the rotation `w`: only `2e₂` has
`w⁻¹(2e₂) > 0`, and `w⁻¹(2e₂) = 2e₁ ∈ R'`, so `z'_c(e₁, β) = (-1)^{⟨e₁, e₂⟩} = 1`; reading
`α ∈ R'` or `wα` gives `-1`.
Catalogue: rt-not-refinement-z-c-z-c-z-c-w-r-1. -/
theorem c2_auxSignProdCSingular_rotation :
    c2Base.auxSignProdCSingular 2 (-2, -3) c2W 2 (1, 0) = 1 := by
  rw [Base.auxSignProdCSingular, rootSignProd_eq_prod c2 _ {1}, Finset.prod_singleton, c2_coroot']
  · rfl
  · intro α
    rw [Set.mem_ofPred_eq, Base.reflectionInversions, Set.mem_ofPred_eq, c2Base_isPos_iff,
      c2Base_isPos_iff, c2_reflectionPerm, c2W_inv_apply, c2Base_isPos_iff, c2_shiftedPairing,
      c2Pair_apply]
    revert α; decide

/-- For `C₂`, `p = 2`, `μ = (-3, -3)`, `β = e₁ + e₂`, `ω = e₂`, at the rotation `w`: only
`2e₂` has `w⁻¹(2e₂) > 0`, and `w⁻¹(2e₂) = 2e₁ ∉ R'`, so `z''_c(e₂, β) = (-1)^{⟨e₂, e₂⟩} = -1`;
reading `α ∉ R'` or `wα` gives `1`.
Catalogue: rt-not-refinement-z-c-z-c-z-c-w-r-1. -/
theorem c2_auxSignProdCRegular_rotation :
    c2Base.auxSignProdCRegular 2 (-3, -3) c2W 2 (0, 1) = -1 := by
  rw [Base.auxSignProdCRegular, rootSignProd_eq_prod c2 _ {1}, Finset.prod_singleton, c2_coroot']
  · rfl
  · intro α
    rw [Set.mem_ofPred_eq, Base.reflectionInversions, Set.mem_ofPred_eq, c2Base_isPos_iff,
      c2Base_isPos_iff, c2_reflectionPerm, c2W_inv_apply, c2Base_isPos_iff, c2_shiftedPairing,
      c2Pair_apply]
    revert α; decide

/-- Characterisation (AJS 13.20): for nonzero `h_α`, `h(ω + ω', β) = h(ω, β) h(ω', β)`.
Catalogue: rt-not-unit-h. -/
theorem unitH_add {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {K : Type*} [Field K] (h : ι → K)
    (hh : ∀ α, h α ≠ 0) (β : ι) (ω ω' : M) :
    b.unitH h β (ω + ω') = b.unitH h β ω * b.unitH h β ω' := by
  simp only [Base.unitH, map_add, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => zpow_add₀ (hh α) _ _

/-- For `SL₂` with `h_α = 2`, `h(1, α) = 1`: `R(α) = ∅`, no power of `h_α` occurs.
Catalogue: rt-not-unit-h. -/
theorem sl2_unitH : sl2Base.unitH (fun _ => (2 : ℚ)) 1 (1 : ℤ) = 1 := by
  rw [Base.unitH, prod_filter_units_empty]
  intro u hu
  simp only [Base.reflectionInversions, Set.mem_ofPred_eq, sl2Base_isPos_iff] at hu
  exact hu.1 hu.2.1

/-- For `C₂`, `β = e₁ + e₂` (`R(β) = {2e₁, 2e₂}`) and `ω = e₁ - e₂`, for any `h` in any
field: `h(ω, β) = h_{2e₁}^{⟨ω, e₁⟩} h_{2e₂}^{⟨ω, e₂⟩} = h_{2e₁} h_{2e₂}⁻¹`.
Catalogue: rt-not-unit-h. -/
theorem c2_unitH {K : Type*} [Field K] (h : Fin 8 → K) :
    c2Base.unitH h 2 (1, -1) = h 0 * (h 1)⁻¹ := by
  rw [Base.unitH, prod_filter_eq' _ {0, 1} _ ?_, Finset.prod_pair (by decide), c2_coroot',
    c2_coroot', c2Pair_apply, c2Pair_apply]
  · have e0 : ((1 : ℤ), (-1 : ℤ)).1 * (c2Coroot 0).1 + ((1 : ℤ), (-1 : ℤ)).2 * (c2Coroot 0).2
        = 1 := by decide
    have e1 : ((1 : ℤ), (-1 : ℤ)).1 * (c2Coroot 1).1 + ((1 : ℤ), (-1 : ℤ)).2 * (c2Coroot 1).2
        = -1 := by decide
    rw [e0, e1, zpow_one, zpow_neg_one]
  · intro α
    rw [Base.reflectionInversions, Set.mem_ofPred_eq, c2Base_isPos_iff, c2Base_isPos_iff,
      c2_reflectionPerm]
    revert α; decide

/-- Degenerate: `a_Y(1) = z_1 · d_1`: no `α > 0` has `1⁻¹α < 0`, whatever `μ`.
Catalogue: rt-con-unit-y. -/
theorem sl2_unitY_one (z d : sl2.weylGroup → ℚ) (h : ℤˣ → ℚ) :
    sl2Base.unitY z d h (-1) 1 = z 1 * d 1 := by
  rw [Base.unitY, prod_filter_units_empty, mul_one]
  intro u hu
  rw [sl2_weylGroupToPerm_one_inv] at hu
  exact hu.2.1 hu.1

/-- For `SL₂`, `μ = -1` (`R'_0 = R`), `a_Y(s) = z_s · d_s · h_α⁻¹`.
Catalogue: rt-con-unit-y. -/
theorem sl2_unitY_s (z d : sl2.weylGroup → ℚ) (h : ℤˣ → ℚ) :
    sl2Base.unitY z d h (-1) sl2S = z sl2S * d sl2S * (h 1)⁻¹ := by
  rw [Base.unitY, prod_filter_units_single]
  intro u
  simp only [sl2_weylGroupToPerm_s_inv]
  rcases units_int_cases u with rfl | rfl <;>
    simp only [sl2Base_isPos_iff, neg_units_ne_self, not_false_eq_true, Int.reduceNeg,
        sl2_shiftedPairing, neg_add_cancel, Units.val_neg, Units.val_one, mul_neg, mul_one,
        neg_zero, and_self, neg_neg, not_true_eq_false, and_true]

/-- For `SL₂`, `μ = 0` (`R'_0 = ∅`, `⟨μ + ρ, α^∨⟩ = 1`), `a_Y(s) = z_s · d_s`.
Catalogue: rt-con-unit-y. -/
theorem sl2_unitY_s_regular (z d : sl2.weylGroup → ℚ) (h : ℤˣ → ℚ) :
    sl2Base.unitY z d h 0 sl2S = z sl2S * d sl2S := by
  rw [Base.unitY, prod_filter_units_empty, mul_one]
  intro u hu
  simp only [sl2_weylGroupToPerm_s_inv, sl2_shiftedPairing, sl2Base_isPos_iff] at hu
  rcases units_int_cases u with rfl | rfl <;> simp_all only [neg_units_ne_self, not_false_eq_true,
      zero_add, Units.val_neg, Units.val_one, Int.reduceNeg, mul_neg, mul_one, neg_eq_zero,
      one_ne_zero, and_false, neg_neg, not_true_eq_false, and_self]

/-- For `C₂`, `μ = -e₂` (`R'_0 = {±2e₂}`), at the rotation `w = s_{2e₁} s_{e₁ - e₂}`, for
any `z, d, h` in any field: the only `α > 0` with `w⁻¹α < 0` and `w⁻¹α ∈ R'_0` is `2e₁`
(`w⁻¹(2e₁) = -2e₂`), so `a_Y(w) = z_w · d_w · h_{2e₁}⁻¹`; reading `α ∈ R'_0` or `wα` gives
`z_w · d_w`.
Catalogue: rt-con-unit-y. -/
theorem c2_unitY_rotation {K : Type*} [Field K] (z d : c2.weylGroup → K) (h : Fin 8 → K) :
    c2Base.unitY z d h (0, -1) c2W = z c2W * d c2W * (h 0)⁻¹ := by
  rw [Base.unitY, prod_filter_eq' _ {0} _ ?_, Finset.prod_singleton]
  intro α
  rw [c2Base_isPos_iff, c2W_inv_apply, c2Base_isPos_iff, c2_shiftedPairing, c2Pair_apply]
  revert α; decide

end AlcoveSignSanity

open RootPairing AlcoveSignSanity

namespace ModularAlcoveSignFallback

/-- Test for the fallback row of `RootPairing.Base.unitY` (guard `h α ≠ 0`): for `SL₂`,
`μ = -1` (`R'_0 = R`), `z = d = 1` and `h_α = 2` (the guard holds), `a_Y(s) = 2⁻¹`, which differs
from the fallback value `0`. -/
theorem sl2_unitY_s_ne_fallback :
    sl2Base.unitY (fun _ => (1 : ℚ)) (fun _ => 1) (fun _ => 2) (-1) sl2S = 2⁻¹ ∧
      sl2Base.unitY (fun _ => (1 : ℚ)) (fun _ => 1) (fun _ => 2) (-1) sl2S ≠ 0 := by
  rw [sl2_unitY_s, one_mul, one_mul]
  norm_num

end ModularAlcoveSignFallback
