import Canon.RepresentationTheory.Modular.SignFunction
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Pow

namespace SignFunctionSanity

open RootPairing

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

lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp only [sl2,
    LinearMap.flip_apply, unitsScale_apply, one_mul, LinearMap.mul_apply_apply]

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

lemma c2_reflection_apply (i : Fin 8) (x : ℤ × ℤ) :
    c2.reflection i x = x - c2Pair x (c2Coroot i) • c2Root i := by
  rw [reflection_apply]; rfl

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

lemma c2_weylGroupToPerm_ofIdx_inv (i j : Fin 8) :
    c2.weylGroupToPerm (weylGroup.ofIdx c2 i)⁻¹ j = c2Refl i j := by
  rw [map_inv]; rfl

/-- The rotation `w = s_{2e₁} s_{e₁ - e₂}` of order 4 in the Weyl group of `c2`. -/
noncomputable def c2W : c2.weylGroup := weylGroup.ofIdx c2 0 * weylGroup.ofIdx c2 3

lemma c2W_inv_apply (j : Fin 8) : c2.weylGroupToPerm c2W⁻¹ j = c2Refl 3 (c2Refl 0 j) := by
  rw [c2W, mul_inv_rev, map_mul, Equiv.Perm.mul_apply, c2_weylGroupToPerm_ofIdx_inv,
    c2_weylGroupToPerm_ofIdx_inv]

/-- `{α > 0 | w⁻¹α < 0} = {2e₁, e₁ - e₂}` for the rotation `w` (`wα` would give
`{2e₂, e₁ + e₂}`). -/
lemma c2W_inversions (α : Fin 8) :
    (c2Base.IsPos α ∧ ¬ c2Base.IsPos (c2.weylGroupToPerm c2W⁻¹ α)) ↔
      α ∈ ({0, 3} : Finset (Fin 8)) := by
  rw [c2Base_isPos_iff, c2W_inv_apply, c2Base_isPos_iff]; revert α; decide

/-- A product over the `α` satisfying `q` equals the product over a finset `F`. -/
lemma prod_filter_eq' {ι K : Type*} [Fintype ι] [CommMonoid K] (q : ι → Prop)
    {_ : DecidablePred q} (F : Finset ι) (f : ι → K) (hq : ∀ a, q a ↔ a ∈ F) :
    ∏ a ∈ Finset.univ.filter q, f a = ∏ a ∈ F, f a := by
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq]

/-- `d_α` for `C₂`: `2` on the long roots `±2eᵢ`, `1` on the short roots `±e₁ ± e₂`. -/
def c2D : Fin 8 → ℤ := ![2, 2, 1, 1, 2, 2, 1, 1]

lemma sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]
  show 2 * (u : ℤ) * (1 * v) = _
  rw [one_mul]

lemma c2_pairing (i j : Fin 8) : c2.pairing i j = c2Pair (c2Root i) (c2Coroot j) := rfl

/-- On `SL₂`, a `d` symmetrising the pairings and normalised root by root is `1`. -/
lemma sl2_eq_one_of_clauses (d : ℤˣ → ℤ)
    (hsym : ∀ i j, d i * sl2.pairing j i = d j * sl2.pairing i j)
    (hnorm : ∀ i, d i = 1 ∨ ∃ j, sl2.pairing i j ≠ 0 ∧ d j = 1) : d = fun _ => 1 := by
  have e := hsym 1 (-1)
  rw [sl2_pairing, sl2_pairing] at e
  norm_num at e
  have key : d 1 = 1 := by
    rcases hnorm 1 with h | ⟨j, -, hj⟩
    · exact h
    · rcases units_int_cases j with rfl | rfl <;> omega
  funext u
  rcases units_int_cases u with rfl | rfl <;> omega

/-- The constant `1` on `SL₂` is positive, symmetrising and normalised. -/
lemma sl2_one_clauses :
    (∀ _i : ℤˣ, (0 : ℤ) < 1) ∧ (∀ i j : ℤˣ, 1 * sl2.pairing j i = 1 * sl2.pairing i j) ∧
      ∀ i : ℤˣ, (1 : ℤ) = 1 ∨ ∃ j, sl2.pairing i j ≠ 0 ∧ (1 : ℤ) = 1 := by
  refine ⟨fun _ => one_pos, fun i j => ?_, fun _ => Or.inl rfl⟩
  rw [sl2_pairing, sl2_pairing]
  ring

/-- On `C₂`, a `d` symmetrising the pairings and normalised root by root is `c2D`. -/
lemma c2_eq_c2D_of_clauses (d : Fin 8 → ℤ)
    (hsym : ∀ i j, d i * c2.pairing j i = d j * c2.pairing i j)
    (hnorm : ∀ i, d i = 1 ∨ ∃ j, c2.pairing i j ≠ 0 ∧ d j = 1) : d = c2D := by
  have h03 := hsym 0 3
  have h13 := hsym 1 3
  have h43 := hsym 4 3
  have h53 := hsym 5 3
  have h73 := hsym 7 3
  have h20 := hsym 2 0
  have h62 := hsym 6 2
  simp only [c2_pairing, c2Pair_apply, c2Root, c2Coroot, Matrix.cons_val] at h03 h13 h43 h53
  simp only [c2_pairing, c2Pair_apply, c2Root, c2Coroot, Matrix.cons_val] at h73 h20 h62
  obtain ⟨e0, e1, e2, e4, e5, e6, e7⟩ : d 0 = 2 * d 3 ∧ d 1 = 2 * d 3 ∧ d 2 = d 3 ∧
      d 4 = 2 * d 3 ∧ d 5 = 2 * d 3 ∧ d 6 = d 3 ∧ d 7 = d 3 := by omega
  have hall : ∀ j, d j = d 3 ∨ d j = 2 * d 3 := by
    intro j
    fin_cases j
    exacts [Or.inr e0, Or.inr e1, Or.inl e2, Or.inl rfl, Or.inr e4, Or.inr e5, Or.inl e6,
      Or.inl e7]
  have key : d 3 = 1 := by
    rcases hnorm 3 with h | ⟨j, -, hdj⟩
    · exact h
    · rcases hall j with h | h <;> omega
  funext i
  fin_cases i
  exacts [(by omega : d 0 = 2), (by omega : d 1 = 2), e2.trans key, key,
    (by omega : d 4 = 2), (by omega : d 5 = 2), e6.trans key, e7.trans key]

/-- `c2D` is positive, symmetrising and normalised. -/
lemma c2D_clauses :
    (∀ i, 0 < c2D i) ∧ (∀ i j, c2D i * c2.pairing j i = c2D j * c2.pairing i j) ∧
      ∀ i, c2D i = 1 ∨ ∃ j, c2.pairing i j ≠ 0 ∧ c2D j = 1 := by
  refine ⟨by decide, fun i j => ?_, fun i => ?_⟩
  · rw [c2_pairing, c2_pairing, c2Pair_apply, c2Pair_apply]
    revert i j
    decide
  · simp only [c2_pairing, c2Pair_apply]
    revert i
    decide

/-- On `SL₂` the binder admits exactly `d_α = 1`; a free `2` or `0` is excluded.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem sl2_isSymmetriser_iff (d : ℤˣ → ℤ) : sl2.IsSymmetriser d ↔ d = fun _ => 1 := by
  constructor
  · rintro ⟨-, hsym, hnorm⟩
    exact sl2_eq_one_of_clauses d hsym hnorm
  · rintro rfl
    exact sl2_one_clauses

/-- On `C₂` the binder admits exactly `c2D` (`2` on the long roots `±2eᵢ`, `1` on the
short roots `±e₁ ± e₂`); the constant `1`, the double `2 c2D` and the transposed family fail.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem c2_isSymmetriser_iff (d : Fin 8 → ℤ) : c2.IsSymmetriser d ↔ d = c2D := by
  constructor
  · rintro ⟨-, hsym, hnorm⟩
    exact c2_eq_c2D_of_clauses d hsym hnorm
  · rintro rfl
    exact c2D_clauses

/-- Near misses on `C₂`: the constant `1` (positive and normalised, not symmetrising), the double
`2 c2D` (positive and symmetrising, not normalised), the transposed family `1` on the long roots
and `2` on the short ones (symmetrising the transposed pairings); on `SL₂` the constant `2`.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem isSymmetriser_near_misses :
    ¬ c2.IsSymmetriser (fun _ => 1) ∧ ¬ c2.IsSymmetriser (fun i => 2 * c2D i) ∧
      ¬ c2.IsSymmetriser ![1, 1, 2, 2, 1, 1, 2, 2] ∧ ¬ sl2.IsSymmetriser (fun _ => 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := congrFun ((c2_isSymmetriser_iff _).1 h) 0
    revert e
    decide
  · have e := congrFun ((c2_isSymmetriser_iff _).1 h) 0
    revert e
    decide
  · have e := congrFun ((c2_isSymmetriser_iff _).1 h) 0
    revert e
    decide
  · have e := congrFun ((sl2_isSymmetriser_iff _).1 h) 1
    revert e
    decide

/-- Characterisation: the binder forces invariance under every reflection, `d_{s_α β} = d_β`.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem isSymmetriser_reflectionPerm {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {d : ι → ℤ} (hd : P.IsSymmetriser d) (i j : ι) :
    d (P.reflectionPerm i j) = d j := by
  obtain ⟨-, hsym, -⟩ := hd
  by_cases hp : P.pairing j i = 0
  · rw [P.reflectionPerm_eq_of_pairing_eq_zero hp]
  · have hq : P.pairing i j ≠ 0 := fun h => hp (P.pairing_eq_zero_iff'.1 h)
    have h1 := hsym i j
    have h2 := hsym i (P.reflectionPerm i j)
    rw [← P.pairing_reflectionPerm i j i, P.pairing_reflectionPerm i i j,
      pairing_reflectionPerm_self_right, pairing_reflectionPerm_self_left] at h2
    apply mul_right_cancel₀ hq
    linear_combination h1 + h2

/-- Test (the long root `i` and short root `j` of a `C₂`): there are a root datum, a `d` allowed
by the binder and roots with `⟨α_i, α_j^∨⟩ = 2`, `⟨α_j, α_i^∨⟩ = 1`, `d_j = 1`; the transposed
equation would force `2 d_i = 1`.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem exists_isSymmetriser_long_short :
    ∃ (P : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ)) (d : Fin 8 → ℤ), P.IsSymmetriser d ∧
      ∃ i j, P.pairing i j = 2 ∧ P.pairing j i = 1 ∧ d j = 1 :=
  ⟨c2, c2D, c2D_clauses, 0, 3, rfl, rfl, rfl⟩

/-- There are a root datum and a `d` with `d_0 ≠ d_3` that the binder admits and that is
the only one it admits; without the symmetry the constant `1` is admitted, without the
normalisation `2 d` is.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem exists_isSymmetriser_unique :
    ∃ (P : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ)) (d : Fin 8 → ℤ), P.IsSymmetriser d ∧
      d 0 ≠ d 3 ∧ ∀ d', P.IsSymmetriser d' → d' = d :=
  ⟨c2, c2D, c2D_clauses, by decide, fun d' ⟨_, hsym, hnorm⟩ => c2_eq_c2D_of_clauses d' hsym hnorm⟩

/-- Degenerate: in Case 1 (`ζ = 1` by convention) `C_α(λ) = 1` and `C_α(ν, μ, λ) = 1`.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem zetaSign_charP {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) {k : Type*} [Field k] (dα : ι → ℤ) (α : ι) (ν μ l : M) :
    P.zetaSign (ModularCase.charP : ModularCase k).zeta dα α l = 1 ∧
      P.zetaSignTriple (ModularCase.charP : ModularCase k).zeta dα α ν μ l = 1 := by
  simp only [zetaSignTriple, zetaSign, ModularCase.zeta, one_zpow, mul_one, inv_one, and_self]

/-- For `SL₂`, `ζ` free, the function at `dα = 2` (not `SL₂`'s `d_α = 1`): `ζ^{-6}` at `-3`
(`⟨-3, α^∨⟩ < 0`) and `1` at `3`; without the indicator, with it reversed, or without `dα` these
fail.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem sl2_zetaSign :
    sl2.zetaSign (Multiplicative.ofAdd (1 : ℤ)) (fun _ => 2) 1 (-3) = Multiplicative.ofAdd (-6) ∧
      sl2.zetaSign (Multiplicative.ofAdd (1 : ℤ)) (fun _ => 2) 1 3 = 1 := by
  simp only [zetaSign, sl2_coroot']
  exact ⟨rfl, rfl⟩

/-- Probe: there are a root datum (`SL₂`), a root `α` and a weight `λ` with `⟨λ, α^∨⟩ = -3` at which
every `d` that the binder admits gives `C_α(λ) = ζ^{-3}` (`d_α = 1`); a free `d_α = 2` gives
`ζ^{-6}`.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem exists_zetaSignSymmetrised_eq :
    ∃ (P : RootPairing ℤˣ ℤ ℤ ℤ) (α : ℤˣ) (l : ℤ), P.coroot' α l = -3 ∧
      ∀ (d : ℤˣ → ℤ) (hd : P.IsSymmetriser d),
        P.zetaSignSymmetrised (Multiplicative.ofAdd (1 : ℤ)) d hd α l =
          Multiplicative.ofAdd (-3) := by
  refine ⟨sl2, 1, -3, by rw [sl2_coroot']; rfl, fun d hd => ?_⟩
  obtain ⟨-, hsym, hnorm⟩ := hd
  obtain rfl := sl2_eq_one_of_clauses d hsym hnorm
  simp only [zetaSignSymmetrised, zetaSign, sl2_coroot']
  rfl

/-- For `C₂`, the long root `α = 2e₁` (`d_α = 2`), `λ = -e₁` (`⟨λ, α^∨⟩ = -1`) and every `d`
that the binder admits: `C_α(λ) = ζ^{-2}`; the constant `d = 1` gives `ζ^{-1}`.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem c2_zetaSignSymmetrised_long (d : Fin 8 → ℤ) (hd : c2.IsSymmetriser d) :
    c2.zetaSignSymmetrised (Multiplicative.ofAdd (1 : ℤ)) d hd 0 (-1, 0) =
      Multiplicative.ofAdd (-2) := by
  obtain ⟨-, hsym, hnorm⟩ := hd
  obtain rfl := c2_eq_c2D_of_clauses d hsym hnorm
  simp only [zetaSignSymmetrised, zetaSign, c2_coroot']
  rfl

/-- For `SL₂` and every `d` that the binder admits,
`C_α(0, 1, -1) = C_α(1) C_α(-2) C_α(-1)⁻¹ = ζ^{-1}`.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem sl2_zetaSignTripleSymmetrised (d : ℤˣ → ℤ) (hd : sl2.IsSymmetriser d) :
    sl2.zetaSignTripleSymmetrised (Multiplicative.ofAdd (1 : ℤ)) d hd 1 0 1 (-1) =
      Multiplicative.ofAdd (-1) := by
  obtain ⟨-, hsym, hnorm⟩ := hd
  obtain rfl := sl2_eq_one_of_clauses d hsym hnorm
  simp only [zetaSignTripleSymmetrised, zetaSignTriple, zetaSign, sl2_coroot']
  rfl

/-- For `SL₂`, `Z_α(-3) = (-1)^{-3} = -1` and `Z_α(3) = 1`.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem sl2_paritySign : sl2.paritySign 1 (-3) = -1 ∧ sl2.paritySign 1 3 = 1 := by
  simp only [paritySign, sl2_coroot']
  exact ⟨rfl, rfl⟩

/-- Characterisation (A.12): `C_α(ν, μ, λ) = C_α(ν - μ) C_α(ν - λ)⁻¹ C_α(μ - λ)`, for every root
datum, `ζ` and `d_α`.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem zetaSignTriple_eq {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) {G : Type*} [CommGroup G] (ζ : G) (dα : ι → ℤ) (α : ι)
    (ν μ l : M) :
    P.zetaSignTriple ζ dα α ν μ l =
      P.zetaSign ζ dα α (ν - μ) * (P.zetaSign ζ dα α (ν - l))⁻¹ * P.zetaSign ζ dα α (μ - l) := by
  have key : ∀ t : ℤ, min (-t) 0 = min t 0 - t := fun t => by
    rcases le_total 0 t with h | h
    · rw [min_eq_right h, min_eq_left (neg_nonpos.2 h)]; ring
    · rw [min_eq_left h, min_eq_right (neg_nonneg.2 h)]; ring
  simp only [zetaSignTriple, zetaSign, ← zpow_neg, ← zpow_add, map_sub]
  congr 1
  have k1 := key (P.coroot' α μ - P.coroot' α ν)
  have k2 := key (P.coroot' α l - P.coroot' α ν)
  have k3 := key (P.coroot' α l - P.coroot' α μ)
  rw [neg_sub] at k1 k2 k3
  linear_combination (-dα α) * k1 + dα α * k2 - dα α * k3

/-- For `SL₂`, `Z_α(0, 1, -1) = Z_α(1) Z_α(-2) Z_α(-1) = -1`.
Catalogue: rt-def-root-unity-sign-functions-c-z-their-three-weight-versions. -/
theorem sl2_paritySignTriple : sl2.paritySignTriple 1 0 1 (-1) = -1 := by
  simp only [paritySignTriple, paritySign, sl2_coroot']
  rfl

/-- Degenerate: if `d(λ, λ, α) = 1` and `d` never vanishes, `c_α(ν, λ, λ) = c_α(ν, ν, λ) = 1`.
Catalogue: rt-def-three-weight-sign-function-c. -/
theorem bracketCocycle_degenerate {ι M : Type*} [AddCommGroup M] {K : Type*} [Field K]
    (d : M → M → ι → K) (hd : ∀ μ l α, d μ l α ≠ 0) (hdd : ∀ l α, d l l α = 1) (α : ι)
    (ν l : M) : bracketCocycle d α ν l l = 1 ∧ bracketCocycle d α ν ν l = 1 := by
  refine ⟨?_, ?_⟩ <;> simp only [bracketCocycle, hdd, inv_one, mul_one, one_mul] <;>
    exact inv_mul_cancel₀ (hd _ _ _)

/-- For `d(μ, λ) = 2^μ 3^λ` on `X = ℤ`, `c(ν, μ, λ) = 6^{-μ}`, so `c(0, 1, 5) = 1/6`.
Catalogue: rt-def-three-weight-sign-function-c. -/
theorem bracketCocycle_test :
    bracketCocycle (fun (μ l : ℤ) (_ : Unit) => (2 : ℚ) ^ μ * 3 ^ l) () 0 1 5 = 1 / 6 := by
  norm_num [bracketCocycle]

/-- Degenerate: `d(μ, λ, 1) = 1` and `c_1(ν, μ, λ) = 1` (no `α > 0` with `α < 0`).
Catalogue: rt-def-weyl-element-sign-functions-d-c-w. -/
theorem bracketRatioWeyl_one {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {K : Type*} [Field K] (d : M → M → ι → K)
    (ν μ l : M) : b.bracketRatioWeyl d μ l 1 = 1 ∧ b.bracketCocycleWeyl d ν μ l 1 = 1 := by
  constructor <;>
  · refine Finset.prod_eq_one fun α hα => ?_
    simp only [inv_one, MonoidHom.domRestrict_apply, OneMemClass.coe_one, Equiv.indexHom_apply,
      Equiv.toHom_one, Hom.indexEquiv_one, Equiv.refl_apply, and_not_self, Finset.filter_false,
      Finset.notMem_empty] at hα

/-- For `C₂` and the rotation `w`, `d(μ, λ, w) = d(μ, λ, 2e₁) d(μ, λ, e₁ - e₂)`;
reading `wα` gives the factors at `2e₂, e₁ + e₂`.
Catalogue: rt-def-weyl-element-sign-functions-d-c-w. -/
theorem c2_bracketRatioWeyl_rotation {K : Type*} [Field K] (d : ℤ × ℤ → ℤ × ℤ → Fin 8 → K)
    (μ l : ℤ × ℤ) : c2Base.bracketRatioWeyl d μ l c2W = d μ l 0 * d μ l 3 := by
  rw [Base.bracketRatioWeyl, prod_filter_eq' _ {0, 3} _ c2W_inversions,
    Finset.prod_pair (by decide)]

/-- For `C₂` and the rotation `w`, `c_w(ν, μ, λ) = c_{2e₁}(ν, μ, λ) c_{e₁ - e₂}(ν, μ, λ)`.
Catalogue: rt-def-weyl-element-sign-functions-d-c-w. -/
theorem c2_bracketCocycleWeyl_rotation {K : Type*} [Field K] (d : ℤ × ℤ → ℤ × ℤ → Fin 8 → K)
    (ν μ l : ℤ × ℤ) :
    c2Base.bracketCocycleWeyl d ν μ l c2W =
      bracketCocycle d 0 ν μ l * bracketCocycle d 3 ν μ l := by
  rw [Base.bracketCocycleWeyl, prod_filter_eq' _ {0, 3} _ c2W_inversions,
    Finset.prod_pair (by decide)]

/-- Characterisation (A.7): `c_w(ν, μ, λ) = d(μ, ν, w)⁻¹ d(λ, μ, w)⁻¹ d(λ, ν, w)`.
Catalogue: rt-def-weyl-element-sign-functions-d-c-w. -/
theorem bracketCocycleWeyl_eq {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {K : Type*} [Field K] (d : M → M → ι → K)
    (ν μ l : M) (w : P.weylGroup) :
    b.bracketCocycleWeyl d ν μ l w =
      (b.bracketRatioWeyl d μ ν w)⁻¹ * (b.bracketRatioWeyl d l μ w)⁻¹ *
        b.bracketRatioWeyl d l ν w := by
  simp only [Base.bracketCocycleWeyl, Base.bracketRatioWeyl, bracketCocycle,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib]

/-- Degenerate: in Case 1 (`ζ = 1`) `C_w(ν, μ, λ) = 1` for every `w`.
Catalogue: rt-def-weyl-element-versions-c-w-z-w. -/
theorem zetaSignWeyl_charP {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {k : Type*} [Field k] (dα : ι → ℤ) (ν μ l : M)
    (w : P.weylGroup) :
    b.zetaSignWeyl (ModularCase.charP : ModularCase k).zeta dα ν μ l w = 1 :=
  Finset.prod_eq_one fun α _ => (zetaSign_charP P dα α ν μ l).2

/-- For `C₂` and the rotation `w`, `C_w = C_{2e₁} C_{e₁ - e₂}` (three-weight versions).
Catalogue: rt-def-weyl-element-versions-c-w-z-w. -/
theorem c2_zetaSignWeyl_rotation {G : Type*} [CommGroup G] (ζ : G) (dα : Fin 8 → ℤ)
    (ν μ l : ℤ × ℤ) :
    c2Base.zetaSignWeyl ζ dα ν μ l c2W =
      c2.zetaSignTriple ζ dα 0 ν μ l * c2.zetaSignTriple ζ dα 3 ν μ l := by
  rw [Base.zetaSignWeyl, prod_filter_eq' _ {0, 3} _ c2W_inversions,
    Finset.prod_pair (by decide)]

/-- For `C₂` and the rotation `w`, `Z_w = Z_{2e₁} Z_{e₁ - e₂}` (three-weight versions).
Catalogue: rt-def-weyl-element-versions-c-w-z-w. -/
theorem c2_paritySignWeyl_rotation (ν μ l : ℤ × ℤ) :
    c2Base.paritySignWeyl ν μ l c2W =
      c2.paritySignTriple 0 ν μ l * c2.paritySignTriple 3 ν μ l := by
  rw [Base.paritySignWeyl, prod_filter_eq' _ {0, 3} _ c2W_inversions,
    Finset.prod_pair (by decide)]

/-- Characterisation (B.5(3)): if `⟨ν, β^∨⟩ = 0` then `e(ν, β, y) = v(ν, β, y) = 1`.
Catalogue: rt-def-sign-v-power-functions-e-v. -/
theorem reflectionSign_of_pairing_eq_zero {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) {G : Type*} [CommGroup G] (v : G)
    (dα : ι → ℤ) (ν : M) (β : ι) (hν : P.coroot' β ν = 0) (y : P.weylGroup) :
    b.reflectionSign ν β y = 1 ∧ b.reflectionVPower v dα ν β y = 1 := by
  have h : P.reflection β ν = ν := by rw [reflection_apply, hν, zero_smul, sub_zero]
  simp only [Base.reflectionSign, Base.reflectionVPower, h, sub_self, mul_zero, zpow_zero,
    Finset.prod_const_one, and_self]

/-- Characterisation (B.5(5)): `v(s_β ν, β, y) = v(ν, β, y)⁻¹`.
Catalogue: rt-def-sign-v-power-functions-e-v. -/
theorem reflectionVPower_reflection {ι M N : Type*} [Fintype ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) {G : Type*} [CommGroup G] (v : G)
    (dα : ι → ℤ) (ν : M) (β : ι) (y : P.weylGroup) :
    b.reflectionVPower v dα (P.reflection β ν) β y = (b.reflectionVPower v dα ν β y)⁻¹ := by
  simp only [Base.reflectionVPower, reflection_same, ← Finset.prod_inv_distrib, ← zpow_neg]
  refine Finset.prod_congr rfl fun γ _ => ?_
  congr 1
  ring

/-- For `C₂`, `ν = e₂`, `β = 2e₂`, `y` the rotation: `e(ν, β, y) = -1` (only `e₁ - e₂`
contributes, exponent `-1`); reading `yγ`, or dropping the indicator, gives `1`.
Catalogue: rt-def-sign-v-power-functions-e-v. -/
theorem c2_reflectionSign_rotation : c2Base.reflectionSign (0, 1) 1 c2W = -1 := by
  rw [Base.reflectionSign, prod_filter_eq' _ {0, 3} _ c2W_inversions,
    Finset.prod_pair (by decide)]
  simp only [c2_coroot', c2_reflection_apply]
  rfl

/-- For `C₂`, `ν = e₂`, `β = 2e₂`, `y` the rotation, `v` free and `d_γ` as for `Sp₄`:
`v(ν, β, y) = v^{-1}` (`d_{e₁ - e₂} = 1`); using `d_β = 2` gives `v^{-2}`.
Catalogue: rt-def-sign-v-power-functions-e-v. -/
theorem c2_reflectionVPower_rotation :
    c2Base.reflectionVPower (Multiplicative.ofAdd (1 : ℤ)) c2D (0, 1) 1 c2W =
      Multiplicative.ofAdd (-1) := by
  rw [Base.reflectionVPower, prod_filter_eq' _ {0, 3} _ c2W_inversions,
    Finset.prod_pair (by decide)]
  simp only [c2_coroot', c2_reflection_apply]
  rfl

/-- For `C₂`, `ν = e₂`, `β = 2e₂`, `y` the rotation, `v` free and every `d` that the binder
admits: `v(ν, β, y) = v^{-1}`.
Catalogue: rt-def-sign-v-power-functions-e-v. -/
theorem c2_reflectionVPowerSymmetrised_rotation (d : Fin 8 → ℤ) (hd : c2.IsSymmetriser d) :
    c2Base.reflectionVPowerSymmetrised (Multiplicative.ofAdd (1 : ℤ)) d hd (0, 1) 1 c2W =
      Multiplicative.ofAdd (-1) := by
  obtain ⟨-, hsym, hnorm⟩ := hd
  obtain rfl := c2_eq_c2D_of_clauses d hsym hnorm
  exact c2_reflectionVPower_rotation

/-- Characterisation (A.1(1)): `min ⟨ν, γ^∨⟩ 0 = ⟨ν, γ^∨⟩ γ(ν)`, `γ(ν)` the indicator of
`⟨ν, γ^∨⟩ < 0`: the exponents of `RootPairing.Base.reflectionVPower` are the printed ones.
Catalogue: rt-def-sign-v-power-functions-e-v. -/
theorem min_coroot'_eq_mul_indicator {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (γ : ι) (ν : M) :
    min (P.coroot' γ ν) 0 = P.coroot' γ ν * if P.coroot' γ ν < 0 then 1 else 0 := by
  split_ifs with h <;> omega

/-- Characterisation: the index `P.weylGroupToPerm y⁻¹ γ` is that of the root `y⁻¹ γ`.
Catalogue: rt-def-sign-v-power-functions-e-v. -/
theorem root_weylGroupToPerm_inv {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (y : P.weylGroup) (γ : ι) :
    P.root (P.weylGroupToPerm y⁻¹ γ) = y⁻¹ • P.root γ :=
  (weylGroup_apply_root P y⁻¹ γ).symm

/-- In Case 1 over `𝔽₃`, `p(k) = 3` (the characteristic, not the order of `ζ = 1`).
Catalogue: rt-def-parameter-p. -/
theorem zmod3_parameter_charP : (ModularCase.charP : ModularCase (ZMod 3)).parameter = 3 :=
  ZMod.ringChar_zmod_n 3

/-- In Case 2 over `ℚ` with `ζ = -1`, `p(k) = 2` (the order of `ζ`, not `char ℚ = 0`).
Catalogue: rt-def-parameter-p. -/
theorem rat_parameter_rootOfUnity :
    (ModularCase.rootOfUnity (-1) : ModularCase ℚ).parameter = 2 := by
  show orderOf (-1 : ℚˣ) = 2
  refine orderOf_eq_prime (by rw [neg_one_sq]) fun h => ?_
  have := congrArg Units.val h
  norm_num at this

/-- Degenerate: in Case 1 over `ℚ` (characteristic `0`), `p(k) = 0`, the junk value that the
standing hypothesis `p(k) > h` of §16.1 excludes.
Catalogue: rt-def-parameter-p. -/
theorem rat_parameter_charP : (ModularCase.charP : ModularCase ℚ).parameter = 0 :=
  ringChar.eq_zero

/-- Degenerate: in Case 2 over `ℚ` with `ζ = 2` (of infinite order), `p(k) = 0`, the junk value
that the standing hypothesis `p(k) > h` of §16.1 excludes.
Catalogue: rt-def-parameter-p. -/
theorem rat_parameter_rootOfUnity_two :
    (ModularCase.rootOfUnity (Units.mk0 (2 : ℚ) two_ne_zero)).parameter = 0 := by
  show orderOf _ = 0
  rw [orderOf_eq_zero_iff']
  intro n hn h
  have := congrArg Units.val h
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this
  exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne').ne' this

end SignFunctionSanity
