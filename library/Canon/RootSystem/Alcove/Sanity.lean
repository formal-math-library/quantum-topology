/-
Tests of dominant weights, Weyl alcoves, the affine Weyl group and the dot action.
-/
import Canon.RootSystem.Alcove
import Canon.RootSystem.Basic.Sanity
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.PositiveRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests of `Canon.RootSystem.Alcove`

Weights are given by their coordinates in the basis of fundamental weights.

* Dominant weights: they are the weights with nonnegative pairings with the simple coroots, and
  with nonnegative products with the simple roots, or with all positive roots; zero, the Weyl
  vector and the fundamental weights are dominant, the opposite of the Weyl vector and a simple
  root joined to another one are not; a weight is dominant exactly when every simple reflection
  lowers it; in rank one the dominant weights are a fundamental domain of the Weyl group, they
  are the multiples of the highest root by the nonnegative half-integers, and the dot action of
  the reflection sends them to weights that are not dominant; in type `B₂` the roots with
  dominant weight are the highest root and the highest short root.
* Alcoves: for a datum of finite type that is indecomposable, the datum of a simple Lie algebra,
  the alcove of the highest root is the set of dominant weights below its wall, and the Weyl
  alcove at `ℓ` is bounded by the highest root at `ℓ / D` if the lacing number `D` divides `ℓ`,
  and by the highest short root at `ℓ` otherwise; for any other datum, such as the affine datum
  `A₁⁽¹⁾` and the datum of type `A₁ × A₁`, the alcoves are empty.  With the invariant form the
  two cases of the Weyl alcove read `(x + ρ, θ) < ℓ` and `(x + ρ, φ) < ℓ`, the form of the
  source.  The zero weight lies in the Weyl alcove exactly when `ℓ` is at least the Coxeter
  number, or `ℓ / D` at least the dual Coxeter number.  The values in rank one, where the
  alcove has `ℓ - 1` weights, in type `A₂`, where the lacing number is `1`, and in type `B₂`,
  where the two cases differ and the Weyl alcoves do not grow with `ℓ`.  In type `B₂` and for
  odd `ℓ` the Weyl alcove is the set of weights `x` with `0 < ⟨x + ρ, β^∨⟩ < ℓ` for all positive
  roots `β`.
* The affine Weyl group contains the simple reflections and the translations by `ℓ` times the
  simple roots; in rank one its elements are the maps `x ↦ ± x + 2 ℓ m`.  For a datum of finite
  type it is the semidirect product of the Weyl group with the translations by `ℓ` times the
  root lattice, and the dilation by `ℓ` carries the group at `1` onto the group at `ℓ`; in type
  `B₂` it contains no translation by `ℓ` times the coroot of the long simple root.  In rank one
  the alcove is a fundamental domain for its dot action on the weights off the walls: it meets
  every orbit at most once, and every weight `x` with `ℓ ∤ ⟨x + ρ, α^∨⟩` is carried into it.
* The dot action is an action, the simple reflections act by `s_i · x = s_i x - α_i`, and the
  opposite of the Weyl vector is fixed.

The data of rank one and of type `B₂` are given by explicit hypotheses on a Cartan datum; they
are the data `typeA 1` and `typeB2` of `Canon.Lemmas.QuantumGroup.CartanExamples`.
-/

namespace QuantumGroup

namespace CartanDatum

namespace AlcoveSanity

section Data

/-- A Cartan datum of rank one with symmetrizer `1` is the datum of type `A₁`. -/
theorem eq_typeA_one (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) : C = typeA 1 := by
  obtain ⟨c, d, h1, h2, h3, h4⟩ := C
  have hc : c = CartanMatrix.A 1 := by
    ext i j
    fin_cases i
    fin_cases j
    exact (h1 0).trans (by decide)
  have hd' : d = fun _ => 1 := by
    funext i
    fin_cases i
    exact hd
  subst hc hd'
  rfl

/-- A Cartan datum of rank two with Cartan integers `a 0 1 = -2`, `a 1 0 = -1` and symmetrizers
`(1, 2)` is the datum of type `B₂` whose first simple root is short. -/
theorem eq_typeB2 (C : CartanDatum (Fin 2)) (h01 : C.cartan 0 1 = -2) (h10 : C.cartan 1 0 = -1)
    (hd0 : C.d 0 = 1) (hd1 : C.d 1 = 2) : C = typeB2 := by
  obtain ⟨c, d, h1, h2, h3, h4⟩ := C
  have hc : c = CartanMatrix.B 2 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact (h1 0).trans (by decide)
    · exact h01.trans (by decide)
    · exact h10.trans (by decide)
    · exact (h1 1).trans (by decide)
  have hd' : d = ![1, 2] := by
    funext i
    fin_cases i
    · exact hd0
    · exact hd1
  subst hc hd'
  rfl

end Data

section Dominant

variable {I : Type*} (C : CartanDatum I)

/-- The dominant weights are the combinations of the fundamental weights with coefficients in
the natural numbers. -/
theorem isDominant_iff_exists_nat (x : I → ℤ) :
    C.IsDominant x ↔ ∃ n : I → ℕ, x = fun i => (n i : ℤ) := by
  constructor
  · intro h
    exact ⟨fun i => (x i).toNat, funext fun i => (Int.toNat_of_nonneg (h i)).symm⟩
  · rintro ⟨n, rfl⟩ i
    exact Int.natCast_nonneg _

/-- The zero weight is dominant. -/
theorem isDominant_zero : C.IsDominant 0 :=
  fun _ => le_rfl

/-- The Weyl vector is dominant. -/
theorem isDominant_rho : C.IsDominant C.rho :=
  fun _ => zero_le_one

/-- The fundamental weights are dominant. -/
theorem isDominant_single [DecidableEq I] (i : I) : C.IsDominant (Pi.single i 1) := by
  intro j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- The sum of two dominant weights is dominant. -/
theorem isDominant_add {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y) :
    C.IsDominant (x + y) :=
  fun i => add_nonneg (hx i) (hy i)

/-- The opposite of a dominant weight is dominant only for the zero weight. -/
theorem isDominant_neg_iff {x : I → ℤ} (hx : C.IsDominant x) : C.IsDominant (-x) ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have h1 := hx i
    have h2 := h i
    simp only [Pi.neg_apply] at h2
    simp only [Pi.zero_apply]
    linarith
  · rintro rfl
    rw [neg_zero]
    exact isDominant_zero C

/-- The opposite of the Weyl vector is not dominant. -/
theorem not_isDominant_neg_rho [Nonempty I] : ¬ C.IsDominant (-C.rho) := by
  intro h
  have := h (Classical.arbitrary I)
  simp [rho] at this

/-- A simple root joined to another simple root is not dominant: its pairing with the coroot
of the other one is negative. -/
theorem not_isDominant_simpleRoot {i j : I} (h : C.cartan j i < 0) :
    ¬ C.IsDominant (C.simpleRoot i) :=
  fun hd => absurd (hd j) (not_le.mpr h)

/-- A weight is dominant exactly when every simple reflection lowers it: `s_i x` is `x` minus
a multiple of the simple root `α_i` by a natural number. -/
theorem isDominant_iff_simpleReflection (x : I → ℤ) :
    C.IsDominant x ↔ ∀ i, ∃ n : ℕ, C.simpleReflection i x = x - n • C.simpleRoot i := by
  constructor
  · intro h i
    refine ⟨(x i).toNat, ?_⟩
    rw [simpleReflection, ← natCast_zsmul, Int.toNat_of_nonneg (h i)]
  · intro h i
    obtain ⟨n, hn⟩ := h i
    rw [← natCast_zsmul] at hn
    have h1 := congrFun hn i
    simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      C.cartan_diag] at h1
    have h2 : x i = n := by linarith
    rw [h2]
    exact Int.natCast_nonneg _

/-- In rank one the dominant weights are a fundamental domain of the Weyl group: every weight
or its image under the simple reflection is dominant. -/
theorem isDominant_or_simpleReflection (C : CartanDatum (Fin 1)) (x : Fin 1 → ℤ) :
    C.IsDominant x ∨ C.IsDominant (C.simpleReflection 0 x) := by
  have h2 : C.simpleReflection 0 x 0 = -x 0 := by
    simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      C.cartan_diag]
    ring
  rcases le_total 0 (x 0) with h | h
  · left
    intro i
    fin_cases i
    exact h
  · right
    intro i
    fin_cases i
    change 0 ≤ C.simpleReflection 0 x 0
    rw [h2]
    linarith

/-- In rank one a weight and its image under the simple reflection are both dominant only for
the zero weight. -/
theorem isDominant_and_simpleReflection_iff (C : CartanDatum (Fin 1)) (x : Fin 1 → ℤ) :
    C.IsDominant x ∧ C.IsDominant (C.simpleReflection 0 x) ↔ x = 0 := by
  have h2 : C.simpleReflection 0 x 0 = -x 0 := by
    simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      C.cartan_diag]
    ring
  constructor
  · rintro ⟨h1, h3⟩
    funext i
    fin_cases i
    have h4 := h1 0
    have h5 := h3 0
    rw [h2] at h5
    change x 0 = 0
    linarith
  · rintro rfl
    refine ⟨isDominant_zero C, ?_⟩
    intro i
    simp [simpleReflection]

/-- Rank one: the fundamental weight and the zero weight are dominant, the opposite of the
fundamental weight is not. -/
theorem isDominant_typeA1 :
    (typeA 1).IsDominant ![1] ∧ (typeA 1).IsDominant ![0] ∧ ¬ (typeA 1).IsDominant ![-1] := by
  decide

variable [Fintype I]

/-- The pairing of a weight with the `i`-th simple coroot is its `i`-th coordinate. -/
theorem corootPairing_single [DecidableEq I] (i : I) (x : I → ℤ) :
    C.corootPairing (Pi.single i 1) x = x i := by
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [corootPairing, C.rootNorm_single i, C.form_single_left i, ← mul_assoc]
  exact Int.mul_ediv_cancel_left _ (mul_ne_zero two_ne_zero hd)

/-- A weight is dominant exactly when its pairings with all simple coroots are nonnegative. -/
theorem isDominant_iff_corootPairing_single_nonneg [DecidableEq I] (x : I → ℤ) :
    C.IsDominant x ↔ ∀ i, 0 ≤ C.corootPairing (Pi.single i 1) x := by
  simp only [corootPairing_single]
  rfl

/-- A weight is dominant exactly when its products with all simple roots, for the invariant
form, are nonnegative. -/
theorem isDominant_iff_form_single_nonneg [DecidableEq I] (x : I → ℤ) :
    C.IsDominant x ↔ ∀ i, 0 ≤ C.form (Pi.single i 1) x := by
  have hd : ∀ i, (0 : ℤ) < C.d i := fun i => by exact_mod_cast C.d_pos i
  simp only [C.form_single_left]
  exact forall_congr' fun i => ⟨fun h => mul_nonneg (hd i).le h, fun h => by
    by_contra h0
    have := mul_neg_of_pos_of_neg (hd i) (not_le.mp h0)
    linarith⟩

/-- In type `B₂` the roots whose weight is dominant are the highest root and the highest short
root. -/
theorem isDominant_toWeight_iff_typeB2 (C : CartanDatum (Fin 2)) (h01 : C.cartan 0 1 = -2)
    (h10 : C.cartan 1 0 = -1) (hd0 : C.d 0 = 1) (hd1 : C.d 1 = 2) {β : Fin 2 → ℤ}
    (hβ : β ∈ C.roots) :
    C.IsDominant (C.toWeight β) ↔ β = C.highestRoot ∨ β = C.highestShortRoot := by
  obtain rfl := eq_typeB2 C h01 h10 hd0 hd1
  rw [typeB2_highestRoot, typeB2_highestShortRoot]
  have key : ∀ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]], (∀ i, 0 ≤ typeB2.toWeight β i) ↔ β = ![2, 1] ∨ β = ![1, 1] := by decide
  exact key β ((mem_roots_typeB2 β).1 hβ)

/-- A weight is dominant exactly when its products with all positive roots, for the invariant
form, are nonnegative. -/
theorem isDominant_iff_form_positiveRoots_nonneg [DecidableEq I] (x : I → ℤ) :
    C.IsDominant x ↔ ∀ β ∈ C.positiveRoots, 0 ≤ C.form β x := by
  constructor
  · intro hx β hβ
    have hd : ∀ i, (0 : ℤ) ≤ C.d i := fun i => Int.natCast_nonneg _
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hβ.2 i) (mul_nonneg (hd i) (hx i))
  · intro h
    rw [isDominant_iff_form_single_nonneg]
    exact fun i => h _ ⟨C.single_mem_roots i, Pi.single_nonneg.2 zero_le_one⟩

/-- Rank one: the dominant weights are the multiples `j θ` of the highest root `θ` by the
nonnegative half-integers `j = n / 2`. -/
theorem isDominant_typeA1_iff (x : Fin 1 → ℤ) :
    (typeA 1).IsDominant x ↔
      ∃ n : ℕ, 2 • x = n • (typeA 1).toWeight (typeA 1).highestRoot := by
  have hθ : (typeA 1).toWeight (typeA 1).highestRoot = ![2] := by
    rw [typeA1_highestRoot]
    decide
  rw [hθ]
  constructor
  · intro hx
    refine ⟨(x 0).toNat, ?_⟩
    funext i
    fin_cases i
    have := Int.toNat_of_nonneg (hx 0)
    simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Matrix.cons_val_zero]
    omega
  · rintro ⟨n, hn⟩ i
    fin_cases i
    have := congrFun hn 0
    simp only [Fin.isValue, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Matrix.cons_val_zero] at this
    show (0 : ℤ) ≤ x 0
    omega

end Dominant

section Alcove

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- For a datum of finite type that is indecomposable, the alcove bounded by `β` consists of the
dominant weights `x` with `⟨x + ρ, β^∨⟩ < m`. -/
theorem alcoveOf_eq (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable) (β : I → ℤ) (m : ℕ) :
    C.alcoveOf β m = {x | C.IsDominant x ∧ C.corootPairing β (x + C.rho) < m} :=
  Set.ext fun _ => ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨h1, h2, h.1, h.2⟩⟩

/-- For a datum that is not of finite type, or not indecomposable, no weight lies in an
alcove. -/
theorem alcoveOf_eq_empty (h : ¬ (C.IsFiniteType ∧ C.IsIndecomposable)) (β : I → ℤ) (m : ℕ) :
    C.alcoveOf β m = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hx => h ⟨hx.1, hx.2.1⟩

/-- **The source's alcoves.** For the Cartan datum of a simple Lie algebra, of finite type and
indecomposable, the alcove of the highest root `θ` is the set of dominant weights `x` with
`⟨x + ρ, θ^∨⟩ < m`; the Weyl alcove at `ℓ` is this set with `m = ℓ / D` if the lacing number `D`
divides `ℓ`, and otherwise it is the set of dominant weights `x` with `⟨x + ρ, φ^∨⟩ < ℓ` for the
highest short root `φ`. -/
theorem alcove_eq_of_isFiniteType_of_isIndecomposable (h1 : C.IsFiniteType)
    (h2 : C.IsIndecomposable) (ℓ : ℕ) :
    C.alcoveLong ℓ = {x | C.IsDominant x ∧ C.corootPairing C.highestRoot (x + C.rho) < ℓ} ∧
      (C.lacingNumber ∣ ℓ → C.alcove ℓ = C.alcoveLong (ℓ / C.lacingNumber)) ∧
      (¬ C.lacingNumber ∣ ℓ → C.alcove ℓ =
        {x | C.IsDominant x ∧ C.corootPairing C.highestShortRoot (x + C.rho) < ℓ}) :=
  ⟨alcoveOf_eq C h1 h2 _ _, fun h => by rw [alcove, if_pos h, alcoveLong],
    fun h => by rw [alcove, if_neg h, alcoveOf_eq C h1 h2]⟩

/-- **Outside the source's domain.** For a Cartan datum that is not of finite type, or not
indecomposable, the sets of alcove weights are empty. -/
theorem alcove_eq_empty (h : ¬ (C.IsFiniteType ∧ C.IsIndecomposable)) (ℓ : ℕ) :
    C.alcove ℓ = ∅ ∧ C.alcoveLong ℓ = ∅ := by
  refine ⟨?_, alcoveOf_eq_empty C h _ _⟩
  rw [alcove]
  split_ifs <;> exact alcoveOf_eq_empty C h _ _

/-- The affine datum `A₁⁽¹⁾`, which is indecomposable and not of finite type, has no alcove
weights. -/
theorem alcove_affineA1 (ℓ : ℕ) : affineA1.alcove ℓ = ∅ ∧ affineA1.alcoveLong ℓ = ∅ :=
  alcove_eq_empty _ (fun h => RootSanity.not_isFiniteType_affineA1 h.1) ℓ

/-- The datum of type `A₁ × A₁`, which is of finite type and not indecomposable, has no alcove
weights: it has neither a highest root nor a highest short root. -/
theorem alcove_typeA1A1 (ℓ : ℕ) :
    RootSanity.typeA1A1.alcove ℓ = ∅ ∧ RootSanity.typeA1A1.alcoveLong ℓ = ∅ :=
  alcove_eq_empty _
    (fun h => RootSanity.typeA1A1_isFiniteType_and_not_isIndecomposable.2 h.2) ℓ

/-- The weights of the Weyl alcove are dominant, and a datum with a weight in its Weyl alcove is
of finite type and indecomposable. -/
theorem isDominant_of_mem_alcove {ℓ : ℕ} {x : I → ℤ} (hx : x ∈ C.alcove ℓ) :
    C.IsDominant x ∧ C.IsFiniteType ∧ C.IsIndecomposable := by
  rw [alcove] at hx
  split_ifs at hx <;> exact ⟨hx.2.2.1, hx.1, hx.2.1⟩

/-- The alcoves of the highest root grow with the bound. -/
theorem alcoveLong_mono {m m' : ℕ} (h : m ≤ m') : C.alcoveLong m ⊆ C.alcoveLong m' :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, lt_of_lt_of_le hx.2.2.2 (by exact_mod_cast h)⟩

/-- For the datum of a simple Lie algebra and `ℓ` not divisible by the lacing number, the zero
weight lies in the Weyl alcove exactly when `ℓ` is at least the Coxeter number. -/
theorem zero_mem_alcove_iff (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable)
    (h : 0 ≤ C.corootPairing C.highestShortRoot C.rho) {ℓ : ℕ} (hD : ¬ C.lacingNumber ∣ ℓ) :
    (0 : I → ℤ) ∈ C.alcove ℓ ↔ C.coxeterNumber ≤ ℓ := by
  rw [alcove, if_neg hD, alcoveOf_eq C h1 h2, Set.mem_ofPred_eq, zero_add, coxeterNumber]
  have h1 := Int.toNat_of_nonneg h
  constructor
  · rintro ⟨-, h2⟩
    omega
  · intro h2
    exact ⟨isDominant_zero C, by omega⟩

/-- For the datum of a simple Lie algebra, the zero weight lies in the alcove of the highest
root exactly when the bound is at least the dual Coxeter number: the weights of level `k` are
bounded by `k` plus that number. -/
theorem zero_mem_alcoveLong_iff (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable)
    (h : 0 ≤ C.corootPairing C.highestRoot C.rho) (m : ℕ) :
    (0 : I → ℤ) ∈ C.alcoveLong m ↔ C.dualCoxeterNumber ≤ m := by
  rw [alcoveLong, alcoveOf_eq C h1 h2, Set.mem_ofPred_eq, zero_add, dualCoxeterNumber]
  have h1 := Int.toNat_of_nonneg h
  constructor
  · rintro ⟨-, h2⟩
    omega
  · intro h2
    exact ⟨isDominant_zero C, by omega⟩

/-- For the datum of a simple Lie algebra and `ℓ` divisible by the lacing number `D`, the zero
weight lies in the Weyl alcove exactly when `ℓ / D` is at least the dual Coxeter number. -/
theorem zero_mem_alcove_iff_of_dvd (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable)
    (h : 0 ≤ C.corootPairing C.highestRoot C.rho) {ℓ : ℕ} (hD : C.lacingNumber ∣ ℓ) :
    (0 : I → ℤ) ∈ C.alcove ℓ ↔ C.dualCoxeterNumber ≤ ℓ / C.lacingNumber := by
  rw [alcove, if_pos hD, ← alcoveLong, zero_mem_alcoveLong_iff C h1 h2 h]

/-- Rank one: the alcove of the highest root consists of the weights `0, 1, …, m - 2`. -/
theorem alcoveLong_rank_one (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) (m : ℕ) :
    C.alcoveLong m = {x : Fin 1 → ℤ | 0 ≤ x 0 ∧ x 0 + 2 ≤ (m : ℤ)} := by
  obtain rfl := eq_typeA_one C hd
  have h1 : (![1] : Fin 1 → ℤ) = Pi.single 0 1 := by decide
  ext x
  rw [alcoveLong, alcoveOf_eq _ typeA1_isFiniteType_and_isIndecomposable.1
    typeA1_isFiniteType_and_isIndecomposable.2, typeA1_highestRoot, h1, Set.mem_ofPred_eq,
    corootPairing_single, Set.mem_ofPred_eq]
  simp only [Pi.add_apply, rho]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨h2 0, by omega⟩
  · rintro ⟨h2, h3⟩
    refine ⟨fun i => ?_, by omega⟩
    fin_cases i
    exact h2

/-- Rank one, the datum of `sl₂`: the Weyl alcove consists of the weights `0, 1, …, ℓ - 2`, for
every `ℓ`. -/
theorem alcove_rank_one (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) (ℓ : ℕ) :
    C.alcove ℓ = {x : Fin 1 → ℤ | 0 ≤ x 0 ∧ x 0 + 2 ≤ (ℓ : ℤ)} := by
  rw [← alcoveLong_rank_one C hd ℓ]
  obtain rfl := eq_typeA_one C hd
  rw [alcove, typeA1_lacingNumber, if_pos (one_dvd _), Nat.div_one, alcoveLong]

/-- The pairing of a weight with the coroot of the highest short root of `B₂`. -/
theorem corootPairing_typeB2_short (y : Fin 2 → ℤ) :
    typeB2.corootPairing ![1, 1] y = y 0 + 2 * y 1 := by
  have h1 : typeB2.form ![1, 1] y = y 0 + 2 * y 1 := by
    simp [form, typeB2, Fin.sum_univ_two]
  have h2 : typeB2.rootNorm ![1, 1] = 2 := by decide
  rw [corootPairing, h1, h2]
  exact Int.mul_ediv_cancel_left _ two_ne_zero

/-- The pairing of a weight with the coroot of the highest root of `B₂`. -/
theorem corootPairing_typeB2_long (y : Fin 2 → ℤ) :
    typeB2.corootPairing ![2, 1] y = y 0 + y 1 := by
  have h1 : 2 * typeB2.form ![2, 1] y = 4 * (y 0 + y 1) := by
    simp [form, typeB2, Fin.sum_univ_two]
    ring
  have h2 : typeB2.rootNorm ![2, 1] = 4 := by decide
  rw [corootPairing, h1, h2]
  exact Int.mul_ediv_cancel_left _ (by norm_num)

/-- Type `B₂` with the first simple root short: the alcove of the highest root
`2 α₀ + α₁`. -/
theorem alcoveLong_typeB2 (C : CartanDatum (Fin 2)) (h01 : C.cartan 0 1 = -2)
    (h10 : C.cartan 1 0 = -1) (hd0 : C.d 0 = 1) (hd1 : C.d 1 = 2) (m : ℕ) :
    C.alcoveLong m = {x : Fin 2 → ℤ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 + 2 < (m : ℤ)} := by
  obtain rfl := eq_typeB2 C h01 h10 hd0 hd1
  ext x
  rw [alcoveLong, alcoveOf_eq _ typeB2_isFiniteType_and_isIndecomposable.1
    typeB2_isFiniteType_and_isIndecomposable.2, typeB2_highestRoot, Set.mem_ofPred_eq,
    corootPairing_typeB2_long, Set.mem_ofPred_eq]
  simp only [Pi.add_apply, rho, IsDominant, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩
    exact ⟨h2, h3, by omega⟩
  · rintro ⟨h2, h3, h4⟩
    exact ⟨⟨h2, h3⟩, by omega⟩

/-- Type `B₂`, `ℓ` even: the lacing number `2` divides `ℓ`, and the Weyl alcove is the alcove
of the highest root `2 α₀ + α₁` with bound `ℓ / 2`. -/
theorem alcove_typeB2_even (C : CartanDatum (Fin 2)) (h01 : C.cartan 0 1 = -2)
    (h10 : C.cartan 1 0 = -1) (hd0 : C.d 0 = 1) (hd1 : C.d 1 = 2) (n : ℕ) :
    C.alcove (2 * n) = {x : Fin 2 → ℤ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 + 2 < (n : ℤ)} := by
  rw [← alcoveLong_typeB2 C h01 h10 hd0 hd1 n]
  obtain rfl := eq_typeB2 C h01 h10 hd0 hd1
  rw [alcove, typeB2_lacingNumber, if_pos (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left n two_pos, alcoveLong]

/-- Type `B₂`, `ℓ` odd: the lacing number `2` does not divide `ℓ`, and the Weyl alcove is
bounded by the highest short root `α₀ + α₁`, with bound `ℓ`. -/
theorem alcove_typeB2_odd (C : CartanDatum (Fin 2)) (h01 : C.cartan 0 1 = -2)
    (h10 : C.cartan 1 0 = -1) (hd0 : C.d 0 = 1) (hd1 : C.d 1 = 2) (n : ℕ) :
    C.alcove (2 * n + 1) =
      {x : Fin 2 → ℤ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + 2 * x 1 + 3 < 2 * (n : ℤ) + 1} := by
  obtain rfl := eq_typeB2 C h01 h10 hd0 hd1
  ext x
  rw [alcove, typeB2_lacingNumber, if_neg (by omega),
    alcoveOf_eq _ typeB2_isFiniteType_and_isIndecomposable.1
      typeB2_isFiniteType_and_isIndecomposable.2, typeB2_highestShortRoot, Set.mem_ofPred_eq,
    corootPairing_typeB2_short, Set.mem_ofPred_eq]
  simp only [Pi.add_apply, rho, IsDominant, Fin.forall_fin_two]
  push_cast
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩
    exact ⟨h2, h3, by omega⟩
  · rintro ⟨h2, h3, h4⟩
    exact ⟨⟨h2, h3⟩, by omega⟩

/-- Rank one: the Weyl alcove for `ℓ = 2` holds the zero weight and not the fundamental weight;
the one for `ℓ = 3` holds both. -/
theorem mem_alcove_typeA1 :
    (![0] : Fin 1 → ℤ) ∈ (typeA 1).alcove 2 ∧ (![1] : Fin 1 → ℤ) ∉ (typeA 1).alcove 2 ∧
      (![1] : Fin 1 → ℤ) ∈ (typeA 1).alcove 3 := by
  rw [alcove_rank_one _ rfl, alcove_rank_one _ rfl]
  exact ⟨⟨by decide, by decide⟩, fun h => absurd h.2 (by decide), ⟨by decide, by decide⟩⟩

/-- Type `B₂`: the second fundamental weight lies in the alcove of the highest root with bound
`4` and not in the Weyl alcove for `ℓ = 5`, which is bounded by the highest short root. -/
theorem mem_alcove_typeB2 :
    (![0, 1] : Fin 2 → ℤ) ∉ typeB2.alcove 5 ∧ (![0, 1] : Fin 2 → ℤ) ∈ typeB2.alcoveLong 4 := by
  have h5 := alcove_typeB2_odd typeB2 rfl rfl rfl rfl 2
  rw [show 2 * 2 + 1 = 5 from rfl] at h5
  rw [h5, alcoveLong_typeB2 _ rfl rfl rfl rfl]
  exact ⟨fun h => absurd h.2.2 (by decide), ⟨by decide, by decide, by decide⟩⟩

/-- Type `B₂`: the zero weight lies in the Weyl alcoves for `ℓ = 5` and `ℓ = 6` and not in the
one for `ℓ = 4`. -/
theorem zero_mem_alcove_typeB2 :
    (0 : Fin 2 → ℤ) ∉ typeB2.alcove 4 ∧ (0 : Fin 2 → ℤ) ∈ typeB2.alcove 5 ∧
      (0 : Fin 2 → ℤ) ∈ typeB2.alcove 6 := by
  have h4 := alcove_typeB2_even typeB2 rfl rfl rfl rfl 2
  have h5 := alcove_typeB2_odd typeB2 rfl rfl rfl rfl 2
  have h6 := alcove_typeB2_even typeB2 rfl rfl rfl rfl 3
  rw [show 2 * 2 = 4 from rfl] at h4
  rw [show 2 * 2 + 1 = 5 from rfl] at h5
  rw [show 2 * 3 = 6 from rfl] at h6
  rw [h4, h5, h6]
  exact ⟨fun h => absurd h.2.2 (by decide), ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩⟩

/-- Type `B₂`: the Weyl alcoves do not grow with `ℓ`.  The first fundamental weight lies in the
Weyl alcove for `ℓ = 5`, bounded by the highest short root, and not in the one for `ℓ = 6`,
bounded by the highest root at `6 / 2`. -/
theorem not_alcove_mono_typeB2 :
    (![1, 0] : Fin 2 → ℤ) ∈ typeB2.alcove 5 ∧ (![1, 0] : Fin 2 → ℤ) ∉ typeB2.alcove 6 := by
  have h5 := alcove_typeB2_odd typeB2 rfl rfl rfl rfl 2
  have h6 := alcove_typeB2_even typeB2 rfl rfl rfl rfl 3
  rw [show 2 * 2 + 1 = 5 from rfl] at h5
  rw [show 2 * 3 = 6 from rfl] at h6
  rw [h5, h6]
  exact ⟨⟨by decide, by decide, by decide⟩, fun h => absurd h.2.2 (by decide)⟩

/-- **The source's form of the Weyl alcove, first case.** For the datum of a simple Lie algebra
whose highest short root `φ` has square length `2`, and `ℓ` not divisible by the lacing number,
the Weyl alcove consists of the dominant weights `x` with `(x + ρ, φ) < ℓ` for the invariant
form. -/
theorem alcove_eq_form_lt (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable)
    (h : C.rootNorm C.highestShortRoot = 2) {ℓ : ℕ} (hD : ¬ C.lacingNumber ∣ ℓ) :
    C.alcove ℓ = {x | C.IsDominant x ∧ C.form C.highestShortRoot (x + C.rho) < ℓ} := by
  ext x
  rw [alcove, if_neg hD, alcoveOf_eq C h1 h2, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    corootPairing, h, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- **The source's form of the Weyl alcove, second case.** For the datum of a simple Lie algebra
with lacing number `D`, whose highest root `θ` has square length `2 D`, and `ℓ` divisible by
`D`, the Weyl alcove consists of the dominant weights `x` with `(x + ρ, θ) < ℓ` for the
invariant form. -/
theorem alcove_eq_form_lt_of_dvd (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable)
    (h : C.rootNorm C.highestRoot = 2 * C.lacingNumber) {ℓ : ℕ} (hD : C.lacingNumber ∣ ℓ)
    (hℓ : 0 < ℓ) :
    C.alcove ℓ = {x | C.IsDominant x ∧ C.form C.highestRoot (x + C.rho) < ℓ} := by
  have hpos : 0 < C.lacingNumber := Nat.pos_of_dvd_of_pos hD hℓ
  have hpos' : (0 : ℤ) < (C.lacingNumber : ℤ) := by exact_mod_cast hpos
  ext x
  rw [alcove, if_pos hD, alcoveOf_eq C h1 h2, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    corootPairing, h, Int.mul_ediv_mul_of_pos _ _ two_pos]
  obtain ⟨n, rfl⟩ := hD
  rw [Nat.mul_div_cancel_left n hpos, Int.ediv_lt_iff_lt_mul hpos']
  push_cast
  rw [mul_comm]

/-- If the highest root has square length `2`, the alcove of the highest root consists of the
dominant weights `x` with `(x + ρ, θ) < m`. -/
theorem alcoveLong_eq_form_lt (h1 : C.IsFiniteType) (h2 : C.IsIndecomposable)
    (h : C.rootNorm C.highestRoot = 2) (m : ℕ) :
    C.alcoveLong m = {x | C.IsDominant x ∧ C.form C.highestRoot (x + C.rho) < m} := by
  ext x
  rw [alcoveLong, alcoveOf_eq C h1 h2, Set.mem_ofPred_eq, Set.mem_ofPred_eq, corootPairing, h,
    Int.mul_ediv_cancel_left _ two_ne_zero]

/-- If the lacing number is `1`, the Weyl alcove at `ℓ` is the alcove of the highest root with
bound `ℓ`. -/
theorem alcove_eq_alcoveLong (h : C.lacingNumber = 1) (ℓ : ℕ) : C.alcove ℓ = C.alcoveLong ℓ := by
  rw [alcove, h, if_pos (one_dvd _), Nat.div_one, alcoveLong]

/-- Type `A₂`: the pairing of a weight with the coroot of the highest root `α₀ + α₁`. -/
theorem corootPairing_typeA2_highest (y : Fin 2 → ℤ) :
    (typeA 2).corootPairing ![1, 1] y = y 0 + y 1 := by
  have h1 : (typeA 2).form ![1, 1] y = y 0 + y 1 := by
    simp [form, typeA, ofSymm, Fin.sum_univ_two]
  have h2 : (typeA 2).rootNorm ![1, 1] = 2 := by decide
  rw [corootPairing, h1, h2]
  exact Int.mul_ediv_cancel_left _ two_ne_zero

/-- Type `A₂`, which is simply laced: the Weyl alcove consists of the dominant weights `x` with
`(x + ρ, θ) < ℓ` for the highest root `θ = α₀ + α₁`, that is, with `x 0 + x 1 + 2 < ℓ`, for
every `ℓ`; it is the alcove of the highest root with the same bound. -/
theorem alcove_typeA2 (ℓ : ℕ) :
    (typeA 2).alcove ℓ = {x : Fin 2 → ℤ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 + 2 < (ℓ : ℤ)} ∧
      (typeA 2).alcoveLong ℓ = (typeA 2).alcove ℓ := by
  have h : (typeA 2).alcoveOf ![1, 1] ℓ =
      {x : Fin 2 → ℤ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 + 2 < (ℓ : ℤ)} := by
    ext x
    rw [alcoveOf_eq _ typeA2_isFiniteType_and_isIndecomposable.1
      typeA2_isFiniteType_and_isIndecomposable.2, Set.mem_ofPred_eq,
      corootPairing_typeA2_highest, Set.mem_ofPred_eq]
    simp only [Pi.add_apply, rho, IsDominant, Fin.forall_fin_two]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      exact ⟨h2, h3, by omega⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨⟨h2, h3⟩, by omega⟩
  rw [alcove_eq_alcoveLong _ typeA2_lacingNumber, alcoveLong, typeA2_highestRoot]
  exact ⟨h, rfl⟩

/-- Rank one, the datum of `sl₂`: the Weyl alcove has `ℓ - 1` elements, the weights
`0, 1, …, ℓ - 2`. -/
theorem ncard_alcove_rank_one (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) (ℓ : ℕ) :
    (C.alcove ℓ).ncard = ℓ - 1 := by
  rw [alcove_rank_one C hd]
  have h : {x : Fin 1 → ℤ | 0 ≤ x 0 ∧ x 0 + 2 ≤ (ℓ : ℤ)} =
      (fun n : ℕ => (fun _ => (n : ℤ) : Fin 1 → ℤ)) '' (Finset.range (ℓ - 1) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(x 0).toNat, by omega, funext fun i => ?_⟩
      fin_cases i
      exact Int.toNat_of_nonneg h1
    · rintro ⟨n, hn, rfl⟩
      exact ⟨Int.natCast_nonneg n, by show (n : ℤ) + 2 ≤ ℓ; omega⟩
  rw [h, Set.ncard_image_of_injective _ fun a b hab => by simpa using congrFun hab 0,
    Set.ncard_coe_finset, Finset.card_range]

/-- The datum of `sl₂` at `ℓ = 8`: the Weyl alcove has seven elements. -/
theorem ncard_alcove_typeA1_eight : ((typeA 1).alcove 8).ncard = 7 :=
  ncard_alcove_rank_one _ rfl 8

/-- Type `B₂`, `ℓ` odd: the Weyl alcove consists of the weights `x` with
`0 < ⟨x + ρ, β^∨⟩ < ℓ` for all positive roots `β`: the wall of the highest short root is its
only upper wall. -/
theorem mem_alcove_typeB2_iff (n : ℕ) (x : Fin 2 → ℤ) :
    x ∈ typeB2.alcove (2 * n + 1) ↔ ∀ β ∈ typeB2.positiveRoots,
      0 < typeB2.corootPairing β (x + typeB2.rho) ∧
        typeB2.corootPairing β (x + typeB2.rho) < ((2 * n + 1 : ℕ) : ℤ) := by
  have h10 : ∀ y : Fin 2 → ℤ, typeB2.corootPairing ![1, 0] y = y 0 := by
    intro y
    have h1 : typeB2.form ![1, 0] y = y 0 := by simp [form, typeB2, Fin.sum_univ_two]
    have h2 : typeB2.rootNorm ![1, 0] = 2 := by decide
    rw [corootPairing, h1, h2]
    exact Int.mul_ediv_cancel_left _ two_ne_zero
  have h01 : ∀ y : Fin 2 → ℤ, typeB2.corootPairing ![0, 1] y = y 1 := by
    intro y
    have h1 : 2 * typeB2.form ![0, 1] y = 4 * y 1 := by
      simp [form, typeB2, Fin.sum_univ_two]
      ring
    have h2 : typeB2.rootNorm ![0, 1] = 4 := by decide
    rw [corootPairing, h1, h2]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [alcove_typeB2_odd _ rfl rfl rfl rfl, positiveRoots_typeB2]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, corootPairing_typeB2_long,
    corootPairing_typeB2_short, h10, h01, Set.mem_ofPred_eq, Pi.add_apply, rho]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩⟩
  · rintro ⟨-, ⟨-, h3⟩, ⟨h4, -⟩, ⟨h5, -⟩⟩
    exact ⟨by omega, by omega, by omega⟩

end Alcove

section Affine

variable {I : Type*} (C : CartanDatum I)

/-- The reflection of the weight lattice in the hyperplane `⟨x, α_i^∨⟩ = n ℓ`, as an affine
automorphism: the simple reflection followed by the translation by `n ℓ α_i`. -/
noncomputable def wallReflection (ℓ : ℕ) (i : I) (n : ℤ) : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ) :=
  AffineEquiv.constVAdd ℤ (I → ℤ) ((n * ℓ) • C.simpleRoot i) *
    (C.weightReflection i).toAffineEquiv

/-- The values of the reflection in the hyperplane `⟨x, α_i^∨⟩ = n ℓ`. -/
theorem wallReflection_apply (ℓ : ℕ) (i : I) (n : ℤ) (x : I → ℤ) :
    wallReflection C ℓ i n x = x - (x i - n * ℓ) • C.simpleRoot i := by
  rw [wallReflection, AffineEquiv.mul_def, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
    LinearEquiv.coe_toAffineEquiv, weightReflection_apply, simpleReflection, vadd_eq_add, sub_smul]
  abel

variable [Fintype I] [DecidableEq I]

/-- The reflection in the hyperplane `⟨x, α_i^∨⟩ = n ℓ` lies in the affine Weyl group. -/
theorem wallReflection_mem (ℓ : ℕ) (i : I) (n : ℤ) :
    wallReflection C ℓ i n ∈ C.affineWeylGroup ℓ :=
  Subgroup.subset_closure ⟨Pi.single i 1, C.single_mem_roots i, n, fun x => by
    rw [wallReflection_apply, corootPairing_single, toWeight_single]⟩

/-- The affine Weyl group contains the simple reflections, hence the Weyl group. -/
theorem exists_mem_affineWeylGroup_simpleReflection (ℓ : ℕ) (i : I) :
    ∃ s ∈ C.affineWeylGroup ℓ, ∀ x, s x = C.simpleReflection i x :=
  ⟨wallReflection C ℓ i 0, wallReflection_mem C ℓ i 0, fun x => by
    rw [wallReflection_apply, simpleReflection, zero_mul, sub_zero]⟩

/-- The affine Weyl group contains the translations by `ℓ` times the simple roots. -/
theorem exists_mem_affineWeylGroup_translation (ℓ : ℕ) (i : I) :
    ∃ t ∈ C.affineWeylGroup ℓ, ∀ x, t x = x + (ℓ : ℤ) • C.simpleRoot i := by
  refine ⟨wallReflection C ℓ i 1 * wallReflection C ℓ i 0,
    mul_mem (wallReflection_mem C ℓ i 1) (wallReflection_mem C ℓ i 0), fun x => ?_⟩
  rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, wallReflection_apply, wallReflection_apply]
  funext j
  simp only [simpleRoot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, C.cartan_diag]
  ring

/-- Rank one, the datum of `sl₂`: every element of the affine Weyl group is of the form
`x ↦ x + 2 ℓ m` or `x ↦ -x + 2 ℓ m`, in the coordinate of the fundamental weight. -/
theorem affineWeylGroup_rank_one (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) (ℓ : ℕ) :
    ∀ s ∈ C.affineWeylGroup ℓ, ∀ x : Fin 1 → ℤ,
      2 * (ℓ : ℤ) ∣ s x 0 - x 0 ∨ 2 * (ℓ : ℤ) ∣ s x 0 + x 0 := by
  obtain rfl := eq_typeA_one C hd
  intro s hs
  refine Subgroup.closure_induction (p := fun s _ => ∀ x : Fin 1 → ℤ,
    2 * (ℓ : ℤ) ∣ s x 0 - x 0 ∨ 2 * (ℓ : ℤ) ∣ s x 0 + x 0) ?_ ?_ ?_ ?_ hs
  · rintro s ⟨β, hβ, n, hs⟩ x
    right
    have hβ' := (mem_roots_typeA1 β).1 hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ'
    rw [hs x]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases hβ' with rfl | rfl
    · have h2 : (typeA 1).corootPairing ![1] x = x 0 := by
        have h3 : (typeA 1).form ![1] x = x 0 := by simp [form, typeA, ofSymm]
        have h4 : (typeA 1).rootNorm ![1] = 2 := by decide
        rw [corootPairing, h3, h4]
        exact Int.mul_ediv_cancel_left _ two_ne_zero
      have h5 : (typeA 1).toWeight ![1] 0 = 2 := by decide
      rw [h2, h5]
      exact ⟨n, by ring⟩
    · have h2 : (typeA 1).corootPairing ![-1] x = -x 0 := by
        have h3 : (typeA 1).form ![-1] x = -x 0 := by simp [form, typeA, ofSymm]
        have h4 : (typeA 1).rootNorm ![-1] = 2 := by decide
        rw [corootPairing, h3, h4]
        exact Int.mul_ediv_cancel_left _ two_ne_zero
      have h5 : (typeA 1).toWeight ![-1] 0 = -2 := by decide
      rw [h2, h5]
      exact ⟨-n, by ring⟩
  · intro x
    left
    simp
  · intro s t _ _ hs ht x
    rw [AffineEquiv.mul_def, AffineEquiv.trans_apply]
    rcases hs (t x) with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases ht x with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨a + b, by linear_combination ha + hb⟩
    · exact Or.inr ⟨a + b, by linear_combination ha + hb⟩
    · exact Or.inr ⟨a - b, by linear_combination ha - hb⟩
    · exact Or.inl ⟨a - b, by linear_combination ha - hb⟩
  · intro s _ hs x
    rw [AffineEquiv.inv_def]
    rcases hs (s.symm x) with h1 | h1
    · left
      rw [AffineEquiv.apply_symm_apply] at h1
      rwa [← neg_sub, dvd_neg]
    · right
      rw [AffineEquiv.apply_symm_apply] at h1
      rwa [add_comm]

/-- Rank one, `ℓ = 1`: the affine Weyl group contains the translation by the simple root, which
is twice the fundamental weight. -/
theorem exists_mem_affineWeylGroup_typeA1 :
    ∃ t ∈ (typeA 1).affineWeylGroup 1, ∀ x : Fin 1 → ℤ, t x = x + ![2] := by
  obtain ⟨t, ht, h⟩ := exists_mem_affineWeylGroup_translation (typeA 1) 1 0
  refine ⟨t, ht, fun x => ?_⟩
  rw [h]
  congr 1
  decide

/-- The affine Weyl group contains the Weyl group, acting linearly. -/
theorem toAffineEquiv_mem_affineWeylGroup (ℓ : ℕ) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) : w.toAffineEquiv ∈ C.affineWeylGroup ℓ := by
  refine Subgroup.closure_induction (p := fun w _ => w.toAffineEquiv ∈ C.affineWeylGroup ℓ)
    ?_ ?_ ?_ ?_ hw
  · rintro s ⟨i, hs⟩
    obtain ⟨t, ht, htx⟩ := exists_mem_affineWeylGroup_simpleReflection C ℓ i
    have e : s.toAffineEquiv = t := by
      ext x : 1
      rw [LinearEquiv.coe_toAffineEquiv, hs, htx]
    rw [e]
    exact ht
  · have e : (1 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).toAffineEquiv = 1 := by
      ext x : 1
      rfl
    rw [e]
    exact one_mem _
  · intro s t _ _ hs ht
    have e : (s * t).toAffineEquiv = s.toAffineEquiv * t.toAffineEquiv := by
      ext x : 1
      rfl
    rw [e]
    exact mul_mem hs ht
  · intro s _ hs
    have e : (s⁻¹).toAffineEquiv = (s.toAffineEquiv)⁻¹ := by
      ext x : 1
      rfl
    rw [e]
    exact inv_mem hs

/-- The affine Weyl group contains the translations by `ℓ` times the elements of the root
lattice. -/
theorem constVAdd_mem_affineWeylGroup (ℓ : ℕ) (γ : I → ℤ) :
    AffineEquiv.constVAdd ℤ (I → ℤ) ((ℓ : ℤ) • C.toWeight γ) ∈ C.affineWeylGroup ℓ := by
  have key : ∀ v ∈ AddSubgroup.closure (Set.range fun i => (ℓ : ℤ) • C.simpleRoot i),
      AffineEquiv.constVAdd ℤ (I → ℤ) v ∈ C.affineWeylGroup ℓ := by
    intro v hv
    refine AddSubgroup.closure_induction
      (p := fun v _ => AffineEquiv.constVAdd ℤ (I → ℤ) v ∈ C.affineWeylGroup ℓ) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      obtain ⟨t, ht, htx⟩ := exists_mem_affineWeylGroup_translation C ℓ i
      have e : AffineEquiv.constVAdd ℤ (I → ℤ) ((ℓ : ℤ) • C.simpleRoot i) = t := by
        ext x : 1
        rw [AffineEquiv.constVAdd_apply, htx, vadd_eq_add, add_comm]
      rw [e]
      exact ht
    · rw [AffineEquiv.constVAdd_zero]
      exact one_mem _
    · intro v w _ _ hv hw
      rw [AffineEquiv.constVAdd_add]
      exact mul_mem hv hw
    · intro v _ hv
      have e : AffineEquiv.constVAdd ℤ (I → ℤ) (-v) = (AffineEquiv.constVAdd ℤ (I → ℤ) v)⁻¹ := by
        ext x : 1
        rw [AffineEquiv.inv_def, AffineEquiv.constVAdd_symm]
      rw [e]
      exact inv_mem hv
  apply key
  rw [toWeight, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  rw [smul_comm]
  exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) (γ i)

/-- For a datum of finite type the affine Weyl group is the semidirect product of the Weyl
group with the translations by `ℓ` times the root lattice: its elements are the maps
`x ↦ w x + ℓ γ` with `w` in the Weyl group and `γ` in the root lattice. -/
theorem mem_affineWeylGroup_iff (h : C.IsFiniteType) (ℓ : ℕ) (s : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) :
    s ∈ C.affineWeylGroup ℓ ↔
      ∃ w ∈ C.weylGroup, ∃ γ : I → ℤ, ∀ x, s x = w x + (ℓ : ℤ) • C.toWeight γ := by
  constructor
  · intro hs
    refine Subgroup.closure_induction (p := fun s _ => ∃ w ∈ C.weylGroup, ∃ γ : I → ℤ,
      ∀ x, s x = w x + (ℓ : ℤ) • C.toWeight γ) ?_ ?_ ?_ ?_ hs
    · rintro s ⟨β, hβ, n, hs⟩
      obtain ⟨t, ht, htx⟩ := RootSanity.exists_mem_weylGroup_reflection C h hβ
      refine ⟨t, ht, n • β, fun x => ?_⟩
      rw [hs, htx, toWeight_smul, sub_smul, mul_smul, smul_comm (ℓ : ℤ) n]
      abel
    · exact ⟨1, one_mem _, 0, fun x => by simp [toWeight_zero]⟩
    · rintro s t _ _ ⟨w₁, hw₁, γ₁, h₁⟩ ⟨w₂, hw₂, γ₂, h₂⟩
      obtain ⟨γ', hγ'⟩ := exists_toWeight_eq_apply hw₁ γ₂
      refine ⟨w₁ * w₂, mul_mem hw₁ hw₂, γ' + γ₁, fun x => ?_⟩
      rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, h₁, h₂, map_add, map_smul, ← hγ',
        toWeight_add, smul_add, LinearEquiv.mul_apply]
      abel
    · rintro s _ ⟨w, hw, γ, h₁⟩
      obtain ⟨γ', hγ'⟩ := exists_toWeight_eq_apply (inv_mem hw) γ
      refine ⟨w⁻¹, inv_mem hw, -γ', fun x => ?_⟩
      apply s.injective
      rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply, h₁, map_add, map_smul, toWeight_neg,
        hγ', map_neg]
      have e1 : w (w⁻¹ x) = x := w.apply_symm_apply x
      have e2 : w (w⁻¹ (C.toWeight γ)) = C.toWeight γ := w.apply_symm_apply _
      rw [e1, e2]
      simp
  · rintro ⟨w, hw, γ, hs⟩
    have e : s = AffineEquiv.constVAdd ℤ (I → ℤ) ((ℓ : ℤ) • C.toWeight γ) * w.toAffineEquiv := by
      ext x : 1
      rw [hs, AffineEquiv.mul_def, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
        LinearEquiv.coe_toAffineEquiv, vadd_eq_add, add_comm]
    rw [e]
    exact mul_mem (constVAdd_mem_affineWeylGroup C ℓ γ) (toAffineEquiv_mem_affineWeylGroup C ℓ hw)

/-- Type `B₂`, with the long simple root second: for `ℓ ≠ 0` the affine Weyl group contains the
translation by `ℓ` times the long simple root `(-2, 2)`, and it does not contain the translation
by `ℓ` times `(-1, 1)`, the half of this root, which is its coroot.  So its translations are
those by `ℓ` times the root lattice, and not those by `ℓ` times the coroot lattice. -/
theorem translation_mem_affineWeylGroup_typeB2 {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (∃ t ∈ typeB2.affineWeylGroup ℓ, ∀ x : Fin 2 → ℤ, t x = x + (ℓ : ℤ) • ![-2, 2]) ∧
      ¬ ∃ t ∈ typeB2.affineWeylGroup ℓ, ∀ x : Fin 2 → ℤ, t x = x + (ℓ : ℤ) • ![-1, 1] := by
  constructor
  · obtain ⟨t, ht, htx⟩ := exists_mem_affineWeylGroup_translation typeB2 ℓ 1
    refine ⟨t, ht, fun x => ?_⟩
    rw [htx]
    congr 2
    decide
  · rintro ⟨t, ht, htx⟩
    obtain ⟨w, -, γ, hs⟩ :=
      (mem_affineWeylGroup_iff typeB2 RootSanity.isFiniteType_small.2.1 ℓ t).1 ht
    have h0 := congrFun (hs 0) 0
    have c00 : typeB2.cartan 0 0 = 2 := by decide
    have c01 : typeB2.cartan 0 1 = -2 := by decide
    rw [htx, map_zero, zero_add, zero_add] at h0
    simp only [Pi.smul_apply, smul_eq_mul, toWeight_apply, Fin.sum_univ_two, c00, c01,
      Matrix.cons_val_zero] at h0
    have hℓ' : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
    have h1 := mul_left_cancel₀ hℓ' h0
    omega

/-- For a datum of finite type and `ℓ ≠ 0` the dilation `x ↦ ℓ x` of the weight lattice carries
the affine Weyl group `W_1`, generated by the reflections `s_{β, n}`, onto `W_ℓ`: an affine
automorphism `s` lies in `W_ℓ` exactly when `s (ℓ x) = ℓ s' x` for an element `s'` of `W_1`. -/
theorem mem_affineWeylGroup_iff_dilation (h : C.IsFiniteType) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (s : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) :
    s ∈ C.affineWeylGroup ℓ ↔
      ∃ s' ∈ C.affineWeylGroup 1, ∀ x, s ((ℓ : ℤ) • x) = (ℓ : ℤ) • s' x := by
  have hℓ' : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  constructor
  · intro hs
    obtain ⟨w, hw, γ, hs⟩ := (mem_affineWeylGroup_iff C h ℓ s).1 hs
    refine ⟨AffineEquiv.constVAdd ℤ (I → ℤ) (C.toWeight γ) * w.toAffineEquiv,
      (mem_affineWeylGroup_iff C h 1 _).2 ⟨w, hw, γ, fun x => ?_⟩, fun x => ?_⟩
    · rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
        LinearEquiv.coe_toAffineEquiv, vadd_eq_add, add_comm, Nat.cast_one, one_smul]
    · rw [hs, AffineEquiv.mul_def, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
        LinearEquiv.coe_toAffineEquiv, vadd_eq_add, map_smul, smul_add, add_comm]
  · rintro ⟨s', hs', hx⟩
    obtain ⟨w, hw, γ, h1⟩ := (mem_affineWeylGroup_iff C h 1 s').1 hs'
    refine (mem_affineWeylGroup_iff C h ℓ s).2 ⟨w, hw, γ, fun x => ?_⟩
    have h0 : s 0 = (ℓ : ℤ) • C.toWeight γ := by
      have := hx 0
      rwa [smul_zero, h1, map_zero w, zero_add, Nat.cast_one, one_smul] at this
    have hlin : ∀ y, s y = s.linear y + s 0 := fun y => by
      have := s.map_vadd 0 y
      rwa [vadd_eq_add, add_zero, vadd_eq_add] at this
    have hw' : s.linear x = w x := by
      apply smul_right_injective (I → ℤ) hℓ'
      have e := hx x
      rw [hlin, h0, h1, map_smul, Nat.cast_one, one_smul, smul_add] at e
      exact add_right_cancel e
    rw [hlin, hw', h0]

/-- Rank one: the alcove meets every orbit of the dot action of the affine Weyl group at most
once. -/
theorem eq_of_dotAction_eq_rank_one (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) (ℓ : ℕ)
    {x y : Fin 1 → ℤ} (hx : x ∈ C.alcove ℓ) (hy : y ∈ C.alcove ℓ)
    {s : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)} (hs : s ∈ C.affineWeylGroup ℓ)
    (h : C.dotAction s x = y) : x = y := by
  rw [alcove_rank_one C hd] at hx hy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have h1 := affineWeylGroup_rank_one C hd ℓ s hs (x + C.rho)
  have h2 : s (x + C.rho) 0 = y 0 + 1 := by
    rw [← h]
    simp [dotAction, rho]
  have h3 : (x + C.rho) 0 = x 0 + 1 := by simp [rho]
  rw [h2, h3] at h1
  funext i
  fin_cases i
  show x 0 = y 0
  rcases h1 with ⟨a, ha⟩ | ⟨a, ha⟩
  · have ha0 : a = 0 := by nlinarith
    rw [ha0] at ha
    omega
  · exfalso
    have h4 : 0 < a := by nlinarith
    nlinarith

/-- Rank one: every weight `x` with `x + ρ` on no wall, that is, with `ℓ` not dividing
`⟨x + ρ, α^∨⟩`, is carried into the alcove by the dot action of an element of the affine Weyl
group. -/
theorem exists_dotAction_mem_alcove_rank_one (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1) {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) (x : Fin 1 → ℤ) (h : ¬ (ℓ : ℤ) ∣ x 0 + 1) :
    ∃ s ∈ C.affineWeylGroup ℓ, C.dotAction s x ∈ C.alcove ℓ := by
  rw [alcove_rank_one C hd]
  obtain rfl := eq_typeA_one C hd
  have hℓ' : (0 : ℤ) < 2 * ℓ := by positivity
  have hr0 := Int.emod_nonneg (x 0 + 1) hℓ'.ne'
  have hr1 := Int.emod_lt_of_pos (x 0 + 1) hℓ'
  have hqr := Int.mul_ediv_add_emod (x 0 + 1) (2 * ℓ)
  set q := (x 0 + 1) / (2 * (ℓ : ℤ)) with hq
  set r := (x 0 + 1) % (2 * (ℓ : ℤ)) with hr
  have hrne : r ≠ 0 ∧ r ≠ ℓ := by
    constructor
    · intro h0
      exact h ⟨2 * q, by rw [h0] at hqr; linear_combination -hqr⟩
    · intro h0
      exact h ⟨2 * q + 1, by rw [h0] at hqr; linear_combination -hqr⟩
  have hw : ∀ k : ℤ, (typeA 1).toWeight ![k] 0 = 2 * k := by
    intro k
    simp [toWeight, simpleRoot, typeA, ofSymm, CartanMatrix.A]
    ring
  by_cases hlt : r < ℓ
  · refine ⟨_, constVAdd_mem_affineWeylGroup (typeA 1) ℓ ![-q], ?_⟩
    have h1 : (typeA 1).dotAction
        (AffineEquiv.constVAdd ℤ (Fin 1 → ℤ) ((ℓ : ℤ) • (typeA 1).toWeight ![-q])) x 0 =
        r - 1 := by
      simp only [dotAction, AffineEquiv.constVAdd_apply, vadd_eq_add, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, rho]
      linear_combination -hqr
    rw [Set.mem_ofPred_eq, h1]
    omega
  · refine ⟨_, mul_mem (constVAdd_mem_affineWeylGroup (typeA 1) ℓ ![q + 1])
      (toAffineEquiv_mem_affineWeylGroup (typeA 1) ℓ
        ((typeA 1).weightReflection_mem_weylGroup 0)), ?_⟩
    have h1 : (typeA 1).dotAction
        ((AffineEquiv.constVAdd ℤ (Fin 1 → ℤ) ((ℓ : ℤ) • (typeA 1).toWeight ![q + 1]) *
          ((typeA 1).weightReflection 0).toAffineEquiv : (Fin 1 → ℤ) ≃ᵃ[ℤ] (Fin 1 → ℤ)) :
          (Fin 1 → ℤ) → (Fin 1 → ℤ)) x 0 = 2 * ℓ - r - 1 := by
      have h2 : (typeA 1).simpleRoot 0 0 = 2 := by decide
      simp only [dotAction, AffineEquiv.mul_def, AffineEquiv.trans_apply,
        LinearEquiv.coe_toAffineEquiv, weightReflection_apply, simpleReflection,
        AffineEquiv.constVAdd_apply, vadd_eq_add, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hw, rho, h2]
      linear_combination hqr
    rw [Set.mem_ofPred_eq, h1]
    omega

end Affine

section Dot

variable {I : Type*} (C : CartanDatum I)

/-- The identity acts trivially by the dot action. -/
theorem dotAction_id (x : I → ℤ) : C.dotAction id x = x := by
  simp [dotAction]

/-- The dot action is an action: a composite acts by the composite of the dot actions. -/
theorem dotAction_comp (w w' : (I → ℤ) → (I → ℤ)) (x : I → ℤ) :
    C.dotAction (w ∘ w') x = C.dotAction w (C.dotAction w' x) := by
  simp [dotAction]

/-- The dot action of a simple reflection: `s_i · x = s_i x - α_i`. -/
theorem dotAction_simpleReflection (i : I) (x : I → ℤ) :
    C.dotAction (C.simpleReflection i) x = C.simpleReflection i x - C.simpleRoot i := by
  funext j
  simp only [dotAction, simpleReflection, rho, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The dot action of the simple reflection `s_i` fixes exactly the weights of the wall
`⟨x + ρ, α_i^∨⟩ = 0`. -/
theorem dotAction_simpleReflection_eq_self_iff (i : I) (x : I → ℤ) :
    C.dotAction (C.simpleReflection i) x = x ↔ x i = -1 := by
  rw [dotAction_simpleReflection]
  constructor
  · intro h
    have h1 := congrFun h i
    simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      C.cartan_diag] at h1
    linarith
  · intro h
    funext j
    simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h]
    ring

/-- The opposite of the Weyl vector is fixed by the dot action of every additive map, in
particular of every element of the Weyl group. -/
theorem dotAction_neg_rho (w : (I → ℤ) →+ (I → ℤ)) : C.dotAction w (-C.rho) = -C.rho := by
  simp [dotAction]

/-- The dot action of a translation is the same translation. -/
theorem dotAction_translation (v x : I → ℤ) : C.dotAction (fun y => y + v) x = x + v := by
  simp only [dotAction]
  abel

/-- Rank one: the dot action of the simple reflection sends the zero weight to the opposite of
the simple root, which is minus twice the fundamental weight. -/
theorem dotAction_typeA1 :
    (typeA 1).dotAction ((typeA 1).simpleReflection 0) ![0] = ![-2] := by
  decide

/-- Rank one: the dot action of the simple reflection sends the weight `j θ` to `-(j + 1) θ`,
where `θ` is the highest root. -/
theorem dotAction_simpleReflection_typeA1 (x : Fin 1 → ℤ) :
    (typeA 1).dotAction ((typeA 1).simpleReflection 0) x =
      -(x + (typeA 1).toWeight (typeA 1).highestRoot) := by
  have hθ : (typeA 1).toWeight (typeA 1).highestRoot = ![2] := by
    rw [typeA1_highestRoot]
    decide
  rw [hθ, dotAction_simpleReflection]
  funext i
  fin_cases i
  have h2 : (typeA 1).cartan 0 0 = 2 := (typeA 1).cartan_diag 0
  simp only [simpleReflection, simpleRoot, Fin.zero_eta, Fin.isValue, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, h2, Pi.neg_apply, Pi.add_apply, Matrix.cons_val_zero]
  ring

/-- Rank one: the weight `-(j + 1) θ`, linked to the dominant weight `j θ` by the dot action of
the simple reflection, is not dominant. -/
theorem not_isDominant_dotAction_typeA1 {x : Fin 1 → ℤ} (hx : (typeA 1).IsDominant x) :
    ¬ (typeA 1).IsDominant ((typeA 1).dotAction ((typeA 1).simpleReflection 0) x) := by
  intro h
  have h0 := h 0
  have hx0 := hx 0
  have h2 : (typeA 1).cartan 0 0 = 2 := (typeA 1).cartan_diag 0
  rw [dotAction_simpleReflection] at h0
  simp only [simpleReflection, simpleRoot, Fin.isValue, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, h2] at h0
  linarith

end Dot

end AlcoveSanity

end CartanDatum

end QuantumGroup
