import Canon.RepresentationTheory.Lie.ParabolicWeights
import Canon.Lemmas.Lie.Sl2Roots
import Canon.Lemmas.Lie.Sp4Roots
import Canon.Lemmas.Lie.StandardParabolic
import Mathlib.Algebra.Lie.Solvable
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for regular weights

General facts about the regular weights of a root pairing (no reflection fixes them; they are
permuted by the reflections and by nonzero scalars), the form of the definition for the roots of
a Cartan subalgebra of a semisimple Lie algebra, and the root system `A₂` over `ℚ`, where the sum
`α + β` of the simple roots is regular and `α + 2β` is not.

Derived subalgebras: `[p, p]` is the least subalgebra holding the brackets of `p`, it is the
first term of the derived series, and for the upper triangular `2 × 2` matrices it is the
strictly upper triangular ones.

Standard parabolic subalgebras: they hold the Cartan subalgebra, the positive root spaces and the
root spaces of `-α` for `α ∈ Θ`, and grow with `Θ`; in `sl₂` with its diagonal matrices, for
every base, the one of the empty set is the upper or the lower triangular matrices, with derived
subalgebra the multiples of `e` or of `f`, and the one of a positive root is `sl₂`.  For a set `Θ`
of simple roots, in every rank, `p_Θ` is the span of the Cartan subalgebra, the root spaces of the
positive roots and the root spaces of `-β` for the roots `β` that are sums of elements of `Θ`; it
meets the root space of `-β` in zero for the other positive roots `β`, so that `Θ ↦ p_Θ` is
injective and monotone in both directions, with `p_Θ` everything only for the set of all simple
roots.  In `sp₄`, of rank two, with `Θ = {α_0}` the short simple root: `p_Θ` holds `f_0` but
neither `f_1` nor the root vector `[f_0, f_1]` of `-(α_0 + α_1)`, and it is the subalgebra of the
matrices with lower left block zero; for both simple roots it is `sp₄`.

Dominant weights: `P⁺⁺(Σ_Θ)` is a submonoid that shrinks as `Θ` grows and is all weights for
`Θ = ∅`; it holds a root `α ∈ Θ` but not `-α`, and in `A₂` it is the set of the weights `m α + n β`
with `2m - n ≥ 0` for `Θ = {α}`, and with `2m - n ≥ 0` and `2n - m ≥ 0` for `Θ = {α, β}`.
-/

namespace RootPairing.ParabolicWeightsSanity

open LieAlgebra.IsKilling in
/-- For the roots of a Cartan subalgebra `H` of a semisimple Lie algebra the definition reads as
in the source: `λ ∈ H*` is regular when `λ(αˇ) ≠ 0` for every root `α`. -/
theorem isRegularWeight_rootSystem_iff {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L] (H : LieSubalgebra K L)
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L] (l : Module.Dual K H) :
    (rootSystem H).IsRegularWeight l ↔ ∀ α : H.root, l (LieAlgebra.IsKilling.coroot (α : LieModule.Weight K H L)) ≠ 0 :=
  Iff.rfl

section General

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The weight `0` is not regular as soon as there is a root. -/
theorem not_isRegularWeight_zero [Nonempty ι] : ¬ P.IsRegularWeight 0 := fun h =>
  h (Classical.arbitrary ι) (by rw [map_zero, LinearMap.zero_apply])

/-- Without roots (a torus) every weight is regular. -/
theorem isRegularWeight_of_isEmpty [IsEmpty ι] (l : M) : P.IsRegularWeight l :=
  fun i => isEmptyElim i

/-- The reflections permute the regular weights: `s_i λ` is regular iff `λ` is. -/
theorem isRegularWeight_reflection_iff (i : ι) (l : M) :
    P.IsRegularWeight (P.reflection i l) ↔ P.IsRegularWeight l := by
  have key : ∀ l : M, P.IsRegularWeight l → P.IsRegularWeight (P.reflection i l) := fun l h j => by
    have e : P.toLinearMap (P.reflection i l) (P.coroot j) =
        P.toLinearMap l (P.coroot (P.reflectionPerm i j)) := P.coroot'_reflection l
    rw [e]
    exact h _
  exact ⟨fun h => by simpa using key _ h, key l⟩

/-- A regular weight stays regular under a nonzero scalar, and only then. -/
theorem isRegularWeight_smul_iff [NoZeroDivisors R] [Nonempty ι] (c : R) (l : M) :
    P.IsRegularWeight (c • l) ↔ c ≠ 0 ∧ P.IsRegularWeight l := by
  simp only [IsRegularWeight, map_smul, LinearMap.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
    not_or]
  exact ⟨fun h => ⟨(h (Classical.arbitrary ι)).1, fun i => (h i).2⟩, fun h i => ⟨h.1, h.2 i⟩⟩

/-- A weight is regular exactly when no reflection fixes it (the roots being torsion-free):
the regular weights are those off all the root hyperplanes. -/
theorem isRegularWeight_iff_reflection_ne [IsDomain R] [Module.IsTorsionFree R M]
    [NeZero (2 : R)] (l : M) :
    P.IsRegularWeight l ↔ ∀ i, P.reflection i l ≠ l := by
  refine forall_congr' fun i => not_congr ?_
  rw [P.reflection_apply, sub_eq_self, smul_eq_zero, or_iff_left (P.ne_zero i)]
  rfl

end General

section A2

/-- The dot product on `ℚ²`. -/
def dot : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)

theorem dot_apply (x y : ℚ × ℚ) : dot x y = x.1 * y.1 + x.2 * y.2 := rfl

theorem isPerfPair_dot : dot.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_bijective _ ⟨fun x y h => ?_, fun f => ?_⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [dot_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(f (1, 0), f (0, 1)), LinearMap.ext fun y => ?_⟩
    have hy : y = y.1 • ((1 : ℚ), (0 : ℚ)) + y.2 • ((0 : ℚ), (1 : ℚ)) := by
      ext <;> simp
    conv_rhs => rw [hy, map_add, map_smul, map_smul]
    rw [dot_apply, smul_eq_mul, smul_eq_mul]; ring

/-- The roots of `A₂`: `α, β, α + β, -α, -β, -(α + β)` with `α = (1, 0)`, `β = (0, 1)`. -/
def a2Root : Fin 6 → ℚ × ℚ := ![(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]

/-- The coroots of `A₂`, in the coordinates dual to those of the roots. -/
def a2Coroot : Fin 6 → ℚ × ℚ := ![(2, -1), (-1, 2), (1, 1), (-2, 1), (1, -2), (-1, -1)]

/-- The reflection `s_i` on the indices of the roots. -/
def a2Refl : Fin 6 → Fin 6 → Fin 6 :=
  ![![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2],
    ![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2]]

theorem a2Refl_involutive (i : Fin 6) : Function.Involutive (a2Refl i) := by
  have h : ∀ i j : Fin 6, a2Refl i (a2Refl i j) = j := by decide
  exact h i

theorem a2Root_injective : Function.Injective a2Root := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [a2Root, Prod.ext_iff] <;> norm_num at h

theorem a2Coroot_injective : Function.Injective a2Coroot := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [a2Coroot, Prod.ext_iff] <;> norm_num at h

/-- The root system of type `A₂` over `ℚ`. -/
def a2 : RootPairing (Fin 6) ℚ (ℚ × ℚ) (ℚ × ℚ) where
  toLinearMap := dot
  isPerfPair_toLinearMap := isPerfPair_dot
  root := ⟨a2Root, a2Root_injective⟩
  coroot := ⟨a2Coroot, a2Coroot_injective⟩
  root_coroot_two i := by
    fin_cases i <;> simp [dot_apply, a2Root, a2Coroot] <;> norm_num
  reflectionPerm i := (a2Refl_involutive i).toPerm
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;>
      simp [dot_apply, a2Root, a2Coroot, a2Refl, Prod.ext_iff] <;> norm_num
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;>
      simp [dot_apply, a2Root, a2Coroot, a2Refl, Prod.ext_iff] <;> norm_num

/-- The pairings of a weight `(x, y)` of `A₂` with the six coroots. -/
theorem a2_pairing_coroot (l : ℚ × ℚ) (i : Fin 6) :
    a2.toLinearMap l (a2.coroot i) =
      ![2 * l.1 - l.2, 2 * l.2 - l.1, l.1 + l.2, l.2 - 2 * l.1, l.1 - 2 * l.2, -l.1 - l.2] i := by
  change l.1 * (a2Coroot i).1 + l.2 * (a2Coroot i).2 = _
  fin_cases i <;> simp [a2Coroot] <;> ring

/-- In `A₂` a weight `(x, y)` is regular exactly when it lies on none of the three root
hyperplanes `2x = y`, `2y = x`, `x + y = 0`. -/
theorem isRegularWeight_a2_iff (l : ℚ × ℚ) :
    a2.IsRegularWeight l ↔ 2 * l.1 ≠ l.2 ∧ 2 * l.2 ≠ l.1 ∧ l.1 + l.2 ≠ 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [a2_pairing_coroot] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    exact ⟨fun e => h0 (by linarith), fun e => h1 (by linarith), h2⟩
  · rintro ⟨h0, h1, h2⟩ i
    rw [a2_pairing_coroot]
    fin_cases i <;> simp <;> intro e
    · exact h0 (by linarith)
    · exact h1 (by linarith)
    · exact h2 (by linarith)
    · exact h0 (by linarith)
    · exact h1 (by linarith)
    · exact h2 (by linarith)

/-- The sum `ρ = α + β` of the simple roots of `A₂` (half the sum of the positive roots) is a
regular weight: its pairings with the coroots are `±1, ±1, ±2`. -/
theorem isRegularWeight_a2_rho : a2.IsRegularWeight (1, 1) :=
  (isRegularWeight_a2_iff _).2 (by norm_num)

/-- The weight `α + 2β` of `A₂` is not regular, though it is not zero: it pairs to `0` with the
coroot of `α` (and to `3` with that of `β`). -/
theorem not_isRegularWeight_a2 :
    ¬ a2.IsRegularWeight (1, 2) ∧ a2.toLinearMap (1, 2) (a2.coroot 1) = 3 :=
  ⟨fun h => ((isRegularWeight_a2_iff _).1 h).1 (by norm_num), by
    rw [a2_pairing_coroot]; norm_num⟩

/-- Every root of `A₂` is a regular weight (no two roots of `A₂` are orthogonal). -/
theorem isRegularWeight_a2_root (i : Fin 6) : a2.IsRegularWeight (a2.root i) := by
  rw [isRegularWeight_a2_iff]
  change 2 * (a2Root i).1 ≠ (a2Root i).2 ∧ 2 * (a2Root i).2 ≠ (a2Root i).1 ∧
    (a2Root i).1 + (a2Root i).2 ≠ 0
  fin_cases i <;> simp [a2Root]

end A2

/-! ### The monoid `P⁺⁺(Σ_Θ)` of the weights that are dominant and integral along `Θ` -/

section DominantWeights

open LieAlgebra.IsKilling in
/-- For the roots of a Cartan subalgebra `H` of a semisimple Lie algebra the definition reads as
in the source: `ν ∈ H*` lies in `P⁺⁺(Σ_Θ)` when `ν(αˇ)` is a natural number for every `α` in
`Θ`. -/
theorem mem_dominantWeights_rootSystem_iff {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L] (H : LieSubalgebra K L)
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L] (Θ : Set H.root)
    (ν : Module.Dual K H) :
    ν ∈ (rootSystem H).dominantWeights Θ ↔
      ∀ α ∈ Θ, ∃ n : ℕ, ν (LieAlgebra.IsKilling.coroot (α : LieModule.Weight K H L)) = n :=
  Iff.rfl

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- `P⁺⁺(Σ_Θ)` is a part of `P(Σ_Θ)`: its elements take integer values on the coroots of
`Θ`. -/
theorem dominantWeights_subset_integralWeights (Θ : Set ι) :
    (P.dominantWeights Θ : Set M) ⊆ P.integralWeights Θ := by
  intro l hl i hi
  obtain ⟨n, hn⟩ := hl i hi
  exact ⟨n, by rw [hn, Int.cast_natCast]⟩

/-- Over an ordered field, `P⁺⁺(Σ_Θ)` consists of the elements of `P(Σ_Θ)` whose values on the
coroots of `Θ` are not negative. -/
theorem mem_dominantWeights_iff_integral_nonneg {ι F M N : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (P : RootPairing ι F M N) (Θ : Set ι) (l : M) :
    l ∈ P.dominantWeights Θ ↔
      l ∈ P.integralWeights Θ ∧ ∀ i ∈ Θ, 0 ≤ P.toLinearMap l (P.coroot i) := by
  constructor
  · intro hl
    refine ⟨dominantWeights_subset_integralWeights P Θ hl, fun i hi => ?_⟩
    obtain ⟨n, hn⟩ := hl i hi
    rw [hn]
    exact Nat.cast_nonneg n
  · rintro ⟨hl, h0⟩ i hi
    obtain ⟨m, hm⟩ := hl i hi
    have h := h0 i hi
    rw [hm, Int.cast_nonneg_iff] at h
    refine ⟨m.toNat, ?_⟩
    rw [hm, ← Int.cast_natCast, Int.toNat_of_nonneg h]

/-- For `Θ = ∅` there is no condition: every weight lies in `P⁺⁺(Σ_∅)`. -/
theorem dominantWeights_empty : P.dominantWeights ∅ = ⊤ :=
  top_unique fun _ _ i hi => absurd hi (Set.notMem_empty i)

/-- A larger `Θ` imposes more conditions. -/
theorem dominantWeights_anti {Θ Θ' : Set ι} (h : Θ ⊆ Θ') :
    P.dominantWeights Θ' ≤ P.dominantWeights Θ :=
  fun _ hl i hi => hl i (h hi)

/-- The conditions for the elements of `Θ` are independent of each other. -/
theorem dominantWeights_union (Θ Θ' : Set ι) :
    P.dominantWeights (Θ ∪ Θ') = P.dominantWeights Θ ⊓ P.dominantWeights Θ' :=
  le_antisymm
    (le_inf (dominantWeights_anti P Set.subset_union_left)
      (dominantWeights_anti P Set.subset_union_right))
    fun _ hl i hi => hi.elim (hl.1 i) (hl.2 i)

/-- Only the values on the coroots of `Θ` matter: a weight that vanishes on them may be added
freely. -/
theorem add_mem_dominantWeights_iff {Θ : Set ι} {l m : M}
    (hm : ∀ i ∈ Θ, P.toLinearMap m (P.coroot i) = 0) :
    l + m ∈ P.dominantWeights Θ ↔ l ∈ P.dominantWeights Θ := by
  have key : ∀ i ∈ Θ, P.toLinearMap (l + m) (P.coroot i) = P.toLinearMap l (P.coroot i) :=
    fun i hi => by rw [map_add, LinearMap.add_apply, hm i hi, add_zero]
  exact ⟨fun h i hi => by rw [← key i hi]; exact h i hi,
    fun h i hi => by rw [key i hi]; exact h i hi⟩

/-- A root `α` lies in `P⁺⁺` of `{α}`, since `αˇ(α) = 2`. -/
theorem root_mem_dominantWeights_singleton (i : ι) : P.root i ∈ P.dominantWeights {i} := by
  intro j hj
  rw [Set.mem_singleton_iff] at hj
  subst hj
  exact ⟨2, by rw [P.root_coroot_two, Nat.cast_ofNat]⟩

/-- In characteristic zero the opposite `-α` of a root does not lie in `P⁺⁺` of `{α}`, although
it lies in `P` of `{α}`: its value `-2` on `αˇ` is a negative integer. So `P⁺⁺(Σ_Θ)` is not a
group, and it is smaller than `P(Σ_Θ)`. -/
theorem neg_root_notMem_dominantWeights_singleton [CharZero R] (i : ι) :
    -P.root i ∉ P.dominantWeights {i} ∧ -P.root i ∈ P.integralWeights {i} := by
  refine ⟨fun h => ?_, (P.integralWeights {i}).neg_mem
    (dominantWeights_subset_integralWeights P {i} (root_mem_dominantWeights_singleton P i))⟩
  obtain ⟨n, hn⟩ := h i rfl
  rw [map_neg, LinearMap.neg_apply, P.root_coroot_two] at hn
  have h2 : ((n + 2 : ℕ) : R) = 0 := by
    rw [Nat.cast_add, ← hn, Nat.cast_ofNat, neg_add_cancel]
  exact absurd (Nat.cast_eq_zero.mp h2) (by omega)

/-- In characteristic zero a weight and its opposite both lie in `P⁺⁺(Σ_Θ)` only when the weight
vanishes on the coroots of `Θ`. -/
theorem mem_and_neg_mem_dominantWeights_iff [CharZero R] (Θ : Set ι) (l : M) :
    l ∈ P.dominantWeights Θ ∧ -l ∈ P.dominantWeights Θ ↔
      ∀ i ∈ Θ, P.toLinearMap l (P.coroot i) = 0 := by
  constructor
  · rintro ⟨h, h'⟩ i hi
    obtain ⟨n, hn⟩ := h i hi
    obtain ⟨n', hn'⟩ := h' i hi
    rw [map_neg, LinearMap.neg_apply, hn] at hn'
    have h0 : ((n + n' : ℕ) : R) = 0 := by
      rw [Nat.cast_add, ← hn', add_neg_cancel]
    have hn0 : n = 0 := by
      have := Nat.cast_eq_zero.mp h0
      omega
    rw [hn, hn0, Nat.cast_zero]
  · intro h
    exact ⟨fun i hi => ⟨0, by rw [h i hi, Nat.cast_zero]⟩,
      fun i hi => ⟨0, by rw [map_neg, LinearMap.neg_apply, h i hi, neg_zero, Nat.cast_zero]⟩⟩

/-! In the root system `A₂` the simple roots are `α` and `β`, with the indices `0` and `1`. -/

/-- In `A₂` with `Θ = {α}`, the weight `x α + y β` lies in `P⁺⁺(Σ_Θ)` exactly when its value
`2x - y` on `αˇ` is a natural number. -/
theorem mem_dominantWeights_a2_alpha_iff (l : ℚ × ℚ) :
    l ∈ a2.dominantWeights {0} ↔ ∃ n : ℕ, 2 * l.1 - l.2 = n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 0 rfl
    rw [a2_pairing_coroot] at hn
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩ i hi
    rw [Set.mem_singleton_iff] at hi
    subst hi
    rw [a2_pairing_coroot]
    exact ⟨n, hn⟩

/-- In `A₂` with `Θ = Π = {α, β}`, the monoid `P⁺⁺(Σ_Θ)` consists of the dominant integral
weights: the combinations `m ω₁ + n ω₂`, with natural numbers `m` and `n`, of the fundamental
weights `ω₁ = (2α + β) / 3` and `ω₂ = (α + 2β) / 3`. -/
theorem mem_dominantWeights_a2_simple_iff (l : ℚ × ℚ) :
    l ∈ a2.dominantWeights {0, 1} ↔
      ∃ m n : ℕ, l = (m : ℚ) • ((2 / 3, 1 / 3) : ℚ × ℚ) + (n : ℚ) • ((1 / 3, 2 / 3) : ℚ × ℚ) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h 0 (Set.mem_insert _ _)
    obtain ⟨n, hn⟩ := h 1 (Set.mem_insert_of_mem _ rfl)
    rw [a2_pairing_coroot] at hm hn
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm hn
    refine ⟨m, n, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith
  · rintro ⟨m, n, rfl⟩ i hi
    rw [a2_pairing_coroot]
    rcases hi with rfl | hi
    · refine ⟨m, ?_⟩
      simp only [Matrix.cons_val_zero, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul]
      ring
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      refine ⟨n, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Prod.fst_add, Prod.smul_fst,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring

/-- In `A₂` with `Θ = {α}`: the weight `α / 2` lies in `P⁺⁺(Σ_Θ)`, its value on `αˇ` being `1`,
although its value `-1/2` on `βˇ` is not an integer; so do all the multiples `t ω₂`, which
vanish on `αˇ`. The simple root `β` does not lie in it, its value on `αˇ` being `-1`, nor does
`α / 4`, with the value `1/2`. -/
theorem dominantWeights_a2_alpha_examples :
    ((1 / 2, 0) : ℚ × ℚ) ∈ a2.dominantWeights {0} ∧
      a2.toLinearMap ((1 / 2, 0) : ℚ × ℚ) (a2.coroot 1) = -1 / 2 ∧
      (∀ t : ℚ, t • ((1 / 3, 2 / 3) : ℚ × ℚ) ∈ a2.dominantWeights {0}) ∧
      ((0, 1) : ℚ × ℚ) ∉ a2.dominantWeights {0} ∧
      ((1 / 4, 0) : ℚ × ℚ) ∉ a2.dominantWeights {0} := by
  refine ⟨(mem_dominantWeights_a2_alpha_iff _).2 ⟨1, by norm_num⟩, ?_, fun t =>
    (mem_dominantWeights_a2_alpha_iff _).2 ⟨0, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [a2_pairing_coroot]
    norm_num
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Nat.cast_zero]
    ring
  · obtain ⟨n, hn⟩ := (mem_dominantWeights_a2_alpha_iff _).1 h
    have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    rw [← hn] at h0
    norm_num at h0
  · obtain ⟨n, hn⟩ := (mem_dominantWeights_a2_alpha_iff _).1 h
    have h2 : ((2 * n : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by
      rw [Nat.cast_mul, ← hn]
      norm_num
    have h3 : 2 * n = 1 := Nat.cast_injective h2
    omega

/-- In `A₂` with `Θ = Π`: the sum `ρ = α + β` of the fundamental weights lies in
`P⁺⁺(Σ_Θ)`; the weight `-β` lies in `P⁺⁺` of `{α}` but not in `P⁺⁺(Σ_Π)`, its value on `βˇ`
being `-2`. -/
theorem dominantWeights_a2_simple_examples :
    ((1, 1) : ℚ × ℚ) ∈ a2.dominantWeights {0, 1} ∧
      ((0, -1) : ℚ × ℚ) ∈ a2.dominantWeights {0} ∧
      ((0, -1) : ℚ × ℚ) ∉ a2.dominantWeights {0, 1} := by
  refine ⟨(mem_dominantWeights_a2_simple_iff _).2 ⟨1, 1, ?_⟩,
    (mem_dominantWeights_a2_alpha_iff _).2 ⟨1, by norm_num⟩, fun h => ?_⟩
  · ext <;> simp <;> norm_num
  · obtain ⟨n, hn⟩ := h 1 (Set.mem_insert_of_mem _ rfl)
    rw [a2_pairing_coroot] at hn
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hn
    have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    rw [← hn] at h0
    norm_num at h0

end DominantWeights

end RootPairing.ParabolicWeightsSanity

namespace LieSubalgebra.DerivedSanity

section General

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The bracket of two elements of `p` lies in the derived subalgebra `[p, p]`. -/
theorem lie_mem_derived (p : LieSubalgebra R L) {x y : L} (hx : x ∈ p) (hy : y ∈ p) :
    ⁅x, y⁆ ∈ p.derived :=
  LieSubalgebra.subset_lieSpan ⟨x, hx, y, hy, rfl⟩

/-- The derived subalgebra lies in `p`. -/
theorem derived_le (p : LieSubalgebra R L) : p.derived ≤ p :=
  LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact p.lie_mem hx hy)

/-- The derived subalgebra is the least Lie subalgebra that holds all brackets of elements of
`p`. -/
theorem derived_le_iff (p q : LieSubalgebra R L) :
    p.derived ≤ q ↔ ∀ x ∈ p, ∀ y ∈ p, ⁅x, y⁆ ∈ q := by
  rw [LieSubalgebra.derived, LieSubalgebra.lieSpan_le]
  exact ⟨fun h x hx y hy => h ⟨x, hx, y, hy, rfl⟩,
    by rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy⟩

/-- A larger subalgebra has a larger derived subalgebra. -/
theorem derived_mono {p q : LieSubalgebra R L} (h : p ≤ q) : p.derived ≤ q.derived :=
  (derived_le_iff p _).2 fun _ hx _ hy => lie_mem_derived q (h hx) (h hy)

/-- As a submodule, `[p, p]` is the linear span of the brackets `[x, y]` with `x, y ∈ p`: the span
is closed under the bracket already. -/
theorem derived_toSubmodule (p : LieSubalgebra R L) :
    p.derived.toSubmodule = Submodule.span R {z | ∃ x ∈ p, ∃ y ∈ p, ⁅x, y⁆ = z} := by
  have hS : Submodule.span R {z | ∃ x ∈ p, ∃ y ∈ p, ⁅x, y⁆ = z} ≤ p.toSubmodule :=
    Submodule.span_le.2 (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact p.lie_mem hx hy)
  refine le_antisymm ?_ LieSubalgebra.submodule_span_le_lieSpan
  let q : LieSubalgebra R L :=
    { Submodule.span R {z | ∃ x ∈ p, ∃ y ∈ p, ⁅x, y⁆ = z} with
      lie_mem' := fun {u v} hu hv => Submodule.subset_span ⟨u, hS hu, v, hS hv, rfl⟩ }
  exact (LieSubalgebra.lieSpan_le (K := q)).2 Submodule.subset_span

/-- `[p, p]` is the image in `L` of the derived ideal `[p, p]` of the Lie algebra `p` itself, the
first term of Mathlib's derived series of `p`. -/
theorem derived_toSubmodule_eq_map_derivedSeries (p : LieSubalgebra R L) :
    p.derived.toSubmodule =
      (LieAlgebra.derivedSeries R p 1).toSubmodule.map p.toSubmodule.subtype := by
  have h1 : (LieAlgebra.derivedSeries R p 1).toSubmodule =
      Submodule.span R {z : p | ∃ x : p, ∃ y : p, ⁅x, y⁆ = z} := by
    rw [show LieAlgebra.derivedSeries R p 1 = ⁅(⊤ : LieIdeal R p), (⊤ : LieIdeal R p)⁆ from rfl,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    congr 1
    ext z
    simp
  rw [derived_toSubmodule, h1, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨⁅(⟨x, hx⟩ : p), (⟨y, hy⟩ : p)⁆, ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨x, x.2, y, y.2, rfl⟩

/-- The derived subalgebra vanishes exactly for commutative `p`. -/
theorem derived_eq_bot_iff (p : LieSubalgebra R L) :
    p.derived = ⊥ ↔ ∀ x ∈ p, ∀ y ∈ p, ⁅x, y⁆ = 0 := by
  rw [← le_bot_iff, derived_le_iff]
  exact forall₄_congr fun _ _ _ _ => LieSubalgebra.mem_bot _

end General

section Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of upper triangular `2 × 2` rational matrices, a Borel subalgebra of
`gl₂(ℚ)`. -/
def upper : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {x | x 1 0 = 0}
  add_mem' {x y} hx hy := by
    have hx' : x 1 0 = 0 := hx
    have hy' : y 1 0 = 0 := hy
    show (x + y) 1 0 = 0
    simp [hx', hy']
  zero_mem' := rfl
  smul_mem' c x hx := by
    have hx' : x 1 0 = 0 := hx
    show (c • x) 1 0 = 0
    simp [hx']
  lie_mem' {x y} hx hy := by
    have hx' : x 1 0 = 0 := hx
    have hy' : y 1 0 = 0 := hy
    show ⁅x, y⁆ 1 0 = 0
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx', hy']

/-- The strictly upper triangular `2 × 2` rational matrices. -/
def strictUpper : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {x | x 1 0 = 0 ∧ x 0 0 = 0 ∧ x 1 1 = 0}
  add_mem' {x y} hx hy := by
    obtain ⟨h1, h2, h3⟩ : x 1 0 = 0 ∧ x 0 0 = 0 ∧ x 1 1 = 0 := hx
    obtain ⟨k1, k2, k3⟩ : y 1 0 = 0 ∧ y 0 0 = 0 ∧ y 1 1 = 0 := hy
    show (x + y) 1 0 = 0 ∧ (x + y) 0 0 = 0 ∧ (x + y) 1 1 = 0
    simp [h1, h2, h3, k1, k2, k3]
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c x hx := by
    obtain ⟨h1, h2, h3⟩ : x 1 0 = 0 ∧ x 0 0 = 0 ∧ x 1 1 = 0 := hx
    show (c • x) 1 0 = 0 ∧ (c • x) 0 0 = 0 ∧ (c • x) 1 1 = 0
    simp [h1, h2, h3]
  lie_mem' {x y} hx hy := by
    obtain ⟨h1, h2, h3⟩ : x 1 0 = 0 ∧ x 0 0 = 0 ∧ x 1 1 = 0 := hx
    obtain ⟨k1, k2, k3⟩ : y 1 0 = 0 ∧ y 0 0 = 0 ∧ y 1 1 = 0 := hy
    show ⁅x, y⁆ 1 0 = 0 ∧ ⁅x, y⁆ 0 0 = 0 ∧ ⁅x, y⁆ 1 1 = 0
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, k1, k2, k3]

/-- Value: the derived subalgebra of the upper triangular matrices is the strictly upper
triangular ones, `[b, b] = n`. -/
theorem derived_upper : upper.derived = strictUpper := by
  apply le_antisymm
  · rw [derived_le_iff]
    intro x hx y hy
    have hx' : x 1 0 = 0 := hx
    have hy' : y 1 0 = 0 := hy
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx', hy', mul_comm]
  · intro z hz
    obtain ⟨h10, h00, h11⟩ : z 1 0 = 0 ∧ z 0 0 = 0 ∧ z 1 1 = 0 := hz
    have e : z = ⁅Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ), z⁆ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Ring.lie_def, Matrix.mul_apply, Matrix.single_apply, h10, h00, h11]
    rw [e]
    exact lie_mem_derived upper (show Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) 1 0 = 0 by
      simp) h10

/-- The derived subalgebra is proper here: the diagonal matrix `E₁₁` is upper triangular and not
in `[b, b]`. -/
theorem single_not_mem_derived_upper :
    Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) ∈ upper ∧
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) ∉ upper.derived := by
  refine ⟨show Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) 1 0 = 0 by simp, fun h => ?_⟩
  rw [derived_upper] at h
  obtain ⟨-, h00, -⟩ : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) 1 0 = 0 ∧
    Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) 0 0 = 0 ∧
    Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) 1 1 = 0 := h
  simp at h00

end Matrix

end LieSubalgebra.DerivedSanity

namespace LieAlgebra.IsKilling.StandardParabolicSanity

open LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The Cartan subalgebra lies in every standard parabolic subalgebra. -/
theorem cartan_le_standardParabolic (b : (rootSystem H).Base) (Θ : Set H.root) :
    H ≤ standardParabolic H b Θ :=
  fun _ hx => LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx))

/-- The root space of a positive root lies in every standard parabolic subalgebra. -/
theorem rootSpace_le_standardParabolic_of_isPos (b : (rootSystem H).Base) (Θ : Set H.root)
    (i : H.root) (hi : b.IsPos i) {x : L} (hx : x ∈ rootSpace H (i.1 : H → K)) :
    x ∈ standardParabolic H b Θ :=
  LieSubalgebra.subset_lieSpan (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, hx⟩)))

/-- The root space of `-α` lies in the standard parabolic subalgebra of `Θ` for `α ∈ Θ`. -/
theorem rootSpace_neg_le_standardParabolic (b : (rootSystem H).Base) (Θ : Set H.root)
    (i : H.root) (hi : i ∈ Θ) {x : L} (hx : x ∈ rootSpace H (-(i.1 : H → K))) :
    x ∈ standardParabolic H b Θ :=
  LieSubalgebra.subset_lieSpan (Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, hx⟩))

/-- A larger set `Θ` gives a larger standard parabolic subalgebra. -/
theorem standardParabolic_mono (b : (rootSystem H).Base) {Θ Θ' : Set H.root} (h : Θ ⊆ Θ') :
    standardParabolic H b Θ ≤ standardParabolic H b Θ' :=
  LieSubalgebra.lieSpan_mono
    (Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left h))

end LieAlgebra.IsKilling.StandardParabolicSanity

namespace LieAlgebra.IsKilling.StandardParabolicSanity

section Sl2

open LieModule LieAlgebra.Sl2Chevalley SpecialLinear

variable (K : Type*) [Field K] [CharZero K]

/-- The Lie algebra `sl₂` over a field of characteristic zero (over `ℂ`, say), with its diagonal
matrices as Cartan subalgebra: for `Θ = ∅` the standard parabolic subalgebra is a Borel
subalgebra, the upper triangular matrices or the lower triangular ones according to the base. -/
theorem standardParabolic_sl2_empty (b : (rootSystem (cartan K)).Base) :
    standardParabolic (cartan K) b ∅ = upper K ∨ standardParabolic (cartan K) b ∅ = lower K := by
  rcases forall_isPos_iff K b with hb | hb
  · left
    apply le_antisymm
    · refine LieSubalgebra.lieSpan_le.2 ?_
      rintro x ((hx | hx) | hx)
      · exact cartan_le_upper K hx
      · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
        exact strictUpper_le_upper K (rootSpace_subset_strictUpper K ((hb i).1 hi) hx)
      · obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 hx
        exact absurd hi (Set.notMem_empty i)
    · obtain ⟨p, hp⟩ := exists_root_apply_two K
      exact upper_le K (cartan_le_standardParabolic (cartan K) b ∅ (hCartan K).2)
        (rootSpace_le_standardParabolic_of_isPos (cartan K) b ∅ p ((hb p).2 hp)
          (e_mem_rootSpace_of_apply K hp))
  · right
    apply le_antisymm
    · refine LieSubalgebra.lieSpan_le.2 ?_
      rintro x ((hx | hx) | hx)
      · exact cartan_le_lower K hx
      · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
        exact strictLower_le_lower K (rootSpace_subset_strictLower K ((hb i).1 hi) hx)
      · obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 hx
        exact absurd hi (Set.notMem_empty i)
    · obtain ⟨p, hp⟩ := exists_root_apply_neg_two K
      exact lower_le K (cartan_le_standardParabolic (cartan K) b ∅ (hCartan K).2)
        (rootSpace_le_standardParabolic_of_isPos (cartan K) b ∅ p ((hb p).2 hp)
          (f_mem_rootSpace_of_apply K hp))

/-- In `sl₂` the standard parabolic subalgebra of the empty set is a proper subalgebra: it
misses `f`, or it misses `e`. -/
theorem standardParabolic_sl2_empty_ne_top (b : (rootSystem (cartan K)).Base) :
    standardParabolic (cartan K) b ∅ ≠ ⊤ := by
  intro htop
  rcases standardParabolic_sl2_empty K b with hb | hb
  · exact f_notMem_upper K (by rw [← hb, htop]; exact LieSubalgebra.mem_top _)
  · exact e_notMem_lower K (by rw [← hb, htop]; exact LieSubalgebra.mem_top _)

/-- In `sl₂` the standard parabolic subalgebra of a positive root `α` is everything: with the
Cartan subalgebra and the root space of `α` it holds the root space of `-α`. -/
theorem standardParabolic_sl2_singleton (b : (rootSystem (cartan K)).Base) (α : (cartan K).root)
    (hα : b.IsPos α) : standardParabolic (cartan K) b {α} = ⊤ := by
  rcases root_apply_hCartan K α with h2 | h2
  · exact eq_top_of_mem K
      (rootSpace_le_standardParabolic_of_isPos (cartan K) b {α} α hα
        (e_mem_rootSpace_of_apply K h2))
      (rootSpace_neg_le_standardParabolic (cartan K) b {α} α rfl
        (f_mem_rootSpace_neg_of_apply K h2))
  · exact eq_top_of_mem K
      (rootSpace_neg_le_standardParabolic (cartan K) b {α} α rfl
        (e_mem_rootSpace_neg_of_apply K h2))
      (rootSpace_le_standardParabolic_of_isPos (cartan K) b {α} α hα
        (f_mem_rootSpace_of_apply K h2))

/-- The derived subalgebra `q_∅ = [p_∅, p_∅]` of the Borel subalgebra of `sl₂` is its nilpotent
radical: the multiples of `e`, or the multiples of `f`. -/
theorem derived_standardParabolic_sl2_empty (b : (rootSystem (cartan K)).Base) :
    (standardParabolic (cartan K) b ∅).derived = strictUpper K ∨
      (standardParabolic (cartan K) b ∅).derived = strictLower K := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rcases standardParabolic_sl2_empty K b with hb | hb
  · left
    rw [hb]
    apply le_antisymm
    · exact (LieSubalgebra.DerivedSanity.derived_le_iff _ _).2 fun x hx y hy =>
        lie_mem_strictUpper K hx hy
    · refine strictUpper_le K ?_
      have he : ⁅(2 : K)⁻¹ • h K, e K⁆ = e K := by
        rw [smul_lie, lie_h_e, smul_smul, inv_mul_cancel₀ h2, one_smul]
      rw [← he]
      exact LieSubalgebra.DerivedSanity.lie_mem_derived _
        ((upper K).smul_mem _ (cartan_le_upper K (hCartan K).2))
        ((mem_upper_iff K _).2 (e_val K).2.2)
  · right
    rw [hb]
    apply le_antisymm
    · exact (LieSubalgebra.DerivedSanity.derived_le_iff _ _).2 fun x hx y hy =>
        lie_mem_strictLower K hx hy
    · refine strictLower_le K ?_
      have hf : ⁅(-(2 : K)⁻¹) • h K, f K⁆ = f K := by
        rw [smul_lie, lie_h_f, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h2,
          one_smul]
      rw [← hf]
      exact LieSubalgebra.DerivedSanity.lie_mem_derived _
        ((lower K).smul_mem _ (cartan_le_lower K (hCartan K).2))
        ((mem_lower_iff K _).2 (f_val K).2.1)

/-- The derived subalgebra of the largest parabolic subalgebra of `sl₂` is `sl₂` itself. -/
theorem derived_standardParabolic_sl2_singleton (b : (rootSystem (cartan K)).Base)
    (α : (cartan K).root) (hα : b.IsPos α) :
    (standardParabolic (cartan K) b {α}).derived = ⊤ := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [standardParabolic_sl2_singleton K b α hα]
  refine eq_top_of_mem K ?_ ?_
  · have he : ⁅(2 : K)⁻¹ • h K, e K⁆ = e K := by
      rw [smul_lie, lie_h_e, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [← he]
    exact LieSubalgebra.DerivedSanity.lie_mem_derived _ (LieSubalgebra.mem_top _)
      (LieSubalgebra.mem_top _)
  · have hf : ⁅(-(2 : K)⁻¹) • h K, f K⁆ = f K := by
      rw [smul_lie, lie_h_f, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h2,
        one_smul]
    rw [← hf]
    exact LieSubalgebra.DerivedSanity.lie_mem_derived _ (LieSubalgebra.mem_top _)
      (LieSubalgebra.mem_top _)

end Sl2

section SimpleRoots

open LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base) {Θ : Set H.root}

/-- When `Θ` is a set of simple roots, as in the source, the standard parabolic subalgebra `p_Θ`
is the span of the Cartan subalgebra, of the root spaces of the positive roots and of the root
spaces `g_{-β}` of the roots `β` that are sums of elements of `Θ`, in every rank. -/
theorem standardParabolic_toSubmodule_eq (hΘ : Θ ⊆ b.support) :
    (standardParabolic H b Θ).toSubmodule = H.toSubmodule ⊔
      (⨆ i : H.root, ⨆ (_ : b.IsPos i), (rootSpace H (i.1 : H → K)).toSubmodule) ⊔
      ⨆ i : H.root, ⨆ (_ : (rootSystem H).root i ∈
        AddSubmonoid.closure ((rootSystem H).root '' Θ)),
        (rootSpace H (-(i.1 : H → K))).toSubmodule :=
  standardParabolic_toSubmodule b hΘ

/-- For a set `Θ` of simple roots and a root `β` that is a sum of elements of `Θ`, the root
space of `-β` lies in `p_Θ`, although only the root spaces of `-α`, `α ∈ Θ`, are among the
generators. -/
theorem rootSpace_neg_le_standardParabolic_of_mem_closure (hΘ : Θ ⊆ b.support) {β : H.root}
    (hβ : (rootSystem H).root β ∈ AddSubmonoid.closure ((rootSystem H).root '' Θ)) {x : L}
    (hx : x ∈ rootSpace H (-(β.1 : H → K))) : x ∈ standardParabolic H b Θ :=
  mem_standardParabolic_of_mem_rootSpace_neg b hΘ hβ hx

/-- In particular, when the sum `β = α + α'` of two simple roots of `Θ` is a root, the root space
of `-β` lies in `p_Θ`. -/
theorem rootSpace_neg_add_le_standardParabolic (hΘ : Θ ⊆ b.support) {α α' β : H.root}
    (hα : α ∈ Θ) (hα' : α' ∈ Θ)
    (hβ : (rootSystem H).root β = (rootSystem H).root α + (rootSystem H).root α') {x : L}
    (hx : x ∈ rootSpace H (-(β.1 : H → K))) : x ∈ standardParabolic H b Θ :=
  mem_standardParabolic_of_mem_rootSpace_neg b hΘ
    (hβ ▸ add_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hα))
      (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hα'))) hx

/-- For a set `Θ` of simple roots and a positive root `β` that is not a sum of elements of `Θ`,
the root space of `-β` meets `p_Θ` in zero. -/
theorem eq_zero_of_mem_rootSpace_neg_of_mem_standardParabolic (hΘ : Θ ⊆ b.support) {β : H.root}
    (hpos : b.IsPos β)
    (hβ : (rootSystem H).root β ∉ AddSubmonoid.closure ((rootSystem H).root '' Θ)) {x : L}
    (hx : x ∈ rootSpace H (-(β.1 : H → K))) (hx' : x ∈ standardParabolic H b Θ) : x = 0 :=
  eq_zero_of_mem_standardParabolic_of_mem_rootSpace_neg b hΘ hpos hβ hx hx'

/-- For a set `Θ` of simple roots and a simple root `α` outside `Θ`, the root space of `-α` is
not contained in `p_Θ`. -/
theorem rootSpace_neg_not_le_standardParabolic (hΘ : Θ ⊆ b.support) {α : H.root}
    (hα : α ∈ b.support) (hαΘ : α ∉ Θ) :
    ∃ x ∈ rootSpace H (-(α.1 : H → K)), x ∉ standardParabolic H b Θ :=
  exists_mem_rootSpace_neg_notMem_standardParabolic b hΘ hα hαΘ

/-- The standard parabolic subalgebra of the set of all simple roots is the whole Lie
algebra. -/
theorem standardParabolic_support_eq_top :
    standardParabolic H b (b.support : Set H.root) = ⊤ :=
  standardParabolic_support b

/-- The standard parabolic subalgebras of two sets of simple roots are contained in one another
exactly when the sets are. -/
theorem standardParabolic_le_iff (hΘ : Θ ⊆ b.support) {Θ' : Set H.root} (hΘ' : Θ' ⊆ b.support) :
    standardParabolic H b Θ ≤ standardParabolic H b Θ' ↔ Θ ⊆ Θ' := by
  refine ⟨fun h α hα => ?_, standardParabolic_mono H b⟩
  by_contra hαΘ'
  obtain ⟨x, hx, hx'⟩ := exists_mem_rootSpace_neg_notMem_standardParabolic b hΘ' (hΘ hα) hαΘ'
  exact hx' (h (rootSpace_neg_le_standardParabolic H b Θ α hα hx))

/-- Distinct sets of simple roots have distinct standard parabolic subalgebras: there are
`2 ^ r` of them for `r` simple roots. -/
theorem standardParabolic_eq_iff (hΘ : Θ ⊆ b.support) {Θ' : Set H.root} (hΘ' : Θ' ⊆ b.support) :
    standardParabolic H b Θ = standardParabolic H b Θ' ↔ Θ = Θ' := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact subset_antisymm ((standardParabolic_le_iff H b hΘ hΘ').1 h.le)
    ((standardParabolic_le_iff H b hΘ' hΘ).1 h.ge)

/-- The standard parabolic subalgebra of a set `Θ` of simple roots is the whole Lie algebra only
for the set of all simple roots. -/
theorem standardParabolic_eq_top_iff (hΘ : Θ ⊆ b.support) :
    standardParabolic H b Θ = ⊤ ↔ Θ = b.support := by
  rw [← standardParabolic_support b]
  exact standardParabolic_eq_iff H b hΘ subset_rfl

end SimpleRoots

section Sp4

open LieModule LieAlgebra.Sp4Chevalley LieSubalgebra

attribute [local instance] LieRing.ofAssociativeRing

/-- The Lie algebra `sp₄` of rank two, with its diagonal matrices, the base of its Chevalley
generators and `Θ = {α_0}`: the root vector `f_0` of `-α_0` lies in `p_Θ`. -/
theorem f_zero_mem_standardParabolic_sp4 :
    f 0 ∈ standardParabolic cartan basis.base {simpleRoot 0} :=
  rootSpace_neg_le_standardParabolic cartan basis.base {simpleRoot 0} (simpleRoot 0)
    (Set.mem_singleton _) (f_mem_rootSpace 0)

/-- In `sp₄` with `Θ = {α_0}`, the root vector `f_1` of `-α_1` does not lie in `p_Θ`. -/
theorem f_one_notMem_standardParabolic_sp4 :
    f 1 ∉ standardParabolic cartan basis.base {simpleRoot 0} := fun h =>
  f_ne_zero 1 (eq_zero_of_mem_standardParabolic_of_mem_rootSpace_neg basis.base
    (Set.singleton_subset_iff.2 (simpleRoot_mem_support 0))
    (RootPairing.Base.isPos_of_mem_support (simpleRoot_mem_support 1))
    (fun hc => absurd (simpleRoot_injective ((basis.base.root_mem_closure_image_iff
      (Set.singleton_subset_iff.2 (simpleRoot_mem_support 0)) (simpleRoot_mem_support 1)).1 hc))
      (by decide))
    (f_mem_rootSpace 1) h)

/-- In `sp₄` with `Θ = {α_0}`, the root vector `[f_0, f_1]` of `-(α_0 + α_1)` does not lie in
`p_Θ`: the root `α_0 + α_1` is not a sum of elements of `Θ`. -/
theorem lie_f_f_notMem_standardParabolic_sp4 :
    ⁅f 0, f 1⁆ ∉ standardParabolic cartan basis.base {simpleRoot 0} := fun h => by
  have he : e 0 ∈ standardParabolic cartan basis.base {simpleRoot 0} :=
    rootSpace_le_standardParabolic_of_isPos cartan basis.base _ (simpleRoot 0)
      (RootPairing.Base.isPos_of_mem_support (simpleRoot_mem_support 0)) (e_mem_rootSpace 0)
  have h2 := (standardParabolic cartan basis.base {simpleRoot 0}).lie_mem he h
  rw [lie_e_lie_f_f] at h2
  have h3 := (standardParabolic cartan basis.base {simpleRoot 0}).smul_mem (2⁻¹ : ℚ) h2
  rw [smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul] at h3
  exact f_one_notMem_standardParabolic_sp4 h3

/-- In `sp₄` the standard parabolic subalgebra of both simple roots is everything; it holds the
root vector `[f_0, f_1]` of `-(α_0 + α_1)`, which is not zero. -/
theorem standardParabolic_sp4_pair :
    standardParabolic cartan basis.base {simpleRoot 0, simpleRoot 1} = ⊤ ∧ ⁅f 0, f 1⁆ ≠ 0 := by
  constructor
  · have e : ({simpleRoot 0, simpleRoot 1} : Set cartan.root) = basis.base.support := by
      rw [← range_simpleRoot]
      ext x
      simp [Fin.exists_fin_two, eq_comm]
    rw [e]
    exact standardParabolic_support basis.base
  · intro h0
    have h := lie_e_lie_f_f
    rw [h0, lie_zero] at h
    exact f_ne_zero 1 ((smul_eq_zero.1 h.symm).resolve_left two_ne_zero)


/-- In `sp₄` with `Θ = {α_0}`, `α_0` the short simple root, `p_Θ` is the Siegel parabolic
subalgebra: the matrices of `sp₄` whose lower left `2 × 2` block is zero, a subalgebra of
dimension seven. -/
theorem mem_standardParabolic_sp4_iff (x : LieAlgebra.Symplectic.sp (Fin 2) ℚ) :
    x ∈ standardParabolic cartan basis.base {simpleRoot 0} ↔
      ∀ i j : Fin 2, x.1 (Sum.inr i) (Sum.inl j) = 0 := by
  set P := standardParabolic cartan basis.base {simpleRoot 0} with hP
  have hh : ∀ i, h i ∈ P := fun i =>
    cartan_le_standardParabolic cartan basis.base _ (LieSubalgebra.subset_lieSpan ⟨i, rfl⟩)
  have he : ∀ i, e i ∈ P := fun i =>
    rootSpace_le_standardParabolic_of_isPos cartan basis.base _ (simpleRoot i)
      (RootPairing.Base.isPos_of_mem_support (simpleRoot_mem_support i)) (e_mem_rootSpace i)
  have hf : f 0 ∈ P := f_zero_mem_standardParabolic_sp4
  have hs : spFour 0 0 0 0 0 1 0 0 0 0 ∈ P := by
    have := P.lie_mem (he 0) (he 1)
    simpa [e, spFour_lie] using this
  have hr : spFour 0 0 0 0 2 0 0 0 0 0 ∈ P := by
    have := P.lie_mem (he 0) hs
    simpa [e, spFour_lie] using this
  have hff : ⁅f 0, f 1⁆ = spFour 0 0 0 0 0 0 0 0 (-1) 0 := by
    simp [f, spFour_lie]
  have upper : ∀ a b p q r s t : ℚ, spFour a b p q r s t 0 0 0 ∈ P := fun a b p q r s t => by
    have e : spFour a b p q r s t 0 0 0 = a • h 0 + (a + b) • h 1 + p • e 0 + q • f 0 +
        (r / 2) • spFour 0 0 0 0 2 0 0 0 0 0 + s • spFour 0 0 0 0 0 1 0 0 0 0 + t • e 1 := by
      simp only [h, e, f, Matrix.cons_val_zero, Matrix.cons_val_one, smul_spFour, spFour_add]
      congr 1 <;> ring
    rw [e]
    exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (P.smul_mem _ (hh 0))
      (P.smul_mem _ (hh 1))) (P.smul_mem _ (he 0))) (P.smul_mem _ hf)) (P.smul_mem _ hr))
      (P.smul_mem _ hs)) (P.smul_mem _ (he 1))
  rw [eq_spFour x]
  generalize x.1 (Sum.inl 0) (Sum.inl 0) = a
  generalize x.1 (Sum.inl 1) (Sum.inl 1) = b
  generalize x.1 (Sum.inl 0) (Sum.inl 1) = p
  generalize x.1 (Sum.inl 1) (Sum.inl 0) = q
  generalize x.1 (Sum.inl 0) (Sum.inr 0) = r
  generalize x.1 (Sum.inl 0) (Sum.inr 1) = s
  generalize x.1 (Sum.inl 1) (Sum.inr 1) = t
  generalize x.1 (Sum.inr 0) (Sum.inl 0) = u
  generalize x.1 (Sum.inr 0) (Sum.inl 1) = v
  generalize x.1 (Sum.inr 1) (Sum.inl 1) = w
  constructor
  · intro hx
    have hy : spFour 0 0 0 0 0 0 0 u v w ∈ P := by
      have := P.sub_mem hx (upper a b p q r s t)
      rw [sub_eq_add_neg, neg_spFour, spFour_add] at this
      simpa using this
    have hy₁ : spFour 0 0 0 0 0 0 0 0 (-v) (-2 * w) ∈ P := by
      have := P.lie_mem (hh 1) hy
      simpa [h, spFour_lie] using this
    have hy₂ : spFour 0 0 0 0 0 0 0 0 v (4 * w) ∈ P := by
      have := P.lie_mem (hh 1) hy₁
      simp only [h, Matrix.cons_val_one, Matrix.cons_val_zero, spFour_lie] at this
      convert this using 2 <;> ring
    have hw : w = 0 := by
      by_contra hw
      have h3 := P.smul_mem (2 * w)⁻¹ (P.add_mem hy₁ hy₂)
      rw [spFour_add, smul_spFour] at h3
      refine f_one_notMem_standardParabolic_sp4 ?_
      convert h3 using 1
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
      congr 1 <;> field_simp <;> ring
    have hv : v = 0 := by
      by_contra hv
      have h3 := P.smul_mem v⁻¹ hy₁
      rw [smul_spFour, hw] at h3
      refine lie_f_f_notMem_standardParabolic_sp4 ?_
      rw [hff]
      convert h3 using 1
      congr 1 <;> simp [hv]
    have hu : u = 0 := by
      by_contra hu
      have h3 := P.lie_mem (he 0) hy
      simp only [e, Matrix.cons_val_zero, spFour_lie, hv, hw] at h3
      have h4 := P.smul_mem u⁻¹ h3
      rw [smul_spFour] at h4
      refine lie_f_f_notMem_standardParabolic_sp4 ?_
      rw [hff]
      convert h4 using 1
      congr 1 <;> simp [hu]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [coe_spFour, hu, hv, hw]
  · intro hx
    have hu : u = 0 := by simpa [coe_spFour] using hx 0 0
    have hv : v = 0 := by simpa [coe_spFour] using hx 0 1
    have hw : w = 0 := by simpa [coe_spFour] using hx 1 1
    rw [hu, hv, hw]
    exact upper a b p q r s t

end Sp4

end LieAlgebra.IsKilling.StandardParabolicSanity
