import Canon.Published.Subfactor.CanonicalShift
import Canon.Lemmas.Subfactor.TowerCentre
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Subfactor.Witnesses.IntervalSubfactor

/-!
# Tests for the canonical shift of a Jones tower

* Every element of `(T i)' ∩ T j` has exactly one canonical shift, and `canonicalShift` is the
  isomorphism that sends it there.
* The canonical shift of the Jones projection `e k` is `e (k + 2)`.
* The canonical shift is given by the formula with a conditional expectation by which the source
  defines it.
* It is compatible with the inclusions of the relative commutants, and it preserves the trace.
* If the index is not `1`, then `e 1` is not its own canonical shift; a tower of index `4` is an
  example.
* The `2 * n`-shift sends `e k` to `e (k + 2 * n)`.
-/

namespace Published.Subfactor

namespace CanonicalShiftSanity

open _root_.Subfactor CanonicalShift

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### Existence and uniqueness -/

/-- The isomorphism `canonicalShift` sends every element to a canonical shift of it. -/
theorem isCanonicalShift_canonicalShift (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j)
    (x : relativeCommutant (T i) (T j)) : IsCanonicalShift T e i j x (canonicalShift h hij x) :=
  Classical.choose_spec (p := fun φ : relativeCommutant (T i) (T j) ≃⋆ₐ[ℂ]
      relativeCommutant (T (i + 2)) (T (j + 2)) =>
      ∀ x : relativeCommutant (T i) (T j), IsCanonicalShift T e i j x (φ x))
    (let ⟨φ, hφ⟩ := exists_starAlgEquiv_shift h.isAlgebraic hij
     ⟨φ, fun x => ⟨x.2, (φ x).2, hφ x⟩⟩) x

/-- An element has at most one canonical shift. -/
theorem eq_of_isCanonicalShift (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j) {x y y' : B}
    (hy : IsCanonicalShift T e i j x y) (hy' : IsCanonicalShift T e i j x y') : y = y' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact eq_of_mul_word_eq h.isAlgebraic i m
    (fun s hs => (mem_relativeCommutant.1 hy.2.1).2 s (h.level_le_succ _ hs))
    (fun s hs => (mem_relativeCommutant.1 hy'.2.1).2 s (h.level_le_succ _ hs))
    (hy.2.2.symm.trans hy'.2.2)

/-- The relation `IsCanonicalShift` is the graph of the isomorphism `canonicalShift`. -/
theorem isCanonicalShift_iff (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j) {x y : B} :
    IsCanonicalShift T e i j x y ↔
      ∃ hx : x ∈ relativeCommutant (T i) (T j), (canonicalShift h hij ⟨x, hx⟩ : B) = y := by
  constructor
  · exact fun hy => ⟨hy.1, eq_of_isCanonicalShift h hij
      (isCanonicalShift_canonicalShift h hij ⟨x, hy.1⟩) hy⟩
  · rintro ⟨hx, rfl⟩
    exact isCanonicalShift_canonicalShift h hij ⟨x, hx⟩

/-! ### Jones projections -/

/-- The canonical shift of the Jones projection `e k` of `(T i)' ∩ T j` is `e (k + 2)`. -/
theorem isCanonicalShift_e (h : IsJonesTower N M T e tr) {i j k : ℕ} (hik : i < k) (hkj : k < j) :
    IsCanonicalShift T e i j (e k) (e (k + 2)) := by
  have hA := h.isAlgebraic
  have hmem : ∀ {i j k : ℕ}, i < k → k < j → e k ∈ relativeCommutant (T i) (T j) := by
    intro i j k hik hkj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hik
    exact mem_relativeCommutant.2 ⟨hA.e_mem_of_le (by omega),
      fun s hs => (hA.e_commute_of_le (by omega) hs).symm⟩
  refine ⟨hmem hik hkj, hmem (by omega) (by omega), ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hik
  set l := i + k with hl
  have hsplit : ((List.Ico (i + 1) (j + 2)).map e).prod =
      ((List.Ico (i + 1) (l + 1)).map e).prod * (e (l + 1) * e (l + 2) * e (l + 3)) *
        ((List.Ico (l + 4) (j + 2)).map e).prod := by
    rw [← List.Ico.append_consecutive (show i + 1 ≤ l + 1 by omega) (show l + 1 ≤ j + 2 by omega),
      ← List.Ico.append_consecutive (show l + 1 ≤ l + 4 by omega) (show l + 4 ≤ j + 2 by omega),
      List.map_append, List.map_append, List.prod_append, List.prod_append, ← mul_assoc]
    congr 2
    simp [List.Ico, List.range', mul_assoc]
  have ha : Commute (e (l + 3)) ((List.Ico (i + 1) (l + 1)).map e).prod := by
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    rw [List.Ico.mem] at hn
    exact (hA.e_mul_comm (by omega) (by omega)).symm
  have hb : Commute (e (l + 1)) ((List.Ico (l + 4) (j + 2)).map e).prod := by
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    rw [List.Ico.mem] at hn
    exact hA.e_mul_comm (by omega) (by omega)
  have h1 : e (l + 1) * e (l + 2) * e (l + 1) = tr (e 1) • e (l + 1) := hA.e_mul_e_succ_mul_e l
  have h2 : e (l + 3) * e (l + 2) * e (l + 3) = tr (e 1) • e (l + 3) :=
    hA.e_succ_mul_e_mul_e_succ (l + 1)
  have h3 : e (l + 1) * e (l + 3) = e (l + 3) * e (l + 1) := hA.e_mul_comm (by omega) le_rfl
  set a := ((List.Ico (i + 1) (l + 1)).map e).prod
  set b := ((List.Ico (l + 4) (j + 2)).map e).prod
  change _ * e (l + 1) = e (l + 3) * _
  rw [hsplit]
  calc a * (e (l + 1) * e (l + 2) * e (l + 3)) * b * e (l + 1)
      = a * (e (l + 1) * e (l + 2) * (e (l + 3) * e (l + 1))) * b := by
        rw [mul_assoc _ b, ← hb.eq]; simp only [mul_assoc]
    _ = a * (e (l + 1) * e (l + 2) * e (l + 1) * e (l + 3)) * b := by
        rw [← h3]; simp only [mul_assoc]
    _ = a * (e (l + 1) * (e (l + 3) * e (l + 2) * e (l + 3))) * b := by
        simp only [h1, h2, smul_mul_assoc, mul_smul_comm]
    _ = a * (e (l + 1) * e (l + 3) * e (l + 2) * e (l + 3)) * b := by simp only [mul_assoc]
    _ = a * e (l + 3) * (e (l + 1) * e (l + 2) * e (l + 3)) * b := by
        rw [h3]; simp only [mul_assoc]
    _ = e (l + 3) * (a * (e (l + 1) * e (l + 2) * e (l + 3)) * b) := by
        rw [← ha.eq]; simp only [mul_assoc]

/-! ### The formula with a conditional expectation -/

/-- The canonical shift `y` of `x` satisfies `τ ^ (j - i) • (y * e (i + 1)) = w * x * star w`, where
`w = e (i + 1) * ⋯ * e (j + 1)` and `τ = tr (e 1)` is the inverse of the index. -/
theorem smul_mul_e_eq (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j) {x y : B}
    (hxy : IsCanonicalShift T e i j x y) :
    tr (e 1) ^ (j - i) • (y * e (i + 1)) =
      ((List.Ico (i + 1) (j + 2)).map e).prod * x *
        star ((List.Ico (i + 1) (j + 2)).map e).prod := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [hxy.2.2, mul_assoc, word_mul_star_word h.isAlgebraic, Nat.add_sub_cancel_left, mul_smul_comm]

/-- **The definition of the source.** Let `E` be a linear map that is an expectation onto
`(T (i + 1))' ∩ T (j + 2)` in that `E (a * z) = a * E z` for `a` in this algebra, and
`E (e (i + 1)) = d⁻²`, where `d⁻²` is the trace of the Jones projections. Then the canonical shift
of `x` is `d ^ (2 * (j - i) + 2) • E (e (i + 1) * ⋯ * e j * x * e (j + 1) * ⋯ * e (i + 1))`. -/
theorem eq_smul_expectation (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j) {d : ℂ}
    (hd : tr (e 1) = (d ^ 2)⁻¹) (E : B →ₗ[ℂ] B)
    (hE : ∀ a ∈ relativeCommutant (T (i + 1)) (T (j + 2)), ∀ z, E (a * z) = a * E z)
    (hEe : E (e (i + 1)) = (d ^ 2)⁻¹ • 1) {x y : B} (hxy : IsCanonicalShift T e i j x y) :
    y = d ^ (2 * (j - i) + 2) • E (((List.Ico (i + 1) (j + 1)).map e).prod * x *
      ((List.Ico (i + 1) (j + 2)).map e).reverse.prod) := by
  have hA := h.isAlgebraic
  have hd0 : d ^ 2 ≠ 0 := fun h0 => hA.tau_ne_zero (by rw [hd, h0, inv_zero])
  have hy : y ∈ relativeCommutant (T (i + 1)) (T (j + 2)) :=
    mem_relativeCommutant.2 ⟨(mem_relativeCommutant.1 hxy.2.1).1,
      fun s hs => (mem_relativeCommutant.1 hxy.2.1).2 s (h.level_le_succ _ hs)⟩
  have hw : ((List.Ico (i + 1) (j + 2)).map e).prod =
      ((List.Ico (i + 1) (j + 1)).map e).prod * e (j + 1) := by
    rw [List.Ico.succ_top (by omega), List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
  have key := smul_mul_e_eq h hij hxy
  rw [star_word hA] at key
  have hr : e (j + 1) * ((List.Ico (i + 1) (j + 2)).map e).reverse.prod =
      ((List.Ico (i + 1) (j + 2)).map e).reverse.prod := by
    rw [← star_word hA, hw, star_mul, hA.star_e, ← mul_assoc, hA.e_mul_self]
  have hx : e (j + 1) * x = x * e (j + 1) := hA.e_commute j (mem_relativeCommutant.1 hxy.1).1
  have h1 : ((List.Ico (i + 1) (j + 2)).map e).prod * x *
      ((List.Ico (i + 1) (j + 2)).map e).reverse.prod =
      ((List.Ico (i + 1) (j + 1)).map e).prod * x *
        ((List.Ico (i + 1) (j + 2)).map e).reverse.prod := by
    conv_lhs => rw [hw, mul_assoc _ (e (j + 1)) x, hx, ← mul_assoc, mul_assoc _ (e (j + 1)), hr]
  have hd1 : d ≠ 0 := fun h0 => hd0 (by rw [h0]; simp)
  have hc : d ^ (2 * (j - i) + 2) * tr (e 1) ^ (j - i) * (d ^ 2)⁻¹ = 1 := by
    rw [hd, pow_add, pow_mul, inv_pow]
    field_simp
  rw [← h1, ← key, map_smul, hE y hy, hEe, mul_smul_comm, mul_one, smul_smul, smul_smul, hc,
    one_smul]

/-! ### Inclusions and the trace -/

/-- The canonical shifts are compatible with the inclusions of the relative commutants: a shift of
`x` in `(T i)' ∩ T j` is also the shift of `x` in every larger `(T k)' ∩ T l`. -/
theorem isCanonicalShift_of_le (h : IsJonesTower N M T e tr) {i j k l : ℕ} (hij : i ≤ j)
    (hki : k ≤ i) (hjl : j ≤ l) {x y : B} (hxy : IsCanonicalShift T e i j x y) :
    IsCanonicalShift T e k l x y := by
  have hA := h.isAlgebraic
  obtain ⟨hx, hy, hw⟩ := hxy
  rw [mem_relativeCommutant] at hx hy
  refine ⟨mem_relativeCommutant.2 ⟨hA.mono_le hjl hx.1, fun s hs => hx.2 s (hA.mono_le hki hs)⟩,
    mem_relativeCommutant.2 ⟨hA.mono_le (by omega) hy.1,
      fun s hs => hy.2 s (hA.mono_le (by omega) hs)⟩, ?_⟩
  have hsplit : ((List.Ico (k + 1) (l + 2)).map e).prod =
      ((List.Ico (k + 1) (i + 1)).map e).prod * ((List.Ico (i + 1) (j + 2)).map e).prod *
        ((List.Ico (j + 2) (l + 2)).map e).prod := by
    rw [← List.Ico.append_consecutive (show k + 1 ≤ i + 1 by omega) (show i + 1 ≤ l + 2 by omega),
      ← List.Ico.append_consecutive (show i + 1 ≤ j + 2 by omega) (show j + 2 ≤ l + 2 by omega),
      List.map_append, List.map_append, List.prod_append, List.prod_append, ← mul_assoc]
  have ha : Commute y ((List.Ico (k + 1) (i + 1)).map e).prod := by
    refine Commute.list_prod_right _ _ fun z hz => ?_
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hz
    rw [List.Ico.mem] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact (hy.2 _ (hA.e_mem_of_le (by omega))).symm
  have hb : Commute x ((List.Ico (j + 2) (l + 2)).map e).prod := by
    refine Commute.list_prod_right _ _ fun z hz => ?_
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hz
    rw [List.Ico.mem] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact (hA.e_commute_of_le (by omega) hx.1).symm
  rw [hsplit, mul_assoc _ _ x, ← hb.eq, ← mul_assoc, mul_assoc _ _ x, hw, ← mul_assoc, ← ha.eq]
  simp only [mul_assoc]

section Trace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- On products of an element of a level and an element of the commutant of that level the trace of
a Jones tower is multiplicative. -/
theorem tr_mul_eq (h : IsJonesTower N M T e tr) (k n : ℕ) :
    ∀ y ∈ relativeCommutant (T k) (T (k + n)), ∀ z ∈ T k, tr (y * z) = tr y * tr z := by
  have hA := h.isAlgebraic
  suffices H : ∀ y ∈ relativeCommutant (T k) (T (k + n)), ∃ c : ℂ, ∀ z ∈ T k,
      tr (y * z) = c * tr z by
    intro y hy z hz
    obtain ⟨c, hc⟩ := H y hy
    have h1 := hc 1 (one_mem _)
    rw [mul_one, hA.tr_one, mul_one] at h1
    rw [hc z hz, h1]
  induction n with
  | zero =>
    intro y hy
    obtain ⟨c, rfl⟩ := Tower.exists_eq_smul_one_of_mem_relativeCommutant_self h k y hy
    exact ⟨c, fun z _ => by rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul]⟩
  | succ n ih =>
    intro y hy
    obtain ⟨hyT, hyc⟩ := mem_relativeCommutant.1 hy
    obtain ⟨y', hy', hyy', -⟩ := hA.e_mul_mul_e (k + n) y hyT
    have hkn : T k ≤ T (k + n) := hA.mono_le (by omega)
    have hkn1 : T (k + n) ≤ T (k + n + 1) := h.level_le_succ _
    obtain ⟨c, hc⟩ := ih y' (mem_relativeCommutant.2 ⟨hy', fun s hs =>
      hA.eq_of_tr_mul_eq (mul_mem (hkn hs) hy') (mul_mem hy' (hkn hs)) fun z hz => by
        have h1 : tr (s * y' * z) = tr (y' * (z * s)) := by
          rw [mul_assoc, h.tr_mul_comm_of_mem (hkn hs) (mul_mem hy' hz), mul_assoc]
        have h2 : tr (s * y * z) = tr (y * (z * s)) := by
          rw [mul_assoc, h.tr_mul_comm_of_mem (hkn1 (hkn hs)) (mul_mem hyT (hkn1 hz)), mul_assoc]
        rw [h1, hyy' _ (mul_mem hz (hkn hs)), ← h2, hyc s hs, mul_assoc, mul_assoc,
          hyy' _ (mul_mem (hkn hs) hz)]⟩)
    exact ⟨c, fun z hz => by rw [← hyy' z (hkn hz), hc z hz]⟩

/-- The canonical shift preserves the trace. -/
theorem tr_eq_of_isCanonicalShift (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j) {x y : B}
    (hxy : IsCanonicalShift T e i j x y) : tr y = tr x := by
  have hA := h.isAlgebraic
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hx := (mem_relativeCommutant.1 hxy.1).1
  have hw := word_mem hA i m
  have h1 := congrArg tr (smul_mul_e_eq h hij hxy)
  have h2 : tr (y * e (i + 1)) = tr y * tr (e 1) := by
    rw [tr_mul_eq h (i + 2) m y (by rw [show i + 2 + m = i + m + 2 by omega]; exact hxy.2.1) _
      (hA.e_mem i), hA.tr_e]
  have h3 : tr (((List.Ico (i + 1) (i + m + 2)).map e).prod * x *
      star ((List.Ico (i + 1) (i + m + 2)).map e).prod) = tr (e 1) ^ m * (tr x * tr (e 1)) := by
    rw [h.tr_mul_comm_of_mem (mul_mem hw (hA.mono_le (by omega) hx)) (star_mem hw), ← mul_assoc,
      star_word_mul_word hA, smul_mul_assoc, map_smul, smul_eq_mul, hA.e_commute (i + m) hx,
      hA.markov (i + m) x (h.level_le_succ _ hx), mul_comm (tr x)]
  rw [map_smul, smul_eq_mul, h2, h3, Nat.add_sub_cancel_left] at h1
  exact mul_right_cancel₀ hA.tau_ne_zero (mul_left_cancel₀ (pow_ne_zero m hA.tau_ne_zero) h1)

end Trace

/-! ### The shift is not the identity -/

/-- When the index is not `1`, the Jones projection `e 1` is not its own canonical shift. -/
theorem not_isCanonicalShift_e_self (h : IsJonesTower N M T e tr)
    (hNM : VonNeumannAlgebra.jonesIndex N M ≠ 1) : ¬ IsCanonicalShift T e 0 2 (e 1) (e 1) := by
  intro h1
  have hA := h.isAlgebraic
  have h2 : e 1 = e 3 :=
    eq_of_isCanonicalShift h (Nat.zero_le 2) h1 (isCanonicalShift_e h one_pos one_lt_two)
  have h3 : tr (e 1 * e 3) = tr (e 1) * tr (e 1) := hA.markov 2 (e 1) (hA.e_mem_of_le (by omega))
  rw [← h2, hA.e_mul_self 0] at h3
  have h4 : tr (e 1) = 1 := mul_left_cancel₀ hA.tau_ne_zero (by rw [← h3, mul_one])
  exact hNM (by rw [h.jonesIndex_eq, h4]; simp)

/-- **Example.** There is a Jones tower, of a subfactor of index `4`, in which the canonical shift
of the first Jones projection is the third one, another element. -/
theorem exists_isCanonicalShift_ne :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧ VonNeumannAlgebra.jonesIndex N M = 4 ∧
        IsCanonicalShift T e 0 2 (e 1) (e 3) ∧ e 3 ≠ e 1 := by
  obtain ⟨H, _, _, _, N, M, hN, hM, hNM, hidx⟩ :=
    PartialTranslation.exists_isIIOneFactor_jonesIndex_eq.{0} 4 le_rfl
  obtain ⟨B, _, _, _, _, T, e, tr, h⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM (by rw [hidx]; simp)
  have h1 : IsCanonicalShift T e 0 2 (e 1) (e 3) := isCanonicalShift_e h one_pos one_lt_two
  refine ⟨H, _, _, _, N, M, B, _, _, _, _, T, e, tr, h, hidx, h1, fun h2 => ?_⟩
  refine not_isCanonicalShift_e_self h (by rw [hidx]; norm_num) ?_
  rwa [h2] at h1

/-! ### The iterated shift -/

/-- The `2 * n`-shift sends the Jones projection `e k` to `e (k + 2 * n)`. -/
theorem canonicalShiftIterate_e (h : IsJonesTower N M T e tr) {i j k : ℕ} (hik : i < k)
    (hkj : k < j) (n : ℕ) (hk : e k ∈ relativeCommutant (T i) (T j)) :
    (canonicalShiftIterate h (hik.trans hkj).le n ⟨e k, hk⟩ : B) = e (k + 2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := isCanonicalShift_canonicalShift h (Nat.add_le_add_right (hik.trans hkj).le (2 * n))
      (canonicalShiftIterate h (hik.trans hkj).le n ⟨e k, hk⟩)
    rw [ih] at h1
    exact eq_of_isCanonicalShift h (by omega) h1 (isCanonicalShift_e h (by omega) (by omega))

/-- The `2`-shift is the canonical shift. -/
theorem canonicalShiftIterate_one (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j)
    (x : relativeCommutant (T i) (T j)) :
    canonicalShiftIterate h hij 1 x = canonicalShift h hij x :=
  rfl

/-- The `2 * (n + 1)`-shift is the `2 * n`-shift followed by the canonical shift. -/
theorem isCanonicalShift_canonicalShiftIterate_succ (h : IsJonesTower N M T e tr) {i j : ℕ}
    (hij : i ≤ j) (n : ℕ) (x : relativeCommutant (T i) (T j)) :
    IsCanonicalShift T e (i + 2 * n) (j + 2 * n) (canonicalShiftIterate h hij n x)
      (canonicalShiftIterate h hij (n + 1) x) :=
  isCanonicalShift_canonicalShift h (Nat.add_le_add_right hij _) _

end CanonicalShiftSanity

end Published.Subfactor
