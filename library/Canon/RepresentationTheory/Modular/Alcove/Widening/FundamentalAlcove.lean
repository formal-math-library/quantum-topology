import Canon.RepresentationTheory.Modular.Alcove
import Mathlib.NumberTheory.Real.Irrational

namespace AlcoveWideningFundamentalAlcove

open RootPairing

/-- `ℤˣ = {1, -1}`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

section Sl2

variable (R : Type*) [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
/-- Multiplication `R × R → R` is a perfect pairing.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
lemma isPerfPair_mul : (LinearMap.mul R R).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply', mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply', mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_apply, LinearMap.mul_apply', one_mul] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_apply, LinearMap.mul_apply', one_mul])⟩⟩

/-- The embedding `u ↦ c u`, `ℤˣ ↪ R`, for `c ≠ 0`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
def unitsScale (c : R) (hc : c ≠ 0) : ℤˣ ↪ R :=
  ⟨fun u => c * ((u : ℤ) : R), fun _ _ h => Units.ext (Int.cast_injective (mul_left_cancel₀ hc h))⟩

/-- The value of `unitsScale`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
@[simp] lemma unitsScale_apply (c : R) (hc : c ≠ 0) (u : ℤˣ) :
    unitsScale R c hc u = c * ((u : ℤ) : R) := rfl

/-- The root pairing of `SL₂` over `R`: roots `±2`, coroots `±1`, indexed by `ℤˣ`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
def sl2 : RootPairing ℤˣ R R R where
  toLinearMap := LinearMap.mul R R
  isPerfPair_toLinearMap := isPerfPair_mul R
  root := unitsScale R 2 two_ne_zero
  coroot := unitsScale R 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> norm_num
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> norm_num
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;> norm_num

/-- The value of a coroot of `sl2 R`: `⟨x, u^∨⟩ = x u`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
lemma sl2_coroot' (u : ℤˣ) (x : R) : (sl2 R).coroot' u x = x * ((u : ℤ) : R) := by
  show x * (1 * ((u : ℤ) : R)) = _
  ring

/-- The base `{α}`, `α = 2`, of `sl2 R`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
def sl2Base : (sl2 R).Base where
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

/-- `α = 2` is positive for `sl2Base R`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
lemma sl2Base_isPos_one : (sl2Base R).IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base R) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

/-- `-α = -2` is not positive for `sl2Base R`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
lemma sl2Base_not_isPos_neg_one : ¬ (sl2Base R).IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base R) (f := fun _ => -1) ?_] <;>
    simp [sl2Base, sl2]

/-- A condition on the positive roots of `sl2 R` is a condition on `α = 2`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
lemma sl2_forall_isPos (q : ℤˣ → Prop) : (∀ u, (sl2Base R).IsPos u → q u) ↔ q 1 := by
  refine ⟨fun h => h 1 (sl2Base_isPos_one R), fun h u hu => ?_⟩
  rcases units_int_cases u with rfl | rfl
  · exact h
  · exact absurd hu (sl2Base_not_isPos_neg_one R)

end Sl2

/-- Membership in the fundamental alcove of `SL₂` over an ordered field `K`: `0 < x < 1`.

See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
lemma mem_fundamentalAlcove_sl2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) : x ∈ (sl2Base K).fundamentalAlcove ↔ 0 < x ∧ x < 1 := by
  show (∀ u, _ → _) ↔ _
  rw [sl2_forall_isPos, sl2_coroot']
  simp

/-- `ℚ` is not `ℝ`: there is no ring isomorphism `ℝ ≃+* ℚ`, since the image of `√2` would be a
rational square
root of `2`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
theorem not_nonempty_ringEquiv_real_rat : ¬ Nonempty (ℝ ≃+* ℚ) := by
  rintro ⟨e⟩
  have h2 : e √2 * e √2 = 2 := by
    rw [← map_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), map_ofNat]
  have hq : ((e √2 : ℚ) : ℝ) * (e √2 : ℚ) = 2 := by exact_mod_cast h2
  refine irrational_sqrt_two ⟨|e √2|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_mul_self_eq_abs, hq]

/-- The widening witness: over `K = ℚ`, which the source's `h*_ℝ` excludes, the fundamental
alcove of `SL₂` holds of `1/2` and not of the wall point `1`; and `ℚ` is not `ℝ` (no ring
isomorphism `ℝ ≃+* ℚ`). Not degenerate: the alcove is neither empty nor all of `ℚ`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
theorem fundamentalAlcove_rat_widening :
    ((1 / 2 : ℚ) ∈ (sl2Base ℚ).fundamentalAlcove ∧ (1 : ℚ) ∉ (sl2Base ℚ).fundamentalAlcove) ∧
      ¬ Nonempty (ℝ ≃+* ℚ) := by
  refine ⟨⟨?_, ?_⟩, not_nonempty_ringEquiv_real_rat⟩
  · rw [mem_fundamentalAlcove_sl2]; norm_num
  · rw [mem_fundamentalAlcove_sl2]; norm_num

/-- The printed case given back: over `K = ℝ` the fundamental alcove of `SL₂` is the open
interval `(0, 1)`; it holds of `√2 - 1` (irrational; that is not part of the statement).
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, p. 21, prose (before Theorem 1.6.3).
Catalogue: rt-def-fundamental-alcove. -/
theorem fundamentalAlcove_real_printed :
    (sl2Base ℝ).fundamentalAlcove = Set.Ioo 0 1 ∧ √2 - 1 ∈ (sl2Base ℝ).fundamentalAlcove := by
  have hset : (sl2Base ℝ).fundamentalAlcove = Set.Ioo 0 1 :=
    Set.ext fun x => by rw [mem_fundamentalAlcove_sl2, Set.mem_Ioo]
  refine ⟨hset, ?_⟩
  rw [hset, Set.mem_Ioo]
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : √2 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

end AlcoveWideningFundamentalAlcove
