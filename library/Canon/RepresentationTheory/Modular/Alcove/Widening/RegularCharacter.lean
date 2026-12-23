import Canon.RepresentationTheory.Modular.Alcove
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace AlcoveWideningRegularCharacter

open RootPairing

/-- `ℤˣ = {1, -1}`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

section Sl2

variable (R : Type*) [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
/-- Multiplication `R × R → R` is a perfect pairing.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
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

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
def unitsScale (c : R) (hc : c ≠ 0) : ℤˣ ↪ R :=
  ⟨fun u => c * ((u : ℤ) : R), fun _ _ h => Units.ext (Int.cast_injective (mul_left_cancel₀ hc h))⟩

/-- The value of `unitsScale`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
@[simp] lemma unitsScale_apply (c : R) (hc : c ≠ 0) (u : ℤˣ) :
    unitsScale R c hc u = c * ((u : ℤ) : R) := rfl

/-- The root pairing of `SL₂` over `R`: roots `±2`, coroots `±1`, indexed by `ℤˣ`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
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

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma sl2_coroot' (u : ℤˣ) (x : R) : (sl2 R).coroot' u x = x * ((u : ℤ) : R) := by
  show x * (1 * ((u : ℤ) : R)) = _
  ring

/-- The base `{α}`, `α = 2`, of `sl2 R`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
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

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma sl2Base_isPos_one : (sl2Base R).IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base R) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

/-- `-α = -2` is not positive for `sl2Base R`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma sl2Base_not_isPos_neg_one : ¬ (sl2Base R).IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base R) (f := fun _ => -1) ?_] <;>
    simp [sl2Base, sl2]

/-- The positive roots of `sl2Base R` form the singleton `{1}`: the only positive root is
`α = 2`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma sl2Base_filter_isPos {d : DecidablePred (sl2Base R).IsPos} :
    @Finset.filter ℤˣ (sl2Base R).IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, h ▸ sl2Base_isPos_one R⟩⟩
  rcases units_int_cases u with rfl | rfl
  · rfl
  · exact absurd h.2 (sl2Base_not_isPos_neg_one R)

end Sl2

/-- `ρ = 1` for `sl2Base ℚ` (`2ρ = α = 2`).

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma sl2_rho : (sl2Base ℚ).rho = 1 := by
  simp only [Base.rho, Base.weylVector, sl2Base_filter_isPos, Finset.sum_singleton]
  show (2 : ℚ)⁻¹ • (2 * ((1 : ℤ) : ℚ)) = 1
  norm_num

/-- The Killing-form map `(sl2 ℚ).CoPolarization` is multiplication by `8`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma sl2_coPolarization (y : ℚ) : (sl2 ℚ).CoPolarization y = 8 * y := by
  rw [CoPolarization_apply]
  have : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [this, Finset.sum_pair (by decide)]
  show (2 * ((1 : ℤ) : ℚ)) * y * (2 * ((1 : ℤ) : ℚ)) +
    (2 * ((-1 : ℤˣ) : ℤ) : ℚ) * y * (2 * ((-1 : ℤˣ) : ℤ) : ℚ) = _
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  ring

/-- The roots of `sl2 ℚ`: `u α = 2 u`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma sl2_root (u : ℤˣ) : (sl2 ℚ).root u = 2 * ((u : ℤ) : ℚ) := rfl

/-- The coroots of `sl2 ℚ`: `u^∨ = u`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma sl2_coroot (u : ℤˣ) : (sl2 ℚ).coroot u = 1 * ((u : ℤ) : ℚ) := rfl

/-- The pairing map of `sl2 ℚ`: `⟨x, y⟩ = x y`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma sl2_toLinearMap (x y : ℚ) : (sl2 ℚ).toLinearMap x y = x * y := rfl
/-- The generator `(x, c) ↦ (s_u x + n c ν(u^∨), c)` of `W_aff` for `sl2 ℚ`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
def gen (im : ℤˣ × ℤ) : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
  (LinearEquiv.prodComm ℚ ℚ ℚ).trans (((LinearEquiv.refl ℚ ℚ).skewProd ((sl2 ℚ).reflection im.1)
    (LinearMap.toSpanSingleton ℚ ℚ
      ((im.2 : ℚ) • (sl2 ℚ).CoPolarization ((sl2 ℚ).coroot im.1)))).trans
        (LinearEquiv.prodComm ℚ ℚ ℚ))

/-- The generator `gen (u, n)` sends `(x, c)` to `(-x + 8 n u c, c)`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma gen_apply (u : ℤˣ) (n : ℤ) (x c : ℚ) :
    gen (u, n) (x, c) = (-x + 8 * ((n * u : ℤ) : ℚ) * c, c) := by
  rcases units_int_cases u with rfl | rfl <;>
    simp [gen, reflection_apply, sl2_root, sl2_coroot, sl2_toLinearMap] <;> ring

/-- Every element of `W_aff` for `sl2 ℚ` acts as `(x, c) ↦ (ε x + 8 t c, c)` for some
`ε = ±1` and `t ∈ ℤ`.

See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
lemma levelAffineWeylGroup_sl2_form {g : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)}
    (hg : g ∈ (sl2 ℚ).levelAffineWeylGroup) :
    ∃ ε t : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ x c : ℚ, g (x, c) = (ε * x + 8 * t * c, c) := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨u, n⟩, rfl⟩ := hg
    refine ⟨-1, n * u, Or.inr rfl, fun x c => ?_⟩
    change gen (u, n) (x, c) = _
    rw [gen_apply]
    push_cast
    ring_nf
  | one => exact ⟨1, 0, Or.inl rfl, fun x c => by simp⟩
  | mul g₁ g₂ _ _ h₁ h₂ =>
    obtain ⟨ε₁, t₁, hε₁, h₁⟩ := h₁
    obtain ⟨ε₂, t₂, hε₂, h₂⟩ := h₂
    refine ⟨ε₁ * ε₂, ε₁ * t₂ + t₁, ?_, fun x c => ?_⟩
    · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num
    · rw [LinearEquiv.mul_apply, h₂, h₁]
      push_cast
      exact Prod.ext (by dsimp only; ring) rfl
  | inv g _ h =>
    obtain ⟨ε, t, hε, h⟩ := h
    refine ⟨ε, -(ε * t), hε, fun x c => ?_⟩
    have hg : g (g⁻¹ (x, c)) = (x, c) := by rw [← LinearEquiv.mul_apply, mul_inv_cancel]; rfl
    rw [h] at hg
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hg
    simp only at h1 h2
    have hε2 : (ε : ℚ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    ext
    · simp only
      push_cast
      linear_combination (ε : ℚ) * h1 - (g⁻¹ (x, c)).1 * hε2 - 8 * ε * t * h2
    · exact h2

/-- `ℚ` is not algebraically closed (`-1` is not a square), so it is not BD's `ℂ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := by
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
  nlinarith [mul_self_nonneg z]

/-- An example outside BD's setting: over `K = ℚ`, of characteristic zero but not algebraically
closed (BD take `K = ℂ`), `χ = (0, 1)` is regular (`χ + ρ = (1, 3/2)`; `ε + 12 t = 1` forces
`ε = 1`, `t = 0`), and at the critical level `χ = (0, -1/2)` is not (`s_{α,1} s_{α,0}`,
`(x, c) ↦ (x + 8c, c)`, fixes `χ + ρ = (1, 0)`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.5, unnumbered, p. 362.
Catalogue: rt-def-regular-character-weight. -/
theorem isRegularCharacter_rat_widening :
    ((sl2Base ℚ).IsRegularCharacter (0, 1) ∧ ¬ (sl2Base ℚ).IsRegularCharacter (0, -1 / 2)) ∧
      ¬ IsAlgClosed ℚ := by
  refine ⟨⟨fun g hg hfix => ?_, fun h => ?_⟩, not_isAlgClosed_rat⟩
  · obtain ⟨ε, t, hε, hg'⟩ := levelAffineWeylGroup_sl2_form hg
    rw [sl2_rho, show ((0 : ℚ), (1 : ℚ)) + (1, 1 / 2) = (1, 3 / 2) by norm_num, hg'] at hfix
    have h1 := congrArg Prod.fst hfix
    simp only at h1
    have hint : ε + 12 * t = 1 := by
      have : ((ε + 12 * t : ℤ) : ℚ) = 1 := by push_cast; linarith
      exact_mod_cast this
    have hε1 : ε = 1 := by omega
    have ht : t = 0 := by omega
    refine LinearEquiv.ext fun ⟨x, c⟩ => ?_
    rw [hg', hε1, ht]
    simp
  · have hfix : (gen (1, 1) * gen (1, 0)) ((0, -1 / 2) + ((sl2Base ℚ).rho, 1 / 2)) =
        (0, -1 / 2) + ((sl2Base ℚ).rho, 1 / 2) := by
      rw [sl2_rho, LinearEquiv.mul_apply, show ((0 : ℚ), (-1 / 2 : ℚ)) + (1, 1 / 2) = (1, 0) by
        norm_num, gen_apply, gen_apply]
      norm_num
    have h1 := congrArg (fun g : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) => (g (0, 1)).1)
      (h (gen (1, 1) * gen (1, 0)) (mul_mem (Subgroup.subset_closure ⟨(1, 1), rfl⟩)
        (Subgroup.subset_closure ⟨(1, 0), rfl⟩)) hfix)
    norm_num [gen_apply] at h1

end AlcoveWideningRegularCharacter
