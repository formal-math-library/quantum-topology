import Canon.RingTheory.AdicCompletion.Map
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Localization.Defs

noncomputable section

universe u

namespace AdicCompletionMapSanity

/-- `(2) ^ (2n) ≤ (4) ^ n` in `ℤ`. -/
theorem span_two_pow_le_span_four_pow (n : ℕ) :
    (Ideal.span {(2 : ℤ)}) ^ (2 * n) ≤ (Ideal.span {(4 : ℤ)}) ^ n := by
  rw [pow_mul, Ideal.span_singleton_pow (2 : ℤ) 2]
  norm_num

/-- The same, as the continuity condition for `id : ℤ → ℤ` at level `n`. -/
theorem span_two_pow_le_comap_id (n : ℕ) :
    (Ideal.span {(2 : ℤ)}) ^ (2 * n) ≤ ((Ideal.span {(4 : ℤ)}) ^ n).comap (AlgHom.id ℤ ℤ) := by
  intro x hx
  simpa only [Ideal.comap_idₐ] using span_two_pow_le_span_four_pow n hx

/-- The class of `2` in `ℤ ⧸ (4) ^ 1` is not zero. -/
theorem mk_two_ne_zero :
    Ideal.Quotient.mk ((Ideal.span {(4 : ℤ)}) ^ 1) 2 ≠ 0 := by
  rw [pow_one, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  decide

/-- `4 ∈ powers 2` in `ℤ`. -/
theorem four_mem_powers_two : (4 : ℤ) ∈ Submonoid.powers (2 : ℤ) :=
  ⟨2, by norm_num⟩

/-- `powers 4 ≤ comap id (powers 2)` in `ℤ`, for Mathlib's `IsLocalization.map`. -/
theorem powers_four_le_comap_ringHomId :
    Submonoid.powers (4 : ℤ) ≤ (Submonoid.powers (2 : ℤ)).comap (RingHom.id ℤ) :=
  Submonoid.powers_le.mpr four_mem_powers_two

section Adic

/-- The continuity hypothesis for `id : ℤ → ℤ`, `(2)` to `(4)`. -/
theorem id_two_four :
    ∀ n, ∃ m, (Ideal.span {(2 : ℤ)}) ^ m ≤ ((Ideal.span {(4 : ℤ)}) ^ n).comap (AlgHom.id ℤ ℤ) :=
  fun n => ⟨2 * n, span_two_pow_le_comap_id n⟩

variable {B : Type u} [CommRing B] {S S' : Type u} [CommRing S] [Algebra B S] [CommRing S']
  [Algebra B S'] {I : Ideal S} {I' : Ideal S'}

/-- Independence of the chosen level: the level-`n` component of the completion map is computed
from ANY level `m` with `I ^ m ↦ I' ^ n`, and is the map `S ⧸ I ^ m → S' ⧸ I' ^ n` induced by `f`
(Mathlib's `Ideal.quotientMapₐ`). Catches a level map not tied to `f` (only compatible, or a
bare choice whose value matters).
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHomLevel_eq_quotientMapₐ (f : S →ₐ[B] S')
    (h : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f) (n m : ℕ) (hm : I ^ m ≤ (I' ^ n).comap f)
    (z : AdicCompletion I S) :
    AdicCompletion.mapAlgHomLevel f h n z =
      Ideal.quotientMapₐ (I' ^ n) f hm (AdicCompletion.evalₐ I m z) := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ I (max (h n).choose m) z)
  have e₁ := AdicCompletion.factor_evalₐ (le_max_left (h n).choose m) z
  have e₂ := AdicCompletion.factor_evalₐ (le_max_right (h n).choose m) z
  rw [← hs, Ideal.Quotient.factor_mk] at e₁ e₂
  simp only [AdicCompletion.mapAlgHomLevel, AlgHom.coe_comp, Function.comp_apply,
    AlgHom.coe_restrictScalars', ← e₁, ← e₂, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]

/-- For `f = id` of `ℤ`, `I = (2)`, `I' = (4)`, the level-1 component sends the
image of `2` to the class of `2` in `ℤ ⧸ 4` (nonzero, see `mapAlgHomLevel_int_of_two_ne_zero`).
Catches a level map that forgets `f` or reads the wrong level.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHomLevel_int_of_two :
    AdicCompletion.mapAlgHomLevel (AlgHom.id ℤ ℤ) id_two_four 1
        (AdicCompletion.of (Ideal.span {(2 : ℤ)}) ℤ 2) =
      Ideal.Quotient.mk ((Ideal.span {(4 : ℤ)}) ^ 1) 2 := by
  simp only [AdicCompletion.mapAlgHomLevel, AlgHom.coe_comp, Function.comp_apply,
    AlgHom.coe_restrictScalars', AdicCompletion.evalₐ_of, Ideal.quotient_map_mkₐ,
    Ideal.Quotient.mkₐ_eq_mk, AlgHom.coe_id, id_eq]

/-- Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHomLevel_int_of_two_ne_zero :
    AdicCompletion.mapAlgHomLevel (AlgHom.id ℤ ℤ) id_two_four 1
      (AdicCompletion.of (Ideal.span {(2 : ℤ)}) ℤ 2) ≠ 0 := by
  rw [mapAlgHomLevel_int_of_two]
  exact mk_two_ne_zero

/-- Test for the completion map: on `ℤ`, `(2)` to `(4)`, it sends the image of `2` to
the image of `2`. Catches a completion map not built from the level maps of `f`.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_int_of_two :
    AdicCompletion.mapAlgHom (AlgHom.id ℤ ℤ) id_two_four
        (AdicCompletion.of (Ideal.span {(2 : ℤ)}) ℤ 2) =
      AdicCompletion.of (Ideal.span {(4 : ℤ)}) ℤ 2 :=
  AdicCompletion.ext_evalₐ fun n => by
    rw [AdicCompletion.mapAlgHom, AdicCompletion.evalₐ_liftAlgHom,
      mapAlgHomLevel_eq_quotientMapₐ _ _ n _ (span_two_pow_le_comap_id n),
      AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Ideal.quotient_map_mkₐ]
    rfl

/-- Characterisation on every element of `ℤ₂`, not only on the image of `ℤ`: level `1` of the
completion map is the reduction `ℤ ⧸ 2 ^ 2 → ℤ ⧸ 4` of level `2`. Catches a map that agrees with
`f` on `S` but is not continuous (not computed levelwise).
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem evalₐ_mapAlgHom_int (z : AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ) :
    AdicCompletion.evalₐ (Ideal.span {(4 : ℤ)}) 1
        (AdicCompletion.mapAlgHom (AlgHom.id ℤ ℤ) id_two_four z) =
      Ideal.quotientMapₐ _ (AlgHom.id ℤ ℤ) (span_two_pow_le_comap_id 1)
        (AdicCompletion.evalₐ (Ideal.span {(2 : ℤ)}) (2 * 1) z) := by
  rw [AdicCompletion.mapAlgHom, AdicCompletion.evalₐ_liftAlgHom]
  exact mapAlgHomLevel_eq_quotientMapₐ _ _ 1 _ _ z

/-- Agreement with Mathlib's `AdicCompletion.liftAlgHom`: the completion map is
the lift of the compatible family of level maps.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_int_eq_liftAlgHom :
    AdicCompletion.mapAlgHom (AlgHom.id ℤ ℤ) id_two_four =
      AdicCompletion.liftAlgHom (Ideal.span {(4 : ℤ)})
        (AdicCompletion.mapAlgHomLevel (AlgHom.id ℤ ℤ) id_two_four)
        (AdicCompletion.mapAlgHomLevel_compat (AlgHom.id ℤ ℤ) id_two_four) :=
  rfl

/-- Agreement with Mathlib's `Ideal.quotientMap` (the ring map underlying `Ideal.quotientMapₐ`):
the level-`n` component of the completion map is `Ideal.quotientMap (I' ^ n) f` applied to level
`m`, for any `m` with `I ^ m ↦ I' ^ n`.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHomLevel_eq_quotientMap {B₀ : Type u} [CommRing B₀] {S₀ S₁ : Type u}
    [CommRing S₀] [Algebra B₀ S₀] [CommRing S₁] [Algebra B₀ S₁] {I₀ : Ideal S₀}
    {I₁ : Ideal S₁} (f : S₀ →ₐ[B₀] S₁) (h : ∀ n, ∃ m, I₀ ^ m ≤ (I₁ ^ n).comap f) (n m : ℕ)
    (hm : I₀ ^ m ≤ (I₁ ^ n).comap f) (z : AdicCompletion I₀ S₀) :
    AdicCompletion.mapAlgHomLevel f h n z =
      Ideal.quotientMap (I₁ ^ n) (f : S₀ →+* S₁) hm (AdicCompletion.evalₐ I₀ m z) :=
  mapAlgHomLevel_eq_quotientMapₐ f h n m hm z

/-- The `ℤ`-algebra map `X ↦ X ^ 2` of `ℤ[X]`: not the identity, and continuous for the
`(X)`-adic topology on both sides. -/
abbrev squareX : Polynomial ℤ →ₐ[ℤ] Polynomial ℤ :=
  Polynomial.aeval (Polynomial.X ^ 2)

/-- `X ↦ X ^ 2` carries `(X) ^ n` into `(X) ^ n`. -/
theorem span_X_pow_le_comap_squareX (n : ℕ) :
    (Ideal.span {(Polynomial.X : Polynomial ℤ)}) ^ n ≤
      ((Ideal.span {(Polynomial.X : Polynomial ℤ)}) ^ n).comap squareX := by
  rw [Ideal.span_singleton_pow, ← Ideal.map_le_iff_le_comap, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_le_span_singleton]
  simp only [squareX, map_pow, Polynomial.aeval_X, ← pow_mul]
  exact pow_dvd_pow _ (by omega)

/-- The continuity hypothesis for `X ↦ X ^ 2`, `(X)` to `(X)`. -/
theorem squareX_continuous :
    ∀ n, ∃ m, (Ideal.span {(Polynomial.X : Polynomial ℤ)}) ^ m ≤
      ((Ideal.span {(Polynomial.X : Polynomial ℤ)}) ^ n).comap squareX :=
  fun n => ⟨n, span_X_pow_le_comap_squareX n⟩

/-- At a non-degenerate point: for `f : X ↦ X ^ 2` of `ℤ[X]` (not the identity) and
`I = I' = (X)`, the completion map sends the image of `X` to the image of `X ^ 2`.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_squareX_of_X :
    AdicCompletion.mapAlgHom squareX squareX_continuous
        (AdicCompletion.of (Ideal.span {(Polynomial.X : Polynomial ℤ)}) (Polynomial ℤ)
          Polynomial.X) =
      AdicCompletion.of (Ideal.span {(Polynomial.X : Polynomial ℤ)}) (Polynomial ℤ)
        (Polynomial.X ^ 2) := by
  rw [AdicCompletion.mapAlgHom_of]
  simp only [squareX, Polynomial.aeval_X]

/-- That value is not the identity's: the images of `X ^ 2` and `X` in the `(X)`-adic completion
of `ℤ[X]` differ at level `2`, since `X ^ 2` does not divide `X`.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_squareX_of_X_ne :
    AdicCompletion.mapAlgHom squareX squareX_continuous
        (AdicCompletion.of (Ideal.span {(Polynomial.X : Polynomial ℤ)}) (Polynomial ℤ)
          Polynomial.X) ≠
      AdicCompletion.of (Ideal.span {(Polynomial.X : Polynomial ℤ)}) (Polynomial ℤ)
        Polynomial.X := by
  rw [mapAlgHom_squareX_of_X]
  intro heq
  have h2 := DFunLike.congr_arg
    (AdicCompletion.evalₐ (Ideal.span {(Polynomial.X : Polynomial ℤ)}) 2) heq
  rw [AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Ideal.Quotient.eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  have h3 : (Polynomial.X : Polynomial ℤ) ^ 2 ∣ Polynomial.X := by
    simpa using dvd_sub (dvd_refl _) h2
  obtain ⟨c, hc⟩ := h3
  have h4 := congrArg (fun p : Polynomial ℤ => p.coeff 1) hc
  simp [Polynomial.coeff_X_pow_mul'] at h4

end Adic

section Loc

/-- `powers 4 ≤ comap id (powers 2)` in `ℤ`. -/
theorem powers_four_le : Submonoid.powers (4 : ℤ) ≤
    (Submonoid.powers (2 : ℤ)).comap (AlgHom.id ℤ ℤ) :=
  Submonoid.powers_le.mpr four_mem_powers_two

/-- For `g = id` of `ℤ`, `M = powers 4`, `N = powers 2`, the map sends `1/4` to
`(1/2)·(1/2)`. Catches a map that is not `a/m ↦ g(a)/g(m)`.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_int_inv_four :
    Localization.mapAlgHom (AlgHom.id ℤ ℤ) powers_four_le
        (Localization.mk 1 ⟨4, Submonoid.mem_powers 4⟩) =
      Localization.mk 1 ⟨2, Submonoid.mem_powers 2⟩ *
        Localization.mk 1 ⟨2, Submonoid.mem_powers 2⟩ := by
  have e : ∀ x, Localization.mapAlgHom (AlgHom.id ℤ ℤ) powers_four_le x =
      IsLocalization.map (S := Localization (Submonoid.powers (4 : ℤ)))
        (Localization (Submonoid.powers (2 : ℤ))) (RingHom.id ℤ)
        powers_four_le_comap_ringHomId x := fun _ => rfl
  rw [e, Localization.mk_mul, Localization.mk_eq_mk', Localization.mk_eq_mk',
    IsLocalization.map_mk']
  congr 1

/-- The `ℤ`-algebra map `X ↦ X + 1` of `ℤ[X]`. -/
abbrev shiftX : Polynomial ℤ →ₐ[ℤ] Polynomial ℤ :=
  Polynomial.aeval (Polynomial.X + 1)

/-- `a/1 ↦ g(a)/1` on `ℤ[X]` with `M = N = ⊥` and `g : X ↦ X + 1`: `X/1 ↦ (X+1)/1`.
Here the localization has non-identity endomorphisms, so a map not determined by `g` (the
identity, or any `B`-algebra map) is caught.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_polynomial_X :
    Localization.mapAlgHom (M := (⊥ : Submonoid (Polynomial ℤ))) (N := ⊥) shiftX bot_le
        (algebraMap (Polynomial ℤ) _ Polynomial.X) =
      algebraMap (Polynomial ℤ) (Localization (⊥ : Submonoid (Polynomial ℤ)))
        (Polynomial.X + 1) := by
  have e : ∀ x, Localization.mapAlgHom (M := (⊥ : Submonoid (Polynomial ℤ))) (N := ⊥) shiftX
      bot_le x = IsLocalization.map (M := ⊥) (T := ⊥)
        (S := Localization (⊥ : Submonoid (Polynomial ℤ)))
        (Localization (⊥ : Submonoid (Polynomial ℤ))) (shiftX : Polynomial ℤ →+* Polynomial ℤ)
        bot_le x := fun _ => rfl
  rw [e, IsLocalization.map_eq]
  simp only [shiftX, RingHom.coe_coe, Polynomial.aeval_X, map_add, map_one]

/-- Agreement with Mathlib's `IsLocalization.map`: the underlying ring map is
`IsLocalization.map`.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_int_eq_isLocalizationMap :
    (Localization.mapAlgHom (AlgHom.id ℤ ℤ) powers_four_le :
        Localization (Submonoid.powers (4 : ℤ)) →+* Localization (Submonoid.powers (2 : ℤ))) =
      IsLocalization.map (S := Localization (Submonoid.powers (4 : ℤ)))
        (Localization (Submonoid.powers (2 : ℤ))) (RingHom.id ℤ) powers_four_le_comap_ringHomId :=
  rfl

end Loc

end AdicCompletionMapSanity

