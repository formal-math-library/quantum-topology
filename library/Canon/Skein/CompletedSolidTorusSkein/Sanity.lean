/-
Tests and examples for the completed skein module of the solid torus.
-/
import Canon.Skein.CompletedSolidTorusSkein
import Canon.Lemmas.Skein.SolidTorusJonesWenzl

/-!
# Tests for `Skein.CompletedSolidTorusSkein`

Write `∅` for the class of the empty link in the skein module of the solid torus, `α` for the
core, the class of the longitude `(1, 0)_T`, and `S_c` for the Jones–Wenzl skein `S_c(α)`.

* The terms.  The formal sum `S_0 + S_1 + S_2 + …` is an element, and its terms are `∅`, `α`,
  `α² - ∅`, …, each the longitude applied to the one before minus the one before that.  The
  meridian `(0, 1)_T` of the boundary torus multiplies the `c`-th term of every formal sum by
  `-(t ^ (2 c + 2) + t ^ (-(2 c + 2)))`, the eigenvalue of the meridian on the closure of the
  `c`-th Jones–Wenzl idempotent.  The elements `S_c` form a basis of the skein module.
* The coefficients.  The `c`-th term of a formal sum is `z S_c` for exactly one complex number
  `z`, and sending a sequence `(z_c)` to the formal sum `∑ z_c S_c` is a linear isomorphism from
  the space of all complex sequences.
* The skein module.  The skein module of the solid torus embeds in the completed module, with
  `S_c` going to the formal sum with the single term `S_c`; its image consists of the formal sums
  with finitely many nonzero terms.
* What fails.  The embedding is not onto: `S_0 + S_1 + S_2 + …` is not in its image.  No formal
  sum has the term `α` at the index `0`, the term `α²` at the index `2`, or the term `α² - 2 ∅`
  at the index `2`.
-/

namespace Skein.CompletedSolidTorusSkeinSanity

open QuantumTorus LaurentModel Polynomial

noncomputable section

variable (t : ℂˣ)

/-! ### The terms -/

/-- **The formal sum of all the Jones–Wenzl skeins.**  There is an element of the completed
module whose terms are `S_0 = ∅`, the class of the empty link, `S_1 = α`, the core, and
`S_2 = α² - ∅`, and in which every further term is the longitude applied to the term before
minus the term before that: `S_(c + 2) = α S_(c + 1) - S_c`. -/
theorem exists_sum_jonesWenzl :
    ∃ x : CompletedSolidTorusSkein t,
      CompletedSolidTorusSkein.term t 0 x = SolidTorusSkein.mk ℂ t 1 ∧
      CompletedSolidTorusSkein.term t 1 x = SolidTorusSkein.mk ℂ t (threaded t detForm (1, 0)) ∧
      CompletedSolidTorusSkein.term t 2 x =
        SolidTorusSkein.mk ℂ t (threaded t detForm (1, 0) ^ 2 - 1) ∧
      ∀ c : ℕ, CompletedSolidTorusSkein.term t (c + 2) x =
        threaded t detForm (1, 0) • CompletedSolidTorusSkein.term t (c + 1) x -
          CompletedSolidTorusSkein.term t c x := by
  refine ⟨fun c => ⟨_, Submodule.mem_span_singleton_self _⟩, ?_, ?_, ?_, fun c => ?_⟩
  · change SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0))
      (Chebyshev.S ℂ ((0 : ℕ) : ℤ))) = _
    rw [Nat.cast_zero, Chebyshev.S_zero, map_one]
  · change SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0))
      (Chebyshev.S ℂ ((1 : ℕ) : ℤ))) = _
    rw [Nat.cast_one, Chebyshev.S_one, aeval_X]
  · change SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0))
      (Chebyshev.S ℂ ((2 : ℕ) : ℤ))) = _
    rw [Nat.cast_two, Chebyshev.S_two, map_sub, map_pow, aeval_X, map_one]
  · change SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0))
        (Chebyshev.S ℂ ((c + 2 : ℕ) : ℤ))) =
      threaded t detForm (1, 0) • SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0))
        (Chebyshev.S ℂ ((c + 1 : ℕ) : ℤ))) -
      SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ (c : ℤ)))
    rw [show ((c + 2 : ℕ) : ℤ) = (c : ℤ) + 2 by push_cast; ring,
      show ((c + 1 : ℕ) : ℤ) = (c : ℤ) + 1 by push_cast; ring, Chebyshev.S_add_two, map_sub,
      map_mul, aeval_X, map_sub, ← smul_eq_mul, map_smul]

/-- **Every term is a multiple of its Jones–Wenzl skein.**  The `c`-th term of an element of
the completed module is `z S_c` for some complex number `z`. -/
theorem exists_term_eq_smul (x : CompletedSolidTorusSkein t) (c : ℕ) :
    ∃ z : ℂ, CompletedSolidTorusSkein.term t c x =
      z • SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ c)) := by
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (x c).2
  exact ⟨z, hz.symm⟩

/-- **The meridian acts on the `c`-th term as on the `c`-th Jones–Wenzl idempotent.**  For every
element `x` of the completed module and every `c`, the meridian `(0, 1)_T` of the boundary torus
sends the term `x_c` to its multiple by `-(t ^ (2 c + 2) + t ^ (-(2 c + 2)))`. -/
theorem meridian_smul_term (x : CompletedSolidTorusSkein t) (c : ℕ) :
    threaded t detForm (0, 1) • CompletedSolidTorusSkein.term t c x =
      (-((t : ℂ) ^ (2 * c + 2) + ((t⁻¹ : ℂˣ) : ℂ) ^ (2 * c + 2))) •
        CompletedSolidTorusSkein.term t c x := by
  obtain ⟨z, hz⟩ := exists_term_eq_smul t x c
  rw [hz, smul_algebra_smul_comm, smul_comm _ z]
  exact congrArg (z • ·) (meridian_smul_solidTorusClass_aeval_chebyshevS ℂ t c)

/-- **The Jones–Wenzl skeins form a basis of the skein module of the solid torus**: there is a
basis of the skein module, indexed by the natural numbers, whose `c`-th vector is `S_c`. -/
theorem exists_basis_jonesWenzl :
    ∃ b : Module.Basis ℕ ℂ (SolidTorusSkein ℂ t), ∀ c : ℕ,
      b c = SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ c)) :=
  ⟨Module.Basis.mk (linearIndependent_solidTorusClass_aeval_chebyshevS ℂ t)
    (span_solidTorusClass_aeval_chebyshevS ℂ t).ge, fun c => by
      rw [Module.Basis.mk_apply]
      rfl⟩

/-! ### The coefficients -/

/-- **Every term has exactly one coefficient.**  The `c`-th term of an element of the completed
module is `z S_c` for exactly one complex number `z`. -/
theorem existsUnique_coefficient (x : CompletedSolidTorusSkein t) (c : ℕ) :
    ∃! z : ℂ, CompletedSolidTorusSkein.term t c x =
      z • SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ c)) := by
  obtain ⟨z, hz⟩ := exists_term_eq_smul t x c
  refine ⟨z, hz, fun w hw => ?_⟩
  have h : (w - z) • SolidTorusSkein.mk ℂ t
      (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ c)) = 0 := by
    rw [sub_smul, ← hw, hz, sub_self]
  rcases smul_eq_zero.1 h with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 (solidTorusClass_aeval_chebyshevS_ne_zero ℂ t c)

/-- **The completed module is the space of all sequences of coefficients.**  There is a linear
isomorphism from the space of all sequences of complex numbers onto the completed module which
sends a sequence `(z_c)` to the formal sum `∑ z_c S_c`, the element with the terms `z_c S_c`. -/
theorem exists_linearEquiv_coefficients :
    ∃ e : (ℕ → ℂ) ≃ₗ[ℂ] CompletedSolidTorusSkein t, ∀ (z : ℕ → ℂ) (c : ℕ),
      CompletedSolidTorusSkein.term t c (e z) =
        z c • SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ c)) :=
  ⟨LinearEquiv.piCongrRight fun c : ℕ =>
    LinearEquiv.toSpanNonzeroSingleton ℂ (SolidTorusSkein ℂ t)
      (SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ c)))
      (solidTorusClass_aeval_chebyshevS_ne_zero ℂ t c), fun _ _ => rfl⟩

/-! ### The skein module inside the completed module -/

/-- **The skein module is the space of the finite formal sums.**  There is an injective linear
map from the skein module of the solid torus to the completed module which sends `S_c` to the
formal sum with the single term `S_c`; its image consists of the elements with finitely many
nonzero terms, and it is not onto. -/
theorem exists_injective_linearMap :
    ∃ ι : SolidTorusSkein ℂ t →ₗ[ℂ] CompletedSolidTorusSkein t,
      Function.Injective ι ∧
      (∀ c c' : ℕ,
        CompletedSolidTorusSkein.term t c'
            (ι (SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ c)))) =
          if c' = c then
            SolidTorusSkein.mk ℂ t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ c))
          else 0) ∧
      (∀ y : CompletedSolidTorusSkein t,
        y ∈ Set.range ι ↔ {c : ℕ | CompletedSolidTorusSkein.term t c y ≠ 0}.Finite) ∧
      ¬ Function.Surjective ι := by
  obtain ⟨b, hb⟩ := exists_basis_jonesWenzl t
  obtain ⟨e, he⟩ := exists_linearEquiv_coefficients t
  have hne := solidTorusClass_aeval_chebyshevS_ne_zero ℂ t
  have hι : ∀ (x : SolidTorusSkein ℂ t) (c : ℕ),
      CompletedSolidTorusSkein.term t c (e (⇑(b.repr x))) =
        b.repr x c • SolidTorusSkein.mk ℂ t
          (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ c)) := fun x c => he _ c
  have hzero : ∀ (z : ℕ → ℂ) (c : ℕ), CompletedSolidTorusSkein.term t c (e z) ≠ 0 ↔ z c ≠ 0 := by
    intro z c
    rw [he, Ne, smul_eq_zero, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, hne c⟩⟩
  have hrange : ∀ y : CompletedSolidTorusSkein t,
      y ∈ Set.range (e.toLinearMap ∘ₗ (Finsupp.lcoeFun : (ℕ →₀ ℂ) →ₗ[ℂ] ℕ → ℂ) ∘ₗ
        b.repr.toLinearMap) ↔ {c : ℕ | CompletedSolidTorusSkein.term t c y ≠ 0}.Finite := by
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      refine (b.repr x).support.finite_toSet.subset fun c hc => ?_
      exact Finsupp.mem_support_iff.2 ((hzero _ c).1 hc)
    · intro hfin
      have hsupp : (Function.support (e.symm y)).Finite := by
        refine hfin.subset fun c hc => ?_
        have h := (hzero (e.symm y) c).2 hc
        rwa [e.apply_symm_apply] at h
      refine ⟨b.repr.symm (Finsupp.ofSupportFinite (e.symm y) hsupp), ?_⟩
      change e (⇑(b.repr (b.repr.symm (Finsupp.ofSupportFinite (e.symm y) hsupp)))) = y
      rw [b.repr.apply_symm_apply, Finsupp.ofSupportFinite_coe, e.apply_symm_apply]
  refine ⟨e.toLinearMap ∘ₗ (Finsupp.lcoeFun : (ℕ →₀ ℂ) →ₗ[ℂ] ℕ → ℂ) ∘ₗ b.repr.toLinearMap,
    e.injective.comp (DFunLike.coe_injective.comp b.repr.injective), fun c c' => ?_, hrange,
    fun hsurj => ?_⟩
  · change CompletedSolidTorusSkein.term t c' (e (⇑(b.repr _))) = _
    rw [hι, ← hb c, b.repr_self, Finsupp.single_apply]
    by_cases h : c' = c
    · subst h
      rw [if_pos rfl, if_pos rfl, one_smul, hb]
    · rw [if_neg (Ne.symm h), if_neg h, zero_smul]
  · have h1 := (hrange (e fun _ => 1)).1 (hsurj _)
    refine Set.infinite_univ (h1.subset fun c _ => ?_)
    exact (hzero _ c).2 one_ne_zero

/-! ### What fails -/

/-- The term at the index `0` is a multiple of the empty link: no element of the completed
module has the core `α` as this term. -/
theorem not_exists_term_zero_eq_core :
    ¬ ∃ x : CompletedSolidTorusSkein t,
      CompletedSolidTorusSkein.term t 0 x = SolidTorusSkein.mk ℂ t (threaded t detForm (1, 0)) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, hz⟩ := exists_term_eq_smul t x 0
  rw [hx, Nat.cast_zero, Chebyshev.S_zero, map_one] at hz
  exact solidTorusClass_longitude_ne_smul ℂ t z hz

/-- The term at the index `2` is a multiple of `S_2 = α² - ∅`: no element of the completed module
has the square `α²` of the core as this term. -/
theorem not_exists_term_two_eq_sq :
    ¬ ∃ x : CompletedSolidTorusSkein t,
      CompletedSolidTorusSkein.term t 2 x = SolidTorusSkein.mk ℂ t (threaded t detForm (1, 0) ^ 2) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, hz⟩ := exists_term_eq_smul t x 2
  rw [hx] at hz
  have h := congrArg (solidTorusToLaurent ℂ t) hz
  rw [map_smul] at h
  change toLaurent t (threaded t detForm (1, 0) ^ 2) =
    z • toLaurent t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ ((2 : ℕ) : ℤ))) at h
  rw [toLaurent_aeval_chebyshevS, pow_two, toLaurent_mul, toLaurent_longitude,
    rep_longitude_anti] at h
  have h1 := congrArg (fun f : ℤ →₀ ℂ => f 1) h
  norm_num [anti, Finsupp.single_apply] at h1

/-- Nor has any element the term `α² - 2 ∅` at the index `2`, the polynomial of the other
Chebyshev family in the core. -/
theorem not_exists_term_two_eq_sq_sub_two :
    ¬ ∃ x : CompletedSolidTorusSkein t,
      CompletedSolidTorusSkein.term t 2 x =
        SolidTorusSkein.mk ℂ t (threaded t detForm (1, 0) ^ 2 - 2) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, hz⟩ := exists_term_eq_smul t x 2
  rw [hx] at hz
  have h := congrArg (solidTorusToLaurent ℂ t) hz
  rw [map_smul] at h
  change toLaurent t (threaded t detForm (1, 0) ^ 2 - 2) =
    z • toLaurent t (aeval (threaded t detForm (1, 0)) (Chebyshev.S ℂ ((2 : ℕ) : ℤ))) at h
  have h2 : (2 : symmetricSubalgebra t detForm) = algebraMap ℂ _ 2 := (map_ofNat _ 2).symm
  rw [toLaurent_aeval_chebyshevS, map_sub, pow_two, toLaurent_mul, toLaurent_longitude,
    rep_longitude_anti, h2, toLaurent_algebraMap] at h
  have h1 := congrArg (fun f : ℤ →₀ ℂ => f 1) h
  norm_num [anti, Finsupp.single_apply] at h1

end

end Skein.CompletedSolidTorusSkeinSanity
