import Canon.Lemmas.Links3.Seifert.PillowcaseGroup
import Canon.Lemmas.Links3.Seifert.SymbolEquivalence
import Canon.Published3.Seifert.EulerNumber
import Canon.Published3.Seifert.SymbolEquivalence

/-!
# Tests for equivalent Seifert invariants

* The reversal changes the sign of the Euler number, is an involution and keeps normalised
  invariants normalised; the value on the Poincaré sphere.
* The two fibrations of the flat manifold have the same group, that of the torus bundle with the
  monodromy `-1`.
* Over bases of non-positive Euler characteristic, equivalent invariants are those of isomorphic
  fundamental groups.
-/

namespace Published3.Seifert.SymbolEquivalenceSanity

open Finset Manifold3

/-- Value. The Poincaré sphere, with the invariants `(-1; (2, 1), (3, 1), (5, 1))`, has for the
reversed orientation the invariants `(-2; (2, 1), (3, 2), (5, 4))`. -/
theorem reverseSymbol_poincare : reverseSymbol ⟨-1, true, 0, {(2, 1), (3, 1), (5, 1)}⟩ =
    ⟨-2, true, 0, {(2, 1), (3, 2), (5, 4)}⟩ :=
  rfl

/-- Property. The Euler number changes its sign. -/
theorem symbolEulerNumber_reverseSymbol (I : SeifertSymbol) (hI : ∀ x ∈ I.pairs, x.1 ≠ 0) :
    symbolEulerNumber (reverseSymbol I) = -symbolEulerNumber I := by
  have key : ∀ P : Multiset (ℕ × ℤ), (∀ x ∈ P, x.1 ≠ 0) →
      (P.map fun x => ((x.1 : ℚ) - x.2) / x.1).sum =
        P.card - (P.map fun x => (x.2 : ℚ) / x.1).sum := fun P => by
    induction P using Multiset.induction with
    | empty => simp
    | cons x P ih =>
      intro h
      have hx : (x.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (h x (Multiset.mem_cons_self x P))
      rw [Multiset.map_cons, Multiset.sum_cons, ih fun y hy => h y (Multiset.mem_cons_of_mem hy),
        Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, sub_div, div_self hx,
        Nat.cast_add_one]
      ring
  simp only [symbolEulerNumber, reverseSymbol, Multiset.map_map, Function.comp_def, Int.cast_sub,
    Int.cast_neg, Int.cast_natCast, key I.pairs hI]
  ring

/-- Property. Two reversals change nothing. -/
theorem reverseSymbol_reverseSymbol (I : SeifertSymbol) : reverseSymbol (reverseSymbol I) = I := by
  simp [reverseSymbol]

/-- Property. The reversed invariants are normalised if the given ones are. -/
theorem isNormalised_reverseSymbol {I : SeifertSymbol} (hI : I.IsNormalised) :
    (reverseSymbol I).IsNormalised := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨h0, h1, h2⟩ := hI y hy
  refine ⟨sub_pos.2 h1, sub_lt_self _ h0, ?_⟩
  have := h2.neg_right.add_mul_left_right 1
  rwa [mul_one, neg_add_eq_sub] at this

/-- Value. Both fibrations of the flat manifold have Euler number `0`. -/
theorem symbolEulerNumber_flat :
    symbolEulerNumber kleinBottleSymbol = 0 ∧ symbolEulerNumber pillowcaseSymbol = 0 := by
  constructor
  · simp [symbolEulerNumber, kleinBottleSymbol]
  · simp [symbolEulerNumber, pillowcaseSymbol]
    norm_num

/-- Property. Over bases of non-positive orbifold Euler characteristic, normalised invariants are
equivalent exactly when the fundamental groups of the manifolds are isomorphic. -/
theorem nonempty_mulEquiv_iff {ε ε' : Bool} {g g' r r' : ℕ} {b b' : ℤ} {p : Fin r → ℕ × ℤ}
    {q : Fin r' → ℕ × ℤ}
    (hp : (⟨b, ε, g, univ.val.map p⟩ : SeifertSymbol).IsNormalised)
    (hq : (⟨b', ε', g', univ.val.map q⟩ : SeifertSymbol).IsNormalised)
    (hg : ε = false → g ≠ 0) (hg' : ε' = false → g' ≠ 0)
    (hχ : (2 - g * cond ε 2 1 - ∑ i, (1 - ((p i).1 : ℚ)⁻¹)) ≤ 0)
    (hχ' : (2 - g' * cond ε' 2 1 - ∑ i, (1 - ((q i).1 : ℚ)⁻¹)) ≤ 0) :
    Nonempty (SeifertGroup ε g b p ≃* SeifertGroup ε' g' b' q) ↔
      IsEquivalentSymbol ⟨b, ε, g, univ.val.map p⟩ ⟨b', ε', g', univ.val.map q⟩ :=
  SymbolEquivalence.nonempty_mulEquiv_iff
    (fun i => (hp _ (Multiset.mem_map_of_mem p (mem_univ_val i))).imp id And.left)
    (fun i => (hq _ (Multiset.mem_map_of_mem q (mem_univ_val i))).imp id And.left) hg hg' hχ hχ'

/-- Example. The group with the presentation for the fibration over the Klein bottle is the group
`ℤ² ⋊ ℤ` of the torus bundle over the circle with the monodromy `-1`. -/
theorem nonempty_kleinBottleSymbol_mulEquiv {r : ℕ} (p : Fin r → ℕ × ℤ)
    (hp : univ.val.map p = kleinBottleSymbol.pairs) :
    Nonempty (SeifertGroup kleinBottleSymbol.orientableBase kleinBottleSymbol.genus
        kleinBottleSymbol.b p ≃*
      (Multiplicative ℤ × Multiplicative ℤ) ⋊[zpowersHom _ (MulEquiv.inv _)] Multiplicative ℤ) := by
  obtain rfl : r = 0 := by simpa [kleinBottleSymbol] using congrArg Multiset.card hp
  exact nonempty_kleinBottleGroup_mulEquiv p

/-- Example. The group with the presentation for the fibration over the sphere is the same. -/
theorem nonempty_pillowcaseSymbol_mulEquiv {r : ℕ} (p : Fin r → ℕ × ℤ)
    (hp : univ.val.map p = pillowcaseSymbol.pairs) :
    Nonempty (SeifertGroup pillowcaseSymbol.orientableBase pillowcaseSymbol.genus
        pillowcaseSymbol.b p ≃*
      (Multiplicative ℤ × Multiplicative ℤ) ⋊[zpowersHom _ (MulEquiv.inv _)] Multiplicative ℤ) := by
  have h2 : ∀ i, p i = (2, 1) := fun i => by
    have := Multiset.mem_map_of_mem p (mem_univ_val i)
    rw [hp] at this
    simpa [pillowcaseSymbol] using this
  obtain rfl : r = 4 := by simpa [pillowcaseSymbol] using congrArg Multiset.card hp
  exact nonempty_pillowcaseGroup_mulEquiv h2

/-- Example. The two fibrations of the flat manifold have equivalent invariants. -/
theorem isEquivalentSymbol_flat : IsEquivalentSymbol kleinBottleSymbol pillowcaseSymbol :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Non-example. The invariants of the 3-torus and of the flat manifold are not equivalent. -/
theorem not_isEquivalentSymbol_torus : ¬ IsEquivalentSymbol ⟨0, true, 1, 0⟩ kleinBottleSymbol := by
  simp [IsEquivalentSymbol, reverseSymbol, kleinBottleSymbol, pillowcaseSymbol]

end Published3.Seifert.SymbolEquivalenceSanity
