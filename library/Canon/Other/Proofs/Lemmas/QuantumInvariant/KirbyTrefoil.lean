import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyCurl

/-!
# The Kirby colour on the trefoil

The inertia indices of the trefoil diagram of writhe three and its values in the colours `0` and
`1`, in general and at a twelfth root of unity.
-/

noncomputable section

namespace Canon.LinkDiagram

open LaurentPolynomial

theorem trefoil_subsingleton : Subsingleton trefoil.Component :=
  Fintype.card_le_one_iff_subsingleton.mp (by decide +kernel)

theorem doubledLinkingMatrix_trefoil : ∀ x y, trefoil.doubledLinkingMatrix x y = (6 : ℤ) := by
  rintro (s | i) (t | j) <;> first | exact i.elim0 | exact j.elim0 | skip
  rw [doubledLinkingMatrix_inl]
  revert s t; decide +kernel

/-- The blackboard framing of the trefoil diagram is three. -/
theorem indices_trefoil : trefoil.positiveIndex = 1 ∧ trefoil.negativeIndex = 0 := by
  have := trefoil_subsingleton
  have hc : Fintype.card trefoil.Component = 1 := by decide +kernel
  have h : trefoil.doubledLinkingMatrix = Matrix.diagonal fun _ => 6 := by
    ext x y; rw [doubledLinkingMatrix_trefoil, Subsingleton.elim x y, Matrix.diagonal_apply_eq]
  obtain ⟨h1, h2⟩ := indices_of_diagonal h
  simp [h1, h2, hc]

theorem selfWrithe_trefoil (x : trefoil.Component) : trefoil.selfWrithe x = 3 := by
  have := trefoil_subsingleton
  rw [selfWrithe, Finset.filter_true_of_mem fun c _ => ⟨Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩]
  decide +kernel

theorem kauffmanBracket_cable_trefoil :
    (trefoil.cable fun _ => 1).kauffmanBracket = (T (-7) - T (-3) - T 5) * circleValue := by
  rw [← coloredBracket_one, coloredBracket_one_eq_kauffmanBracket, kauffmanBracket_trefoil]

/-- Two colours on the trefoil. -/
theorem kirbyBracket_two_trefoil :
    trefoil.kirbyBracket 2 = 1 + circleValue ^ 2 * (T (-7) - T (-3) - T 5) := by
  have := trefoil_subsingleton
  rw [kirbyBracket_two_of_subsingleton trefoil (trefoil.componentAt (⟨0, by decide⟩, true)),
    kauffmanBracket_cable_trefoil]
  ring

/-- The same in the normalisation of `τ_ζ`. -/
theorem kirbyJones_three_trefoil :
    trefoil.kirbyJones 3 = 1 - circleValue ^ 2 * (T (-7) - T (-3) - T 5) := by
  have := trefoil_subsingleton
  rw [kirbyJones_three_of_subsingleton trefoil (trefoil.componentAt (⟨0, by decide⟩, true)),
    kauffmanBracket_cable_trefoil, selfWrithe_trefoil, bracketQInt_two_eq]
  simp [Int.negOnePow_even 4 (by decide)]
  ring

variable {a : ℂˣ}

theorem twelfth_root_relation (ha : IsPrimitiveRoot (a : ℂ) 12) :
    (a : ℂ) ^ 4 - (a : ℂ) ^ 2 + 1 = 0 := by
  have h6 : (a : ℂ) ^ 6 = -1 := (ha.pow (by norm_num) (by norm_num)).eq_neg_one_of_two_right
  have : ((a : ℂ) ^ 2 + 1) * ((a : ℂ) ^ 4 - (a : ℂ) ^ 2 + 1) = 0 := by linear_combination h6
  refine (mul_eq_zero.mp this).resolve_left fun h => ?_
  exact ha.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by norm_num)
    (by linear_combination ((a : ℂ) ^ 2 - 1) * h)

/-- At a twelfth root the trefoil gives `1 ± a³` and the curl `1 ∓ a³`. -/
theorem bracketEval_twelfth (ha : IsPrimitiveRoot (a : ℂ) 12) :
    bracketEval a (trefoil.kirbyBracket 2) = 1 + (a : ℂ) ^ 3 ∧
      bracketEval a (curl.kirbyBracket 2) = 1 - (a : ℂ) ^ 3 ∧
      bracketEval a (trefoil.kirbyJones 3) = 1 - (a : ℂ) ^ 3 ∧
      bracketEval a (curl.kirbyJones 3) = 1 + (a : ℂ) ^ 3 := by
  have h := twelfth_root_relation ha
  have h0 := a.ne_zero
  rw [kirbyBracket_two_trefoil, kirbyBracket_two_curl, kirbyJones_three_trefoil,
    kirbyJones_three_curl]
  simp only [map_add, map_sub, map_mul, map_one, map_pow, bracketEval_T, bracketEval_circleValue,
    zpow_neg, zpow_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp; grobner)

theorem sq_cube_of_twelfth (ha : IsPrimitiveRoot (a : ℂ) 12) : ((a : ℂ) ^ 3) ^ 2 = -1 := by
  rw [← pow_mul]
  exact (ha.pow (by norm_num) (by norm_num)).eq_neg_one_of_two_right

theorem one_add_cube_ne_zero (ha : IsPrimitiveRoot (a : ℂ) 12) :
    1 + (a : ℂ) ^ 3 ≠ 0 ∧ 1 - (a : ℂ) ^ 3 ≠ 0 := by
  have h := sq_cube_of_twelfth ha
  constructor
  · intro h0
    have : (2 : ℂ) = 0 := by linear_combination h - ((a : ℂ) ^ 3 - 1) * h0
    norm_num at this
  · intro h0
    have : (2 : ℂ) = 0 := by linear_combination h + ((a : ℂ) ^ 3 + 1) * h0
    norm_num at this

end Canon.LinkDiagram

end
