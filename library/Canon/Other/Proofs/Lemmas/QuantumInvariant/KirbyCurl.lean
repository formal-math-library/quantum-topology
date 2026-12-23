import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams

/-!
# The Kirby colour on the curls

The values of the curls in the colours `0` and `1`.
-/

noncomputable section

namespace Canon.LinkDiagram

open LaurentPolynomial

/-- Two colours on a positive curl. -/
theorem kirbyBracket_two_curl : curl.kirbyBracket 2 = 1 - T 3 * circleValue ^ 2 := by
  have := curl_subsingleton
  rw [kirbyBracket_two_of_subsingleton curl (curl.componentAt (⟨0, by decide⟩, true)),
    kauffmanBracket_cable_curl]
  ring

/-- Two colours on a negative curl. -/
theorem kirbyBracket_two_curl_mirror :
    curl.mirror.kirbyBracket 2 = 1 - T (-3) * circleValue ^ 2 := by
  have := curl_mirror_subsingleton
  rw [kirbyBracket_two_of_subsingleton curl.mirror
      (curl.mirror.componentAt (⟨0, by decide⟩, true)),
    kauffmanBracket_cable_curl_mirror]
  ring

theorem bracketQInt_two_eq : bracketQInt 2 = -circleValue := by
  rw [bracketQInt, circleValue, qInt, if_pos (by norm_num), show (2 : ℤ).natAbs = 2 from rfl, qNat,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [IsUnit.unit_spec]
  have h2 : ((isUnit_T (R := ℤ) 2).unit⁻¹ : ℤ[T;T⁻¹]ˣ).1 = T (-2) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; simp)
  rw [h2]
  ring

theorem selfWrithe_curl (x : curl.Component) : curl.selfWrithe x = 1 := by
  have := curl_subsingleton
  rw [selfWrithe, Finset.filter_true_of_mem fun c _ => ⟨Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩]
  decide +kernel

theorem selfWrithe_curl_mirror (x : curl.mirror.Component) : curl.mirror.selfWrithe x = -1 := by
  have := curl_mirror_subsingleton
  rw [selfWrithe, Finset.filter_true_of_mem fun c _ => ⟨Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩]
  decide +kernel

/-- A positive twist multiplies `V₁` by `q^(3/4)`: the value is `1 + q^(3/4) [2]²`. -/
theorem kirbyJones_three_curl : curl.kirbyJones 3 = 1 + T 3 * circleValue ^ 2 := by
  have := curl_subsingleton
  rw [kirbyJones_three_of_subsingleton curl (curl.componentAt (⟨0, by decide⟩, true)),
    kauffmanBracket_cable_curl, selfWrithe_curl, bracketQInt_two_eq]
  simp [Int.negOnePow_even 2 even_two]
  ring

/-- A negative twist multiplies `V₁` by `q^(-3/4)`. -/
theorem kirbyJones_three_curl_mirror :
    curl.mirror.kirbyJones 3 = 1 + T (-3) * circleValue ^ 2 := by
  have := curl_mirror_subsingleton
  rw [kirbyJones_three_of_subsingleton curl.mirror
      (curl.mirror.componentAt (⟨0, by decide⟩, true)),
    kauffmanBracket_cable_curl_mirror, selfWrithe_curl_mirror, bracketQInt_two_eq]
  simp
  ring

end Canon.LinkDiagram

end
