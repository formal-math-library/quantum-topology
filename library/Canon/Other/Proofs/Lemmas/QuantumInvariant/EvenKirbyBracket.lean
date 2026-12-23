import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMirror
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyNorm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CurlCableBrackets

/-!
# The Kirby colour of even colours on small diagrams

On the flat unknot the even colours give `∑ [2i+1]²`, which is `-r / (A² - A⁻²)²` at a primitive
`2r`-th root of unity for odd `r`; at `r = 5` the curls are computed from their two-fold cables.
-/

noncomputable section

namespace Canon.LinkDiagram

open LaurentPolynomial Finset

theorem evenKirbyBracket_circles_zero (r : ℕ) : (circles 0).evenKirbyBracket r = 1 := by
  have := isEmpty_component_circles_zero
  rw [evenKirbyBracket, Fintype.sum_subsingleton _ isEmptyElim]
  simp [coloredBracket_of_numCrossings_eq_zero (circles 0) rfl]

theorem evenKirbyBracket_three (D : LinkDiagram) : D.evenKirbyBracket 3 = 1 := by
  have : Subsingleton (Fin ((3 - 1) / 2)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [evenKirbyBracket, Fintype.sum_subsingleton _ fun _ => (⟨0, by norm_num⟩ : Fin ((3 - 1) / 2))]
  simp [unknotColourValue_zero, coloredBracket_zero, kauffmanBracket_cable_zero]

theorem evenKirbyBracket_circles (n r : ℕ) :
    (circles n).evenKirbyBracket r =
      (∑ i ∈ range ((r - 1) / 2), unknotColourValue (2 * i) ^ 2) ^
        Fintype.card (circles n).Component := by
  have h : ∀ c : (circles n).Component → Fin ((r - 1) / 2),
      (∏ i, unknotColourValue (2 * c i)) *
          (circles n).coloredBracket (fun i => 2 * ((c i : ℕ) : ℤ)) =
        ∏ i, unknotColourValue (2 * c i) ^ 2 := fun c => by
    rw [coloredBracket_of_numCrossings_eq_zero (circles n) rfl, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [unknotColourValue, sq, ← Polynomial.eval_map, Polynomial.Chebyshev.map_S]
  rw [evenKirbyBracket, Finset.sum_congr rfl fun c _ => h c, ← Fintype.prod_sum
    (fun (_ : (circles n).Component) (j : Fin ((r - 1) / 2)) => unknotColourValue (2 * j) ^ 2),
    Finset.prod_const, Finset.card_univ,
    Fin.sum_univ_eq_sum_range (fun i => unknotColourValue (2 * i) ^ 2)]

theorem evenKirbyBracket_five_of_subsingleton (D : LinkDiagram) [Subsingleton D.Component]
    (x : D.Component) :
    D.evenKirbyBracket 5 =
      1 + (circleValue ^ 2 - 1) * ((D.cable fun _ => 2).kauffmanBracket - 1) := by
  let _ : Unique D.Component := uniqueOfSubsingleton x
  have h2 : unknotColourValue 2 = circleValue ^ 2 - 1 := by
    simp [unknotColourValue, Polynomial.Chebyshev.S_two]
  rw [evenKirbyBracket, ← (Equiv.funUnique D.Component (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  simp [unknotColourValue_zero, h2, coloredBracket_zero, kauffmanBracket_cable_zero,
    coloredBracket_two_of_subsingleton D x]

theorem evenKirbyBracket_mirror (D : LinkDiagram) (r : ℕ) :
    D.mirror.evenKirbyBracket r = invert (D.evenKirbyBracket r) := by
  obtain ⟨κ, h⟩ := D.exists_coloredBracket_mirror
  rw [evenKirbyBracket, evenKirbyBracket, map_sum]
  refine (Fintype.sum_equiv (κ.arrowCongr (Equiv.refl (Fin ((r - 1) / 2)))) _ _ fun c => ?_).symm
  rw [map_mul, map_prod, ← h, ← κ.prod_comp]
  simp [Equiv.arrowCongr, Function.comp_def, invert_unknotColourValue]

variable {a : ℂˣ}

/-- At a primitive `2r`-th root for odd `r`, `(A² - A⁻²)² ∑_{i<(r-1)/2} [2i+1]² = -r`. -/
theorem sq_mul_sum_even_unknotColourValue_sq {r : ℕ} (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
    (hodd : Odd r) (hr : 1 < r) :
    ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) ^ 2 *
        bracketEval a (∑ i ∈ range ((r - 1) / 2), unknotColourValue (2 * i) ^ 2) = -(r : ℂ) := by
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hq : IsPrimitiveRoot (((a ^ 2 : ℂˣ) : ℂ) ^ 2) (2 * n + 3) := by
    rw [Units.val_pow_eq_pow_val, show 2 * n + 3 = 2 * (n + 1) + 1 by omega]
    exact (ha.pow (by omega) rfl).pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨n + 1, rfl⟩)
  refine Eq.trans ?_ ((sq_mul_sum_odd_qInt_sq hq).trans (by norm_num; ring))
  rw [show (2 * (n + 1) + 1 - 1) / 2 = n + 1 by omega, map_sum]
  congr 1
  · simp
  refine sum_congr rfl fun i _ => ?_
  have h := chebyshevS_eval_neg_eq_qInt (a ^ 2) (2 * i)
  have e : -(a : ℂ) ^ (2 : ℤ) - (a : ℂ) ^ (-2 : ℤ) =
      -(((a ^ 2 : ℂˣ) : ℂ) + (((a ^ 2)⁻¹ : ℂˣ) : ℂ)) := by
    simp [zpow_neg, zpow_ofNat]
    ring
  rw [map_pow, bracketEval_unknotColourValue, e, h]
  simp [pow_mul]

theorem sq_sub_inv_sq_ne_zero {r : ℕ} (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) (hr : 3 ≤ r) :
    (a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹ ≠ 0 := fun h => by
  refine ha.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by omega) ?_
  have := a.ne_zero
  field_simp at h
  linear_combination h

/-- Two even colours on a negative curl. -/
theorem bracketEval_evenKirbyBracket_five_curl_mirror (a : ℂˣ) :
    bracketEval a (curl.mirror.evenKirbyBracket 5) =
      1 + ((a : ℂ) ^ (4 : ℤ) + 1 + (a : ℂ) ^ (-4 : ℤ)) *
        ((a : ℂ) ^ (-4 : ℤ) + (a : ℂ) ^ (-8 : ℤ) + (a : ℂ) ^ (-12 : ℤ)) := by
  have := curl_mirror_subsingleton
  rw [evenKirbyBracket_five_of_subsingleton curl.mirror
    (curl.mirror.componentAt (⟨0, by decide⟩, true))]
  simp only [map_add, map_mul, map_sub, map_one, map_pow, bracketEval_circleValue,
    bracketEval_cable_two_curl_mirror, zpow_neg, zpow_ofNat]
  have := a.ne_zero
  field_simp
  ring

/-- Two even colours on a positive curl. -/
theorem bracketEval_evenKirbyBracket_five_curl (a : ℂˣ) :
    bracketEval a (curl.evenKirbyBracket 5) =
      1 + ((a : ℂ) ^ (4 : ℤ) + 1 + (a : ℂ) ^ (-4 : ℤ)) *
        ((a : ℂ) ^ (4 : ℤ) + (a : ℂ) ^ (8 : ℤ) + (a : ℂ) ^ (12 : ℤ)) := by
  conv_lhs => rw [← mirror_mirror curl, evenKirbyBracket_mirror, bracketEval_invert]
  rw [bracketEval_evenKirbyBracket_five_curl_mirror]
  simp only [Units.val_inv_eq_inv_val, inv_zpow, zpow_neg, inv_inv]
  ring

end Canon.LinkDiagram

end
