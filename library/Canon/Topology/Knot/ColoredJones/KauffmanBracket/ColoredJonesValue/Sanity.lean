import Canon.Topology.Knot.ColoredJones.KauffmanBracket.ColoredJonesValue
import Canon.Models.UnknotCable
import Canon.Models.UnknotFraming
import Canon.Models.CableModels
import Canon.Models.TrefoilBandTie

noncomputable section

namespace ColoredJonesValueTests

open Set LaurentPolynomial unitInterval Real Polynomial.Chebyshev RoundUnknotModel
  ConcentricCirclesModel UnknotCableModel
open scoped Manifold TensorProduct

/-- The components of the standing unknot: one.

See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
instance : Unique FramedLink.unknot.ι := inferInstanceAs (Unique Unit)

/-- ABSOLUTE: the cable `U(zⁿ)` of the standing unknot has the bracket value `(-A² - A⁻²)ⁿ`,
computed on its diagram of `n` concentric circles.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem unknot_cable_isBracketValue (n : ℕ) :
    (FramedLink.unknot.cable fun _ => n).IsBracketValue ((-T 2 - T (-2)) ^ n) :=
  ⟨_, ⟨_, ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩,
    image_id _⟩, unknot_cable_isBlackboardRibbon n⟩, concentricDiagram_kauffmanBracket⟩

/-- ABSOLUTE: `⟨P(z)⟩_U` has the value `P(-A² - A⁻²)`, for every `P ∈ ℤ[A^{±1}][z]`: the monomial
`zʲ` has the value `(-A² - A⁻²)ʲ` and the relation is extended linearly.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isUnknotBracketValue_eval (P : Polynomial ℤ[T;T⁻¹]) :
    Kauffman.IsUnknotBracketValue P (P.eval (-T 2 - T (-2))) := by
  refine ⟨fun i => (-T 2 - T (-2)) ^ (i default), fun i _ => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = fun _ => n :=
      ⟨i default, funext fun k => by rw [Subsingleton.elim k default]⟩
    exact unknot_cable_isBracketValue n
  · have hrepr : ∀ i : FramedLink.unknot.ι → ℕ,
        (Basis.piTensorProduct fun _ : FramedLink.unknot.ι =>
          Polynomial.basisMonomials ℤ[T;T⁻¹]).repr (⨂ₜ[ℤ[T;T⁻¹]] _, P) i = P.coeff (i default) := by
      intro i
      rw [Basis.piTensorProduct_repr_tprod_apply, Fintype.prod_unique]
      rfl
    rw [Finsupp.sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine (Finset.sum_nbij' (fun i => i default) (fun n => fun _ => n) ?_ ?_ ?_ ?_ ?_).symm
    · intro i hi
      rw [Finsupp.mem_support_iff, hrepr] at hi
      exact Polynomial.mem_support_iff.2 hi
    · intro n hn
      rw [Finsupp.mem_support_iff, hrepr]
      exact Polynomial.mem_support_iff.1 hn
    · intro i _
      exact funext fun k => by rw [Subsingleton.elim k default]
    · intro n _
      rfl
    · intro i _
      rw [hrepr]

/-- ABSOLUTE, the printed `⟨e_i⟩ = (-1)^i [i + 1]` (p. 6), every `i ∈ ℤ`: `⟨e_i⟩_U` has a value `c`
with `(A² - A⁻²) c = (-1)^i (A^{2(i+1)} - A^{-2(i+1)})`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isUnknotBracketValue_chebyshev (i : ℤ) :
    ∃ c, Kauffman.IsUnknotBracketValue (S ℤ[T;T⁻¹] i) c ∧
      (T 2 - T (-2)) * c = (i.negOnePow : ℤ) • (T (2 * (i + 1)) - T (-(2 * (i + 1)))) := by
  refine ⟨_, isUnknotBracketValue_eval _, ?_⟩
  have h := Kauffman.chebyshevS_eval_delta i
  have hsq : ((i.negOnePow : ℤ) : ℤ[T;T⁻¹]) * ((i.negOnePow : ℤ) : ℤ[T;T⁻¹]) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul,
      Units.val_one, Int.cast_one]
  rw [zsmul_eq_mul] at h ⊢
  rw [← h]
  linear_combination (-(T 2 - T (-2)) * (S ℤ[T;T⁻¹] i).eval (-T 2 - T (-2))) * hsq

/-- ABSOLUTE: the framed coloured Jones polynomial of `U` at colour `n` has the value
`(-1)^{n-1} e_{n-1}(-A² - A⁻²)`, for every `n ∈ ℤ`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isFramedColoredJonesValue_unknot_delta (n : ℤ) :
    FramedLink.unknot.IsFramedColoredJonesValue (fun _ => n)
      (((n - 1).negOnePow : ℤ) • (S ℤ[T;T⁻¹] (n - 1)).eval (-T 2 - T (-2))) :=
  ⟨_, isUnknotBracketValue_eval (S ℤ[T;T⁻¹] (n - 1)), by
    rw [Fintype.sum_unique]⟩

/-- For every `n ∈ ℤ`: `J_{U,n}` has the value `e_{n-1}(A² + A⁻²)` (framing number
`0`, so framed and unframed agree).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isFramedColoredJonesValue_unknot (n : ℤ) :
    FramedLink.unknot.IsFramedColoredJonesValue (fun _ => n)
      ((S ℤ[T;T⁻¹] (n - 1)).eval (T 2 + T (-2))) := by
  have hsq : (((n - 1).negOnePow : ℤ) : ℤ[T;T⁻¹]) * (((n - 1).negOnePow : ℤ) : ℤ[T;T⁻¹]) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul,
      Units.val_one, Int.cast_one]
  have e : ((n - 1).negOnePow : ℤ) • (S ℤ[T;T⁻¹] (n - 1)).eval (-T 2 - T (-2)) =
      (S ℤ[T;T⁻¹] (n - 1)).eval (T 2 + T (-2)) := by
    rw [show -T 2 - T (-2) = -(T 2 + T (-2) : ℤ[T;T⁻¹]) by ring, Kauffman.chebyshevS_eval_neg,
      zsmul_eq_mul, ← mul_assoc, hsq, one_mul]
  rw [← e]
  exact isFramedColoredJonesValue_unknot_delta n

/-- For every `n ∈ ℤ`, `J_{U,n} = [n]`, the print's normalisation
`J_{U,i}(t) = [i] = (A^{2i} - A^{-2i})/(A² - A^{-2})`: the value `c` found satisfies
`(A² - A⁻²) c = A^{2n} - A^{-2n}`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem unknot_quantum_integer (n : ℤ) :
    ∃ c, FramedLink.unknot.IsFramedColoredJonesValue (fun _ => n) c ∧
      (T 2 - T (-2)) * c = T (2 * n) - T (-(2 * n)) := by
  refine ⟨_, isFramedColoredJonesValue_unknot n, ?_⟩
  have h := Kauffman.chebyshevS_eval_quantum (n - 1)
  rwa [sub_add_cancel] at h

/-- `J_{U,2}` has the value `[2] = A² + A⁻²`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isFramedColoredJonesValue_unknot_two :
    FramedLink.unknot.IsFramedColoredJonesValue (fun _ => 2) (T 2 + T (-2)) := by
  have h := isFramedColoredJonesValue_unknot 2
  norm_num [S_one] at h
  exact h

/-- `J_{U,3}` has the value `[3] = A⁴ + 1 + A⁻⁴`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isFramedColoredJonesValue_unknot_three :
    FramedLink.unknot.IsFramedColoredJonesValue (fun _ => 3) (T 4 + 1 + T (-4)) := by
  have h := isFramedColoredJonesValue_unknot 3
  have e : (S ℤ[T;T⁻¹] (3 - 1)).eval (T 2 + T (-2)) = T 4 + 1 + T (-4) := by
    have h1 : (T 2 * T 2 : ℤ[T;T⁻¹]) = T 4 := by rw [← T_add]; norm_num
    have h2 : (T (-2) * T (-2) : ℤ[T;T⁻¹]) = T (-4) := by rw [← T_add]; norm_num
    have h3 : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; norm_num
    rw [show (3 : ℤ) - 1 = 2 by norm_num, S_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    linear_combination h1 + h2 + 2 * h3
  rwa [e] at h

/-- For every framed link, the print's `J_{L,1}(t) = 1`: at colour `1` on every component
the framed value is `1` and nothing else (`e_0 = 1`, the cable by `0` copies is empty).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isFramedColoredJonesValue_one_iff (L : FramedLink (ℝ × ℝ × ℝ)) (c : ℤ[T;T⁻¹]) :
    L.IsFramedColoredJonesValue (fun _ => 1) c ↔ c = 1 := by
  have ht : (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] ((fun _ : L.ι => (1 : ℤ)) k - 1)) =
      ⨂ₜ[ℤ[T;T⁻¹]] k, Polynomial.X ^ (fun _ : L.ι => 0) k := by
    simp only [sub_self, S_zero, pow_zero]
  have hv : ∀ c', L.IsMultiBracketValue
      (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] ((fun _ : L.ι => (1 : ℤ)) k - 1)) c' ↔ c' = 1 := by
    intro c'
    rw [ht, FramedLink.isMultiBracketValue_tprod_X_pow_iff]
    exact isBracketValue_iff_of_isEmpty (L.cable fun _ => 0) ⟨fun x => Fin.elim0 x.2⟩ c'
  rw [FramedLink.IsFramedColoredJonesValue]
  simp_rw [hv]
  simp only [sub_self, Finset.sum_const_zero, Int.negOnePow_zero, Units.val_one, one_smul,
    exists_eq_left]

/-- For every framed link and every choice of framing numbers: `J_{L,1} = 1`, the only
value (the factor is `1` at colour `1`).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isColoredJonesValue_one_iff (L : FramedLink (ℝ × ℝ × ℝ))
    (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}) (c : ℤ[T;T⁻¹]) :
    L.IsColoredJonesValue fr (fun _ => 1) c ↔ c = 1 := by
  rw [FramedLink.IsColoredJonesValue]
  simp_rw [isFramedColoredJonesValue_one_iff]
  have e : (((∑ k, ((fun _ : L.ι => (1 : ℤ)) k - 1) * fr.1 k).negOnePow : ℤ) •
      T (-∑ k, ((fun _ : L.ι => (1 : ℤ)) k ^ 2 - 1) * fr.1 k) : ℤ[T;T⁻¹]) = 1 := by
    simp only [sub_self, zero_mul, one_pow, Finset.sum_const_zero, neg_zero, Int.negOnePow_zero,
      Units.val_one, one_smul]
    exact T_zero
  rw [e]
  simp only [one_mul, exists_eq_left]

/-- A non-example: `J_{U,1}` is not `-A² - A⁻²` (the reading that colours by
`e_i` at colour `i`, not by `e_{i-1}`: the bracket of the unknot itself).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem not_isFramedColoredJonesValue_unknot_one_delta :
    ¬ FramedLink.unknot.IsFramedColoredJonesValue (fun _ => 1) (-T 2 - T (-2)) := by
  rw [isFramedColoredJonesValue_one_iff]
  intro h
  have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)) h
  simp only [map_sub, map_neg, map_one, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at key
  norm_num at key

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isFramedColoredJonesValue_unknot_iff_of_unique (hU : Kauffman.BracketValueUnique)
    (n : ℤ) (c : ℤ[T;T⁻¹]) :
    FramedLink.unknot.IsFramedColoredJonesValue (fun _ => n) c ↔
      c = (S ℤ[T;T⁻¹] (n - 1)).eval (T 2 + T (-2)) :=
  ⟨fun hc => Kauffman.isFramedColoredJonesValue_unique hU hc (isFramedColoredJonesValue_unknot n),
    fun hc => hc ▸ isFramedColoredJonesValue_unknot n⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem not_isFramedColoredJonesValue_unknot_two_neg (hU : Kauffman.BracketValueUnique) :
    ¬ FramedLink.unknot.IsFramedColoredJonesValue (fun _ => 2) (-(T 2 + T (-2))) := by
  intro h
  have h' := Kauffman.isFramedColoredJonesValue_unique hU h isFramedColoredJonesValue_unknot_two
  have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)) h'
  simp only [map_add, map_neg, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at key
  norm_num at key

/-- ON THE DIAGRAM ALONE (no framed link is built here): if the one-component framed link `L` has
the right-handed trefoil `3₁` (three positive crossings, bracket `A⁷ + A³ + A⁻¹ - A⁻⁹`) as a
blackboard diagram and framing number `3` (its writhe), then its coloured
Jones polynomial at colour `2` has the value `A⁻² + A⁻⁶ + A⁻¹⁰ - A⁻¹⁸`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem posTrefoil_isColoredJonesValue_two (L : FramedLink (ℝ × ℝ × ℝ)) [Unique L.ι]
    (hL : L.IsBlackboardLinkOf CableModels.posTrefoil)
    (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}) (hfr : fr.1 = fun _ => 3) :
    L.IsColoredJonesValue fr (fun _ => 2) (T (-2) + T (-6) + T (-10) - T (-18)) := by
  have hrib : (L.cable fun _ => 1).ribbon = L.ribbon := by
    ext x
    constructor
    · rintro ⟨⟨k, j⟩, θ, s, rfl⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      refine ⟨k, θ, s, ?_⟩
      change _ = L.toFun k (FramedLink.parallelCopy 1 0 _)
      congr 1
      refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
      change _ = (((1 : ℕ) : ℝ) - 1 + 2 * ((0 : ℕ) : ℝ) + _) / (4 * ((1 : ℕ) : ℝ) - 3)
      norm_num
    · rintro ⟨k, θ, s, rfl⟩
      refine ⟨⟨k, 0⟩, θ, s, ?_⟩
      change L.toFun k (FramedLink.parallelCopy 1 0 _) = _
      congr 1
      refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
      change (((1 : ℕ) : ℝ) - 1 + 2 * ((0 : ℕ) : ℝ) + _) / (4 * ((1 : ℕ) : ℝ) - 3) = _
      norm_num
  have hcab : (L.cable fun _ => 1).IsBracketValue CableModels.posTrefoil.kauffmanBracket := by
    obtain ⟨L', ⟨φ, hφ, himg⟩, hL'⟩ := hL
    exact ⟨_, ⟨L', ⟨φ, hφ, by rw [hrib, himg]⟩, hL'⟩, rfl⟩
  have ht : (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] ((fun _ : L.ι => (2 : ℤ)) k - 1)) =
      ⨂ₜ[ℤ[T;T⁻¹]] k, Polynomial.X ^ (fun _ : L.ι => 1) k := by
    simp only [show (2 : ℤ) - 1 = 1 by norm_num, S_one, pow_one]
  have hm : L.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] ((fun _ : L.ι => (2 : ℤ)) k - 1))
      CableModels.posTrefoil.kauffmanBracket := by
    rw [ht, FramedLink.isMultiBracketValue_tprod_X_pow_iff]
    exact hcab
  refine ⟨_, ⟨_, hm, rfl⟩, ?_⟩
  rw [hfr, CableModels.posTrefoil_kauffmanBracket]
  simp only [Fintype.sum_unique]
  rw [show (2 : ℤ) - 1 = 1 by norm_num, show (1 : ℤ) * 3 = 3 by norm_num,
    show ((2 : ℤ) ^ 2 - 1) * 3 = 9 by norm_num, Int.negOnePow_odd _ ⟨1, by norm_num⟩,
    Int.negOnePow_odd _ ⟨0, by norm_num⟩]
  have h1 : (T (-9) * T 7 : ℤ[T;T⁻¹]) = T (-2) := by rw [← T_add]; norm_num
  have h2 : (T (-9) * T 3 : ℤ[T;T⁻¹]) = T (-6) := by rw [← T_add]; norm_num
  have h3 : (T (-9) * T (-1) : ℤ[T;T⁻¹]) = T (-10) := by rw [← T_add]; norm_num
  have h4 : (T (-9) * T (-9) : ℤ[T;T⁻¹]) = T (-18) := by rw [← T_add]; norm_num
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
  linear_combination -h1 - h2 - h3 + h4

/-- The trefoil value of the previous check against the standing Jones polynomial of the diagram
(`Khovanov.PlaneDiagram.jonesPolynomial`, `V(3₁) = -T⁸ + T⁶ + T²` in its variable
`T 1 = t^{1/2}`): `A⁻² + A⁻⁶ + A⁻¹⁰ - A⁻¹⁸ = (A² + A⁻²) · V(3₁)` read at `T 1 ↦ A⁻²`, that is,
the Jones polynomial times `[2]`, in the module's variable (the Jones polynomial's `t` is `A⁻⁴`
here).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem posTrefoil_two_eq_jones :
    CableModels.posTrefoil.jonesPolynomial = -T 8 + T 6 + T 2 ∧
      (T (-2) + T (-6) + T (-10) - T (-18) : ℤ[T;T⁻¹]) =
        (T 2 + T (-2)) * (-T (-16) + T (-12) + T (-4)) := by
  refine ⟨?_, ?_⟩
  · rw [show CableModels.posTrefoil = Khovanov.PlaneDiagram.CableModelsLift.posTrefoil from rfl,
      Khovanov.PlaneDiagram.CableModelsLift.posTrefoil_jonesPolynomial']
  · have h1 : (T 2 * T (-16) : ℤ[T;T⁻¹]) = T (-14) := by rw [← T_add]; norm_num
    have h2 : (T 2 * T (-12) : ℤ[T;T⁻¹]) = T (-10) := by rw [← T_add]; norm_num
    have h3 : (T 2 * T (-4) : ℤ[T;T⁻¹]) = T (-2) := by rw [← T_add]; norm_num
    have h4 : (T (-2) * T (-16) : ℤ[T;T⁻¹]) = T (-18) := by rw [← T_add]; norm_num
    have h5 : (T (-2) * T (-12) : ℤ[T;T⁻¹]) = T (-14) := by rw [← T_add]; norm_num
    have h6 : (T (-2) * T (-4) : ℤ[T;T⁻¹]) = T (-6) := by rw [← T_add]; norm_num
    linear_combination h1 - h2 - h3 + h4 - h5 - h6

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem framedColoredJones_unknot_of_agrees (hA : Kauffman.BracketValueAgrees)
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (ho : euclideanChart ∈ SkeinCube.orientedCharts o)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Kauffman.skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ))))) (n : ℤ) :
    FramedLink.unknot.framedColoredJones o (fun _ => n) =
      (S ℤ[T;T⁻¹] (n - 1)).eval (T 2 + T (-2)) :=
  Kauffman.framedColoredJones_eq_of_isFramedColoredJonesValue hA o ho h
    (isFramedColoredJonesValue_unknot n)

/-- The relation and the standing `FramedLink.framedColoredJones` are TOLD APART
where `c ↦ c · [∅]` is not bijective: there the standing `J_{L,1}` is its junk value `0` for
every framed link, while the relation has exactly the printed value `1`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem framedColoredJones_one_ne_of_not_bijective
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (h : ¬ Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Kauffman.skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ)))))
    (L : FramedLink (ℝ × ℝ × ℝ)) :
    L.framedColoredJones o (fun _ => 1) = 0 ∧ L.IsFramedColoredJonesValue (fun _ => 1) 1 ∧
      ¬ L.IsFramedColoredJonesValue (fun _ => 1) 0 := by
  refine ⟨?_, (isFramedColoredJonesValue_one_iff L 1).2 rfl, fun h0 => ?_⟩
  · rw [FramedLink.framedColoredJones, Kauffman.multiBracket, LinearMap.comp_apply,
      Kauffman.bracket, dif_neg h]
    simp
  · exact zero_ne_one ((isFramedColoredJonesValue_one_iff L 0).1 h0)

/-- The coloured relation at `U` for every choice `fr` of framing numbers that are all `0`: the
values of the framed relation, so `J_{U,n}` has the value `e_{n-1}(A² + A⁻²) = [n]`.
(`UnknotFramingModel.unknotFraming` is such a choice.)
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isColoredJonesValue_unknot
    (fr : {fr : FramedLink.unknot.ι → ℤ // ∀ k, FramedLink.unknot.IsFramingNumber k (fr k)})
    (h0 : fr.1 = 0) (n : ℤ) :
    FramedLink.unknot.IsColoredJonesValue fr (fun _ => n)
      ((S ℤ[T;T⁻¹] (n - 1)).eval (T 2 + T (-2))) :=
  (FramedLink.isColoredJonesValue_iff_of_framing_eq_zero h0 _ _).2
    (isFramedColoredJonesValue_unknot n)

/-- For every `n ∈ ℤ`, the framed link and its framing numbers built: the coloured
Jones polynomial of `U` at its framing number `0` (`UnknotFramingModel.unknotFraming`, the flat
band of self-linking number `0`) has the value `e_{n-1}(A² + A⁻²)`, and
`(A² - A⁻²) J_{U,n} = A^{2n} - A^{-2n}`: the print's `J_{U,n} = [n]`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isColoredJonesValue_unknot_framing (n : ℤ) :
    FramedLink.unknot.IsColoredJonesValue UnknotFramingModel.unknotFraming (fun _ => n)
        ((S ℤ[T;T⁻¹] (n - 1)).eval (T 2 + T (-2))) ∧
      (T 2 - T (-2)) * (S ℤ[T;T⁻¹] (n - 1)).eval (T 2 + T (-2)) = T (2 * n) - T (-(2 * n)) := by
  refine ⟨isColoredJonesValue_unknot _ rfl n, ?_⟩
  have h := Kauffman.chebyshevS_eval_quantum (n - 1)
  rwa [sub_add_cancel] at h

/-- `J_{U,2} = [2] = A² + A⁻²` as a coloured Jones value at the built framing.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isColoredJonesValue_unknot_two :
    FramedLink.unknot.IsColoredJonesValue UnknotFramingModel.unknotFraming (fun _ => 2)
      (T 2 + T (-2)) :=
  (FramedLink.isColoredJonesValue_iff_of_framing_eq_zero rfl _ _).2
    isFramedColoredJonesValue_unknot_two

/-- A non-example, at the framing used here: `J_{U,1}` is `1` and not
`-A² - A⁻²`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isColoredJonesValue_unknot_one :
    FramedLink.unknot.IsColoredJonesValue UnknotFramingModel.unknotFraming (fun _ => 1) 1 ∧
      ¬ FramedLink.unknot.IsColoredJonesValue UnknotFramingModel.unknotFraming (fun _ => 1)
        (-T 2 - T (-2)) := by
  refine ⟨(isColoredJonesValue_one_iff _ _ 1).2 rfl, fun h => ?_⟩
  rw [FramedLink.isColoredJonesValue_iff_of_framing_eq_zero rfl] at h
  exact not_isFramedColoredJonesValue_unknot_one_delta h

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem coloredJones_unknot_of_agrees (hA : Kauffman.BracketValueAgrees)
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) //
      euclideanChart ∈ SkeinCube.orientedCharts o})
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Kauffman.skeinClass _ o.1 (FramedLink.empty (ℝ × ℝ × ℝ))))) (n : ℤ) :
    FramedLink.unknot.coloredJones o UnknotFramingModel.unknotFraming (fun _ => n) =
      (S ℤ[T;T⁻¹] (n - 1)).eval (T 2 + T (-2)) :=
  Kauffman.coloredJones_eq_of_isColoredJonesValue hA o h (isColoredJonesValue_unknot_framing n).1

end ColoredJonesValueTests

namespace ColoredJonesTrefoilTests

open LaurentPolynomial Polynomial.Chebyshev TrefoilBandModel
open scoped TensorProduct

/-- The components of the framed trefoil: one.

See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
instance : Unique trefoilBand.ι := inferInstanceAs (Unique (Fin 1))

/-- ABSOLUTE: the framed coloured Jones polynomial of the framed trefoil at colour `2` has the value
`-(A⁷ + A³ + A⁻¹ - A⁻⁹)`: the sign `(-1)^{2-1}` times the bracket of its cable by `e_1 = z`, which
is the trefoil itself, tied to its diagram with three crossings.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem trefoilBand_isFramedColoredJonesValue_two :
    trefoilBand.IsFramedColoredJonesValue (fun _ => 2) (-(T 7 + T 3 + T (-1) - T (-9))) := by
  have ht : (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] ((fun _ : trefoilBand.ι => (2 : ℤ)) k - 1)) =
      ⨂ₜ[ℤ[T;T⁻¹]] k, Polynomial.X ^ (fun _ : trefoilBand.ι => 1) k := by
    simp only [show (2 : ℤ) - 1 = 1 by norm_num, S_one, pow_one]
  refine ⟨T 7 + T 3 + T (-1) - T (-9), ?_, ?_⟩
  · rw [ht, FramedLink.isMultiBracketValue_tprod_X_pow_iff]
    exact TrefoilBandTie.trefoilBand_cable_one_isBracketValue
  · have hs : (∑ k : trefoilBand.ι, ((fun _ : trefoilBand.ι => (2 : ℤ)) k - 1)) = 1 := by
      rw [Fintype.sum_unique]
      norm_num
    rw [hs, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul]

/-- THE TREFOIL CHECK WITH `hL` DISCHARGED: for every choice `fr` of framing numbers of the framed
trefoil that is `3` (its writhe), its coloured Jones polynomial at colour
`2` has the value `A⁻² + A⁻⁶ + A⁻¹⁰ - A⁻¹⁸`. The tie to the diagram is proved; the framing number
`3` is the one hypothesis left (not proved: it needs a spanning disk of the trefoil).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem trefoilBand_isColoredJonesValue_two
    (fr : {fr : trefoilBand.ι → ℤ // ∀ k, trefoilBand.IsFramingNumber k (fr k)})
    (hfr : fr.1 = fun _ => 3) :
    trefoilBand.IsColoredJonesValue fr (fun _ => 2) (T (-2) + T (-6) + T (-10) - T (-18)) :=
  ColoredJonesValueTests.posTrefoil_isColoredJonesValue_two trefoilBand
    TrefoilBandTie.trefoilBand_isBlackboardLinkOf fr hfr

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem trefoilBand_two_eq_jones :
    trefoilBand.IsFramedColoredJonesValue (fun _ => 2) (-(T 7 + T 3 + T (-1) - T (-9))) ∧
      (-T (-9) : ℤ[T;T⁻¹]) * -(T 7 + T 3 + T (-1) - T (-9)) =
        (T 2 + T (-2)) * LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
          (isUnit_T (R := ℤ) (-2)).unit CableModels.posTrefoil.jonesPolynomial := by
  refine ⟨trefoilBand_isFramedColoredJonesValue_two, ?_⟩
  have hev : ∀ n : ℕ, LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
      (isUnit_T (R := ℤ) (-2)).unit (T n) = T (-2 * n) := by
    intro n
    rw [eval₂_T_n, IsUnit.unit_spec, T_pow, mul_comm]
  have e8 : LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
      (isUnit_T (R := ℤ) (-2)).unit (T 8) = T (-16) := by
    have h := hev 8
    rw [Nat.cast_ofNat] at h
    rw [h]
    norm_num
  have e6 : LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
      (isUnit_T (R := ℤ) (-2)).unit (T 6) = T (-12) := by
    have h := hev 6
    rw [Nat.cast_ofNat] at h
    rw [h]
    norm_num
  have e2 : LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
      (isUnit_T (R := ℤ) (-2)).unit (T 2) = T (-4) := by
    have h := hev 2
    rw [Nat.cast_ofNat] at h
    rw [h]
    norm_num
  rw [show CableModels.posTrefoil = Khovanov.PlaneDiagram.CableModelsLift.posTrefoil from rfl,
    Khovanov.PlaneDiagram.CableModelsLift.posTrefoil_jonesPolynomial', map_add, map_add, map_neg,
    e8, e6, e2]
  have l1 : (T (-9) * T 7 : ℤ[T;T⁻¹]) = T (-2) := by rw [← T_add]; norm_num
  have l2 : (T (-9) * T 3 : ℤ[T;T⁻¹]) = T (-6) := by rw [← T_add]; norm_num
  have l3 : (T (-9) * T (-1) : ℤ[T;T⁻¹]) = T (-10) := by rw [← T_add]; norm_num
  have l4 : (T (-9) * T (-9) : ℤ[T;T⁻¹]) = T (-18) := by rw [← T_add]; norm_num
  have r1 : (T 2 * T (-16) : ℤ[T;T⁻¹]) = T (-14) := by rw [← T_add]; norm_num
  have r2 : (T 2 * T (-12) : ℤ[T;T⁻¹]) = T (-10) := by rw [← T_add]; norm_num
  have r3 : (T 2 * T (-4) : ℤ[T;T⁻¹]) = T (-2) := by rw [← T_add]; norm_num
  have r4 : (T (-2) * T (-16) : ℤ[T;T⁻¹]) = T (-18) := by rw [← T_add]; norm_num
  have r5 : (T (-2) * T (-12) : ℤ[T;T⁻¹]) = T (-14) := by rw [← T_add]; norm_num
  have r6 : (T (-2) * T (-4) : ℤ[T;T⁻¹]) = T (-6) := by rw [← T_add]; norm_num
  linear_combination l1 + l2 + l3 - l4 + r1 - r2 - r3 + r4 - r5 - r6

/-- Form (i): the framed trefoil and the round unknot, both at colour `2`, have different framed
coloured Jones values: `-(A⁷ + A³ + A⁻¹ - A⁻⁹)` is not `[2]`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem trefoilBand_two_ne_unknot :
    trefoilBand.IsFramedColoredJonesValue (fun _ => 2) (-(T 7 + T 3 + T (-1) - T (-9))) ∧
      FramedLink.unknot.IsFramedColoredJonesValue (fun _ => 2) (T 2 + T (-2)) ∧
      (-(T 7 + T 3 + T (-1) - T (-9)) : ℤ[T;T⁻¹]) ≠ T 2 + T (-2) := by
  refine ⟨trefoilBand_isFramedColoredJonesValue_two,
    ColoredJonesValueTests.isFramedColoredJonesValue_unknot_two, fun h => ?_⟩
  have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)) h
  simp only [map_sub, map_add, map_neg, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at key
  norm_num at key

/-- Form (i): at the framed trefoil the colour matters: the value at colour `2` is a value
neither at colour `1` (whose only value is `1`) nor at colour `0` (whose only value is `0`).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem trefoilBand_two_not_colour_zero_one :
    trefoilBand.IsFramedColoredJonesValue (fun _ => 2) (-(T 7 + T 3 + T (-1) - T (-9))) ∧
      ¬ trefoilBand.IsFramedColoredJonesValue (fun _ => 1) (-(T 7 + T 3 + T (-1) - T (-9))) ∧
      ¬ trefoilBand.IsFramedColoredJonesValue (fun _ => 0) (-(T 7 + T 3 + T (-1) - T (-9))) := by
  refine ⟨trefoilBand_isFramedColoredJonesValue_two, fun h => ?_, fun h => ?_⟩
  · rw [ColoredJonesValueTests.isFramedColoredJonesValue_one_iff] at h
    have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) two_ne_zero)) h
    simp only [map_sub, map_add, map_neg, map_one, LaurentPolynomial.eval₂_T,
      Units.val_zpow_eq_zpow_val, Units.val_mk0] at key
    norm_num at key
  · have h0 := (FramedLink.isFramedColoredJonesValue_iff_of_eq_zero
      (k := (default : trefoilBand.ι)) rfl _).1 h
    have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) two_ne_zero)) h0
    simp only [map_sub, map_add, map_neg, map_zero, LaurentPolynomial.eval₂_T,
      Units.val_zpow_eq_zpow_val, Units.val_mk0] at key
    norm_num at key

/-- The tie of the framed trefoil is not vacuous: it holds, the diagram it is tied to has
crossings, and that diagram's bracket is not the bracket `-A² - A⁻²` of one crossingless circle.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem trefoilBand_tie_has_crossings :
    trefoilBand.IsBlackboardLinkOf CableModels.posTrefoil ∧
      CableModels.posTrefoil.crossingFinset.Nonempty ∧
      CableModels.posTrefoil.kauffmanBracket ≠ -T 2 - T (-2) := by
  refine ⟨TrefoilBandTie.trefoilBand_isBlackboardLinkOf,
    TrefoilBandTie.posTrefoil_crossingFinset_nonempty, ?_⟩
  rw [CableModels.posTrefoil_kauffmanBracket]
  intro h
  have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)) h
  simp only [map_sub, map_add, map_neg, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at key
  norm_num at key

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem trefoilBand_not_isFramedColoredJonesValue_two_unsigned (hU : Kauffman.BracketValueUnique) :
    ¬ trefoilBand.IsFramedColoredJonesValue (fun _ => 2) (T 7 + T 3 + T (-1) - T (-9)) := by
  intro h
  have h' :=
    Kauffman.isFramedColoredJonesValue_unique hU h trefoilBand_isFramedColoredJonesValue_two
  have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)) h'
  simp only [map_sub, map_add, map_neg, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at key
  norm_num at key

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem trefoilBand_not_isFramedColoredJonesValue_two_mirror (hU : Kauffman.BracketValueUnique) :
    ¬ trefoilBand.IsFramedColoredJonesValue (fun _ => 2) (-(-T 9 + T 1 + T (-3) + T (-7))) := by
  intro h
  have h' :=
    Kauffman.isFramedColoredJonesValue_unique hU h trefoilBand_isFramedColoredJonesValue_two
  have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)) h'
  simp only [map_sub, map_add, map_neg, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at key
  norm_num at key

/-- FORM (ii), ABSOLUTE, a near-miss of the tie: the mirrored band `trefoilBandMirror` (a framed
link: the same flat band about the same plane curve, at the heights `+sin 6πt` of the left-handed
trefoil) meets every clause of the blackboard tie but the heights, and is NOT a blackboard band of
`CableModels.posTrefoil`: at `t = 1/12` its core lies at height `1`, the diagram's at `-1`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem trefoilBandMirror_not_isBlackboardRibbon :
    ¬ trefoilBandMirror.IsBlackboardRibbon CableModels.posTrefoil := by
  rintro ⟨e, he⟩
  have h1 := (he (e.symm (⟨0, by show 0 < 1; norm_num⟩ : Fin CableModels.posTrefoil.n))
    (Khovanov.PlaneDiagram.CableModelsLift.sP 0)).1
  rw [TrefoilBandTie.trefoilBandMirror_core, TrefoilBandTie.posTrefoil_toFun] at h1
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1
  simp only [Khovanov.PlaneDiagram.CableModelsLift.torFun,
    Khovanov.PlaneDiagram.CableModelsLift.sin_sP] at h2
  norm_num at h2

/-- With this library's bracket, the exponent `+w(D)`, read with these conventions, doesn't pass the check
stated on p. 2 of the source; the source's bracket convention may differ. The framed colored Jones value of `trefoilBand` at color `2`
is `-(T 7 + T 3 + T (-1) - T (-9))`, and for no `m ∈ {-2, 2}` and no sign `ε ∈ {1, -1}` is
`-T 9` times this value equal to `ε * ((T 2 + T (-2)) * _)`, with the substitution given by
`m` in the code.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem trefoilBand_print_exponent_not_jones :
    trefoilBand.IsFramedColoredJonesValue (fun _ => 2) (-(T 7 + T 3 + T (-1) - T (-9))) ∧
      ∀ m ∈ ({-2, 2} : Set ℤ), ∀ ε ∈ ({1, -1} : Set ℤ[T;T⁻¹]),
        (-T 9 * (T 7 + T 3 + T (-1) - T (-9)) : ℤ[T;T⁻¹]) ≠
          ε * ((T 2 + T (-2)) * LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
            (isUnit_T (R := ℤ) m).unit CableModels.posTrefoil.jonesPolynomial) := by
  refine ⟨trefoilBand_isFramedColoredJonesValue_two, ?_⟩
  intro m hm ε hε h
  have hev : ∀ n : ℕ, LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
      (isUnit_T (R := ℤ) m).unit (T n) = T (m * n) := by
    intro n
    rw [eval₂_T_n, IsUnit.unit_spec, T_pow, mul_comm]
  have e8 := hev 8
  have e6 := hev 6
  have e2 := hev 2
  rw [Nat.cast_ofNat] at e8 e6 e2
  rw [show CableModels.posTrefoil = Khovanov.PlaneDiagram.CableModelsLift.posTrefoil from rfl,
    Khovanov.PlaneDiagram.CableModelsLift.posTrefoil_jonesPolynomial', map_add, map_add, map_neg,
    e8, e6, e2] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm hε
  have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)) h
  rcases hm with rfl | rfl <;> rcases hε with rfl | rfl <;>
  · simp only [map_mul, map_sub, map_add, map_neg, map_one, LaurentPolynomial.eval₂_T,
      Units.val_zpow_eq_zpow_val, Units.val_mk0] at key
    norm_num at key

end ColoredJonesTrefoilTests
