import Canon.Topology.Knot.ColoredJones.KauffmanBracket.MultiBracketValue

noncomputable section

open Set LaurentPolynomial unitInterval Real Polynomial.Chebyshev
open scoped Manifold TensorProduct

namespace FramedLink

/-- `c` is a value of the framed coloured Jones polynomial of the framed link `L ⊂ ℝ³` at the
multi-colour `i` (colour `i k` = dimension): `c = (-1)^{Σ_k (i_k - 1)} c'` for a value `c'` of the
Kauffman multi-bracket `⟨e_{i_1 - 1}, …, e_{i_n - 1}⟩_L` (`FramedLink.IsMultiBracketValue`), with
`e_j = Polynomial.Chebyshev.S` (`e_0 = 1`, `e_1 = z`, `z e_j = e_{j+1} + e_{j-1}`, `e_{-1} = 0`).
This is the standing `FramedLink.framedColoredJones` with `Kauffman.multiBracket o L x` replaced by
the relation, the sign as there: the print (p. 6) has the bracket factor `⟨e_{i_1}, …⟩_D` with the
colour shifted by one and its sign inside the writhe factor; the sign here is that of the
normalisation `J_{U,i} = [i]` of p. 2, as in the standing body. `ℝ³` stands for `S³`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
def IsFramedColoredJonesValue (L : FramedLink (ℝ × ℝ × ℝ)) (i : L.ι → ℤ) (c : ℤ[T;T⁻¹]) :
    Prop :=
  ∃ c' : ℤ[T;T⁻¹],
    L.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] (i k - 1)) c' ∧
      c = ((∑ k, (i k - 1)).negOnePow : ℤ) • c'

/-- `c` is a value of the coloured Jones polynomial `J_{L,i}` (colour `i k` = dimension; the
print's `t = A⁴`; for a knot, `J_{K,2}` is `[2]` times the standing Jones polynomial at `t = A⁻⁴`
(not proved here beyond the trefoil, under `hfr`); for links, only up to a unit `±A^m`)
of the framed link `L ⊂ ℝ³` whose component `k` has the framing number `fr k`
(`FramedLink.IsFramingNumber`): `c = (-1)^{Σ_k (i_k - 1) fr_k} A^{-Σ_k (i_k² - 1) fr_k} c'`, that is
`∏_k μ_{i_k}^{-fr_k} c'` with `μ_i = (-1)^{i-1} A^{i²-1}`, for a value `c'` of the framed coloured
Jones polynomial (`FramedLink.IsFramedColoredJonesValue`). This is the standing
`FramedLink.coloredJones` with the multi-bracket read as a relation, the factor as there; like
the standing body it departs from the printed writhe factor `((-1)^{Σ i_k} A^{s(i)})^{w(D)}`,
`s(i) = Σ (i_k² + i_k)`, of p. 6: the exponent `i_k² − 1`, the knot line's `i² + 2i` and not the
printed `s(i)`; per-component framing numbers for the one writhe of the diagram, and the exponent
`-fr_k` for `+w(D)` (the two differ by a unit `±A^m`). No orientation is taken: the relation reads
diagrams, and the framing numbers are read in the standard orientation.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
def IsColoredJonesValue (L : FramedLink (ℝ × ℝ × ℝ))
    (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}) (i : L.ι → ℤ) (c : ℤ[T;T⁻¹]) :
    Prop :=
  ∃ c' : ℤ[T;T⁻¹], L.IsFramedColoredJonesValue i c' ∧
    c = (((∑ k, (i k - 1) * fr.1 k).negOnePow : ℤ) • T (-∑ k, (i k ^ 2 - 1) * fr.1 k)) * c'

variable {L : FramedLink (ℝ × ℝ × ℝ)}

/-- The multi-bracket at the zero vector has exactly the value `0`: the support of `0` in the
monomial basis is empty.

See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isMultiBracketValue_zero_iff (c : ℤ[T;T⁻¹]) : L.IsMultiBracketValue 0 c ↔ c = 0 := by
  rw [IsMultiBracketValue, map_zero, Finsupp.support_zero]
  constructor
  · rintro ⟨-, -, rfl⟩
    simp only [Finsupp.sum_zero_index]
  · rintro rfl
    exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by
      simp only [Finsupp.sum_zero_index]⟩

/-- A COLOUR `0` on some component (`e_{-1} = 0`) forces the framed value: it is `0` and nothing
else, outright.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isFramedColoredJonesValue_iff_of_eq_zero {i : L.ι → ℤ} {k : L.ι} (hk : i k = 0)
    (c : ℤ[T;T⁻¹]) : L.IsFramedColoredJonesValue i c ↔ c = 0 := by
  have h0 : (⨂ₜ[ℤ[T;T⁻¹]] j, S ℤ[T;T⁻¹] (i j - 1)) = 0 :=
    (PiTensorProduct.tprod ℤ[T;T⁻¹]).map_coord_zero k (by rw [hk, zero_sub, S_neg_one])
  rw [IsFramedColoredJonesValue, h0]
  simp_rw [isMultiBracketValue_zero_iff]
  constructor
  · rintro ⟨c', rfl, rfl⟩
    rw [smul_zero]
  · rintro rfl
    exact ⟨0, rfl, (smul_zero _).symm⟩

/-- FRAMING NUMBERS `0`: the coloured Jones values are the framed ones.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isColoredJonesValue_iff_of_framing_eq_zero
    {fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}} (h : fr.1 = 0) (i : L.ι → ℤ)
    (c : ℤ[T;T⁻¹]) : L.IsColoredJonesValue fr i c ↔ L.IsFramedColoredJonesValue i c := by
  have e : (((∑ k, (i k - 1) * fr.1 k).negOnePow : ℤ) • T (-∑ k, (i k ^ 2 - 1) * fr.1 k) :
      ℤ[T;T⁻¹]) = 1 := by
    simp only [h, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, Int.negOnePow_zero,
      Units.val_one, one_smul]
    exact T_zero
  rw [IsColoredJonesValue, e]
  constructor
  · rintro ⟨c', hc', rfl⟩
    rwa [one_mul]
  · intro hc
    exact ⟨c, hc, (one_mul c).symm⟩

/-- A colour `0` on some component forces the coloured Jones value `0`, and nothing else.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isColoredJonesValue_iff_of_eq_zero
    (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}) {i : L.ι → ℤ} {k : L.ι}
    (hk : i k = 0) (c : ℤ[T;T⁻¹]) : L.IsColoredJonesValue fr i c ↔ c = 0 := by
  rw [IsColoredJonesValue]
  simp_rw [isFramedColoredJonesValue_iff_of_eq_zero hk]
  constructor
  · rintro ⟨c', rfl, rfl⟩
    rw [mul_zero]
  · rintro rfl
    exact ⟨0, rfl, (mul_zero _).symm⟩

end FramedLink

namespace Kauffman

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem exists_isFramedColoredJonesValue (h : BracketValueExists) (L : FramedLink (ℝ × ℝ × ℝ))
    (i : L.ι → ℤ) : ∃ c, L.IsFramedColoredJonesValue i c := by
  obtain ⟨c', hc'⟩ := exists_isMultiBracketValue h L (⨂ₜ[ℤ[T;T⁻¹]] k, S ℤ[T;T⁻¹] (i k - 1))
  exact ⟨_, c', hc', rfl⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem exists_isColoredJonesValue (h : BracketValueExists) (L : FramedLink (ℝ × ℝ × ℝ))
    (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}) (i : L.ι → ℤ) :
    ∃ c, L.IsColoredJonesValue fr i c := by
  obtain ⟨c', hc'⟩ := exists_isFramedColoredJonesValue h L i
  exact ⟨_, c', hc', rfl⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isFramedColoredJonesValue_unique (h : BracketValueUnique) {L : FramedLink (ℝ × ℝ × ℝ)}
    {i : L.ι → ℤ} {c d : ℤ[T;T⁻¹]} (hc : L.IsFramedColoredJonesValue i c)
    (hd : L.IsFramedColoredJonesValue i d) : c = d := by
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨d', hd', rfl⟩ := hd
  rw [isMultiBracketValue_unique h hc' hd']

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem isColoredJonesValue_unique (h : BracketValueUnique) {L : FramedLink (ℝ × ℝ × ℝ)}
    {fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}} {i : L.ι → ℤ} {c d : ℤ[T;T⁻¹]}
    (hc : L.IsColoredJonesValue fr i c) (hd : L.IsColoredJonesValue fr i d) : c = d := by
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨d', hd', rfl⟩ := hd
  rw [isFramedColoredJonesValue_unique h hc' hd']

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem framedColoredJones_eq_of_isFramedColoredJonesValue (hA : BracketValueAgrees)
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (ho : euclideanChart ∈ SkeinCube.orientedCharts o)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ)))))
    {L : FramedLink (ℝ × ℝ × ℝ)} {i : L.ι → ℤ} {c : ℤ[T;T⁻¹]}
    (hc : L.IsFramedColoredJonesValue i c) : L.framedColoredJones o i = c := by
  obtain ⟨c', hc', rfl⟩ := hc
  rw [FramedLink.framedColoredJones, multiBracket_eq_of_isMultiBracketValue hA o ho h hc']

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem coloredJones_eq_of_isColoredJonesValue (hA : BracketValueAgrees)
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) //
      euclideanChart ∈ SkeinCube.orientedCharts o})
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o.1 (FramedLink.empty (ℝ × ℝ × ℝ)))))
    {L : FramedLink (ℝ × ℝ × ℝ)} {fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}}
    {i : L.ι → ℤ} {c : ℤ[T;T⁻¹]} (hc : L.IsColoredJonesValue fr i c) :
    L.coloredJones o fr i = c := by
  obtain ⟨c', hc', rfl⟩ := hc
  rw [FramedLink.coloredJones, framedColoredJones_eq_of_isFramedColoredJonesValue hA o.1 o.2 h hc']

/-- The Chebyshev polynomials at `-y`: `e_n(-y) = (-1)^n e_n(y)`, every `n ∈ ℤ`.

See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem chebyshevS_eval_neg {R : Type*} [CommRing R] (y : R) (n : ℤ) :
    (S R n).eval (-y) = ((n.negOnePow : ℤ) : R) * (S R n).eval y := by
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two n ih1 ih2 =>
    have e1 : (((n : ℤ) + 1).negOnePow : ℤ) = -((n : ℤ).negOnePow : ℤ) := by
      rw [Int.negOnePow_succ, Units.val_neg]
    have e2 : (((n : ℤ) + 2).negOnePow : ℤ) = ((n : ℤ).negOnePow : ℤ) := by
      rw [show (n : ℤ) + 2 = n + 1 + 1 by ring, Int.negOnePow_succ, Int.negOnePow_succ, neg_neg]
    simp only [S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ih1, ih2,
      e1, e2, Int.cast_neg]
    ring
  | neg_add_one n ih1 ih2 =>
    have e1 : ((-(n : ℤ) + 1).negOnePow : ℤ) = -((-(n : ℤ)).negOnePow : ℤ) := by
      rw [Int.negOnePow_succ, Units.val_neg]
    have e2 : ((-(n : ℤ) - 1).negOnePow : ℤ) = -((-(n : ℤ)).negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
        mul_neg_one]
    rw [S_sub_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ih1, ih2, e1, e2,
      Int.cast_neg]
    ring

/-- The Chebyshev polynomials at `A² + A⁻²`: `(A² - A⁻²) e_n(A² + A⁻²) = A^{2(n+1)} - A^{-2(n+1)}`,
every `n ∈ ℤ`; so `e_{n-1}(A² + A⁻²) = [n]`, the quantum integer in `t = A⁴`.

See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §1.1, pdf p. 2.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem chebyshevS_eval_quantum (n : ℤ) :
    (T 2 - T (-2)) * (S ℤ[T;T⁻¹] n).eval (T 2 + T (-2)) =
      T (2 * (n + 1)) - T (-(2 * (n + 1))) := by
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one =>
    have h1 : (T 2 * T 2 : ℤ[T;T⁻¹]) = T (2 * (1 + 1)) := by rw [← T_add]; norm_num
    have h2 : (T (-2) * T (-2) : ℤ[T;T⁻¹]) = T (-(2 * (1 + 1))) := by rw [← T_add]; norm_num
    have h3 : (T 2 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; norm_num
    simp only [S_one, Polynomial.eval_X]
    linear_combination h1 - h2
  | add_two n ih1 ih2 =>
    have h1 : (T 2 * T (2 * ((n : ℤ) + 1 + 1)) : ℤ[T;T⁻¹]) = T (2 * ((n : ℤ) + 2 + 1)) := by
      rw [← T_add]; ring_nf
    have h2 : (T (-2) * T (2 * ((n : ℤ) + 1 + 1)) : ℤ[T;T⁻¹]) = T (2 * ((n : ℤ) + 1)) := by
      rw [← T_add]; ring_nf
    have h3 : (T 2 * T (-(2 * ((n : ℤ) + 1 + 1))) : ℤ[T;T⁻¹]) = T (-(2 * ((n : ℤ) + 1))) := by
      rw [← T_add]; ring_nf
    have h4 : (T (-2) * T (-(2 * ((n : ℤ) + 1 + 1))) : ℤ[T;T⁻¹]) =
        T (-(2 * ((n : ℤ) + 2 + 1))) := by
      rw [← T_add]; ring_nf
    simp only [S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    linear_combination (T 2 + T (-2)) * ih1 - ih2 + h1 + h2 - h3 - h4
  | neg_add_one n ih1 ih2 =>
    have h1 : (T 2 * T (2 * (-(n : ℤ) + 1)) : ℤ[T;T⁻¹]) = T (2 * (-(n : ℤ) + 1 + 1)) := by
      rw [← T_add]; ring_nf
    have h2 : (T (-2) * T (2 * (-(n : ℤ) + 1)) : ℤ[T;T⁻¹]) = T (2 * (-(n : ℤ) - 1 + 1)) := by
      rw [← T_add]; ring_nf
    have h3 : (T 2 * T (-(2 * (-(n : ℤ) + 1))) : ℤ[T;T⁻¹]) = T (-(2 * (-(n : ℤ) - 1 + 1))) := by
      rw [← T_add]; ring_nf
    have h4 : (T (-2) * T (-(2 * (-(n : ℤ) + 1))) : ℤ[T;T⁻¹]) =
        T (-(2 * (-(n : ℤ) + 1 + 1))) := by
      rw [← T_add]; ring_nf
    rw [S_sub_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    linear_combination (T 2 + T (-2)) * ih1 - ih2 + h1 + h2 - h3 - h4

/-- The printed `⟨e_i⟩ = (-1)^i [i + 1]` at the level of the Chebyshev polynomial, in the
variable `δ = -A² - A⁻²` of the bracket of one circle:
`(A² - A⁻²) (-1)^n e_n(-A² - A⁻²) = A^{2(n+1)} - A^{-2(n+1)}`, every `n ∈ ℤ`.

See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-def-colored-jones-polynomial. -/
theorem chebyshevS_eval_delta (n : ℤ) :
    (T 2 - T (-2)) * ((n.negOnePow : ℤ) • (S ℤ[T;T⁻¹] n).eval (-T 2 - T (-2))) =
      T (2 * (n + 1)) - T (-(2 * (n + 1))) := by
  have hsq : ((n.negOnePow : ℤ) : ℤ[T;T⁻¹]) * ((n.negOnePow : ℤ) : ℤ[T;T⁻¹]) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul,
      Units.val_one, Int.cast_one]
  rw [show -T 2 - T (-2) = -(T 2 + T (-2) : ℤ[T;T⁻¹]) by ring, chebyshevS_eval_neg, zsmul_eq_mul]
  linear_combination ((T 2 - T (-2)) * (S ℤ[T;T⁻¹] n).eval (T 2 + T (-2))) * hsq +
    chebyshevS_eval_quantum n

end Kauffman
