/-
Tests for the SO(3) invariant of Reshetikhin and Turaev of a 3-manifold with a framed link.
-/
import Canon.WRT.SO3Pair
import Canon.WRT.Pair.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Linking.Sanity
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.LinkPoly.Witnesses.Cables
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.WRT.ChebyshevSumOdd
import Canon.Lemmas.WRT.HopfFibreTrace
import Canon.Lemmas.WRT.PairDiagramExamples
import Canon.Lemmas.WRT.SO3PairHopf
import Canon.Lemmas.WRT.SO3PairLens
import Canon.Lemmas.WRT.SO3PairTools

/-!
# Tests for `WRT.IsSO3PairValue`

* `RT^ζ(S³, ∅) = 1`, on the empty diagram and on the unknots with framing `1` and `-1` as
  surgery components: at `N = 5` for every root of unity of order `10`, and for every odd `N ≥ 3`
  at `ζ = exp(π i / N)`;
* `RT^ζ(S³, L) = ⟨L⟩` for a framed link `L` in the 3-sphere, which is the invariant `⟨S³, L⟩` of
  `WRT.IsPairValue` divided by `η`; the unknot with framing `n` has the value
  `(-ζ³) ^ n (-ζ² - ζ⁻²)`, on the round circle and on the circle with a kink;
* `RT^ζ(S¹ × S², ∅) = -N / (ζ² - ζ⁻²)²`, on the unknot with framing `0`;
* the lens spaces `L(p, 1)`, `p ≠ 0`, on the unknot with framing `p`: Lickorish's formula
  `exp(sign(p) (3/N + (N+1)/4) π i) / (√N sin(2π/N)) ∑_n sin²(2(n+1)π/N) (-ζ)^(p(n²+2n))` for
  every odd `N ≥ 3` at `ζ = exp(π i / N)`, and for `L(2, 1)` the values `ζ² + ζ⁻²` at `N = 5` and
  `-(ζ⁴ + 1 + ζ⁻⁴)` at `N = 7`, where the Kirby colour has the colours `e_0`, `e_1`, `e_2` with
  the twist factors `1`, `-ζ³`, `ζ⁸`;
* the circle fibre of `S¹ × S²` has the value `0` for `N ≥ 5`, on the Hopf link: the Kirby colour
  kills the strand that passes through the surgery component;
* a surgery circle with framing `ε = ±1` around a strand with framing `k`, on the Hopf link at
  `N = 5` and at `N = 7`: the formula gives `(-ζ³) ^ (k - ε) (-ζ² - ζ⁻²)`, its value on the unknot
  with framing `k - ε`;
* two linked surgery components, on the Hopf link at `N = 5`: with the framings `0` and `k` the
  linking matrix has one positive and one negative eigenvalue whatever the sign of `k`, and the
  formula gives `1`, the value of the 3-sphere with the empty link;
* a chiral manifold: surgery on the right-handed trefoil with framing `1`, which gives the
  Poincaré homology sphere with its orientation reversed, has the value
  `1 + q⁻¹ (1 + q⁻¹) (1 - q⁻³)` at `N = 5`, where `q = ζ⁴`, and not its complex conjugate;
* a pair has a value exactly when `N ≥ 3` is odd, `ζ` has order `2N` and the pair has a value
  `⟨M, L⟩` in the sense of `WRT.IsPairValue`; so Euclidean space and the empty manifold have no
  value, and there is no value at an even `N`, at `N = 1` or at a root of unity of another order.
-/

namespace WRT.SO3PairSanity

open scoped Manifold ContDiff
open Metric Diagram Polynomial

/-- The round circle: the code without crossings with one circle. -/
def circle : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩

/-- On a diagram without crossings the quotient is a product over the circles divided by the
brackets of the coloured unknots `U₊` and `U₋`, one for each surgery circle with positive and
with negative framing. -/
theorem so3PairDiagramValue_of_numCrossings_eq_zero (N : ℕ) (ζ : ℂˣ) (D : PD)
    (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool)
    (h0 : D.numCrossings = 0) :
    WRT.so3PairDiagramValue N ζ D o f c =
      (∏ a, if c a = true then WRT.colouredStabilizer ζ (Finset.range ((N - 1) / 2)) (f a)
        else (((-ζ ^ 3) ^ f a : ℂˣ) : ℂ) * (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2)) /
      (WRT.colouredStabilizer ζ (Finset.range ((N - 1) / 2)) 1 ^
          Fintype.card {a : {a // c a = true} // 0 < f a} *
        WRT.colouredStabilizer ζ (Finset.range ((N - 1) / 2)) (-1) ^
          Fintype.card {a : {a // c a = true} // f a < 0}) := by
  unfold WRT.so3PairDiagramValue
  rw [WRT.posInertia_submatrix_of_numCrossings_eq_zero D o f c h0,
    WRT.negInertia_submatrix_of_numCrossings_eq_zero D o f c h0,
    LinkPoly.multiBracketAt_of_numCrossings_eq_zero ζ D h0]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [D.linking_of_numCrossings_eq_zero o h0, sub_zero]
  split_ifs with hca
  · unfold WRT.colouredStabilizer
    rw [WRT.neg_sq_sub_inv_sq]
  · have h1 : WRT.twistFactor ζ 1 = -ζ ^ 3 := by simp [WRT.twistFactor]
    rw [h1]
    simp

/-- On a diagram all of whose components are link components the quotient is the Kauffman state
sum of the diagram times `(-ζ³) ^ (f a - w a)` for every component `a`, where `w a` is the writhe
of `a`. -/
theorem so3PairDiagramValue_of_forall_false (N : ℕ) (ζ : ℂˣ) (D : PD) (o : D.Orientation)
    (f : D.Component → ℤ) :
    WRT.so3PairDiagramValue N ζ D o f (fun _ => false) =
      (∏ a, (((-ζ ^ 3) ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * LinkPoly.bracketAt ζ D := by
  have hc : IsEmpty {a : D.Component // (fun _ => false) a = true} :=
    ⟨fun a => Bool.noConfusion a.2⟩
  have h1 : WRT.twistFactor ζ 1 = -ζ ^ 3 := by simp [WRT.twistFactor]
  unfold WRT.so3PairDiagramValue
  rw [Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty,
    ← LinkPoly.multiBracketAt_C_mul_X, h1]
  simp

/-- On the round circle with the integer `1` or `-1` as a surgery component the quotient is
`⟨(U_ε, ω_N)⟩ / ⟨(U_ε, ω_N)⟩`, which is `1` when the brackets of the coloured unknots `U₊` and
`U₋` are not zero. -/
theorem so3PairDiagramValue_circle (N : ℕ) (ζ : ℂˣ) (o : circle.Orientation) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1)
    (hp : WRT.colouredStabilizer ζ (Finset.range ((N - 1) / 2)) 1 ≠ 0)
    (hn : WRT.colouredStabilizer ζ (Finset.range ((N - 1) / 2)) (-1) ≠ 0) :
    WRT.so3PairDiagramValue N ζ circle o (fun _ => ε) (fun _ => true) = 1 := by
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have c1 : Fintype.card {a : circle.Component // (fun _ => true) a = true} = 1 := by
    rw [← hcard]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  rw [so3PairDiagramValue_of_numCrossings_eq_zero N ζ circle o _ _ rfl,
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy, if_pos rfl]
  rcases hε with rfl | rfl
  · have c2 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // (0 : ℤ) < 1} = 1 := by
      rw [← c1]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => by norm_num)
    have c3 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // (1 : ℤ) < 0} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by norm_num)⟩
    rw [c2, c3, pow_one, pow_zero, mul_one]
    exact div_self hp
  · have c2 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // (0 : ℤ) < -1} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by norm_num)⟩
    have c3 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // (-1 : ℤ) < 0} = 1 := by
      rw [← c1]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => by norm_num)
    rw [c2, c3, pow_one, pow_zero, one_mul]
    exact div_self hn

/-! ### The 3-sphere -/

/-- Example. `RT^ζ(S³, ∅) = 1` for every odd `N ≥ 3` and every root of unity `ζ` of order `2N`:
the 3-sphere with the empty link is presented by the empty diagram, on which the bracket is `1`
and there are no unknots to divide by. -/
theorem isSO3PairValue_sphere :
    ∀ (N : ℕ) (ζ : ℂˣ), Odd N → 3 ≤ N → orderOf ζ = 2 * N →
      WRT.IsSO3PairValue N ζ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3)
        (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) 1 := by
  intro N ζ hN h3 hζ
  obtain ⟨D, o, f, hE, hD⟩ := WRT.exists_isPairDiagram_sphere_of_isEmpty
  have h0 : D.numCrossings = 0 := by
    by_contra h
    exact isEmptyElim (D.componentOf ((⟨0, by omega⟩ : Fin D.numCrossings), 0))
  refine ⟨hN, h3, hζ, D, o, f, fun _ => false, hD _, ?_⟩
  have hl : D.loops = 0 := by
    rw [← PD.card_component_of_numCrossings_eq_zero D h0]
    exact Fintype.card_eq_zero
  rw [so3PairDiagramValue_of_forall_false, Finset.univ_eq_empty, Finset.prod_empty,
    LinkPoly.bracketAt_of_numCrossings_eq_zero ζ D h0, hl, pow_zero, mul_one]

/-- Property. `RT^ζ(S³, L) = ⟨L⟩` for a framed link `L` in the 3-sphere: a pair presented by a
framed link diagram `(D, f)` without surgery components has the value
`∏_a (-ζ³) ^ (f a - w a) ⟨D⟩`, the Kauffman bracket of the framed link, where `⟨D⟩` is the
Kauffman state sum of the diagram and `w a` the writhe of the component `a`.  The invariant
`⟨S³, L⟩` of `WRT.IsPairValue` at the same root of unity is `η` times this number. -/
theorem isSO3PairValue_of_isPairDiagram_false :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (N : ℕ)
      (ζ : ℂˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      Odd N → 3 ≤ N → orderOf ζ = 2 * N → WRT.IsPairDiagram D o f (fun _ => false) M oM Λ →
        WRT.IsSO3PairValue N ζ M oM Λ
            ((∏ a, (((-ζ ^ 3) ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * LinkPoly.bracketAt ζ D) ∧
          WRT.IsPairValue N ζ M oM Λ
            (WRT.eta N ζ * ((∏ a, (((-ζ ^ 3) ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) *
              LinkPoly.bracketAt ζ D)) := by
  intro E _ _ H _ I M _ _ _ oM Λ N ζ D o f hN h3 hζ h
  exact ⟨⟨hN, h3, hζ, D, o, f, fun _ => false, h,
    (so3PairDiagramValue_of_forall_false N ζ D o f).symm⟩,
    PairSanity.isPairValue_of_isPairDiagram_false E H I M oM Λ N ζ D o f h⟩

/-- Value. For every integer `n` the 3-sphere contains a non-empty framed link, an annulus
around an unknot whose edge links the core `n` times, which the round circle with the integer
`n` as a link component presents; its value is `(-ζ³) ^ n (-ζ² - ζ⁻²)`, the Kauffman bracket of
the unknot with framing `n`. -/
theorem isSO3PairValue_sphere_unknot :
    ∀ (n : ℤ) (o : circle.Orientation),
      ∃ Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (Λ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty ∧
          ∀ (N : ℕ) (ζ : ℂˣ), Odd N → 3 ≤ N → orderOf ζ = 2 * N →
            WRT.IsSO3PairValue N ζ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
                (Manifold.sphereOrientation 3) Λ
                (WRT.so3PairDiagramValue N ζ circle o (fun _ => n) fun _ => false) ∧
              WRT.so3PairDiagramValue N ζ circle o (fun _ => n) (fun _ => false) =
                (((-ζ ^ 3) ^ n : ℂˣ) : ℂ) * (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) := by
  intro n o
  obtain ⟨Λ, hne, hdiag, -⟩ := PairSanity.isPairValue_sphere_unknot n o
  refine ⟨Λ, hne, fun N ζ hN h3 hζ => ⟨⟨hN, h3, hζ, circle, o, fun _ => n, fun _ => false,
    hdiag, rfl⟩, ?_⟩⟩
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  rw [so3PairDiagramValue_of_forall_false, Fintype.prod_eq_single x fun y hy => absurd (hx y) hy,
    circle.linking_of_numCrossings_eq_zero o rfl, sub_zero,
    LinkPoly.bracketAt_of_numCrossings_eq_zero ζ circle rfl]
  simp [circle]

/-- Value with a crossing. The pair of the 3-sphere and the annulus around an unknot whose edge
links the core `n` times is presented by the round circle with the integer `n` and also by the
circle with one positive kink, of writhe `1`, with the same integer `n`; the number that the
formula gives on the kinked diagram is a value of the pair, and it is `(-ζ³) ^ n (-ζ² - ζ⁻²)`,
the value computed on the round circle: the kink enters the state sum with the factor `-ζ³` and
is taken off by the exponent `n - 1`. -/
theorem isSO3PairValue_sphere_kinkCode :
    ∀ (n : ℤ) (o : circle.Orientation),
      ∃ Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        WRT.IsPairDiagram circle o (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ ∧
          WRT.IsPairDiagram (kinkCode 0) (kinkOrientation 0) (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ ∧
          ∀ (N : ℕ) (ζ : ℂˣ), Odd N → 3 ≤ N → orderOf ζ = 2 * N →
            WRT.IsSO3PairValue N ζ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
                (Manifold.sphereOrientation 3) Λ
                (WRT.so3PairDiagramValue N ζ (kinkCode 0) (kinkOrientation 0) (fun _ => n)
                  fun _ => false) ∧
              WRT.so3PairDiagramValue N ζ (kinkCode 0) (kinkOrientation 0) (fun _ => n)
                  (fun _ => false) =
                (((-ζ ^ 3) ^ n : ℂˣ) : ℂ) * (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) := by
  intro n o
  obtain ⟨Λ, hcirc, hkink, -⟩ := PairSanity.isPairValue_sphere_kinkCode n o
  refine ⟨Λ, hcirc, hkink, fun N ζ hN h3 hζ => ⟨⟨hN, h3, hζ, _, _, _, _, hkink, rfl⟩, ?_⟩⟩
  have hcard : Fintype.card (kinkCode 0).Component = 1 := by
    rw [PD.card_component]
    decide
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have hlink : (kinkCode 0).linking (kinkOrientation 0) x x = 1 := by
    unfold PD.linking
    rw [Finset.sum_filter, Fin.sum_univ_one, if_pos ⟨(hx _), (hx _)⟩]
    exact sign_kinkCode 0
  have h3 : (((-ζ ^ 3) ^ n : ℂˣ) : ℂ) = (((-ζ ^ 3) ^ (n - 1) : ℂˣ) : ℂ) * (-(ζ : ℂ) ^ 3) := by
    rw [show (-(ζ : ℂ) ^ 3) = (((-ζ ^ 3 : ℂˣ)) : ℂ) by simp, ← Units.val_mul, ← zpow_add_one,
      sub_add_cancel]
  rw [so3PairDiagramValue_of_forall_false, Fintype.prod_eq_single x fun y hy => absurd (hx y) hy,
    hlink, LinkPoly.bracketAt_kinkCode_zero, h3]
  ring

/-- Example. At `N = 5` and every root of unity `ζ` of order `10`, the round circle with the
integer `1` or `-1` as a surgery component presents the 3-sphere with the empty link, surgery on
the unknot with framing `±1` being the 3-sphere, and the formula gives
`⟨(U_ε, ω₅)⟩ / ⟨(U_ε, ω₅)⟩ = 1` on it, as on the empty diagram: the value does not depend on the
presentation. -/
theorem isSO3PairValue_sphere_circle :
    ∀ (ε : ℤ) (o : circle.Orientation), ε = 1 ∨ ε = -1 → ∀ ζ : ℂˣ, orderOf ζ = 10 →
      WRT.IsSO3PairValue 5 ζ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) ∅
          (WRT.so3PairDiagramValue 5 ζ circle o (fun _ => ε) fun _ => true) ∧
        WRT.so3PairDiagramValue 5 ζ circle o (fun _ => ε) (fun _ => true) = 1 := by
  intro ε o hε ζ hζ
  obtain ⟨hp, hn, hp0, hn0, -⟩ := WRT.colouredStabilizer_of_orderOf_eq_ten hζ
  exact ⟨⟨by decide, by norm_num, hζ, circle, o, fun _ => ε, fun _ => true,
    (PairSanity.isPairDiagram_sphere_circle ε o hε).1, rfl⟩,
    so3PairDiagramValue_circle 5 ζ o hε (by rw [hp]; exact hp0) (by rw [hn]; exact hn0)⟩

/-- Example. At the root of unity `ζ = exp(π i / N)`, for every odd `N ≥ 3`, the round circle
with the integer `1` or `-1` as a surgery component presents the 3-sphere with the empty link,
and the formula gives `1` on it, as on the empty diagram: the brackets `⟨(U₊, ω_N)⟩` and
`⟨(U₋, ω_N)⟩` of the denominator are not zero and cancel the numerator. -/
theorem isSO3PairValue_sphere_circle_exp :
    ∀ (N : ℕ) (ζ : ℂˣ), Odd N → 3 ≤ N → (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / N) →
      ∀ (ε : ℤ) (o : circle.Orientation), ε = 1 ∨ ε = -1 →
        WRT.IsSO3PairValue N ζ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (Manifold.sphereOrientation 3) ∅
            (WRT.so3PairDiagramValue N ζ circle o (fun _ => ε) fun _ => true) ∧
          WRT.so3PairDiagramValue N ζ circle o (fun _ => ε) (fun _ => true) = 1 := by
  intro N ζ hN h3 hζ ε o hε
  obtain ⟨hp0, hn0⟩ := WRT.colouredStabilizer_half_ne_zero hN h3 ζ hζ
  exact ⟨⟨hN, h3, WRT.orderOf_eq_two_mul_of_coe_eq (by omega) hζ, circle, o, fun _ => ε,
    fun _ => true, (PairSanity.isPairDiagram_sphere_circle ε o hε).1, rfl⟩,
    so3PairDiagramValue_circle N ζ o hε hp0 hn0⟩

/-! ### The product `S¹ × S²` -/

/-- Value. `RT^ζ(S¹ × S², ∅) = -N / (ζ² - ζ⁻²)²`: the manifold `S¹ × S²`, with any orientation
and with the empty link, is presented by the round circle with the integer `0` as a surgery
component, the number that the formula gives on it is `⟨(U₀, ω_N)⟩ = ∑_{i=0}^{(N-3)/2} [i+1]²`,
with no unknot to divide by, and `(ζ² - ζ⁻²)²` times this number is `-N`. -/
theorem isSO3PairValue_circle_prod_sphere :
    ∀ (N : ℕ) (ζ : ℂˣ), Odd N → 3 ≤ N → orderOf ζ = 2 * N → ∀ o : circle.Orientation,
      ((ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 *
          WRT.so3PairDiagramValue N ζ circle o (fun _ => 0) (fun _ => true) = -(N : ℂ) ∧
        ∀ oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
          (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          WRT.IsSO3PairValue N ζ (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅
            (WRT.so3PairDiagramValue N ζ circle o (fun _ => 0) fun _ => true) := by
  intro N ζ hN h3 hζ o
  have hdiag : ∀ oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      WRT.IsPairDiagram circle o (fun _ => 0) (fun _ => true)
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ := by
    intro oM
    obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ :=
      FramedDiagramSanity.isFramedDiagramOfSphere_unknot 0 o
    obtain ⟨-, T, hfr, h, g, ha, hb, hc⟩ := Kirby.isSurgery_unlink_one_toSphere_zero oM
    refine ⟨1, 0, ⟨(Knot.unlink 1).toSphere, fun _ => 0⟩, T, e, g, hfr,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩
    simp [Skein.bandSet]
  refine ⟨?_, fun oM => ⟨hN, h3, hζ, circle, o, fun _ => 0, fun _ => true, hdiag oM, rfl⟩⟩
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have c2 : Fintype.card {a : {a : circle.Component //
      (fun _ => true) a = true} // (0 : ℤ) < 0} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by norm_num)⟩
  have key := WRT.sq_mul_sum_eval_S_sq_of_odd (WRT.isPrimitiveRoot_of_orderOf_eq hζ) hN h3
    (Units.mul_inv ζ)
  rw [so3PairDiagramValue_of_numCrossings_eq_zero N ζ circle o _ _ rfl, c2,
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy, if_pos rfl,
    BracketSanity.colouredStabilizer_eq_sum]
  simp only [pow_zero, mul_one, div_one, zpow_zero, Units.val_one]
  exact key

/-! ### The lens spaces `L(p, 1)` -/

/-- On the round circle with an integer `p ≠ 0` as a surgery component the quotient is
`⟨(U_p, ω_N)⟩ / ⟨(U_±, ω_N)⟩`: the bracket of the unknot with framing `p` coloured by the Kirby
colour, divided by that of the unknot with framing `1` or `-1`, the sign of `p`. -/
theorem so3PairDiagramValue_circle_of_ne_zero (N : ℕ) (ζ : ℂˣ) (o : circle.Orientation) {p : ℤ}
    (hp : p ≠ 0) :
    WRT.so3PairDiagramValue N ζ circle o (fun _ => p) (fun _ => true) =
      WRT.colouredStabilizer ζ (Finset.range ((N - 1) / 2)) p /
        WRT.colouredStabilizer ζ (Finset.range ((N - 1) / 2)) (Int.sign p) := by
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have c1 : Fintype.card {a : circle.Component // (fun _ => true) a = true} = 1 := by
    rw [← hcard]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  rw [so3PairDiagramValue_of_numCrossings_eq_zero N ζ circle o _ _ rfl,
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy, if_pos rfl]
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have c2 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // (0 : ℤ) < p} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by omega)⟩
    have c3 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // p < 0} = 1 := by
      rw [← c1]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => hneg)
    rw [c2, c3, pow_one, pow_zero, one_mul, Int.sign_eq_neg_one_of_neg hneg]
  · have c2 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // (0 : ℤ) < p} = 1 := by
      rw [← c1]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => hpos)
    have c3 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // p < 0} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by omega)⟩
    rw [c2, c3, pow_one, pow_zero, mul_one, Int.sign_eq_one_of_pos hpos]

/-- Value. Lickorish's formula for the lens spaces `L(p, 1)`.  For every integer `p ≠ 0` there
is a Hausdorff oriented smooth 3-manifold `M`, homeomorphic to the lens space `L(|p|, 1)` and
obtained by surgery on the unknot with framing `p` (the round circle with the integer `p` as a
surgery component presents it), such that for every odd `N ≥ 3`, at `ζ = exp(π i / N)`,

`RT^ζ(M, ∅) = c ∑_n sin²(2(n+1)π/N) (-ζ)^(p(n²+2n))`,
`c = exp(sign(p) (3/N + (N+1)/4) π i) / (√N sin(2π/N))`,

the sum over `0 ≤ n ≤ N - 2`.  The twist factors `(-1)^n ζ^(n(n+2))` of all the colours enter
with the power `p`. -/
theorem isSO3PairValue_lensSpace :
    ∀ p : ℤ, p ≠ 0 → ∃ (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (_ : T2Space M) (oM : Manifold.Orientation (𝓡 3) M),
      Nonempty (Manifold3.LensSpace p.natAbs 1 ≃ₜ M) ∧
        ∀ (N : ℕ) (ζ : ℂˣ), Odd N → 3 ≤ N → (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / N) →
          WRT.IsSO3PairValue N ζ M oM ∅
            (((1 / (Real.sqrt N * Real.sin (2 * Real.pi / N)) : ℝ) : ℂ) *
              Complex.exp ((Int.sign p : ℂ) * (3 / N + (N + 1) / 4) * Real.pi * Complex.I) *
              ∑ n ∈ Finset.range (N - 1), (Real.sin (2 * (n + 1) * Real.pi / N) : ℂ) ^ 2 *
                (-Complex.exp (Real.pi * Complex.I / N)) ^ (p * ((n : ℤ) ^ 2 + 2 * n))) := by
  intro p hp
  obtain ⟨M, _, _, _, hT2, oM, hlens, hdiag⟩ := WRT.exists_isPairDiagram_lensSpace hp
  refine ⟨M, inferInstance, inferInstance, inferInstance, hT2, oM, hlens,
    fun N ζ hN h3 hζ => ⟨hN, h3, WRT.orderOf_eq_two_mul_of_coe_eq (by omega) hζ, circle,
      ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩,
      fun _ => p, fun _ => true, hdiag _, ?_⟩⟩
  rw [so3PairDiagramValue_circle_of_ne_zero N ζ _ hp,
    WRT.colouredStabilizer_half_div_sign hN h3 ζ hζ hp]

/-- Value. On the round circle with the integer `2` or `-2` as a surgery component, surgery on
the unknot with framing `±2`, the formula gives

* `ζ² + ζ⁻²` at `N = 5`, for every root of unity `ζ` of order `10`;
* `-(ζ⁴ + 1 + ζ⁻⁴)` at `N = 7`, for every root of unity `ζ` of order `14`: here the Kirby colour
  `ω₇` has the colours `e_0`, `e_1` and `e_2`, whose twist factors `1`, `-ζ³` and `ζ⁸` enter the
  numerator squared;

and so every pair that this diagram presents has these two numbers as values of `RT^ζ`. -/
theorem so3PairDiagramValue_circle_two :
    ∀ (p : ℤ), p = 2 ∨ p = -2 → ∀ o : circle.Orientation,
      ((∀ ζ : ℂˣ, orderOf ζ = 10 →
          WRT.so3PairDiagramValue 5 ζ circle o (fun _ => p) (fun _ => true) =
            (ζ : ℂ) ^ 2 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) ∧
        ∀ ζ : ℂˣ, orderOf ζ = 14 →
          WRT.so3PairDiagramValue 7 ζ circle o (fun _ => p) (fun _ => true) =
            -((ζ : ℂ) ^ 4 + 1 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4)) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
        (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M),
        WRT.IsPairDiagram circle o (fun _ => p) (fun _ => true) M oM Λ →
          (∀ ζ : ℂˣ, orderOf ζ = 10 →
            WRT.IsSO3PairValue 5 ζ M oM Λ ((ζ : ℂ) ^ 2 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
          ∀ ζ : ℂˣ, orderOf ζ = 14 →
            WRT.IsSO3PairValue 7 ζ M oM Λ (-((ζ : ℂ) ^ 4 + 1 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4)) := by
  intro p hp o
  have hp0 : p ≠ 0 := by rcases hp with rfl | rfl <;> norm_num
  have key : (∀ ζ : ℂˣ, orderOf ζ = 10 →
        WRT.so3PairDiagramValue 5 ζ circle o (fun _ => p) (fun _ => true) =
          (ζ : ℂ) ^ 2 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) ∧
      ∀ ζ : ℂˣ, orderOf ζ = 14 →
        WRT.so3PairDiagramValue 7 ζ circle o (fun _ => p) (fun _ => true) =
          -((ζ : ℂ) ^ 4 + 1 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4) := by
    refine ⟨fun ζ hζ => ?_, fun ζ hζ => ?_⟩
    · obtain ⟨h2, hm2, -⟩ := WRT.colouredStabilizer_two_of_orderOf_eq_ten hζ
      obtain ⟨h1, hm1, h10, hm10, -⟩ := WRT.colouredStabilizer_of_orderOf_eq_ten hζ
      have h1ne : WRT.colouredStabilizer ζ (Finset.range 2) 1 ≠ 0 := by
        rw [h1]
        exact h10
      have hm1ne : WRT.colouredStabilizer ζ (Finset.range 2) (-1) ≠ 0 := by
        rw [hm1]
        exact hm10
      rw [so3PairDiagramValue_circle_of_ne_zero 5 ζ o hp0]
      rcases hp with rfl | rfl
      · exact (div_eq_iff h1ne).2 h2
      · exact (div_eq_iff hm1ne).2 hm2
    · obtain ⟨h2, hm2⟩ := WRT.colouredStabilizer_two_of_orderOf_eq_fourteen hζ
      obtain ⟨-, -, h10, hm10⟩ := WRT.colouredStabilizer_of_orderOf_eq_fourteen hζ
      rw [so3PairDiagramValue_circle_of_ne_zero 7 ζ o hp0]
      rcases hp with rfl | rfl
      · exact (div_eq_iff h10).2 h2
      · exact (div_eq_iff hm10).2 hm2
  exact ⟨key, fun E _ _ H _ I M _ _ _ oM Λ h =>
    ⟨fun ζ hζ => ⟨by decide, by norm_num, hζ, circle, o, fun _ => p, fun _ => true, h,
      (key.1 ζ hζ).symm⟩,
    fun ζ hζ => ⟨by decide, by norm_num, hζ, circle, o, fun _ => p, fun _ => true, h,
      (key.2 ζ hζ).symm⟩⟩⟩

/-- Value. The lens space `L(2, 1)`: for `p = 2` and for `p = -2` there is a Hausdorff oriented
smooth 3-manifold `M`, homeomorphic to the lens space `L(2, 1)` and obtained by surgery on the
unknot with framing `p`, with

* `RT^ζ(M, ∅) = ζ² + ζ⁻²` at `N = 5`, for every root of unity `ζ` of order `10`;
* `RT^ζ(M, ∅) = -(ζ⁴ + 1 + ζ⁻⁴)` at `N = 7`, for every root of unity `ζ` of order `14`. -/
theorem isSO3PairValue_lensSpace_two :
    ∀ p : ℤ, p = 2 ∨ p = -2 → ∃ (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (_ : T2Space M) (oM : Manifold.Orientation (𝓡 3) M),
      Nonempty (Manifold3.LensSpace 2 1 ≃ₜ M) ∧
        (∀ ζ : ℂˣ, orderOf ζ = 10 →
          WRT.IsSO3PairValue 5 ζ M oM ∅ ((ζ : ℂ) ^ 2 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
        ∀ ζ : ℂˣ, orderOf ζ = 14 →
          WRT.IsSO3PairValue 7 ζ M oM ∅ (-((ζ : ℂ) ^ 4 + 1 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4)) := by
  intro p hp
  have hp0 : p ≠ 0 := by rcases hp with rfl | rfl <;> norm_num
  have habs : p.natAbs = 2 := by rcases hp with rfl | rfl <;> rfl
  obtain ⟨M, _, _, _, hT2, oM, hlens, hdiag⟩ := WRT.exists_isPairDiagram_lensSpace hp0
  rw [habs] at hlens
  have o : circle.Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  exact ⟨M, inferInstance, inferInstance, inferInstance, hT2, oM, hlens,
    (so3PairDiagramValue_circle_two p hp o).2 _ _ _ M oM ∅ (hdiag o)⟩

/-! ### The circle fibre of `S¹ × S²` -/

/-- Value with crossings. On the standard code of the Hopf link with one surgery component `a`
of framing `0`, the component through the dart `0` of the first crossing, and one link component,
the numerator is the Kirby colour at `-ζ⁴ - ζ⁻⁴` times the bracket of the link component; for
every odd `N ≥ 5` the first factor vanishes and the quotient is `0`.  So every pair that this
diagram presents has the value `0`: the Kirby colour on the surgery component kills the strand
that passes through it. -/
theorem so3PairDiagramValue_hopf :
    ∀ (N : ℕ) (ζ : ℂˣ), Odd N → 5 ≤ N → orderOf ζ = 2 * N →
      ∀ (f : LinkPoly.HomflyExample.hopf.Component → ℤ)
        (a : LinkPoly.HomflyExample.hopf.Component),
        a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) → f a = 0 →
          WRT.so3PairDiagramValue N ζ LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
              (fun x => decide (x = a)) = 0 ∧
            ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
              (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
              [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M),
              WRT.IsPairDiagram LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
                  (fun x => decide (x = a)) M oM Λ →
                WRT.IsSO3PairValue N ζ M oM Λ 0 := by
  intro N ζ hN h5 hζ f a ha hf
  subst ha
  have hval : WRT.so3PairDiagramValue N ζ LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
      f (fun a => decide
        (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) = 0 := by
    have hne := LinkPoly.HomflyExample.hopf_component.1
    have key := WRT.sum_eval_S_mul_eval_S_eq_zero_of_odd (WRT.isPrimitiveRoot_of_orderOf_eq hζ) hN
      (Units.mul_inv ζ) (j := 1) le_rfl (by omega)
    have hzero : (WRT.twistedColor ζ (Finset.range ((N - 1) / 2)) 0).eval
        (-(ζ : ℂ) ^ 4 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4) = 0 := by
      unfold WRT.twistedColor
      rw [eval_finsetSum, ← key]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_mul, eval_C, zpow_zero, Units.val_one, mul_one, WRT.neg_sq_sub_inv_sq]
    have hf' : f (LinkPoly.HomflyExample.hopf.componentOf
        (LinkPoly.HomflyExample.hopfCrossing 0, 0)) = 0 := hf
    unfold WRT.so3PairDiagramValue
    rw [LinkPoly.multiBracketAt_hopf_of_support_subset_one ζ _ (by
      show (ite _ _ _ : ℂ[X]).support ⊆ {1}
      rw [if_neg (by rw [decide_eq_true_iff]; exact fun h => hne h.symm)]
      exact support_C_mul_X_subset _)]
    show (ite _ _ _ : ℂ[X]).eval _ * _ / _ = 0
    rw [if_pos (by rw [decide_eq_true_iff]; rfl), Kirby.linking_flatHopfOrientation, if_pos rfl,
      sub_zero, hf', hzero, zero_mul, zero_div]
  exact ⟨hval, fun E _ _ H _ I M _ _ _ oM Λ h =>
    ⟨hN, by omega, hζ, _, _, f, _, h, hval.symm⟩⟩

/-- Example with crossings. Let `(M, o)` be an oriented 3-manifold with a diffeomorphism `φ`
onto `S¹ × S²`.  There are a knot in `M` with a tube `TK` which `φ` carries to a product, the
point with the circle coordinate `t` and the disc coordinate `w` going to `(e^{it}, ψ w)`, so
that the knot is a circle fibre, and a framed link `Λ`, the band of this tube, such that the pair
`(M, Λ)` is presented by the standard code of the Hopf link: surgery with framing `0` on one
component gives `M` and the other component becomes the fibre.  For every odd `N ≥ 5` and every
root of unity `ζ` of order `2N` the pair has the value `0`, which the formula gives on this
presentation, the Kirby colour on the surgery component killing the strand that passes through
it: `RT^ζ(S¹ × S², S¹ × {x}) = 0`. -/
theorem isSO3PairValue_circle_prod_sphere_fibre :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
        (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Λ : Skein.FramedLink (𝓡 3) M)
        (f : LinkPoly.HomflyExample.hopf.Component → ℤ),
        (∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w)) ∧
          (Λ : Set M) = Skein.bandSet (fun (j : Fin 1) (q : ℝ × ℝ) => TK j (q.1, (q.2 : ℂ))) ∧
          f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 0 ∧
          WRT.IsPairDiagram LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
            (fun a => decide
              (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) M o Λ ∧
          ∀ (N : ℕ) (ζ : ℂˣ), Odd N → 5 ≤ N → orderOf ζ = 2 * N →
            WRT.IsSO3PairValue N ζ M o Λ 0 := by
  intro M _ _ _ o φ
  let T : Knot.Tube Kirby.complexHopf := Kirby.hopfTube 0
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + 1) :=
    ⟨Kirby.complexHopf, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩
  obtain ⟨g, K, TK, ψ, hsurg, hTK, hψ⟩ := Kirby.exists_surgery_circle_prod_sphere_hopfTube
    (T.sublink (Fin.castAddEmb 1)) (fun p => rfl) o φ
  have hf0 : L.framing 0 = 0 := by
    show (T.corePair 0).sphereLinkingNumber 0 1 = 0
    rw [Kirby.corePair_hopfTube, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  have hdiag : WRT.IsPairDiagram LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
      (fun a => L.framing (Kirby.hopfLabel a))
      (fun a => decide
        (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) M o
      (TK.band (Function.Embedding.refl (Fin 1))) := by
    refine ⟨1, 1, L, T, Kirby.hopfLabel, g, fun i => rfl,
      ⟨Kirby.hopfLabel_bijective, Kirby.flatHopf, Kirby.flatHopfDiagram, Kirby.flatHopfComp,
        Kirby.flatHopfPar, Kirby.isotopic_complexHopf_flatHopf,
        Kirby.flatHopfDiagram_isProjectionOf, Kirby.isMarking_hopf, Kirby.hopfLabel_componentOf,
        fun s => rfl⟩, fun a => ?_, hsurg, ?_⟩
    · rw [decide_eq_true_iff]
      constructor
      · intro h
        exact ⟨0, by rw [Kirby.hopfLabel, if_pos h]; rfl⟩
      · rintro ⟨i, hi⟩
        by_contra hne
        rw [Kirby.hopfLabel, if_neg hne] at hi
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact absurd hi (by decide)
    · ext x
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ⟨T 1 (s, (t : ℂ)), ⟨0, s, t, ht, rfl⟩, hTK (s, (t : ℂ))⟩
      · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ⟨0, s, t, ht, (hTK (s, (t : ℂ))).symm⟩
  have hf : (fun a => L.framing (Kirby.hopfLabel a))
      (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 0 := by
    show L.framing (Kirby.hopfLabel _) = 0
    rw [Kirby.hopfLabel, if_pos rfl]
    exact hf0
  exact ⟨K, TK, ψ, TK.band (Function.Embedding.refl (Fin 1)),
    fun a => L.framing (Kirby.hopfLabel a), hψ, rfl, hf, hdiag, fun N ζ hN h5 hζ =>
      (so3PairDiagramValue_hopf N ζ hN h5 hζ _ _ rfl hf).2 _ _ _ M o _ hdiag⟩

/-! ### A surgery circle around a strand -/

/-- Value with a surgery circle around a strand. At `N = 5`, for every root of unity `ζ` of order
`10`: on the standard code of the Hopf link whose component `a` through the dart `0` of the first
crossing is a surgery component with framing `ε = ±1`, the other component `b` being a link
component with framing `k`, the formula gives `(-ζ³) ^ (k - ε) (-ζ² - ζ⁻²)`, the number that it
gives on the round circle with the integer `k - ε` as a link component; and so every pair that
this diagram presents has this number as a value of `RT^ζ`.  This is how the formula must behave
under the Kirby move that removes the surgery circle: surgery on an unknot with framing `ε`
gives the 3-sphere back and puts `-ε` full twists into a strand that passes through it. -/
theorem so3PairDiagramValue_hopf_surgery_circle :
    ∀ (ζ : ℂˣ), orderOf ζ = 10 → ∀ (ε : ℤ), ε = 1 ∨ ε = -1 →
      ∀ (f : LinkPoly.HomflyExample.hopf.Component → ℤ) (o : circle.Orientation)
        (a b : LinkPoly.HomflyExample.hopf.Component),
        a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) →
        b = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) → f a = ε →
          WRT.so3PairDiagramValue 5 ζ LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
              (fun x => decide (x = a)) =
            (((-ζ ^ 3) ^ (f b - ε) : ℂˣ) : ℂ) * (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) ∧
          WRT.so3PairDiagramValue 5 ζ LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
              (fun x => decide (x = a)) =
            WRT.so3PairDiagramValue 5 ζ circle o (fun _ => f b - ε) (fun _ => false) ∧
          ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
            (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
            [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M),
            WRT.IsPairDiagram LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
                (fun x => decide (x = a)) M oM Λ →
              WRT.IsSO3PairValue 5 ζ M oM Λ
                ((((-ζ ^ 3) ^ (f b - ε) : ℂˣ) : ℂ) * (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  intro ζ hζ ε hε f o a b ha hb hf
  subst ha hb
  have hne := LinkPoly.HomflyExample.hopf_component.1
  obtain ⟨hp, hn, hp0, hn0, -⟩ := WRT.colouredStabilizer_of_orderOf_eq_ten hζ
  have h1 : WRT.twistFactor ζ 1 = -ζ ^ 3 := by simp [WRT.twistFactor]
  have hc : ∀ a : LinkPoly.HomflyExample.hopf.Component,
      decide (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = true ↔
        a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) :=
    fun a => decide_eq_true_iff
  have hval : WRT.so3PairDiagramValue 5 ζ LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
      f (fun a => decide
        (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) =
      (((-ζ ^ 3) ^ (f (LinkPoly.HomflyExample.hopf.componentOf
        ((0 : Fin 2), (1 : ZMod 4))) - ε) : ℂˣ) : ℂ) *
        (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) := by
    unfold WRT.so3PairDiagramValue
    rw [WRT.posInertia_submatrix_of_forall_iff _ _ _ _ hc,
      WRT.negInertia_submatrix_of_forall_iff _ _ _ _ hc,
      WRT.multiBracketAt_hopf_of_orderOf_eq_ten hζ hε
        (f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)))) _
        (by
          show (ite _ _ _ : ℂ[X]) = _
          rw [if_pos (by rw [decide_eq_true_iff]; rfl), Kirby.linking_flatHopfOrientation,
            if_pos rfl, sub_zero]
          exact congrArg _ hf)
        (by
          show (ite _ _ _ : ℂ[X]) = _
          rw [if_neg (by rw [decide_eq_true_iff]; exact fun h => hne h.symm),
            Kirby.linking_flatHopfOrientation, if_pos rfl, sub_zero]
          rfl), hf, h1]
    rcases hε with rfl | rfl
    · rw [if_pos one_pos, if_neg (by norm_num), pow_one, pow_zero, mul_one,
        mul_div_cancel_left₀ _ (by rw [hp]; exact hp0)]
    · rw [if_neg (by norm_num), if_pos (by norm_num), pow_one, pow_zero, one_mul,
        mul_div_cancel_left₀ _ (by rw [hn]; exact hn0)]
  obtain ⟨Λ, -, hcirc⟩ := isSO3PairValue_sphere_unknot
    (f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) - ε) o
  exact ⟨hval, hval.trans (hcirc 5 ζ (by decide) (by norm_num) hζ).2.symm,
    fun E _ _ H _ I M _ _ _ oM Λ h =>
      ⟨by decide, by norm_num, hζ, _, _, f, _, h, hval.symm⟩⟩

/-- Value with a surgery circle around a strand, with three colours. At `N = 7`, for every root
of unity `ζ` of order `14`, where the Kirby colour `ω₇` has the colours `e_0`, `e_1` and `e_2`:
on the standard code of the Hopf link whose component through the dart `0` of the first crossing
is a surgery component with framing `ε = ±1`, the other being a link component with framing `k`,
the formula gives `(-ζ³) ^ (k - ε) (-ζ² - ζ⁻²)`, the number that it gives on the round circle
with the integer `k - ε` as a link component: the Kirby move that removes the surgery circle
puts `-ε` full twists into the strand, as at `N = 5`. -/
theorem so3PairDiagramValue_hopf_surgery_circle_seven :
    ∀ (ζ : ℂˣ), orderOf ζ = 14 → ∀ (ε : ℤ), ε = 1 ∨ ε = -1 →
      ∀ (f : LinkPoly.HomflyExample.hopf.Component → ℤ) (o : circle.Orientation),
        f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = ε →
          WRT.so3PairDiagramValue 7 ζ LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
              (fun a => decide
                (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) =
            (((-ζ ^ 3) ^ (f (LinkPoly.HomflyExample.hopf.componentOf
              ((0 : Fin 2), (1 : ZMod 4))) - ε) : ℂˣ) : ℂ) *
              (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) ∧
          WRT.so3PairDiagramValue 7 ζ LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
              (fun a => decide
                (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) =
            WRT.so3PairDiagramValue 7 ζ circle o
              (fun _ => f (LinkPoly.HomflyExample.hopf.componentOf
                ((0 : Fin 2), (1 : ZMod 4))) - ε) (fun _ => false) := by
  intro ζ hζ ε hε f o hf
  have hne := LinkPoly.HomflyExample.hopf_component.1
  obtain ⟨-, -, hp0, hn0⟩ := WRT.colouredStabilizer_of_orderOf_eq_fourteen hζ
  have h1 : WRT.twistFactor ζ 1 = -ζ ^ 3 := by simp [WRT.twistFactor]
  have hc : ∀ a : LinkPoly.HomflyExample.hopf.Component,
      decide (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = true ↔
        a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) :=
    fun a => decide_eq_true_iff
  have hval : WRT.so3PairDiagramValue 7 ζ LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
      f (fun a => decide
        (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) =
      (((-ζ ^ 3) ^ (f (LinkPoly.HomflyExample.hopf.componentOf
        ((0 : Fin 2), (1 : ZMod 4))) - ε) : ℂˣ) : ℂ) *
        (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) := by
    unfold WRT.so3PairDiagramValue
    rw [WRT.posInertia_submatrix_of_forall_iff _ _ _ _ hc,
      WRT.negInertia_submatrix_of_forall_iff _ _ _ _ hc,
      WRT.multiBracketAt_hopf_of_orderOf_eq_fourteen hζ hε
        (f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)))) _
        (by
          show (ite _ _ _ : ℂ[X]) = _
          rw [if_pos (by rw [decide_eq_true_iff]; rfl), Kirby.linking_flatHopfOrientation,
            if_pos rfl, sub_zero]
          exact congrArg _ hf)
        (by
          show (ite _ _ _ : ℂ[X]) = _
          rw [if_neg (by rw [decide_eq_true_iff]; exact fun h => hne h.symm),
            Kirby.linking_flatHopfOrientation, if_pos rfl, sub_zero]
          rfl), hf, h1]
    rcases hε with rfl | rfl
    · rw [if_pos one_pos, if_neg (by norm_num), pow_one, pow_zero, mul_one,
        mul_div_cancel_left₀ _ hp0]
    · rw [if_neg (by norm_num), if_pos (by norm_num), pow_one, pow_zero, one_mul,
        mul_div_cancel_left₀ _ hn0]
  obtain ⟨Λ, -, hcirc⟩ := isSO3PairValue_sphere_unknot
    (f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) - ε) o
  exact ⟨hval, hval.trans (hcirc 7 ζ (by decide) (by norm_num) hζ).2.symm⟩

/-! ### Two linked surgery components -/

/-- Value with two linked surgery components. At `N = 5`, for every root of unity `ζ` of order
`10`: on the standard code of the Hopf link with both components as surgery components, the
component `a` through the dart `0` of the first crossing with framing `0` and the other with any
framing `k`, the formula gives `1`; so every pair that this diagram presents has the value `1`
of the 3-sphere with the empty link.  The linking matrix of the two components, with the rows
`(0, 1)` and `(1, k)`, has determinant `-1`, so it has one positive and one negative eigenvalue
whatever the sign of `k`, and the numerator `⟨(L_M, ω₅)⟩ = 1 + δ²` is divided by
`⟨(U₊, ω₅)⟩ ⟨(U₋, ω₅)⟩`.  This is how the formula must behave under the Kirby moves that remove
a component together with a meridian of framing `0`. -/
theorem so3PairDiagramValue_hopf_of_forall_true :
    ∀ (ζ : ℂˣ), orderOf ζ = 10 →
      ∀ (f : LinkPoly.HomflyExample.hopf.Component → ℤ)
        (a : LinkPoly.HomflyExample.hopf.Component),
        a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) → f a = 0 →
          WRT.so3PairDiagramValue 5 ζ LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
              (fun _ => true) = 1 ∧
            ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
              (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
              [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M),
              WRT.IsPairDiagram LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
                  (fun _ => true) M oM Λ →
                WRT.IsSO3PairValue 5 ζ M oM Λ 1 := by
  intro ζ hζ f a ha hf
  subst ha
  obtain ⟨hne, hall⟩ := LinkPoly.HomflyExample.hopf_component
  obtain ⟨hp, hn, hp0, hn0, -⟩ := WRT.colouredStabilizer_of_orderOf_eq_ten hζ
  obtain ⟨e5, hΦ⟩ := WRT.pow_five_of_orderOf_eq_ten hζ
  obtain ⟨hδ, -, -, -⟩ := WRT.loop_of_orderOf_eq_ten hζ
  have hzw : (ζ : ℂ) * ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hw : ((ζ⁻¹ : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 4 := by
    linear_combination (-(ζ : ℂ) ^ 4) * hzw + ((ζ⁻¹ : ℂˣ) : ℂ) * e5
  have hl4 : -(ζ : ℂ) ^ 4 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4 = (ζ : ℂ) - (ζ : ℂ) ^ 4 := by
    rw [hw]
    linear_combination (-(ζ : ℂ) ^ 11 + (ζ : ℂ) ^ 6 - (ζ : ℂ)) * e5
  -- the linking matrix of the two surgery components has determinant `-1`
  let a₀ : {a : LinkPoly.HomflyExample.hopf.Component // (fun _ => true) a = true} :=
    ⟨LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)), rfl⟩
  let a₁ : {a : LinkPoly.HomflyExample.hopf.Component // (fun _ => true) a = true} :=
    ⟨LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)), rfl⟩
  have hne' : a₀ ≠ a₁ := fun h => hne (congrArg Subtype.val h)
  have hall' : ∀ c, c = a₀ ∨ c = a₁ := fun c =>
    (hall c.1).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  have hinert := Matrix.posInertia_negInertia_of_card_two_of_det_neg
    (B := ((WRT.framedLinkingMatrix LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
      f).submatrix (Subtype.val : {a // (fun _ => true) a = true} → _) Subtype.val).map
        (Int.cast : ℤ → ℝ))
    (by
      ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.submatrix_apply,
        WRT.framedLinkingMatrix, Matrix.of_apply, Kirby.linking_flatHopfOrientation, star_trivial]
      by_cases hxy : x.1 = y.1
      · rw [if_pos hxy, if_pos hxy.symm, hxy]
      · rw [if_neg hxy, if_neg (Ne.symm hxy), if_neg hxy, if_neg (Ne.symm hxy)])
    (by
      rw [← Finset.card_univ]
      exact Finset.card_eq_two.2 ⟨a₀, a₁, hne', (Finset.eq_univ_of_forall fun x =>
        (hall' x).elim (fun h => Finset.mem_insert.2 (Or.inl h))
          fun h => Finset.mem_insert_of_mem (Finset.mem_singleton.2 h)).symm⟩)
    (by
      rw [Matrix.det_of_two _ hne' hall']
      simp only [Matrix.map_apply, Matrix.submatrix_apply, WRT.framedLinkingMatrix,
        Matrix.of_apply, Kirby.linking_flatHopfOrientation]
      have h01 : a₀.1 ≠ a₁.1 := hne
      rw [if_pos trivial, if_pos trivial, if_neg h01, if_neg h01, if_neg h01.symm,
        if_neg h01.symm, show f a₀.1 = 0 from hf]
      norm_num)
  have hcol : (fun a => if (fun _ => true) a = true
      then WRT.twistedColor ζ (Finset.range ((5 - 1) / 2))
        (f a - LinkPoly.HomflyExample.hopf.linking Kirby.flatHopfOrientation a a)
      else C (((WRT.twistFactor ζ 1 ^
        (f a - LinkPoly.HomflyExample.hopf.linking Kirby.flatHopfOrientation a a) : ℂˣ) : ℂ)) * X) =
      fun a => C ((fun _ => (1 : ℂ)) a) + C ((fun a => (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) *
        ((WRT.twistFactor ζ 1 ^ f a : ℂˣ) : ℂ)) a) * X := by
    funext a
    rw [if_pos rfl, Kirby.linking_flatHopfOrientation, if_pos rfl, sub_zero]
    exact WRT.twistedColor_range_two ζ (f a)
  have hval : WRT.so3PairDiagramValue 5 ζ LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
      f (fun _ => true) = 1 := by
    unfold WRT.so3PairDiagramValue
    rw [hinert.1, hinert.2, hcol, LinkPoly.multiBracketAt_hopf_linear, pow_one, pow_one, hp, hn,
      div_eq_one_iff_eq (mul_ne_zero hp0 hn0),
      show f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 0 from hf,
      zpow_zero, Units.val_one, hl4, hδ]
    generalize ((WRT.twistFactor ζ 1 ^ f (LinkPoly.HomflyExample.hopf.componentOf
      ((0 : Fin 2), (1 : ZMod 4))) : ℂˣ) : ℂ) = m
    linear_combination (m * (-(ζ : ℂ) ^ 9 + 2 * (ζ : ℂ) ^ 8 - (ζ : ℂ) ^ 6 - (ζ : ℂ) ^ 5
      + (ζ : ℂ) ^ 4) - (ζ : ℂ) ^ 3 + (ζ : ℂ) + 1) * hΦ
  exact ⟨hval, fun E _ _ H _ I M _ _ _ oM Λ h =>
    ⟨by decide, by norm_num, hζ, _, _, f, _, h, hval.symm⟩⟩

/-! ### A chiral manifold -/

/-- Chiral value. Let `q = ζ⁴` for a root of unity `ζ` of order `10`.  A manifold obtained by
surgery on the right-handed trefoil with framing `1` exists, and every such manifold, with the
orientation that surgery gives it and with the empty link, has the value
`1 + q⁻¹ (1 + q⁻¹) (1 - q⁻³)` at `N = 5`: the formula on the standard diagram of the
right-handed trefoil, of writhe `3`, whose Kirby colour `ω₅` is taken with `1 - 3` full twists.
The manifold is the Poincaré homology sphere with its orientation reversed, and the number is
the complex conjugate of `1 + q (1 + q) (1 - q³)`, the value at `q` of the series
`(1 - q)⁻¹ ∑_k q^k (1 - q^(k+1)) ⋯ (1 - q^(2k+1))` of the Poincaré homology sphere; the two
numbers are different, so the invariant tells this manifold from its mirror image. -/
theorem isSO3PairValue_surgery_rightTrefoil :
    ∀ (ζ : ℂˣ), orderOf ζ = 10 → ∀ q : ℂ, q = (ζ : ℂ) ^ 4 →
      (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M),
        Kirby.IsSurgery ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩ M oM) ∧
      (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) 1 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
        (oM : Manifold.Orientation (𝓡 3) M),
        Kirby.IsSurgery ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩ M oM →
          WRT.IsSO3PairValue 5 ζ M oM ∅ (1 + q⁻¹ * (1 + q⁻¹) * (1 - q⁻¹ ^ 3))) ∧
      1 + q⁻¹ * (1 + q⁻¹) * (1 - q⁻¹ ^ 3) ≠ 1 + q * (1 + q) * (1 - q ^ 3) := by
  rintro ζ hζ q rfl
  obtain ⟨e5, hΦ⟩ := WRT.pow_five_of_orderOf_eq_ten hζ
  obtain ⟨hδ, -, -, -⟩ := WRT.loop_of_orderOf_eq_ten hζ
  obtain ⟨hp, -, hp0, -, -⟩ := WRT.colouredStabilizer_of_orderOf_eq_ten hζ
  have hz : (ζ : ℂ) ≠ 0 := ζ.ne_zero
  have hzw : (ζ : ℂ) * ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hw : ((ζ⁻¹ : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 4 := by
    linear_combination (-(ζ : ℂ) ^ 4) * hzw + ((ζ⁻¹ : ℂˣ) : ℂ) * e5
  have hq : ((ζ : ℂ) ^ 4)⁻¹ = -(ζ : ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination -e5
  have hc1 : Fintype.card Example.trefoilRight.Component = 1 :=
    LinkPoly.CableWitness.card_component_values.2.2.2.2
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hc1
  have hT : LinkPoly.bracketAt ζ Example.trefoilRight =
      ((ζ : ℂ) ^ 3 - (ζ : ℂ) ^ 2) * ((ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 2 + 1) := by
    have h0 : LinkPoly.bracketAt ζ Example.trefoilRight =
        (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) *
          (((ζ⁻¹ : ℂˣ) : ℂ) ^ 7 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 3 - (ζ : ℂ) ^ 5) := by
      rw [← LinkPoly.eval₂_kauffmanBracket,
        LinkPoly.KauffmanBracketSanity.kauffmanBracket_trefoilRight]
      simp
    rw [h0, hδ, hw]
    linear_combination (-(ζ : ℂ) ^ 26 + (ζ : ℂ) ^ 25 + (ζ : ℂ) ^ 21 - (ζ : ℂ) ^ 20 - (ζ : ℂ) ^ 16
      + (ζ : ℂ) ^ 15 + (ζ : ℂ) ^ 11 - (ζ : ℂ) ^ 9 - (ζ : ℂ) ^ 6 + (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 3
      + (ζ : ℂ) ^ 2) * e5
  have hlink : ∀ a, Example.trefoilRight.linking Example.trefoilRightOrientation a a = 3 := by
    intro a
    have h := Diagram.PD.LinkingSanity.linking_knots.2.1
    rwa [Subsingleton.elim (Example.trefoilRight.componentOf ((0 : Fin 3), (0 : ZMod 4))) a] at h
  have hμ : ((WRT.twistFactor ζ 1 ^ ((1 : ℤ) - 3) : ℂˣ) : ℂ) = (ζ : ℂ) ^ 4 := by
    have h2 : WRT.twistFactor ζ 1 ^ ((1 : ℤ) - 3) = (WRT.twistFactor ζ 1 ^ (-1 : ℤ)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul]
      norm_num
    rw [h2, Units.val_pow_eq_pow_val, WRT.coe_twistFactor_one_zpow_neg_one_of_orderOf_eq_ten hζ,
      ← pow_mul]
  have hval : WRT.so3PairDiagramValue 5 ζ Example.trefoilRight Example.trefoilRightOrientation
      (fun _ => 1) (fun _ => true) =
      1 + ((ζ : ℂ) ^ 4)⁻¹ * (1 + ((ζ : ℂ) ^ 4)⁻¹) * (1 - ((ζ : ℂ) ^ 4)⁻¹ ^ 3) := by
    unfold WRT.so3PairDiagramValue
    rw [WRT.posInertia_submatrix_of_forall_iff _ _ _ _ (x := default)
        (fun a => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩),
      WRT.negInertia_submatrix_of_forall_iff _ _ _ _ (x := default)
        (fun a => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩),
      if_pos one_pos, if_neg (by norm_num), pow_one, pow_zero, mul_one]
    simp only [if_true, hlink]
    unfold WRT.twistedColor
    rw [show (5 - 1) / 2 = 2 from rfl, LinkPoly.multiBracketAt_linear_of_unique, hT,
      WRT.neg_sq_sub_inv_sq, hp, hq, div_eq_iff hp0, hμ, WRT.twistFactor_zero, hδ]
    simp only [Nat.cast_zero, Nat.cast_one, Chebyshev.S_zero, Chebyshev.S_one, eval_one, eval_X,
      one_zpow, Units.val_one]
    linear_combination ((ζ : ℂ) ^ 9 - 2 * (ζ : ℂ) ^ 7 + (ζ : ℂ) ^ 6 - (ζ : ℂ) ^ 4 + (ζ : ℂ) ^ 3
      + 1) * hΦ
  have hD := Diagram.PD.PresentsSanity.isDiagramOfSphere_rightTrefoil.isFramedDiagramOfSphere_knot 1
  refine ⟨?_, fun M _ _ _ _ _ oM hs => ?_, ?_⟩
  · obtain ⟨M, _, _, _, oM, -, h⟩ :=
      Kirby.exists_isSurgery_of_intFramedLink ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩
    exact ⟨M, inferInstance, inferInstance, inferInstance, oM, h⟩
  · obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ := hD
    obtain ⟨-, T, hfr, h, g, ha, hb, hc⟩ := hs
    refine ⟨by decide, by norm_num, hζ, _, _, _, _, ⟨1, 0, ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩,
      T, e, g, hfr, ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩, hval.symm⟩
    simp [Skein.bandSet]
  · intro hne
    rw [hq] at hne
    have hR : -(ζ : ℂ) ^ 3 + 3 * (ζ : ℂ) ^ 2 - 4 * (ζ : ℂ) + 2 = 0 := by
      linear_combination hne - ((ζ : ℂ) ^ 16 + (ζ : ℂ) ^ 15 + (ζ : ℂ) ^ 12 - (ζ : ℂ) ^ 10
        - (ζ : ℂ) ^ 7 + (ζ : ℂ) ^ 5 - (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 2 + (ζ : ℂ) - 2) * hΦ
    have h5 : (5 : ℂ) = 0 := by
      linear_combination (7 * (ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 2 + 6 * (ζ : ℂ) - 3) * hR
        + (7 * (ζ : ℂ) ^ 2 - 13 * (ζ : ℂ) + 11) * hΦ
    norm_num at h5

/-! ### The pairs with a value -/

/-- Property. A pair has a value exactly when `N` is odd, `N ≥ 3`, the root of unity `ζ` has
order `2N`, and the pair has a value `⟨M, Λ⟩` in the sense of `WRT.IsPairValue`: both invariants
are computed on the same presentations of the pair, with different normalisations. -/
theorem exists_isSO3PairValue_iff :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (N : ℕ)
      (ζ : ℂˣ),
      (∃ z, WRT.IsSO3PairValue N ζ M oM Λ z) ↔
        Odd N ∧ 3 ≤ N ∧ orderOf ζ = 2 * N ∧ ∃ z, WRT.IsPairValue N ζ M oM Λ z := by
  intro E _ _ H _ I M _ _ _ oM Λ N ζ
  constructor
  · rintro ⟨z, hN, h3, hζ, D, o, f, c, hD, -⟩
    exact ⟨hN, h3, hζ, _, D, o, f, c, hD, rfl⟩
  · rintro ⟨hN, h3, hζ, z, D, o, f, c, hD, -⟩
    exact ⟨_, hN, h3, hζ, D, o, f, c, hD, rfl⟩

/-- Non-example. The space `ℝ³`, which is not compact, has no value, whatever the link, and an
empty manifold has none either: they are not results of surgery on a framed link. -/
theorem not_isSO3PairValue_euclidean :
    (∀ (Λ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (N : ℕ) (ζ : ℂˣ) (z : ℂ),
        ¬ WRT.IsSO3PairValue N ζ (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3)
          Λ z) ∧
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [IsEmpty M] (oM : Manifold.Orientation (𝓡 3) M)
        (Λ : Skein.FramedLink (𝓡 3) M) (N : ℕ) (ζ : ℂˣ) (z : ℂ),
        ¬ WRT.IsSO3PairValue N ζ M oM Λ z := by
  refine ⟨fun Λ N ζ z hz => ?_, fun M _ _ _ _ oM Λ N ζ z hz => ?_⟩
  · obtain ⟨-, -, -, z', hz'⟩ := (exists_isSO3PairValue_iff _ _ _ _ _ Λ N ζ).1 ⟨z, hz⟩
    exact PairSanity.not_isPairValue_euclidean Λ N ζ z' hz'
  · obtain ⟨-, -, -, z', hz'⟩ := (exists_isSO3PairValue_iff _ _ _ M oM Λ N ζ).1 ⟨z, hz⟩
    exact PairSanity.not_isPairValue_of_isEmpty M oM Λ N ζ z' hz'

/-- Non-example. There is no value outside the domain of the definition: not for an even `N`,
not for `N = 1`, and not at a root of unity whose order is not `2N`; so the 3-sphere with the
empty link has no value at `N = 4`, and none at `N = 3` and `ζ = 1`. -/
theorem not_isSO3PairValue :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
        (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (N : ℕ)
        (ζ : ℂˣ) (z : ℂ), Even N ∨ N = 1 ∨ orderOf ζ ≠ 2 * N →
        ¬ WRT.IsSO3PairValue N ζ M oM Λ z) ∧
      (∀ (ζ : ℂˣ) (z : ℂ), ¬ WRT.IsSO3PairValue 4 ζ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3)
        (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) z) ∧
      ∀ z : ℂ, ¬ WRT.IsSO3PairValue 3 1 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3)
        (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) z := by
  have key : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type)
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
      [ChartedSpace H M] [IsManifold I 1 M] (oM : Manifold.Orientation I M)
      (Λ : Skein.FramedLink I M) (N : ℕ) (ζ : ℂˣ) (z : ℂ),
      Even N ∨ N = 1 ∨ orderOf ζ ≠ 2 * N → ¬ WRT.IsSO3PairValue N ζ M oM Λ z := by
    rintro E _ _ H _ I M _ _ _ oM Λ N ζ z h ⟨hN, h3, hζ, -⟩
    rcases h with h | h | h
    · exact (Nat.not_even_iff_odd.2 hN) h
    · omega
    · exact h hζ
  refine ⟨key, fun ζ z => key _ _ _ _ _ _ 4 ζ z (Or.inl (by decide)), fun z =>
    key _ _ _ _ _ _ 3 1 z (Or.inr (Or.inr (by rw [orderOf_one]; norm_num)))⟩

end WRT.SO3PairSanity
