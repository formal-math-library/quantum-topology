/-
Tests for the invariant of Reshetikhin and Turaev of framed links in the 3-sphere.
-/
import Canon.WRT.LinkValue
import Canon.WRT.Bracket.Sanity
import Canon.WRT.Unified.Sanity
import Canon.Diagram.FramedDiagram.Sanity
import Canon.GukovManolescu.PlumbedKnot.Sanity
import Canon.Lemmas.Checks.WRT.HopfBlowDown
import Canon.Lemmas.Knot.BingBorromean
import Canon.Lemmas.WRT.HopfLevelThree
import Canon.Lemmas.WRT.KinkColour
import Canon.Lemmas.WRT.KnotLevelThree
import Canon.Lemmas.WRT.KnotUnique
import Canon.Lemmas.WRT.LinkNatural
import Canon.Lemmas.WRT.LinkSumUnique
import Canon.Lemmas.WRT.LinkValue
import Canon.Lemmas.WRT.ValueField
import Canon.Lemmas.WRT.WittenValue

namespace WRT.LinkValueSanity

open scoped Manifold ContDiff
open Metric Diagram

/-- The round circle: the code without crossings with one circle. -/
def circle : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩

/-- An orientation of the round circle. -/
def circleOrientation : circle.Orientation :=
  ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩

/-- Property. From level `2` on, the number given by the surgery formula on the round circle with
the integer `p` written on it is a value of the unknot with framing `p`. -/
theorem isLinkValue_unknot_circle :
    ∀ (r : ℕ) (A : ℂˣ) (p : ℤ), 2 ≤ r →
      WRT.IsLinkValue r A
        (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (WRT.diagramInvariant A r circle circleOrientation (fun _ => p)) :=
  fun _ _ p hr => WRT.isLinkValue_of_isFramedDiagramOfSphere
    (FramedDiagramSanity.isFramedDiagramOfSphere_unknot p circleOrientation) hr

/-- Value. At level `1`, the case `ζ = 1`, the only value of a framed link is `1`. -/
theorem isLinkValue_one_iff :
    ∀ (n : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (t : ℂ),
      WRT.IsLinkValue 1 A L t ↔ t = 1 :=
  fun _ _ _ _ => WRT.isLinkValue_one_iff

/-- Value. At level `2`, the case `ζ = -1`, the only value of a framed link is `1`. -/
theorem isLinkValue_two_iff :
    ∀ (n : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (t : ℂ),
      WRT.IsLinkValue 2 A L t ↔ t = 1 :=
  fun _ _ _ _ => WRT.isLinkValue_two_iff

/-- Non-example. At level `0` a framed link has no value. -/
theorem not_isLinkValue_zero :
    ∀ (n : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (t : ℂ),
      ¬ WRT.IsLinkValue 0 A L t :=
  fun _ _ _ _ => WRT.not_isLinkValue_zero

/-- Property. From level `2` on, the values of a framed link are exactly the numbers that the
surgery formula gives on its diagrams. -/
theorem isLinkValue_iff_of_two_le :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (t : ℂ),
      2 ≤ r →
        (WRT.IsLinkValue r A L t ↔ ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
          D.IsFramedDiagramOfSphere o f L ∧ t = WRT.diagramInvariant A r D o f) :=
  fun _ _ _ _ _ hr => WRT.isLinkValue_iff_of_two_le hr

/-- Property. Every framed link in the 3-sphere has a value at every level `r ≥ 1`, since it has
a diagram. -/
theorem exists_isLinkValue :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      1 ≤ r → ∃ t, WRT.IsLinkValue r A L t :=
  fun _ _ A L hr => WRT.exists_isLinkValue A L hr

/-- Value. The framed link without components, on which surgery gives the 3-sphere, has the value
`1` at every level `r ≥ 1`, and no other value. -/
theorem isLinkValue_fin_zero_iff :
    ∀ (r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (t : ℂ),
      1 ≤ r → (WRT.IsLinkValue r A L t ↔ t = 1) :=
  fun _ _ _ _ hr => WRT.isLinkValue_fin_zero_iff hr

/-- Value. At a primitive `4r`-th root of unity `A`, `r ≥ 2`, the unknot with framing `1` and the
unknot with framing `-1`, on which surgery gives the 3-sphere, have the value `1`. -/
theorem isLinkValue_unknot_one :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
      WRT.IsLinkValue r A
          (⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 ∧
        WRT.IsLinkValue r A
          (⟨(Knot.unlink 1).toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 := by
  intro r A hr hA
  have h : WRT.diagramInvariant A r circle circleOrientation (fun _ => 1) = 1 ∧
      WRT.diagramInvariant A r circle circleOrientation (fun _ => -1) = 1 :=
    BracketSanity.diagramInvariant_circle_one ℂ A r hr hA circleOrientation
  have h1 := isLinkValue_unknot_circle r A 1 hr
  have h2 := isLinkValue_unknot_circle r A (-1) hr
  rw [h.1] at h1
  rw [h.2] at h2
  exact ⟨h1, h2⟩

/-- Value. At a primitive `4r`-th root of unity `A`, `r ≥ 2`, the unknot with framing `0`, on
which surgery gives `S¹ × S²`, has the value `-2r / (A² - A⁻²)²`; for `A = exp(π i / (2r))` this
is `r / (2 sin² (π / r))`. -/
theorem isLinkValue_unknot_zero :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
      ∃ t : ℂ, ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * t = -2 * (r : ℂ) ∧
        WRT.IsLinkValue r A
          (⟨(Knot.unlink 1).toSphere, fun _ => 0⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) t := by
  intro r A hr hA
  exact ⟨_, BracketSanity.sq_mul_diagramInvariant_circle_zero ℂ A r hr hA circleOrientation,
    isLinkValue_unknot_circle r A 0 hr⟩

/-- Property. The number does not depend on the diagram of a framed knot: at every level `r ≥ 1`,
for every `A`, a framed knot in the 3-sphere has exactly one value, since the coloured Jones
polynomials of two diagrams of the knot are equal. -/
theorem existsUnique_isLinkValue_knot :
    ∀ (r : ℕ) (A : ℂˣ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      1 ≤ r → ∃! t : ℂ, WRT.IsLinkValue r A L t := by
  intro r A L hr
  obtain ⟨t, ht⟩ := WRT.exists_isLinkValue A L hr
  exact ⟨t, ht, fun t' ht' => ht'.eq_of_knot ht⟩

/-- Property. The number does not depend on the diagram: at every level `r ≥ 1`, for every `A`, a
framed link in the 3-sphere with any number of components has exactly one value, since two of its
diagrams have the same coloured bracket and congruent linking matrices. -/
theorem existsUnique_isLinkValue :
    ∀ (n r : ℕ) (A : ℂˣ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      1 ≤ r → ∃! t : ℂ, WRT.IsLinkValue r A L t := by
  intro n r A L hr
  obtain ⟨t, ht⟩ := WRT.exists_isLinkValue A L hr
  exact ⟨t, ht, fun t' ht' => ht'.eq ht⟩

/-- Property. At a primitive `4r`-th root of unity `A`, `r ≥ 2`, the numbers `I(U₊)` and `I(U₋)`
by which the formula divides are not zero. -/
theorem colouredStabilizer_units_ne_zero :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
      WRT.colouredStabilizer A (Finset.range (r - 1)) 1 ≠ 0 ∧
        WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) ≠ 0 :=
  fun _ A hr hA => ⟨WRT.colouredStabilizer_one_ne_zero A hr hA,
    WRT.colouredStabilizer_neg_one_ne_zero A hr hA⟩

/-- Value. With the source's `ζ^{1/4} = -A`, a full twist acts on the colour `e_n`, the source's
`(-1)^n V_n`, by `(-A)^{n(n+2)} = ζ^{n(n+2)/4}`. -/
theorem twistFactor_eq_neg_pow :
    ∀ (n : ℕ) (A : ℂˣ), WRT.twistFactor A n = (-A) ^ (n * (n + 2)) := by
  intro n A
  have h : (-1 : ℂˣ) ^ (n * (n + 2)) = (-1) ^ n := by
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, (he.mul_right (n + 2)).neg_one_pow]
    · have h2 : Odd (n * (n + 2)) := ho.mul (ho.add_even even_two)
      rw [ho.neg_one_pow, h2.neg_one_pow]
  conv_rhs => rw [neg_pow]
  rw [h]
  rfl

/-- Value. The twist operator.  The diagram of the unknot with one positive crossing draws the
framing `1`; coloured by `e_n` its bracket is `(-A)^{n(n+2)} = ζ^{n(n+2)/4}` times that of the round
circle.  This is the source's `t(V_n) = q^{n(n+2)/4} V_n`. -/
theorem multiBracketAt_kinkCode :
    ∀ (n : ℕ) (A : ℂˣ),
      LinkPoly.multiBracketAt A (Example.kinkCode true) (fun _ => Polynomial.Chebyshev.S ℂ n) =
        (-(A : ℂ)) ^ (n * (n + 2)) *
          LinkPoly.multiBracketAt A circle (fun _ => Polynomial.Chebyshev.S ℂ n) := by
  intro n A
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1
    (WRT.card_component_of_numCrossings_eq_zero circle rfl)
  rw [WRT.multiBracketAt_kinkCode_chebyshevS, twistFactor_eq_neg_pow,
    LinkPoly.multiBracketAt_of_numCrossings_eq_zero A circle rfl, Fintype.prod_unique]
  simp

/-- Value. At level `3` and a primitive twelfth root of unity `A`, the unknot with framing `2`,
on which surgery gives real projective space, has the value `0`; the unknots with framing `3` and
`-3`, which give a lens space and its mirror image, have the values `A³` and `-A³`; the unknot
with framing `4` has the value `1 + A³`.  These framed unknots have no other values. -/
theorem isLinkValue_three_unknot :
    ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 12 → ∀ t : ℂ,
      (WRT.IsLinkValue 3 A
          (⟨(Knot.unlink 1).toSphere, fun _ => 2⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) t ↔ t = 0) ∧
        (WRT.IsLinkValue 3 A
          (⟨(Knot.unlink 1).toSphere, fun _ => 3⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) t ↔
          t = (A : ℂ) ^ 3) ∧
        (WRT.IsLinkValue 3 A
          (⟨(Knot.unlink 1).toSphere, fun _ => -3⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) t ↔
          t = -(A : ℂ) ^ 3) ∧
        (WRT.IsLinkValue 3 A
          (⟨(Knot.unlink 1).toSphere, fun _ => 4⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) t ↔
          t = 1 + (A : ℂ) ^ 3) := by
  intro A hA t
  have h : WRT.diagramInvariant A 3 circle circleOrientation (fun _ => 2) = 0 ∧
      WRT.diagramInvariant A 3 circle circleOrientation (fun _ => 3) = (A : ℂ) ^ 3 ∧
      WRT.diagramInvariant A 3 circle circleOrientation (fun _ => -3) = -(A : ℂ) ^ 3 ∧
      WRT.diagramInvariant A 3 circle circleOrientation (fun _ => 4) = 1 + (A : ℂ) ^ 3 :=
    BracketSanity.diagramInvariant_three_circle ℂ A hA circleOrientation
  obtain ⟨e2, e3, e3', e4⟩ := h
  have key : ∀ p : ℤ, WRT.IsLinkValue 3 A
      (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) t ↔
      t = WRT.diagramInvariant A 3 circle circleOrientation (fun _ => p) := fun p =>
    WRT.isLinkValue_three_iff
      (FramedDiagramSanity.isFramedDiagramOfSphere_unknot p circleOrientation)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key 2, e2]
  · rw [key 3, e3]
  · rw [key (-3), e3']
  · rw [key 4, e4]

/-- Value on a link with two linked components. At level `3` and a primitive twelfth root of
unity `A`, the Hopf link with the framings `p` and `q`, where `p q < 1`, has the value
`(1 + μ^p + μ^q - μ^(p + q)) / 2` with `μ = -A³`: its linking matrix, of determinant
`p q - 1 < 0`, has one positive and one negative eigenvalue, so the coloured bracket is divided
by `I(U₊) I(U₋) = 2`.  For the framings `(n, 0)`, where surgery gives the 3-sphere, this value is
`1`; for the framings `(2, -1)` it is `A³`, the value of the unknot with framing `3`, into which
blowing down the second component changes the link. -/
theorem isLinkValue_three_hopfLink :
    ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 12 →
      (∀ p q : ℤ, p * q < 1 →
        WRT.IsLinkValue 3 A
          (⟨Knot.hopfLink.toSphere, ![p, q]⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
          ((1 + (((-A ^ 3) ^ p : ℂˣ) : ℂ) + (((-A ^ 3) ^ q : ℂˣ) : ℂ) -
            (((-A ^ 3) ^ (p + q) : ℂˣ) : ℂ)) / 2)) ∧
        (∀ n : ℤ, WRT.IsLinkValue 3 A
          (⟨Knot.hopfLink.toSphere, ![n, 0]⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) 1) ∧
        WRT.IsLinkValue 3 A
          (⟨Knot.hopfLink.toSphere, ![2, -1]⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
          ((A : ℂ) ^ 3) := by
  intro A hA
  have key : ∀ p q : ℤ, p * q < 1 →
      WRT.IsLinkValue 3 A
        (⟨Knot.hopfLink.toSphere, ![p, q]⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
        ((1 + (((-A ^ 3) ^ p : ℂˣ) : ℂ) + (((-A ^ 3) ^ q : ℂˣ) : ℂ) -
          (((-A ^ 3) ^ (p + q) : ℂˣ) : ℂ)) / 2) := by
    intro p q hpq
    obtain ⟨f, hf⟩ := (PD.IsDiagramOf.toSphere
      PD.isDiagramOf_hopfCode_hopfLink).exists_isFramedDiagramOfSphere
      (L := (⟨Knot.hopfLink.toSphere, ![p, q]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2))
    have h := WRT.isLinkValue_of_isFramedDiagramOfSphere hf (r := 3) (A := A) (by norm_num)
    obtain ⟨K, D, comp, par, e, -, -, -, -, h5⟩ := hf
    have hne : e (Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) ≠
        e (Example.hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) :=
      fun h => WRT.component_hopfCode.1 (e.injective h)
    have hprod : f (Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
        f (Example.hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) < 1 := by
      rw [h5, h5]
      generalize e (Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) = i at hne
      generalize e (Example.hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) = j at hne
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact hpq
      · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_comm]
        exact hpq
      · exact absurd rfl hne
    rw [WRT.diagramInvariant_three_hopfCode A hA f hprod, h5, h5] at h
    generalize e (Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) = i at h hne
    generalize e (Example.hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) = j at h hne
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · exact h
    · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero] at h
      rw [add_comm q p, add_right_comm (1 : ℂ)] at h
      exact h
    · exact absurd rfl hne
  refine ⟨key, fun n => ?_, ?_⟩
  · have h := key n 0 (by norm_num)
    have e : (1 + (((-A ^ 3) ^ n : ℂˣ) : ℂ) + (((-A ^ 3) ^ (0 : ℤ) : ℂˣ) : ℂ) -
        (((-A ^ 3) ^ (n + 0) : ℂˣ) : ℂ)) / 2 = 1 := by
      rw [add_zero, zpow_zero, Units.val_one]
      ring
    rwa [e] at h
  · have h := key 2 (-1) (by norm_num)
    have h6 : (A : ℂ) ^ 6 = -1 := WRT.pow_six_eq_neg_one hA
    have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
    have e : (1 + (((-A ^ 3) ^ (2 : ℤ) : ℂˣ) : ℂ) + (((-A ^ 3) ^ (-1 : ℤ) : ℂˣ) : ℂ) -
        (((-A ^ 3) ^ (2 + -1 : ℤ) : ℂˣ) : ℂ)) / 2 = (A : ℂ) ^ 3 := by
      have e1 : ((2 : ℤ) + -1) = 1 := by norm_num
      rw [e1, zpow_one, zpow_neg_one, zpow_ofNat]
      simp only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      field_simp
      linear_combination ((A : ℂ) ^ 3 - 1) * h6
    rwa [e] at h

/-- Property. Formula (11.3), behind the invariance under handle slides: a circle with framing
`ε = ±1` which links a strand once puts a full twist of the opposite sense into the strand, and the
division by `I(U₊)` or `I(U₋)` takes its own value away.  So at every level the Hopf link with the
framings `p` and `ε` has the same value as the unknot with framing `p - ε`. -/
theorem isLinkValue_hopfLink_iff :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) → ∀ (p : ℤ) (ε : ℤˣ) (t : ℂ),
      WRT.IsLinkValue r A
          (⟨Knot.hopfLink.toSphere, ![p, ε]⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) t ↔
        WRT.IsLinkValue r A
          (⟨(Knot.unlink 1).toSphere, fun _ => p - ε⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) t := by
  intro r A hr hA p ε t
  have hP : LinkPoly.HomflyExample.hopf.IsFramedDiagramOfSphere Kirby.flatHopfOrientation
      (fun c => ![p, (ε : ℤ)] (Kirby.hopfLabel c)) ⟨Kirby.complexHopf, ![p, ε]⟩ :=
    ⟨_, _, _, _, .ofBijective _ Kirby.hopfLabel_bijective, Kirby.isotopic_complexHopf_flatHopf,
      Kirby.flatHopfDiagram_isProjectionOf, Kirby.isMarking_hopf, Kirby.hopfLabel_componentOf,
      fun _ => rfl⟩
  have h := WRT.isLinkValue_of_isFramedDiagramOfSphere hP (A := A) hr
  rw [Checks.WRT.diagramInvariant_hopf A hA hr Plumbing.isChainedLink_complexHopf (ε := -ε)
    (by simp) circleOrientation rfl rfl (f := fun _ => p - ε)
    fun _ => by simp [sub_eq_add_neg]] at h
  have h' := isLinkValue_unknot_circle r A (p - ε) hr
  have hL : WRT.IsLinkValue r A ⟨Knot.hopfLink.toSphere, ![p, ε]⟩ _ :=
    ((WRT.isLinkValue_reorient_iff ![false, true]).2 h).of_isotopic
      Knot.BingBorromean.isotopic_toSphere_hopfLink rfl
  exact ⟨fun ht => ht.eq hL ▸ h', fun ht => ht.eq h' ▸ hL⟩

/-- Value. Dependence on `ζ` alone.  Surgery on the left-handed trefoil with framing `-1` gives an
integral homology sphere.  At the levels `2 ≤ r ≤ 5` this framed knot has the value
`1 + ζ (1 + ζ) (1 - ζ³)` with `ζ = A⁴`, and no other: every fourth root of `ζ` which is a primitive
`4r`-th root of unity gives the same number. -/
theorem isLinkValue_leftTrefoil_iff :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → r ≤ 5 → IsPrimitiveRoot (A : ℂ) (4 * r) → ∀ t : ℂ,
      WRT.IsLinkValue r A
          (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) t ↔
        t = 1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3) := by
  intro r A h2 h5 hA t
  have h := WRT.isLinkValue_of_isFramedDiagramOfSphere (A := A)
    (PD.PresentsSanity.isDiagramOfSphere_leftTrefoil.isFramedDiagramOfSphere_knot (-1)) h2
  have hζ : IsPrimitiveRoot ((A : ℂ) ^ 4) r := hA.pow (by omega) (by omega)
  have e : WRT.diagramInvariant A r Example.trefoilLeft Example.trefoilLeftOrientation
      (fun _ => -1) = 1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3) := by
    interval_cases r
    · rw [WRT.diagramInvariant_two, hζ.eq_neg_one_of_two_right]
      norm_num
    · rw [WRT.TrefoilSurgeryWitness.diagramInvariant_three_trefoilLeft ℂ A hA, hζ.pow_eq_one]
      ring
    · have h2 : ((A : ℂ) ^ 4) ^ 2 = -1 :=
        (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
      rw [WRT.TrefoilSurgeryWitness.diagramInvariant_four_trefoilLeft ℂ A hA]
      linear_combination (((A : ℂ) ^ 4) ^ 3 + ((A : ℂ) ^ 4) ^ 2 - (A : ℂ) ^ 4 - 2) * h2
    · rw [WRT.diagramInvariant_five_trefoilLeft ℂ A hA]
      linear_combination (1 : ℂ) * hζ.pow_eq_one
  rw [e] at h
  exact ⟨fun ht => ht.eq h, fun ht => ht ▸ h⟩

/-- Property. Values pass to a framed link with the same framings whose link is isotopic to the
given one, the labels and directions of the components being kept. -/
theorem isLinkValue_of_isotopic :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (t : ℂ),
      L'.toLink.IsotopicB L.toLink → L'.framing = L.framing →
        WRT.IsLinkValue r A L t → WRT.IsLinkValue r A L' t :=
  fun _ _ _ _ _ _ hiso hfr h => h.of_isotopic hiso hfr

/-- Property. Isotopy invariance, the first step of the invariance under Kirby moves: the values
of a framed link are values of every framed link isotopic to it, where an isotopy of framed
links, `Knot.IntFramedLink.IsotopicB`, may permute the components and reverse some of them. -/
theorem isLinkValue_of_framedIsotopic :
    ∀ (m n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (t : ℂ),
      L.IsotopicB L' → WRT.IsLinkValue r A L t → WRT.IsLinkValue r A L' t :=
  fun _ _ _ _ _ _ _ hiso h => h.of_framedIsotopic hiso

/-- Property. The values do not depend on the directions and on the numbering of the components,
which the framed links of the source do not have: reversing some components, or numbering the
components differently with the framings following them, does not change the values. -/
theorem isLinkValue_reorient_reindex_iff :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (ε : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (t : ℂ),
      (WRT.IsLinkValue r A ⟨L.toLink.reorient ε, L.framing⟩ t ↔ WRT.IsLinkValue r A L t) ∧
        (WRT.IsLinkValue r A ⟨L.toLink.reindex σ, fun i => L.framing (σ i)⟩ t ↔
          WRT.IsLinkValue r A L t) :=
  fun _ _ _ _ ε σ _ => ⟨WRT.isLinkValue_reorient_iff ε, WRT.isLinkValue_reindex_iff σ⟩

/-- Property. Let a framed link have a diagram in which different components have linking number
`0` and every framing is `1` or `-1`.  From level `2` on, the multi-bracket of the diagram, with
the Kirby colour twisted by the framing minus the writhe and divided by the bracket of the unknot
with that framing on every component, is a value of the link: no signature is needed. -/
theorem isLinkValue_of_linking_eq_zero :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D : PD)
      (o : D.Orientation) (f : D.Component → ℤ),
      2 ≤ r → D.IsFramedDiagramOfSphere o f L → (∀ a b, a ≠ b → D.linking o a b = 0) →
        (∀ c, f c = 1 ∨ f c = -1) →
        WRT.IsLinkValue r A L
          (LinkPoly.multiBracketAt A D fun c =>
            Polynomial.C (WRT.colouredStabilizer A (Finset.range (r - 1)) (f c))⁻¹ *
              WRT.twistedColor A (Finset.range (r - 1)) (f c - D.linking o c c)) := by
  intro n r A L D o f hr hD hlk hf
  rw [← BracketSanity.diagramInvariant_of_linking_eq_zero ℂ A r D o f (by omega) hlk hf]
  exact WRT.isLinkValue_of_isFramedDiagramOfSphere hD hr

/-- Value. The formula for a framed knot with a positive framing: from level `2` on, a diagram of
a framed link with one component whose framing is positive gives the value `I(L) / I(U₊)`, the
coloured sum of the diagram, with the twist factors of the framing, divided by the coloured sum
of the unknot with framing `1`. -/
theorem isLinkValue_knot_of_pos :
    ∀ (r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (D : PD)
      (o : D.Orientation) (f : D.Component → ℤ),
      2 ≤ r → D.IsFramedDiagramOfSphere o f L → 0 < L.framing 0 →
        WRT.IsLinkValue r A L
          (WRT.colouredSum A (Finset.range (r - 1)) D o f /
            WRT.colouredStabilizer A (Finset.range (r - 1)) 1) := by
  intro r A L D o f hr hD hpos
  obtain ⟨-, -, -, -, e, -, -, -, -, hf⟩ := id hD
  have hc : Fintype.card D.Component = 1 := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hfpos : ∀ c, 0 < f c := fun c => by
    rw [hf c, Subsingleton.elim (e c) 0]
    exact hpos
  rw [← WRT.diagramInvariant_knot_of_pos A r D o f hc hfpos (by omega)]
  exact WRT.isLinkValue_of_isFramedDiagramOfSphere hD hr

/-- Property. The values of a framed link lie in the field `ℚ(A)` generated by `A`, the source's
`ℚ(ζ^{1/4})`. -/
theorem isLinkValue_mem_closure :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (t : ℂ),
      WRT.IsLinkValue r A L t → t ∈ Subfield.closure {(A : ℂ)} :=
  fun _ _ _ _ _ h => h.mem_closure

/-- Non-example. At a primitive `4r`-th root of unity `A` the values of a framed link are
algebraic numbers, so Liouville's number `∑ 2^(-n!)`, which is transcendental, is not a value of
any framed link at any level. -/
theorem not_isLinkValue_liouvilleNumber :
    ∀ (n r : ℕ) (A : ℂˣ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      IsPrimitiveRoot (A : ℂ) (4 * r) →
        ¬ WRT.IsLinkValue r A L ((liouvilleNumber 2 : ℝ) : ℂ) :=
  fun _ _ _ _ hA h => WRT.not_isAlgebraic_liouvilleNumber (h.isAlgebraic hA)

end WRT.LinkValueSanity
