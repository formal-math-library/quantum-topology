/-
Tests for the normalised trace of a banded link.
-/
import Canon.WRT.LinkTrace
import Canon.Lemmas.WRT.TracePresentation
import Canon.Lemmas.WRT.GreatCircleTrace
import Canon.Lemmas.WRT.BallTrace
import Canon.Lemmas.WRT.Crossingless
import Canon.Lemmas.WRT.KnotSurgery
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.WRT.WittenValue
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Kirby.HopfDiagram
import Canon.Lemmas.WRT.HopfFibreTrace
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.WRT.KinkColour
import Canon.Lemmas.ComplementaryLemmas.LinkTrace.Sphere

namespace WRT.LinkTraceSanity

open scoped Manifold ContDiff Matrix
open Metric Polynomial

/-- Value. The colour `1` is the trivial colour: the empty skein `1`, whatever the twists. -/
theorem bandColor_one : ∀ (R : Type) [CommRing R] (A : Rˣ) (m : ℤ), bandColor A 1 m = 1 := by
  intro R _ A m
  unfold bandColor
  simp [twistFactor_zero]

/-- Value. The colour `2` is the usual colour: the core `z` of the solid torus, and each full
twist multiplies it by the factor `-A ^ 3` of a curl. -/
theorem bandColor_two : ∀ (R : Type) [CommRing R] (A : Rˣ) (m : ℤ),
    bandColor A 2 m = C ((twistFactor A 1 ^ m : Rˣ) : R) * X := by
  intro R _ A m
  unfold bandColor
  norm_num

/-- Value. The colour `3` is `z ^ 2 - 1`, with the twist factor `A ^ 8`. -/
theorem bandColor_three : ∀ (R : Type) [CommRing R] (A : Rˣ) (m : ℤ),
    bandColor A 3 m = C (((A ^ 8) ^ m : Rˣ) : R) * (X ^ 2 - 1) := by
  intro R _ A m
  unfold bandColor
  have h : twistFactor A (3 - 1) = A ^ 8 := by simp [twistFactor]
  rw [h]
  norm_num [Chebyshev.S_two]

/-- Value. The colour `0`, outside the range of the source, is the zero skein. -/
theorem bandColor_zero : ∀ (R : Type) [CommRing R] (A : Rˣ) (m : ℤ), bandColor A 0 m = 0 := by
  intro R _ A m
  unfold bandColor
  simp

/-- Value. The bracket of a framed diagram without crossings is a product over its circles: a
circle of the surgery link with framing `a` contributes the value of the Kirby colour on the
unknot with framing `a`, and a circle of the banded link with colour `n` and framing `a`
contributes `μ_{n-1}^a ⟨e_{n-1}⟩`. -/
theorem traceBracket_of_numCrossings_eq_zero :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (n k : ℕ)
      (lab : D.Component → Fin (n + k)) (f : Fin (n + k) → ℤ) (c : Fin k → ℕ),
      D.numCrossings = 0 →
        traceBracket A r D o lab f c = ∏ s, Fin.addCases (motive := fun _ => R)
          (fun _ => colouredStabilizer A (Finset.range (r - 1)) (f (lab s)))
          (fun j => ((twistFactor A (c j - 1) ^ f (lab s) : Rˣ) : R) *
            (Chebyshev.S R ((c j : ℤ) - 1)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)))
          (lab s) := by
  intro R _ A r D o n k lab f c h
  exact WRT.traceBracket_of_numCrossings_eq_zero A r D o n k lab f c h

/-- Link. With no banded link the bracket of a presentation is the bracket `WRT.colouredSum` of
the framed diagram of the surgery link with the Kirby colour on every component. -/
theorem traceBracket_fin_zero :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (n : ℕ)
      (lab : D.Component → Fin (n + 0)) (f : Fin (n + 0) → ℤ) (c : Fin 0 → ℕ),
      traceBracket A r D o lab f c =
        colouredSum A (Finset.range (r - 1)) D o fun s => f (lab s) := by
  intro R _ A r D o n lab f c
  unfold traceBracket colouredSum
  congr 1
  funext s
  beta_reduce
  generalize D.linking o s s = w
  generalize lab s = x
  induction x using Fin.addCases with
  | left i => rw [Fin.addCases_left]
  | right j => exact j.elim0

/-- Value. With no surgery component and the usual colour on every component, the bracket of a
presentation is the Kauffman bracket of the framed link: the Kauffman state sum of the diagram
times the factor `(-A ^ 3) ^ (a - w)` for each component, with framing `a` and writhe `w`. -/
theorem traceBracket_zero_two :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (k : ℕ)
      (lab : D.Component → Fin (0 + k)) (f : Fin (0 + k) → ℤ),
      traceBracket A r D o lab f (fun _ => 2) =
        (∏ s, ((twistFactor A 1 ^ (f (lab s) - D.linking o s s) : Rˣ) : R)) *
          LinkPoly.bracketAt A D := by
  intro R _ A r D o k lab f
  rw [← LinkPoly.multiBracketAt_C_mul_X]
  unfold traceBracket
  congr 1
  funext s
  generalize f (lab s) - D.linking o s s = m
  generalize lab s = x
  induction x using Fin.addCases with
  | left i => exact i.elim0
  | right j =>
    rw [Fin.addCases_right]
    exact bandColor_two R A m

/-- Value. With no surgery component and the trivial colour on every component, the bracket of a
presentation is `1`, the bracket of the empty diagram. -/
theorem traceBracket_zero_one :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (k : ℕ)
      (lab : D.Component → Fin (0 + k)) (f : Fin (0 + k) → ℤ),
      traceBracket A r D o lab f (fun _ => 1) = 1 := by
  intro R _ A r D o k lab f
  rw [← LinkPoly.multiBracketAt_one A D]
  unfold traceBracket
  congr 1
  funext s
  generalize f (lab s) - D.linking o s s = m
  generalize lab s = x
  induction x using Fin.addCases with
  | left i => exact i.elim0
  | right j =>
    rw [Fin.addCases_right]
    exact bandColor_one R A m

/-- Value. The standard code of the Hopf link as a presentation with one surgery component, the
one through the dart `0` of the first crossing, and one banded component, at the level `p = 6`,
where the Kirby colour is `1 + δ z`.  With the framings `a` of the surgery component and `b` of
the banded one, the numerator is `μ ^ b δ (1 + μ ^ a δ (-A ^ 4 - A ^ (-4)))` and the denominator
is `1 + μ ^ a δ ^ 2`, where `δ = -A ^ 2 - A ^ (-2)` is the value of a circle and `μ = -A ^ 3` the
factor of a full twist. -/
theorem traceBracket_hopf :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (lab : LinkPoly.HomflyExample.hopf.Component → Fin (1 + 1))
      (f : Fin (1 + 1) → ℤ),
      lab (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 0 →
      lab (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) = 1 →
        traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f
            (fun _ => 2) =
          ((twistFactor A 1 ^ f 1 : Rˣ) : R) * (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) *
            (1 + ((twistFactor A 1 ^ f 0 : Rˣ) : R) * (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) *
              (-((A ^ 4 : Rˣ) : R) - ((A ^ 4)⁻¹ : Rˣ))) ∧
        traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f
            (fun _ => 1) =
          1 + ((twistFactor A 1 ^ f 0 : Rˣ) : R) *
            (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ^ 2 := by
  intro R _ A lab f h0 h1
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨hXY, hall⟩ := LinkPoly.HomflyExample.hopf_component
  have hδ := neg_sq_sub_inv_sq A
  have hδ4 : -((A ^ 4 : Rˣ) : R) - ((A ^ 4)⁻¹ : Rˣ) = -(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4 := by
    simp
  have e0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
  have e1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
  have key : ∀ (c : Fin 1 → ℕ) (u v : R), bandColor A (c 0) (f 1) = C u + C v * X →
      traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f c =
        u + ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * ((twistFactor A 1 ^ f 0 : Rˣ) : R) * u + v) *
            (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) +
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * ((twistFactor A 1 ^ f 0 : Rˣ) : R) * v *
            ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4)) := by
    intro c u v hc
    have hfun : (fun s : LinkPoly.HomflyExample.hopf.Component =>
        Fin.addCases (motive := fun _ => R[X])
          (fun _ => twistedColor A (Finset.range (3 - 1))
            (f (lab s) - LinkPoly.HomflyExample.hopf.linking Kirby.flatHopfOrientation s s))
          (fun j => bandColor A (c j)
            (f (lab s) - LinkPoly.HomflyExample.hopf.linking Kirby.flatHopfOrientation s s))
          (lab s)) =
        fun s =>
          C (if s = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1
            else u) +
          C (if s = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then
            (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * ((twistFactor A 1 ^ f 0 : Rˣ) : R)
            else v) * X := by
      funext s
      rcases hall s with rfl | rfl
      · rw [h0, e0, Fin.addCases_left, Kirby.linking_flatHopfOrientation, if_pos rfl, sub_zero,
          if_pos rfl, if_pos rfl]
        exact twistedColor_range_two A (f 0)
      · rw [h1, e1, Fin.addCases_right, Kirby.linking_flatHopfOrientation, if_pos rfl, sub_zero,
          if_neg hXY.symm, if_neg hXY.symm]
        exact hc
    unfold traceBracket
    rw [hfun, LinkPoly.multiBracketAt_hopf_linear, if_pos rfl, if_pos rfl, if_neg hXY.symm,
      if_neg hXY.symm]
    ring
  constructor
  · rw [key (fun _ => 2) 0 ((twistFactor A 1 ^ f 1 : Rˣ) : R)
      (by rw [bandColor_two R A (f 1)]; simp), hδ, hδ4]
    ring
  · rw [key (fun _ => 1) 1 0 (by rw [bandColor_one R A (f 1)]; simp), hδ]
    ring

/-- Link. The surgery condition of a presentation is that of `Kirby.IsSurgery`: a manifold is
obtained by surgery on a framed link exactly when it is obtained by surgery along a tube of the
link whose parallels have the framings as linking numbers. -/
theorem isSurgery_iff_exists_isSurgeryAlong :
    ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery L M o ↔ ∃ T : Knot.Tube L.toLink,
        (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
          ∃ g, IsSurgeryAlong T o g := by
  intro n L M _ _ _ o
  constructor
  · rintro ⟨-, T, hT, h, g, h1, h2, h3⟩
    exact ⟨T, hT, g, h, h1, h2, h3⟩
  · rintro ⟨T, hT, g, h, h1, h2, h3⟩
    exact ⟨inferInstance, T, hT, h, g, h1, h2, h3⟩

/-- Link. The diagrams of a presentation are those of `Diagram.PD.IsFramedDiagramOfSphere`: a
code with integers is a diagram of a framed link exactly when it has a labelling by the
components of the link for which the integers are the framings. -/
theorem isFramedDiagramOfSphere_iff_exists_isMatchedDiagram :
    ∀ (k : ℕ) (P : Diagram.PD) (o : P.Orientation) (f : P.Component → ℤ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      P.IsFramedDiagramOfSphere o f L ↔
        ∃ lab, IsMatchedDiagram P o L.toLink lab ∧ ∀ s, f s = L.framing (lab s) := by
  intro k P o f L
  constructor
  · rintro ⟨K, D, comp, par, e, h1, h2, h3, h4, h5⟩
    exact ⟨e, ⟨e.bijective, K, D, comp, par, h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨lab, ⟨hb, K, D, comp, par, h1, h2, h3, h4⟩, h5⟩
    exact ⟨K, D, comp, par, Equiv.ofBijective lab hb, h1, h2, h3, h4, h5⟩

/-- Link. Over a field the relation is the quotient of the source: at a level `p = 2r ≥ 4` and a
root `A` of the `2p`-th cyclotomic polynomial, the denominator does not vanish and the trace is
the numerator divided by it. -/
theorem isColouredLinkTrace_iff_div :
    ∀ (F : Type) [Field F] (A : Fˣ) (r : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (k : ℕ) (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K)
      (c : Fin k → ℕ) (t : F),
      IsColouredLinkTrace A r o TK c t ↔ 2 ≤ r ∧ (cyclotomic (4 * r) F).IsRoot (A : F) ∧
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k))
          (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
          (D : Diagram.PD) (oD : D.Orientation) (lab : D.Component → Fin (n + k)),
          (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
            IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) o g ∧
            (∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
              g (T (Fin.natAdd n j) (s, w)) = TK j (s, w)) ∧
            IsMatchedDiagram D oD L.toLink lab ∧
            traceBracket A r D oD lab L.framing (fun _ => 1) ≠ 0 ∧
            t = traceBracket A r D oD lab L.framing c /
              traceBracket A r D oD lab L.framing fun _ => 1 := by
  intro F _ A r M _ _ _ o k K TK c t
  constructor
  · rintro ⟨hr, hA, n, L, T, g, D, oD, lab, h1, h2, h3, h4, hden, ht⟩
    exact ⟨hr, hA, n, L, T, g, D, oD, lab, h1, h2, h3, h4, hden.ne_zero,
      (eq_div_iff hden.ne_zero).2 ht⟩
  · rintro ⟨hr, hA, n, L, T, g, D, oD, lab, h1, h2, h3, h4, hden, ht⟩
    exact ⟨hr, hA, n, L, T, g, D, oD, lab, h1, h2, h3, h4, isUnit_iff_ne_zero.2 hden,
      (eq_div_iff hden).1 ht⟩

/-- Property. The empty banded link has trace `1`: with no component to colour, the two brackets
of a presentation coincide. -/
theorem eq_one_of_isColouredLinkTrace_fin_zero :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 0) (TK : Knot.Tube K)
      (c : Fin 0 → ℕ) (t : F), IsColouredLinkTrace A r o TK c t → t = 1 := by
  rintro F _ A r M _ _ _ o K TK c t ⟨-, -, n, L, T, g, D, oD, lab, -, -, -, -, hden, ht⟩
  have hc : c = fun _ => 1 := Subsingleton.elim _ _
  rw [hc] at ht
  exact hden.mul_eq_right.1 ht

/-- Link. The traces of the empty banded link: the number `1`, and it is a value exactly when
`r ≥ 2`, `A` is a root of the `4r`-th cyclotomic polynomial and the manifold has a surgery
presentation, in the sense of `Kirby.IsSurgery` and `Diagram.PD.IsFramedDiagramOfSphere`, on which
the bracket `WRT.colouredSum` of the surgery formula is invertible. -/
theorem isColouredLinkTrace_fin_zero_iff :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 0) (TK : Knot.Tube K)
      (c : Fin 0 → ℕ) (t : F),
      IsColouredLinkTrace A r o TK c t ↔ 2 ≤ r ∧ (cyclotomic (4 * r) F).IsRoot (A : F) ∧ t = 1 ∧
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
          (D : Diagram.PD) (oD : D.Orientation) (f : D.Component → ℤ),
          Kirby.IsSurgery L M o ∧ D.IsFramedDiagramOfSphere oD f L ∧
            IsUnit (colouredSum A (Finset.range (r - 1)) D oD f) := by
  intro F _ A r M _ _ _ o K TK c t
  constructor
  · rintro ⟨hr, hA, n, L, T, g, D, oD, lab, hfr, ⟨h, h1, h2, h3⟩, -,
      ⟨hb, K', D', comp, par, i1, i2, i3, i4⟩, hden, ht⟩
    have hc : c = fun _ => 1 := Subsingleton.elim _ _
    rw [hc] at ht
    refine ⟨hr, hA, hden.mul_eq_right.1 ht, n, L, D, oD, fun s => L.framing (lab s),
      ⟨inferInstance, T, hfr, h, g, h1, h2, h3⟩,
      ⟨K', D', comp, par, Equiv.ofBijective lab hb, i1, i2, i3, i4, fun _ => rfl⟩, ?_⟩
    rw [← traceBracket_fin_zero F A r D oD n lab L.framing fun _ => 1]
    exact hden
  · rintro ⟨hr, hA, rfl, n, L, D, oD, f, ⟨-, T, hfr, h, g, h1, h2, h3⟩,
      ⟨K', D', comp, par, e, i1, i2, i3, i4, i5⟩, hne⟩
    have hden : IsUnit (traceBracket A r D oD (n := n) (k := 0) e L.framing fun _ => 1) := by
      rw [traceBracket_fin_zero F A r D oD n e L.framing fun _ => 1]
      have hf : f = fun s => L.framing (e s) := funext i5
      rw [← hf]
      exact hne
    have hc : c = fun _ => 1 := Subsingleton.elim _ _
    exact ⟨hr, hA, n, L, T, g, D, oD, e, hfr, ⟨h, h1, h2, h3⟩, fun j => j.elim0,
      ⟨e.bijective, K', D', comp, par, i1, i2, i3, i4⟩, hden, by rw [hc, one_mul]⟩

/-- Value. In the 3-sphere the empty banded link has exactly one trace, the number `1`, at every
level `p = 2r ≥ 4` and every root `A` of the `2p`-th cyclotomic polynomial: the sphere is
presented by the empty surgery link, whose bracket is `1`. -/
theorem isColouredLinkTrace_sphere_fin_zero_iff :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ), 2 ≤ r → (cyclotomic (4 * r) F).IsRoot (A : F) →
      ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (TK : Knot.Tube K)
        (c : Fin 0 → ℕ) (t : F),
        IsColouredLinkTrace A r (Manifold.sphereOrientation 3) TK c t ↔ t = 1 := by
  intro F _ A r hr hA K TK c t
  rw [isColouredLinkTrace_fin_zero_iff]
  refine ⟨fun h => h.2.2.1, fun ht => ⟨hr, hA, ht, ?_⟩⟩
  obtain ⟨f, hf⟩ := Diagram.PD.IsDiagramOfSphere.exists_isFramedDiagramOfSphere
    (L := (⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0))
    (Diagram.PD.isDiagramOfSphere_unlink_of_loops_eq (LinkPoly.HomflyExample.loops 0)
      (LinkPoly.HomflyExample.loopsO 0) rfl rfl)
  refine ⟨0, _, _, _, f, Kirby.isSurgery_sphere_of_fin_zero _, hf, ?_⟩
  rw [colouredSum_of_numCrossings_eq_zero A _ _ _ f rfl]
  have hE : IsEmpty (LinkPoly.HomflyExample.loops 0).Component := by
    obtain ⟨K', D', comp, par, e, -⟩ := hf
    exact e.isEmpty
  rw [Finset.prod_of_isEmpty]
  exact isUnit_one

/-- Value. In `S¹ × S²`, a surface times a circle as in the source, the empty banded link has
exactly one trace, the number `1`, at every level `p = 2r ≥ 4` and every primitive `2p`-th root
of unity `A` of a field: the manifold is presented by the great circle with framing `0`, on which
the bracket of the Kirby colour is not zero. -/
theorem isColouredLinkTrace_circle_prod_sphere_fin_zero_iff :
    ∀ (F : Type) [Field F] (A : Fˣ) (r : ℕ), 2 ≤ r → IsPrimitiveRoot (A : F) (4 * r) →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (_ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (K : Knot.Link (𝓡 3) M 0) (TK : Knot.Tube K) (c : Fin 0 → ℕ) (t : F),
        IsColouredLinkTrace A r o TK c t ↔ t = 1 := by
  intro F _ A r hr hA M _ _ _ o φ K TK c t
  rw [isColouredLinkTrace_fin_zero_iff]
  refine ⟨fun h => h.2.2.1, fun ht => ⟨hr, hA.isRoot_cyclotomic (by omega), ht, ?_⟩⟩
  have hφb : ∀ q, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) φ.symm q) := fun q =>
    (φ.symm.isLocalDiffeomorph q).bijective_mfderiv (by simp)
  have hφ1 : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 3) 1 φ.symm := φ.symm.contMDiff.of_le (by simp)
  have hsurg : Kirby.IsSurgery
      (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o :=
    (Kirby.isSurgery_greatCircle_zero (o.comap φ.symm hφ1 hφb)).of_diffeomorphic
      ⟨φ.symm, Manifold.Orientation.preserves_comap o φ.symm hφ1 hφb⟩
  obtain ⟨f, hf⟩ := Diagram.PD.IsDiagramOfSphere.exists_isFramedDiagramOfSphere
    (L := (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1))
    (Diagram.PD.isDiagramOfSphere_greatCircle (LinkPoly.HomflyExample.loops 1)
      (LinkPoly.HomflyExample.loopsO 1) rfl rfl)
  refine ⟨1, _, _, _, f, hsurg, hf, ?_⟩
  rw [colouredSum_of_numCrossings_eq_zero A _ _ _ f rfl]
  obtain ⟨K', D', comp, par, e, -, -, -, -, h5⟩ := hf
  refine isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => ?_)
  rw [h5 s]
  exact colouredStabilizer_zero_ne_zero A hr hA

/-- Property. With the trivial colour `1` on every component the trace is `1`, as the source
notes: the trivial colour removes the component. -/
theorem eq_one_of_isColouredLinkTrace_one :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (k : ℕ) (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K)
      (t : F), IsColouredLinkTrace A r o TK (fun _ => 1) t → t = 1 := by
  rintro F _ A r M _ _ _ o k K TK t ⟨-, -, n, L, T, g, D, oD, lab, -, -, -, -, hden, ht⟩
  exact hden.mul_eq_right.1 ht

/-- Property. A component with the colour `0`, which is outside the range of the source, makes
the trace vanish. -/
theorem eq_zero_of_isColouredLinkTrace_zero :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (k : ℕ) (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K)
      (c : Fin k → ℕ) (j : Fin k) (t : F), c j = 0 → IsColouredLinkTrace A r o TK c t → t = 0 := by
  rintro F _ A r M _ _ _ o k K TK c j t hj
    ⟨-, -, n, L, T, g, D, oD, lab, -, -, -, hlab, hden, ht⟩
  obtain ⟨s, hs⟩ := hlab.1.2 (Fin.natAdd n j)
  have hnum : traceBracket A r D oD lab L.framing c = 0 := by
    unfold traceBracket
    refine LinkPoly.multiBracketAt_eq_zero_of_eq_zero A D _ s ?_
    rw [hs, Fin.addCases_right, hj]
    unfold bandColor
    simp
  rw [hnum] at ht
  exact hden.mul_left_eq_zero.1 ht

/-- Property. A trace exists only in the regime of the source: over a field of characteristic
zero the level is `p = 2r ≥ 4` and `A` is a primitive `2p`-th root of unity. -/
theorem isPrimitiveRoot_of_isColouredLinkTrace :
    ∀ (F : Type) [Field F] [CharZero F] (A : Fˣ) (r : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (k : ℕ) (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K)
      (c : Fin k → ℕ) (t : F), IsColouredLinkTrace A r o TK c t →
        2 ≤ r ∧ IsPrimitiveRoot (A : F) (4 * r) := by
  rintro F _ _ A r M _ _ _ o k K TK c t ⟨hr, hA, -⟩
  have : NeZero ((4 * r : ℕ) : F) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  exact ⟨hr, Polynomial.isRoot_cyclotomic_iff.1 hA⟩

/-- Non-example. At `A = 1` in the rational numbers, which is not a primitive root of unity of
the order `2p` of any level, no banded link has a trace: not even the great circle of the
3-sphere, although the quotient of the brackets of its presentations is defined there. -/
theorem not_isColouredLinkTrace_rat_one :
    ∀ (r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K) (c : Fin k → ℕ) (t : ℚ),
      ¬ IsColouredLinkTrace (1 : ℚˣ) r o TK c t := by
  intro r M _ _ _ o k K TK c t h
  obtain ⟨hr, h1⟩ := isPrimitiveRoot_of_isColouredLinkTrace ℚ 1 r M o k K TK c t h
  rw [Units.val_one, IsPrimitiveRoot.one_left_iff] at h1
  omega

/-- Property. At the level `p = 4` a circle has the value `-A ^ 2 - A ^ (-2) = 0`, and the trace
of every banded link with at least one component vanishes, in every 3-manifold and on every
presentation: the bracket of a diagram is then the product of the constant terms of the colours,
and the usual colour `z` has none. -/
theorem eq_zero_of_isLinkTrace_two :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (k : ℕ) (K : Knot.Link (𝓡 3) M (k + 1))
      (TK : Knot.Tube K) (t : F), IsLinkTrace A 2 o TK t → t = 0 := by
  rintro F _ A M _ _ _ o k K TK t ⟨-, hA, n, L, T, g, D, oD, lab, -, -, -, hlab, hden, ht⟩
  have hδ := circle_eq_zero_of_isRoot_cyclotomic_eight A hA
  obtain ⟨s, hs⟩ := hlab.1.2 (Fin.natAdd n 0)
  have hnum : traceBracket A 2 D oD lab L.framing (fun _ => 2) = 0 := by
    unfold traceBracket
    rw [LinkPoly.multiBracketAt_eq_prod_eval_zero_of_circle_eq_zero A hδ]
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    rw [hs, Fin.addCases_right]
    unfold bandColor
    simp
  rw [hnum] at ht
  exact hden.mul_left_eq_zero.1 ht

/-- Example. The great circle of the 3-sphere with the band of framing `f`, coloured by `n`: at
every level `p = 2r ≥ 4` and every root `A` of the `2p`-th cyclotomic polynomial, the number
`μ_{n-1}^f ⟨e_{n-1}⟩` is a value of its trace.  The presentation has no surgery component, and
the diagram is a circle without crossings. -/
theorem isColouredLinkTrace_greatCircle :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ), 2 ≤ r → (cyclotomic (4 * r) F).IsRoot (A : F) →
      ∀ (f : ℤ) (n : ℕ),
        IsColouredLinkTrace A r (Manifold.sphereOrientation 3) (Knot.SphereTube.tube f)
          (fun _ => n)
          (((twistFactor A (n - 1) ^ f : Fˣ) : F) *
            (Chebyshev.S F ((n : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ))) := by
  intro F _ A r hr hA f n
  exact WRT.isColouredLinkTrace_greatCircle A hr hA f n

/-- Example. The great circle with the band of framing `f` has the trace `(-A ^ 3) ^ f` times
the value `-A ^ 2 - A ^ (-2)` of a circle, at every level `p = 2r ≥ 4` and every root `A` of the
`2p`-th cyclotomic polynomial: the Kauffman bracket of the framed unknot, as the source says of
links in a ball. -/
theorem isLinkTrace_greatCircle :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ), 2 ≤ r → (cyclotomic (4 * r) F).IsRoot (A : F) →
      ∀ f : ℤ, IsLinkTrace A r (Manifold.sphereOrientation 3) (Knot.SphereTube.tube f)
        (((twistFactor A 1 ^ f : Fˣ) : F) * (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ))) := by
  intro F _ A r hr hA f
  have h := isColouredLinkTrace_greatCircle F A r hr hA f 2
  have h2 : (Chebyshev.S F (((2 : ℕ) : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) =
      -((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ) := by
    norm_num
  rw [h2] at h
  exact h

/-- Example. The great circle with its band of framing `0` has the trace `-A ^ 2 - A ^ (-2)`, at
every level `p = 2r ≥ 4` and every root `A` of the `2p`-th cyclotomic polynomial. -/
theorem isLinkTrace_greatCircle_zero :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ), 2 ≤ r → (cyclotomic (4 * r) F).IsRoot (A : F) →
      IsLinkTrace A r (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
        (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) := by
  intro F _ A r hr hA
  have h := isLinkTrace_greatCircle F A r hr hA 0
  rw [zpow_zero, Units.val_one, one_mul] at h
  exact h

/-- Example. In the field `K_p = ℚ[A]/(φ_{2p}(A))` of the source, at every level `p = 2r ≥ 4`,
the generator `A` is a unit, and the great circle with its band of framing `0` has the trace
`-A ^ 2 - A ^ (-2)` there. -/
theorem isLinkTrace_greatCircle_zero_adjoinRoot :
    ∀ r : ℕ, 2 ≤ r → ∃ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ ∧
        IsLinkTrace A r (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
          (-((A ^ 2 : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ) :
            AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) -
              ((A ^ 2)⁻¹ : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ)) := by
  intro r hr
  obtain ⟨A, hA⟩ := exists_unit_eq_root (r := r) (by omega)
  exact ⟨A, hA, isLinkTrace_greatCircle_zero _ A r hr
    (by rw [hA]; exact isRoot_cyclotomic_root r)⟩

/-- Value. On the diagram of the unknot with one positive crossing, the bracket of the banded
unknot with framing `a` is `(-A ^ 3) ^ a (-A ^ 2 - A ^ (-2))`, as on the circle without crossings:
the twists of the colour make up for the writhe of the diagram.  So, at a level `p = 2r ≥ 4` and
a root `A` of the `2p`-th cyclotomic polynomial, the bracket of this diagram is a value of the
trace of the great circle with its band of framing `a`. -/
theorem isLinkTrace_kinkCode :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ)
      (lab : (Diagram.kinkCode 0).Component → Fin (0 + 1)) (f : Fin (0 + 1) → ℤ),
      traceBracket A r (Diagram.kinkCode 0) (Diagram.kinkOrientation 0) lab f (fun _ => 2) =
          ((twistFactor A 1 ^ f 0 : Rˣ) : R) * (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ∧
        (2 ≤ r → (cyclotomic (4 * r) R).IsRoot (A : R) →
          IsLinkTrace A r (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (f 0))
            (traceBracket A r (Diagram.kinkCode 0) (Diagram.kinkOrientation 0) lab f
              fun _ => 2)) := by
  intro R _ A r lab f
  have hδ : -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  have hcard : Fintype.card (Diagram.kinkCode 0).Component = 1 :=
    Diagram.isDiagramOfSphere_kinkCode_zero.card_component
  have hsub : Subsingleton (Diagram.kinkCode 0).Component :=
    Fintype.card_le_one_iff_subsingleton.1 hcard.le
  have hfin : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_one
  have hfac : ∀ s : (Diagram.kinkCode 0).Component,
      ((twistFactor A 1 ^
        (f (lab s) - (Diagram.kinkCode 0).linking (Diagram.kinkOrientation 0) s s) : Rˣ) : R) =
          ((twistFactor A 1 ^ (f 0 - 1) : Rˣ) : R) := by
    intro s
    rw [Diagram.PD.linking_eq_writhe_of_subsingleton, Diagram.writhe_kinkCode_zero,
      Subsingleton.elim (lab s) 0]
  have key : traceBracket A r (Diagram.kinkCode 0) (Diagram.kinkOrientation 0) lab f
      (fun _ => 2) =
        ((twistFactor A 1 ^ f 0 : Rˣ) : R) * (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) := by
    rw [traceBracket_zero_two R A r _ _ 1 lab f, Finset.prod_congr rfl fun s _ => hfac s,
      Finset.prod_const, Finset.card_univ, hcard, pow_one, LinkPoly.bracketAt_kinkCode_zero, hδ,
      ← coe_twistFactor_one, ← mul_assoc, ← Units.val_mul, zpow_sub_one, inv_mul_cancel_right]
  refine ⟨key, fun hr hA => ?_⟩
  rw [key]
  exact isLinkTrace_greatCircle R A r hr hA (f 0)

/-- Value. A surgery component with a framing other than `0`, at the level `p = 6`: on the
standard code of the Hopf link with the framing `1` on the surgery component and `b` on the banded
one, at a primitive twelfth root of unity `A` of a field, the denominator does not vanish and the
quotient of the two brackets is `(-A ^ 3) ^ (b - 1) (-A ^ 2 - A ^ (-2))`, a trace of the great
circle with its band of framing `b - 1`.  Blowing down the surgery component, a Kirby move, turns
this Hopf link into that banded unknot of the 3-sphere: the twists of the Kirby colour make up
for the move, as independence of the presentation requires. -/
theorem isLinkTrace_hopf_blowDown :
    ∀ (F : Type) [Field F] (A : Fˣ), IsPrimitiveRoot (A : F) 12 →
      ∀ (lab : LinkPoly.HomflyExample.hopf.Component → Fin (1 + 1)) (f : Fin (1 + 1) → ℤ),
        lab (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 0 →
        lab (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) = 1 →
        f 0 = 1 →
          traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f
            (fun _ => 1) ≠ 0 ∧
          traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f
              (fun _ => 2) =
            ((twistFactor A 1 ^ (f 1 - 1) : Fˣ) : F) * (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) *
              traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f
                (fun _ => 1) ∧
          IsLinkTrace A 3 (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (f 1 - 1))
            (traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f
                (fun _ => 2) /
              traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f
                (fun _ => 1)) := by
  intro F _ A hA lab f h0 h1 hf0
  have h4 := pow_four_add_one hA
  have h6 := pow_six_eq_neg_one hA
  have hA0 : (A : F) ≠ 0 := A.ne_zero
  have hδ : -((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ) = -1 := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp
    linear_combination (-1 : F) * h4
  have hδ4 : -((A ^ 4 : Fˣ) : F) - ((A ^ 4)⁻¹ : Fˣ) = 1 := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp
    linear_combination (-(A : F) ^ 2) * h6 + (-1 : F) * h4
  have hμ : ((twistFactor A 1 ^ f 1 : Fˣ) : F) =
      ((twistFactor A 1 ^ (f 1 - 1) : Fˣ) : F) * (-(A : F) ^ 3) := by
    rw [← coe_twistFactor_one, ← Units.val_mul, zpow_sub_one, inv_mul_cancel_right]
  obtain ⟨hnum, hden⟩ := traceBracket_hopf F A lab f h0 h1
  rw [hf0, zpow_one, coe_twistFactor_one, hδ, hδ4, hμ] at hnum
  rw [hf0, zpow_one, coe_twistFactor_one, hδ] at hden
  have hden0 : traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f
      (fun _ => 1) ≠ 0 := by
    rw [hden]
    intro h
    have h3 : (A : F) ^ 3 = 1 := by linear_combination -h
    exact hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h3
  have hval : traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f
      (fun _ => 2) =
      ((twistFactor A 1 ^ (f 1 - 1) : Fˣ) : F) * (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) *
        traceBracket A 3 LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation lab f
          (fun _ => 1) := by
    rw [hnum, hden, hδ]
    linear_combination ((twistFactor A 1 ^ (f 1 - 1) : Fˣ) : F) * h6
  refine ⟨hden0, hval, ?_⟩
  rw [hval, mul_div_assoc, div_self hden0, mul_one]
  exact isLinkTrace_greatCircle F A 3 (by norm_num) (hA.isRoot_cyclotomic (by norm_num)) (f 1 - 1)

/-- Example. A banded knot in the 3-sphere, at a level `p = 2r ≥ 4` and a root `A` of the `2p`-th
cyclotomic polynomial: for every diagram `D` of the knot, the Kauffman state sum of `D` times
`(-A ^ 3) ^ (a - w)` is a value of the trace, where `a` is the linking number of the knot with
the parallel of its band and `w` is the writhe of `D`.  This is the Kauffman bracket of the
framed knot, as the source says of links in a ball. -/
theorem isLinkTrace_sphere_knot :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ), 2 ≤ r → (cyclotomic (4 * r) F).IsRoot (A : F) →
      ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (TK : Knot.Tube K)
        (D : Diagram.PD) (oD : D.Orientation), D.IsDiagramOfSphere oD K →
          IsLinkTrace A r (Manifold.sphereOrientation 3) TK
            (((twistFactor A 1 ^ ((TK.corePair 0).sphereLinkingNumber 0 1 - D.writhe oD) : Fˣ) :
              F) * LinkPoly.bracketAt A D) := by
  intro F _ A r hr hA K TK D oD hD
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + 1) :=
    ⟨K, fun _ => (TK.corePair 0).sphereLinkingNumber 0 1⟩
  let T : Knot.Tube L.toLink := TK
  obtain ⟨lab, hlab⟩ := hD.exists_labelling
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (Kirby.attachingMap (T.sublink (Fin.castAddEmb 1)))
  have hfin : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_one
  have hcard : Fintype.card D.Component = 1 := hD.card_component
  have hsub : Subsingleton D.Component := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  have key2 : traceBracket A r D oD (n := 0) (k := 1) lab L.framing (fun _ => 2) =
      ((twistFactor A 1 ^ ((TK.corePair 0).sphereLinkingNumber 0 1 - D.writhe oD) : Fˣ) : F) *
        LinkPoly.bracketAt A D := by
    rw [traceBracket_zero_two F A r D oD 1 lab L.framing]
    have hfac : ∀ s : D.Component,
        ((twistFactor A 1 ^ (L.framing (lab s) - D.linking oD s s) : Fˣ) : F) =
          ((twistFactor A 1 ^ ((TK.corePair 0).sphereLinkingNumber 0 1 - D.writhe oD) : Fˣ) :
            F) := by
      intro s
      rw [Diagram.PD.linking_eq_writhe_of_subsingleton]
    rw [Finset.prod_congr rfl fun s _ => hfac s, Finset.prod_const, Finset.card_univ, hcard,
      pow_one]
  have key1 : traceBracket A r D oD (n := 0) (k := 1) lab L.framing (fun _ => 1) = 1 :=
    traceBracket_zero_one F A r D oD 1 lab L.framing
  refine ⟨hr, hA, 0, L, T, id, D, oD, lab, ?_,
    ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
    ?_, hlab, ?_, ?_⟩
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi]
  · intro j s w _
    have hj : (Fin.natAdd 0 j : Fin (0 + 1)) = j := Subsingleton.elim _ _
    show TK (Fin.natAdd 0 j) (s, w) = TK j (s, w)
    rw [hj]
  · rw [key1]
    exact isUnit_one
  · rw [key1, key2, mul_one]

/-- Example. The left-handed trefoil in the 3-sphere has a band, and with any band its trace, at
a level `p = 2r ≥ 4` and a root `A` of the `2p`-th cyclotomic polynomial, is
`(-A ^ 3) ^ (a + 3) δ (A ^ 7 - A ^ 3 - A ^ (-5))`, where `a` is the linking number of the knot
with the parallel of the band and `δ = -A ^ 2 - A ^ (-2)` is the value of a circle: the Kauffman
bracket `A ^ 7 - A ^ 3 - A ^ (-5)` of the standard diagram with three crossings, of writhe `-3`,
corrected to the framing `a`, in the normalisation in which the unknot has the trace `δ`. -/
theorem isLinkTrace_leftTrefoil :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ), 2 ≤ r → (cyclotomic (4 * r) F).IsRoot (A : F) →
      Nonempty (Knot.Tube Knot.leftTrefoil.toSphere) ∧
      ∀ TK : Knot.Tube Knot.leftTrefoil.toSphere,
        IsLinkTrace A r (Manifold.sphereOrientation 3) TK
          (((twistFactor A 1 ^ ((TK.corePair 0).sphereLinkingNumber 0 1 + 3) : Fˣ) : F) *
            ((-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) *
              ((A : F) ^ 7 - (A : F) ^ 3 - ((A⁻¹ : Fˣ) : F) ^ 5))) := by
  intro F _ A r hr hA
  refine ⟨Knot.Tube.nonempty_sphere _, fun TK => ?_⟩
  have h := isLinkTrace_sphere_knot F A r hr hA _ TK _ _
    Diagram.PD.isDiagramOf_trefoilCode_leftTrefoil.toSphere
  have hb : LinkPoly.bracketAt A (Diagram.Example.trefoilCode true) =
      (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) *
        ((A : F) ^ 7 - (A : F) ^ 3 - ((A⁻¹ : Fˣ) : F) ^ 5) := by
    have hxy : (A : F) * ((A⁻¹ : Fˣ) : F) = 1 := by simp
    have hn : (Diagram.Example.trefoilCode true).numCrossings = 3 := rfl
    have hp : LinkPoly.stateProfile (Diagram.Example.trefoilCode true) =
        {(0, 3), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (3, 2)} :=
      Diagram.PD.trefoilCode_profile
    rw [LinkPoly.bracketAt_eq_sum_stateProfile, hp, hn, neg_sq_sub_inv_sq]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    linear_combination (3 * (A : F) * ((A⁻¹ : Fˣ) : F) ^ 4 - (A : F) ^ 2 * ((A⁻¹ : Fˣ) : F) ^ 5 +
      4 * (A : F) ^ 3 * ((A⁻¹ : Fˣ) : F) ^ 2 - 3 * (A : F) ^ 4 * ((A⁻¹ : Fˣ) : F) ^ 3 +
      (A : F) ^ 5 - 2 * (A : F) ^ 6 * ((A⁻¹ : Fˣ) : F)) * hxy
  rw [Diagram.Example.writhe_trefoilCode.1, sub_neg_eq_add, hb] at h
  exact h

/-- Example. A circle fibre of `S¹ × S²`, the product of a surface and a circle as in the source,
with its product band has the trace `0` at every level `p = 2r ≥ 6`: for every oriented
3-manifold `(M, o)` with a diffeomorphism `φ` onto `S¹ × S²` there is a knot `K` of `M` with a
tube which `φ` carries to a product, the point with the circle coordinate `t` and the disc
coordinate `w` going to `(e^{it}, ψ w)`, and whose trace is `0` at every primitive `2p`-th root
of unity `A` of a field.  The presentation is the Hopf link: surgery with framing `0` on one
component gives `S¹ × S²`, and the other component becomes the fibre; the Kirby colour on the
surgery component kills a strand through it.  At the level `p = 6`, where `δ = -1` and
`-A ^ 4 - A ^ (-4) = 1`, this is the vanishing of the numerator
`μ ^ b δ (1 + δ (-A ^ 4 - A ^ (-4)))` of `traceBracket_hopf`. -/
theorem isLinkTrace_circle_prod_sphere_fibre :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
        (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w)) ∧
          ∀ (F : Type) [Field F] (A : Fˣ) (r : ℕ), 3 ≤ r → IsPrimitiveRoot (A : F) (4 * r) →
            IsLinkTrace A r o TK 0 := by
  intro M _ _ _ o φ
  exact exists_isLinkTrace_circle_prod_sphere_fibre o φ

/-- Value. A link in a ball of a surface times a circle has the Kauffman bracket of the link as
its trace, as the source remarks: for every oriented 3-manifold `(M, o)` with a diffeomorphism
`φ` onto `S¹ × S²` there is a banded knot of `M`, an unknot which `φ` carries into the open ball
`(S¹ ∖ {1}) × (S² ∖ {v})`, whose trace at every level `p = 2r ≥ 4` and every primitive `2p`-th
root of unity `A` of a field is `⟨e_{n-1}⟩` for the colour `n`, and `-A ^ 2 - A ^ (-2)`, the
bracket of the unknot, for the usual colour.  The presentation is a trivial link of two
components with framings `0`: surgery on one circle gives `S¹ × S²`, and the other circle becomes
the knot. -/
theorem isLinkTrace_circle_prod_sphere_ball :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
        (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∀ p, (φ (TK 0 p)).1 ≠ 1 ∧ (φ (TK 0 p)).2 ≠ v) ∧
          ∀ (F : Type) [Field F] (A : Fˣ) (r : ℕ), 2 ≤ r → IsPrimitiveRoot (A : F) (4 * r) →
            (∀ n : ℕ, IsColouredLinkTrace A r o TK (fun _ => n)
              ((Chebyshev.S F ((n : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)))) ∧
            IsLinkTrace A r o TK (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) := by
  intro M _ _ _ o φ
  obtain ⟨K, TK, v, hball, h⟩ := exists_isColouredLinkTrace_circle_prod_sphere_ball o φ
  refine ⟨K, TK, v, hball, fun F _ A r hr hA => ?_⟩
  have hΩ : IsUnit (colouredStabilizer A (Finset.range (r - 1)) 0) :=
    isUnit_iff_ne_zero.2 (colouredStabilizer_zero_ne_zero A hr hA)
  have hA' : (cyclotomic (4 * r) F).IsRoot (A : F) := hA.isRoot_cyclotomic (by omega)
  refine ⟨h F A r hr hA' hΩ, ?_⟩
  have h2 := h F A r hr hA' hΩ 2
  have e : (Chebyshev.S F (((2 : ℕ) : ℤ) - 1)).eval (-((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ)) =
      -((A ^ 2 : Fˣ) : F) - ((A ^ 2)⁻¹ : Fˣ) := by
    norm_num
  rw [e] at h2
  exact h2

/-- Property. A manifold in which a banded link has a trace is obtained by surgery on a framed
link in the 3-sphere: the first components of a presentation. -/
theorem exists_isSurgery_of_isColouredLinkTrace :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (k : ℕ) (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K)
      (c : Fin k → ℕ) (t : F), IsColouredLinkTrace A r o TK c t →
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L M o := by
  rintro F _ A r M _ _ _ o k K TK c t ⟨-, -, n, L, T, g, D, oD, lab, hfr, ⟨h, h1, h2, h3⟩, -⟩
  exact ⟨n, ⟨L.toLink.sublink (Fin.castAddEmb k), fun i => L.framing (Fin.castAdd k i)⟩,
    inferInstance, T.sublink (Fin.castAddEmb k), fun i => hfr (Fin.castAdd k i), h, g, h1, h2, h3⟩

/-- Non-example. A banded link in a manifold that is not compact has no trace: the manifold has
no surgery presentation. -/
theorem not_isColouredLinkTrace_of_noncompactSpace :
    ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [NoncompactSpace M]
      (o : Manifold.Orientation (𝓡 3) M) (k : ℕ) (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K)
      (c : Fin k → ℕ) (t : F), ¬ IsColouredLinkTrace A r o TK c t := by
  intro F _ A r M _ _ _ _ o k K TK c t ht
  obtain ⟨n, L, hL⟩ := exists_isSurgery_of_isColouredLinkTrace F A r M o k K TK c t ht
  exact Kirby.not_isSurgery_of_noncompactSpace hL

/-- Value, for every colour. On the diagram of the unknot with one positive crossing the bracket
of the banded unknot with framing `a` and colour `n + 1` is `μ_n ^ a ⟨e_n⟩`, as on the circle
without crossings: the twists of the colour make up for the writhe of the diagram, the curl of a
strand coloured by `e_n` being worth the factor `μ_n`.  So, at a level `p = 2r ≥ 4` and a root
`A` of the `2p`-th cyclotomic polynomial, the bracket of this diagram is a value of the trace of
the great circle with its band of framing `a` and this colour. -/
theorem isColouredLinkTrace_kinkCode :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ)
      (o : (Diagram.Example.kinkCode true).Orientation)
      (lab : (Diagram.Example.kinkCode true).Component → Fin (0 + 1)) (f : Fin (0 + 1) → ℤ)
      (n : ℕ),
      traceBracket A r (Diagram.Example.kinkCode true) o lab f (fun _ => n + 1) =
          ((twistFactor A n ^ f 0 : Rˣ) : R) *
            (Chebyshev.S R (n : ℤ)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ∧
        (2 ≤ r → (cyclotomic (4 * r) R).IsRoot (A : R) →
          IsColouredLinkTrace A r (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (f 0))
            (fun _ => n + 1)
            (traceBracket A r (Diagram.Example.kinkCode true) o lab f fun _ => n + 1)) := by
  intro R _ A r o lab f n
  have hfin : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_one
  have hcol : (fun s : (Diagram.Example.kinkCode true).Component =>
      Fin.addCases (motive := fun _ => R[X])
        (fun _ : Fin 0 => twistedColor A (Finset.range (r - 1))
          (f (lab s) - (Diagram.Example.kinkCode true).linking o s s))
        (fun _ : Fin 1 => bandColor A (n + 1)
          (f (lab s) - (Diagram.Example.kinkCode true).linking o s s)) (lab s)) =
      fun _ => C ((twistFactor A n ^ (f 0 - 1) : Rˣ) : R) * Chebyshev.S R (n : ℤ) := by
    funext s
    rw [Diagram.PD.linking_kinkCode, if_pos rfl, Subsingleton.elim (lab s) 0]
    exact (Fin.addCases_right (m := 0) (motive := fun _ => R[X]) (0 : Fin 1)).trans (by
      unfold bandColor
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right])
  have key : traceBracket A r (Diagram.Example.kinkCode true) o lab f (fun _ => n + 1) =
      ((twistFactor A n ^ f 0 : Rˣ) : R) *
        (Chebyshev.S R (n : ℤ)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) := by
    unfold traceBracket
    rw [hcol, multiBracketAt_kinkCode_C_mul_chebyshevS, ← mul_assoc, ← Units.val_mul,
      zpow_sub_one, inv_mul_cancel_right]
  refine ⟨key, fun hr hA => ?_⟩
  rw [key]
  have h := WRT.isColouredLinkTrace_greatCircle A hr hA (f 0) (n + 1)
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
  exact h

/-- Value, the colour `3`. The code `Diagram.Example.kinkCode true` has one crossing and one
component, of writhe `1` for every orientation: the diagram of the unknot with one positive
crossing.  On it the bracket of the banded unknot with framing `a` and colour `3` is
`A ^ (8 a) (δ ^ 2 - 1)`, where `δ = -A ^ 2 - A ^ (-2)` is the value of a circle: the colour `3`
is `z ^ 2 - 1`, the brackets of the diagram and of its 2-cable are state sums, and the curl of a
strand with this colour is worth `A ^ 8`.  At a level `p = 2r ≥ 4` and a root `A` of the `2p`-th
cyclotomic polynomial, this number is a value of the trace of the great circle with its band of
framing `a` and colour `3`. -/
theorem isColouredLinkTrace_kinkCode_three :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ)
      (o : (Diagram.Example.kinkCode true).Orientation)
      (lab : (Diagram.Example.kinkCode true).Component → Fin (0 + 1)) (f : Fin (0 + 1) → ℤ),
      ((Diagram.Example.kinkCode true).numCrossings = 1 ∧
        Fintype.card (Diagram.Example.kinkCode true).Component = 1 ∧
        ∀ s, (Diagram.Example.kinkCode true).linking o s s = 1) ∧
      traceBracket A r (Diagram.Example.kinkCode true) o lab f (fun _ => 3) =
          ((A ^ (8 * f 0) : Rˣ) : R) * ((-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ^ 2 - 1) ∧
        (2 ≤ r → (cyclotomic (4 * r) R).IsRoot (A : R) →
          IsColouredLinkTrace A r (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (f 0))
            (fun _ => 3)
            (((A ^ (8 * f 0) : Rˣ) : R) * ((-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ^ 2 - 1))) := by
  intro R _ A r o lab f
  have hμ : twistFactor A 2 ^ f 0 = A ^ (8 * f 0) := by
    have h : twistFactor A 2 = A ^ (8 : ℤ) := by
      rw [twistFactor, neg_one_sq, one_mul, zpow_ofNat]
    rw [h, ← zpow_mul]
  have hS : (Chebyshev.S R ((2 : ℕ) : ℤ)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) =
      (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ^ 2 - 1 := by
    rw [Nat.cast_ofNat, Chebyshev.S_two, eval_sub, eval_pow, eval_X, eval_one]
  have h := isColouredLinkTrace_kinkCode R A r o lab f 2
  rw [hμ, hS] at h
  exact ⟨⟨rfl, Diagram.PD.card_component_kinkCode true, fun s => by
    rw [Diagram.PD.linking_kinkCode, if_pos rfl]⟩, h.1, fun hr hA => h.1 ▸ h.2 hr hA⟩

/-- Value. All the traces of the banded links of the 3-sphere, at the level `p = 10` and in
characteristic `5`, where a square root `A` of `-1` is a root of the twentieth cyclotomic
polynomial. The banded link `TK` with the colours `c` has exactly one trace, the product of the
colours times `A ^ (x B x)`, where `B` is the linking matrix of the link with the framings of its
bands on the diagonal, and `x` is `c - 1`. -/
theorem isColouredLinkTrace_sphere_iff :
    ∀ (F : Type) [Field F] [CharP F 5] (A : Fˣ), A ^ 2 = -1 →
      ∀ (k : ℕ) (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
        (TK : Knot.Tube K) (c : Fin k → ℕ) (t : F),
        IsColouredLinkTrace A 5 (Manifold.sphereOrientation 3) TK c t ↔
          t = (∏ i, (c i : F)) * ((A ^ ((fun i => (c i : ℤ) - 1) ⬝ᵥ K.linkingMatrix
            (fun i => (TK.corePair i).sphereLinkingNumber 0 1) *ᵥ fun i => (c i : ℤ) - 1) : Fˣ) :
              F) := by
  intro F _ _ A hA k K TK c t
  exact ComplementaryLemmas.LinkTrace.isColouredLinkTrace_sphere_iff hA TK c t

/-- Value. In the same case the great circle of the 3-sphere with its band of framing `f` has
exactly one trace, the number `2 A ^ f`: the trace tells the framings of the band apart modulo
`4`. -/
theorem isLinkTrace_greatCircle_iff :
    ∀ (F : Type) [Field F] [CharP F 5] (A : Fˣ), A ^ 2 = -1 → ∀ (f : ℤ) (t : F),
      IsLinkTrace A 5 (Manifold.sphereOrientation 3) (Knot.SphereTube.tube f) t ↔
        t = 2 * ((A ^ f : Fˣ) : F) := by
  intro F _ _ A hA f t
  refine (isColouredLinkTrace_sphere_iff F A hA 1 _ _ _ t).trans ?_
  simp [Knot.Link.linkingMatrix, Matrix.mulVec, dotProduct,
    Knot.SphereTube.sphereLinkingNumber_corePair_tube]

end WRT.LinkTraceSanity
