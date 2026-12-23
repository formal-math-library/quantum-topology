/-
The slope conjectures for the cables of a knot.
-/
import Canon.Bridge.Proofs.Slope.CableAssembly
import Canon.Bridge.Proofs.Slope.CableSurface.Transfer
import Canon.Bridge.Proofs.Slope.MirrorBranches
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.LinkPoly.MortonCromwell.MirrorDiagram
import Canon.Lemmas.Slope.QuasiPolynomialTail
import Canon.Slope.Cable.Statements

/-!
# The slope conjectures under cabling

The degrees of the cable come from the cabling formula, and essential surfaces of the companion
are continued into the exterior of the cable.  The surfaces of the mirror image of a knot are the
reflections of those that realise the lowest degrees of the knot.
-/

open scoped Manifold
open Filter StatementNotions LinkPoly

namespace Slope

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- With slope and linear term from one colour, the strong slope conjecture asks for a surface on
every branch of the highest degree. -/
theorem satisfiesStrongSlopeConjectureMod_zero_iff :
    SatisfiesStrongSlopeConjectureMod 0 K ↔ Knot.HasMaxDegreeSurfaces K :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right' (forall_congr' fun n =>
      ⟨fun ⟨_, hm, h⟩ => Nat.modEq_zero_iff.1 hm ▸ h, fun h => ⟨n, Nat.ModEq.refl n, h⟩⟩)

/-- Inverting the variable turns the highest power of `q` into minus the lowest one. -/
theorem maxQDegree_toRatFunc_invert (f : LaurentPolynomial ℤ) :
    maxQDegree (toRatFunc (LaurentPolynomial.invert f)) = -minQDegree (toRatFunc f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [maxQDegree_zero, minQDegree_zero]
  · obtain ⟨a, b, h⟩ := StateSum.exists_extremes_of_ne_zero hf
    rw [(qDegree_toRatFunc (extremes_invert h)).2.1, (qDegree_toRatFunc h).2.2]
    push_cast
    ring

/-- If the mirror image has a surface on every branch of the highest degree, the surfaces of the
mirror image, reflected, realise every branch of the lowest degree of the knot. -/
theorem hasMinDegreeSurfaces_of_sphereMirror (h : Knot.HasMaxDegreeSurfaces K.sphereMirror) :
    Knot.HasMinDegreeSurfaces K := by
  have hn : ∀ P : QuadraticQuasiPolynomial, ∃ P' : QuadraticQuasiPolynomial,
      (∀ n, P'.a n = -P.a n ∧ P'.b n = -P.b n) ∧ ∀ n, P'.eval n = -P.eval n := fun P =>
    ⟨⟨Neg.neg ∘ P.a, Neg.neg ∘ P.b, Neg.neg ∘ P.c, P.exists_period.imp fun _ hp =>
      ⟨hp.1, hp.2.1.comp _, hp.2.2.1.comp _, hp.2.2.2.comp _⟩⟩, fun _ => ⟨rfl, rfl⟩, fun n => by
        simp only [QuadraticQuasiPolynomial.eval, Function.comp_apply]
        ring⟩
  intro D o hD
  obtain ⟨P, hP, hS⟩ := h _ _ (MortonCromwell.isDiagramOfSphere_mirror hD)
  obtain ⟨Q, hPQ, hQ⟩ := hn P
  refine ⟨Q, hP.mono fun n h => ?_, fun n => ?_⟩
  · dsimp only at h ⊢
    rw [hQ, ← h, show coloredJones D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ n =
      LaurentPolynomial.invert (coloredJones D o n) from coloredJonesSum_unit_T_mirror D o _ rfl n,
      maxQDegree_toRatFunc_invert, neg_neg]
  · have hr := (hS n).reflected
    rw [MortonCromwell.sphereMirror_sphereMirror_eq] at hr
    rw [(hPQ n).1, (hPQ n).2]
    simpa using hr

/-- The slope conjecture and the strong slope conjecture pass from a knot to its cables when
`p / q` is no Jones slope of the knot; the upper slopes of the cable need only that it is no upper
one.

Route: that of Theorems 2.2 and 3.4, Proposition 3.2 and Corollary 5.3 of Kalfagianni and Tran:
the cabling formula (`Knot.IsCable.exists_cableSum`) gives the branches of both extreme degrees of
the cable (`Knot.IsCable.exists_maxQDegree`, `Knot.IsCable.exists_minQDegree`), the new branch is
the cabling annulus of their Lemma 2.3 (`Knot.IsCable.hasJonesSurface_annulus`), and the others
carry surfaces continued from the companion (`Knot.IsCable.hasJonesSurface_of_ne`). Departures:
the degree of the cabling sum is found by adding its terms from the inside outwards
(`Canon.CableDegree.exists_branch`), not by comparing all of them with one largest term, so the
signs of the linear terms are not used. The surface of Theorem 2.2, whose part in the cable space
they find by homology and measure with Gordon and Litherland's classification of the surfaces
there, is explicit: parallel copies of a straightened two-sided surface of the companion joined to
levels of an angle function of the cable space, shown injective on fundamental groups and boundary
injective by cutting along the companion torus (`Canon.CableSurface.exists_cableSurface`); a
one-sided surface is first replaced by the boundary of its neighbourhood, with twice the Euler
characteristic and twice the circles. When the companion is trivial the cable is an iterated torus
knot and all its branches are realised directly (`Knot.IsCable.slopeConjectures_of_trivial`). The
lowest degree is treated in the knot itself and carried to the mirror image by a reflection
(`Knot.HasJonesSurface.reflected`). -/
theorem slope_conjectures_cable_proved
    (K C : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (p q : ℤ)
    (_hpq : IsCoprime p q) (hq : 1 < |q|) (hC : Knot.IsCable p q K C)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K)
    (E : Diagram.PD) (u : E.Orientation) (hE : E.IsDiagramOfSphere u C)
    (P Q : QuadraticQuasiPolynomial)
    (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n)
    (hQ : ∀ᶠ n : ℕ in atTop,
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = Q.eval n)
    (hP2 : P.period ≤ 2) (hQ2 : Q.period ≤ 2) :
    jonesSlopes D o = Set.range (fun n : ℕ => ((4 * P.a n : ℚ) : ℝ)) ∧
    lowerJonesSlopes D o = Set.range (fun n : ℕ => ((4 * Q.a n : ℚ) : ℝ)) ∧
    ((∀ᶠ n : ℕ in atTop, P.b n ≤ 0) → (∀ᶠ n : ℕ in atTop, 0 ≤ Q.b n) →
      (∀ n : ℕ, (p : ℚ) / q ≠ 4 * P.a n) →
      (jonesSlopes E u ⊆
        (fun s : ℝ => (q : ℝ) ^ 2 * s) '' jonesSlopes D o ∪ {(p : ℝ) * q}) ∧
      ((∀ n : ℕ, (p : ℚ) / q ≠ 4 * Q.a n) →
        (lowerJonesSlopes E u ⊆
          (fun s : ℝ => (q : ℝ) ^ 2 * s) '' lowerJonesSlopes D o ∪ {(p : ℝ) * q}) ∧
        (Knot.SatisfiesSlopeConjecture K → Knot.SatisfiesSlopeConjecture C) ∧
        (SatisfiesStrongSlopeConjectureMod 0 K →
          SatisfiesStrongSlopeConjectureMod 0 K.sphereMirror →
          Knot.SatisfiesStrongSlopeConjecture C ∧
          SatisfiesStrongSlopeConjectureMod 0 C ∧
          SatisfiesStrongSlopeConjectureMod 0 C.sphereMirror ∧
          ∃ P' Q' : QuadraticQuasiPolynomial, P'.period ≤ 2 ∧ Q'.period ≤ 2 ∧
            (∀ᶠ n : ℕ in atTop,
              LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones E u n)) = P'.eval n) ∧
            ∀ᶠ n : ℕ in atTop,
              LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones E u n)) =
                Q'.eval n))) := by
  refine ⟨hD.jonesSlopes_eq_range hP, hD.lowerJonesSlopes_eq_range hQ, fun _ _ hp =>
    ⟨hC.jonesSlopes_subset hq hD hE hP hP2 hp, fun hp' => ?_⟩⟩
  refine ⟨hC.lowerJonesSlopes_subset hq hD hE hQ hQ2 hp',
    hC.satisfiesSlopeConjecture_of_transfer hq hD hP hQ hP2 hQ2 hp hp'
      fun hu r hr => hC.isBoundarySlope_of_ne hq hu hr,
    fun hK hK' => ?_⟩
  obtain ⟨hmax, hmin⟩ := hC.hasDegreeSurfaces_of_transfer hq hD hP hQ hP2 hQ2 hp hp'
    (fun hu r x hr => hC.hasJonesSurface_of_ne hq hu hr)
    (satisfiesStrongSlopeConjectureMod_zero_iff.1 hK)
    (hasMinDegreeSurfaces_of_sphereMirror (satisfiesStrongSlopeConjectureMod_zero_iff.1 hK'))
  obtain ⟨P', hP'2, hP', -⟩ := hC.exists_maxQDegree hq hD hE P hP2 hP hp
  obtain ⟨Q', hQ'2, hQ', -⟩ := hC.exists_minQDegree hq hD hE Q hQ2 hQ hp'
  refine ⟨fun D' o' hD' => ?_, satisfiesStrongSlopeConjectureMod_zero_iff.2 hmax,
    satisfiesStrongSlopeConjectureMod_zero_iff.2 hmin.hasMaxDegreeSurfaces_sphereMirror,
    P', Q', hP'2, hQ'2, hP', hQ'⟩
  obtain ⟨R, hR, hRS⟩ := hmax D' o' hD'
  exact ⟨R, hR, fun n => ⟨n, hRS n⟩⟩

end Slope
