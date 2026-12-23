/-
Tests of the combinatorial Kontsevich integral with framing zero.
-/
import Canon.ChordDiagram.ExpTheta.Sanity
import Canon.Kontsevich.Combinatorial.Integral.Sanity
import Canon.Lemmas.Kontsevich.Combinatorial.NormalizedFraming
import Canon.Published5.ZeroFramedIntegral

/-!
# Tests for `Canon.Published5.ZeroFramedIntegral`

A diagram whose components all have self-writhe `0` keeps its normalised integral, as do the empty
link, the round circle, the hump and the Hopf link.  For any diagram the normalised integral is got
back by `exp(w Θ / 2)` on each circle, `w` the self-writhe.  In degree one no component has an
isolated chord, and for a knot there is no term of degree one.  Modulo isolated chords nothing is
changed.

For an associator over a field of characteristic zero the deframing operator takes the normalised
integral to the zero-framed one.  Over the complex numbers this is the framed Kontsevich integral of
the link with all framings `0`.  So it depends on the link alone, not on the diagram, its framings
or the associator, and every framing of the unknot has the inverse of `Z_Φ(H)` for value.
-/

noncomputable section

namespace Published5.ZeroFramedIntegralSanity

open ChordDiagram Kontsevich StrandChord GradedCompletion
open ChordDiagram.ExpThetaSanity
  (coeff_expTheta expTheta_zero expTheta_add eq_theta_of_order_eq_one)
open ParenthesizedDiagram (humpValue)
open StandardForms.AssociatorIndependence (IsGroupLikeAssociator component_one_eq_zero)
open StrandChord.CompletedChordAlgebra (IsComulSquare)
open ParenthesizedDiagramSanity (circle kink hopf presents_circle)
open CombinatorialIntegralSanity (normalized_circle_hump integral_of_levels_eq_nil)
open scoped Manifold

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}

/-- The series `exp(αΘ)` as a series of chord diagrams. -/
def expSeries (α : R) : Space.Completed R 1 :=
  Space.Completed.equivGradedCompletion.symm (expTheta R α)

/-- The term of degree `d` of `exp(αΘ)` is `α ^ d Θ ^ d / d!`. -/
theorem expSeries_apply (α : R) (d : ℕ) :
    (expSeries α d : Space R 1) =
      algebraMap ℚ R ((d.factorial : ℚ)⁻¹) • α ^ d • Space.of R theta ^ d := by
  rw [← Space.Completed.component_equivGradedCompletion, expSeries, AlgEquiv.apply_symm_apply]
  exact coeff_expTheta R α d

theorem expSeries_zero : expSeries (0 : R) = 1 := by
  rw [expSeries, expTheta_zero, map_one]

theorem expSeries_add (α β : R) : expSeries (α + β) = expSeries α * expSeries β := by
  rw [expSeries, expTheta_add, map_mul]
  rfl

variable (D : ParenthesizedDiagram k) (Φ : CompletedChordAlgebra R (Fin 3))

/-- When the diagram has framing `0` already, nothing is changed. -/
theorem zeroFramedIntegral_of_selfWrithe (h : ∀ c, D.selfWrithe c = 0) :
    zeroFramedIntegral D Φ = D.normalizedCombinatorialIntegral Φ := by
  have h' : ∀ c, expSeries (algebraMap ℚ R (-(D.selfWrithe c : ℚ) / 2)) = 1 := fun c => by
    rw [h c, Int.cast_zero, neg_zero, zero_div, map_zero, expSeries_zero]
  change (List.finRange k).foldr (fun c x => Space.Completed.connectedSum c
    (expSeries (algebraMap ℚ R (-(D.selfWrithe c : ℚ) / 2))) x) _ = _
  simp only [h', Space.Completed.connectedSum_one, List.foldr_fixed]

/-- **The framing formula**: the normalised integral of a diagram is the zero-framed one with
`exp(w Θ / 2)` joined to each circle, `w` the self-writhe. -/
theorem normalized_eq_foldr : D.normalizedCombinatorialIntegral Φ =
    (List.finRange k).foldr (fun c x => Space.Completed.connectedSum c
      (expSeries (algebraMap ℚ R ((D.selfWrithe c : ℚ) / 2))) x) (zeroFramedIntegral D Φ) := by
  change _ = (List.finRange k).foldr _ ((List.finRange k).foldr (fun c x =>
    Space.Completed.connectedSum c (expSeries (algebraMap ℚ R (-(D.selfWrithe c : ℚ) / 2))) x)
      (D.normalizedCombinatorialIntegral Φ))
  rw [← Space.Completed.foldr_connectedSum_mul]
  have h : ∀ c, expSeries (algebraMap ℚ R ((D.selfWrithe c : ℚ) / 2)) *
      expSeries (algebraMap ℚ R (-(D.selfWrithe c : ℚ) / 2)) = 1 := fun c => by
    rw [← expSeries_add, ← map_add, ← add_div, add_neg_cancel, zero_div, map_zero, expSeries_zero]
  simp only [h, Space.Completed.connectedSum_one, List.foldr_fixed]

omit [Algebra ℚ R] in
/-- The one chord of `Θ` has both ends on the circle. -/
theorem onlyOn_theta : onlyOn R (0 : Fin 1) (fun _ => (1 : R)) (Space.of R theta) = 1 := by
  rw [theta, ← Space.ofWords_of_isCode R, onlyOn_ofWords R _ _ (by decide), onlyWords,
    if_pos fun d hd => absurd (Subsingleton.elim d 0) hd]

/-- The term of degree one of `exp(αΘ)` is `αΘ`. -/
theorem onlyOn_expSeries_one (α : R) :
    onlyOn R (0 : Fin 1) (fun _ => (1 : R)) (expSeries α 1 : Space R 1) = α := by
  rw [expSeries_apply, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul, pow_one,
    pow_one, map_smul, onlyOn_theta, smul_eq_mul, mul_one]

/-- **The zero-framed integral has no isolated chord in degree one**, on any component and for every
associator. -/
theorem onlyOn_zeroFramedIntegral_one
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (hΦ : IsComulSquare R Φ)
    (c : Fin k) :
    onlyOn R c (fun _ => (1 : R)) (zeroFramedIntegral D Φ 1 : Space R k) = 0 := by
  have key : ∀ (a : Fin k → R) (l : List (Fin k)), l.Nodup →
      let x := l.foldr (fun c x => Space.Completed.connectedSum c (expSeries (a c)) x)
        (D.normalizedCombinatorialIntegral Φ)
      (x 0 : Space R k) = Space.ofWords R (fun _ => []) ∧
        onlyOn R c (fun _ => (1 : R)) (x 1 : Space R k) = (if c ∈ l then a c else 0) +
          onlyOn R c (fun _ => (1 : R)) (D.normalizedCombinatorialIntegral Φ 1 : Space R k) := by
    intro a l hl
    induction l with
    | nil =>
      exact ⟨D.normalizedCombinatorialIntegral_apply_zero h0 h1 hΦ, by simp⟩
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
      obtain ⟨ih0, ih1⟩ := ih hl
      have ha : (expSeries (a i) 0 : Space R 1) = 1 := by
        rw [expSeries_apply, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
          one_smul, one_smul]
      refine ⟨Space.Completed.connectedSum_apply_zero_of_one ha ih0 i, ?_⟩
      refine (Space.Completed.onlyOn_connectedSum_one ha ih0 i c).trans ?_
      rw [ih1, onlyOn_expSeries_one, ← add_assoc]
      congr 1
      by_cases hc : i = c
      · subst hc
        simp [hi]
      · simp [hc, Ne.symm hc]
  refine (key (fun c => algebraMap ℚ R (-(D.selfWrithe c : ℚ) / 2)) _
    (List.nodup_finRange k)).2.trans ?_
  rw [if_pos (List.mem_finRange c), D.onlyOn_normalizedCombinatorialIntegral_one h0 h1 hΦ c,
    ← map_add, ← add_div, neg_add_cancel, zero_div, map_zero]

/-- **The zero-framed integral of a knot has no term of degree one**, while its normalised integral
has half the self-writhe times `Θ` there. -/
theorem zeroFramedIntegral_one_of_knot (D : ParenthesizedDiagram 1)
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (hΦ : IsComulSquare R Φ) :
    (zeroFramedIntegral D Φ 1 : Space R 1) = 0 ∧
      (D.normalizedCombinatorialIntegral Φ 1 : Space R 1) =
        algebraMap ℚ R ((D.selfWrithe 0 : ℚ) / 2) • Space.of R theta := by
  have h : ∀ y ∈ Space.degree R 1 1,
      y = onlyOn R (0 : Fin 1) (fun _ => (1 : R)) y • Space.of R theta := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨E, hE, rfl⟩
      rw [eq_theta_of_order_eq_one E hE, onlyOn_theta, one_smul]
    · rw [map_zero, zero_smul]
    · intro a b _ _ ha hb
      rw [map_add, add_smul, ← ha, ← hb]
    · intro r a _ ha
      rw [map_smul, smul_assoc, ← ha]
  constructor
  · rw [h _ (zeroFramedIntegral D Φ 1).2, onlyOn_zeroFramedIntegral_one D Φ h0 h1 hΦ 0, zero_smul]
  · rw [h _ (D.normalizedCombinatorialIntegral Φ 1).2,
      D.onlyOn_normalizedCombinatorialIntegral_one h0 h1 hΦ 0]

/-- Nothing is changed modulo isolated chords. -/
theorem toReduced_zeroFramedIntegral :
    Space.Completed.toReduced R k (zeroFramedIntegral D Φ) =
      Space.Completed.toReduced R k (D.normalizedCombinatorialIntegral Φ) := by
  have h : ∀ α : R, Space.Completed.toReduced R 1 (expSeries α) = 1 := fun α => by
    funext d
    apply Subtype.ext
    rw [Space.Completed.toReduced_apply, expSeries_apply, map_smul, map_smul, Completed.one_apply]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [if_pos rfl, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
        one_smul, one_smul, Space.toReduced_one]
    · rw [if_neg hd.ne', theta, Space.toReduced_theta_pow R hd.ne', smul_zero, smul_zero]
  change Space.Completed.toReduced R k ((List.finRange k).foldr
    (fun c x => Space.Completed.connectedSum c
      (expSeries (algebraMap ℚ R (-(D.selfWrithe c : ℚ) / 2))) x) _) = _
  rw [Space.Completed.toReduced_foldr_connectedSum]
  simp only [h, Completed.connectedSum_one, List.foldr_fixed]

/-- The empty link has the value `1`, the chord diagram without circles. -/
theorem zeroFramedIntegral_of_levels_eq_nil (D : ParenthesizedDiagram 0) (hD : D.levels = [])
    (d : ℕ) :
    (zeroFramedIntegral D Φ d : Space R 0) =
      if d = 0 then Space.of R (OnCircles.mk (fun _ => []) isCode_empty) else 0 := by
  rw [zeroFramedIntegral_of_selfWrithe D Φ fun c => c.elim0,
    (integral_of_levels_eq_nil D hD Φ).1]
  exact (integral_of_levels_eq_nil D hD Φ).2 d

/-- The round circle and the hump have framing `0`, and the value is the inverse of `Z_Φ(H)`. -/
theorem zeroFramedIntegral_circle_hump
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    zeroFramedIntegral circle Φ = Ring.inverse (humpValue Φ) ∧
      zeroFramedIntegral ParenthesizedDiagram.hump Φ = Ring.inverse (humpValue Φ) := by
  rw [zeroFramedIntegral_of_selfWrithe circle Φ (by decide),
    zeroFramedIntegral_of_selfWrithe ParenthesizedDiagram.hump Φ (by decide)]
  exact normalized_circle_hump Φ h0

/-- The components of the Hopf link do not cross themselves, and nothing is changed. -/
theorem zeroFramedIntegral_hopf (b : Bool) :
    zeroFramedIntegral (hopf b) Φ = (hopf b).normalizedCombinatorialIntegral Φ :=
  zeroFramedIntegral_of_selfWrithe (hopf b) Φ (by revert b; decide)

end General

section Associator

variable {K : Type*} [Field K] [CharZero K] {k : ℕ} (D : ParenthesizedDiagram k)
  {Φ : CompletedChordAlgebra K (Fin 3)}

/-- **The zero-framed integral is the deframed one**: the deframing operator, which replaces chords
with both ends on one circle by isolated chords in an alternating sum, gives the same series. -/
theorem zeroFramedIntegral_eq_deframe (hΦ : IsGroupLikeAssociator K Φ) (n : ℕ) :
    (zeroFramedIntegral D Φ n : Space K k) =
      deframe K k (D.normalizedCombinatorialIntegral Φ n : Space K k) := by
  have h0 := hΦ.toIsAssociator.component_zero
  have h1 := component_one_eq_zero hΦ.toIsAssociator
  have h2 := hΦ.groupLike.isComulSquare
  refine (deframe_apply_of_comul (D.normalizedCombinatorialIntegral Φ)
    (D.normalizedCombinatorialIntegral_apply_zero h0 h1 h2)
    (D.comul_normalizedCombinatorialIntegral h0 h1 h2) _
    (D.onlyOn_normalizedCombinatorialIntegral_one h0 h1 h2)
    (fun c => expSeries (algebraMap ℚ K (-(D.selfWrithe c : ℚ) / 2))) (fun c m => ?_) n).symm
  rw [expSeries_apply, ← neg_one_smul K (Space.of K (OnCircles.mk ![[0, 0]] (by decide))), smul_pow,
    smul_smul, smul_smul]
  congr 1
  rw [neg_div, map_neg, neg_pow, map_inv₀, map_natCast]
  ring

open scoped Manifold

/-- **The zero-framed integral is the integral of the link with all framings `0`**: over `ℂ`, for a
diagram of a framed link `L`, it is the framed Kontsevich integral of the link underlying `L`, taken
with framing `0` on every component. -/
theorem zeroFramedIntegral_eq_framedLinkIntegral {Φ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΦ : IsGroupLikeAssociator ℂ Φ) {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : D.Presents L) : zeroFramedIntegral D Φ = framedLinkIntegral ⟨L.toLink, 0⟩ := by
  have h := hD.normalized_eq_framedLinkIntegral hΦ.toIsAssociator
    (component_one_eq_zero hΦ.toIsAssociator) hΦ.groupLike.isComulSquare
  have e : ∀ c, expSeries (algebraMap ℚ ℂ (-(D.selfWrithe c : ℚ) / 2)) =
      framedIntegral.expTheta ((((0 : Fin k → ℤ) c - L.framing c : ℤ) : ℂ) / 2) := fun c => by
    funext d
    apply Subtype.ext
    rw [expSeries_apply, hD.1 c, smul_smul]
    change _ = (((((0 : ℤ) - D.selfWrithe c : ℤ) : ℂ) / 2) ^ d / (d.factorial : ℂ)) •
      Space.of ℂ theta ^ d
    congr 1
    rw [map_inv₀, map_natCast, map_div₀, map_neg, map_intCast, map_ofNat, zero_sub, Int.cast_neg]
    ring
  change (List.finRange k).foldr (fun c x => Space.Completed.connectedSum c
    (expSeries (algebraMap ℚ ℂ (-(D.selfWrithe c : ℚ) / 2))) x) _ = _
  rw [h]
  simp only [e]
  exact SkeinStructure.LoopExpansion.framedLinkIntegral_reframe L.toLink L.framing 0

/-- **The zero-framed integral depends on the link alone**: diagrams of isotopic links have the same
one, whatever their framings are and whatever associators it is computed from. -/
theorem zeroFramedIntegral_isotopic {Φ Φ' : CompletedChordAlgebra ℂ (Fin 3)}
    (hΦ : IsGroupLikeAssociator ℂ Φ) (hΦ' : IsGroupLikeAssociator ℂ Φ')
    {D D' : ParenthesizedDiagram k} {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : D.Presents L) (hD' : D'.Presents L') (h : L.toLink.IsotopicB L'.toLink) :
    zeroFramedIntegral D Φ = zeroFramedIntegral D' Φ' := by
  rw [zeroFramedIntegral_eq_framedLinkIntegral D hΦ hD,
    zeroFramedIntegral_eq_framedLinkIntegral D' hΦ' hD']
  have h1 := (framedLinkIntegral.morsePosition ⟨L.toLink, 0⟩).2
  have h2 := (framedLinkIntegral.morsePosition ⟨L'.toLink, 0⟩).2
  exact finalFramedIntegral_eq_of_isotopic_of_isMorse h1.2 h2.2 (h1.1.symm.trans (h.trans h2.1)) 0

/-- **Every framing of the unknot gives the same value**, the inverse of `Z_Φ(H)`. -/
theorem zeroFramedIntegral_unknot {Φ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΦ : IsGroupLikeAssociator ℂ Φ) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, circle.Presents ⟨L, 0⟩ ∧
      ∀ n : ℤ, (∃ D : ParenthesizedDiagram 1, D.Presents ⟨L, fun _ => n⟩) ∧
        ∀ D : ParenthesizedDiagram 1, D.Presents ⟨L, fun _ => n⟩ →
          zeroFramedIntegral D Φ = Ring.inverse (humpValue Φ) := by
  obtain ⟨L, hL, -⟩ := presents_circle
  refine ⟨L, hL, fun n => ⟨ParenthesizedDiagram.exists_presents _, fun D hD => ?_⟩⟩
  rw [zeroFramedIntegral_isotopic hΦ hΦ hD hL (Knot.Link.IsotopicB.refl L)]
  exact (zeroFramedIntegral_circle_hump Φ hΦ.toIsAssociator.component_zero).1

end Associator

end Published5.ZeroFramedIntegralSanity

end
