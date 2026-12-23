import Canon.Published2.KontsevichIntegral.Reframing
import Canon.ChordDiagram.ExpTheta.Sanity
import Canon.Kontsevich.Combinatorial.Diagram.Sanity
import Canon.Lemmas.Kontsevich.Combinatorial.Comparison
import Canon.Lemmas.Links2.KontsevichIntegral.FramingChord
import Canon.Lemmas.SkeinStructure.LoopExpansion.Framing
import Canon.Lemmas.StatementNotions.Kontsevich.AnyAssociator

/-!
# Tests for the change of framings of the Kontsevich integral

* The change by zero does nothing, two changes add up, a single framing is raised by `exp (Θ / 2)`,
  and the diagrams modulo isolated chords do not see the framings.
* In degree one the chord that joins a circle to itself gets half the change of the framing.
* The framed Kontsevich integral of a link is changed to that of the same link with other framings.
* The integral at framing zero is the framed Kontsevich integral of the link with all framings zero,
  for every diagram of the link and every associator.
* Without self-crossings it is the normalised integral, as for the Hopf link.  In degree one it has
  no chord that joins a component to itself; so for the unknot with one crossing it is another
  series than the normalised integral.
-/

namespace Published2.KontsevichIntegral.ReframingSanity

open scoped Manifold
open ChordDiagram (Space expTheta onlyOn)
open ChordDiagram.ExpThetaSanity (expTheta_zero expTheta_add)
open Kontsevich (ParenthesizedDiagram framedLinkIntegral framedIntegral)
open Kontsevich.ParenthesizedDiagramSanity (kink hopf selfWrithe_kink selfWrithe_hopf)
open StrandChord (CompletedChordAlgebra ChordAlgebra IsAssociator)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}

/-! ### The change of framings -/

/-- The change of framings by zero does nothing. -/
theorem reframe_zero (x : Space.Completed R k) : reframe 0 x = x := by
  unfold reframe
  induction List.finRange k with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldr_cons, ih, Pi.zero_apply, Int.cast_zero, zero_div, map_zero, expTheta_zero,
      map_one, Space.Completed.connectedSum_one]

/-- Two changes of framings add up. -/
theorem reframe_reframe (m n : Fin k → ℤ) (x : Space.Completed R k) :
    reframe m (reframe n x) = reframe (m + n) x := by
  unfold reframe
  rw [← Space.Completed.foldr_connectedSum_mul]
  simp only [← map_mul, ← expTheta_add, ← map_add, ← add_div, Pi.add_apply, Int.cast_add]

/-- **Raising the framing of one component by one** multiplies by `exp (Θ / 2)` along its circle. -/
theorem reframe_single (c : Fin k) (x : Space.Completed R k) :
    reframe (Pi.single c 1) x =
      Space.Completed.connectedSum c (thetaExp (algebraMap ℚ R (1 / 2))) x := by
  unfold reframe
  rw [← Space.Completed.foldr_connectedSum_ite]
  congr 1
  funext j
  split_ifs with h
  · rw [h, Pi.single_eq_same, Int.cast_one]
  · rw [Pi.single_eq_of_ne h, Int.cast_zero, zero_div, map_zero, expTheta_zero, map_one]

/-- **Modulo diagrams with an isolated chord the framings do not matter.** -/
theorem toReduced_reframe (n : Fin k → ℤ) (x : Space.Completed R k) :
    Space.Completed.toReduced R k (reframe n x) = Space.Completed.toReduced R k x := by
  have h (a : R) : Space.Completed.toReduced R 1 (thetaExp a) = 1 := by
    funext d
    apply Subtype.ext
    rw [Space.Completed.toReduced_apply, thetaExp_apply, ChordDiagram.Completed.one_apply, map_smul]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [if_pos rfl, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul,
        Space.toReduced_one]
    · rw [if_neg hd.ne', smul_pow, map_smul]
      exact (congrArg _ (congrArg _ (Space.toReduced_theta_pow R hd.ne'))).trans
        (by rw [smul_zero, smul_zero])
  unfold reframe
  rw [Space.Completed.toReduced_foldr_connectedSum]
  simp only [h, ChordDiagram.Completed.connectedSum_one]
  induction List.finRange k with
  | nil => rfl
  | cons c l ih => exact ih

/-- **The term of degree one**: the coefficient of the chord that joins a circle to itself grows by
half the change of the framing. -/
theorem onlyOn_reframe_one (n : Fin k → ℤ) {x : Space.Completed R k}
    (hx : (x 0 : Space R k) = Space.ofWords R fun _ => []) (c : Fin k) :
    onlyOn R c (fun _ => (1 : R)) (reframe n x 1 : Space R k) =
      algebraMap ℚ R (n c / 2) + onlyOn R c (fun _ => (1 : R)) (x 1 : Space R k) :=
  onlyOn_foldr_thetaExp_one (fun c => algebraMap ℚ R (n c / 2)) hx c

/-- **The framed Kontsevich integral of a link at other framings.** -/
theorem reframe_framedLinkIntegral (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (n : Fin k → ℤ) :
    reframe n (framedLinkIntegral L) = framedLinkIntegral ⟨L.toLink, L.framing + n⟩ := by
  have h (q : ℚ) : thetaExp (algebraMap ℚ ℂ q) = framedIntegral.expTheta q := by
    funext d
    refine Subtype.ext ((thetaExp_apply _ d).trans ?_)
    rw [smul_pow, smul_smul, eq_ratCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
      ← div_eq_inv_mul]
    rfl
  rw [← SkeinStructure.LoopExpansion.framedLinkIntegral_reframe L.toLink L.framing (L.framing + n)]
  simp only [reframe, h, Pi.add_apply, add_sub_cancel_left, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_ofNat]

/-! ### The integral at framing zero -/

/-- **The integral at framing zero is that of the link with all framings zero**, for every diagram
of the link and every associator. -/
theorem zeroFramedIntegral_eq_framedLinkIntegral {D : ParenthesizedDiagram k}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {Φ : CompletedChordAlgebra ℂ (Fin 3)} (hΦ : IsAssociator ℂ Φ) (hD : D.Presents L) :
    zeroFramedIntegral D Φ = framedLinkIntegral ⟨L.toLink, 0⟩ := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra ℂ
  have hΨ := StrandChord.isAssociator_evalChords hφ
  rw [zeroFramedIntegral, StatementNotions.CombinatorialKontsevich.normalizedCombinatorialIntegral_eq
      hΦ hΨ, hD.normalized_eq_framedLinkIntegral hΨ hΨ.component_one_eq_zero
      (CompletedChordAlgebra.isComulSquare_evalChords ℂ 1 hφ.groupLike), reframe_framedLinkIntegral]
  congr 2
  funext c
  rw [Pi.add_apply, hD.1 c, add_neg_cancel, Pi.zero_apply]

/-- Without crossings of a component with itself nothing changes, as for the Hopf link. -/
theorem zeroFramedIntegral_of_selfWrithe_eq_zero (Φ : CompletedChordAlgebra R (Fin 3)) :
    (∀ D : ParenthesizedDiagram k, (∀ c, D.selfWrithe c = 0) →
      zeroFramedIntegral D Φ = D.normalizedCombinatorialIntegral Φ) ∧
    zeroFramedIntegral (hopf true) Φ = (hopf true).normalizedCombinatorialIntegral Φ := by
  have h {m : ℕ} (D : ParenthesizedDiagram m) (hD : ∀ c, D.selfWrithe c = 0) :
      zeroFramedIntegral D Φ = D.normalizedCombinatorialIntegral Φ := by
    unfold zeroFramedIntegral
    simp only [hD, neg_zero]
    exact reframe_zero _
  exact ⟨h, h _ (Fin.forall_fin_two.2 ⟨selfWrithe_hopf.1, selfWrithe_hopf.2.1⟩)⟩

/-- **At framing zero no chord of degree one joins a component to itself.** -/
theorem onlyOn_zeroFramedIntegral_one (D : ParenthesizedDiagram k)
    {Φ : CompletedChordAlgebra R (Fin 3)}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0)
    (hΦ : CompletedChordAlgebra.IsComulSquare R Φ) (c : Fin k) :
    onlyOn R c (fun _ => (1 : R)) (zeroFramedIntegral D Φ 1 : Space R k) = 0 := by
  rw [zeroFramedIntegral, onlyOn_reframe_one _ (D.normalizedCombinatorialIntegral_apply_zero h0 h1
    hΦ), D.onlyOn_normalizedCombinatorialIntegral_one h0 h1 hΦ, ← map_add, Int.cast_neg, neg_div,
    neg_add_cancel, map_zero]

/-- **The unknot with one crossing**: its normalised integral has half an isolated chord, with the
sign of the crossing, so it is another series than the integral at framing zero. -/
theorem zeroFramedIntegral_kink_ne [Nontrivial R] {Φ : CompletedChordAlgebra R (Fin 3)} (b : Bool)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0)
    (hΦ : CompletedChordAlgebra.IsComulSquare R Φ) :
    onlyOn R 0 (fun _ => (1 : R)) ((kink b).normalizedCombinatorialIntegral Φ 1 : Space R 1) =
        algebraMap ℚ R (if b then -1 / 2 else 1 / 2) ∧
      zeroFramedIntegral (kink b) Φ ≠ (kink b).normalizedCombinatorialIntegral Φ := by
  have h : onlyOn R 0 (fun _ => (1 : R)) ((kink b).normalizedCombinatorialIntegral Φ 1 :
      Space R 1) = algebraMap ℚ R (if b then -1 / 2 else 1 / 2) := by
    rw [(kink b).onlyOn_normalizedCombinatorialIntegral_one h0 h1 hΦ 0]
    cases b
    · rw [selfWrithe_kink.2]; norm_num
    · rw [selfWrithe_kink.1]; norm_num
  refine ⟨h, fun H => ?_⟩
  have h2 := onlyOn_zeroFramedIntegral_one (kink b) h0 h1 hΦ 0
  rw [H, h, map_eq_zero_iff _ (algebraMap ℚ R).injective] at h2
  revert h2
  cases b <;> norm_num

end Published2.KontsevichIntegral.ReframingSanity
