import Canon.Other.Proofs.Lemmas.KnotPolynomial.StateSum
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FramingHalfTurns
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnTransport
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Crossing
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.TrivialCircle

/-!
# The bracket of a link with crossingless shadow

A link in space whose shadow in the plane is embedded has an even number `h` of half turns and the
bracket `(-A² - A⁻²) ^ n (-A³) ^ (h / 2)`, where `n` is the number of its components: its vertical
version has no half turns and is drawn by `n` circles.
-/

noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff Real

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

variable {R : Type*} [CommRing R] (A : Rˣ) {L : FramedLink (𝓡 3) E3}

/-- The shadow velocity of a link in space is the derivative of its shadow. -/
lemma shadowVelocity_eq_deriv (L : FramedLink (𝓡 3) E3) (i : Fin L.numComponents) (t : ℝ) :
    L.shadowVelocity 𝓘(ℝ, ℝ × ℝ) planeProj i t = deriv ((toSpatial L).toLink.shadow i) t :=
  curveVelocity_eq_deriv (fun u => planeProj (L.curve i u)) t

/-- A vertically framed link makes no half turn. -/
lemma halfTurns_verticalLink (w : TurnForms (standardOrientation 3)) {L : Link}
    (h : ∀ i t, deriv (L.shadow i) t ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    halfTurns 𝓘(ℝ, ℝ × ℝ) w planeProj (verticalLink L h hc) = 0 := by
  have hzero : ∀ x : E3,
      differential (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj x (c • vertical : E3) = (0 : ℝ × ℝ) := fun x => by
    let P : E3 →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj x (c • vertical) = 0
    rw [mfderiv_eq_fderiv, show planeProj = ⇑P from rfl, P.fderiv]
    exact (show P (c • vertical) = 0 from Prod.ext (by simp [P, vertical]) (by simp [P, vertical]))
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [framingTurn, angleChange_of_const (z := (1 : Circle)) fun t _ => ?_]
  · simp
  · exact turnValue_eq_one isLineFibred_planeProj (a := 0)
      ((hzero _).trans (zero_smul ℝ _).symm)

/-- A link with crossingless shadow has a generic projection, drawn by circles. -/
lemma circles_isProjectionOf {L : Link} (him : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (hinj : ∀ i j s t, L.shadow i s = L.shadow j t → L.curve i s = L.curve j t) :
    (LinkDiagram.circles L.numComponents).IsProjectionOf L := by
  have hnd : ∀ p, ¬ L.IsDoublePoint p := by
    rintro ⟨i, t⟩ ⟨⟨j, s⟩, -, hne, he⟩
    obtain ⟨h1, k, hk⟩ := L.eq_imp _ _ _ _ (hinj _ _ _ _ he)
    exact hne ⟨h1, k, hk⟩
  have heq : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → p = q := fun p q hp hq he =>
    L.eq_of_sameParam_of_mem hp hq (L.eq_imp _ _ _ _ (hinj _ _ _ _ he))
  refine ⟨⟨him, fun p q r hp hq _ he _ => .inl (heq p q hp hq he),
    fun p q hp hq hne he => absurd (heq p q hp hq he) hne⟩, fun x => x.1.elim0,
    fun x => x.1.elim0, fun p => ⟨fun ⟨x, _⟩ => x.1.elim0, fun h => absurd h.2 (hnd p)⟩,
    fun c => c.elim0, fun c => c.elim0, ?_⟩
  show L.numComponents = Nat.card {i : Fin L.numComponents // ∀ x : Fin 0 × Bool, _}
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i x => x.1.elim0), Nat.card_fin]

/-- **The bracket of a crossingless planar link.** A link with regular shadow without crossings has
an even number `h` of half turns, and its bracket is `(-A² - A⁻²) ^ n (-A³) ^ (h / 2)`. -/
theorem linkValue_of_shadowCrossings_eq_empty (w : TurnForms (standardOrientation 3))
    (h : L.IsRegularShadow 𝓘(ℝ, ℝ × ℝ) planeProj) (hc : L.shadowCrossings planeProj = ∅) :
    Even (halfTurns 𝓘(ℝ, ℝ × ℝ) w planeProj L) ∧
      linkValue A L = (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ L.numComponents *
        (((-(A ^ 3)) ^ (halfTurns 𝓘(ℝ, ℝ × ℝ) w planeProj L / 2) : Rˣ) : R) := by
  have him : ∀ i t, deriv ((toSpatial L).toLink.shadow i) t ≠ 0 := fun i t =>
    shadowVelocity_eq_deriv L i t ▸ h.immersed i t
  set V := verticalVersion him one_ne_zero
  obtain ⟨n, hn, hmk⟩ := exists_halfTurns_of_curve_eq (w := w) isLineFibred_planeProj R A V L
    (Equiv.refl _) (fun _ _ => rfl) (fun i t => (shadowVelocity_eq_deriv V i t).trans_ne (him i t))
    fun _ => BoundarylessManifold.isInteriorPoint' _
  rw [show halfTurns 𝓘(ℝ, ℝ × ℝ) w planeProj V = 0 from
    halfTurns_verticalLink w him one_ne_zero, zero_add] at hn
  refine ⟨⟨n, by rw [hn]; ring⟩, ?_⟩
  let f := SkeinModule.lift (o := standardOrientation 3) (A := A) (linkValue A)
    (fun _ _ hs => linkValue_eq_of_isotopyStep A hs)
    (fun _ _ _ ht => by simpa [smul_eq_mul] using linkValue_of_kauffmanTriple A ht)
    (fun _ _ ht => by simpa [smul_eq_mul] using linkValue_of_trivialCircle A ht)
  have hV : linkValue A L = (((-(A ^ 3)) ^ n : Rˣ) : R) * linkValue A V := by
    have := congrArg f hmk
    rwa [map_smul, SkeinModule.lift_mk, SkeinModule.lift_mk, smul_eq_mul] at this
  have hproj := circles_isProjectionOf (L := (toSpatial L).toLink) him fun i j s t he => by
    by_contra hne
    exact notMem_empty (planeProj (L.curve i s)) (hc ▸ ⟨L.curve i s,
      FramedLink.mem_image_iff.2 ⟨i, s, rfl⟩, L.curve j t,
      FramedLink.mem_image_iff.2 ⟨j, t, rfl⟩, hne, rfl, he.symm⟩)
  rw [hV, show V = verticalLink (toSpatial L).toLink him one_ne_zero from rfl, hn,
      Int.mul_ediv_cancel_left _ two_ne_zero,
    linkValue_verticalLink A hproj (UnorientedDiagram.isIso_refl _)]
  show _ * evalAt A (UnorientedDiagram.circles L.numComponents).kauffmanBracket = _
  rw [UnorientedDiagram.kauffmanBracket_circles, map_pow, circleValue, map_sub, map_neg, evalAt_T,
    evalAt_T, mul_comm]
  congr 2

end Canon.Skein.SpaceBracket

end
