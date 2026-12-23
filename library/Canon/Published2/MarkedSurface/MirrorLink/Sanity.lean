/-
Tests for the mirror image of a link in a marked surface.
-/
import Canon.Lemmas.Skein.HalfPlaneArcs
import Canon.Published2.MarkedSurface.MirrorLink
import Canon.Skein.MulticurveLink.Sanity
import Canon.Skein.ReidemeisterQuotient

/-!
# Tests for the mirror image of a link

If the first of two crossing arcs is on top, then the second is on top in the mirror image.
Reflecting twice gives the link back, and the mirror image of a superposition is the superposition
of the mirror images in the other order.
-/

namespace Published2.MarkedSurface.MirrorLinkSanity

open scoped Manifold ContDiff
open Skein Skein.MulticurveLink Skein.MulticurveLinkSanity

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- Property. The mirror image of the mirror image is the given link. -/
theorem mirrorLink_mirrorLink (X : MulticurveLink I M) : mirrorLink (mirrorLink X) = X :=
  rfl

/-- Property. The mirror image has the same curves. -/
theorem curves_mirrorLink (X : MulticurveLink I M) : (mirrorLink X).curves = X.curves :=
  rfl

/-- Property. Homotopic links have homotopic mirror images. -/
theorem homotopic_mirrorLink {X Y : MulticurveLink I M} (h : X.Homotopic Y) :
    (mirrorLink X).Homotopic (mirrorLink Y) := by
  obtain ⟨e, F, rev, hF, htr, hdata⟩ := h
  exact ⟨e, F, rev, hF, htr, fun x y t u h =>
    hdata y x u t fun s => ⟨(h s).2.1, (h s).1, (h s).2.2.symm⟩⟩

/-- Value. A simple multicurve whose ends are all simultaneous is its own mirror image. -/
theorem mirrorLink_ofSimple (X : Multiset (HomotopicMulticurves.MarkedCurve I S M))
    (hX : IsSimpleMulticurve X) : mirrorLink (ofSimple X hX) = ofSimple X hX := by
  simp only [mirrorLink, ofSimple, and_comm]

/-- Property. If `Z` is `X` drawn on top of `Y`, then the mirror image of `Z` is the mirror image of
`Y` drawn on top of that of `X`. -/
theorem isSuperposition_mirrorLink {X Y Z : MulticurveLink I M} (h : IsSuperposition X Y Z) :
    IsSuperposition (mirrorLink Y) (mirrorLink X) (mirrorLink Z) := by
  have key : ∀ (W : MulticurveLink I M) p v w, (mirrorLink W).Above p v w ↔ W.Above p w v :=
    fun W p v w => ⟨fun ⟨a, b, ha, hb, hab⟩ => ⟨b, a, hb, ha, hab⟩,
      fun ⟨a, b, ha, hb, hab⟩ => ⟨b, a, hb, ha, hab⟩⟩
  refine ⟨h.1.trans (add_comm _ _), fun p v w => ?_⟩
  rw [key, key, key, h.2 p w v]
  exact ⟨by rintro (h | h | ⟨h, h'⟩); exacts [.inr (.inl h), .inl h, .inr (.inr ⟨h', h⟩)],
    by rintro (h | h | ⟨h, h'⟩); exacts [.inr (.inl h), .inl h, .inr (.inr ⟨h', h⟩)]⟩

end General

section HalfPlane

attribute [local instance] HalfPlaneArcs.fact_finrank

/-- Value. Two arcs leave a marked point on the boundary of the half-plane. If one of them is above
the other there, then it is below in the mirror image. -/
theorem mirrorLink_halfPlane (b : Bool) :
    mirrorLink (HalfPlaneArcs.link (some b)) = HalfPlaneArcs.link (some !b) := by
  unfold mirrorLink HalfPlaneArcs.link
  congr 1
  funext x y
  refine propext (and_congr (exists_congr fun p => and_comm) ?_)
  have h := HalfPlaneArcs.arc_ne
  rcases CrossArcs.eq_or_eq_of_pair x.1 with e | e <;>
    rcases CrossArcs.eq_or_eq_of_pair y.1 with e' | e' <;> cases b <;> simp [e, e', h, h.symm]

end HalfPlane

section Cross

attribute [local instance] Complex.finrank_real_complex_fact

/-- Value. Two segments cross in the plane. If the horizontal one is on top in a link, then the
vertical one is on top in the mirror image. -/
theorem mirrorLink_crossLink :
    mirrorLink (crossLink 1 (Or.inl rfl) rfl true) = crossLink 1 (Or.inl rfl) rfl false := by
  unfold mirrorLink crossLink pairLink rankLink
  congr 1
  funext a b
  refine propext (and_congr (exists_congr fun p => and_comm) ?_)
  by_cases ha : a.1.1 = CrossArcs.crossArc 1 (Or.inl rfl) <;>
    by_cases hb : b.1.1 = CrossArcs.crossArc 1 (Or.inl rfl) <;> simp [ha, hb]

end Cross

end Published2.MarkedSurface.MirrorLinkSanity
