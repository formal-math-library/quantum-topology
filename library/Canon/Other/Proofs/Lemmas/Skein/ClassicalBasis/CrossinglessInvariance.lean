import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyCrossingless
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.GraphShear
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning

/-!
# The value of a diagram without crossings is an isotopy invariant

Discs with marked points inside are carried along by the homeomorphism of a graph move. Along a
family of diagrams without crossings the single curves are isotopic, so when isotopic single
curves bound the same discs, the factors of the curves and their subfamily of non-trivial ones
are those of the start, and the value of a diagram without crossings is invariant under isotopy.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface}

/-- A graph move carries discs bounded by the points of a diagram to such discs, with as many
marked points inside. -/
theorem IsGraphMove.exists_disc {A B B' : CurveDiagram S} (h : A.IsGraphMove B B') {k : ℕ}
    (hd : ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = B.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k) :
    ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = B'.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k := by
  obtain ⟨φ, hfix, himg⟩ := h.exists_homeomorph
  obtain ⟨f, hf, hcirc, hk⟩ := hd
  have hmarked : φ '' (S.marked : Set S.carrier) = S.marked :=
    (image_congr fun x hx => hfix x hx).trans (image_id' _)
  refine ⟨φ ∘ f, φ.isEmbedding.comp hf, by rw [image_comp, hcirc, himg], ?_⟩
  rw [image_comp, ← hmarked, ← image_inter φ.injective, ncard_image_of_injective _ φ.injective, hk]

/-- The points of the diagram without its trivial loops. -/
lemma image_withoutTrivialLoops (D : CurveDiagram S) :
    D.withoutTrivialLoops.image = ⋃ i ∈ {i | ¬D.IsTrivialLoop i}, D.component i := by
  classical
  have hr : range ⇑((Finset.univ.filter fun i => ¬D.IsTrivialLoop i).orderEmbOfFin rfl) =
      {i | ¬D.IsTrivialLoop i} := by rw [Finset.range_orderEmbOfFin]; ext; simp
  rw [← hr, biUnion_range]
  rfl

variable (hinv : ∀ {B B' : CurveDiagram S}, B.IsCrossingless → B'.IsCrossingless →
  B.IsIsotopic B' → ∀ k : ℕ, (∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = B.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k) →
    ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = B'.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k)
include hinv

/-- One step of an isotopy keeps the value of a diagram without crossings. -/
lemma IsotopyStep.crossinglessValue_eq {D D' : CurveDiagram S} (h : IsotopyStep D D')
    (hD : D.IsCrossingless) : D'.IsCrossingless ∧ D.crossinglessValue = D'.crossinglessValue := by
  classical
  obtain ⟨Φ, hΦ, himg⟩ := h
  let E : CurveDiagram S := ⟨D.numCurves, D.isArc, fun i => Φ i 1, hΦ.2.1 1⟩
  have hE : E.IsCrossingless := (hΦ.isCrossingless_iff 1).2 hD
  have hEimg : E.image = D'.image := himg
  refine ⟨(isCrossingless_iff_of_image_eq hEimg).1 hE, ?_⟩
  rw [← hE.crossinglessValue_eq hEimg]
  have hiso : ∀ i, (D.single i).IsIsotopic (E.single i) := fun i =>
    .rel _ _ ⟨fun _ => Φ i, ⟨fun _ => hΦ.1 i,
      fun s => (CurveDiagram.single ⟨D.numCurves, D.isArc, fun i => Φ i s,
          hΦ.2.1 s⟩ i).isTransverse,
      fun _ => hΦ.2.2 i⟩, rfl⟩
  have hsingle : ∀ {G : CurveDiagram S}, G.IsCrossingless → ∀ i, (G.single i).IsCrossingless :=
    fun hG i _ _ s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) _ _, (hG i i s hs t ht e).2⟩
  have hdisc : ∀ i k, E.BoundsDisc i k ↔ D.BoundsDisc i k := fun i k => by
    rw [BoundsDisc, BoundsDisc, ← image_single, ← image_single]
    exact ⟨hinv (hsingle hE i) (hsingle hD i) ((hiso i).symm _ _) k,
      hinv (hsingle hD i) (hsingle hE i) (hiso i) k⟩
  have htriv : ∀ i, E.IsTrivialLoop i ↔ D.IsTrivialLoop i := fun i => by
    rw [IsTrivialLoop, IsTrivialLoop, hdisc, hdisc]
  have hfac : ∏ i, D.curveFactor i = ∏ i, E.curveFactor i :=
    Finset.prod_congr rfl fun i _ => by simp only [curveFactor, hdisc]; rfl
  rw [crossinglessValue, crossinglessValue, hfac]
  congr 1
  let e := ⇑((Finset.univ.filter fun i => ¬D.IsTrivialLoop i).orderEmbOfFin rfl)
  refine Quot.sound (.rel _ _ ⟨fun m => Φ (e m),
    ⟨fun m => hΦ.1 (e m), fun s => (CurveDiagram.select ⟨D.numCurves, D.isArc, fun i => Φ i s,
      hΦ.2.1 s⟩ e (RelEmbedding.injective _)).isTransverse, fun m => hΦ.2.2 (e m)⟩, ?_⟩)
  have hr : range e = {i | ¬E.IsTrivialLoop i} := by
    rw [Finset.range_orderEmbOfFin]
    ext i
    simp [htriv]
    rfl
  rw [image_withoutTrivialLoops, ← hr, biUnion_range]
  rfl

/-- **The value of a diagram without crossings is an isotopy invariant**, when isotopic diagrams
without crossings bound the same discs. -/
theorem IsIsotopic.crossinglessValue_eq_of {D D' : CurveDiagram S} (h : D.IsIsotopic D')
    (hD : D.IsCrossingless) : D'.IsCrossingless ∧ D.crossinglessValue = D'.crossinglessValue := by
  suffices key : (D.IsCrossingless ↔ D'.IsCrossingless) ∧
      (D.IsCrossingless → D.crossinglessValue = D'.crossinglessValue) from
    ⟨key.1.1 hD, key.2 hD⟩
  clear hD
  induction h with
  | rel a b hab =>
    refine ⟨⟨fun ha => (hab.crossinglessValue_eq hinv ha).1, fun hb => ?_⟩,
      fun ha => (hab.crossinglessValue_eq hinv ha).2⟩
    obtain ⟨Φ, hΦ, himg⟩ := hab
    exact (hΦ.isCrossingless_iff 1).1 ((isCrossingless_iff_of_image_eq
      (D := ⟨a.numCurves, a.isArc, fun i => Φ i 1, hΦ.2.1 1⟩) himg).2 hb)
  | refl a => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.2 hb)).symm⟩
  | trans a b c _ _ ihab ihbc =>
    exact ⟨ihab.1.trans ihbc.1, fun ha => (ihab.2 ha).trans (ihbc.2 (ihab.1.1 ha))⟩

end Canon.MarkedSurface.CurveDiagram

end
