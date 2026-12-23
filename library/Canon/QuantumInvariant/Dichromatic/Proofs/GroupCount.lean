/-
The dichromatic invariant of a finite group, from the group of a framed braid closure.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Presentation
import Canon.Bridge.Proofs.Kirby.Dotted.PresentationCount
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Dichromatic.InvariantValue
import Canon.QuantumInvariant.Dichromatic.Statements

/-!
# The invariant of a finite group from the group of a framed closure

Every closed connected oriented 4-manifold has a presentation by a link with dots, and every
framed link is the framed closure of a braid word; so the algebraic value of the invariant and
the count of homomorphisms on a presentation give the invariant, as soon as the groups of framed
closures are read on their words.

## Main results

* `Dichromatic.isInvariant_iff_card_hom_of_closureGroup`.
-/

open CategoryTheory MonoidalCategory TensorCat Metric
open scoped Manifold ContDiff

noncomputable section

namespace Dichromatic

/-- For a closed connected oriented 4-manifold the invariant of an inclusion of `Rep G` counts
the homomorphisms from the fundamental group, given that the group of every framed closure is
that of its word with meridians at the strands and parallels at the loops. -/
theorem isInvariant_iff_card_hom_of_closureGroup {G : Type} [Group G] [Finite G]
    (hgroup : ∀ {N m : ℕ} {w : List (Fin (N - 1) × Bool)}
      {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {e : Fin m → ReshetikhinTuraev.Component w}, Braid.IsFramedClosure w L e →
      ∀ T : Knot.Tube L.toLink,
        (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) →
        ∀ x : L.toLink.complement,
        ∃ θ : PresentedGroup (Set.range (Braid.artinRelator w)) ≃*
            FundamentalGroup L.toLink.complement x,
          (∀ i k, e i = ReshetikhinTuraev.Component.mk w k →
            L.toLink.IsMeridian i (θ (PresentedGroup.of k))⁻¹) ∧
          ∀ (i : Fin m) (γ : C(Circle, L.toLink.complement)),
            (∀ t : ℝ, (γ (Circle.exp t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (t, 1)) →
            ∀ k, e i = ReshetikhinTuraev.Component.mk w k →
            ∀ Ψ : FundamentalGroup L.toLink.complement x →* G,
              FundamentalGroup.KillsLoop Ψ γ ↔
                Ψ (θ (PresentedGroup.mk _ (loopWord w k))) = 1)
    (hC : IsTwist (Iso.refl (𝟭 (FDRep ℂ G))))
    {F : FDRep ℂ G ⥤ DrinfeldCenter (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ))}
    [F.Monoidal] (hF : IsUnitDegreeInclusion F)
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 4) M) (x : M) (z : ℂ) :
    letI : PivotalCategoryB (FDRep ℂ G) := twistPivotal (Iso.refl _) hC
    IsInvariant ℂ (doubleTwist ℂ G) F M o z ↔
      z = (Nat.card G : ℂ) *
        ((Nat.card (FundamentalGroup M x →* G) : ℂ) / (Nat.card G : ℂ)) := by
  let _ : PivotalCategoryB (FDRep ℂ G) := twistPivotal (Iso.refl _) hC
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), hF.isInvariant_iff]
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {m : ℕ}
      {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {e : Fin m → ReshetikhinTuraev.Component w} {d : Set (Fin m)},
      Braid.IsFramedClosure w L e → Kirby.IsDottedPresentation L d M o →
      Nat.card (FundamentalGroup M x →* G) = Nat.card {ψ : Fin n → G //
        (∀ k, FreeGroup.lift ψ (Braid.artinWordEquiv w (FreeGroup.of k)) = ψ k) ∧
          (∀ k, ReshetikhinTuraev.Component.mk w k ∈ e '' d ∨ ψ k = 1) ∧
            ∀ k, FreeGroup.lift ψ (loopWord w k) = 1} := fun hw hL =>
    hL.natCard_hom_eq ModelWithCorners.Boundaryless.boundary_eq_empty finrank_euclideanSpace_fin
      hw.bijective G (hgroup hw) x
  constructor
  · rintro ⟨n, w, m, L, e, d, hw, hL, rfl⟩
    rw [key hw hL]
  · rintro rfl
    obtain ⟨m, L, d, hL⟩ := Kirby.exists_isDottedPresentation o
    obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
    exact ⟨n, w, m, L, e, d, hw, hL, by rw [key hw hL]⟩

end Dichromatic
