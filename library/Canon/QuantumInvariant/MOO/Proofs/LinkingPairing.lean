/-
The normalised Gauss sum is determined by the linking pairing: proof.
-/
import Canon.Bridge.Proofs.Kirby.LinkingPresentation
import Canon.Bridge.Proofs.Manifold.LinkingPairingClosed
import Canon.Kirby.Proofs.Kirby
import Canon.Kirby.Proofs.LickorishWallace
import Canon.Lemmas.AbelianInvariant.KirbyInvariance
import Canon.Bridge.Proofs.GaussSum.PresentedPairing
import Canon.QuantumInvariant.MOO.Statements

/-!
# The Gauss sum invariant and the linking pairing: proof

The normalised Gauss sum of the linking matrix of a framed link, at a primitive `N`-th root of unity
with `N ≢ 2` modulo `4`, depends only on the first homology group of the surgered manifold with the
linking pairing on its torsion.
-/

open scoped Manifold ContDiff Matrix
open Metric CategoryTheory MonoidalCategory AlgebraicTopology

noncomputable section

namespace MurakamiOhtsukiOkada

/-- A closed connected oriented 3-manifold is the result of surgery on a framed link of the
sphere. -/
theorem exists_isSurgery_closedOriented (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      Kirby.IsSurgery L M.carrier M.orientation := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  obtain ⟨F, N, ⟨F', -, hF'⟩, hMN⟩ := Canon.lickorish_wallace_proved M.toOther
  obtain ⟨g, hg⟩ := hMN.symm
  have : ConnectedSpace N.carrier := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ g hg
  exact ⟨_, _, (Kirby.isSurgery_of_isIntegralSurgery hF' (Equiv.refl _)).of_diffeomorphic
    ⟨Φ, (Manifold.Orientation.preserves_toOther_iff _ _ Φ).1 hΦ⟩⟩

/-- Framed links whose surgeries are orientation-preservingly homeomorphic closed manifolds are
Kirby equivalent. -/
theorem equivalent_of_homeomorphPreserves {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M M' : BordismB.ClosedOrientedManifold 3}
    (hM : Kirby.IsSurgery L M.carrier M.orientation)
    (hM' : Kirby.IsSurgery L' M'.carrier M'.orientation) {h : M.carrier ≃ₜ M'.carrier}
    (hh : M.orientation.HomeomorphPreserves M'.orientation h) : Kirby.Equivalent L L' := by
  obtain ⟨F, a, hF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨G, b, hG⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L'
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  obtain ⟨N', hN'⟩ := G.exists_isSurgeryPresentation
  have hMN := hM.areOrientedHomeomorphic_of_isSurgeryPresentation hN hF
  have hMN' := hM'.areOrientedHomeomorphic_of_isSurgeryPresentation hN' hG
  have h1 := hMN.symm.trans (Canon.AreOrientedHomeomorphic.trans
    ⟨h, (M.orientation.homeomorphPreserves_toOther_iff _ h).2 hh⟩ hMN')
  exact (Kirby.eqvGen_iff_of_bridge (Q := @Kirby.IsMove)
    (fun _ _ hmv hF hG => hmv.isKirbyEquivalent hF hG) (fun a b hmv => hmv.eqvGen_isMove a b)
    (x := ⟨m, L⟩) (y := ⟨n, L'⟩) (Kirby.isotopicB_numbering hF (Equiv.refl _))
    (Kirby.isotopicB_numbering hG (Equiv.refl _))).2
    ((hN.areOrientedHomeomorphic_iff_isKirbyEquivalent hN').1 h1)

/-- The normalised Gauss sum is determined by the first homology group and the linking pairing.

Route: the linking matrix presents the first homology and gives the linking pairing of the
surgered manifold (`Kirby.IsSurgery.exists_linkingPresentation_closedOriented`).  Symmetric
matrices that present isomorphic groups with isometric pairings on torsion have equal normalised
Gauss sums (`MurakamiOhtsukiOkada.normalisedGaussSum_eq_of_presentedPairing`): their nonsingular
parts become congruent after adding unimodular blocks
(`Matrix.exists_unimodular_congruent_of_dualPairing`), which do not change the sum
(`Matrix.normalisedGaussSum_eq_of_stablyCongruent`).  Every closed oriented 3-manifold has a
symmetric nondegenerate linking pairing (`Manifold3.exists_isLinkingPairing_of_compactSpace`).
Surgeries that are homeomorphic with their orientations come from Kirby equivalent links
(`MurakamiOhtsukiOkada.equivalent_of_homeomorphPreserves`), whose sums are equal
(`Kirby.Equivalent.normalisedGaussSum_eq`). -/
theorem normalisedGaussSum_determined_by_linkingPairing_proved (N : ℕ) [NeZero N] (_hN : 2 ≤ N)
    (hN' : N % 4 ≠ 2) (d : ℕ) (hd : d.Coprime N) :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d / N))
    let Z := fun {m : ℕ} (L : Knot.IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) =>
      normalisedGaussSum N q (L.toLink.linkingMatrix L.framing)
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), A.IsSymm → ∀ x y : Fin m → ℤ,
      (∀ i, (x i : ZMod N) = y i) →
        q ^ dotProduct x (A.mulVec x) = q ^ dotProduct y (A.mulVec y)) ∧
    gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    (∀ L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0, Z L = 1) ∧
    (∀ M : BordismB.ClosedOrientedManifold 3,
      ∃ l, Manifold3.IsLinkingPairing M.orientation l ∧ (∀ a b, l a b = l b a) ∧
        ∀ a, (∀ b, l a b = 0) → a = 0) ∧
    ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (M M' : BordismB.ClosedOrientedManifold 3),
      Kirby.IsSurgery L M.carrier M.orientation → Kirby.IsSurgery L' M'.carrier M'.orientation →
        (∀ (φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) ≃+
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'.carrier)))
            (l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) →+
              AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) →+
              AddCircle (1 : ℚ))
            (l' : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'.carrier)) →+
              AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'.carrier)) →+
              AddCircle (1 : ℚ)),
          Manifold3.IsLinkingPairing M.orientation l →
          Manifold3.IsLinkingPairing M'.orientation l' →
          (∀ (a b : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)))
              (a' b' : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'.carrier))),
            φ a = a' → φ b = b' → l' a' b' = l a b) →
          Z L = Z L') ∧
        ((∃ h : M.carrier ≃ₜ M'.carrier,
          M.orientation.HomeomorphPreserves M'.orientation h) → Z L = Z L') := by
  intro q Z
  have hq : IsPrimitiveRoot q N := Complex.isPrimitiveRoot_exp_of_coprime d N (NeZero.ne N) hd
  obtain ⟨hq₂, hqN⟩ := pow_eq_one_of_admissible (.inl ⟨hN', hq⟩)
  obtain ⟨hp, hn⟩ := gaussSum_ne_zero_of_admissible (.inl ⟨hN', hq⟩)
  have hhomeo :
      ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.Equivalent L L' → Z L = Z L' := fun m n L L' h =>
    h.normalisedGaussSum_eq hq₂ hqN hp hn
  refine ⟨fun m A hA x y h => Matrix.zpow_dotProduct_mulVec_eq_of_intCast_eq hq₂ hqN hA h,
    hp, hn, ?_, ?_, ?_⟩
  · intro L
    simp [Z, normalisedGaussSum, gaussSum, Matrix.posInertia, Matrix.negInertia,
      Matrix.charpoly, Matrix.det_isEmpty]
  · intros
    exact Manifold3.exists_isLinkingPairing_of_compactSpace _
  · intro m n L L' M M' hL hL'
    have := hL.connectedSpace
    have := hL'.connectedSpace
    refine ⟨fun Φ l l' hl hl' hΦ => ?_,
      fun ⟨h, hh⟩ => hhomeo m n L L' (equivalent_of_homeomorphPreserves hL hL' hh)⟩
    obtain ⟨φ, l₀, hφ, hker, hlv, -, -, hval⟩ := hL.exists_linkingPresentation_closedOriented
    obtain ⟨φ', l₀', hφ', hker', hlv', -, -, hval'⟩ := hL'.exists_linkingPresentation_closedOriented
    have hl₀ := Manifold3.isLinkingPairing_of_isLinkingValue hlv
    have hl₀' := Manifold3.isLinkingPairing_of_isLinkingValue hlv'
    refine normalisedGaussSum_eq_of_presentedPairing hq₂ hqN hp hn
      (Knot.Link.linkingMatrix_isSymm _ _) (Knot.Link.linkingMatrix_isSymm _ _) hφ hker hφ' hker'
      hval hval' Φ fun a b a' b' ha hb => ?_
    exact ((hl' a' b' _).1 ((hl₀' a' b' _).2 rfl)).trans
      ((hΦ a b a' b' ha hb).trans ((hl a b _).1 ((hl₀ a b _).2 rfl)).symm)

end MurakamiOhtsukiOkada
