/-
Existence of the normalised traces of banded links in a surface times the circle.
-/
import Canon.Bridge.Proofs.QuantumRep.GraphKnotBridge
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Bridge.Proofs.WRT.LinkTracePresentation
import Canon.Bridge.Proofs.WRT.LinkTraceValue
import Canon.Lemmas.CyclicExpansion.Root
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Nonzero

/-!
# Existence of normalised traces in a surface times the circle

In the product of a closed connected oriented surface and the circle every banded link, with any
colours, has at every level `p = 2r ≥ 4` a value of the normalised trace in the cyclotomic field
`K_p`: it has a surgery presentation, and the bracket of the presentation without the link is
invertible since the invariant of the product is not zero at a root of unity.

## Main results

* `ConjectureProofs.SymplecticVolume.exists_isColouredLinkTrace_of_two_le`: the values exist.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace ConjectureProofs.SymplecticVolume

open WRT

/-- A banded link in a closed connected oriented surface times the circle has, at every level
`p = 2r ≥ 4` and for every colours, a value of the normalised trace in `K_p`. -/
theorem exists_isColouredLinkTrace_of_two_le {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : Surface.ClosedOriented S g) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : M → S × Circle}
    (hφ : o.IsProduct Sg.orientation Surface.circleOrientation φ) {k : ℕ}
    {K : Knot.Link (𝓡 3) M k} (TK : Knot.Tube K) (c : Fin k → ℕ) {r : ℕ} (hr : 2 ≤ r)
    (A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ)
    (hA : (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _) :
    ∃ t, IsColouredLinkTrace A r o TK c t := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  obtain ⟨⟨ψ, rfl⟩, hor⟩ := hφ
  have : T2Space M := ψ.toHomeomorph.symm.t2Space
  have : CompactSpace M := ψ.toHomeomorph.symm.compactSpace
  obtain ⟨X, Φ, hΦ⟩ := o.exists_closedOrientedManifold
  obtain ⟨S', Ψ, hΨ⟩ := Sg.orientation.exists_closedOrientedManifold_other
    (m := 2) finrank_euclideanSpace_fin
  have : ConnectedSpace S'.carrier := Ψ.toHomeomorph.surjective.connectedSpace Ψ.continuous
  let e : (S'.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ X.carrier :=
    (Ψ.symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)).trans (ψ.symm.trans Φ)
  have : ConnectedSpace X.carrier := e.toHomeomorph.surjective.connectedSpace e.continuous
  have he : Canon.IsOrientationPreserving (S'.orientation.prod Canon.TQFT.circleOrientation)
      X.orientation e := by
    have h₁ : ((Manifold.Orientation.ofOther S'.orientation).prod
        Surface.circleOrientation).Preserves (Sg.orientation.prod Surface.circleOrientation)
        (Ψ.symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)) :=
      hΨ.diffeomorph_symm.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _)
        (Ψ.symm.mdifferentiable (by simp)) mdifferentiable_id
    have h := (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (h₁.diffeomorph_trans ((hor.diffeomorph_symm (f := ψ)).diffeomorph_trans hΦ))
    rwa [Manifold.Orientation.toOther_prod, Surface.toOther_circleOrientation,
      Manifold.Orientation.toOther_ofOther, Manifold.Orientation.toOther_ofOther] at h
  set TX := TK.map Φ Φ.contMDiff Φ.injective
    fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective with hTX
  obtain ⟨n, L, T, f, D, oD, lab, hlink, hsur, hcarry, hmatch⟩ := exists_tracePresentation TX
  -- the field and a complex root
  have hp : 2 * r ≠ 0 := by omega
  have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
    ⟨cyclotomic.irreducible_rat (by omega)⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (2 * r) : ℕ)) with hζ
  have hζp : IsPrimitiveRoot ζ (2 * (2 * r)) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hev : (cyclotomic (2 * (2 * r)) ℚ).eval₂ (algebraMap ℚ ℂ) ζ = 0 := by
    have h := hζp.isRoot_cyclotomic (by omega : 0 < 2 * (2 * r))
    rwa [← map_cyclotomic _ (algebraMap ℚ ℂ), IsRoot, eval_map] at h
  set l : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ) →+* ℂ := AdjoinRoot.lift _ _ hev with hl
  have ha : IsPrimitiveRoot ((Units.map (l : _ →* ℂ) A : ℂˣ) : ℂ) (2 * (2 * r)) := by
    rw [Units.coe_map, MonoidHom.coe_coe, hA, hl, AdjoinRoot.lift_root]
    exact hζp
  -- the bracket without the link is not zero
  obtain ⟨Z, hZ, -⟩ := X.exists_pairFunctional (p := 2 * r) (by omega) ha
  obtain ⟨N, -, hval⟩ := exists_apply_threadEach_eq_traceBracket (by omega) hlink hsur hcarry
    hmatch l rfl ha Z hZ
  have hne : traceBracket A r D oD lab L.framing (fun _ => 1) ≠ 0 := fun h0 => by
    refine Canon.TraceClosure.apply_empty_ne_zero e he (p := 2 * r) (by omega) ha Z hZ ?_
    rw [← Canon.TraceClosure.threadEach_one_eq_mk_emptyLink TX.radiusLink]
    simpa [h0] using hval 1
  refine ⟨traceBracket A r D oD lab L.framing c *
    (traceBracket A r D oD lab L.framing fun _ => 1)⁻¹, by omega, ?_, n, L, T, Φ.symm ∘ f, D, oD,
    lab, hlink, hsur.comp Φ.symm hΦ.diffeomorph_symm,
    fun j s w hw => (congrArg Φ.symm (hcarry j s w hw)).trans (Φ.symm_apply_apply _), hmatch,
    hne.isUnit, ?_⟩
  · rw [hA, show 4 * r = 2 * (2 * r) by ring]
    exact (CyclicExpansion.isPrimitiveRoot_root_rat (2 * r) hp).isRoot_cyclotomic (by omega)
  · rw [inv_mul_cancel_right₀ hne]

end ConjectureProofs.SymplecticVolume
