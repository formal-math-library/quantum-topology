import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandDipole
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkMapAt
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.GraphKnotHomotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DipoleValue
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Skein.GraphKnot
import Canon.Other.Proofs.TQFT.Circle

/-!
# The value of a coloured knot of a product of loops in a surface times the circle

Kirby coloured dipoles along bands through a point, in slabs one after another, turn the vertical
circle over the point into the knot of the product of the loops of the bands. So the values of the
pair functional on the two differ by the value of the dipoles and a power of the twist of the
colour, whose exponent does not see the level or the colour.

## Main results

* `Canon.ClosedOrientedManifold.exists_apply_threadEach_bandDipole`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

open Skein (levelKirbyColour)

/-- **Dipoles along bands carry the straight strand to the knot of the product of their loops**:
with any bandings of the strand and of the knot, beside the dipoles the strand has, relative to
the dipoles alone, the value of the knot times a power of the twist of the colour. -/
theorem exists_apply_threadEach_bandDipole
    (S : ClosedOrientedManifold 2) (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    (d : (S.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (hd : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) N.orientation d)
    (x₀ : S.carrier) {n : ℕ} (e : Fin n → ℝ × ℝ → S.carrier)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hpos : ∀ i, IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation (e i))
    (h0 : ∀ i, e i (0, 0) = x₀)
    (L : FramedLink ((𝓡 2).prod (𝓡 1)) (S.carrier × Circle))
    (hL : IsGraphKnot x₀ ((List.ofFn fun i => BandDipole.loopClass (he i) (h0 i)).reverse.prod) L)
    (K : FramedLink (𝓡 3) N.carrier) (hK1 : K.numComponents = 1)
    (hK : ∀ i t, K.curve i t = d (x₀, Circle.exp (2 * Real.pi * t))) :
    ∃ k : ℤ, ∀ (p : ℕ) (a : ℂˣ), 3 ≤ p → IsPrimitiveRoot (a : ℂ) (2 * p) →
      ∀ Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ,
        (∀ (K : FramedLink (𝓡 3) N.carrier) v,
          N.IsPairValue p a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K)) →
      ∀ (C : FramedLink (𝓡 3) N.carrier) (ec : Fin (n + n) ≃ Fin C.numComponents),
        (∀ j t, C.band (ec j) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
          (dipoleTubes (BandDipole.tubes d e) j) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩) →
      ∀ (hKC : Disjoint K.image C.image) (j : ℕ),
        Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink (𝓡 3) N.carrier)) *
            Φ (SkeinModule.threadEach N.orientation a (K.union C hKC)
              (Fin.append (fun _ => Chebyshev.S ℂ (j : ℤ))
                fun _ => levelKirbyColour a p)) =
          ((SkeinModule.colourTwist a (j : ℤ) ^ k : ℂˣ) : ℂ) *
            (Φ (SkeinModule.threadEach N.orientation a (L.map d.contMDiff d.injective
                fun x => (d.mfderivToContinuousLinearEquiv (by simp) x).injective)
                fun _ => Chebyshev.S ℂ (j : ℤ)) *
              Φ (SkeinModule.threadEach N.orientation a C fun _ => levelKirbyColour a p)) := by
  have hdl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ d := d.isLocalDiffeomorph
  have hJ := BandDipole.isTubeSystem hdl d.injective he
  have hJpos := BandDipole.preservesOrientationAt_tubes hdl d.injective hd he hpos
  have H := hJ.isSurgeryExchange_dipole hJpos
  set ψ := tubeTwist (BandDipole.tubes d e) Dipole.turn with hψ
  have hoff : ∀ i t, (K.band i t).proj ∉ tubeCores (dipoleTubes (BandDipole.tubes d e)) :=
    fun i t => by
      rw [show (K.band i t).proj = _ from hK i t]
      exact BandDipole.notMem_tubeCores d.injective he h0 _
  let K' : FramedLink (𝓡 3) N.carrier := ⟨K.numComponents,
    fun i t => tangentMap (𝓡 3) (𝓡 3) ψ (K.band i t), K.isFramedLinkBand.map_at_injOn
      (fun i j s t h => H.injOn (hoff i s) (hoff j t) h)
      fun i t => H.isLocalDiffeomorphAt _ (hoff i t)⟩
  have hsnd : ∀ c : Circle, (d.symm (ψ (d (x₀, c)))).2 = c := fun c => by
    by_cases hq : ∃ q : Fin n × (ℝ × ℂ), BandDipole.tubes d e q.1 q.2 = d (x₀, c)
    · obtain ⟨⟨i, u, z⟩, hq⟩ := hq
      obtain ⟨v, hv⟩ := Circle.exp_surjective (Dipole.turn z)
      rw [← hq, hψ, hJ.tubeTwist_lift i u z (v := v / (2 * Real.pi))
        (by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hv]), BandDipole.tubes,
        d.symm_apply_apply]
      exact congrArg Prod.snd (d.injective hq)
    · rw [hψ, hJ.tubeTwist_eq_self fun i q h => absurd ⟨(i, q), h⟩ hq, d.symm_apply_apply]
  let g : ℝ → S.carrier := fun t => (d.symm (ψ (d (x₀, Circle.exp (2 * Real.pi * t))))).1
  have hcur : ∀ t, ψ (d (x₀, Circle.exp (2 * Real.pi * t))) =
      d (g t, Circle.exp (2 * Real.pi * t)) := fun t =>
    (d.apply_symm_apply _).symm.trans (congrArg d (Prod.ext rfl (hsnd _)))
  have i₀ : Fin K.numComponents := Fin.cast hK1.symm 0
  have hK'c : ∀ i t, K'.curve i t = d (g t, Circle.exp (2 * Real.pi * t)) := fun i t =>
    (congrArg ψ (hK i t)).trans (hcur t)
  have hg : g = fun t => (d.symm (K'.curve i₀ t)).1 := funext fun t => by
    rw [hK'c, d.symm_apply_apply]
  have hgs : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ g := by
    rw [hg]
    exact contMDiff_fst.comp (d.symm.contMDiff.comp (K'.isFramedLinkBand.contMDiff_proj i₀))
  have hgp : Periodic g 1 := fun t => by
    rw [hg]
    exact congrArg (fun v : TangentBundle (𝓡 3) N.carrier => (d.symm v.proj).1)
      (K'.isFramedLinkBand.periodic i₀ t)
  obtain ⟨q, hqg, hq⟩ := BandDipole.exists_loop hdl d.injective he h0 hgs.continuous hcur
  have hL1 : L.numComponents = 1 := hL.1
  set L' := L.map d.contMDiff d.injective
    fun x => (d.mfderivToContinuousLinearEquiv (by simp) x).injective with hL'
  obtain ⟨_, g', p', hLc, -, -⟩ := id hL
  have hg' : g' = fun t => (L.curve (Fin.cast hL1.symm 0) t).1 := funext fun t =>
    (congrArg Prod.fst (hLc _ t)).symm
  obtain ⟨k, hk⟩ := GraphKnot.exists_threadEach_colour_eq (I := 𝓡 2) N.orientation
    finrank_euclideanSpace_fin hdl d.injective (g := g) (g' := g')
    (hq ▸ loopRepresents_fromPath q hqg) (hg' ▸ hL.loopRepresents _) hgp
    (fun t => by
      rw [hg']
      exact congrArg Prod.fst (L.periodic_curve _ t))
    hgs (by
      rw [hg']
      exact contMDiff_fst.comp (L.contMDiff_curve _))
    (L := K') (L' := L') hK1 hL1 hK'c fun i t => congrArg d (hLc i t)
  refine ⟨k, fun p a hp ha Φ hΦ C ec hC hKC j => ?_⟩
  obtain ⟨D₀, S₀, h₀⟩ := N.exists_isLinkPresentedBy (FramedLink.emptyLink (𝓡 3) N.carrier)
  obtain ⟨G, τ, φ, σ, ht, gl, -⟩ := h₀.exists_presentation (a := a) hp
  obtain ⟨Φ', hΦ'⟩ := gl.exists_presentationFunctional hp ha ht
  obtain rfl : Φ = Φ' := SkeinModule.hom_ext fun M => by
    obtain ⟨D, T, hD⟩ := N.exists_isLinkPresentedBy M
    have hv : N.IsPairValue p a M (D.pairValue p a T) := ⟨⟨hp, ha⟩, D, T, hD, rfl⟩
    exact (hΦ M _ hv).symm.trans (hv.eq_apply hp ha ht gl hΦ')
  rw [apply_threadEach_dipole hp ha hJ hJpos ht gl hΦ' C ec hC K hKC K' (Equiv.refl _)
    (fun _ _ => rfl) fun _ => Chebyshev.S ℂ (j : ℤ)]
  rw [show ((fun _ => Chebyshev.S ℂ (j : ℤ)) ∘ (Equiv.refl (Fin K.numComponents)).symm) =
    fun _ => Chebyshev.S ℂ (j : ℤ) from rfl, hk ℂ a j, map_smul, smul_eq_mul, mul_assoc]

end Canon.ClosedOrientedManifold

end
