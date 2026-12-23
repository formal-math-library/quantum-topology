/-
Even surgery presentations used to determine the scalars of the comparison.
-/
import Canon.Aarhus.Proofs.RationalSurgery.HopfMeridian
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SlamDunk.Step
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Manifold

/-!
# Even surgery presentations

Every connected closed oriented three-manifold is surgery on a framed link of space with even
framings.  The sphere is surgery on the empty link and on the Hopf link with framings zero, and
one oriented rational homology sphere is surgery on the unknot with framing two and with framing
minus two: the second pair is one twist of the complement of the unknot apart.

## Main results

* `ConjectureProofs.RWKKT.exists_even_isSurgery`
* `ConjectureProofs.RWKKT.isSurgery_hopfLink_zero`
* `ConjectureProofs.RWKKT.exists_isSurgery_two_neg_two`
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace ConjectureProofs.RWKKT

/-- A connected closed oriented three-manifold is surgery on a link of space with even framings. -/
theorem exists_even_isSurgery (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      (∀ i, Even (L.framing i)) ∧ Kirby.IsSurgery L.toSphere M.carrier M.orientation := by
  obtain ⟨L₀, h₀⟩ := M.toOther.exists_isPresentedBy
  obtain ⟨L, hL, heven⟩ :=
    Canon.ClosedOrientedManifold.IsPresentedBy.exists_even_framings (M := M.toOther) L₀
  obtain ⟨N, ⟨F, hLF, hF⟩, hNM⟩ := hL h₀
  obtain ⟨φ, hφ⟩ := hNM.exists_diffeomorph
  obtain ⟨τ, ψ, σ, hτ, g⟩ := hF
  refine ⟨F.numComponents, Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _), fun i => ?_,
    Kirby.isSurgery_of_isIntegralSurgery (o := M.toOther.orientation)
      ⟨τ, _, _, hτ, g.comp_diffeomorph φ hφ⟩ (Equiv.refl _)⟩
  obtain ⟨e, s, hs⟩ := hLF.exists_linkingMatrix_eq
  obtain ⟨k, rfl⟩ := e.surjective i
  have h := hs k k
  rw [Int.units_mul_self, Units.val_one, one_mul] at h
  have hk := heven k
  rw [← h, Canon.SpatialFramedLink.linkingMatrix, dif_pos rfl] at hk
  exact hk

/-- The Hopf link of space with framings zero. -/
def hopfLinkZero : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  ⟨Aarhus.hopfLink, fun _ => 0⟩

/-- Surgery on the Hopf link with framings zero gives the three-sphere. -/
theorem isSurgery_hopfLink_zero :
    Kirby.IsSurgery hopfLinkZero.toSphere (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) := by
  obtain ⟨h, g, h1, h2, h3⟩ := Kirby.Trace.exists_homeomorph_sphere_boundary_hopfTube 0
  have hc : Kirby.IsSurgery
      (⟨Kirby.complexHopf, ![0, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
    ⟨inferInstance, Kirby.hopfTube 0, Kirby.sphereLinkingNumber_corePair_hopfTube 0, h, g,
      h1, h2, h3⟩
  refine hc.of_isotopicB ⟨Equiv.refl _, fun _ => false, ?_, fun j => ?_⟩
  · have he : (Kirby.complexHopf.sublink (Equiv.refl (Fin 2)).toEmbedding).reorient
        (fun _ => false) = Kirby.complexHopf := Knot.Link.ext fun i t => by simp
    exact he.symm ▸ Aarhus.isotopicB_hopfLink_complexHopf.symm
  · fin_cases j <;> rfl

/-- The linking matrix of the Hopf link with framings zero. -/
theorem linkingMatrix_hopfLinkZero :
    hopfLinkZero.toSphere.toLink.linkingMatrix hopfLinkZero.framing = !![0, 1; 1, 0] := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [Knot.Link.linkingMatrix_apply_self]
    fin_cases i <;> rfl
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij]
    change (Aarhus.hopfLink.toSphere).sphereLinkingNumber i j = _
    rw [Knot.Link.sphereLinkingNumber_toSphere]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [Aarhus.linkingNumber_hopfLink, Knot.Link.linkingNumber_symm]

open Manifold3 Manifold3.UnknotSurgery Knot.SphereTube in
/-- **One twist of the complement of the unknot** carries the coefficient `p / q` to
`p / (q + n p)`. -/
theorem isOrientedDehnSurgery_twist {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {p q : Fin 1 → ℤ}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (tube 0) p q oM) (n : ℤ) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (tube 0) p
      (fun i => q i + n * p i) oM := by
  obtain ⟨hM, hT, e, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue⟩ := hs
  have hd := contMDiff_twistSelf n
  refine ⟨hM, hT, e ∘ twistSelf n, h, r, fun i => s i + n * r i, ?_, hes.comp hd,
    ⟨oU, hoU, ?_⟩, hhs, hho, ?_, fun i => ?_, fun i y t u θ hy => ?_⟩
  · exact he.comp (twistDiffeo n).toHomeomorph.isOpenEmbedding
  · intro x
    obtain rfl : oU = (Manifold.sphereOrientation 3).restrictOpens greatCircle.complement :=
      Manifold.Orientation.Preserves.eq_left hoU
        (Manifold.Orientation.restrictOpens_preserves _ _)
    have htwist := Manifold.Orientation.Preserves.of_subtype_val_comp
      (hd.mdifferentiable (by simp)) (twistMap_preserves n (Manifold.sphereOrientation 3)) x
    exact (hoe _).comp htwist (hes.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
  · have hr : Set.range (e ∘ twistSelf n) = Set.range e :=
      Function.Surjective.range_comp (twistDiffeo n).surjective e
    rw [hr]
    exact hcov
  · linear_combination hdet i
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    refine hglue 0 (twistSelf n y) t u θ ?_
    rw [coe_twistSelf]
    refine twistMap_eq_tubeMap n y ((q 0 : ℝ) * θ + (s 0 : ℝ) * t) u
      ((p 0 : ℝ) * θ + (r 0 : ℝ) * t) (hy.trans ?_)
    refine congrArg (tubeMap 0) (Prod.ext ?_ rfl)
    push_cast
    ring

/-- A surgery with integral coefficient on the standard tube of the great circle is surgery on
the unknot of space with that framing. -/
theorem isSurgery_unlink_one {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {p : ℤ}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
      (fun _ => p) (fun _ => 1) oM) :
    Kirby.IsSurgery (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ : Fin 1 => p⟩) M oM := by
  have key : Kirby.IsSurgery
      (⟨Knot.SphereTube.greatCircle, fun _ => p⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M oM := by
    obtain ⟨h, g, h1, h2, h3⟩ :=
      Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hs
    refine ⟨inferInstance, _, fun i => ?_, h, g, h1, h2, h3⟩
    refine (Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hs.2.1 _ i).trans
      ?_
    rw [Fin.fin_one_eq_zero i, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
    simp
  rw [Kirby.greatCircle_eq_unlink_one_toSphere] at key
  exact key

/-- An oriented rational homology sphere is surgery on the unknot both with framing two and with
framing minus two. -/
theorem exists_isSurgery_two_neg_two :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧
      ∀ p : ℤ, p = 2 ∨ p = -2 → Kirby.IsSurgery
        (Knot.IntFramedLink.toSphere ⟨Knot.unlink 1, fun _ : Fin 1 => p⟩) M.carrier
        M.orientation := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    (Knot.SphereTube.tube 0) (fun i => Knot.SphereTube.preserves_sphereOrientation 0 i)
    (p := fun _ => (2 : ℤ)) (q := fun _ => 1) fun _ => isCoprime_one_right
  refine ⟨N, hN.isRationalHomologySphere ((Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl)
    (by norm_num), fun p hp => ?_⟩
  rcases hp with rfl | rfl
  · exact isSurgery_unlink_one hN
  · refine isSurgery_unlink_one ?_
    have h := (isOrientedDehnSurgery_twist hN (-1)).neg_coefficients (p' := fun _ => -2)
      (q' := fun _ => 1) fun i => Or.inr (by norm_num)
    exact h

end ConjectureProofs.RWKKT

end
