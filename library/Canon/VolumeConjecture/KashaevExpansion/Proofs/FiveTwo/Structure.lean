/-
The positive structure on the complement of a knot 5₂ and the group of the glued tetrahedra.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.IdentityLift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.KnotLift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Reversal
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SmoothPositive
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Identification
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Values
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Volume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Orientation.Holonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Complement

/-!
# The group of a positive structure on the complement of `5₂`

The complement of a knot `5₂` is carried by a diffeomorphism of the sphere to that of a link with
the closed word or its mirror image as diagram.  A smooth positive structure of finite volume on it
has a gauge, and moved by a Möbius transformation it has exactly the group of the three glued
tetrahedra; for the mirror image it is the reflected structure, positive for the opposite
orientation, that has this group.

## Main results

* `VolumeConjecture.Expansion.FiveTwo.exists_model`
* `VolumeConjecture.Expansion.FiveTwo.exists_structure_word`
* `VolumeConjecture.Expansion.FiveTwo.exists_structure_mirror`
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups

open Hyperbolic (CompleteStructure moebius translation reflection isometryGroupEquiv otherGroup)
open Canon.FiveTwo (word IsShape gluing)

namespace VolumeConjecture.Expansion.FiveTwo

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The sphere image of a link in space that represents the knot is the carrier of a knot of the
sphere with diffeomorphic pair. -/
theorem exists_model (hiso : K₀.toSphere.IsotopicB K) {D : Canon.LinkDiagram}
    (hD : D.Represents K₀.toPeriodOne ∨ D.Represents K₀.toPeriodOne.reverse) :
    ∃ (M : Canon.Link) (K₁ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      M.IsKnot ∧ Nonempty (D.Visits M) ∧ K₁.carrier = M.sphereImage ∧
      ∃ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
          g '' K₁.carrier = K.carrier := by
  obtain ⟨K', hcar, hrep⟩ : ∃ K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K'.toSphere.carrier = K₀.toSphere.carrier ∧ D.Represents K'.toPeriodOne := by
    rcases hD with h | h
    · exact ⟨K₀, rfl, h⟩
    · exact ⟨K₀.reverse, by rw [Knot.Link.toSphere_reverse, Knot.Link.carrier_reverse],
        by rwa [Knot.Link.toPeriodOne_reverse]⟩
  obtain ⟨M, hM, hp⟩ := hrep
  have hn : M.numComponents = 1 := hM.numComponents_eq.symm
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      L₁.toPeriodOne = M := by
    have h := Knot.Link.toPeriodOne_ofPeriodOne M
    revert h
    generalize Knot.Link.ofPeriodOne M (Equiv.refl _) = L₂
    revert L₂
    rw [hn]
    exact fun L₂ h => ⟨L₂, h⟩
  subst hL₁
  obtain ⟨g₁, hg₁o, hg₁⟩ := exists_diffeomorph_of_isotopicB
    ((Knot.Link.isIsotopic_toPeriodOne_iff.1 hM).symm.toSphere)
  obtain ⟨g₂, hg₂o, hg₂⟩ := exists_diffeomorph_of_isotopicB hiso
  refine ⟨L₁.toPeriodOne, L₁.toSphere, hn, hp.nonempty_visits,
    L₁.sphereImage_toPeriodOne.symm, g₁.trans g₂, fun x => ?_, ?_⟩
  · exact (hg₂o (g₁ x)).comp (hg₁o x) (g₂.contMDiff.mdifferentiable (by simp) _)
      (g₁.contMDiff.mdifferentiable (by simp) _)
  · show (g₂ ∘ g₁) '' L₁.toSphere.carrier = _
    rw [Set.image_comp, hg₁, hcar, hg₂]

section Structure

variable {K₁ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {oU : Manifold.Orientation (𝓡 3) ↥K₁.complement} {M : Canon.Link}

/-- A hyperbolic knot complement has a smooth positive structure of finite volume whose group is
read off a diagram, with a gauge. -/
theorem exists_smooth_structure (hhyp : K₁.IsHyperbolic)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) (hM : M.IsKnot)
    {D : Canon.LinkDiagram} (hD : D.IsKnotDiagram) (hV : Nonempty (D.Visits M))
    (hcar : K₁.carrier = M.sphereImage) (v₀ : Fin D.numCrossings × Bool) :
    ∃ (S : CompleteStructure ↥K₁.complement) (ρ : D.WirtingerGroup →* S.Γ) (a : SL(2, ℂ)) (t : ℂ)
      (f : Hyperbolic.UpperHalfSpace → SL(2, ℂ)),
      S.IsPositive oU ∧ S.volume ≠ ⊤ ∧ S.IsGauge f ∧ (∀ γ ∈ S.Γ, ∃ A, moebius A = γ) ∧
      Function.Surjective ρ ∧
      (ρ (D.arcGen (v₀.1, D.outSlot v₀.1 v₀.2))).1 =
        moebius a * translation 1 * (moebius a)⁻¹ ∧
      (ρ (D.upperProduct D.arcGen v₀ (Function.minimalPeriod D.nextVisit v₀))).1 =
        moebius a * translation t * (moebius a)⁻¹ ∧
      t.im < 0 := by
  obtain ⟨S₀, -, hvol₀⟩ := hhyp
  obtain ⟨S, hpos, hloc, hvol⟩ := exists_isPositive_isLocalDiffeomorph oU S₀
  have hfin : S.volume ≠ ⊤ := hvol ▸ hvol₀.ne
  obtain ⟨V⟩ := hV
  obtain ⟨ρ, a, t, hρ, hμ, hl, ht⟩ :=
    Orientation.exists_holonomy V hM hcar hU S hpos hloc.contMDiff hfin v₀
  have hΓ : ∀ γ ∈ S.Γ, ∃ A, moebius A = γ := fun γ hγ => exists_moebius_eq_of_isPositive hpos hγ
  obtain ⟨f, hf⟩ := exists_isGauge_of_meridian (fun γ hγ => MonoidHom.mem_range.2 (hΓ γ hγ))
    hfin.lt_top hD ρ hρ _ hμ
  exact ⟨S, ρ, a, t, f, hpos, hfin, hf, hΓ, hρ.surjective, hμ, hl, ht⟩

/-- The group of a moved structure. -/
theorem otherGroup_moved_of_eq_map {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {G : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}
    {k h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hS : otherGroup S.Γ = G.map (MulAut.conj (isometryGroupEquiv h)).toMonoidHom)
    (hk : k * h = 1) : otherGroup (S.moved k).Γ = G := by
  have e : otherGroup (S.moved k).Γ =
      (otherGroup S.Γ).map (MulAut.conj (isometryGroupEquiv k)).toMonoidHom := by
    show otherGroup (S.Γ.map (MulAut.conj k).toMonoidHom) = _
    rw [otherGroup, otherGroup, Subgroup.map_map, Subgroup.map_map]
    congr 1
  rw [e, hS, Subgroup.map_map]
  convert Subgroup.map_id G using 2
  ext1 γ
  show isometryGroupEquiv k * (isometryGroupEquiv h * γ * (isometryGroupEquiv h)⁻¹) *
    (isometryGroupEquiv k)⁻¹ = γ
  rw [eq_inv_of_mul_eq_one_left hk, map_inv]
  group

/-- **The closed word**: a positive structure has the group of the glued tetrahedra. -/
theorem exists_structure_word (hhyp : K₁.IsHyperbolic)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) (hM : M.IsKnot)
    (hV : Nonempty (word.closureDiagram.Visits M)) (hcar : K₁.carrier = M.sphereImage) :
    ∃ (q : ℂ) (S : CompleteStructure ↥K₁.complement) (f : Hyperbolic.UpperHalfSpace → SL(2, ℂ)),
      IsShape q ∧ S.IsPositive oU ∧ S.volume ≠ ⊤ ∧ S.IsGauge f ∧
      otherGroup S.Γ = (gluing q).group := by
  obtain ⟨S, ρ, a, t, f, hpos, hfin, hf, hΓ, hρ, hμ, hl, ht⟩ := exists_smooth_structure hhyp hU hM
    Canon.FiveTwo.word_isKnotDiagram hV hcar (wordVisit 0)
  obtain ⟨q, A, hq, hgroup⟩ := exists_conj_group_word S hfin hΓ ρ hρ hμ hl ht
  exact ⟨q, S.moved (moebius A⁻¹), _, hq, isPositive_moved hpos _, (moved_volume S _).symm ▸ hfin,
    isGauge_moved hf A⁻¹, otherGroup_moved_of_eq_map S hgroup (by rw [← map_mul, inv_mul_cancel,
      map_one])⟩

/-- **The mirror image**: a structure positive for the opposite orientation has the group of the
glued tetrahedra. -/
theorem exists_structure_mirror (hhyp : K₁.IsHyperbolic)
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) (hM : M.IsKnot)
    (hV : Nonempty (word.closureDiagram.mirror.Visits M)) (hcar : K₁.carrier = M.sphereImage) :
    ∃ (q : ℂ) (S : CompleteStructure ↥K₁.complement) (f : Hyperbolic.UpperHalfSpace → SL(2, ℂ)),
      IsShape q ∧ S.IsPositive (-oU) ∧ S.volume ≠ ⊤ ∧ S.IsGauge f ∧
      otherGroup S.Γ = (gluing q).group := by
  obtain ⟨S, ρ, a, t, f, hpos, hfin, hf, hΓ, hρ, hμ, hl, ht⟩ := exists_smooth_structure hhyp hU hM
    (isKnotDiagram_mirror _ Canon.FiveTwo.word_isKnotDiagram) hV hcar (mirrorVisit 0)
  obtain ⟨q, A, hq, hgroup⟩ := exists_conj_group_mirror S hfin hΓ ρ hρ hμ hl ht
  refine ⟨q, reflectStructure (S.moved (moebius A⁻¹)), _, hq,
    isPositive_reflect (isPositive_moved hpos _), ?_, isGauge_reflect (isGauge_moved hf A⁻¹), ?_⟩
  · rwa [reflectStructure_volume, moved_volume]
  · have e : (reflectStructure (S.moved (moebius A⁻¹))).Γ =
        (S.moved (reflection * moebius A⁻¹)).Γ := by
      show (S.Γ.map (MulAut.conj (moebius A⁻¹)).toMonoidHom).map
        (MulAut.conj reflection).toMonoidHom = S.Γ.map _
      rw [Subgroup.map_map]
      congr 1
    rw [e]
    refine otherGroup_moved_of_eq_map S hgroup ?_
    rw [mul_assoc, ← mul_assoc (moebius A⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul,
      Hyperbolic.reflection_mul_reflection]

end Structure

end VolumeConjecture.Expansion.FiveTwo

end
