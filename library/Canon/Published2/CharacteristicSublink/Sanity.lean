/-
Tests for the characteristic sublink of a spin structure.
-/
import Canon.Published2.CharacteristicSublink
import Canon.Lemmas.FurtherNotions.SpinSurface.Models.Restriction
import Canon.ReshetikhinTuraev.Refined.Sanity
import Canon.WRT.SpinRefinement

/-!
# Tests for the characteristic sublink of a spin structure

* A spin structure has at most one characteristic sublink in a given surgery, and in every surgery
  it has one.
* The spin structure that Kirby and Melvin give to a sublink `C`, the restriction of a spin
  structure of the complement of the closed surface of `C` in the 2-handlebody that extends over no
  component of the surface, has the characteristic sublink `C`.
* The notion agrees with the signs by which the spin parts of the quantum `SU(2)` invariant are
  coloured.
* Twisting a spin structure by a class modulo 2 changes the sublink by the components on whose
  meridian the class is not zero.
* The 3-sphere is presented by the empty link, and by the unknot with framing `1` together with the
  whole unknot; the empty sublink does not present it there, and the unknot with framing `0` does
  not present it.  For the inclusion of the exterior in the sphere itself the sublink is empty.
* The lens space `L(4, 1)`, given by the unknot with framing `-4`, has two spin structures, one for
  the empty sublink and one for the whole unknot.
* A presented spin manifold is a result of surgery; Euclidean space is none.
-/

namespace Published2.SpinSurgery.CharacteristicSublinkSanity

open scoped Manifold ContDiff
open Metric

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {p₀ : Manifold.OrientedFrameBundle o} {n : ℕ}

/-- Property. A spin structure has at most one characteristic sublink in a given surgery. -/
theorem isCharacteristicSublink_unique {σ : Manifold.SpinStructureB o p₀}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    {C C' : Finset (Fin n)} (h : IsCharacteristicSublink σ g T C)
    (h' : IsCharacteristicSublink σ g T C') : C = C' := by
  ext i
  have h1 := ReshetikhinTuraev.RefinedSanity.isMeridianValue_unique (h i) (h' i)
  by_cases hi : i ∈ C <;> by_cases hi' : i ∈ C' <;> simp_all

/-- Property. In every surgery a spin structure has a characteristic sublink. -/
theorem exists_isCharacteristicSublink (σ : Manifold.SpinStructureB o p₀)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : Kirby.IsSurgeryExterior L T M o g) : ∃! C, IsCharacteristicSublink σ g T C := by
  choose a ha using fun i => Kirby.RefinedWitness.exists_isMeridianValue σ T
    (hg.2.2.1.of_le (by simp)) hg.2.2.2 i
  refine ⟨Finset.univ.filter fun i => a i = -1, fun i => ?_,
    fun C hC => isCharacteristicSublink_unique hC fun i => ?_⟩
  all_goals
    convert ha i
    rcases Int.units_eq_one_or (a i) with h | h <;> simp [h]

/-- Property. The characteristic sublink is recorded by the signs that colour the components in the
spin parts of the quantum `SU(2)` invariant. -/
theorem isCharacteristicSublink_iff (σ : Manifold.SpinStructureB o p₀)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    (d : Fin n → ℤˣ) :
    IsCharacteristicSublink σ g T (Finset.univ.filter fun i => d i = -1) ↔
      WRT.IsCharacteristicSublink σ g T d := by
  refine forall_congr' fun i => ?_
  have h : (if i ∈ Finset.univ.filter (fun i => d i = -1) then (-1 : ℤˣ) else 1) = d i := by
    rcases Int.units_eq_one_or (d i) with h | h <;> simp [h]
  rw [h]

open FurtherNotions.SpinSurface in
/-- Property. The spin structure of a sublink `C` in the words of Kirby and Melvin, restricted from
the complement of the closed surface of `C` in the 2-handlebody and extending over no component of
that surface, has the characteristic sublink `C` and no other. -/
theorem isCharacteristicSublink_iff_of_isSublinkSpinStructure {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : Kirby.IsSurgeryExterior L T M o g) {C : Finset (Fin n)}
    {σ : Manifold.SpinStructureB o p₀} (hσ : IsSublinkSpinStructure L T g C σ)
    (C' : Finset (Fin n)) : IsCharacteristicSublink σ g T C' ↔ C' = C := by
  have h : IsCharacteristicSublink σ g T C := hσ.isMeridianValue hg
  exact ⟨fun h' => isCharacteristicSublink_unique h' h, fun h' => h' ▸ h⟩

/-- Property. Twisting the spin structure by a class `α` modulo 2 changes the characteristic sublink
by the set `A` of components on whose meridian `α` is not zero. -/
theorem isCharacteristicSublink_twist {σ : Manifold.SpinStructureB o p₀}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    {C A : Finset (Fin n)} (h : IsCharacteristicSublink σ g T C)
    (α : FundamentalGroup M (Manifold.OrientedFrameBundle.proj p₀) →* ℤˣ)
    (hα : ∀ i, Kirby.IsMeridianClassValue α g T i (if i ∈ A then -1 else 1)) :
    IsCharacteristicSublink (σ.twist α) g T (symmDiff C A) := by
  intro i
  have h1 := Kirby.SurgeryMeridianSanity.isMeridianValue_twist σ α g T i (h i) (hα i)
  have h2 : (if i ∈ symmDiff C A then (-1 : ℤˣ) else 1) =
      (if i ∈ C then -1 else 1) * (if i ∈ A then -1 else 1) := by
    by_cases hC : i ∈ C <;> by_cases hA : i ∈ A <;> simp [Finset.mem_symmDiff, hC, hA]
  rw [h2]
  exact h1

/-- Property. A spin manifold presented by a framed link with a sublink is the result of surgery on
the framed link. -/
theorem PresentsSpin.isSurgery
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {C : Finset (Fin n)} {σ : Manifold.SpinStructureB o p₀} (h : PresentsSpin L C σ) :
    Kirby.IsSurgery L M o := by
  obtain ⟨hM, T, g, hg, -⟩ := h
  exact Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.2 ⟨hM, T, g, hg⟩

/-- Property. Every spin structure on the result of surgery on a framed link is presented by some
sublink. -/
theorem exists_presentsSpin (σ : Manifold.SpinStructureB o p₀)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Kirby.IsSurgery L M o) : ∃ C, PresentsSpin L C σ := by
  obtain ⟨hM, T, g, hg⟩ :=
    Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.1 h
  obtain ⟨C, hC, -⟩ := exists_isCharacteristicSublink σ hg
  exact ⟨C, hM, T, g, hg, hC⟩

end General

/-- Example. The 3-sphere with its spin structure is presented by the empty link. -/
theorem presentsSpin_sphere : ∀ [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀), PresentsSpin L ∅ σ := by
  intro _ L p₀ σ
  obtain ⟨T, g, hg⟩ := Kirby.SurgeryMeridianSanity.exists_isSurgeryExterior_sphere L
  exact ⟨inferInstance, T, g, hg, fun i => i.elim0⟩

/-- Value. The 3-sphere is the result of surgery on the unknot with framing `1`, and the
characteristic sublink of its spin structure is the whole unknot, not the empty sublink. -/
theorem isCharacteristicSublink_oneFramed_iff :
    ∀ [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
      (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀) (C : Finset (Fin 1)),
      Kirby.IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ (Knot.SphereTube.tube 1)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
          (Kirby.fullTwistSphere (-1)) ∧
        (IsCharacteristicSublink σ (Kirby.fullTwistSphere (-1)) (Knot.SphereTube.tube 1) C ↔
          C = Finset.univ) := by
  intro _ p₀ σ C
  obtain ⟨hT, h⟩ := Kirby.SurgeryMeridianSanity.isMeridianValue_oneFramed_iff p₀ σ
    (if 0 ∈ C then -1 else 1)
  refine ⟨hT, ?_⟩
  rw [IsCharacteristicSublink, Fin.forall_fin_one, h]
  constructor
  · intro h0
    have h1 : (0 : Fin 1) ∈ C := by
      by_contra h1
      rw [if_neg h1] at h0
      exact absurd h0 (by decide)
    ext i
    simp [Subsingleton.elim i 0, h1]
  · rintro rfl
    simp

/-- Value. For the inclusion of the exterior of the great circle in the sphere itself, where the
component is filled by its own tube, the two spin structures agree and the characteristic sublink is
empty. -/
theorem exists_forall_isCharacteristicSublink_id_iff :
    ∃ (_ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀),
      ∀ (T : Knot.Tube Knot.SphereTube.greatCircle) (C : Finset (Fin 1)),
        IsCharacteristicSublink σ id T C ↔ C = ∅ := by
  have hc := Manifold.connectedSpace_sphere 3
  obtain ⟨p₀, σ, -⟩ := Kirby.SurgeryMeridianSanity.exists_forall_not_isMeridianValue_const
  refine ⟨hc, p₀, σ, fun T C => ?_⟩
  have h : IsCharacteristicSublink σ id T ∅ := fun i => by
    simpa using Kirby.SurgeryMeridianSanity.isMeridianValue_sphere (by decide) σ T i
  exact ⟨fun h' => isCharacteristicSublink_unique h' h, fun h' => h' ▸ h⟩

/-- Value. The unknot with framing `1`, with itself as the sublink, presents the 3-sphere with its
spin structure; with framing `0` it does not. -/
theorem exists_presentsSpin_oneFramed_not_zeroFramed :
    ∃ (_ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀),
      PresentsSpin ⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ Finset.univ σ ∧
        ¬ PresentsSpin ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ Finset.univ σ := by
  have hc := Manifold.connectedSpace_sphere 3
  obtain ⟨p₀, σ, -⟩ := Kirby.SurgeryMeridianSanity.exists_forall_not_isMeridianValue_const
  have h := isCharacteristicSublink_oneFramed_iff p₀ σ Finset.univ
  refine ⟨hc, p₀, σ, ⟨inferInstance, _, _, h.1, h.2.2 rfl⟩, ?_⟩
  rintro ⟨-, T, g, hT, -⟩
  exact Kirby.SurgeryMeridianSanity.not_isSurgeryExterior_greatCircle_zero_sphere T g hT

/-- Example. The lens space `L(4, 1)`, the result of surgery on the unknot with framing `-4`, has
two spin structures: one is presented by the empty sublink and the other by the whole unknot. -/
theorem presentsSpin_lens :
    ∀ [ConnectedSpace (Manifold3.SphereQuotient Quaternion.quarterSubgroup)],
      ∃ (p₀ : Manifold.OrientedFrameBundle
          (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup))
        (σ σ' : Manifold.SpinStructureB
          (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) p₀),
        σ ≠ σ' ∧ (∀ τ, τ = σ ∨ τ = σ') ∧
          PresentsSpin ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ ∅ σ ∧
          PresentsSpin ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ Finset.univ σ' := by
  intro _
  obtain ⟨T, g, p₀, σ, σ', hT, hσ, hσ'⟩ := Kirby.RefinedWitness.exists_two_spinStructures_lens
  have hne : σ ≠ σ' := fun h => absurd
    (ReshetikhinTuraev.RefinedSanity.isMeridianValue_unique hσ (h ▸ hσ')) (by decide)
  have hM : IsManifold (𝓡 3) ∞ (Manifold3.SphereQuotient Quaternion.quarterSubgroup) :=
    inferInstance
  refine ⟨p₀, σ, σ', hne,
    fun τ => ReshetikhinTuraev.RefinedSanity.spinStructure_lens_eq_or p₀ σ σ' τ hne,
    ⟨hM, T, g, hT, fun i => ?_⟩, ⟨hM, T, g, hT, fun i => ?_⟩⟩
  · obtain rfl := Subsingleton.elim 0 i
    simpa using hσ
  · obtain rfl := Subsingleton.elim 0 i
    simpa using hσ'

/-- Non-example. Euclidean space with its spin structure is presented by no framed link. -/
theorem not_presentsSpin_euclideanSpace {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (C : Finset (Fin n)) (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (p₀ : Manifold.OrientedFrameBundle o) (σ : Manifold.SpinStructureB o p₀) :
    ¬ PresentsSpin L C σ := by
  rintro ⟨-, T, g, hg, -⟩
  exact Kirby.SurgeryMeridianSanity.not_isSurgeryExterior_euclideanSpace L T o g hg

end Published2.SpinSurgery.CharacteristicSublinkSanity
