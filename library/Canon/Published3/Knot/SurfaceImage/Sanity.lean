/-
Tests for the image of a link cobordism under a diffeomorphism.
-/
import Canon.Knot.Standard
import Canon.Knot.SurfaceInFourSpace.Sanity
import Canon.Lemmas.Knot.Cobordism.Examples
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Links3.Knot.HeightShear
import Canon.Lemmas.Links3.Knot.SurfaceImageFixed
import Canon.Published3.Knot.SurfaceImage

/-!
# Tests for `Published3.SurfaceInFourSpace.image`

* The image under the identity is the cobordism itself, and the image under a composite is the image
  of the image.
* A diffeomorphism that fixes the levels `0` and `1` pointwise gives a cobordism between the same
  links.
* Values: the translate of a product cobordism is the product cobordism of the translated link; a
  translation of the levels that fixes both ends moves the product cobordism of every link with a
  component; the reflection of the time turns a closed surface upside down.
* Isotopic link cobordisms are images of each other.
* What fails: no diffeomorphism that exchanges the ends carries a link with a component to a link at
  the same height, and the identity does not carry such a link to its reverse.
-/

namespace Published3
namespace SurfaceImageSanity

open Knot
open scoped Manifold ContDiff

variable {n n' n₀ n₁ n₀' n₁' n₀'' n₁'' : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₀' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀'}
  {L₁' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁'}
  {L₀'' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀''}
  {L₁'' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁''}

/-- Two cobordisms with the same points and the same forms are equal. -/
theorem ext_surface {S S' : SurfaceInFourSpace L₀ L₁} (h : S.surface = S'.surface)
    (h' : S.coframe = S'.coframe) : S = S' := by
  cases S
  cases S'
  congr

/-- Property: the image of a cobordism under the identity is the cobordism itself. -/
theorem image_refl (S : SurfaceInFourSpace L₀ L₁)
    (h : CarriesEnds (Diffeomorph.refl _ _ _) L₀ L₁ L₀ L₁) :
    SurfaceInFourSpace.image S (Diffeomorph.refl _ _ _) h = S := by
  refine ext_surface (Set.image_id _) (funext fun p => ?_)
  have h : fderiv ℝ (Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
      (EuclideanSpace ℝ (Fin 3) × ℝ) ∞).symm p = .id ℝ _ := fderiv_id
  simp only [SurfaceInFourSpace.image, h]
  rfl

/-- Property: the image under a composite is the image of the image. -/
theorem image_trans (S : SurfaceInFourSpace L₀ L₁)
    (ψ χ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ))
    (h : CarriesEnds ψ L₀ L₁ L₀' L₁') (h' : CarriesEnds χ L₀' L₁' L₀'' L₁'')
    (h'' : CarriesEnds (ψ.trans χ) L₀ L₁ L₀'' L₁'') :
    SurfaceInFourSpace.image (SurfaceInFourSpace.image S ψ h) χ h' =
      SurfaceInFourSpace.image S (ψ.trans χ) h'' := by
  refine ext_surface (Set.image_comp _ _ _).symm (funext fun p => ?_)
  have hc : fderiv ℝ (ψ.trans χ).symm p =
      (fderiv ℝ ψ.symm (χ.symm p)).comp (fderiv ℝ χ.symm p) :=
    fderiv_comp p (ψ.symm.contMDiff.contDiff.differentiable (by simp) _)
      (χ.symm.contMDiff.contDiff.differentiable (by simp) p)
  simp only [SurfaceInFourSpace.image, hc]
  rfl

/-- Example: a translation of the space carries the product cobordism of a link to the product
cobordism of the translated link. -/
theorem exists_image_translation
    (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e : EuclideanSpace ℝ (Fin 3)) (h : ∀ i s, L' i s = L i s + e) :
    ∃ S : SurfaceInFourSpace L L, S.surface = L.carrier ×ˢ Set.Icc 0 1 ∧
      ∃ h : CarriesEnds (heightShear (fun _ => 1) contDiff_const e) L L L' L',
        (SurfaceInFourSpace.image S _ h).surface = L'.carrier ×ˢ Set.Icc 0 1 := by
  obtain ⟨S, hS, -⟩ := SurfaceInFourSpace.exists_cylinder L
  have hC : ∀ x, x + e ∈ L'.carrier ↔ x ∈ L.carrier := fun x => by
    simp [Link.carrier, h]
  have hT : ∀ T : Set ℝ, heightShear (fun _ => 1) contDiff_const e '' (L.carrier ×ˢ T) =
      L'.carrier ×ˢ T := fun T => by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, u⟩, ⟨hy, hu⟩, he⟩
      rw [← he]
      exact ⟨by simpa [hC] using hy, hu⟩
    · rintro ⟨hx, ht⟩
      exact ⟨(x - e, t), ⟨(hC _).1 (by simpa using hx), ht⟩, by simp⟩
  have hc : ∀ a, CarriesLink (heightShear (fun _ => 1) contDiff_const e) a L L' := fun a => by
    refine ⟨hT {a}, fun i s j t he => ?_⟩
    have he' : L' i s = L' j t := by
      rw [h]
      simpa using congrArg Prod.fst he
    have hd : deriv (L' i) s = deriv (L i) s := by
      rw [show L' i = fun s => L i s + e from funext (h i), deriv_add_const]
    rw [fderiv_heightShear_horizontal, ← L'.deriv_eq_of_apply_eq he', hd]
    exact real_inner_self_pos.2 (L.deriv_ne_zero i s)
  exact ⟨S, hS, ⟨fun p => Iff.rfl, hc 0, hc 1⟩, by rw [← hT, ← hS]; rfl⟩

/-- Example: a diffeomorphism that fixes both ends pointwise can move a cobordism.  The translation
of the level `t` by `sin (π t) • e` carries the product cobordism of a link with a component to
another cobordism from the link to itself. -/
theorem exists_image_ne
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (S : SurfaceInFourSpace L L) (hS : S.surface = L.carrier ×ˢ Set.Icc 0 1) :
    ∃ (ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ))
      (h : CarriesEnds ψ L L L L), (∀ x, ψ (x, 0) = (x, 0) ∧ ψ (x, 1) = (x, 1)) ∧
        (SurfaceInFourSpace.image S ψ h).surface ≠ S.surface := by
  obtain ⟨e, he⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨x, hx, hxe⟩ := L.exists_add_notMem_carrier he
  have hβ : ContDiff ℝ ∞ fun t => Real.sin (Real.pi * t) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hf : ∀ x, heightShear _ hβ e (x, 0) = (x, 0) ∧ heightShear _ hβ e (x, 1) = (x, 1) :=
    fun x => by simp
  refine ⟨heightShear _ hβ e, carriesEnds_of_fixed _ (fun p => Iff.rfl) hf L L, hf, fun h => hxe ?_⟩
  have hm : heightShear _ hβ e (x, 1 / 2) ∈ S.surface :=
    h.subset ⟨(x, 1 / 2), hS ▸ ⟨hx, by norm_num, by norm_num⟩, rfl⟩
  rw [hS] at hm
  have hs : Real.sin (Real.pi * (1 / 2)) = 1 := by rw [mul_one_div, Real.sin_pi_div_two]
  have hm' : x + Real.sin (Real.pi * (1 / 2)) • e ∈ L.carrier := hm.1
  rwa [hs, one_smul] at hm'

/-- Value: the reflection of the time turns a cobordism from the empty link to itself upside
down. -/
theorem exists_image_reflection
    {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    (S : SurfaceInFourSpace E E) :
    ∃ h : CarriesEnds (timeAffineDiffeo (-1) 1 (by norm_num)) E E E E,
      (SurfaceInFourSpace.image S _ h).surface = {p | (p.1, 1 - p.2) ∈ S.surface} := by
  have hE : E.carrier = ∅ := Set.iUnion_of_empty _
  have hr : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      timeAffineDiffeo (-1) 1 (by norm_num) p = (p.1, 1 - p.2) := fun p =>
    Prod.ext rfl (show -1 * p.2 + 1 = 1 - p.2 by ring)
  refine ⟨⟨fun p => by simp only [hr]; constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith,
    ⟨by simp [hE], fun i => i.elim0⟩, ⟨by simp [hE], fun i => i.elim0⟩⟩, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [hr] using hq
  · intro hp
    exact ⟨(p.1, 1 - p.2), hp, by simp [hr]⟩

/-- Non-example: the reflection of the time does not carry a link with a component at the height `0`
to a link at this height. -/
theorem not_carriesLink_reflection
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n') :
    ¬ CarriesLink (timeAffineDiffeo (-1) 1 (by norm_num)) 0 L L' := by
  intro h
  have h1 := (h.1.subset ⟨(L 0 0, 0), ⟨Set.mem_iUnion.2 ⟨0, 0, rfl⟩, rfl⟩, rfl⟩).2
  have h2 : -1 * (0 : ℝ) + 1 = 0 := h1
  norm_num at h2

/-- Non-example: the identity does not carry a link with a component to its reverse. -/
theorem not_carriesLink_reverse
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (a : ℝ) :
    ¬ CarriesLink id a L L.reverse := by
  intro h
  have h0 : L.reverse 0 0 = L 0 0 := by simp [Link.reverse, Link.reorient, Link.flip_true]
  have h1 := h.2 0 0 0 0 (Prod.ext h0.symm rfl)
  have hd : deriv (L.reverse 0) 0 = -deriv (L 0) 0 := by
    simp [Link.reverse, Link.reorient, Link.flip_true, deriv_comp_neg]
  rw [hd, fderiv_id, inner_neg_right] at h1
  exact (neg_pos.1 h1).not_ge real_inner_self_nonneg

/-- Property: isotopic link cobordisms are images of each other under diffeomorphisms that fix both
ends pointwise. -/
theorem exists_image_of_isotopic {C C' : LinkCobordism L₀ L₁} (h : C.IsotopicB C')
    (S S' : SurfaceInFourSpace L₀ L₁) (hS : S.surface = C.surface) (hS' : S'.surface = C'.surface) :
    ∃ (ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ))
      (h : CarriesEnds ψ L₀ L₁ L₀ L₁), (∀ x, ψ (x, 0) = (x, 0) ∧ ψ (x, 1) = (x, 1)) ∧
        (SurfaceInFourSpace.image S ψ h).surface = S'.surface := by
  obtain ⟨ψ, -, -, hf, hC, -⟩ := h
  have hf' : ∀ x, ψ 1 (x, 0) = (x, 0) ∧ ψ 1 (x, 1) = (x, 1) := fun x =>
    ⟨hf 1 _ (Or.inl le_rfl), hf 1 _ (Or.inr le_rfl)⟩
  have hslab : ∀ p, 0 ≤ (ψ 1 p).2 ∧ (ψ 1 p).2 ≤ 1 ↔ 0 ≤ p.2 ∧ p.2 ≤ 1 := fun p => by
    by_cases hp : p.2 ≤ 0 ∨ 1 ≤ p.2
    · rw [hf 1 p hp]
    · have hp' : ¬ ((ψ 1 p).2 ≤ 0 ∨ 1 ≤ (ψ 1 p).2) := fun h => by
        have e : ψ 1 p = p := (ψ 1).injective (hf 1 _ h)
        exact hp (e ▸ h)
      push Not at hp hp'
      exact iff_of_true ⟨hp'.1.le, hp'.2.le⟩ ⟨hp.1.le, hp.2.le⟩
  refine ⟨ψ 1, carriesEnds_of_fixed _ hslab hf' L₀ L₁, hf', ?_⟩
  show ψ 1 '' S.surface = S'.surface
  rw [hS, hS', LinkCobordism.surface, LinkCobordism.surface, ← hC]
  exact (Set.image_inter (ψ 1).injective).trans (congrArg _ (Set.ext fun p => ⟨by
    rintro ⟨q, hq, rfl⟩
    exact (hslab q).2 hq, fun hp => ⟨(ψ 1).symm p, (hslab _).1 (by simpa using hp), by simp⟩⟩))

end SurfaceImageSanity
end Published3
