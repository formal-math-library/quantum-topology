/-
Tests for families of ambient isotopies.
-/
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Published2.AmbientIsotopy.Family
import Canon.Published2.AmbientIsotopy.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Tests for level-preserving ambient isotopies and families of ambient isotopies

* The shears `(s, x) ↦ (s, x + t s)` of the plane keep the first coordinate and not the second.
  They are the family of the translations of the line with speed `s`.
* An isotopy that preserves the levels of an injective map is constant; the levels of a constant map
  are always preserved.
* A family is determined by its members.
-/

namespace Published2.AmbientIsotopyFamilySanity

open scoped Manifold ContDiff

/-- The shears of the plane: at the time `t` the point `(s, x)` moves to `(s, x + t * s)`. -/
noncomputable def shear : AmbientIsotopy (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ) where
  track :=
    { toFun := fun p => (p.1, p.2.1, p.2.2 + p.1 * p.2.1)
      invFun := fun p => (p.1, p.2.1, p.2.2 + -(p.1 * p.2.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
        ((contMDiff_snd.comp contMDiff_snd).add ((contDiff_fst.mul contDiff_snd).contMDiff.comp
          (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)))))
      contMDiff_invFun := contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
        ((contMDiff_snd.comp contMDiff_snd).add ((contDiff_fst.mul contDiff_snd).neg.contMDiff.comp
          (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))))) }
  fst_track _ := rfl
  track_zero p := Prod.ext rfl (Prod.ext rfl (show p.2 + 0 * p.1 = p.2 by ring))

/-- Example: the shears preserve the levels of the first coordinate. -/
theorem preservesLevels_fst_shear : shear.PreservesLevels Prod.fst := fun _ _ => rfl

/-- Non-example: the shears do not preserve the levels of the second coordinate. -/
theorem not_preservesLevels_snd_shear : ¬ shear.PreservesLevels Prod.snd := by
  intro h
  have h1 : (0 : ℝ) + 1 * 1 = 0 := h 1 (1, 0)
  norm_num at h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Property: a constant map has one level, which every isotopy preserves. -/
theorem preservesLevels_const (F : AmbientIsotopy I M) : F.PreservesLevels fun _ => () :=
  fun _ _ => rfl

/-- Property: only the constant isotopy preserves the levels of the identity. -/
theorem preservesLevels_id_iff (F : AmbientIsotopy I M) :
    F.PreservesLevels id ↔ F = AmbientIsotopy.refl I M := by
  refine ⟨fun h => AmbientIsotopy.ext_stage h, ?_⟩
  rintro rfl _ _
  rfl

/-! ### Families -/

/-- The family of the translations of the line with speed `s`. -/
noncomputable def translations : AmbientIsotopyFamily 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ :=
  ⟨shear, preservesLevels_fst_shear⟩

/-- Value: at the parameter `s` and the time `t` the point `x` moves to `x + t * s`. -/
theorem member_translations (s t x : ℝ) : (translations.member s).stage t x = x + t * s := rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

/-- Property: the isotopy of the product moves the points over the parameter `s` by the member at
`s`. -/
theorem total_stage (F : AmbientIsotopyFamily J P I M) (t : ℝ) (s : P) (x : M) :
    F.total.stage t (s, x) = (s, (F.member s).stage t x) :=
  Prod.ext (F.preservesLevels t (s, x)) rfl

/-- Property: a family is determined by its members. -/
theorem eq_of_member_eq {F G : AmbientIsotopyFamily J P I M} (h : ∀ s, F.member s = G.member s) :
    F = G := by
  have ht : F.total = G.total := AmbientIsotopy.ext_stage fun t ⟨s, x⟩ => by
    rw [total_stage, total_stage, h]
  cases F
  cases G
  subst ht
  rfl

/-- Property: the members depend smoothly on the parameter, the time and the point together. -/
theorem contMDiff_member (F : AmbientIsotopyFamily J P I M) :
    ContMDiff (𝓘(ℝ, ℝ).prod (J.prod I)) I ∞
      fun p : ℝ × P × M => (F.member p.2.1).stage p.1 p.2.2 := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod I)) I ∞
      fun p : ℝ × P × M => (F.total.stage p.1 p.2).2 :=
    contMDiff_snd.comp F.total.contMDiff_stage
  exact h

/-- Property: diffeomorphisms `ψ s t` of `M` that depend smoothly on the parameter `s`, the time `t`
and the point, together with their inverses, and that are the identity at the time `0`, are the
stages of a family. -/
theorem exists_member_stage_eq (ψ : P → ℝ → M ≃ₘ⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod I)) I ∞ fun p : ℝ × P × M => ψ p.2.1 p.1 p.2.2)
    (hψ' : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod I)) I ∞
      fun p : ℝ × P × M => (ψ p.2.1 p.1).symm p.2.2)
    (h0 : ∀ s x, ψ s 0 x = x) :
    ∃ F : AmbientIsotopyFamily J P I M, ∀ s t, (F.member s).stage t = ψ s t := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod I)) J ∞ fun p : ℝ × P × M => p.2.1 :=
    contMDiff_fst.comp contMDiff_snd
  exact ⟨⟨
    { track :=
        { toFun := fun p => (p.1, p.2.1, ψ p.2.1 p.1 p.2.2)
          invFun := fun p => (p.1, p.2.1, (ψ p.2.1 p.1).symm p.2.2)
          left_inv := fun p => by simp
          right_inv := fun p => by simp
          contMDiff_toFun := contMDiff_fst.prodMk (hs.prodMk hψ)
          contMDiff_invFun := contMDiff_fst.prodMk (hs.prodMk hψ') }
      fst_track := fun _ => rfl
      track_zero := fun p => Prod.ext rfl (Prod.ext rfl (h0 p.1 p.2)) }, fun _ _ => rfl⟩,
    fun _ _ => Diffeomorph.ext fun _ => rfl⟩

end Published2.AmbientIsotopyFamilySanity
