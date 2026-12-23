/-
A gluing through a surface with a band attached.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.BandPush
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.PairStandard
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.Plug
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.PushedGluing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.SwapGluing

/-!
# Attaching a band at either glued circle

Let `S` have two circles glued.  The surface with a separate band has two gluings which give `S`
back, one with the band at either circle.  Followed by the gluing of `S` they give one square,
which commutes after the gluing of `S` on one side is pushed by an isotopy of the glued surface
fixing its discs.

## Main results

* `BordismPresentation.ModularFunctor.exists_attachedSphere`.
-/

open scoped Topology unitInterval
open BordismB BordismB.ParametrizedSurface BordismB.StereoSphere Metric Set Function Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index}

/-- **A sphere with two holes attached at either glued circle.**  The surface with the sphere has
gluings of the first hole to `a` and of the second to `b` which both give the surface back, and
the square of gluings commutes once the gluing is pushed by an isotopy which fixes the discs. -/
theorem exists_attachedSphere (G : Gluing S a b T) :
    ∃ (R U : ParametrizedSurface) (P : Union S R U) (Q : StandardSphere R 2)
      (G₁ : Gluing U (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inr (Q.order 0))) S)
      (G₂ : Gluing U (P.indexEquiv.symm (.inr (Q.order 1))) (P.indexEquiv.symm (.inl b)) S)
      (G' : Gluing S a b T) (H : C(I × T.surface.carrier, T.surface.carrier)),
      G₁.keep a = P.indexEquiv.symm (.inr (Q.order 1)) ∧
      G₁.keep b = P.indexEquiv.symm (.inl b) ∧
      (∀ j, j ≠ a → j ≠ b → G₁.keep j = P.indexEquiv.symm (.inl j)) ∧
      G₂.keep a = P.indexEquiv.symm (.inl a) ∧
      G₂.keep b = P.indexEquiv.symm (.inr (Q.order 0)) ∧
      (∀ j, j ≠ a → j ≠ b → G₂.keep j = P.indexEquiv.symm (.inl j)) ∧
      G'.keep = G.keep ∧ (∀ s, Bijective fun y => H (s, y)) ∧ (∀ y, H (0, y) = y) ∧
      (∀ s j z, z ∈ closedBall (0 : ℂ) 1 → H (s, T.disc j z) = T.disc j z) ∧
      (∀ x ∈ S.body, G'.toFun x = H (1, G.toFun x)) ∧
      ∀ x ∈ U.body, G.toFun (G₁.toFun x) = G'.toFun (G₂.toFun x) := by
  obtain ⟨D, hD, hDe, hDd⟩ := exists_extendedDiscs S
  let H : C(I × T.surface.carrier, T.surface.carrier) :=
    ⟨bandPush G D, continuous_bandPush G D hD hDe hDd⟩
  have hH : ∀ s, Bijective fun y => H (s, y) := bijective_bandPush G D hD hDe hDd
  have hcap : ∀ s j z, z ∈ closedBall (0 : ℂ) 1 → H (s, T.disc j z) = T.disc j z :=
    fun s j z hz => bandPush_disc G D hD hDe hDd s j hz
  have he₁ : IsDiscHomeo (S := pairSphere) (T := pairSphere) (_root_.Equiv.refl _)
      (Homeomorph.refl S2) := isDiscHomeo_refl
  refine ⟨pairSphere, bandUnion S, bandUnionSplit S, pairStandard,
    plugGluing hD hDe hDd a he₁, swapGluing (plugGluing hD hDe hDd b isDiscHomeo_pairFlip),
    pushedGluing G H hH (bandPush_zero G D hD hDe hDd) hcap, H,
    if_pos rfl, if_neg G.ne.symm, fun j hja _ => if_neg hja, if_neg G.ne,
    if_pos rfl, fun j _ hjb => if_neg hjb, rfl, hH, bandPush_zero G D hD hDe hDd, hcap,
    fun x _ => rfl, ?_⟩
  intro x hx
  show G.toFun (plugMap (hD a) (Homeomorph.refl S2) x) =
    bandPush G D (1, G.toFun (plugMap (hD b) pairFlip x))
  rcases x with x | p
  · rw [plugMap_inl, plugMap_inl]
    have hx' := inl_mem_body_surfaceSum.1 hx
    by_cases ha : x ∈ range (D a)
    · obtain ⟨z, rfl⟩ := ha
      have hz := one_le_norm_of_mem_body (hDe a) hx'
      have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hz)
      have hz' : 1 ≤ ‖squeezeFactor ‖z‖ • z‖ :=
        le_trans (by norm_num) (sixteen_le_norm_squeeze hz)
      rw [squeezeHomeo_of_notMem (hD b) (disjoint_left.1 (hDd G.ne) (mem_range_self z)),
        squeezeHomeo_apply, ← seamPlane_of_one_le G D hz, bandPush_seamPlane G D hD hDe hDd 1 hz0,
        Icc.coe_one, radialMove_one, bandFactor_of_one_le hz, seamPlane_of_one_le G D hz']
    by_cases hb : x ∈ range (D b)
    · obtain ⟨u, rfl⟩ := hb
      have hu := one_le_norm_of_mem_body (hDe b) hx'
      have hu0 : u ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hu)
      rw [squeezeHomeo_of_notMem (hD a) ha, squeezeHomeo_apply]
      set s := squeezeFactor ‖u‖ with hs
      have hs0 : 0 < s := zero_lt_one.trans_le (one_le_squeezeFactor _)
      set ζ : ℂ := -1 / (s • u) with hζ
      have hζ0 : ζ ≠ 0 := div_ne_zero (by norm_num) (smul_ne_zero hs0.ne' hu0)
      have hn : ‖ζ‖ = (‖u‖ * s)⁻¹ := by
        rw [hζ, norm_neg_one_div, norm_smul, Real.norm_of_nonneg hs0.le, mul_comm]
      have hle : ‖ζ‖ ≤ 1 := hn ▸ inv_le_one_of_one_le₀
        (one_le_mul_of_one_le_of_one_le hu (one_le_squeezeFactor _))
      have hle' : ‖-1 / u‖ ≤ 1 := norm_neg_one_div u ▸ inv_le_one_of_one_le₀ hu
      have e1 : s • u = -1 / ζ := by
        rw [hζ]
        field_simp
      have e2 : bandFactor ‖ζ‖ • ζ = -1 / u := by
        rw [hn, hs, bandFactor_inv hu, ← hs, hζ, Complex.real_smul, Complex.real_smul]
        have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
        field_simp
      rw [e1, ← seamPlane_of_le_one G D hD hDe hDd hle hζ0,
        bandPush_seamPlane G D hD hDe hDd 1 hζ0, Icc.coe_one, radialMove_one, e2,
        seamPlane_of_le_one G D hD hDe hDd hle' (div_ne_zero (by norm_num) hu0)]
      congr 2
      field_simp
    rw [squeezeHomeo_of_notMem (hD a) ha, squeezeHomeo_of_notMem (hD b) hb,
      bandPush_toFun_of_notMem G D hD hDe hDd 1 hx' (fun h => ha (image_subset_range _ _ h))
        fun h => hb (image_subset_range _ _ h)]
  · obtain ⟨z, hz, hpz⟩ := mem_body_pairSphere.1 (inr_mem_body_surfaceSum.1 hx)
    have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hz.1)
    have e1 : plugMap (hD a) (Homeomorph.refl S2) (.inr p) = D a z :=
      plugMap_inr_of_eq (hD a) _ hpz
    have e2 : plugMap (hD b) pairFlip (.inr p) = D b (-16 / z) :=
      plugMap_inr_of_eq (hD b) _ ((pairFlip_pairPoint hz0).symm.trans (congrArg pairFlip hpz))
    have hn : ‖z / 16‖ = ‖z‖ / 16 := by simp
    have h16 : ‖z / 16‖ ∈ Icc (1 / 16 : ℝ) 1 := by
      rw [hn]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hz16 : z / 16 ≠ 0 := div_ne_zero hz0 (by norm_num)
    refine (congrArg G.toFun e1).trans (Eq.trans ?_
      (congrArg (fun y => bandPush G D (1, G.toFun y)) e2).symm)
    rw [show -16 / z = -1 / (z / 16) by field_simp,
      ← seamPlane_of_le_one G D hD hDe hDd h16.2 hz16, bandPush_one_of_mem G D hD hDe hDd h16,
      show (16 : ℝ) • (z / 16) = z by rw [Complex.real_smul]; push_cast; ring,
      seamPlane_of_one_le G D hz.1]

end BordismPresentation.ModularFunctor

end
