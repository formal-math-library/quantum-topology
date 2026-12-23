import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Dehn twists and the action of homeomorphisms on homology

The Dehn twist of a Hausdorff space along an embedded annulus, and the action of the
homeomorphisms of a space on its integral singular homology.  The mapping class group and the
Torelli group of an oriented surface are `Surface.Mod` and `Surface.torelliGroup`; isotopy of
homeomorphisms is `Homeomorph.IsotopicB`.

## Main definitions

* `Homeomorph.dehnTwist`: the twist along an open embedding of `S¹ × ℝ`.
* `Homeomorph.homologyAction`: the homomorphism `f ↦ f_*` into the automorphisms of `H_n(S; ℤ)`.
-/

open CategoryTheory AlgebraicTopology Set Topology

universe u

noncomputable section

variable {S : Type u} [TopologicalSpace S]

namespace Homeomorph

/-- The model Dehn twist of the annulus `S¹ × ℝ` (`S¹ = ℝ/ℤ`): `(θ, t) ↦ (θ + clamp(t, 0, 1), t)`, a
full turn spread over `S¹ × [0, 1]` and the identity off it. It is the left (positive) twist for
the orientation pulled back along `(θ, t) ↦ eᵗ e^{2πiθ} ∈ ℂ`. -/
def annulusTwist : UnitAddCircle × ℝ ≃ₜ UnitAddCircle × ℝ where
  toFun p := (p.1 + ((max 0 (min p.2 1) : ℝ) : UnitAddCircle), p.2)
  invFun p := (p.1 - ((max 0 (min p.2 1) : ℝ) : UnitAddCircle), p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.add ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_const.max (continuous_snd.min continuous_const)))).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_const.max (continuous_snd.min continuous_const)))).prodMk continuous_snd

/-- Extension by the identity: a homeomorphism `φ` of `X` that is the identity off a compact set
`K`, transported along an open embedding `ψ : X → S` into a Hausdorff space, extended by the
identity off the image of `ψ` (the cut-and-reglue of the Dehn twist). -/
def extendOfIsOpenEmbedding [T2Space S] {X : Type*} [TopologicalSpace X] {ψ : X → S}
    (hψ : IsOpenEmbedding ψ) (φ : X ≃ₜ X) {K : Set X} (hK : IsCompact K)
    (hφ : ∀ p ∉ K, φ p = p) : S ≃ₜ S :=
  have key : ∀ χ : X ≃ₜ X, (∀ p ∉ K, χ p = p) →
      Continuous (Function.extend ψ (ψ ∘ χ) id) := by
    intro χ hχ
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : ∃ p, ψ p = x
    · obtain ⟨p, rfl⟩ := h
      rw [← hψ.continuousAt_iff,
        show Function.extend ψ (ψ ∘ χ) id ∘ ψ = ψ ∘ χ from
          funext fun p => hψ.injective.extend_apply _ _ p]
      exact (hψ.continuous.comp χ.continuous).continuousAt
    · have hx : x ∉ ψ '' K := fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
      refine continuousAt_id.congr ?_
      filter_upwards [(hK.image hψ.continuous).isClosed.isOpen_compl.mem_nhds hx] with y hy
      by_cases h' : ∃ p, ψ p = y
      · obtain ⟨p, rfl⟩ := h'
        rw [hψ.injective.extend_apply, Function.comp_apply,
          hχ p fun hp => hy ⟨p, hp, rfl⟩, id]
      · exact (Function.extend_apply' _ _ _ h').symm
  { toFun := Function.extend ψ (ψ ∘ φ) id
    invFun := Function.extend ψ (ψ ∘ φ.symm) id
    left_inv := fun x => by
      by_cases h : ∃ p, ψ p = x
      · obtain ⟨p, rfl⟩ := h
        simp [hψ.injective.extend_apply]
      · simp only [Function.extend_apply' _ _ _ h, id]
    right_inv := fun x => by
      by_cases h : ∃ p, ψ p = x
      · obtain ⟨p, rfl⟩ := h
        simp [hψ.injective.extend_apply]
      · simp only [Function.extend_apply' _ _ _ h, id]
    continuous_toFun := key φ hφ
    continuous_invFun := key φ.symm fun p hp => by
      conv_lhs => rw [← hφ p hp]
      exact φ.symm_apply_apply p }

/-- The (positive) Dehn twist `D_C` of a Hausdorff space `S` along an annulus `ψ : S¹ × ℝ → S`
(an open embedding, with core curve `C = ψ(S¹ × {½})`): cut along `C` and reglue after a full
turn, i.e. `ψ ∘ annulusTwist ∘ ψ⁻¹` on the image of `ψ` and the identity elsewhere. It is the
positive twist when `ψ` preserves orientation (see `annulusTwist`); its inverse is negative. -/
def dehnTwist [T2Space S] {ψ : UnitAddCircle × ℝ → S} (hψ : IsOpenEmbedding ψ) : S ≃ₜ S :=
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  extendOfIsOpenEmbedding hψ annulusTwist (isCompact_univ.prod isCompact_Icc) fun p hp => by
    obtain ⟨θ, t⟩ := p
    simp only [mem_prod, mem_univ, mem_Icc, true_and, not_and_or, not_le] at hp
    have h : ((max 0 (min t 1) : ℝ) : UnitAddCircle) = 0 := by
      rcases hp with ht | ht
      · rw [max_eq_left ((min_le_left _ _).trans ht.le), QuotientAddGroup.mk_zero]
      · rw [min_eq_right ht.le, max_eq_right zero_le_one, AddCircle.coe_period]
    change (_, t) = (θ, t)
    rw [h]
    simp

end Homeomorph

/-- Integral singular homology `H_n(S; ℤ)`, an abelian group (Mathlib's singular homology with
coefficients `ℤ` in `AddCommGrpCat`). -/
abbrev AlgebraicTopology.integralSingularHomology (n : ℕ) (S : Type u) [TopologicalSpace S] :
    AddCommGrpCat.{u} :=
  ((singularHomologyFunctor AddCommGrpCat.{u} n).obj (AddCommGrpCat.of (ULift.{u} ℤ))).obj
    (TopCat.of S)

/-- The action `f ↦ f_*` of homeomorphisms on `H_n(S; ℤ)`. -/
def Homeomorph.homologyAction (n : ℕ) : (S ≃ₜ S) →* Aut (integralSingularHomology n S) :=
  (Functor.mapAut _ _).comp
    { toFun := fun f => TopCat.isoOfHomeo (X := TopCat.of S) (Y := TopCat.of S) f
      map_one' := Iso.ext (by ext; rfl)
      map_mul' := fun _ _ => Iso.ext (by ext; rfl) }
