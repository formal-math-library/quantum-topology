/-
A representation onto the group of a closed hyperbolic manifold, identified through a model.
-/
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyIdentification.Hopfian
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyIdentification.Rigidity

/-!
# Representations onto the group of a closed manifold

Let two structures of finite volume live on one space and let a group map onto both groups, the
kernel of the second map inside that of the first.  The first map then factors through the second
by a surjection between isomorphic groups; finitely generated groups of Möbius transformations
are Hopfian, so it is an isomorphism, and by rigidity a conjugation.  A structure on a compact
space has finite volume.

## Main results

* `VolumeConjecture.Expansion.exists_conj_of_ker_le`
* `VolumeConjecture.Expansion.volume_ne_top_of_compactSpace`
-/

noncomputable section

open Set Topology MeasureTheory
open Hyperbolic
open scoped Pointwise

namespace VolumeConjecture.Expansion

open Canon.UpperHalfSpace3 (hyperbolicMeasure)

variable {X : Type*} [TopologicalSpace X]

/-- A complete structure on a compact space has finite volume. -/
theorem volume_ne_top_of_compactSpace [CompactSpace X] (S : CompleteStructure X) :
    S.volume ≠ ⊤ := by
  have hU := S.isUniformizingGroup
  have := hU.countable
  obtain ⟨D, hDm, hD⟩ := hU.exists_measurableSet_existsUnique
  have hfd : IsFundamentalDomain (otherGroup S.Γ) D hyperbolicMeasure :=
    .mk' hDm.nullMeasurableSet hD
  -- a closed ball meets every orbit
  have := hU.properlyDiscontinuous
  set q := fun x : Canon.UpperHalfSpace3 => S.otherHomeomorph.symm
    (Quotient.mk (MulAction.orbitRel (otherGroup S.Γ) Canon.UpperHalfSpace3) x)
  have hq : Function.Surjective q :=
    S.otherHomeomorph.symm.surjective.comp Quotient.mk_surjective
  have hqo : IsOpenMap q := S.otherHomeomorph.symm.isOpenMap.comp isOpenMap_quotient_mk'_mul
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ => q '' Metric.ball default (n : ℝ)) (fun n => hqo _ Metric.isOpen_ball)
    (fun x _ => by
      obtain ⟨y, rfl⟩ := hq x
      obtain ⟨n, hn⟩ := exists_nat_gt (dist y default)
      exact mem_iUnion.2 ⟨n, y, hn, rfl⟩)
  obtain ⟨N, hN⟩ := t.exists_le
  set K := Metric.closedBall (default : Canon.UpperHalfSpace3) (N : ℝ)
  have hK : D ⊆ ⋃ g : otherGroup S.Γ, g • K := fun x _ => by
    obtain ⟨n, hn, y, hy, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ (q x)))
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact (S.otherHomeomorph.symm.injective hyx))
    refine mem_iUnion.2 ⟨g⁻¹, mem_smul_set_iff_inv_smul_mem.2 ?_⟩
    rw [inv_inv, show g • x = y from hg]
    exact Metric.mem_closedBall.2 (hy.le.trans (Nat.cast_le.2 (hN n hn)))
  rw [S.volume_eq_hyperbolicMeasure hfd]
  refine ((measure_mono (subset_inter hK subset_rfl)).trans ?_ |>.trans_lt
    (Canon.UpperHalfSpace3.hyperbolicMeasure_ne_top_of_isCompact
      (isCompact_closedBall (default : Canon.UpperHalfSpace3) (N : ℝ))).lt_top).ne
  rw [iUnion_inter, hfd.measure_eq_tsum K]
  exact measure_iUnion_le _

/-- **A map onto the group of a structure, identified through a model.**  If a finitely generated
group maps onto the groups of two structures of finite volume on one space, the kernel of the
second map inside that of the first and the second group orientation preserving, then the first
map is conjugate to the second. -/
theorem exists_conj_of_ker_le (S S₁ : CompleteStructure X) (hS : S.volume ≠ ⊤)
    (hS₁ : S₁.volume ≠ ⊤) (h₁ : S₁.Γ ≤ orientationPreserving) {P : Type*} [Group P] [Group.FG P]
    (ρ : P →* S.Γ) (hρ : Function.Surjective ρ) (ρ₁ : P →* S₁.Γ)
    (hρ₁ : Function.Surjective ρ₁) (hker : ρ₁.ker ≤ ρ.ker) :
    ∃ h : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ x, (ρ x).1 = h * (ρ₁ x).1 * h⁻¹ := by
  set f : S₁.Γ →* S.Γ := MonoidHom.liftOfSurjective ρ₁ hρ₁ ⟨ρ, hker⟩
  have hf : ∀ x, f (ρ₁ x) = ρ x := MonoidHom.liftOfRightInverse_comp_apply ρ₁ _ _ ⟨ρ, hker⟩
  have hfs : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := hρ y
    exact ⟨ρ₁ x, hf x⟩
  obtain ⟨θ⟩ := S.isUniformizingGroup.nonempty_mulEquiv S₁.isUniformizingGroup
  let η : S.Γ ≃* S₁.Γ := ((otherGroupEquiv S.Γ).trans θ).trans (otherGroupEquiv S₁.Γ).symm
  have hfg : S₁.Γ.FG := (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective hρ₁)
  have hinj := SmallKnots.injective_of_surjective_of_le_orientationPreserving hfg h₁
    (f := η.toMonoidHom.comp f) (η.surjective.comp hfs)
  obtain ⟨h, hh⟩ := SmallKnots.exists_conj_of_mulEquiv S₁ S hS₁ hS
    (MulEquiv.ofBijective f ⟨fun a b e => hinj (congrArg η e), hfs⟩)
  exact ⟨h, fun x => by rw [← hf x]; exact hh (ρ₁ x)⟩

end VolumeConjecture.Expansion

end
