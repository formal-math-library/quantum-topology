/-
The fundamental group of an infinite cyclic covering.
-/
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Topology.InfiniteCyclicCovering
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The fundamental group of an infinite cyclic covering

The fundamental group of the total space of a covering is a subgroup of the fundamental group of the
base.  For the infinite cyclic covering of a space whose first homology group is infinite cyclic,
such as the complement of a knot in the `3`-sphere, it is the commutator subgroup.

## Main definition

* `Published3.infiniteCyclicCoverGroupEquiv`: the fundamental group of the covering space as the
  commutator subgroup of the fundamental group of the base.
-/

namespace Published3

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E}

/-- A surjective homomorphism of a cyclic group onto the integers is injective. -/
private theorem injective_of_isCyclic {A : Type*} [CommGroup A] [IsCyclic A]
    {f : A →* Multiplicative ℤ} (hf : Function.Surjective f) : Function.Injective f := by
  obtain ⟨m, hm⟩ := IsCyclic.exists_generator (α := A)
  have hs : Function.Surjective (zpowersHom A m) := fun a => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hm a)
    exact ⟨Multiplicative.ofAdd k, hk⟩
  have hg : Function.Injective (MonoidHom.toAdditive (f.comp (zpowersHom A m))).toIntLinearMap :=
    OrzechProperty.injective_of_surjective_endomorphism _ (hf.comp hs)
  intro a b hab
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  exact congrArg (zpowersHom A m) (hg hab)

/-- If the abelianised fundamental group of the base is cyclic, the classes of the loops that lift
to loops of an infinite cyclic covering form the commutator subgroup. -/
theorem infiniteCyclicCover_range_map_eq (h : IsInfiniteCyclicCovering p t) (e : E)
    [IsCyclic (Abelianization (FundamentalGroup X (p e)))] :
    (FundamentalGroup.map ⟨p, h.1.continuous⟩ e).range =
      commutator (FundamentalGroup X (p e)) := by
  have := h.2.2.1
  let _ := t.zpowAddAction
  have hq : IsAddQuotientCoveringMap p ℤ :=
    h.1.isAddQuotientCoveringMap_zpow h.2.1 h.2.2.2.1 fun n hn => h.2.2.2.2 n e (by rw [hn]; rfl)
  let ψ : FundamentalGroup X (p e) →* Multiplicative ℤ :=
    (MulOpposite.opMulEquiv (M := Multiplicative ℤ)).symm.toMonoidHom.comp
      (hq.fundamentalGroupToMulOpposite ⟨e, rfl⟩)
  have hψ : Function.Surjective ψ :=
    MulOpposite.unop_surjective.comp (hq.fundamentalGroupToMulOpposite_surjective ⟨e, rfl⟩)
  have hlift : Function.Injective (Abelianization.lift ψ) :=
    injective_of_isCyclic fun a => (hψ a).imp' Abelianization.of fun g hg =>
      (Abelianization.lift_apply_of ψ g).trans hg
  have hker : ψ.ker = (FundamentalGroup.map ⟨p, h.1.continuous⟩ e).range := by
    have h1 : ψ.ker = (hq.fundamentalGroupToMulOpposite ⟨e, rfl⟩).ker :=
      Subgroup.ext fun γ => MulOpposite.unop_eq_one_iff _
    have h2 : FundamentalGroup.mapOfEq ⟨p, h.1.continuous⟩ (rfl : p e = p e) =
        FundamentalGroup.map ⟨p, h.1.continuous⟩ e := by
      ext γ
      rw [FundamentalGroup.mapOfEq_apply]
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
    rw [h1, hq.ker_fundamentalGroupToMulOpposite, hq.ker_monodromyPerm ⟨e, rfl⟩]
    exact congrArg MonoidHom.range h2
  rw [← hker, ← Abelianization.ker_of]
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← Abelianization.lift_apply_of ψ g,
    map_eq_one_iff _ hlift]

/-- **The fundamental group of an infinite cyclic covering** `p : E → X` of a space whose first
homology group, the abelianised fundamental group, is cyclic: the covering map induces an
isomorphism of the fundamental group of `E` onto the commutator subgroup of the fundamental group of
`X`.

See more: standard textbooks
Convention: the complement of a knot in the `3`-sphere is such a space `X`; for a general one the image is the kernel of the homomorphism onto the integers that belongs to the covering. -/
noncomputable def infiniteCyclicCoverGroupEquiv (h : IsInfiniteCyclicCovering p t) (e : E)
    [IsCyclic (Abelianization (FundamentalGroup X (p e)))] :
    FundamentalGroup E e ≃* commutator (FundamentalGroup X (p e)) :=
  (MonoidHom.ofInjective (f := FundamentalGroup.map ⟨p, h.1.continuous⟩ e)
    (h.1.injective_path_homotopic_map e e)).trans
      (MulEquiv.subgroupCongr (infiniteCyclicCover_range_map_eq h e))

end Published3
