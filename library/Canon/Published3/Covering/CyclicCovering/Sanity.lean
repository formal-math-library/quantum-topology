import Canon.Lemmas.Covering.KernelCovering
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.Links3.Covering.DeckGroup
import Canon.Lemmas.Topology.CirclePower
import Canon.Published3.Covering.CyclicCovering
import Canon.Topology.InfiniteCyclicCovering
import Mathlib.RingTheory.IntegralDomain

/-!
# Checks of cyclic coverings

* `Published3.isCyclicCovering_pow`: the power maps of the circle.
* `Published3.isCyclicCovering_of_isQuotientCoveringMap`: free actions of cyclic groups.
* `Published3.isCyclicCovering_zero_iff`: the infinite cyclic coverings.
* `Published3.IsCyclicCovering.natCard_fibre`: the number of sheets.
* `Published3.exists_isCyclicCovering`, `Published3.IsCyclicCovering.nonempty_coveringIso`: a space
  whose first homology group is cyclic of order `n` has exactly one `n`-fold cyclic covering.
* `Published3.not_isCyclicCovering_bool`: two copies of a point are not a cyclic covering of it.
* `Published3.not_isCyclicCovering_torusSquare`: a connected regular covering that is not cyclic.
-/

namespace Published3

open TopologicalSpace

universe u

section General

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **Example.**  The quotient of a path-connected space by a free action of a cyclic group, if it
is a quotient covering map, is a cyclic covering, and the order of the group is the number of
sheets. -/
theorem isCyclicCovering_of_isQuotientCoveringMap {G : Type*} [Group G] [MulAction G E]
    [IsCyclic G] [PathConnectedSpace E] (hp : IsQuotientCoveringMap p G) :
    IsCyclicCovering p (Nat.card G) where
  toIsNormalCovering := isNormalCovering_of_isQuotientCoveringMap hp
  surjective := hp.surjective
  pathConnectedSpace := inferInstance
  isCyclic := isCyclic_of_surjective (deckMulEquiv hp) (deckMulEquiv hp).surjective
  natCard := Nat.card_congr (deckMulEquiv hp).symm.toEquiv

/-- **Property.**  An `n`-fold cyclic covering has `n` sheets. -/
theorem IsCyclicCovering.natCard_fibre {n : ℕ} (hp : IsCyclicCovering p n) (x : X) :
    Nat.card (p ⁻¹' {x}) = n := by
  have := hp.pathConnectedSpace
  exact (natCard_fibre_eq hp.toIsNormalCovering hp.surjective x).trans hp.natCard

/-- **The infinite case.**  The cyclic coverings with the number `0` are the infinite cyclic
coverings. -/
theorem isCyclicCovering_zero_iff :
    IsCyclicCovering p 0 ↔ ∃ t : E ≃ₜ E, IsInfiniteCyclicCovering p t := by
  constructor
  · intro h
    have := h.pathConnectedSpace
    obtain ⟨g, hg⟩ := h.isCyclic.exists_generator
    have hrig : ∀ (f : deckTransformations p) (e : E), f.1 e = e → f = 1 := fun f e he =>
      Subtype.ext (h.isCoveringMap.eq_one_of_apply_eq (congrFun f.2) he)
    refine ⟨g.1, h.isCoveringMap, h.surjective, h.pathConnectedSpace,
      fun e e' => ⟨fun he => ?_, ?_⟩, fun k e he => ?_⟩
    · obtain ⟨f, hf, hfe⟩ := h.exists_deck e e' he
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨f, hf⟩)
      refine ⟨k, ?_⟩
      rw [← Subgroup.coe_zpow, hk]
      exact hfe
    · rintro ⟨k, rfl⟩
      rw [← Subgroup.coe_zpow]
      exact (congrFun (g ^ k).2 e).symm
    · rw [← Subgroup.coe_zpow] at he
      have hk := orderOf_dvd_iff_zpow_eq_one.2 (hrig _ e he)
      rwa [orderOf_eq_card_of_forall_mem_zpowers hg, h.natCard, Nat.cast_zero, zero_dvd_iff] at hk
  · rintro ⟨t, hp, hs, hE, hfib, hfree⟩
    obtain ⟨e⟩ := hE.nonempty
    let _ := t.zpowAddAction
    have hq := (hp.isAddQuotientCoveringMap_zpow hs hfib fun k hk =>
      hfree k e (by rw [hk]; rfl)).toMultiplicative
    have h := isCyclicCovering_of_isQuotientCoveringMap hq
    rwa [Nat.card_eq_zero_of_infinite] at h

end General

section Homology

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- **Existence.**  A space whose first homology group, the abelianised fundamental group, is cyclic
of order `n` has an `n`-fold cyclic covering. -/
theorem exists_isCyclicCovering [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (x : X)
    [IsCyclic (Abelianization (FundamentalGroup X x))]
    (hn : Nat.card (Abelianization (FundamentalGroup X x)) = n) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X), IsCyclicCovering p n := by
  obtain ⟨E, _, _, p, hp, -, -, -, _, -⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroup_mulEquiv_ker hX x
      (Abelianization.of (G := FundamentalGroup X x)) (QuotientGroup.mk'_surjective _)
  exact ⟨E, _, p, hn ▸ isCyclicCovering_of_isQuotientCoveringMap hp⟩

/-- **Property.**  If the first homology group of the base is finite of order `n`, the loops of the
base that lift to loops of an `n`-fold cyclic covering form the commutator subgroup. -/
theorem IsCyclicCovering.range_mapOfEq {E : Type*} [TopologicalSpace E] {p : E → X}
    (hp : IsCyclicCovering p n) (hn0 : n ≠ 0) {x : X}
    (hn : Nat.card (Abelianization (FundamentalGroup X x)) = n) (e : p ⁻¹' {x}) :
    (FundamentalGroup.mapOfEq ⟨p, hp.isCoveringMap.continuous⟩ e.2).range =
      commutator (FundamentalGroup X x) := by
  have := hp.pathConnectedSpace
  have := hp.isCyclic
  have h1 := commutator_le_range hp.toIsNormalCovering hp.surjective
    (fun f g => (IsCyclic.commGroup (α := deckTransformations p)).mul_comm f g) e
  have h2 := (hp.isCoveringMap.natCard_fiber_eq_index_range_mapOfEq e).symm.trans
    (hp.natCard_fibre x)
  refine le_antisymm (Subgroup.relIndex_eq_one.1 ?_) h1
  have h3 := Subgroup.relIndex_mul_index h1
  rw [h2, show (commutator (FundamentalGroup X x)).index = n from hn] at h3
  exact (Nat.mul_eq_right hn0).1 h3

/-- **Uniqueness.**  Two `n`-fold cyclic coverings of a space whose first homology group is finite
of order `n` are isomorphic. -/
theorem IsCyclicCovering.nonempty_coveringIso [LocallyPathConnectedSpace X] {E E' : Type*}
    [TopologicalSpace E] [TopologicalSpace E'] {p : E → X} {p' : E' → X} (hp : IsCyclicCovering p n)
    (hp' : IsCyclicCovering p' n) (hn0 : n ≠ 0) (x : X)
    (hn : Nat.card (Abelianization (FundamentalGroup X x)) = n) : Nonempty (CoveringIso p p') := by
  obtain ⟨e, he⟩ := hp.surjective x
  obtain ⟨e', he'⟩ := hp'.surjective x
  have := hp.pathConnectedSpace
  have := hp'.pathConnectedSpace
  have := hp.isCoveringMap.locallyPathConnectedSpace
  have := hp'.isCoveringMap.locallyPathConnectedSpace
  obtain ⟨φ, hφ, -⟩ := hp.isCoveringMap.exists_homeomorph_of_range_eq hp'.isCoveringMap
    (⟨e, he⟩ : p ⁻¹' {x}) ⟨e', he'⟩
    ((hp.range_mapOfEq hn0 hn _).trans (hp'.range_mapOfEq hn0 hn _).symm)
  exact ⟨⟨φ, hφ⟩⟩

end Homology

section Examples

/-- **Example.**  The power map `z ↦ zⁿ` of the circle is an `n`-fold cyclic covering for `n ≥ 1`.
-/
theorem isCyclicCovering_pow (n : ℕ) [NeZero n] : IsCyclicCovering (fun z : Circle => z ^ n) n := by
  have hn : Nat.card (powMonoidHom (α := Circle) n).ker = n :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun z => by simp [MonoidHom.mem_ker])).trans
      (Circle.card_zpow_preimage (NeZero.pos n) 1)
  have : Finite (powMonoidHom (α := Circle) n).ker :=
    Nat.finite_of_card_ne_zero (hn.symm ▸ NeZero.ne n)
  have : IsCyclic (powMonoidHom (α := Circle) n).ker := isCyclic_of_injective_ringHom
    (Circle.coeHom.comp (Subgroup.subtype _)) (Circle.coe_injective.comp Subtype.val_injective)
  have h := isCyclicCovering_of_isQuotientCoveringMap (Circle.isQuotientCoveringMap_npow n)
  rwa [hn] at h

/-- **Non-example.**  Two copies of a point, with their exchange, are not a cyclic covering of the
point: the total space is not connected. -/
theorem not_isCyclicCovering_bool (n : ℕ) : ¬IsCyclicCovering (fun _ : Bool => ()) n := fun h => by
  have := h.pathConnectedSpace
  exact Bool.noConfusion (isPreconnected_univ.subsingleton (Set.mem_univ true) (Set.mem_univ false))

/-- **Non-example.**  The covering `(z, w) ↦ (z², w²)` of the torus is connected and regular with
four sheets, but it is not cyclic. -/
theorem not_isCyclicCovering_torusSquare (n : ℕ) : ¬IsCyclicCovering torusSquare n :=
  fun h => not_isCyclic_deck_torusSquare h.isCyclic

end Examples

end Published3
