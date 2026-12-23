import Canon.Published3.Knot.DoubleTwistGroup
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.CuspIndex

/-!
# The presentation of the group of a double twist knot

The diagram of the double twist knot `J(k, 2 n)` is the closure of a rational tangle.  Its group has
two generators and one relation, which says that two ends of the tangle have inverse meridians after
all half twists.  In other generators the relation is `wⁿ a = b wⁿ`, where `w` is the word of the
band of `k` half twists.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.relation_iff_halfTwist`
* `KashaevVolumeConjecture.DoubleTwist.isTwoBridgePair_of_relation`
-/

open Canon Canon.UnorientedVirtualTangleDiagram Published3

namespace KashaevVolumeConjecture.DoubleTwist

/-- An even number of half twists conjugates both meridians by the power of their product. -/
theorem halfTwist_two_mul_zpow_snd {G : Type*} [Group G] (m : ℤ) (x y : G) :
    ((halfTwist ^ (2 * m)) (x, y)).2 = (y * x) ^ m * y * (y * x) ^ (-m) := by
  have h2 : ∀ x y : G, (halfTwist ^ (2 : ℤ)) (x, y) =
      (y * x * x * (y * x)⁻¹, y * x * y * (y * x)⁻¹) := fun x y => by
    rw [zpow_ofNat, pow_two, Equiv.Perm.mul_apply]
    show (y * x * y⁻¹, y * x * y⁻¹ * y * (y * x * y⁻¹)⁻¹) = _
    congr 1 <;> group
  have hi : ∀ x y : G, (halfTwist ^ (-2 : ℤ)) (x, y) =
      ((y * x)⁻¹ * x * (y * x), (y * x)⁻¹ * y * (y * x)) := fun x y => by
    rw [zpow_neg, Equiv.Perm.inv_eq_iff_eq, h2]
    congr 1 <;> group
  induction m using Int.induction_on generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, h2, ih,
      show y * x * y * (y * x)⁻¹ * (y * x * x * (y * x)⁻¹) = y * x by group]
    generalize y * x = c
    group
  | pred m ih =>
    rw [mul_sub, mul_one, sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, hi, ih,
      show (y * x)⁻¹ * y * (y * x) * ((y * x)⁻¹ * x * (y * x)) = y * x by group]
    generalize y * x = c
    group

/-- The relation of the code of a double twist diagram in half twists. -/
theorem relation_iff_halfTwist {G : Type*} [Group G] (k n : ℤ) (u v : G) :
    UnorientedVirtualTangleDiagram.TwoBridgeRelation [0, k, -(2 * n)] (u, v) ↔
      ((halfTwist ^ k) (((halfTwist ^ (2 * n)) (u⁻¹, v)).2, v⁻¹)).2 = u⁻¹ := by
  have h : pairEnds true [0, k, -(2 * n)] (u, v) 3 =
      ((halfTwist ^ (- -k)) (((halfTwist ^ (- -(2 * n))) (u⁻¹, v)).2, v⁻¹)).2 := rfl
  rw [UnorientedVirtualTangleDiagram.TwoBridgeRelation, Links.TwoBridge.pairEnds_zero, h, neg_neg,
    neg_neg]

/-- The meridian after a band of `k` half twists, by the word of this band. -/
theorem halfTwist_zpow_snd {G : Type*} [Group G] (k : ℤ) (a b : G) :
    ((halfTwist ^ k) (b, a⁻¹)).2 = a⁻¹ * FreeGroup.lift ![a, b] (doubleTwistWord k) := by
  have h1 (m : ℤ) : (a⁻¹ * b) ^ m = a⁻¹ * (b * a⁻¹) ^ m * a := by
    have := conj_zpow (i := m) (a := a⁻¹) (b := b * a⁻¹)
    rwa [inv_inv, show a⁻¹ * (b * a⁻¹) * a = a⁻¹ * b by group] at this
  have h2 (m : ℤ) : (a⁻¹ * b) ^ (-m) = (b⁻¹ * a) ^ m := by
    rw [← inv_zpow', mul_inv_rev, inv_inv]
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · rw [halfTwist_two_mul_zpow_snd, lift_doubleTwistWord_even, h2, h1]
    group
  · have h3 : halfTwist (b, a⁻¹) = (a⁻¹, a⁻¹ * b * a) := by
      show (a⁻¹, a⁻¹ * b * a⁻¹⁻¹) = _
      rw [inv_inv]
    rw [zpow_add_one, Equiv.Perm.mul_apply, h3, halfTwist_two_mul_zpow_snd, mul_inv_cancel_right,
      lift_doubleTwistWord_odd, h2, h1]
    group

/-- **The presentation.** Two elements that generate a group with the relation of the code of a
double twist diagram give a pair of meridians with the relation `wⁿ a = b wⁿ`. -/
theorem isTwoBridgePair_of_relation {G : Type} [Group G] {k n : ℤ} {u v : G}
    (hcl : Subgroup.closure {u, v} = ⊤)
    (hrel : UnorientedVirtualTangleDiagram.TwoBridgeRelation [0, k, -(2 * n)] (u, v))
    (hlift : ∀ (H : Type) [Group H] (u' v' : H),
      UnorientedVirtualTangleDiagram.TwoBridgeRelation [0, k, -(2 * n)] (u', v') →
        ∃ φ : G →* H, φ u = u' ∧ φ v = v') :
    IsTwoBridgePair (doubleTwistWord k ^ n) v ((v * u⁻¹) ^ n * v * (v * u⁻¹) ^ (-n)) := by
  have h1 := (relation_iff_halfTwist k n u v).1 hrel
  rw [halfTwist_two_mul_zpow_snd, halfTwist_zpow_snd] at h1
  set w := v * u⁻¹ with hw
  set b := w ^ n * v * w ^ (-n) with hb
  have hW : FreeGroup.lift ![v, b] (doubleTwistWord k) = w := by
    rw [hw, ← h1, mul_inv_cancel_left]
  rw [Links.TwoBridge.isTwoBridgePair_iff_exists_lift]
  refine ⟨?_, ?_, fun H _ a' b' h => ?_⟩
  · have hwm : w ∈ Subgroup.closure {v, b} := by
      have h2 : w ∈ (FreeGroup.lift ![v, b]).range := ⟨_, hW⟩
      rwa [FreeGroup.range_lift_eq_closure, Matrix.range_cons, Matrix.range_cons,
        Matrix.range_empty, Set.union_empty, Set.singleton_union] at h2
    have hv : v ∈ Subgroup.closure {v, b} := Subgroup.subset_closure (by simp)
    rw [eq_top_iff, ← hcl, Subgroup.closure_le]
    refine Set.pair_subset ?_ hv
    have h3 : u = w⁻¹ * v := by rw [hw]; group
    exact h3 ▸ mul_mem (inv_mem hwm) hv
  · rw [Published3.TwoBridgeRelation, map_zpow, hW, hb]
    group
  · rw [Published3.TwoBridgeRelation, map_zpow] at h
    set w' := FreeGroup.lift ![a', b'] (doubleTwistWord k) with hw'
    obtain ⟨φ, hu, hv⟩ := hlift H (w'⁻¹ * a') a' ((relation_iff_halfTwist k n _ _).2 (by
      rw [halfTwist_two_mul_zpow_snd, show a' * (w'⁻¹ * a')⁻¹ = w' by group, h, zpow_neg,
        mul_inv_cancel_right, halfTwist_zpow_snd, ← hw']
      group))
    refine ⟨φ, hv, ?_⟩
    have h2 : φ w = w' := by
      rw [hw, map_mul, map_inv, hu, hv]
      group
    rw [hb, map_mul, map_mul, map_zpow, map_zpow, h2, hv, h, zpow_neg, mul_inv_cancel_right]

end KashaevVolumeConjecture.DoubleTwist
