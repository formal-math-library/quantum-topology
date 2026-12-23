/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.Homological.Config.Connected

/-!
# Lawrence's covering spaces and the lifts of homeomorphisms

For a finite set `P` of punctures in the unit disc and a number `k`, the space of unordered
`k`-tuples of distinct points of the punctured disc has a covering space with the group `ℤ²`: one
exponent counts the turns of the points about the punctures, the other their exchanges.  A
homeomorphism of the disc that fixes the boundary and permutes the punctures moves the tuples, and
its lift to the covering space is pinned down at a tuple of boundary points.  The lifts are the
action of the braid group behind the homological representations of Lawrence and Bigelow.

## Main definitions

* `Published3.LawrenceCover P k`: the covering space.
* `Published3.LawrenceCover.lift c h`: the lift of a homeomorphism `h` that fixes a point `c` above
  a tuple of boundary points.
-/

namespace Published3

open Set Metric Function Braid

variable (P : Finset (ball (0 : ℂ) 1)) (k : ℕ)

/-- The two functions whose logarithms make the covering space: the first turns with the winding of
the points about the punctures, the second with their winding about each other. -/
noncomputable abbrev LawrenceCover.turnFun : Fin 2 → Config.Space P k → ℂ :=
  Config.funs

/-- The covering space, with the group `ℤ²`, of the space of unordered `k`-tuples of distinct
points of the unit disc away from the finite set `P` of punctures: a point is a tuple `{x_i}` with
a logarithm of `∏_i ∏_{p ∈ P} (x_i - p)` and a logarithm of `∏_{i < j} (x_i - x_j) ^ 2`.  A closed
path of tuples lifts to a path that adds `2 π i a` to the first and `2 π i b` to the second, where
`a` is the total number of turns of the points about the punctures and `b` is twice the number of
their turns about each other.

See more: jackson-kerler-lkb-representations-braid p.4
See more: bigelow-homological-definition-jones p.4
Convention: the plane with holes is the closed unit disc without the punctures, and `b` counts a counterclockwise exchange of two points as `1`; where there are too few punctures or points for all exponents to occur, this is still the covering with group `ℤ²`, then not connected. -/
abbrev LawrenceCover : Type :=
  LogCover.Total (LawrenceCover.turnFun P k)

namespace LawrenceCover

/-- A point of the covering space above a tuple of points of the boundary circle, the choice that
fixes the lifts. -/
abbrev BasePoint : Type :=
  {x : LawrenceCover P k // ∃ w : Config.Tuples P k,
    (∀ i, ‖Config.point w i‖ = 1) ∧ LogCover.proj x = UnorderedConfigurationSpace.mk w}

variable {P k} (c : BasePoint P k)

/-- A self-map `F` of the covering space is the lift of `h` that fixes `c`: it is continuous, lies
above the action of `h` on tuples, commutes with the covering transformations and fixes `c`. -/
def IsLift (h : discHomeoGroup P) (F : LawrenceCover P k → LawrenceCover P k) : Prop :=
  Continuous F ∧ (∀ x, LogCover.proj (F x) = Config.mapFun h (LogCover.proj x)) ∧
    (∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x)) ∧ F c.1 = c.1

/-- Every homeomorphism of the punctured disc has exactly one lift. -/
theorem existsUnique_isLift (h : discHomeoGroup P) : ∃! F, IsLift c h F := by
  obtain ⟨w, hw, hc⟩ := c.2
  obtain ⟨F, hF⟩ := Config.exists_lift h (x₀ := c.1)
    (by rw [hc]; exact Config.mapFun_of_norm_eq_one h w hw)
  exact ⟨F, hF, fun G hG => Config.lift_unique hG.1 hF.1
    (fun x => (hG.2.1 x).trans (hF.2.1 x).symm) hG.2.2.1 hF.2.2.1 (hG.2.2.2.trans hF.2.2.2.symm)⟩

/-- The lift as a map. -/
noncomputable def liftFun (h : discHomeoGroup P) : LawrenceCover P k → LawrenceCover P k :=
  (existsUnique_isLift c h).choose

/-- It is the lift. -/
theorem isLift_liftFun (h : discHomeoGroup P) : IsLift c h (liftFun c h) :=
  (existsUnique_isLift c h).choose_spec.1

/-- A lift is the map `liftFun`. -/
theorem IsLift.eq {c : BasePoint P k} {h : discHomeoGroup P}
    {F : LawrenceCover P k → LawrenceCover P k} (hF : IsLift c h F) : F = liftFun c h :=
  (existsUnique_isLift c h).choose_spec.2 F hF

/-- The lift of the identity is the identity. -/
theorem liftFun_one (x : LawrenceCover P k) : liftFun c 1 x = x :=
  (congrFun (IsLift.eq (c := c) (h := 1) (F := id)
    ⟨continuous_id, fun _ => (Config.mapFun_one _).symm, fun _ _ => rfl, rfl⟩) x).symm

/-- The lift of a product is the composite of the lifts. -/
theorem liftFun_mul (h g : discHomeoGroup P) (x : LawrenceCover P k) :
    liftFun c (h * g) x = liftFun c h (liftFun c g x) := by
  have hh := isLift_liftFun c h
  have hg := isLift_liftFun c g
  refine (congrFun (IsLift.eq (c := c) (h := h * g) (F := liftFun c h ∘ liftFun c g)
    ⟨hh.1.comp hg.1, fun y => ?_, fun a y => ?_, ?_⟩) x).symm
  · rw [comp_apply, hh.2.1, hg.2.1, Config.mapFun_mul]
  · rw [comp_apply, hg.2.2.1, hh.2.2.1, comp_apply]
  · rw [comp_apply, hg.2.2.2, hh.2.2.2]

/-- The lift to the covering space of the action on tuples of a homeomorphism `h` of the disc that
fixes the boundary circle and permutes the punctures: the one continuous map above that action that
commutes with the covering transformations and fixes a chosen point `c` above a tuple of boundary
points.  For `h` the half twist of two neighbouring punctures it is the action of a standard
generator of the braid group.

See more: bigelow-homological-definition-jones p.5
Convention: the tuple below `c` may lie anywhere on the boundary circle, not only in its lower half; commuting with the covering transformations is asked besides fixing `c`, as it pins the lift down also when the covering space is not connected. -/
noncomputable def lift (h : discHomeoGroup P) : LawrenceCover P k ≃ₜ LawrenceCover P k where
  toFun := liftFun c h
  invFun := liftFun c h⁻¹
  left_inv x := by rw [← liftFun_mul, inv_mul_cancel, liftFun_one]
  right_inv x := by rw [← liftFun_mul, mul_inv_cancel, liftFun_one]
  continuous_toFun := (isLift_liftFun c h).1
  continuous_invFun := (isLift_liftFun c h⁻¹).1

end LawrenceCover

end Published3
