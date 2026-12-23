/-
The walls between two points of a simply connected covering.
-/
import Canon.Surface.ConjugacyProblem.Proofs.WallParity

/-!
# Walls between points

The walls of a two-sided family which have two points on different sides are finitely many.  They
satisfy the triangle inequality, deck transformations carry them to one another, and they are no
more than the times at which a path between the points is over the sets.  So a bound for some
deck transformations gives one, linear in the length, for their products.

## Main definitions

* `NormalSurfaces.Conjugacy.sepWalls F u v`: the walls between two points.

## Main results

* `NormalSurfaces.Conjugacy.encard_sepWalls_le`: the count by the times of a path.
* `NormalSurfaces.Conjugacy.ncard_sepWalls_prod_le`: the bound for products.
-/

noncomputable section

open Set Filter Topology Canon

namespace NormalSurfaces.Conjugacy

variable {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [T2Space X]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {F : TwoSidedFamily ι X E}

/-- The walls which have the two points on different sides. -/
def sepWalls (F : TwoSidedFamily ι X E) (u v : E) : Set F.Wall :=
  {D | F.configuration.side D u ≠ F.configuration.side D v}

/-- A wall between two points is between one of them and a third point. -/
theorem sepWalls_subset_union (u v w : E) :
    sepWalls F u w ⊆ sepWalls F u v ∪ sepWalls F v w := fun D hD => by
  by_cases h : F.configuration.side D u = F.configuration.side D v
  · exact .inr fun e => hD (h.trans e)
  · exact .inl h

/-- There are no walls between a point and itself. -/
theorem sepWalls_self (u : E) : sepWalls F u u = ∅ :=
  eq_empty_of_forall_notMem fun _ h => h rfl

/-- The order of the points does not matter. -/
theorem sepWalls_comm (u v : E) : sepWalls F u v = sepWalls F v u :=
  Set.ext fun _ => ne_comm

/-- Walls between two points are met by every path joining them. -/
theorem exists_time_of_mem_sepWalls {γ : ℝ → E} (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b)
    {D : F.Wall} (hD : D ∈ sepWalls F (γ a) (γ b)) : ∃ s ∈ Icc a b, γ s ∈ D.1.2 :=
  TwoSidedFamily.exists_mem_of_side_ne hγ hab hD

/-- **Walls between the ends of a path**, counted by its times over the sets of one index. -/
theorem encard_sepWalls_le [Subsingleton ι] {γ : ℝ → E} (hγ : Continuous γ) {a b : ℝ}
    (hab : a ≤ b) (i : ι) :
    (sepWalls F (γ a) (γ b)).encard ≤
      (Icc a b ∩ (fun s => F.proj (γ s)) ⁻¹' F.set i).encard := by
  choose! τ hτI hτ using fun D (hD : D ∈ sepWalls F (γ a) (γ b)) =>
    exists_time_of_mem_sepWalls hγ hab hD
  refine encard_le_encard_of_injOn (f := τ) (fun D hD => ⟨hτI D hD, ?_⟩)
    fun D hD V hV e => ?_
  · rw [mem_preimage, Subsingleton.elim i D.1.1]
    exact D.proj_mem (hτ D hD)
  · exact TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) (hτ D hD) (e ▸ hτ V hV)

variable [Finite ι]

/-- The walls between two points are finitely many. -/
theorem finite_sepWalls (u v : E) : (sepWalls F u v).Finite :=
  finite_setOf_side_ne_points u v

/-- The triangle inequality. -/
theorem ncard_sepWalls_le_add (u v w : E) :
    (sepWalls F u w).ncard ≤ (sepWalls F u v).ncard + (sepWalls F v w).ncard :=
  (ncard_le_ncard (sepWalls_subset_union u v w)
    ((finite_sepWalls u v).union (finite_sepWalls v w))).trans (ncard_union_le _ _)

omit [T2Space X] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [Finite ι] in
/-- Translating back undoes translating. -/
theorem moveWall_inv_moveWall (g : deckTransformations F.proj) (D : F.Wall) :
    moveWall g⁻¹ (moveWall g D) = D := by
  rw [← moveWall_mul, inv_mul_cancel, moveWall_one]

omit [Finite ι] in
/-- A wall between two points off it is carried between their translates. -/
theorem moveWall_mem_sepWalls (g : deckTransformations F.proj) {u v : E}
    (hu : F.proj u ∉ ⋃ i, F.set i) (hv : F.proj v ∉ ⋃ i, F.set i) {D : F.Wall}
    (hD : D ∈ sepWalls F u v) : moveWall g D ∈ sepWalls F (g • u) (g • v) := fun e => by
  refine hD ?_
  rwa [side_smul g fun h => hu (mem_iUnion.2 ⟨_, D.proj_mem h⟩),
    side_smul g fun h => hv (mem_iUnion.2 ⟨_, D.proj_mem h⟩)] at e

omit [Finite ι] in
/-- Translates of two points off the sets have the translates of the walls between them. -/
theorem image_moveWall_sepWalls (g : deckTransformations F.proj) {u v : E}
    (hu : F.proj u ∉ ⋃ i, F.set i) (hv : F.proj v ∉ ⋃ i, F.set i) :
    moveWall g '' sepWalls F u v = sepWalls F (g • u) (g • v) := by
  refine Subset.antisymm (image_subset_iff.2 fun D hD => moveWall_mem_sepWalls g hu hv hD)
    fun D hD => ⟨moveWall g⁻¹ D, ?_, ?_⟩
  · have h := moveWall_mem_sepWalls g⁻¹ (u := g • u) (v := g • v)
      (by rwa [show F.proj (g • u) = F.proj u from g.2 u])
      (by rwa [show F.proj (g • v) = F.proj v from g.2 v]) hD
    simpa only [inv_smul_smul] using h
  · rw [← moveWall_mul, mul_inv_cancel, moveWall_one]

omit [Finite ι] in
/-- Translating two points off the sets keeps the number of walls between them. -/
theorem ncard_sepWalls_smul (g : deckTransformations F.proj) {u v : E}
    (hu : F.proj u ∉ ⋃ i, F.set i) (hv : F.proj v ∉ ⋃ i, F.set i) :
    (sepWalls F (g • u) (g • v)).ncard = (sepWalls F u v).ncard := by
  rw [← image_moveWall_sepWalls g hu hv]
  exact ncard_image_of_injective _ (Function.LeftInverse.injective (moveWall_inv_moveWall g))

/-- **Products.**  If the members of a list move a point across at most `K` walls then their
product moves it across at most `K` times the length. -/
theorem ncard_sepWalls_prod_le {q : E} {K : ℕ} :
    ∀ (l : List (deckTransformations F.proj)),
      (∀ g ∈ l, ∀ u : deckTransformations F.proj,
        (sepWalls F (u • q) ((u * g) • q)).ncard ≤ K) →
      ∀ u : deckTransformations F.proj,
        (sepWalls F (u • q) ((u * l.prod) • q)).ncard ≤ l.length * K := by
  intro l
  induction l with
  | nil => intro _ u; simp [sepWalls_self]
  | cons g l ih =>
    intro hK u
    refine (ncard_sepWalls_le_add _ ((u * g) • q) _).trans ?_
    rw [List.prod_cons, List.length_cons, Nat.succ_mul, ← mul_assoc, add_comm (l.length * K)]
    exact Nat.add_le_add (hK g List.mem_cons_self u)
      (ih (fun h hh => hK h (List.mem_cons_of_mem g hh)) _)

end NormalSurfaces.Conjugacy

end
