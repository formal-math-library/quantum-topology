/-
Homomorphisms out of Milnor's reduced free groups.
-/
import Canon.GroupTheory.ReducedFreeGroup
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Homomorphisms out of reduced free groups

In Milnor's reduced free group every generator commutes with all its conjugates. A homomorphism out
of it is the same as a family of elements with this property. Maps between the sets of generators,
and leaving out a generator, give the homomorphisms that are used for links.

## Main definitions

* `Published2.ReducedFreeGroup.lift f hf`: the homomorphism with given values on the generators.
* `Published2.ReducedFreeGroup.map f`: the homomorphism of a map between sets of generators.
* `Published2.ReducedFreeGroup.delete k`: the homomorphism that deletes the `k`-th generator.
-/

noncomputable section

namespace Published2.ReducedFreeGroup

variable {α β G : Type*} [Group G]

/-- The **universal property** of the reduced free group: elements `f i` of a group, each of which
commutes with all its conjugates in the subgroup that they generate, are the images of the
generators under a homomorphism.

Original citation: Milnor, Link groups.
See more: Darné, Milnor invariants of braids and welded braids up to homotopy, Notation 1.1, Definition
1.2 (after Milnor, 1954) -/
def lift (f : α → G)
    (hf : ∀ i, ∀ g ∈ Subgroup.closure (Set.range f), Commute (f i) (g * f i * g⁻¹)) :
    ReducedFreeGroup α →* G :=
  QuotientGroup.lift _ (FreeGroup.lift f) <| Subgroup.normalClosure_le_normal <| by
    rintro _ ⟨⟨i, g⟩, rfl⟩
    have hg : FreeGroup.lift f g ∈ Subgroup.closure (Set.range f) :=
      FreeGroup.range_lift_eq_closure (f := f) ▸ MonoidHom.mem_range.2 ⟨g, rfl⟩
    simpa [MonoidHom.mem_ker, map_commutatorElement] using (hf i _ hg).commutator_eq

/-- In the reduced free group the generators commute with their conjugates. -/
private theorem commute_mk_of (i : α) (a : ReducedFreeGroup α) :
    Commute (ReducedFreeGroup.mk α (.of i)) (a * ReducedFreeGroup.mk α (.of i) * a⁻¹) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
  refine commutatorElement_eq_one_iff_commute.1 ((QuotientGroup.eq_one_iff _).2 ?_)
  exact Subgroup.subset_normalClosure ⟨(i, g), rfl⟩

/-- A map `f` between sets of generators induces a homomorphism between the reduced free groups: it
sends the generator `i` to the generator `f i`.

Original citation: Milnor, Link groups.
See more: Darné, Milnor invariants of braids and welded braids up to homotopy, Notation 1.1, Definition
1.2 (after Milnor, 1954)
Convention: the map need not be injective. -/
def map (f : α → β) : ReducedFreeGroup α →* ReducedFreeGroup β :=
  lift (fun i => ReducedFreeGroup.mk β (.of (f i))) fun i g _ => commute_mk_of (f i) g

/-- **Deleting a generator** of the reduced free group on `n + 1` generators: the `k`-th generator
goes to `1` and the others go, in order, to the generators of the reduced free group on `n`
generators. For links it forgets the `k`-th component.

See more: Habegger and Lin, The classification of links up to link-homotopy, Section 1 -/
def delete {n : ℕ} (k : Fin (n + 1)) :
    ReducedFreeGroup (Fin (n + 1)) →* ReducedFreeGroup (Fin n) :=
  lift (k.insertNth 1 fun i => ReducedFreeGroup.mk (Fin n) (.of i)) fun i g _ => by
    induction i using k.succAboveCases with
    | x => simp
    | p i => simpa using commute_mk_of i g

end Published2.ReducedFreeGroup

end
