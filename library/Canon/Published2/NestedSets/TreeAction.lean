/-
The action of a group on Dunwoody's tree of an invariant nested family of sets.
-/
import Canon.Published2.NestedSets.DualTree
import Mathlib.Algebra.Group.Action.Sum

/-!
# The action on Dunwoody's tree

A group that preserves a nested family of sets acts on its tree. A member is an oriented edge, and
its translate is the translated edge.

## Main definitions

* `Published2.NestedSets.IsNestedFamily.mulAction`: the action on the vertices of the tree.
* `Published2.NestedSets.IsNestedFamily.subdividedMulAction`: the action on the vertices of the
  barycentric subdivision.
-/

open scoped Pointwise

namespace Published2.NestedSets

variable {X G : Type*} [Group G] [MulAction G X] {E : Set (Set X)}

/-- The **action of the group on the vertices of Dunwoody's tree** of a nested family: `g` carries
the head of a member `A` to the head of `g • A`.

Original citation: Dunwoody, Accessibility and groups of cohomological dimension one.
See more: Lassonde, Splittings of Non-Finitely Generated Groups, arXiv:1105.5478, Section 3.4; Roller,
Poc Sets, Median Algebras and Group Actions, arXiv:1607.07747, Background and Motivation (after
Dunwoody, 1979) -/
@[reducible]
def IsNestedFamily.mulAction (hE : IsNestedFamily G E) : MulAction G (Vertex E) where
  smul g := Quot.map (fun A => ⟨g • (A : Set X), hE.smul_mem g A A.2⟩) fun A B h => by
    refine h.imp (fun h => by rw [h]) fun ⟨h, h'⟩ => ⟨?_, fun C hC h₁ h₂ => ?_⟩
    · rw [← Set.smul_set_compl]
      exact ⟨Set.smul_set_mono h.1, fun k => h.2 (Set.smul_set_subset_smul_set_iff.1 k)⟩
    · rw [← Set.smul_set_compl] at h₁ ⊢
      refine (h' _ (hE.smul_mem g⁻¹ C hC) (Set.subset_smul_set_iff.2 ?_)
        (Set.smul_set_subset_iff_subset_inv_smul_set.2 ?_)).imp ?_ ?_
      · rwa [inv_inv]
      · rwa [inv_inv]
      · exact fun k => (smul_inv_smul g C).symm.trans (congrArg (g • ·) k)
      · exact fun k => (smul_inv_smul g C).symm.trans (congrArg (g • ·) k)
  one_smul := by rintro ⟨A⟩; exact congrArg (Quot.mk _) (Subtype.ext (one_smul G (A : Set X)))
  mul_smul g h := by
    rintro ⟨A⟩; exact congrArg (Quot.mk _) (Subtype.ext (mul_smul g h (A : Set X)))

/-- The **action of the group on the vertices of the subdivision** of Dunwoody's tree of a nested
family: `g` carries the head of a member `A` to the head of `g • A`, and the edge made of `A` and
its complement to the edge made of `g • A` and its complement.

See more: standard textbooks -/
@[reducible]
def IsNestedFamily.subdividedMulAction (hE : IsNestedFamily G E) :
    MulAction G (Vertex E ⊕ Edge E) :=
  letI := hE.mulAction
  letI : MulAction G (Edge E) :=
    { smul := fun g e => ⟨e.1.map (g • ·), by
        obtain ⟨A, hA, h⟩ := e.2
        exact ⟨g • A, hE.smul_mem g A hA, by rw [h, Sym2.map_mk, Set.smul_set_compl]⟩⟩
      one_smul := fun e => Subtype.ext (by
        change e.1.map ((1 : G) • ·) = e.1
        simp)
      mul_smul := fun g h e => Subtype.ext (by
        change e.1.map ((g * h) • ·) = (e.1.map (h • ·)).map (g • ·)
        rw [Sym2.map_map]
        exact congrArg (fun k => e.1.map k) (funext (mul_smul g h))) }
  inferInstance

end Published2.NestedSets
