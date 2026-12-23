/-
Tests for `Canon.Published2.NestedSets.TreeAction`: the action of a group on Dunwoody's tree.
-/
import Canon.Published2.NestedSets.DualTree.Sanity
import Canon.Published2.NestedSets.TreeAction

/-!
# Tests for the action on Dunwoody's tree

* The group acts by automorphisms of the tree and of its subdivision.
* On the line of the half-lines of the integers, a translation acts as a translation, and on its
  subdivision it carries the midpoint of an edge to the midpoint of the translated edge.
-/

namespace Published2.NestedSets.Sanity

open Set
open scoped Pointwise

variable {X G : Type*} [Group G] [MulAction G X] {E : Set (Set X)}

/-- The group carries the head of a member to the head of its translate. -/
theorem smul_head (hE : IsNestedFamily G E) (g : G) (A : E) :
    hE.mulAction.smul g (head E A) = head E ⟨g • (A : Set X), hE.smul_mem g A A.2⟩ :=
  rfl

/-- The group acts on the tree by automorphisms. -/
theorem adj_smul_iff (hE : IsNestedFamily G E) (g : G) (v w : Vertex E) :
    (tree E).Adj (hE.mulAction.smul g v) (hE.mulAction.smul g w) ↔ (tree E).Adj v w := by
  let := hE.mulAction
  have key : ∀ (g : G) (v w : Vertex E), (tree E).Adj v w → (tree E).Adj (g • v) (g • w) := by
    rintro g _ _ ⟨-, A, B, h, rfl, rfl⟩
    exact hE.adj_head (A := ⟨g • (A : Set X), hE.smul_mem g A A.2⟩)
      (B := ⟨g • (B : Set X), hE.smul_mem g B B.2⟩)
      ((congrArg (g • ·) h).trans smul_set_compl)
  refine ⟨fun h => ?_, key g v w⟩
  have h := key g⁻¹ _ _ h
  rwa [show g⁻¹ • hE.mulAction.smul g v = v from inv_smul_smul g v,
    show g⁻¹ • hE.mulAction.smul g w = w from inv_smul_smul g w] at h

/-- On the vertices of the subdivision that are vertices of the tree, the group acts as on the
tree. -/
theorem smul_inl (hE : IsNestedFamily G E) (g : G) (v : Vertex E) :
    hE.subdividedMulAction.smul g (Sum.inl v) = Sum.inl (hE.mulAction.smul g v) :=
  rfl

/-- On the vertices of the subdivision that are edges of the tree, the group acts by its action on
the members. -/
theorem smul_inr (hE : IsNestedFamily G E) (g : G) (A : E) :
    hE.subdividedMulAction.smul g (Sum.inr ⟨s((A : Set X), (A : Set X)ᶜ), A, A.2, rfl⟩) =
      Sum.inr ⟨s(g • (A : Set X), (g • (A : Set X))ᶜ), _, hE.smul_mem g A A.2, rfl⟩ :=
  congrArg Sum.inr (Subtype.ext (congrArg (fun B => s(g • (A : Set X), B)) smul_set_compl))

/-- The group acts on the subdivision by automorphisms. -/
theorem isEnd_smul (hE : IsNestedFamily G E) (g : G) {v : Vertex E} {e : Edge E}
    (h : IsEnd E v e) : (subdividedTree E).Adj (hE.subdividedMulAction.smul g (Sum.inl v))
      (hE.subdividedMulAction.smul g (Sum.inr e)) := by
  obtain ⟨A, rfl, he⟩ := h
  obtain rfl : e = ⟨s((A : Set X), (A : Set X)ᶜ), A, A.2, rfl⟩ := Subtype.ext he
  rw [smul_inr]
  exact ⟨⟨g • (A : Set X), hE.smul_mem g A A.2⟩, rfl, rfl⟩

/-- A translation of the integers acts on the line as a translation. -/
theorem smul_lower (g n : ℤ) :
    isNestedFamily_halfLines.mulAction.smul (Multiplicative.ofAdd g) (head halfLines (lower n)) =
      head halfLines (lower (g + n)) :=
  congrArg (head halfLines) (Subtype.ext (smul_Iic (Multiplicative.ofAdd g) n))

/-- The translation by one carries the head of the half-line up to `0` to the head of the half-line
up to `1`. -/
theorem smul_head_zero (A B : halfLines) (hA : (A : Set ℤ) = Iic 0) (hB : (B : Set ℤ) = Iic 1) :
    isNestedFamily_halfLines.mulAction.smul (Multiplicative.ofAdd 1) (head halfLines A) =
      head halfLines B :=
  congrArg (head halfLines) (Subtype.ext ((congrArg _ hA).trans ((smul_Iic _ _).trans hB.symm)))

/-- The translation by one carries the edge after `0` to the edge after `1`. -/
theorem smul_edge_zero (e f : Edge halfLines) (he : e.1 = s(Iic 0, (Iic 0)ᶜ))
    (hf : f.1 = s(Iic 1, (Iic 1)ᶜ)) :
    isNestedFamily_halfLines.subdividedMulAction.smul (Multiplicative.ofAdd 1) (Sum.inr e) =
      Sum.inr f := by
  obtain ⟨_, h⟩ := e
  obtain ⟨_, h'⟩ := f
  dsimp only at he hf
  subst he hf
  refine congrArg Sum.inr (Subtype.ext ?_)
  change s(Multiplicative.ofAdd (1 : ℤ) • Iic (0 : ℤ), Multiplicative.ofAdd (1 : ℤ) • (Iic 0)ᶜ) = _
  rw [smul_set_compl, smul_Iic]
  rfl

end Published2.NestedSets.Sanity
