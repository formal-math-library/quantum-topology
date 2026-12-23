/-
Tests for the Gauss diagram of the virtual trefoil.
-/
import Canon.Published2.VirtualLink.GaussDiagram
import Canon.Published2.VirtualLink.Trefoil
import Canon.Virtual.VirtualLink.Sanity

/-!
# Tests for the virtual trefoil

The Gauss diagram arises from the one of the trefoil when an arrow is left out.  Its writhe is twice
the sign of its crossings.  The virtual trefoil is not the unknot, and it is no classical knot; its
two versions differ.
-/

namespace Published2.VirtualLink.TrefoilSanity

open GaussDiagramB

/-- Two of the three arrows of the trefoil, in their places on the circle, are those of the virtual
trefoil: the third crossing has become virtual. -/
theorem isSubdiagram_trefoilDiagram : ∀ s, IsSubdiagram (virtualTrefoilDiagram s) (trefoilDiagram s)
    fun a => if a.val = 0 then 1 else 0 := by
  decide

/-- The writhe is twice the sign of the crossings. -/
theorem writhe_virtualTrefoilDiagram : ∀ s, (virtualTrefoilDiagram s).writhe = 2 * s := by
  decide

/-- The virtual trefoil is not the unknot. -/
theorem not_virtualEquiv_unknot (s : ℤˣ) :
    ¬ VirtualEquiv (virtualTrefoilDiagram s) unknotDiagram :=
  not_virtualEquiv_crossed_unknot s

/-- The two virtual trefoils differ. -/
theorem not_virtualEquiv_neg :
    ¬ VirtualEquiv (virtualTrefoilDiagram 1) (virtualTrefoilDiagram (-1)) :=
  (not_virtualEquiv_crossed_trefoil 1 1).2

/-- The virtual trefoil is no classical knot: no diagram of it comes from the plane. -/
theorem not_isRealizable_of_virtualEquiv (s : ℤˣ) (G : GaussDiagramB 1)
    (h : VirtualEquiv (virtualTrefoilDiagram s) G) : ¬ G.IsRealizable :=
  Virtual.VirtualLink.not_isRealizable_of_mem_diagrams_crossed
    (ofGaussDiagram (virtualTrefoilDiagram s)) s (VirtualEquiv.refl _) G h

end Published2.VirtualLink.TrefoilSanity
