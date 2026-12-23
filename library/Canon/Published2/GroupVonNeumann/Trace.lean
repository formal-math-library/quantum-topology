/-
The canonical trace of a group von Neumann algebra.
-/
import Canon.Published2.GroupVonNeumann.Algebra

/-!
# The canonical trace of a group von Neumann algebra

The von Neumann algebra `L(G)` of a group `G` has a trace that picks the coefficient of an operator
at the neutral element.

## Main definition

* `Published2.GroupVonNeumann.groupTrace G`: the canonical trace of `L(G)`.
-/

noncomputable section

namespace Published2.GroupVonNeumann

open _root_.GroupVonNeumann (GroupL2 delta)

/-- The **canonical trace** of the von Neumann algebra `L(G)` of a group `G`: the vector state
`x ↦ ⟨δ₁, x δ₁⟩` of the basis vector `δ₁` of `ℓ²(G)` at the neutral element.

See more: banica-principles-operator-algebras p.162 -/
def groupTrace (G : Type*) [Group G] : (algebra G).toStarSubalgebra →ₗ[ℂ] ℂ where
  toFun x := inner ℂ (delta 1) ((x : GroupL2 G →L[ℂ] GroupL2 G) (delta 1))
  map_add' x y := by simp [inner_add_right]
  map_smul' c x := by simp [inner_smul_right]

end Published2.GroupVonNeumann
