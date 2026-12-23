import Canon.Published2.Decalage.Projection
import Canon.Published2.Decalage.Sanity

/-!
# Tests for the projection of the décalage

* The projection to `X` is the face that the décalage does not use.
* On the nerve of a category a vertex of the décalage is an arrow; its projection is its
  end, and at the last vertex it is its start.
* For a group the projection is the universal covering `EG ⟶ BG`.
-/

namespace Published2.DecalageProjectionSanity

universe v u

open CategoryTheory Simplicial Opposite Published2.Decalage Published2.DecalageSanity

section Object

variable {C : Type u} [Category.{v} C] (X : SimplicialObject C)

/-- The projection is the face `0`. -/
theorem proj_app (n : ℕ) : ((proj C).app X).app (op ⦋n⦌) = X.δ 0 := rfl

/-- The projection from the décalage at the last vertex is the last face. -/
theorem projLast_app (n : ℕ) : ((projLast C).app X).app (op ⦋n⦌) = X.δ (Fin.last (n + 1)) :=
  rfl

end Object

section Nerve

variable {D : Type u} [Category.{v} D] {x y : D} (f : x ⟶ y)

/-- An arrow, as a vertex of the décalage of the nerve, lies over its end. -/
theorem proj_arrow :
    ((proj _).app (nerve D)).app (op ⦋0⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ y :=
  ComposableArrows.ext₀ rfl

/-- As a vertex of the décalage at the last vertex it lies over its start. -/
theorem projLast_arrow :
    ((projLast _).app (nerve D)).app (op ⦋0⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₀ x :=
  ComposableArrows.ext₀ rfl

/-- On the nerve of the ordered set `0 < 1` the projection is not injective: the arrows `0 ⟶ 1` and
`1 ⟶ 1` lie over the same vertex. -/
theorem not_injective_proj :
    ¬ Function.Injective (((proj _).app (nerve (Fin 2))).app (op ⦋0⦌)) := by
  intro h
  have h' := congrArg (((vertex _).app (nerve (Fin 2))).app (op ⦋0⦌))
    (h ((proj_arrow (homOfLE (Fin.zero_le 1))).trans (proj_arrow (𝟙 (1 : Fin 2))).symm))
  rw [vertex_arrow, vertex_arrow] at h'
  exact absurd (congrArg (fun F : ComposableArrows (Fin 2) 0 => F.obj 0) h') Fin.zero_ne_one

end Nerve

/-- For a group the projection of the décalage of `BG` is the covering `EG ⟶ BG`, which takes a
tuple of elements to its quotients. -/
theorem proj_universalCover (G : Type u) [Group G] {n : ℕ} (s : nerve (Codiscrete G) _⦋n⦌) :
    ((proj _).app (nerve (SingleObj G))).app (op ⦋n⦌) ((universalCover G).inv.app (op ⦋n⦌) s) =
      chain G (Codiscrete.equivFun s) :=
  rfl

end Published2.DecalageProjectionSanity
