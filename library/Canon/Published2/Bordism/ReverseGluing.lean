/-
The reverse of a glued bordism is glued from the reversed pieces, in the other order.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.Reverse

/-!
# The reverse of a gluing

For oriented bordisms `W₁` from `M` to `N` and `W₂` from `N` to `P`, the reverse of the gluing of
`W₁` and `W₂` is the gluing of the reverse of `W₂` and the reverse of `W₁`: both are bordisms from
`P` to `M` made of the same two pieces.

## Main definitions

* `Published2.Bordism.reverseGlue W₁ W₂`: the diffeomorphism between the two, the identity on each
  piece.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace Published2.Bordism

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- **Reversal turns gluings around.**  The diffeomorphism from the reverse of the gluing of `W₁`
and `W₂` onto the gluing of the reverse of `W₂` and the reverse of `W₁`.  It is the identity on each
of the two pieces: a point of `W₁`, or of `W₂`, goes to the same point of the reversed piece.

See more: standard textbooks
Convention: `W.reverse` is `W` with the opposite orientation, read from its outgoing to its incoming end; bordisms are glued in the order in which they are written. -/
def reverseGlue (W₁ : BordismB M N) (W₂ : BordismB N P) :
    (glue W₁ W₂).reverse.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
      (glue W₂.reverse W₁.reverse).carrier where
  toFun := GluedSpace.desc (glueInr W₂.reverse W₁.reverse) (glueInl W₂.reverse W₁.reverse) fun y =>
    ((glueInl_eq_glueInr_iff W₂.reverse W₁.reverse _ _).2 ⟨y, rfl, rfl⟩).symm
  invFun := GluedSpace.desc (glueInr W₁ W₂) (glueInl W₁ W₂) fun y =>
    ((glueInl_eq_glueInr_iff W₁ W₂ _ _).2 ⟨y, rfl, rfl⟩).symm
  left_inv := by
    intro x
    rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  right_inv := by
    intro x
    rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  contMDiff_toFun := ((isGluing_glue W₁ W₂).reverse.isLocalDiffeomorph_comparison
    (isGluing_glue W₂.reverse W₁.reverse) (fun _ => rfl) fun _ => rfl).contMDiff
  contMDiff_invFun := ((isGluing_glue W₂.reverse W₁.reverse).isLocalDiffeomorph_comparison
    (isGluing_glue W₁ W₂).reverse (fun _ => rfl) fun _ => rfl).contMDiff

end Published2.Bordism
