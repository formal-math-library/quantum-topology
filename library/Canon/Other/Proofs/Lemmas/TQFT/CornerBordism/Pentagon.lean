import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalAssoc
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalReparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.MappingCylinderComp

/-!
# The pentagon of reassociations

The two ways of reassociating four composable bordisms are the same diffeomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism.Iso

variable {d : ℕ} {X Y Z U V : ClosedOrientedManifold d}

/-- The pentagon of reassociations of four composable bordisms commutes. -/
theorem assoc_pentagon (f : Bordism X Y) (g : Bordism Y Z) (h : Bordism Z U) (i : Bordism U V) :
    (((assoc f g h).comp (Iso.refl i)).trans (assoc f (g.comp h) i)).trans
        ((Iso.refl f).comp (assoc g h i)) =
      (assoc (f.comp g) h i).trans (assoc f g (h.comp i)) := by
  refine Iso.ext fun p ↦ ?_
  rcases (((f.comp g).comp h).gluing i).exists_inl_or_inr p with ⟨q, rfl⟩ | ⟨w, rfl⟩
  · rcases ((f.comp g).gluing h).exists_inl_or_inr q with ⟨r, rfl⟩ | ⟨w, rfl⟩
    · rcases (f.gluing g).exists_inl_or_inr r with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
    · rfl
  · rfl

end Canon.Bordism.Iso
