/-
1-morphisms of a dicategory object isomorphic to a given 1-cell.
-/
import Canon.Lemmas.StatementNotions.Dicategory.IsomorphicOver
import Canon.StatementNotions.Dicategory.Identities

/-!
# Moving the ends of a 1-cell

The 1-cells of a dicategory object are fibred over pairs of 0-cells, so the source and the target
of a 1-cell can be moved along isomorphisms. Moved along one isomorphism, an identity becomes the
1-morphism that corresponds to it.

## Main definitions

* `StatementNotions.HomBicategory.HasSquare`: isomorphic 1-cells over isomorphisms of 0-cells.
* `StatementNotions.HomBicategory.moveEnds`: a 1-cell with its source and target moved.
* `StatementNotions.HomBicategory.companionOne`: the 1-morphism of an isomorphism of 0-cells.
-/

universe u v

noncomputable section

open CategoryTheory FieldTheoryResults

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a a' b b' : C.C₀.carrier}

variable (C) in
/-- An isomorphism of 1-cells from `D` to `E` is `φ` on sources and `ψ` on targets. -/
abbrev HasSquare (φ : a ⟶ a') (ψ : b ⟶ b') (D E : C.C₁.carrier) : Prop :=
  IsomorphicOver C.s₀.toFunctor C.t₀.toFunctor φ ψ D E

/-- The source and the target of a 1-cell can be moved along isomorphisms. -/
theorem exists_moveEnds (D : C.C₁.carrier) (φ : C.src₀ D ≅ a) (ψ : C.tgt₀ D ≅ b) :
    ∃ E : HomBicategory C a b, HasSquare C φ.hom ψ.hom D E.1 := by
  obtain ⟨E, e, hs, ht, es, et⟩ := C.fibration₁ D φ ψ
  refine ⟨⟨E, hs, ht⟩, e, ⟨rfl, hs.symm, ?_⟩, ⟨rfl, ht.symm, ?_⟩⟩
  · rw [← cancel_mono (eqToHom hs)]
    simpa using es
  · rw [← cancel_mono (eqToHom ht)]
    simpa using et

/-- A 1-morphism from `a` to `b` with an isomorphism to it from the 1-cell `D`, which is `φ` on
sources and `ψ` on targets. Any two such 1-morphisms are equivalent. -/
def moveEnds (D : C.C₁.carrier) (φ : C.src₀ D ≅ a) (ψ : C.tgt₀ D ≅ b) : HomBicategory C a b :=
  (exists_moveEnds D φ ψ).choose

/-- The 1-morphism that an isomorphism `φ` of 0-cells gives: the identity of its source, with the
target moved along `φ`. -/
def companionOne (φ : a ⟶ b) : HomBicategory C a b :=
  have := C.isIso₀ φ
  moveEnds (C.idCell₁ a) (eqToIso (C.src₀_idCell₁ a)) (eqToIso (C.tgt₀_idCell₁ a) ≪≫ asIso φ)

end StatementNotions.HomBicategory
