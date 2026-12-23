import Canon.Lemmas.Links2.CobarResolution
import Canon.Published2.CobarResolution.Correspondence

/-!
# Tests for the maps into the cobar resolution

* Every homotopy coherent family of maps from `F` to `G` corresponds to exactly one natural
  transformation to the cobar resolution of `G`, and every such transformation to exactly one
  family, which is coherent.
* The correspondence is natural in `F` and in the parameters.
-/

namespace Published2.CobarResolution.CorrespondenceSanity

open CategoryTheory Simplicial MonoidalCategory
open Published3 (cobarDiagram)

universe u

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}} {K K' : SSet.{u}}
  {φ : HigherCat.CoherentFamily F G K} {α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G}

/-- A coherent family corresponds to exactly one natural transformation. -/
theorem existsUnique_of_isCoherent (h : φ.IsCoherent) :
    ∃! α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G, Corresponds φ α := by
  refine ⟨homEquiv ⟨φ, h⟩, ?_, fun β hβ => ?_⟩
  · exact corresponds_iff.mpr (congrArg Subtype.val (homEquiv.symm_apply_apply ⟨φ, h⟩)).symm
  · exact homEquiv.eq_symm_apply.mp (Subtype.ext (corresponds_iff.mp hβ)) |>.symm

/-- A natural transformation to the cobar resolution corresponds to exactly one family, and this
family is coherent. -/
theorem exists_isCoherent (α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G) :
    ∃ φ : HigherCat.CoherentFamily F G K, φ.IsCoherent ∧ ∀ ψ, Corresponds ψ α ↔ ψ = φ :=
  ⟨ofCobar α, isCoherent_ofCobar α, fun _ => corresponds_iff⟩

/-- The correspondence is natural in the source. -/
theorem corresponds_precomp (h : Corresponds φ α) (β : F' ⟶ F) :
    Corresponds (φ.precomp β) (β ▷ _ ≫ α) :=
  fun n σ m x s k => h n σ m ((β.app _).app _ x) s k

/-- The correspondence is natural in the parameters. -/
theorem corresponds_comap (h : Corresponds φ α) (κ : K' ⟶ K) :
    Corresponds (φ.comap κ) (F ◁ (Functor.const D).map κ ≫ α) :=
  fun n σ m x s k => h n σ m x s (κ.app _ k)

end Published2.CobarResolution.CorrespondenceSanity
