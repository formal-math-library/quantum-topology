import Canon.Lemmas.Links2.InternalCoHom.Unique
import Canon.Published2.ModuleCategory.InternalCoHom.Finite

/-!
# Tests for the internal co-Homs in finite bimodule categories
-/

namespace Published2.InternalCoHom.FiniteTests

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalRightAction

universe v u

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k}

/-- The chosen internal co-Hom is isomorphic to every other one, by an isomorphism that respects the
coevaluations. -/
theorem exists_iso_coev (M : FinBimodCat k A B) {X Y : M.carrier}
    (h : InternalCoHom B.carrier X Y) :
    ∃ e : (ofFinite M X Y).obj ≅ h.obj, (ofFinite M X Y).coev ≫ X ⊴ᵣ e.hom = h.coev :=
  ⟨uniqueIso _ h, by simp⟩

/-- Example. In a finite tensor category, as a bimodule category over itself, the internal co-Hom
`⟨X, Y⟩` is `X' ⊗ Y` for a dual `X'` of `X`. -/
theorem nonempty_iso_tensor (C : FinTensorCat.{v, v, u} k) (X X' Y : C.carrier)
    [ExactPairing X X'] :
    Nonempty ((ofFinite (FinBimodCat.regular C) X Y).obj ≅ (X' ⊗ Y : C.carrier)) :=
  let h : InternalCoHom C.carrier X Y := ofAdjunction (tensorLeftAdjunction X X') Y
  ⟨uniqueIso (ofFinite (FinBimodCat.regular C) X Y) h⟩

end Published2.InternalCoHom.FiniteTests
