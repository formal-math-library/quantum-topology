/-
Indecomposable finite bimodule categories.
-/
import Canon.TensorCat.TC.Cells

/-!
# Indecomposable bimodule categories

* `TensorCat.FinBimodCat.IsIndecomposable M`: the bimodule category `M` is not zero and is not the
  direct sum of two nonzero bimodule subcategories.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

/-- A bimodule category is **indecomposable** when it is not zero and is not the direct sum of two
bimodule categories that are both not zero: there are no two nonzero classes of objects, each
carried into itself by both actions, without nonzero morphisms between them, such that every
object is the sum of an object of each.

See more: egno-tensor-categories p.152; egno-tensor-categories p.153
See more: standard textbooks
Convention: the source's indecomposable module category over `C ⊠ D^mp`, a decomposition being read inside it as two classes of objects. The zero category is not indecomposable (M ≠ 0 in entries p.8144): it is the direct sum of no summands, as unique components (Def. 7.6.8) need. -/
def FinBimodCat.IsIndecomposable (M : FinBimodCat k C D) : Prop :=
  (∃ m : M.carrier, ¬ IsZero m) ∧
    ∀ P Q : ObjectProperty M.carrier,
      (∀ (c : C.carrier) (m : M.carrier), P m → P (c ⊙ₗ m)) →
      (∀ (m : M.carrier) (d : D.carrier), P m → P (m ⊙ᵣ d)) →
      (∀ (c : C.carrier) (m : M.carrier), Q m → Q (c ⊙ₗ m)) →
      (∀ (m : M.carrier) (d : D.carrier), Q m → Q (m ⊙ᵣ d)) →
      (∀ m : M.carrier, ∃ (p q : M.carrier) (b : BinaryBicone p q),
        P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (m ≅ b.pt)) →
      (∀ p q : M.carrier, P p → Q q → ∀ f : p ⟶ q, f = 0) →
      (∀ p q : M.carrier, P p → Q q → ∀ f : q ⟶ p, f = 0) →
      (∀ m : M.carrier, P m → IsZero m) ∨ ∀ m : M.carrier, Q m → IsZero m

end TensorCat
