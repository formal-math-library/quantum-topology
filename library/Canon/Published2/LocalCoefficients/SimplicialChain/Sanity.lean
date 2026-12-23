import Canon.Published2.LocalCoefficients.SimplicialChain
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the module of simplicial chains with local coefficients

The simplicial chains of dimension `n` have one coefficient for each `n`-simplex.
-/

namespace Published2.LocalCoefficients.SimplicialChainTests

/-- Value. With two elements in each fibre there are `2 ^ k` chains, where `k` is the number of
`n`-simplices of the triangulation. -/
theorem card_simplicialChain : ∀ {X : Type} [TopologicalSpace X] (T : TriangulationB X) (n : ℕ),
    Nat.card (SimplicialChain (constant X (ModuleCat.of (ZMod 2) (ZMod 2))) T n) =
      2 ^ Nat.card (T.Simplex n) := by
  intro X _ T n
  have e : (Π₀ _ : T.Simplex n, ZMod 2) ≃ (T.Simplex n → ZMod 2) := by
    classical exact DFinsupp.equivFunOnFintype
  refine (Nat.card_congr e).trans ?_
  rw [Nat.card_fun, Nat.card_zmod]

end Published2.LocalCoefficients.SimplicialChainTests
