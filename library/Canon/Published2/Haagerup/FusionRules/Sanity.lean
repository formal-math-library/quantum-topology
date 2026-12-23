import Canon.Published2.Haagerup.FusionRules
import Canon.PrincipalGraph.Haagerup
import Mathlib.Data.Matrix.Block

/-!
# Tests for the fusion rules of the Haagerup subfactor
-/

namespace Published2.Haagerup.FusionRules.Sanity

open Published2.Haagerup

/-! ### The fusion ring -/

/-- The product is associative. -/
theorem fusion_assoc : ∀ a b c d : ZMod 3 × ZMod 2,
    ∑ x, fusion a b x * fusion x c d = ∑ x, fusion b c x * fusion a x d := by
  decide +kernel

/-- The bimodule `(0, 0)` is the unit. -/
theorem fusion_one : ∀ a b : ZMod 3 × ZMod 2,
    fusion (0, 0) a b = (if a = b then 1 else 0) ∧
      fusion a (0, 0) b = if a = b then 1 else 0 := by
  decide +kernel

/-- Every irreducible bimodule has exactly one dual: `S ^ (-i)` for `S ^ i`, and `S ^ i Y` is its
own dual. -/
theorem fusion_dual : ∀ a b : ZMod 3 × ZMod 2,
    fusion a b (0, 0) = if b = (if a.2 = 0 then -a.1 else a.1, a.2) then 1 else 0 := by
  decide +kernel

/-- The automorphism has order three. -/
theorem fusion_S : ∀ c, fusion (1, 0) (1, 0) c = (if c = (2, 0) then 1 else 0) ∧
    fusion (1, 0) (2, 0) c = if c = (0, 0) then 1 else 0 := by
  decide +kernel

/-- The products `S Y` and `Y S²` agree, and `S Y` is not `Y S`. -/
theorem fusion_S_Y : (∀ c, fusion (1, 0) (0, 1) c = fusion (0, 1) (2, 0) c) ∧
    ∃ c, fusion (1, 0) (0, 1) c ≠ fusion (0, 1) (1, 0) c := by
  decide +kernel

/-- The square of `Y` is `1 ⊕ Y ⊕ S Y ⊕ S² Y`. -/
theorem fusion_Y_Y : ∀ c, fusion (0, 1) (0, 1) c =
    if c ∈ [(0, 0), (0, 1), (1, 1), (2, 1)] then 1 else 0 := by
  decide +kernel

/-- The `N`-`M`-bimodules form a module over the fusion ring. -/
theorem fusionOdd_assoc : ∀ (a b : ZMod 3 × ZMod 2) (x y : Option (ZMod 3)),
    ∑ c, fusion a b c * fusionOdd c x y = ∑ z, fusionOdd b x z * fusionOdd a z y := by
  decide +kernel

/-- The unit acts as the identity. -/
theorem fusionOdd_one : ∀ x y, fusionOdd (0, 0) x y = if x = y then 1 else 0 := by
  decide +kernel

/-- The product `S X` is the bimodule `some 1`, and `Y X = X ⊕ Z`. -/
theorem fusionOdd_X : ∀ y, fusionOdd (1, 0) (some 0) y = (if y = some 1 then 1 else 0) ∧
    fusionOdd (0, 1) (some 0) y = if y ∈ [some 0, none] then 1 else 0 := by
  decide +kernel

/-! ### Comparison with the principal graphs -/

/-- The vertex of the principal graph that belongs to an irreducible `N`-`N`-bimodule. -/
def evenVertex : ZMod 3 × ZMod 2 → Fin 10
  | (0, 0) => 0
  | (0, 1) => 2
  | (1, 1) => 4
  | (1, 0) => 6
  | (2, 1) => 7
  | (2, 0) => 9

/-- The vertex of the dual principal graph that belongs to an irreducible `N`-`M`-bimodule. -/
def oddVertex : Option (ZMod 3) → Fin 8
  | some 0 => 1
  | none => 3
  | some 1 => 6
  | some 2 => 7

/-- The fusion matrix counts the paths of length two between the even vertices of the principal
graph. -/
theorem fusionMatrix_eq : fusionMatrix = Matrix.of fun a b =>
    ∑ v, PointedGraph.haagerup.adj (evenVertex a) v * PointedGraph.haagerup.adj v (evenVertex b) := by
  decide +kernel

/-- The matrix for the `N`-`M`-bimodules counts the paths of length two between the odd vertices of
the dual principal graph. -/
theorem fusionMatrixOdd_eq : fusionMatrixOdd = Matrix.of fun x y =>
    ∑ v, PointedGraph.haagerupDual.adj (oddVertex x) v *
      PointedGraph.haagerupDual.adj v (oddVertex y) := by
  decide +kernel

/-- The fusion matrix in blocks: with the bimodules `S ^ i` first and the bimodules `S ^ i Y` second
it is `[[1, 1], [1, 1 + J]]`, where all entries of `J` are `1`. -/
theorem fusionMatrix_fromBlocks :
    fusionMatrix.submatrix (Sum.elim (fun i => (i, 0)) fun i => (i, 1))
      (Sum.elim (fun i => (i, 0)) fun i => (i, 1)) =
    Matrix.fromBlocks 1 1 1 (1 + Matrix.of fun _ _ : ZMod 3 => 1) := by
  decide +kernel

end Published2.Haagerup.FusionRules.Sanity
