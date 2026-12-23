import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT.Extension
import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT.Sanity
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

open CategoryTheory MonoidalCategory ClosedOrientedManifold FusionRule
open scoped Matrix

noncomputable section

universe u v

namespace SixjStateSum.Sanity

open OrderedTriangulation

variable {K : Type v} [Field K] {C : OrientedBordismCategory.{u} 2}
  {S : DisjointUnionBraiding C}

/-- For the trivial data (one colour, `N = 1`, `W = W' = 1`, `μ = 1`) every state-sum TQFT sends
each closed 3-manifold with an ordered triangulation and its induced orientation to `1`. -/
theorem StateSumTQFT.map_closed_trivial
    (Z : StateSumTQFT S (fun _ _ _ : Unit => 1) (fun _ _ _ _ => Matrix.of fun _ _ => 1)
      (fun _ _ _ _ => Matrix.of fun _ _ => 1) fun _ => (1 : K))
    (M : Cobordism (𝟙_ S.Cob) (𝟙_ S.Cob)) (T : OrderedTriangulation M.W) (o : T.Orientation)
    (ho : letI := M.chartedSpace; letI := M.isManifold; T.IsInducedOrientation o M.orientation) :
    (Z.toTQFT.toFunctor.map (X := 𝟙_ S.Cob) (Y := 𝟙_ S.Cob) M.toClass).hom =
      LinearMap.id := by
  have h := Z.map_closed M T o ho
  rw [h, stateSum_unit]
  simp only [one_pow, inv_one, ite_self, Finset.prod_const_one, mul_one, one_smul]

/-- With one colour, `μ = 1` and the constant 6j-symbol `z` on tetrahedra of both orientations,
a state-sum TQFT sends a closed `M` to `z^{#tetrahedra}` for every ordered triangulation of `M`
and its induced orientation. -/
theorem StateSumTQFT.map_closed_const (z : K)
    (Z : StateSumTQFT S (fun _ _ _ : Unit => 1) (fun _ _ _ _ => Matrix.of fun _ _ => z)
      (fun _ _ _ _ => Matrix.of fun _ _ => z) fun _ => (1 : K))
    (M : Cobordism (𝟙_ S.Cob) (𝟙_ S.Cob)) (T : OrderedTriangulation M.W) (o : T.Orientation)
    (ho : letI := M.chartedSpace; letI := M.isManifold; T.IsInducedOrientation o M.orientation) :
    (Z.toTQFT.toFunctor.map (X := 𝟙_ S.Cob) (Y := 𝟙_ S.Cob) M.toClass).hom =
      z ^ Fintype.card (T.Simplex 3) • LinearMap.id := by
  have h := Z.map_closed M T o ho
  rw [h, stateSum_unit]
  simp only [one_pow, inv_one, ite_self, Finset.prod_const, Finset.card_univ, one_mul]

/-- Two ordered triangulations of one closed `M`, each with the orientation induced by `M`'s,
have the same state sum (times the identity of the state space of `∅`): both are the value of a
state-sum TQFT on `M`. -/
theorem StateSumTQFT.stateSum_smul_eq {I : Type*} [Fintype I] {N : I → I → I → ℕ}
    {W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K}
    {W' : ∀ a b c d : I, Matrix (RightLabel N a b c d) (LeftLabel N a b c d) K} {μ : I → K}
    (Z : StateSumTQFT S N W W' μ) (M : Cobordism (𝟙_ S.Cob) (𝟙_ S.Cob))
    (T T' : OrderedTriangulation M.W) (o : T.Orientation) (o' : T'.Orientation)
    (ho : letI := M.chartedSpace; letI := M.isManifold; T.IsInducedOrientation o M.orientation)
    (ho' : letI := M.chartedSpace; letI := M.isManifold; T'.IsInducedOrientation o' M.orientation) :
    (T.stateSum N o W W' μ • LinearMap.id :
        Z.toTQFT.toFunctor.obj (𝟙_ S.Cob) →ₗ[K] Z.toTQFT.toFunctor.obj (𝟙_ S.Cob)) =
      T'.stateSum N o' W W' μ • LinearMap.id := by
  rw [← Z.map_closed M T o ho, ← Z.map_closed M T' o' ho']

/-- Degenerate case: at `w = Σ_i μ_i² = 0` there is no state-sum TQFT (the sources' `w ≠ 0`);
without this exclusion every nonempty state sum is `0` there and the zero TQFT would satisfy the
law. -/
theorem StateSumTQFT.isEmpty_of_sum_sq_eq_zero {I : Type*} [Fintype I] {N : I → I → I → ℕ}
    (W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K)
    (W' : ∀ a b c d : I, Matrix (RightLabel N a b c d) (LeftLabel N a b c d) K) (μ : I → K)
    (hw : ∑ i, μ i ^ 2 = 0) : IsEmpty (StateSumTQFT S N W W' μ) :=
  ⟨fun Z => Z.sum_sq_ne_zero hw⟩

end SixjStateSum.Sanity
