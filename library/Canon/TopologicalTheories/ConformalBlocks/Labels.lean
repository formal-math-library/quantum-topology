/-
The labels of the sl(N) modular functors at level K.
-/
import Canon.Algebra.Vertex.SlAffine
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Canon.Lemmas.KazhdanWenzl.AlcoveRotate
import Canon.Lemmas.RootSystem.TypeALevelWeights

/-!
# The labels of level `K` of `sl(N)`

The modular functors of `sl(N)` at level `K`, the one from conformal field theory and the one
from skein theory, have one label set: the dominant weights `λ` with `(θ, λ) ≤ K`, each of which
is also a Young diagram with fewer than `N` rows and at most `K` columns.

## Main definitions

* `FarTopology.ConformalBlocks.LevelLabel hN K`: the labels, with
  `LevelLabel.weight`, the involution `λ ↦ λ†` and the trivial label `0`.
* `FarTopology.ConformalBlocks.LevelLabel.diagram`: the Young diagram of a label.
-/

open QuantumGroup

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The set `P_K` of the highest weights of the level-`K` theory of `sl(N)`: the dominant
integral weights `λ` with `(θ, λ) ≤ K` in the form with `(θ, θ) = 2`.

See more: andersen-ueno-rt-from-cft p.22
Convention: a weight is the vector of its coordinates at the simple coroots; `N ≥ 2` is kept with the type, and `K = 0`, with the one label `0`, is allowed. -/
@[nolint unusedArguments]
def LevelLabel {N : ℕ} (_hN : 2 ≤ N) (K : ℕ) : Type :=
  {w : Fin (N - 1) → ℤ // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}

namespace LevelLabel

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The coordinates of a label, as a weight of level `K`. -/
def weight (a : LevelLabel hN K) :
    {w : Fin (N - 1) → ℤ // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K} :=
  a

/-- The coordinates of a label are non-negative and their sum, which is `(θ, λ)`, is at most
`K`. -/
theorem nonneg_and_sum_le (a : LevelLabel hN K) :
    (∀ i, 0 ≤ a.weight.1 i) ∧ ∑ i, a.weight.1 i ≤ K :=
  (CartanDatum.mem_levelWeights_typeA_iff (by omega)).1 a.2

/-- The reversed coordinates of a label are the coordinates of a label. -/
theorem dualWeight_mem (a : LevelLabel hN K) :
    CFT.dualWeight a.weight.1 ∈ (CartanDatum.typeA (N - 1)).levelWeights K :=
  (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
    ⟨fun _ => a.nonneg_and_sum_le.1 _,
      (Equiv.sum_comp Fin.revPerm a.weight.1).le.trans a.nonneg_and_sum_le.2⟩

/-- The label set of level `K`: the finite set `P_K` (`finite` below) with the involution
`λ ↦ λ† = -w₀ λ` and the trivial label, the weight `0`.

See more: andersen-ueno-rt-from-cft p.22
See more: andersen-ueno-rt-from-cft p.6
Convention: `ModularFunctor.LabelSet` holds the involution and the trivial label, and the finiteness that Definition 2.7 also asks is the instance `LevelLabel.finite`, required beside it by `BordismB.ModularFunctor`; in the coordinates at the simple coroots `-w₀` reverses their order. -/
instance labelSet : ModularFunctor.LabelSet (LevelLabel hN K) where
  dual a := ⟨CFT.dualWeight a.weight.1, a.dualWeight_mem⟩
  dual_dual a := Subtype.ext (funext fun i => congrArg a.weight.1 (Fin.rev_rev i))
  one := ⟨0, (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2 ⟨fun _ => le_rfl, by simp⟩⟩
  dual_one := rfl

/-- There are finitely many labels: each coordinate lies between `0` and `K`. -/
instance finite : Finite (LevelLabel hN K) :=
  Finite.of_injective (β := Fin (N - 1) → Set.Icc (0 : ℤ) K)
    (fun a i => ⟨a.weight.1 i, a.nonneg_and_sum_le.1 i,
      (Finset.single_le_sum (fun j _ => a.nonneg_and_sum_le.1 j) (Finset.mem_univ i)).trans
        a.nonneg_and_sum_le.2⟩)
    fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

/-- The length of the row `i` of the diagram of a label: the sum of the coordinates from the
`i`-th on. -/
def rowLength (a : LevelLabel hN K) (i : ℕ) : ℕ :=
  ∑ j : Fin (N - 1), if i ≤ (j : ℕ) then (a.weight.1 j).toNat else 0

/-- The rows do not increase. -/
theorem rowLength_anti (a : LevelLabel hN K) (i j : ℕ) (h : i ≤ j) :
    a.rowLength j ≤ a.rowLength i :=
  Finset.sum_le_sum fun k _ => by split_ifs <;> omega

/-- The Young diagram of a label, with fewer than `N` rows and at most `K` columns: for the
coordinates `λ = ∑ mᵢ ϖᵢ` the row `i` has length `mᵢ + ⋯ + m_(N-1)`.

See more: andersen-ueno-rt-from-cft p.2
See more: andersen-ueno-rt-from-cft p.11 -/
def diagram (a : LevelLabel hN K) : YoungDiagram :=
  YoungDiagram.ofRowFun (N - 1) a.rowLength a.rowLength_anti

end LevelLabel

end FarTopology.ConformalBlocks

end
