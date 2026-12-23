/-
The birth of a pair of indices two and three keeps the value of a node.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.PairSplit
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.TwoThree
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue

/-!
# Values at births of pairs of indices two and three

The new loop is split off with framing number zero, so the number of the pair and the normalising
factor are both multiplied by the weighted sum of dimensions.

## Main results

* `HandleCalculus.exists_hasNodeValue_of_isBirthTwoThree`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric
open scoped Manifold ContDiff
open Canon (SimpleClass qdim rimPoint)

namespace HandleCalculus

open Cerf

universe w v u

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [Fintype (SimpleClass C)] [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- **Births of indices two and three.** If a node has a value, some node isotopic to one born
from it has the same value, the weighted sum of dimensions being the factor of a circle. -/
theorem exists_hasNodeValue_of_isBirthTwoThree [T2Space M] {u : SimpleClass C → k} {c r : k}
    (hc : ∑ U : SimpleClass C, u U * qdim k U.rep = c) (hc0 : c ≠ 0) {N N' : Cerf.Node M}
    (hN : N.IsRegular) (hN' : N'.IsRegular) (h : N.IsBirthTwoThree N')
    (o : Manifold.Orientation (𝓡 4) M) {z : k} (hz : HasNodeValue u c r N o z) :
    ∃ N'' : Cerf.Node M, N''.IsRegular ∧ N'.IsTubeIsotopy N'' ∧
      HasNodeValue u c r N'' o z := by
  obtain ⟨Y, j, T, F, K, e₀, hj, hT, hp, hzval⟩ := hz
  obtain ⟨N'', T', L, hKL, e'', hN'', hiso, hj'', hT', hp', hL, hLn, d, hd, hdimm, hdinj, hdrim,
    hdmiss⟩ := exists_pairPresentation_of_isBirthTwoThree hN hN' h hj hT hp
  refine ⟨N'', hN'', hiso, Y, j, T', F, K.join L hKL, e'', hj'', hT', hp', ?_⟩
  have hrange : ∀ i, range (L.curve i) = d '' sphere 0 1 := fun i => by
    rw [funext (hdrim i), ← Canon.range_rimPoint]
    exact range_comp d rimPoint
  -- the value
  have hsum : pairValue k F (K.join L hKL) (fun _ => u) =
      c * pairValue k F K (fun _ => u) := by
    rw [pairValue, pairValue, pairSum_join_split (isApart_of_disjoint hp.1) hKL
      (isApart_of_disjoint hp'.1) hL hLn hd hdimm hdinj hrange hdmiss u, hc, mul_div_assoc]
  have hcount : (N''.count : ℤ) = N.count + 1 := by
    have h1 := Fintype.card_congr e''
    have h2 := Fintype.card_congr e₀
    simp only [Fintype.card_fin] at h1 h2
    rw [h1, h2]
    exact_mod_cast congrArg (K.numComponents + ·) hL
  rw [hzval, hsum, hcount, show (N.count : ℤ) + 1 - oneHandleCount F =
    (N.count : ℤ) - oneHandleCount F + 1 by ring, zpow_add_one₀ hc0]
  field_simp

end HandleCalculus

end
