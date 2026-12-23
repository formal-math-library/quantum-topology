import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.PairValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Link

/-!
# The value of loops beside a surgery link as a weighted sum

The number of loops in weighted colours beside a surgery link in the Kirby colour is a weighted
sum of the two links taken together, so what keeps such sums keeps the number.

## Main results

* `HandleCalculus.pairSum_eq_weightedSum`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open Canon Canon.SlicedTangle
open Canon.RibbonValue (weightedValue weightedValue_eq_sum_eval valueWithLoops_eq_sum
  disjoint_emptyGraph emptyGraph)
open scoped Manifold ContDiff

namespace HandleCalculus

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]

variable {F K : SpatialFramedLink}

/-- The number of weighted loops beside a link in the Kirby colour is the weighted sum of a
numbered diagram of the two together, the link with the dimensions as weights. -/
theorem pairSum_eq_weightedSum (W : Fin K.numComponents → SimpleClass C → k) (h : K.IsApart F)
    {d : SlicedTangle (Fin (K.join F h).numComponents)
      (NoCoupon (Fin (K.join F h).numComponents)) [] []}
    (hd : d.IsNumberedDiagram) :
    pairSum k F K W = weightedSum (Fin.append W fun _ (s : SimpleClass C) => qdim k s.rep) d := by
  classical
  let e : Fin (K.join F h).toFramedLink.numComponents ≃
      Fin K.toFramedLink.numComponents ⊕ Fin F.toFramedLink.numComponents := finSumFinEquiv.symm
  have hb : ∀ i, (K.join F h).toFramedLink.band i =
      Sum.elim K.toFramedLink.band F.toFramedLink.band (e i) := fun i => by
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    rw [e.apply_symm_apply]
    funext t
    rcases i with j | j
    · show (⟨(K.join F h).curve (Fin.castAdd _ j) t, (K.join F h).framing (Fin.castAdd _ j) t⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨K.curve j t, K.framing j t⟩
      exact congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
        (congrFun (SpatialFramedLink.join_curve_left h j) t)
        (congrFun (SpatialFramedLink.join_framing_left h j) t)
    · show (⟨(K.join F h).curve (Fin.natAdd _ j) t, (K.join F h).framing (Fin.natAdd _ j) t⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨F.curve j t, F.framing j t⟩
      exact congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
        (congrFun (SpatialFramedLink.join_curve_right h j) t)
        (congrFun (SpatialFramedLink.join_framing_right h j) t)
  have hw : ∀ i, (Fin.append W fun _ (s : SimpleClass C) => qdim k s.rep) i =
      Sum.elim W (fun _ (s : SimpleClass C) => qdim k s.rep) (e i) := fun i => by
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    rw [e.apply_symm_apply]
    rcases i with j | j
    · exact Fin.append_left W _ j
    · exact Fin.append_right W _ j
  have hsum := valueWithLoops_eq_sum (k := k) (G := emptyGraph C) e hb (disjoint_emptyGraph _)
    (disjoint_emptyGraph _) (fun s : SimpleClass C => s.rep) W fun _ s => qdim k s.rep
  refine Eq.trans hsum.symm ?_
  refine (congrArg (weightedValue k (K.join F h) fun s : SimpleClass C => s.rep)
    (funext hw).symm).trans ?_
  refine (weightedValue_eq_sum_eval (K.join F h) hd (fun s : SimpleClass C => s.rep)
    (Fin.append W fun _ (s : SimpleClass C) => qdim k s.rep)).trans ?_
  exact Finset.sum_congr (Finset.ext fun f =>
    iff_of_true (@Finset.mem_univ _ (_) _) (@Finset.mem_univ _ (_) _)) fun f _ => rfl

end HandleCalculus

end
