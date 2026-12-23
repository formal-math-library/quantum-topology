import Canon.Other.Proofs.Lemmas.Knot.DisjointUnion
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosedJuxtaposition
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# Juxtaposition of labelled diagrams

Two diagrams labelled by the components of their links, one above the other with the labels of
the upper one shifted, are a labelled diagram of the split union, and the weighted sums multiply.

## Main definitions

* `Canon.SlicedTangle.stackLabelled`: the juxtaposed diagram with the labels `Fin (m + n)`.

## Main results

* `Canon.SlicedTangle.IsComponentLabelled.stack`
* `Canon.SlicedTangle.linkDiagram_stackLabelled_isIso`
* `Canon.colouringSum_stackLabelled`
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

namespace SlicedTangle

variable {m n : ℕ}

/-- The diagram `e` above the diagram `d`, with the labels of `e` after those of `d`. -/
def stackLabelled (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] [])
    (e : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []) :
    SlicedTangle (Fin (m + n)) (NoCoupon (Fin (m + n))) [] [] :=
  (d.colourStrands (Fin.castAdd n)).comp (e.colourStrands (Fin.natAdd m))

/-- The code of the juxtaposed diagram is the split union of the two codes. -/
theorem linkDiagram_stackLabelled_isIso (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] [])
    (e : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []) :
    (d.stackLabelled e).linkDiagram.IsIso (d.linkDiagram.disjointUnion e.linkDiagram) :=
  (linkDiagram_comp_isIso_disjointUnion _ _).trans
    ((linkDiagram_colourStrands_isIso (Fin.castAdd n) d).symm.disjointUnion
      (linkDiagram_colourStrands_isIso (Fin.natAdd m) e).symm)

/-- A juxtaposition of diagrams labelled by components is labelled by components. -/
theorem IsComponentLabelled.stack {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}
    {e : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []} (hd : d.IsComponentLabelled)
    (he : e.IsComponentLabelled) : (d.stackLabelled e).IsComponentLabelled := by
  refine ⟨?_, fun i => ?_⟩
  · rw [(linkDiagram_stackLabelled_isIso d e).toUnoriented.numComponents_eq]
    exact (UnorientedDiagram.numComponents_disjointUnion _ _).trans
      (congrArg₂ (· + ·) hd.1 he.1)
  · have key : ∀ {l : ℕ} (g : Fin l → Fin (m + n))
        {c : SlicedTangle (Fin l) (NoCoupon (Fin l)) [] []}, c.IsComponentLabelled → ∀ j,
        ∃ x ∈ (c.colourStrands g : SlicedTangle _ (NoCoupon (Fin (m + n))) [] []).slices,
          ∃ a ∈ x.src ++ x.tgt, a.1 = g j := fun g _ hc j => by
      obtain ⟨x, hx, a, ha, rfl⟩ := hc.2 j
      refine ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, Prod.map g _root_.id a, ?_, rfl⟩
      rw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append]
      exact List.mem_map.2 ⟨a, ha, rfl⟩
    induction i using Fin.addCases with
    | left j =>
      obtain ⟨x, hx, h⟩ := key (Fin.castAdd n) hd j
      exact ⟨x, List.mem_append_left _ hx, h⟩
    | right j =>
      obtain ⟨x, hx, h⟩ := key (Fin.natAdd m) he j
      exact ⟨x, List.mem_append_right _ hx, h⟩

end SlicedTangle

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)] [Finite (SimpleClass C)]

/-- The weighted sum of a juxtaposition is the product of the weighted sums. -/
theorem colouringSum_stackLabelled {m n : ℕ}
    {d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] []}
    {e : SlicedTangle (Fin n) (SlicedTangle.NoCoupon (Fin n)) [] []}
    (hd : d.IsComponentLabelled) (he : e.IsComponentLabelled) :
    colouringSum k C (d.stackLabelled e) (hd.stack he) =
      colouringSum k C d hd * colouringSum k C e he := by
  simp only [colouringSum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m n).symm _ _ fun f => ?_
  have hmul : ∀ a b : 𝟙_ C ⟶ 𝟙_ C,
      endScalar k (a ≫ b) = endScalar k a * endScalar k b := fun a b => endScalar_comp a b
  rw [Fin.prod_univ_add, SlicedTangle.stackLabelled, SlicedTangle.eval_comp,
    SlicedTangle.eval_colourStrands, SlicedTangle.eval_colourStrands]
  erw [hmul]
  simp only [Fin.appendEquiv, Equiv.coe_fn_symm_mk]
  ring

end Canon
