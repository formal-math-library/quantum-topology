import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndReorder
import Canon.Other.Proofs.Lemmas.Skein.StatedIsotopy.Separated

/-!
# Stacked heights for an embedded diagram

When no arc of an embedded diagram has both ends on one boundary edge, there are heights of the
ends at which each arc passes below all later ones.

## Main results

* `Canon.Skein.Tangle.IsEmbeddedDiagram.exists_stacked_endHeights`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- An embedded diagram without an arc between two points of one boundary edge has heights of the
ends at which each arc is below the later ones. -/
theorem IsEmbeddedDiagram.exists_stacked_endHeights (hT : T.IsEmbeddedDiagram)
    (hne : ∀ i, T.endComponent (i, false) ≠ T.endComponent (i, true)) :
    ∃ (v : T.End → Ioo (0 : ℝ) 1)
      (hv : Function.Injective fun p => (T.endComponent p, v p)),
      ∀ i j, i < j → (hT.withEndHeights v hv).IsBelow i j := by
  let v : T.End → Ioo (0 : ℝ) 1 := fun p =>
    ⟨((p.1 : ℕ) + 1 : ℝ) / (T.numArcs + 1), by positivity,
      (div_lt_one (by positivity)).2 (by exact_mod_cast Nat.succ_lt_succ p.1.isLt)⟩
  have hlevel : ∀ {p q : T.End}, v p = v q → p.1 = q.1 := fun h => by
    have h' := congrArg Subtype.val h
    simp only [v, div_left_inj' (show (T.numArcs : ℝ) + 1 ≠ 0 by positivity), add_left_inj,
      Nat.cast_inj] at h'
    exact Fin.ext h'
  have hv : Function.Injective fun p => (T.endComponent p, v p) := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ h
    obtain rfl : i = j := hlevel (congrArg Prod.snd h)
    have h' := congrArg Prod.fst h
    cases b <;> cases b' <;> first | rfl | exact absurd h' (hne i) | exact absurd h'.symm (hne i)
  refine ⟨v, hv, fun i j hij => ⟨fun s hs t ht e => ?_, fun b b' _ => ?_⟩⟩
  · obtain ⟨rfl, -⟩ := hT.2.2.2.2 i j s hs t ht e
    exact absurd hij (lt_irrefl _)
  · have hi := congrArg Prod.snd (hT.proj_endPoint_withEndHeights hv (i, b))
    have hj := congrArg Prod.snd (hT.proj_endPoint_withEndHeights hv (j, b'))
    simp only at hi hj
    change _ < _
    refine hi.trans_lt (lt_of_lt_of_eq ?_ hj.symm)
    simp only [v]
    gcongr
    exact_mod_cast hij

end Canon.Skein.Tangle

end
