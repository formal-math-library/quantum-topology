import Canon.Other.Proofs.Category.Center.Pivotal
import Canon.Other.Proofs.Category.Center.Abelian
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.StateExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ClosedTrace

/-!
# Closed words of induced objects, over states

A trace in the centre is the trace of the underlying morphism. So the scalar trace of a closed
word on induced objects is a sum over the states below the word and the new states at its
letters, in which only the terms whose states return above the word count; such a term is the
trace of the composite of the blocks.

## Main results

* `Canon.BraidLine.closedTrace_center`: the trace of a closed word in the centre.
* `Canon.InducedLine.traceScalar_act`: the sum over states.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

open StateSum

universe w v u x

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] {α : Type x}

open DrinfeldCenter BraidLine

/-- **The trace of a closed word in the centre is the trace of its underlying morphism**, when the
ribbon structure has the inherited pivotal structure. -/
theorem BraidLine.closedTrace_center [RibbonCategory (DrinfeldCenter C)]
    (hR : (RibbonCategory.pivotalCategory : PivotalCategory (DrinfeldCenter C)) =
      DrinfeldCenter.pivotalCategory)
    [@IsFiniteSemisimpleSpherical k _ (DrinfeldCenter C) _ _ _ _ _ _ _
      RibbonCategory.pivotalCategory] (f : α → DrinfeldCenter C) {L : List α}
    {v : List (ℕ × Bool)} (h : top L v = L) :
    closedTrace k f h =
      traceScalar k _ (act f L v ≫ eqToHom (congrArg (tensorList f) h)).f := by
  have key : ∀ (P : PivotalCategory (DrinfeldCenter C)), P = DrinfeldCenter.pivotalCategory →
      ∀ {X : DrinfeldCenter C} (g : X ⟶ X),
        (@catTrace _ _ _ _ P X g).f = catTrace g.f := by
    rintro P rfl X g
    rfl
  have hf := key _ hR (act f L v ≫ eqToHom (congrArg (tensorList f) h))
  refine Eq.trans ?_ (congrArg (endScalar k) hf)
  let _ : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
  exact (endScalar_eq_iff (X := 𝟙_ C).2
    (congrArg (fun g : 𝟙_ (DrinfeldCenter C) ⟶ _ => g.f) (endScalar_smul_id (k := k)
      (catTrace (act f L v ≫ eqToHom (congrArg (tensorList f) h)))).symm)).symm

namespace InducedLine

/-- Marked lines agree exactly when the states of their places do. -/
theorem mark_eq_iff {ι : Type w} : ∀ {L : List α} {P Q : ℕ → ι},
    mark L P = mark L Q ↔ ∀ q < L.length, P q = Q q
  | [], _, _ => ⟨fun _ q hq => absurd hq (Nat.not_lt_zero q), fun _ => rfl⟩
  | a :: L, P, Q => by
    rw [mark, mark, List.cons.injEq, Prod.mk.injEq, mark_eq_iff]
    refine ⟨fun h q hq => ?_, fun h => ⟨⟨rfl, h 0 (Nat.succ_pos _)⟩,
      fun q hq => h (q + 1) (Nat.succ_lt_succ hq)⟩⟩
    cases q with
    | zero => exact h.1.2
    | succ q => exact h.2 q (Nat.lt_of_succ_lt_succ hq)

variable {ι : Type w} [Fintype ι] {s : ι → C} (h : IsSplittingFamily k s)
  (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) (δ : ι → k) (X : α → C) [HasFiniteBiproducts C]
  (h1 : 𝟙 (𝟙_ C) ≠ 0) (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C))
  (hδ0 : ∀ i, δ i ≠ 0)

open Classical in
/-- **A closed word on induced objects is the sum over states of the traces of its blocks**: over
the states below the word and the new states at its letters, those that return above the word. -/
theorem traceScalar_act (i₀ : ι) {L : List α} {v : List (ℕ × Bool)}
    (hv : ∀ x ∈ v, x.1 + 1 < L.length) (htop : top L v = L) :
    traceScalar k _ (act (inducedObj h ψ δ X h1 hδ hδ0) L v ≫
        eqToHom (congrArg (tensorList (inducedObj h ψ δ X h1 hδ hδ0)) htop)).f =
      ∑ P : Fin L.length → ι, ∑ j : Fin v.length → ι,
        if hj : LineMove.top (mark L (extend i₀ P)) (stateMoves h ψ δ X v j) =
            mark L (extend i₀ P) then
          traceScalar k _ (LineMove.act (mark L (extend i₀ P)) (stateMoves h ψ δ X v j) ≫
            eqToHom (congrArg (tensorList (stateObj s X)) hj))
        else 0 := by
  have hproj : ∀ {L' : List α} (e : L' = L) (Q P : ℕ → ι),
      lineIncl h ψ δ X h1 hδ hδ0 L' Q ≫
          (eqToHom (congrArg (tensorList (inducedObj h ψ δ X h1 hδ hδ0)) e)).f ≫
            lineProj h ψ δ X h1 hδ hδ0 L P =
        if hPQ : mark L' Q = mark L P then
          eqToHom (congrArg (tensorList (stateObj s X)) hPQ) else 0 := by
    intro L' e Q P
    subst e
    refine ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (lineIncl_comp_lineProj h ψ δ X h1 hδ hδ0 L' Q P)).trans ?_
    by_cases hq : ∀ q < L'.length, Q q = P q
    · rw [dif_pos hq, dif_pos (mark_congr hq)]
    · rw [dif_neg hq, dif_neg (mt mark_eq_iff.1 hq)]
  set F := inducedObj h ψ δ X h1 hδ hδ0
  set e := (eqToHom (congrArg (tensorList F) htop)).f
  calc
    _ = ∑ P : Fin L.length → ι, traceScalar k _ (lineProj h ψ δ X h1 hδ hδ0 L (extend i₀ P) ≫
          lineIncl h ψ δ X h1 hδ hδ0 L (extend i₀ P) ≫ (act F L v).f ≫ e) := by
      rw [← map_sum]
      simp only [← Category.assoc, ← Preadditive.sum_comp]
      rw [sum_lineProj_comp_lineIncl]
      exact congrArg (traceScalar k _) (congrArg (· ≫ e) (Category.id_comp _).symm)
    _ = ∑ P : Fin L.length → ι, traceScalar k _ ((lineIncl h ψ δ X h1 hδ hδ0 L (extend i₀ P) ≫
          (act F L v).f ≫ e) ≫ lineProj h ψ δ X h1 hδ hδ0 L (extend i₀ P)) :=
      Finset.sum_congr rfl fun P _ => traceScalar_comp_comm _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [Category.assoc]
      rw [← Category.assoc, lineIncl_comp_act h ψ δ X h1 hδ hδ0 L v hv, Preadditive.sum_comp,
        map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Category.assoc, hproj htop]
      have hm := top_mark h ψ δ X L v hv (extend i₀ P) j
      by_cases hj : LineMove.top (mark L (extend i₀ P)) (stateMoves h ψ δ X v j) =
          mark L (extend i₀ P)
      · rw [dif_pos hj, dif_pos (hm.symm.trans hj), Category.assoc, eqToHom_trans]
      · rw [dif_neg hj, dif_neg fun e => hj (hm.trans e), comp_zero, map_zero]

end InducedLine

end Canon
