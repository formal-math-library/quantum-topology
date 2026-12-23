import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.TangleGeneral.Generation.Proofs.StepLocal.InnerInflection
import Canon.TangleGeneral.Generation.Proofs.StepLocal.ModelDiagram
import Canon.TangleGeneral.Smoothing.Proofs.FramedModels

/-!
# The curves with only extrema or pair members up to trimming

The marked curves with framed heights whose members all have only extrema or are all pair members
up to trimming form a subdiagram of the marked curves.  Whether such a member keeps its inflection
in selected intervals is constant along a family, as the parameters of a simplex form a connected
space.

## Main definitions

* `TangleGeneral.Generation.pairUpToCurves k`: these curves.

## Main results

* `TangleGeneral.Generation.pairUpToCurves_le_framedCurves`: they have framed heights.
-/

open CategoryTheory Opposite Simplicial Set HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex baseMap)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {kk kk' : Fin (k + 1) → ℕ}

/-- All members have only extrema, or all are pair members up to trimming. -/
def AreExtremaOrPairs {P : Type}
    (v : P → TangMember (markProj (baseMap 0 k 1) (Fin (k + 1) → ℝ)) kk) : Prop :=
  (∀ s, IsMarkedAt (extremaCondition k) (v s)) ∨
    ∀ s, IsPairUpTo (v s).base (markValue (v s))

/-- **Selected intervals keep such families** over a connected space of parameters. -/
theorem AreExtremaOrPairs.select {P : Type} [TopologicalSpace P] [PreconnectedSpace P]
    {v : P → TangMember (markProj (baseMap 0 k 1) (Fin (k + 1) → ℝ)) kk}
    (hv : IsMarkedFamily (framedCondition k) v) (h : AreExtremaOrPairs v)
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) :
    AreExtremaOrPairs fun s ↦
      (markedCutModel (framedCondition k) (baseMap 0 k 1)).select g (v s) := by
  rcases h with h | h
  · exact Or.inl fun s ↦ (h s).regrid _ _
  have hclopen := isClopen_hasInnerInflection hv.isTangFamily.isMemberFamily
    (fun s e he ↦ hv.isTangFamily.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)) h g
  rcases isClopen_iff.1 hclopen with he | he
  · refine Or.inl fun s ↦ (((h s).select hv g).resolve_left fun hs ↦ ?_).2
    exact eq_empty_iff_forall_notMem.1 he s hs.1
  · exact Or.inr fun s ↦
      (((h s).select hv g).resolve_right fun hs ↦ hs.1 (eq_univ_iff_forall.1 he s)).2

/-- **The marked curves with framed heights with only extrema or pair members up to trimming.** -/
def pairUpToCurves (k : ℕ) : Sub (Marked k) :=
  Sub.ofMem (fun {K L} σ ↦ (framedCurves k).Mem σ ∧
      AreExtremaOrPairs (kk := fun i ↦ (K.unop i).len)
        (simplexMembers (n := 1) (MarkedSimplex.toLabelled σ)))
    (fun {K L L'} f σ h ↦ ⟨(framedCurves k).mem_map f h.1, by
      have e : simplexMembers (n := 1) (MarkedSimplex.toLabelled (((Marked k).obj K).map f σ)) =
          simplexMembers (n := 1) (MarkedSimplex.toLabelled σ) ∘
            ExtSimplex.map f.unop.toOrderHom :=
        (congrArg simplexMembers (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl)).trans
          (simplexMembers_spatial f.unop.toOrderHom (MarkedSimplex.toLabelled σ))
      rw [AreExtremaOrPairs, e]
      exact h.2.imp (fun h s ↦ h _) fun h s ↦ h _⟩)
    fun {K K'} a L σ h ↦ ⟨(framedCurves k).mem_app a h.1, by
      have := ExtSimplex.preconnectedSpace L.unop.len
      have e : simplexMembers (n := 1) (MarkedSimplex.toLabelled (((Marked k).map a).app L σ)) =
          fun s ↦ (markedCutModel (framedCondition k) (baseMap 0 k 1)).select
            (fun i ↦ (a.unop i).toOrderHom)
            (simplexMembers (n := 1) (MarkedSimplex.toLabelled σ) s) :=
        (congrArg simplexMembers (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl)).trans
          (simplexMembers_reindex (fun i ↦ (a.unop i).toOrderHom) (MarkedSimplex.toLabelled σ))
      rw [e]
      exact AreExtremaOrPairs.select ((isReadBy_framedCondition k σ).2 h.1) h.2 _⟩

/-- These curves have framed heights. -/
theorem pairUpToCurves_le_framedCurves (k : ℕ) : pairUpToCurves k ≤ framedCurves k :=
  fun _ _ _ h ↦ h.1

/-- The members of these curves. -/
theorem mem_pairUpToCurves_iff {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len) :
    (pairUpToCurves k).Mem (K := K) (l := L) σ ↔ σ.HasPoints framedPoint ∧
      ((∀ s, IsMarkedAt (extremaCondition k) (simplexMembers (n := 1) σ.toLabelled s)) ∨
        ∀ s, IsPairUpTo (simplexMembers (n := 1) σ.toLabelled s).base
          (markValue (simplexMembers (n := 1) σ.toLabelled s))) :=
  Iff.rfl

end TangleGeneral.Generation
