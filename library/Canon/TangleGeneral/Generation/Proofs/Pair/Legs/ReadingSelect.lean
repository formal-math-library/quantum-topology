import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Reading

/-!
# The reading of forms of a pair in selected intervals

Pair data whose arc keeps its form in selected intervals are data there of the selected family,
with the same sign and turns.  So the reading of forms of a pair is unchanged by selections.

## Main definitions

* `TangleGeneral.Generation.PairData.select`: the data in selected intervals.

## Main results

* `TangleGeneral.Generation.PairData.toMarked_select`: they give the selected family.
* `TangleGeneral.Generation.readForm_map`: the reading is unchanged.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk kk' : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)} {d : ∀ i, Fin (kk' i)}

namespace PairData

variable (D : PairData kk c l) (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
  (hd : D.arc.IsFormOf (D.toMarked.reindex g) d)

/-- **The data in selected intervals** where the arc keeps its form. -/
def select : PairData kk' d l :=
  { D with
    I := fun i ↦ (D.I i).reindex (g i)
    cell := hd.cell
    profile := hd.profile }

/-- **They give the selected family.** -/
theorem toMarked_select : (D.select g hd).toMarked = D.toMarked.reindex g :=
  MarkedSimplex.ext_mark (D.openCurve.tangle_reindex g D.isPlaced_openCurve).symm fun _ _ _ ↦ rfl

end PairData

variable {K K' : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} {J : Set ℝ}

/-- **The reading of forms is unchanged by selections.** -/
theorem readForm_map (g : K ⟶ K') (z : (pairPart J K : SSet.{0}).obj L)
    (h : ((Marked k).map g).app L z.1 ∈ (pairPart J K').obj L) :
    ((readForm J K').app L ⟨_, h⟩).1 = ((readForm J K).app L z).1 := by
  have hA : (formData z).arc.IsFormOf z.1 _ := toMarked_formData z ▸ (formData z).isFormOf_toMarked
  obtain ⟨d', A', hA', -⟩ := id h
  have e := hA.path_zero_eq_of_subset (ExtSimplex.vertex 0) hA' fun x hx ↦ ⟨hx.1, rfl⟩
  obtain ⟨d, hd⟩ := hA.exists_reindex_of_mem (ExtSimplex.vertex 0)
    (fun i ↦ (g.unop i).toOrderHom) (e ▸ (hA'.zero_mem_boxTimes _).2)
  have hd' := (congrArg (fun σ ↦ PairArc.IsFormOf (formData z).arc
    (MarkedSimplex.reindex (fun i ↦ (g.unop i).toOrderHom) σ) d) (toMarked_formData z)).mpr hd
  exact (readForm_eq (⟨_, h⟩ : (pairPart J K' : SSet.{0}).obj L)
    ((formData z).select _ hd') (((formData z).toMarked_select _ hd').trans
      (congrArg (MarkedSimplex.reindex fun i ↦ (g.unop i).toOrderHom)
        (toMarked_formData z)))).trans
    (readForm_eq z (formData z) (toMarked_formData z)).symm

end TangleGeneral.Generation
