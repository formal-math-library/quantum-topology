import Canon.TangleGeneral.Labels.Proofs.LabelSub

/-!
# Transferring the locality of a union of two subdiagrams

A map of diagrams that is local on two subdiagrams, on their common part and on the whole
carries the locality of the union of two subdiagrams of the target back to that of the source.
This moves excision for labels between models of the tangles.

## Main results

* `TangleGeneral.Local.Sub.isLocal_union_ι_of_map`: the transfer along a map.
-/

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace TangleGeneral.Local.Sub

variable {N : ℕ} {F G : Diagram N}

/-- A map sending a subdiagram into another, as a map between them. -/
abbrev restrictAlong (φ : F ⟶ G) {s : Sub F} {s' : Sub G}
    (h : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      s.Mem z → s'.Mem ((φ.app d).app l z)) : s.toDiagram ⟶ s'.toDiagram :=
  lift (s.ι ≫ φ) s' fun z ↦ h z.1 z.2

/-- **Transfer.** If a map is local on the whole, on two subdiagrams and on their common part,
and the union of their images is local in the target, then their union is local in the source. -/
theorem isLocal_union_ι_of_map (φ : F ⟶ G) {r s t : Sub F} {r' s' t' : Sub G}
    (hrs : r ≤ s) (hrt : r ≤ t)
    (hst : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      s.Mem z → t.Mem z → r.Mem z)
    (hrs' : r' ≤ s') (hrt' : r' ≤ t')
    (hst' : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (G.obj d).obj l),
      s'.Mem z → t'.Mem z → r'.Mem z)
    (hr : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      r.Mem z → r'.Mem ((φ.app d).app l z))
    (hs : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      s.Mem z → s'.Mem ((φ.app d).app l z))
    (ht : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      t.Mem z → t'.Mem ((φ.app d).app l z))
    (hφ : IsLocal φ) (hφr : IsLocal (restrictAlong φ hr)) (hφs : IsLocal (restrictAlong φ hs))
    (hφt : IsLocal (restrictAlong φ ht)) (h : IsLocal (union s' t').ι) :
    IsLocal (union s t).ι := by
  let ru := restrictAlong φ (s := union s t) (s' := union s' t') fun z hz ↦ hz.imp (hs z) (ht z)
  have wa : homOfLE hrs ≫ restrictAlong φ hs = restrictAlong φ hr ≫ homOfLE hrs' :=
    (cancel_mono s'.ι).1 rfl
  have wb : homOfLE hrt ≫ restrictAlong φ ht = restrictAlong φ hr ≫ homOfLE hrt' :=
    (cancel_mono t'.ι).1 rfl
  have wc : homOfLE (le_union_left s t) ≫ ru =
      restrictAlong φ hs ≫ homOfLE (le_union_left s' t') := (cancel_mono (union s' t').ι).1 rfl
  have wd : homOfLE (le_union_right s t) ≫ ru =
      restrictAlong φ ht ≫ homOfLE (le_union_right s' t') := (cancel_mono (union s' t').ι).1 rfl
  have hu : IsLocal ru := IsLocal.pushout_map (isPushout_union hrs hrt hst)
    (isPushout_union hrs' hrt' hst') wa wb wc wd hφr hφs hφt
  have e : ru ≫ (union s' t').ι = (union s t).ι ≫ φ := rfl
  exact hφ.of_comp_right (e ▸ hu.comp h)

end TangleGeneral.Local.Sub
