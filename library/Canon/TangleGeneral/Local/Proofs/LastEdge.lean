import Canon.TangleGeneral.Local.Proofs.LastSimplex
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Local subdiagrams times the edge in a new last direction

When the inclusion of a subdiagram `X` of `M` is local, so is that of the union of both ends with
`X` times the edge in the product of `M` with the edge of a new last direction: each end is
attached along the local inclusion of `X` in it.

## Main definitions

* `TangleGeneral.Local.Sub.timesLast X v`: a subdiagram times a simplex.
* `TangleGeneral.Local.Sub.edgeFrame X`: both ends of the edge with `X` times the edge.

## Main results

* `TangleGeneral.Local.Sub.isLocal_timesLast_ι`, `TangleGeneral.Local.Sub.isLocal_edgeFrame_ι`.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Local.Sub

variable {N : ℕ} {M : Diagram N} (X : Sub M) (v : SimplexCategory)

/-- A subdiagram times a simplex in a new last direction. -/
def timesLast : Sub ((Local.timesLast v).obj M) :=
  ofMem (fun z ↦ X.Mem z.1) (fun f _ h ↦ X.mem_map f h)
    fun a _ _ h ↦ X.mem_app ((initFunctor N).op.map a) h

/-- A map of simplices of the new direction. -/
def lastMap {v w : SimplexCategory} (f : v ⟶ w) :
    (Local.timesLast v).obj M ⟶ (Local.timesLast w).obj M where
  app _ :=
    { app := fun _ ↦ ↾fun z ↦ (z.1, ULift.up (z.2.down ≫ f))
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ a := by
    ext l z : 4
    exact Prod.ext rfl (ULift.ext _ _ (Category.assoc _ _ _))

/-- The inclusion of the product with a subdiagram is the product of its inclusion. -/
def timesLastLift : (Local.timesLast v).obj X.toDiagram ⟶ (timesLast X v).toDiagram :=
  lift ((Local.timesLast v).map X.ι) _ fun z ↦ z.1.2

instance : IsIso (timesLastLift X v) :=
  isIso_lift ((Local.timesLast v).map X.ι) (timesLast X v) (fun z ↦ z.1.2)
    (fun {_ _} _ _ e ↦ Prod.ext (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :))
    fun z hz ↦ ⟨(⟨z.1, hz⟩, z.2), rfl⟩

variable {X}

/-- The product of a local subdiagram with a simplex is local. -/
theorem isLocal_timesLast_ι (hX : IsLocal X.ι) : IsLocal (timesLast X v).ι :=
  IsLocal.of_comp_left (isLocal_of_isIso (timesLastLift X v)) hX.timesLast

variable (X)

/-- **Both ends of the edge with a subdiagram times the edge.** -/
def edgeFrame : Sub ((Local.timesLast ⦋1⦌).obj M) :=
  ofMem (fun z ↦ ¬ Function.Surjective z.2.down.toOrderHom ∨ X.Mem z.1)
    (fun f _ h ↦ h.imp id (X.mem_map f))
    fun a _ _ h ↦ h.imp
      (fun h hs ↦ h fun y ↦
        let ⟨x, hx⟩ := hs y; ⟨(a.unop (Fin.last N)).toOrderHom x, hx⟩)
      (X.mem_app ((initFunctor N).op.map a))

/-- A map to an edge misses an end exactly when it is constant at one of them. -/
theorem not_surjective_edge_iff {α : Type*} (f : α → Fin 2) :
    ¬ Function.Surjective f ↔ (∀ y, f y = 0) ∨ ∀ y, f y = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨b, hb⟩ := not_forall.1 h
    rw [not_exists] at hb
    fin_cases b
    · exact Or.inr fun y ↦ Fin.eq_one_of_ne_zero _ (hb y)
    · exact Or.inl fun y ↦ (Fin.exists_fin_two.1 ⟨f y, rfl⟩).resolve_right (hb y)
  · rintro (h | h) hs
    · obtain ⟨y, hy⟩ := hs 1
      exact absurd ((h y).symm.trans hy) (by decide)
    · obtain ⟨y, hy⟩ := hs 0
      exact absurd (hy.symm.trans (h y)) (by decide)

/-- A subdiagram containing a local one along a local inclusion is local. -/
theorem _root_.TangleGeneral.Local.IsLocal.ι_of_homOfLE {F : Diagram N} {s t : Sub F} {h : s ≤ t}
    (hh : IsLocal (homOfLE h)) (hs : IsLocal s.ι) : IsLocal t.ι :=
  IsLocal.of_comp_left hh hs

/-- The end `b` of the edge. -/
def edgeEnd (b : Fin 2) : Sub ((Local.timesLast ⦋1⦌).obj M) :=
  ofMem (fun z ↦ ∀ y, z.2.down.toOrderHom y = b) (fun _ _ h ↦ h)
    fun a _ _ h y ↦ h ((a.unop (Fin.last N)).toOrderHom y)

/-- A vertex of the edge, as a map. -/
abbrev edgeVertex (b : Fin 2) : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  (⦋0⦌ : SimplexCategory).const ⦋1⦌ b

variable {X}

/-- Attaching an end of the edge along a local subdiagram is local. -/
theorem isLocal_homOfLE_union_edgeEnd (hX : IsLocal X.ι)
    {V : Sub ((Local.timesLast ⦋1⦌).obj M)} (hV : timesLast X ⦋1⦌ ≤ V) (b : Fin 2)
    (hb : ∀ {K : (Fin (N + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (((Local.timesLast ⦋1⦌).obj M).obj K).obj l),
      (edgeEnd b).Mem z → V.Mem z → X.Mem z.1) :
    IsLocal (homOfLE (le_union_left V (edgeEnd (M := M) b))) := by
  have hend : ∀ {K : (Fin (N + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (((Local.timesLast ⦋0⦌).obj M).obj K).obj l),
      (edgeEnd b).Mem (((lastMap (edgeVertex b)).app K).app l z) := fun z y ↦ rfl
  refine isLocal_of_attach (lastMap (edgeVertex b)) _ (fun z ↦ Or.inr (hend z))
    (fun z hz ↦ hz.imp id fun h ↦ ⟨(z.1, ULift.up
      (SimplexCategory.isTerminalZero.from _)), Prod.ext rfl (ULift.ext _ _ ?_)⟩)
    (fun y y' _ _ e ↦ Prod.ext (congrArg Prod.fst e :)
      (ULift.ext _ _ (SimplexCategory.isTerminalZero.hom_ext _ _))) ?_
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y ↦ ?_))
    exact (h y).symm
  have e : preimage (lastMap (edgeVertex b)) V = timesLast X ⦋0⦌ := by
    refine Sub.ext fun z ↦ ⟨fun h ↦ hb _ (hend z) h, fun h ↦ ?_⟩
    exact hV _ h
  rw [e]
  exact isLocal_timesLast_ι _ hX

/-- **Both ends of the edge with a local subdiagram times the edge are local.** -/
theorem isLocal_edgeFrame_ι (hX : IsLocal X.ι) : IsLocal (edgeFrame X).ι := by
  let S := timesLast X ⦋1⦌
  let S₀ := union S (edgeEnd 0)
  have h₀ : IsLocal (homOfLE (le_union_left S (edgeEnd (M := M) 0))) :=
    isLocal_homOfLE_union_edgeEnd hX le_rfl 0 fun _ _ h ↦ h
  have h₁ : IsLocal (homOfLE (le_union_left S₀ (edgeEnd (M := M) 1))) :=
    isLocal_homOfLE_union_edgeEnd hX (le_union_left _ _) 1 fun z h₁ h ↦
      h.resolve_right fun h₀ ↦ absurd ((h₀ 0).symm.trans (h₁ 0)) (by decide)
  have e : union S₀ (edgeEnd 1) = edgeFrame X := by
    refine Sub.ext fun z ↦ ?_
    refine Iff.trans ?_ (or_congr (not_surjective_edge_iff z.2.down.toOrderHom).symm Iff.rfl)
    exact ⟨fun h ↦ h.elim (fun h ↦ h.elim Or.inr fun h ↦ Or.inl (Or.inl h))
      fun h ↦ Or.inl (Or.inr h),
      fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr)
        fun h ↦ Or.inl (Or.inl h)⟩
  have hS : IsLocal (union S₀ (edgeEnd 1)).ι :=
    IsLocal.ι_of_homOfLE h₁ (IsLocal.ι_of_homOfLE h₀ (isLocal_timesLast_ι ⦋1⦌ hX))
  rwa [e] at hS

end TangleGeneral.Local.Sub
