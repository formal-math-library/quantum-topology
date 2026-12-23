import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SegalPullback
import Canon.TangleGeneral.Free.Proofs.Segal.Glue

/-!
# Segal squares of continuous families of labelled tangles are strict pullbacks

In each direction a family on `p + q + 1` intervals is the same as a family on `p + 1` and one on
`q + 1` intervals with the same selection of the shared interval.

## Main results

* `TangleGeneral.Segal.eq_of_select_eq`, `exists_select_eq`: families over a concatenation.
* `TangleGeneral.Segal.isPullback_segalSquare`: the Segal squares are pullback squares.
-/

open CategoryTheory Simplicial Opposite Limits Set Canon.Bordism HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (labelModel label_regridLabels_of_mem)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Segal

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K₀ K₁ K₂ : Fin (k + n) → ℕ} {l : ℕ}

variable {i : Fin (k + n)} {g₁ : ∀ j, Fin (K₁ j + 1) →o Fin (K j + 1)}
  {g₂ : ∀ j, Fin (K₂ j + 1) →o Fin (K j + 1)} {c₁ : ∀ j, Fin (K₀ j + 1) →o Fin (K₁ j + 1)}
  {c₂ : ∀ j, Fin (K₀ j + 1) →o Fin (K₂ j + 1)} {L : SimplexCategoryᵒᵖ}

/-- The intervals of selected members are the selected intervals. -/
theorem intervals_select (v : ((labelModel π).level K).obj L)
    (g : ∀ j, Fin (K₁ j + 1) →o Fin (K j + 1)) (v' : ((labelModel π).level K₁).obj L)
    (hv' : ∀ s, v'.1 s = (labelModel π).select g (v.1 s)) :
    (CutModel.intervals v' : IntervalGrid K₁ L.unop.len) =
      IntervalGrid.reindex (CutModel.intervals v) g (𝟙 L.unop) :=
  intervals_eq_reindex fun s ↦ by rw [Canon.TopologicalSimplex.map_id]; exact hv' s

/-- Members with the same selections have the same labels in the selected box. -/
theorem label_eq_of_select_eq {g : ∀ j, Fin (K₁ j + 1) →o Fin (K j + 1)} {μ μ' : TangMember π K}
    (h : (labelModel π).select g μ = (labelModel π).select g μ')
    {e : Canon.Bordism.Ambient (k + n)}
    (he : e ∈ timesInside (fun j x ↦ μ.base.lo j (g j x)) fun j x ↦ μ.base.hi j (g j x)) :
    μ.label e = μ'.label e := by
  have he' : e ∈ timesInside (fun j x ↦ μ'.base.lo j (g j x)) fun j x ↦ μ'.base.hi j (g j x) := by
    have hlo : (fun j x ↦ μ.base.lo j (g j x)) = fun j x ↦ μ'.base.lo j (g j x) :=
      congrArg (fun ν : TangMember π K₁ ↦ ν.base.lo) h
    have hhi : (fun j x ↦ μ.base.hi j (g j x)) = fun j x ↦ μ'.base.hi j (g j x) :=
      congrArg (fun ν : TangMember π K₁ ↦ ν.base.hi) h
    rwa [← hlo, ← hhi]
  exact (label_regridLabels_of_mem _ he).symm.trans
    ((congrArg (fun ν : TangMember π K₁ ↦ ν.label e) h).trans (label_regridLabels_of_mem _ he'))

variable (π) in
/-- Families over a concatenation with the same selections of the two rows are equal. -/
theorem eq_of_select_eq (h : IsConcatenation i g₁ g₂ c₁ c₂)
    {v v' : ((labelModel π).level K).obj L}
    (h₁ : ∀ s, (labelModel π).select g₁ (v.1 s) = (labelModel π).select g₁ (v'.1 s))
    (h₂ : ∀ s, (labelModel π).select g₂ (v.1 s) = (labelModel π).select g₂ (v'.1 s)) :
    v = v' := by
  refine Subtype.ext (funext fun s ↦ ?_)
  let w₁ : ((labelModel π).level K₁).obj L := ⟨_, CutModel.isFamily_select v.2 g₁⟩
  let w₂ : ((labelModel π).level K₂).obj L := ⟨_, CutModel.isFamily_select v.2 g₂⟩
  have hI : CutModel.intervals v = CutModel.intervals v' := IntervalGrid.eq_of_reindex_eq h
    ((intervals_select v g₁ w₁ fun _ ↦ rfl).symm.trans (intervals_select v' g₁ w₁ h₁))
    ((intervals_select v g₂ w₂ fun _ ↦ rfl).symm.trans (intervals_select v' g₂ w₂ h₂))
  refine eq_of_label_eq v.2 v'.2
    (funext₂ fun j x ↦ congrArg (fun J : IntervalGrid K L.unop.len ↦ (J j).lo x s) hI)
    (funext₂ fun j x ↦ congrArg (fun J : IntervalGrid K L.unop.len ↦ (J j).hi x s) hI) fun e he ↦ ?_
  rcases (IntervalGrid.mem_box_reindex_or h (CutModel.intervals v)
      (q := (e.2, s)) he) with hb | hb
  · refine label_eq_of_select_eq (h₁ s) fun j ↦ ?_
    have := hb j
    simp only [IntervalGrid.reindex_lo_apply, IntervalGrid.reindex_hi_apply] at this
    exact this
  · refine label_eq_of_select_eq (h₂ s) fun j ↦ ?_
    have := hb j
    simp only [IntervalGrid.reindex_lo_apply, IntervalGrid.reindex_hi_apply] at this
    exact this

variable {J : IntervalGrid K L.unop.len} {g : ∀ j, Fin (K₁ j + 1) →o Fin (K j + 1)}
  {v₁ : ((labelModel π).level K₁).obj L}

/-- A family with selected intervals of a grid has the selected endpoints. -/
theorem base_eq_of_reindex_eq (hJ : J.reindex g (𝟙 L.unop) = CutModel.intervals v₁)
    (j : Fin (k + n)) (x : Fin (K₁ j + 1)) (s : Canon.TopologicalSimplex L.unop.len) :
    (v₁.1 s).base.lo j x = (J j).lo (g j x) s ∧ (v₁.1 s).base.hi j x = (J j).hi (g j x) s :=
  ⟨((J.reindex_lo_apply g j x s).symm.trans
      (congrArg (fun I : IntervalGrid K₁ L.unop.len ↦ (I j).lo x s) hJ)).symm,
    ((J.reindex_hi_apply g j x s).symm.trans
      (congrArg (fun I : IntervalGrid K₁ L.unop.len ↦ (I j).hi x s) hJ)).symm⟩

/-- A grid lies inside a family with selected intervals of it wherever it lies inside these. -/
theorem refinesOn_of_reindex_eq (hJ : J.reindex g (𝟙 L.unop) = CutModel.intervals v₁)
    {U : Set ((Fin (k + n) → ℝ) × Canon.TopologicalSimplex L.unop.len)}
    (r : J.RefinesOn (J.reindex g (𝟙 L.unop)) U) :
    RefinesOn (ParamGrid.ofIntervalGrid J) v₁.1 U := fun q hq hU ↦
  ⟨fun j ↦ by simpa [base_eq_of_reindex_eq hJ] using r.mem_box q hq hU j,
    fun j x hx ↦ by simpa [base_eq_of_reindex_eq hJ] using r.mem_interval q hq hU j x hx⟩

/-- A family with the intervals of a grid selects a family with selected intervals of it once
they have the same labels in the selected box. -/
theorem select_eq_of_label_eq (hJ : J.reindex g (𝟙 L.unop) = CutModel.intervals v₁)
    {v : Canon.TopologicalSimplex L.unop.len → TangMember π K} (hv : IsTangFamily v)
    (hvJ : ∀ s, (v s).base.lo = ((ParamGrid.ofIntervalGrid J).lo · · s) ∧
      (v s).base.hi = ((ParamGrid.ofIntervalGrid J).hi · · s))
    (e₁ : ∀ s e, (e.2, s) ∈ J.box → (e.2, s) ∈ (J.reindex g (𝟙 L.unop)).box →
      (v s).label e = (v₁.1 s).label e) (s : Canon.TopologicalSimplex L.unop.len) :
    (labelModel π).select g (v s) = v₁.1 s := by
  have lv : ∀ j x, (v s).base.lo j x = (J j).lo x s := fun j x ↦
    congrFun (congrFun (hvJ s).1 j) x
  have uv : ∀ j x, (v s).base.hi j x = (J j).hi x s := fun j x ↦
    congrFun (congrFun (hvJ s).2 j) x
  refine eq_of_label_eq (CutModel.isFamily_select (M := labelModel π) hv g) v₁.2
    (funext₂ fun j x ↦ (lv _ _).trans (base_eq_of_reindex_eq hJ j x s).1.symm)
    (funext₂ fun j x ↦ (uv _ _).trans (base_eq_of_reindex_eq hJ j x s).2.symm) fun e he ↦ ?_
  have hb : (e.2, s) ∈ (J.reindex g (𝟙 L.unop)).box := fun j ↦ by
    rw [IntervalGrid.reindex_lo_apply, IntervalGrid.reindex_hi_apply, ← lv, ← uv]
    exact he j
  exact (label_regridLabels_of_mem _ he).trans
    (e₁ s e (by simpa using J.mapsTo_box_reindex g (𝟙 L.unop) hb) hb)

variable (π) in
/-- Families over the two rows with the same shared interval are the selections of a family over
the concatenation. -/
theorem exists_select_eq (h : IsConcatenation i g₁ g₂ c₁ c₂)
    (v₁ : ((labelModel π).level K₁).obj L) (v₂ : ((labelModel π).level K₂).obj L)
    (h₀ : ∀ s, (labelModel π).select c₁ (v₁.1 s) = (labelModel π).select c₂ (v₂.1 s)) :
    ∃ v : ((labelModel π).level K).obj L, (∀ s, (labelModel π).select g₁ (v.1 s) = v₁.1 s) ∧
      ∀ s, (labelModel π).select g₂ (v.1 s) = v₂.1 s := by
  let w : ((labelModel π).level K₀).obj L := ⟨_, CutModel.isFamily_select v₁.2 c₁⟩
  obtain ⟨J, hJ₁, hJ₂⟩ :=
    IntervalGrid.exists_concat h (CutModel.intervals v₁) (CutModel.intervals v₂)
      ((intervals_select v₁ c₁ w fun _ ↦ rfl).symm.trans (intervals_select v₂ c₂ w h₀))
  obtain ⟨v, hv, hg, e₁, e₂⟩ := exists_of_cover v₁.2 v₂.2 (ParamGrid.ofIntervalGrid J)
    (U := (J.reindex g₁ (𝟙 L.unop)).box) (V := (J.reindex g₂ (𝟙 L.unop)).box)
    (IntervalGrid.isOpen_box _) (IntervalGrid.isOpen_box _)
    (fun q hq ↦ J.mem_box_reindex_or h hq) (refinesOn_of_reindex_eq hJ₁ (h.refinesOn_left J))
    (refinesOn_of_reindex_eq hJ₂ (h.refinesOn_right J)) fun s e _ hU hV ↦ by
      have hm := J.mem_box_middle h hU hV
      have hc₁ : e ∈ timesInside (fun j x ↦ (v₁.1 s).base.lo j (c₁ j x))
          (fun j x ↦ (v₁.1 s).base.hi j (c₁ j x)) := fun j ↦ by
        simpa [base_eq_of_reindex_eq hJ₁] using hm j
      have hc₂ : e ∈ timesInside (fun j x ↦ (v₂.1 s).base.lo j (c₂ j x))
          (fun j x ↦ (v₂.1 s).base.hi j (c₂ j x)) := fun j ↦ by
        simpa [h.comm_apply, base_eq_of_reindex_eq hJ₂] using hm j
      exact (label_regridLabels_of_mem _ hc₁).symm.trans
        ((congrArg (fun μ : TangMember π K₀ ↦ μ.label e) (h₀ s)).trans
          (label_regridLabels_of_mem _ hc₂))
  exact ⟨⟨v, hv⟩, select_eq_of_label_eq hJ₁ hv hg e₁, select_eq_of_label_eq hJ₂ hv hg e₂⟩

variable (π) in
/-- **The Segal squares of continuous families of labelled tangles are pullback squares.** -/
theorem isPullback_segalSquare (i : Fin (k + n)) (K : Fin (k + n) → SimplexCategory) (p q : ℕ) :
    let S := HigherCat.NUpleSimplicialSpace.slice (labelModel π).diagram i K
    IsPullback (S.map (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op)
      (S.map (SimplexCategory.subinterval (n := p + q) p q le_rfl).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op) := by
  intro S
  rw [← HigherCat.Bridge.frontIncl_eq, ← HigherCat.Bridge.backIncl_eq]
  let F : Fin (k + n) → SimplexCategory ⥤ SimplexCategory := fun j ↦
    if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (K j)
  have hcat := isConcatenation_direction F (if_pos rfl) (fun j hj ↦ ⟨K j, if_neg hj⟩) p q
  refine IsPullback.of_forall_isPullback_app fun L ↦ ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y hxy ↦ ?_, fun x₁ x₂ hx ↦ ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← S.map_comp, ← S.map_comp, ← op_comp,
      ← op_comp, Canon.SimplicialSpace.frontIncl_comp_last]
  · exact eq_of_select_eq π hcat (fun s ↦ congrFun (congrArg Subtype.val hxy.1) s)
      fun s ↦ congrFun (congrArg Subtype.val hxy.2) s
  · obtain ⟨v, e₁, e₂⟩ :=
      exists_select_eq π hcat x₁ x₂ fun s ↦ congrFun (congrArg Subtype.val hx) s
    exact ⟨v, Subtype.ext (funext e₁), Subtype.ext (funext e₂)⟩

end TangleGeneral.Segal
