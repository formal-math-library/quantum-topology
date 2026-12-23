import Canon.TangleGeneral.Labels.Proofs.Labelled
import Canon.Lemmas.Tangle.Higher.VerticalFibre

/-!
# Curves with marks

A marked family of curves is a family of framed curves with a continuous covector at every point,
the label of a framed function of one variable. Forgetting the marks gives the framed curves.

## Main definitions

* `TangleGeneral.Generation.MarkedSimplex`, `Marked`: the marked families of curves.
* `TangleGeneral.Generation.Marked.forget`: forgetting the marks.
-/

open CategoryTheory Opposite Simplicial HigherBord HigherTangle
open TangleGeneral.Labels (points)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- A family of framed curves in `k + 1` box coordinates with a covector at every point. -/
structure MarkedSimplex (kk : Fin (k + 1) → ℕ) (l : ℕ) extends TangSimplex 0 k 1 kk l where
  /-- The covector at a point. -/
  mark : C(points M, Fin (k + 1) → ℝ)

namespace MarkedSimplex

variable {kk kk' : Fin (k + 1) → ℕ} {l m : ℕ}

/-- The covector at a point of the total space. -/
def markAt (σ : MarkedSimplex kk l) {x : Total 0 (k + 1) l} (hx : x ∈ σ.M) : Fin (k + 1) → ℝ :=
  σ.mark ⟨(euclid 0 (k + 1) (x.1, x.2.1), x.2.2), euclid_mem_fibre hx⟩

/-- The marks of a family depend continuously on the point. -/
theorem continuous_markAt (σ : MarkedSimplex kk l) :
    Continuous fun y : σ.M ↦ σ.markAt y.2 :=
  σ.mark.continuous.comp ((((euclid 0 (k + 1)).continuous.comp
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)

/-- Two marked families with equal families and equal marks are equal. -/
theorem ext_mark {σ τ : MarkedSimplex kk l} (h : σ.toTangSimplex = τ.toTangSimplex)
    (hm : ∀ q (hq : q ∈ {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l |
      q.1 ∈ fibre σ.M q.2}) (hq' : q.1 ∈ fibre τ.M q.2),
      σ.mark ⟨q, hq⟩ = τ.mark ⟨q, hq'⟩) : σ = τ := by
  obtain ⟨σ₀, μ⟩ := σ
  obtain ⟨τ₀, ν⟩ := τ
  obtain rfl : σ₀ = τ₀ := h
  obtain rfl : μ = ν := ContinuousMap.ext fun q ↦ hm q.1 q.2 q.2
  rfl

/-- The pull back along a map of vertex sets. -/
def spatial (f : Fin m.succ → Fin l.succ) (σ : MarkedSimplex kk l) : MarkedSimplex kk m where
  toTangSimplex := σ.toTangSimplex.spatial f
  mark := σ.mark.comp ⟨fun q ↦ ⟨(q.1.1, ExtSimplex.map f q.1.2), q.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk ((ExtSimplex.continuous_map f).comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

/-- The restriction to selected intervals. -/
def reindex (g : ∀ i : Fin (k + 1), Fin (kk' i).succ →o Fin (kk i).succ)
    (σ : MarkedSimplex kk l) : MarkedSimplex kk' l where
  toTangSimplex := σ.toTangSimplex.reindex g
  mark := σ.mark.comp ⟨fun q ↦ ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (σ : MarkedSimplex kk l) : σ.spatial id = σ :=
  ext_mark (TangSimplex.spatial_id _) fun q _ _ ↦
    congrArg σ.mark (Subtype.ext (Prod.ext rfl (ExtSimplex.map_id q.2)))

/-- Pulling back in two steps is pulling back along the composite. -/
theorem spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (σ : MarkedSimplex kk l') : σ.spatial (g ∘ f) = (σ.spatial g).spatial f :=
  ext_mark (TangSimplex.spatial_comp f g _) fun q _ _ ↦
    congrArg σ.mark (Subtype.ext (Prod.ext rfl (ExtSimplex.map_comp f g q.2)))

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (σ : MarkedSimplex kk l) : σ.reindex (fun _ ↦ OrderHom.id) = σ :=
  ext_mark (TangSimplex.reindex_id _) fun _ _ _ ↦ rfl

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {kk'' : Fin (k + 1) → ℕ}
    (g : ∀ i : Fin (k + 1), Fin (kk' i + 1) →o Fin (kk i + 1))
    (h : ∀ i : Fin (k + 1), Fin (kk'' i + 1) →o Fin (kk' i + 1)) (σ : MarkedSimplex kk l) :
    (σ.reindex g).reindex h = σ.reindex fun i ↦ (g i).comp (h i) :=
  ext_mark (TangSimplex.reindex_comp g h _) fun _ _ _ ↦ rfl

/-- Pulling back commutes with selecting intervals. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i : Fin (k + 1), Fin (kk' i + 1) →o Fin (kk i + 1)) (σ : MarkedSimplex kk l) :
    (σ.reindex g).spatial f = (σ.spatial f).reindex g :=
  ext_mark (TangSimplex.spatial_reindex f g _) fun _ _ _ ↦ rfl

end MarkedSimplex

/-- The multisimplicial space of marked curves. -/
def Marked (k : ℕ) : (Fin (k + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L ↦ MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len
      map := fun f ↦ TypeCat.ofHom (MarkedSimplex.spatial f.unop.toOrderHom)
      map_id := fun L ↦ by
        ext σ : 3
        exact MarkedSimplex.spatial_id σ
      map_comp := fun f g ↦ by
        ext σ : 3
        exact MarkedSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom σ }
  map g :=
    { app := fun L ↦ TypeCat.ofHom (MarkedSimplex.reindex fun i ↦ (g.unop i).toOrderHom)
      naturality := fun L L' f ↦ by
        ext σ : 3
        exact (MarkedSimplex.spatial_reindex f.unop.toOrderHom
          (fun i ↦ (g.unop i).toOrderHom) σ).symm }
  map_id K := by
    ext L σ : 4
    exact MarkedSimplex.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact (MarkedSimplex.reindex_comp (fun i ↦ (g.unop i).toOrderHom)
      (fun i ↦ (h.unop i).toOrderHom) σ).symm

/-- Forgetting the marks. -/
def Marked.forget (k : ℕ) : Marked k ⟶ Tang 0 k 1 where
  app _ :=
    { app := fun _ ↦ TypeCat.ofHom MarkedSimplex.toTangSimplex
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

end TangleGeneral.Generation
