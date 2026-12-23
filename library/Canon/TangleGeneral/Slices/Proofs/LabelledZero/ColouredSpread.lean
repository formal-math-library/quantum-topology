import Canon.TangleGeneral.DimensionZero.Proofs.Spread
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Coloured

/-!
# Coloured configurations over extended simplices

A spread configuration is coloured in a space `X` when each of its curves carries a continuous
map of the extended simplex to `X`.  Restriction to the standard simplex gives a coloured
configuration.

## Main definitions

* `TangleGeneral.DimensionZero.ColouredSpread X K l`, `colouredSpread X K`: the coloured spread
  configurations and their simplicial set at a multi-index.
* `TangleGeneral.DimensionZero.ColouredSpread.uncolour`: the spread configuration without colours.
* `TangleGeneral.DimensionZero.colouredRestrict X K`: restriction to the standard simplex.
-/

open CategoryTheory Simplicial Opposite InfinityCat HigherBord
open Canon (TopologicalSimplex)
open Canon.TopologicalSimplex (affinePoint)

noncomputable section

namespace TangleGeneral.DimensionZero

variable {X : Type} [TopologicalSpace X] {d l m a : ℕ}

/-- The pullback of a colour over the extended simplex along a map of vertices. -/
def colourSpatial (f : Fin (m + 1) → Fin (l + 1)) (u : C(ExtSimplex l, X)) : C(ExtSimplex m, X) :=
  u.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩

/-- The colour over the standard simplex of a colour over the extended one. -/
def colourRestrict (u : C(ExtSimplex l, X)) : C(TopologicalSimplex l, X) :=
  u.comp ⟨ExtCurve.extPoint, continuous_subtype_val.subtype_mk _⟩

/-- Restriction of colours commutes with pullbacks. -/
theorem colourRestrict_colourSpatial (f : Fin (m + 1) → Fin (l + 1)) (u : C(ExtSimplex l, X)) :
    colourRestrict (colourSpatial f u) =
      colourPull (fun k => stdSimplex.vertex (f k)) (colourRestrict u) :=
  ContinuousMap.ext fun t => congrArg u (ExtCurve.extPoint_affinePoint f t).symm

variable (X) in
/-- A spread configuration with a colour in `X` on each of its curves. -/
@[ext]
structure ColouredSpread (K : Fin d → SimplexCategory) (l : ℕ) where
  /-- The curves with their colours and cells. -/
  points : Finset (C(ExtSimplex l, X) × (ExtCurve d l × DeltaN.Cell K))
  /-- Curves which meet are one, with one colour. -/
  eq_of_toFun_eq : ∀ a ∈ points, ∀ b ∈ points, ∀ s, a.2.1.toFun s = b.2.1.toFun s → a = b
  /-- Cells order the coordinates. -/
  lt_of_cell_lt : ∀ a ∈ points, ∀ b ∈ points, ∀ i, a.2.2 i < b.2.2 i →
    ∀ s, a.2.1.toFun s i < b.2.1.toFun s i

namespace ColouredSpread

variable {K : Fin d → SimplexCategory}

open Classical in
/-- The configuration without its colours. -/
def uncolour (σ : ColouredSpread X K l) : Spread K l where
  points := σ.points.image Prod.snd
  eq_of_toFun_eq a₁ h₁ b₁ h₂ s h := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    rw [σ.eq_of_toFun_eq a ha b hb s h]
  lt_of_cell_lt a₁ h₁ b₁ h₂ i h s := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    exact σ.lt_of_cell_lt a ha b hb i h s

/-- The curves of the configuration without colours. -/
theorem mem_uncolour {σ : ColouredSpread X K l} {b : ExtCurve d l × DeltaN.Cell K} :
    b ∈ σ.uncolour.points ↔ ∃ u, (u, b) ∈ σ.points := by
  classical
  simp [uncolour]

/-- A configuration is determined by its curves and their colours: two configurations with the
same uncoloured one and a common colour on each of its curves are equal. -/
theorem ext_uncolour {σ τ : ColouredSpread X K l} (h : σ.uncolour = τ.uncolour)
    (hc : ∀ b u v, (u, b) ∈ σ.points → (v, b) ∈ τ.points → u = v) : σ = τ := by
  refine ColouredSpread.ext (Finset.ext fun ⟨u, b⟩ => ⟨fun hu => ?_, fun hu => ?_⟩)
  · obtain ⟨v, hv⟩ := mem_uncolour.1 (h ▸ mem_uncolour.2 ⟨u, hu⟩)
    exact hc b u v hu hv ▸ hv
  · obtain ⟨v, hv⟩ := mem_uncolour.1 (h.symm ▸ mem_uncolour.2 ⟨u, hu⟩)
    exact hc b v u hv hu ▸ hv

/-- The colour of a curve is unique. -/
theorem colour_eq (σ : ColouredSpread X K l) {u v : C(ExtSimplex l, X)}
    {b : ExtCurve d l × DeltaN.Cell K} (hu : (u, b) ∈ σ.points) (hv : (v, b) ∈ σ.points) :
    u = v :=
  congrArg Prod.fst (σ.eq_of_toFun_eq _ hu _ hv (ExtSimplex.vertex 0) rfl)

open Classical in
/-- A spread configuration with given colours on its curves. -/
def ofSpread (ρ : Spread K l) (c : ρ.points → C(ExtSimplex l, X)) : ColouredSpread X K l where
  points := ρ.points.attach.image fun b => (c b, b.1)
  eq_of_toFun_eq x₁ h₁ y₁ h₂ s h := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h₂
    rw [Subtype.ext (ρ.eq_of_toFun_eq _ x.2 _ y.2 s h)]
  lt_of_cell_lt x₁ h₁ y₁ h₂ i h s := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h₂
    exact ρ.lt_of_cell_lt _ x.2 _ y.2 i h s

/-- A spread configuration with colours has these curves and colours. -/
theorem mem_ofSpread {ρ : Spread K l} {c : ρ.points → C(ExtSimplex l, X)}
    {x : C(ExtSimplex l, X) × (ExtCurve d l × DeltaN.Cell K)} :
    x ∈ (ofSpread ρ c).points ↔ ∃ h : x.2 ∈ ρ.points, x.1 = c ⟨x.2, h⟩ := by
  classical
  simp only [ofSpread, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.2, rfl⟩
  · rintro ⟨h, e⟩
    exact ⟨⟨x.2, h⟩, Prod.ext e.symm rfl⟩

/-- A spread configuration with colours lies over it. -/
theorem uncolour_ofSpread (ρ : Spread K l) (c : ρ.points → C(ExtSimplex l, X)) :
    (ofSpread ρ c).uncolour = ρ := by
  refine Spread.ext (Finset.ext fun b => ?_)
  simp only [mem_uncolour, mem_ofSpread]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨c ⟨b, h⟩, h, rfl⟩⟩

open Classical in
/-- The pullback along the affine map of a map of vertices. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : ColouredSpread X K l) :
    ColouredSpread X K m where
  points := σ.points.image fun a => (colourSpatial f a.1, a.2.1.spatial f, a.2.2)
  eq_of_toFun_eq a₁ h₁ b₁ h₂ s h := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    rw [σ.eq_of_toFun_eq a ha b hb _ h]
  lt_of_cell_lt a₁ h₁ b₁ h₂ i h s := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    exact σ.lt_of_cell_lt a ha b hb i h _

/-- The curves of a pullback. -/
theorem mem_spatial {f : Fin (m + 1) → Fin (l + 1)} {σ : ColouredSpread X K l}
    {b : C(ExtSimplex m, X) × (ExtCurve d m × DeltaN.Cell K)} :
    b ∈ (σ.spatial f).points ↔
      ∃ a ∈ σ.points, (colourSpatial f a.1, a.2.1.spatial f, a.2.2) = b := by
  classical
  simp only [spatial, Finset.mem_image]

/-- Forgetting colours commutes with pullbacks. -/
theorem uncolour_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : ColouredSpread X K l) :
    (σ.spatial f).uncolour = σ.uncolour.spatial f := by
  classical
  refine Spread.ext ?_
  simp only [uncolour, spatial, Spread.spatial, Finset.image_image]
  rfl

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (σ : ColouredSpread X K l) : σ.spatial id = σ := by
  refine ColouredSpread.ext (Finset.ext fun b => ?_)
  have h : ∀ u : C(ExtSimplex l, X), colourSpatial id u = u := fun u =>
    ContinuousMap.ext fun s => congrArg u (ExtSimplex.map_id s)
  simp only [mem_spatial, h, ExtCurve.spatial_id, exists_eq_right]

/-- Pullbacks compose. -/
theorem spatial_comp (f : Fin (a + 1) → Fin (m + 1)) (g : Fin (m + 1) → Fin (l + 1))
    (σ : ColouredSpread X K l) : σ.spatial (g ∘ f) = (σ.spatial g).spatial f := by
  classical
  refine ColouredSpread.ext ?_
  simp only [spatial, Finset.image_image]
  refine Finset.image_congr fun x _ => Prod.ext ?_ (Prod.ext (ExtCurve.spatial_comp f g _) rfl)
  exact ContinuousMap.ext fun s => congrArg x.1 (ExtSimplex.map_comp f g s)

open Classical in
/-- The restriction to the standard simplex. -/
def restrict (σ : ColouredSpread X K l) : Coloured X K l where
  points := σ.points.image fun a => (colourRestrict a.1, a.2.1.restrict, a.2.2)
  eq_of_toFun_eq a₁ h₁ b₁ h₂ t h := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    rw [σ.eq_of_toFun_eq a ha b hb _ h]
  lt_of_cell_lt a₁ h₁ b₁ h₂ i h t := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    exact σ.lt_of_cell_lt a ha b hb i h _

/-- The curves of a restriction. -/
theorem mem_restrict {σ : ColouredSpread X K l}
    {b : C(TopologicalSimplex l, X) × (Curve d l × DeltaN.Cell K)} :
    b ∈ σ.restrict.points ↔
      ∃ a ∈ σ.points, (colourRestrict a.1, a.2.1.restrict, a.2.2) = b := by
  classical
  simp only [restrict, Finset.mem_image]

/-- Forgetting colours commutes with restriction. -/
theorem uncolour_restrict (σ : ColouredSpread X K l) :
    σ.restrict.uncolour = σ.uncolour.restrict := by
  classical
  refine Labelled.ext ?_
  simp only [uncolour, restrict, Spread.restrict, Coloured.uncolour, Finset.image_image]
  rfl

/-- Restriction commutes with pullbacks. -/
theorem restrict_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : ColouredSpread X K l) :
    (σ.spatial f).restrict = σ.restrict.pull fun k => stdSimplex.vertex (f k) := by
  classical
  refine Coloured.ext ?_
  simp only [spatial, restrict, Coloured.pull, Finset.image_image]
  exact Finset.image_congr fun x _ => Prod.ext (colourRestrict_colourSpatial f _)
    (Prod.ext (ExtCurve.restrict_spatial f _) rfl)

end ColouredSpread

variable (X) in
/-- The simplicial set of coloured spread configurations of a multi-index. -/
def colouredSpread (K : Fin d → SimplexCategory) : SSet.{0} where
  obj L := ColouredSpread X K L.unop.len
  map f := TypeCat.ofHom (ColouredSpread.spatial f.unop.toOrderHom)
  map_id L := by
    ext σ : 3
    exact ColouredSpread.spatial_id σ
  map_comp f g := by
    ext σ : 3
    exact ColouredSpread.spatial_comp g.unop.toOrderHom f.unop.toOrderHom σ

variable (X) in
/-- Restriction of coloured spread configurations to the standard simplex. -/
def colouredRestrict (K : Fin d → SimplexCategory) :
    colouredSpread X K ⟶ (coloured X d).obj (op K) where
  app L := TypeCat.ofHom fun σ => σ.restrict
  naturality L L' f := by
    ext σ : 3
    exact ColouredSpread.restrict_spatial f.unop.toOrderHom σ

end TangleGeneral.DimensionZero
