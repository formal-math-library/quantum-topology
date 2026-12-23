import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.TangleGeneral.DimensionZero.Proofs.Labelled

/-!
# Labelled configurations over extended simplices

A spread configuration of a multi-index `K` is a labelled configuration whose curves live over
the whole extended simplex: they never meet and their cells order the coordinates at every point
of it.  Restriction to the standard simplex gives a labelled configuration.

## Main definitions

* `TangleGeneral.DimensionZero.ExtCurve d l`: smooth curves over the extended simplex.
* `TangleGeneral.DimensionZero.Spread K l`, `spread K`: spread configurations and their simplicial
  set at the multi-index `K`.
* `TangleGeneral.DimensionZero.spreadRestrict K`: restriction to the standard simplex.
-/

open CategoryTheory Simplicial Opposite InfinityCat HigherBord
open Canon (TopologicalSimplex)
open Canon.TopologicalSimplex (affinePoint)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d l m a : ℕ}

/-- A curve in `ℝ^d` over the extended simplex: the restriction of a smooth map. -/
@[ext]
structure ExtCurve (d l : ℕ) where
  /-- The points. -/
  toFun : ExtSimplex l → Fin d → ℝ
  /-- It extends to a smooth map of the ambient vector space. -/
  smooth : ExtSimplex.IsSmooth toFun

namespace ExtCurve

/-- A coordinate of a curve is smooth. -/
theorem isSmooth_apply (c : ExtCurve d l) (i : Fin d) :
    ExtSimplex.IsSmooth fun s => c.toFun s i := by
  obtain ⟨G, hG, e⟩ := c.smooth
  exact ⟨fun y => G y i, contDiff_pi.1 hG i, fun s => congrFun (e s) i⟩

/-- The pullback along the affine map of a map of vertices. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (c : ExtCurve d l) : ExtCurve d m :=
  ⟨fun s => c.toFun (ExtSimplex.map f s), c.smooth.comp_map f⟩

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (c : ExtCurve d l) : c.spatial id = c :=
  ExtCurve.ext (funext fun s => congrArg c.toFun (ExtSimplex.map_id s))

/-- Pullbacks compose. -/
theorem spatial_comp (f : Fin (a + 1) → Fin (m + 1)) (g : Fin (m + 1) → Fin (l + 1))
    (c : ExtCurve d l) : c.spatial (g ∘ f) = (c.spatial g).spatial f :=
  ExtCurve.ext (funext fun s => congrArg c.toFun (ExtSimplex.map_comp f g s))

/-- A point of the standard simplex as a point of the extended one. -/
def extPoint (t : TopologicalSimplex l) : ExtSimplex l :=
  ⟨t.1, t.2.2⟩

/-- The restriction of a curve to the standard simplex. -/
def restrict (c : ExtCurve d l) : Curve d l where
  toFun t := c.toFun (extPoint t)
  exists_smooth := c.smooth.imp fun _ h => ⟨h.1, fun t => h.2 (extPoint t)⟩

/-- Affine maps of vertices of the standard simplex are the maps of extended simplices. -/
theorem extPoint_affinePoint (f : Fin (m + 1) → Fin (l + 1)) (t : TopologicalSimplex m) :
    extPoint (affinePoint (fun k => stdSimplex.vertex (f k)) t) =
      ExtSimplex.map f (extPoint t) := by
  refine ExtSimplex.ext (funext fun j => ?_)
  change (affinePoint (fun k => stdSimplex.vertex (f k)) t).1 j = ExtSimplex.pushforward f t.1 j
  rw [Canon.TopologicalSimplex.affinePoint_apply, ExtSimplex.pushforward_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  change t.1 k * (Pi.single (f k) (1 : ℝ) : Fin (l + 1) → ℝ) j = _
  simp [Pi.single_apply, eq_comm]

/-- Restriction commutes with pullbacks. -/
theorem restrict_spatial (f : Fin (m + 1) → Fin (l + 1)) (c : ExtCurve d l) :
    (c.spatial f).restrict = c.restrict.pull fun k => stdSimplex.vertex (f k) :=
  Curve.ext (funext fun t => (congrArg c.toFun (extPoint_affinePoint f t)).symm)

end ExtCurve

/-- A spread configuration of the multi-index `K` over the extended `l`-simplex: finitely many
curves that never meet, with cells of `K`, the curves of earlier intervals below those of later
ones. -/
@[ext]
structure Spread (K : Fin d → SimplexCategory) (l : ℕ) where
  /-- The curves with their cells. -/
  points : Finset (ExtCurve d l × DeltaN.Cell K)
  /-- Curves which meet are one. -/
  eq_of_toFun_eq : ∀ a ∈ points, ∀ b ∈ points, ∀ s, a.1.toFun s = b.1.toFun s → a = b
  /-- Cells order the coordinates. -/
  lt_of_cell_lt : ∀ a ∈ points, ∀ b ∈ points, ∀ i, a.2 i < b.2 i →
    ∀ s, a.1.toFun s i < b.1.toFun s i

namespace Spread

variable {K : Fin d → SimplexCategory}

open Classical in
/-- The pullback along the affine map of a map of vertices. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : Spread K l) : Spread K m where
  points := σ.points.image fun a => (a.1.spatial f, a.2)
  eq_of_toFun_eq a₁ h₁ b₁ h₂ s h := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    rw [σ.eq_of_toFun_eq a ha b hb _ h]
  lt_of_cell_lt a₁ h₁ b₁ h₂ i h s := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    exact σ.lt_of_cell_lt a ha b hb i h _

/-- The curves of a pullback. -/
theorem mem_spatial {f : Fin (m + 1) → Fin (l + 1)} {σ : Spread K l}
    {b : ExtCurve d m × DeltaN.Cell K} :
    b ∈ (σ.spatial f).points ↔ ∃ c, (c, b.2) ∈ σ.points ∧ c.spatial f = b.1 := by
  classical
  simp only [spatial, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, p⟩, h, rfl⟩
    exact ⟨c, h, rfl⟩
  · rintro ⟨c, h, e⟩
    exact ⟨(c, b.2), h, Prod.ext e rfl⟩

/-- Pulling back is injective on the curves of a configuration. -/
theorem injOn_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : Spread K l) :
    Set.InjOn (fun a : ExtCurve d l × DeltaN.Cell K => (a.1.spatial f, a.2)) σ.points :=
  fun a ha b hb e => σ.eq_of_toFun_eq a ha b hb _
    (congrArg (fun c : ExtCurve d m × DeltaN.Cell K => c.1.toFun (ExtSimplex.vertex 0)) e)

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (σ : Spread K l) : σ.spatial id = σ := by
  refine Spread.ext (Finset.ext fun b => ?_)
  simp only [mem_spatial, ExtCurve.spatial_id, exists_eq_right]

/-- Pullbacks compose. -/
theorem spatial_comp (f : Fin (a + 1) → Fin (m + 1)) (g : Fin (m + 1) → Fin (l + 1))
    (σ : Spread K l) : σ.spatial (g ∘ f) = (σ.spatial g).spatial f := by
  refine Spread.ext (Finset.ext fun b => ?_)
  simp only [mem_spatial]
  constructor
  · rintro ⟨c, h, e⟩
    exact ⟨c.spatial g, ⟨c, h, rfl⟩, by rw [← ExtCurve.spatial_comp, e]⟩
  · rintro ⟨_, ⟨c, h, rfl⟩, e⟩
    exact ⟨c, h, by rw [← e, ExtCurve.spatial_comp]⟩

open Classical in
/-- The restriction to the standard simplex. -/
def restrict (σ : Spread K l) : Labelled K l where
  points := σ.points.image fun a => (a.1.restrict, a.2)
  eq_of_toFun_eq a₁ h₁ b₁ h₂ t h := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    rw [σ.eq_of_toFun_eq a ha b hb _ h]
  lt_of_cell_lt a₁ h₁ b₁ h₂ i h t := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    exact σ.lt_of_cell_lt a ha b hb i h _

/-- The curves of a restriction. -/
theorem mem_restrict {σ : Spread K l} {b : Curve d l × DeltaN.Cell K} :
    b ∈ σ.restrict.points ↔ ∃ c, (c, b.2) ∈ σ.points ∧ c.restrict = b.1 := by
  classical
  simp only [restrict, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, p⟩, h, rfl⟩
    exact ⟨c, h, rfl⟩
  · rintro ⟨c, h, e⟩
    exact ⟨(c, b.2), h, Prod.ext e rfl⟩

/-- Restriction commutes with pullbacks. -/
theorem restrict_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : Spread K l) :
    (σ.spatial f).restrict = σ.restrict.pull fun k => stdSimplex.vertex (f k) := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  simp only [mem_restrict, mem_spatial, Labelled.mem_pull]
  constructor
  · rintro ⟨_, ⟨c, h, rfl⟩, e⟩
    exact ⟨c.restrict, ⟨c, h, rfl⟩, by rw [← e, ExtCurve.restrict_spatial]⟩
  · rintro ⟨_, ⟨c, h, rfl⟩, e⟩
    exact ⟨c.spatial f, ⟨c, h, rfl⟩, by rw [← e, ExtCurve.restrict_spatial]⟩

end Spread

/-- The simplicial set of spread configurations of a multi-index. -/
def spread (K : Fin d → SimplexCategory) : SSet.{0} where
  obj L := Spread K L.unop.len
  map f := TypeCat.ofHom (Spread.spatial f.unop.toOrderHom)
  map_id L := by
    ext σ : 3
    exact Spread.spatial_id σ
  map_comp f g := by
    ext σ : 3
    exact Spread.spatial_comp g.unop.toOrderHom f.unop.toOrderHom σ

/-- Restriction of spread configurations to the standard simplex. -/
def spreadRestrict (K : Fin d → SimplexCategory) : spread K ⟶ (labelled d).obj (op K) where
  app L := TypeCat.ofHom fun σ => σ.restrict
  naturality L L' f := by
    ext σ : 3
    exact Spread.restrict_spatial f.unop.toOrderHom σ

end TangleGeneral.DimensionZero
