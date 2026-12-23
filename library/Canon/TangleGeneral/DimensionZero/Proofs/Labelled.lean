import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.SmallSimplices
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Labelled configurations of points

A labelled configuration of a multi-index `K` over the standard `q`-simplex is a finite set of
smooth curves in `ℝ^d` that never meet, each with a cell of `K`, such that in every direction a
curve in an earlier interval of `K` stays below a curve in a later one.  It is what is left of a
family of tangles of dimension zero when its intervals are forgotten and it is restricted to the
standard simplex.  Configurations pull back along affine maps of simplices and relabel along maps
of multi-indices, the curves whose cell is covered by no cell being dropped.

## Main definitions

* `TangleGeneral.DimensionZero.Curve d q`: restrictions of smooth maps to the standard simplex.
* `TangleGeneral.DimensionZero.Labelled K q`: the labelled configurations.
* `TangleGeneral.DimensionZero.labelled d`: their `d`-uple simplicial space.
* `TangleGeneral.DimensionZero.labelledPullback`: their affine pullbacks.
-/

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (TopologicalSimplex)
open Canon.TopologicalSimplex (affinePoint face)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d q m a : ℕ}

/-- A curve in `ℝ^d` over the standard simplex: the restriction of a smooth map. -/
@[ext]
structure Curve (d q : ℕ) where
  /-- The points. -/
  toFun : TopologicalSimplex q → Fin d → ℝ
  /-- It extends to a smooth map of the ambient vector space. -/
  exists_smooth : ∃ G : (Fin (q + 1) → ℝ) → Fin d → ℝ, ContDiff ℝ ∞ G ∧ ∀ t, G t.1 = toFun t

namespace Curve

/-- A constant curve. -/
def const (q : ℕ) (v : Fin d → ℝ) : Curve d q :=
  ⟨fun _ => v, fun _ => v, contDiff_const, fun _ => rfl⟩

/-- Curves are continuous. -/
theorem continuous_toFun (c : Curve d q) : Continuous c.toFun := by
  obtain ⟨G, hG, e⟩ := c.exists_smooth
  exact (hG.continuous.comp continuous_subtype_val).congr e

/-- The pullback along the affine map with the given images of the vertices. -/
def pull (x : Fin (m + 1) → TopologicalSimplex q) (c : Curve d q) : Curve d m where
  toFun z := c.toFun (affinePoint x z)
  exists_smooth := by
    obtain ⟨G, hG, e⟩ := c.exists_smooth
    exact ⟨fun z => G (∑ k, z k • (x k).1), hG.comp (by fun_prop), fun z => e (affinePoint x z)⟩

/-- Pulling back along the vertices changes nothing. -/
theorem pull_vertices (c : Curve d q) : c.pull stdSimplex.vertex = c :=
  Curve.ext (funext fun z => congrArg c.toFun (Canon.TopologicalSimplex.affinePoint_vertices z))

/-- Pullbacks compose. -/
theorem pull_pull (y : Fin (a + 1) → TopologicalSimplex m)
    (x : Fin (m + 1) → TopologicalSimplex q) (c : Curve d q) :
    (c.pull x).pull y = c.pull fun k => affinePoint x (y k) :=
  Curve.ext (funext fun z =>
    congrArg c.toFun (Canon.TopologicalSimplex.affinePoint_affinePoint x y z).symm)

end Curve

/-- A labelled configuration of the multi-index `K` over the standard `q`-simplex: finitely many
curves that never meet, with cells of `K`, the curves of earlier intervals below those of later
ones. -/
@[ext]
structure Labelled (K : Fin d → SimplexCategory) (q : ℕ) where
  /-- The curves with their cells. -/
  points : Finset (Curve d q × DeltaN.Cell K)
  /-- Curves which meet are one. -/
  eq_of_toFun_eq : ∀ a ∈ points, ∀ b ∈ points, ∀ t, a.1.toFun t = b.1.toFun t → a = b
  /-- Cells order the coordinates. -/
  lt_of_cell_lt : ∀ a ∈ points, ∀ b ∈ points, ∀ i, a.2 i < b.2 i →
    ∀ t, a.1.toFun t i < b.1.toFun t i

namespace Labelled

variable {K K' K'' : Fin d → SimplexCategory}

/-- The configuration without points. -/
def empty (K : Fin d → SimplexCategory) (q : ℕ) : Labelled K q :=
  ⟨∅, by simp, by simp⟩

/-- The configuration of one curve in one cell. -/
def single (c : Curve d q) (p : DeltaN.Cell K) : Labelled K q where
  points := {(c, p)}
  eq_of_toFun_eq a ha b hb _ _ := by
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
  lt_of_cell_lt a ha b hb i h := by
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb] at h
    exact absurd h (lt_irrefl _)

open Classical in
/-- The pullback along the affine map with the given images of the vertices. -/
def pull (x : Fin (m + 1) → TopologicalSimplex q) (σ : Labelled K q) : Labelled K m where
  points := σ.points.image fun a => (a.1.pull x, a.2)
  eq_of_toFun_eq a₁ h₁ b₁ h₂ t h := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    rw [σ.eq_of_toFun_eq a ha b hb _ h]
  lt_of_cell_lt a₁ h₁ b₁ h₂ i h t := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    exact σ.lt_of_cell_lt a ha b hb i h _

/-- The curves of a pullback. -/
theorem mem_pull {x : Fin (m + 1) → TopologicalSimplex q} {σ : Labelled K q}
    {b : Curve d m × DeltaN.Cell K} :
    b ∈ (σ.pull x).points ↔ ∃ c, (c, b.2) ∈ σ.points ∧ c.pull x = b.1 := by
  classical
  simp only [pull, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, p⟩, h, rfl⟩
    exact ⟨c, h, rfl⟩
  · rintro ⟨c, h, e⟩
    exact ⟨(c, b.2), h, Prod.ext e rfl⟩

/-- Pulling back along the vertices changes nothing. -/
theorem pull_vertices (σ : Labelled K q) : σ.pull stdSimplex.vertex = σ := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  simp only [mem_pull, Curve.pull_vertices, exists_eq_right]

/-- Pullbacks compose. -/
theorem pull_pull (y : Fin (a + 1) → TopologicalSimplex m)
    (x : Fin (m + 1) → TopologicalSimplex q) (σ : Labelled K q) :
    (σ.pull x).pull y = σ.pull fun k => affinePoint x (y k) := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  simp only [mem_pull]
  constructor
  · rintro ⟨c, ⟨c', h, rfl⟩, e⟩
    exact ⟨c', h, by rw [← e, Curve.pull_pull]⟩
  · rintro ⟨c, h, e⟩
    exact ⟨c.pull x, ⟨c, h, rfl⟩, by rw [Curve.pull_pull, e]⟩

/-- A pullback has as many curves. -/
theorem card_pull (x : Fin (m + 1) → TopologicalSimplex q) (σ : Labelled K q) :
    (σ.pull x).points.card = σ.points.card := by
  classical
  refine Finset.card_image_of_injOn fun a ha b hb e => ?_
  exact σ.eq_of_toFun_eq a ha b hb _
    (congrArg (fun c : Curve d m × DeltaN.Cell K => c.1.toFun (stdSimplex.vertex 0)) e)

/-- A map of multi-indices sends later cells to later cells. -/
theorem lt_of_cutCell {g : K' ⟶ K} {c c' : DeltaN.Cell K} {e e' : DeltaN.Cell K'}
    (hc : DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g c = some e)
    (hc' : DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g c' = some e')
    {i : Fin d} (h : e i < e' i) : c i < c' i := by
  have h₁ := ((DeltaN.cutCell_eq_some_iff _ c e).1 hc i).2
  have h₂ := ((DeltaN.cutCell_eq_some_iff _ c' e').1 hc' i).1
  have h₃ : (g i).toOrderHom (e i).succ ≤ (g i).toOrderHom (e' i).castSucc :=
    (g i).toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 h)
  exact Fin.succ_le_castSucc_iff.1 (h₁.trans (h₃.trans h₂))

open Classical in
/-- The relabelling along a map of multi-indices: the curves with a covered cell, in the cells
that cover. -/
def reindex (g : K' ⟶ K) (σ : Labelled K q) : Labelled K' q where
  points := σ.points.biUnion fun a =>
    ((DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g a.2).map
      fun e => (a.1, e)).toFinset
  eq_of_toFun_eq a ha b hb t h := by
    simp only [Finset.mem_biUnion, Option.mem_toFinset, Option.map_eq_some_iff,
      Option.mem_def] at ha hb
    obtain ⟨a, ha, e, he, rfl⟩ := ha
    obtain ⟨b, hb, e', he', rfl⟩ := hb
    obtain rfl := σ.eq_of_toFun_eq a ha b hb t h
    rw [Option.some.inj (he.symm.trans he')]
  lt_of_cell_lt a ha b hb i h t := by
    simp only [Finset.mem_biUnion, Option.mem_toFinset, Option.map_eq_some_iff,
      Option.mem_def] at ha hb
    obtain ⟨a, ha, e, he, rfl⟩ := ha
    obtain ⟨b, hb, e', he', rfl⟩ := hb
    exact σ.lt_of_cell_lt a ha b hb i (lt_of_cutCell he he' h) t

/-- The curves of a relabelling. -/
theorem mem_reindex {g : K' ⟶ K} {σ : Labelled K q} {b : Curve d q × DeltaN.Cell K'} :
    b ∈ (σ.reindex g).points ↔ ∃ p, (b.1, p) ∈ σ.points ∧
      DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g p = some b.2 := by
  classical
  simp only [reindex, Finset.mem_biUnion, Option.mem_toFinset, Option.map_eq_some_iff,
    Option.mem_def]
  constructor
  · rintro ⟨⟨c, p⟩, h, e, he, rfl⟩
    exact ⟨p, h, he⟩
  · rintro ⟨p, h, he⟩
    exact ⟨_, h, b.2, he, rfl⟩

/-- Relabelling along the identity changes nothing. -/
theorem reindex_id (σ : Labelled K q) : σ.reindex (𝟙 K) = σ := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  rw [mem_reindex]
  constructor
  · rintro ⟨p, h, he⟩
    obtain rfl : p = b.2 := Option.some.inj
      ((DeltaN.cutCell_id (DeltaN.of.{0} K) p).symm.trans he)
    exact h
  · exact fun h => ⟨b.2, h, DeltaN.cutCell_id (DeltaN.of.{0} K) b.2⟩

/-- Relabellings compose. -/
theorem reindex_comp (g : K' ⟶ K) (h : K'' ⟶ K') (σ : Labelled K q) :
    σ.reindex (h ≫ g) = (σ.reindex g).reindex h := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  simp only [mem_reindex]
  have e : ∀ p, DeltaN.cutCell (X := DeltaN.of.{0} K'') (Y := DeltaN.of K) (h ≫ g) p =
      (DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g p).bind
        (DeltaN.cutCell (X := DeltaN.of.{0} K'') (Y := DeltaN.of K') h) :=
    fun p => DeltaN.cutCell_comp (X := DeltaN.of.{0} K'') (Y := DeltaN.of K')
      (Z := DeltaN.of K) h g p
  constructor
  · rintro ⟨p, hp, hb⟩
    obtain ⟨p', hp', hb'⟩ := Option.bind_eq_some_iff.1 ((e p).symm.trans hb)
    exact ⟨p', ⟨p, hp, hp'⟩, hb'⟩
  · rintro ⟨p', ⟨p, hp, hp'⟩, hb⟩
    exact ⟨p, hp, (e p).trans (Option.bind_eq_some_iff.2 ⟨p', hp', hb⟩)⟩

/-- Relabelling commutes with pullbacks. -/
theorem pull_reindex (x : Fin (m + 1) → TopologicalSimplex q) (g : K' ⟶ K) (σ : Labelled K q) :
    (σ.reindex g).pull x = (σ.pull x).reindex g := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  simp only [mem_pull, mem_reindex]
  exact ⟨fun ⟨c, ⟨p, hp, he⟩, e⟩ => ⟨p, ⟨c, hp, e⟩, he⟩,
    fun ⟨p, ⟨c, hp, e⟩, he⟩ => ⟨c, ⟨p, hp, he⟩, e⟩⟩

/-- A relabelling has no more curves. -/
theorem card_reindex_le (g : K' ⟶ K) (σ : Labelled K q) :
    (σ.reindex g).points.card ≤ σ.points.card := by
  classical
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun a _ => ?_).trans
    (Finset.card_eq_sum_ones _).ge)
  exact (Option.card_toFinset _).trans_le (by
    cases DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g a.2 <;> simp)

end Labelled

/-- The `d`-uple simplicial space of labelled configurations. -/
def labelled (d : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => Labelled K.unop L.unop.len
      map := fun f => TypeCat.ofHom
        (Labelled.pull fun k => stdSimplex.vertex (f.unop.toOrderHom k))
      map_id := fun L => by
        ext σ : 3
        exact Labelled.pull_vertices σ
      map_comp := fun f g => by
        ext σ : 3
        refine Eq.trans ?_ (Labelled.pull_pull _ _ σ).symm
        simp }
  map g :=
    { app := fun L => TypeCat.ofHom (Labelled.reindex g.unop)
      naturality := fun L L' f => by
        ext σ : 3
        exact (Labelled.pull_reindex _ g.unop σ).symm }
  map_id K := by
    ext L σ : 4
    exact Labelled.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact Labelled.reindex_comp g.unop h.unop σ

/-- The affine pullbacks of the labelled configurations of a level. -/
def labelledPullback (K : (Fin d → SimplexCategory)ᵒᵖ) :
    Canon.AffinePullback ((labelled d).obj K) where
  pull x σ := Labelled.pull x σ
  pull_face _ _ := rfl
  pull_pull y x σ := Labelled.pull_pull y x σ

end TangleGeneral.DimensionZero
