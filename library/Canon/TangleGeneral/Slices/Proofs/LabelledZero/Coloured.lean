import Canon.TangleGeneral.DimensionZero.Proofs.Labelled
import Canon.TangleGeneral.Local.Proofs.Basic

/-!
# Coloured configurations of points

A configuration of points over the standard simplex is coloured in a space `X` when each of its
curves carries a continuous map of the simplex to `X`.  Coloured configurations form a diagram
over labelled configurations, and pull back along affine maps of simplices.

## Main definitions

* `TangleGeneral.DimensionZero.Coloured X K q`: the coloured configurations.
* `TangleGeneral.DimensionZero.Coloured.uncolour`: the configuration without its colours.
* `TangleGeneral.DimensionZero.coloured X d`: their `d`-uple simplicial space.
* `TangleGeneral.DimensionZero.colouredForget`: the map forgetting the colours.
* `TangleGeneral.DimensionZero.colouredPullback`: their affine pullbacks.
-/

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (TopologicalSimplex)
open Canon.TopologicalSimplex (affinePoint face continuous_affinePoint)

noncomputable section

namespace TangleGeneral.DimensionZero

variable {X : Type} [TopologicalSpace X] {d q m a : ℕ}

/-- The pullback of a colour along the affine map with the given images of the vertices. -/
def colourPull (x : Fin (m + 1) → TopologicalSimplex q) (u : C(TopologicalSimplex q, X)) :
    C(TopologicalSimplex m, X) :=
  u.comp ⟨affinePoint x, continuous_affinePoint x⟩

/-- Pulling a colour back along the vertices changes nothing. -/
theorem colourPull_vertices (u : C(TopologicalSimplex q, X)) :
    colourPull stdSimplex.vertex u = u :=
  ContinuousMap.ext fun z => congrArg u (Canon.TopologicalSimplex.affinePoint_vertices z)

/-- Pullbacks of colours compose. -/
theorem colourPull_colourPull (y : Fin (a + 1) → TopologicalSimplex m)
    (x : Fin (m + 1) → TopologicalSimplex q) (u : C(TopologicalSimplex q, X)) :
    colourPull y (colourPull x u) = colourPull (fun k => affinePoint x (y k)) u :=
  ContinuousMap.ext fun z =>
    congrArg u (Canon.TopologicalSimplex.affinePoint_affinePoint x y z).symm

variable (X) in
/-- A labelled configuration with a colour in `X` on each of its curves. -/
@[ext]
structure Coloured (K : Fin d → SimplexCategory) (q : ℕ) where
  /-- The curves with their colours and cells. -/
  points : Finset (C(TopologicalSimplex q, X) × (Curve d q × DeltaN.Cell K))
  /-- Curves which meet are one, with one colour. -/
  eq_of_toFun_eq : ∀ a ∈ points, ∀ b ∈ points, ∀ t, a.2.1.toFun t = b.2.1.toFun t → a = b
  /-- Cells order the coordinates. -/
  lt_of_cell_lt : ∀ a ∈ points, ∀ b ∈ points, ∀ i, a.2.2 i < b.2.2 i →
    ∀ t, a.2.1.toFun t i < b.2.1.toFun t i

namespace Coloured

variable {K K' K'' : Fin d → SimplexCategory}

variable (X) in
/-- The configuration without points. -/
def empty (K : Fin d → SimplexCategory) (q : ℕ) : Coloured X K q :=
  ⟨∅, by simp, by simp⟩

/-- The configuration of one coloured curve in one cell. -/
def single (u : C(TopologicalSimplex q, X)) (c : Curve d q) (p : DeltaN.Cell K) :
    Coloured X K q where
  points := {(u, c, p)}
  eq_of_toFun_eq a ha b hb _ _ := by
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
  lt_of_cell_lt a ha b hb i h := by
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb] at h
    exact absurd h (lt_irrefl _)

open Classical in
/-- The configuration without its colours. -/
def uncolour (σ : Coloured X K q) : Labelled K q where
  points := σ.points.image Prod.snd
  eq_of_toFun_eq a₁ h₁ b₁ h₂ t h := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    rw [σ.eq_of_toFun_eq a ha b hb t h]
  lt_of_cell_lt a₁ h₁ b₁ h₂ i h t := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    exact σ.lt_of_cell_lt a ha b hb i h t

/-- The curves of the configuration without colours. -/
theorem mem_uncolour {σ : Coloured X K q} {b : Curve d q × DeltaN.Cell K} :
    b ∈ σ.uncolour.points ↔ ∃ u, (u, b) ∈ σ.points := by
  classical
  simp [uncolour]

/-- The colour of a curve is unique. -/
theorem colour_eq (σ : Coloured X K q) {u v : C(TopologicalSimplex q, X)}
    {b : Curve d q × DeltaN.Cell K} (hu : (u, b) ∈ σ.points) (hv : (v, b) ∈ σ.points) : u = v :=
  congrArg Prod.fst (σ.eq_of_toFun_eq _ hu _ hv (stdSimplex.vertex 0) rfl)

/-- Forgetting colours keeps the number of curves. -/
theorem card_uncolour (σ : Coloured X K q) : σ.uncolour.points.card = σ.points.card := by
  classical
  refine Finset.card_image_of_injOn fun a ha b hb e => ?_
  exact σ.eq_of_toFun_eq a ha b hb (stdSimplex.vertex 0)
    (congrArg (fun c : Curve d q × DeltaN.Cell K => c.1.toFun (stdSimplex.vertex 0)) e)

open Classical in
/-- The pullback along the affine map with the given images of the vertices. -/
def pull (x : Fin (m + 1) → TopologicalSimplex q) (σ : Coloured X K q) : Coloured X K m where
  points := σ.points.image fun a => (colourPull x a.1, a.2.1.pull x, a.2.2)
  eq_of_toFun_eq a₁ h₁ b₁ h₂ t h := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    rw [σ.eq_of_toFun_eq a ha b hb _ h]
  lt_of_cell_lt a₁ h₁ b₁ h₂ i h t := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    exact σ.lt_of_cell_lt a ha b hb i h _

/-- The curves of a pullback. -/
theorem mem_pull {x : Fin (m + 1) → TopologicalSimplex q} {σ : Coloured X K q}
    {b : C(TopologicalSimplex m, X) × (Curve d m × DeltaN.Cell K)} :
    b ∈ (σ.pull x).points ↔
      ∃ a ∈ σ.points, (colourPull x a.1, a.2.1.pull x, a.2.2) = b := by
  classical
  simp only [pull, Finset.mem_image]

/-- Pulling back along the vertices changes nothing. -/
theorem pull_vertices (σ : Coloured X K q) : σ.pull stdSimplex.vertex = σ := by
  refine Coloured.ext (Finset.ext fun b => ?_)
  simp only [mem_pull, colourPull_vertices, Curve.pull_vertices, exists_eq_right]

/-- Pullbacks compose. -/
theorem pull_pull (y : Fin (a + 1) → TopologicalSimplex m)
    (x : Fin (m + 1) → TopologicalSimplex q) (σ : Coloured X K q) :
    (σ.pull x).pull y = σ.pull fun k => affinePoint x (y k) := by
  refine Coloured.ext (Finset.ext fun b => ?_)
  simp only [mem_pull]
  constructor
  · rintro ⟨_, ⟨c, h, rfl⟩, rfl⟩
    exact ⟨c, h, by rw [Curve.pull_pull, colourPull_colourPull]⟩
  · rintro ⟨c, h, rfl⟩
    exact ⟨_, ⟨c, h, rfl⟩, by rw [Curve.pull_pull, colourPull_colourPull]⟩

/-- Pullbacks commute with forgetting colours. -/
theorem uncolour_pull (x : Fin (m + 1) → TopologicalSimplex q) (σ : Coloured X K q) :
    (σ.pull x).uncolour = σ.uncolour.pull x := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  simp only [mem_uncolour, mem_pull, Labelled.mem_pull]
  constructor
  · rintro ⟨u, ⟨v, c, p⟩, h, e⟩
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨c, ⟨v, h⟩, rfl⟩
  · rintro ⟨c, ⟨v, h⟩, e⟩
    exact ⟨_, ⟨v, c, b.2⟩, h, Prod.ext rfl (Prod.ext e rfl)⟩

open Classical in
/-- The relabelling along a map of multi-indices: the curves with a covered cell. -/
def reindex (g : K' ⟶ K) (σ : Coloured X K q) : Coloured X K' q where
  points := σ.points.biUnion fun a =>
    ((DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g a.2.2).map
      fun e => (a.1, a.2.1, e)).toFinset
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
    exact σ.lt_of_cell_lt a ha b hb i (Labelled.lt_of_cutCell he he' h) t

/-- The curves of a relabelling. -/
theorem mem_reindex {g : K' ⟶ K} {σ : Coloured X K q}
    {b : C(TopologicalSimplex q, X) × (Curve d q × DeltaN.Cell K')} :
    b ∈ (σ.reindex g).points ↔ ∃ p, (b.1, b.2.1, p) ∈ σ.points ∧
      DeltaN.cutCell (X := DeltaN.of.{0} K') (Y := DeltaN.of K) g p = some b.2.2 := by
  classical
  simp only [reindex, Finset.mem_biUnion, Option.mem_toFinset, Option.map_eq_some_iff,
    Option.mem_def]
  constructor
  · rintro ⟨⟨u, c, p⟩, h, e, he, rfl⟩
    exact ⟨p, h, he⟩
  · rintro ⟨p, h, he⟩
    exact ⟨_, h, b.2.2, he, rfl⟩

/-- Relabelling commutes with forgetting colours. -/
theorem uncolour_reindex (g : K' ⟶ K) (σ : Coloured X K q) :
    (σ.reindex g).uncolour = σ.uncolour.reindex g := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  simp only [mem_uncolour, mem_reindex, Labelled.mem_reindex]
  exact ⟨fun ⟨u, p, h, he⟩ => ⟨p, ⟨u, h⟩, he⟩, fun ⟨p, ⟨u, h⟩, he⟩ => ⟨u, p, h, he⟩⟩

/-- A configuration is determined by its curves and their colours: two configurations with the
same uncoloured one and a common colour on each of its curves are equal. -/
theorem ext_uncolour {σ τ : Coloured X K q} (h : σ.uncolour = τ.uncolour)
    (hc : ∀ b u v, (u, b) ∈ σ.points → (v, b) ∈ τ.points → u = v) : σ = τ := by
  refine Coloured.ext (Finset.ext fun ⟨u, b⟩ => ⟨fun hu => ?_, fun hu => ?_⟩)
  · obtain ⟨v, hv⟩ := mem_uncolour.1 (h ▸ mem_uncolour.2 ⟨u, hu⟩)
    exact hc b u v hu hv ▸ hv
  · obtain ⟨v, hv⟩ := mem_uncolour.1 (h.symm ▸ mem_uncolour.2 ⟨u, hu⟩)
    exact hc b v u hv hu ▸ hv

/-- Relabelling along the identity changes nothing. -/
theorem reindex_id (σ : Coloured X K q) : σ.reindex (𝟙 K) = σ := by
  refine ext_uncolour ((uncolour_reindex _ σ).trans (Labelled.reindex_id _)) fun b u v hu hv => ?_
  obtain ⟨p, hp, he⟩ := mem_reindex.1 hu
  obtain rfl : p = b.2 := Option.some.inj
    ((DeltaN.cutCell_id (DeltaN.of.{0} K) p).symm.trans he)
  exact σ.colour_eq hp hv

/-- Relabellings compose. -/
theorem reindex_comp (g : K' ⟶ K) (h : K'' ⟶ K') (σ : Coloured X K q) :
    σ.reindex (h ≫ g) = (σ.reindex g).reindex h := by
  refine ext_uncolour ?_ fun b u v hu hv => ?_
  · rw [uncolour_reindex, uncolour_reindex, uncolour_reindex, Labelled.reindex_comp]
  · obtain ⟨p, hp, -⟩ := mem_reindex.1 hu
    obtain ⟨p', hp', -⟩ := mem_reindex.1 hv
    obtain ⟨p'', hp'', -⟩ := mem_reindex.1 hp'
    exact congrArg Prod.fst (σ.eq_of_toFun_eq _ hp _ hp'' (stdSimplex.vertex 0) rfl)

/-- Relabelling commutes with pullbacks. -/
theorem pull_reindex (x : Fin (m + 1) → TopologicalSimplex q) (g : K' ⟶ K)
    (σ : Coloured X K q) : (σ.reindex g).pull x = (σ.pull x).reindex g := by
  refine Coloured.ext (Finset.ext fun b => ?_)
  simp only [mem_pull, mem_reindex]
  constructor
  · rintro ⟨⟨u, c, e⟩, ⟨p, hp, he⟩, rfl⟩
    exact ⟨p, ⟨_, hp, rfl⟩, he⟩
  · rintro ⟨p, ⟨⟨u, c, p'⟩, hp, hb⟩, he⟩
    obtain ⟨hu, hb⟩ := Prod.ext_iff.1 hb
    obtain ⟨hc, rfl⟩ := Prod.ext_iff.1 hb
    exact ⟨(u, c, b.2.2), ⟨p', hp, he⟩, Prod.ext hu (Prod.ext hc rfl)⟩

end Coloured

variable (X) in
/-- The `d`-uple simplicial space of coloured configurations. -/
def coloured (d : ℕ) : Local.Diagram d where
  obj K :=
    { obj := fun L => Coloured X K.unop L.unop.len
      map := fun f => TypeCat.ofHom
        (Coloured.pull fun k => stdSimplex.vertex (f.unop.toOrderHom k))
      map_id := fun L => by
        ext σ : 3
        exact Coloured.pull_vertices σ
      map_comp := fun f g => by
        ext σ : 3
        refine Eq.trans ?_ (Coloured.pull_pull _ _ σ).symm
        simp }
  map g :=
    { app := fun L => TypeCat.ofHom (Coloured.reindex g.unop)
      naturality := fun L L' f => by
        ext σ : 3
        exact (Coloured.pull_reindex _ g.unop σ).symm }
  map_id K := by
    ext L σ : 4
    exact Coloured.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact Coloured.reindex_comp g.unop h.unop σ

variable (X) in
/-- The map of spaces of configurations that forgets colours. -/
def colouredForget (d : ℕ) : coloured X d ⟶ labelled d where
  app K :=
    { app := fun _ => TypeCat.ofHom Coloured.uncolour
      naturality := fun _ _ f => by
        ext σ : 3
        exact Coloured.uncolour_pull _ σ }
  naturality _ _ g := by
    ext L σ : 4
    exact Coloured.uncolour_reindex g.unop σ

/-- The affine pullbacks of the coloured configurations of a level. -/
def colouredPullback (K : (Fin d → SimplexCategory)ᵒᵖ) :
    Canon.AffinePullback ((coloured X d).obj K) where
  pull x σ := Coloured.pull x σ
  pull_face _ _ := rfl
  pull_pull y x σ := Coloured.pull_pull y x σ

end TangleGeneral.DimensionZero
