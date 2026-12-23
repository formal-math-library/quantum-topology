/-
Tests for the maps of the mapping path object of invertible paths.
-/
import Canon.Export.Higher.MappingPathSpace.Sanity
import Canon.Published3.SimplicialSet.InvertiblePathSpace
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Tests for `Published3.InvertiblePathSpace`

* The map of constant paths and the end point map factor `f`, and the constant paths are a section
  of the start point map.
* The end point map sends a pair of a vertex `x` and an invertible edge out of `f x` to the target
  of the edge, so it reaches the vertices that are equivalent to a vertex in the image of `f`.
* Examples: from one point of the walking isomorphism the other one is reached, from the initial
  vertex of `Δ[1]` the other vertex is not.
* The induced maps respect starts, ends and constant paths, and they form a functor.
-/

namespace Published3.InvertiblePathSpaceSanity

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet Opposite Export InvertiblePathSpace
open Export.MappingPathSpaceSanity

variable {W X Y X' Y' X'' Y'' : SSet.{u}}

/-- The path of a simplex over `x` starts at `f x`. -/
theorem path_evalArrow_zero (f : X ⟶ Y) :
    path f ≫ evalArrow Y 0 = mappingPathSpace.start f ≫ f :=
  (Category.assoc _ _ _).trans pullback.condition.symm

/-- Two maps into a mapping path object with the same starts and the same paths are equal. -/
theorem hom_ext {f : X ⟶ Y} {g h : W ⟶ mappingPathSpace f}
    (h₁ : g ≫ mappingPathSpace.start f = h ≫ mappingPathSpace.start f)
    (h₂ : g ≫ path f = h ≫ path f) : g = h :=
  pullback.hom_ext h₁ ((cancel_mono (invertiblePaths Y).ι).1
    ((Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)))

/-- The constant paths start at their point. -/
theorem constPath_start (f : X ⟶ Y) : constPath f ≫ mappingPathSpace.start f = 𝟙 X :=
  pullback.lift_fst _ _ _

/-- The path of the constant path at `x` is constant at `f x`. -/
theorem constPath_path (f : X ⟶ Y) : constPath f ≫ path f = f ≫ constArrow Y :=
  (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (f ≫ ·) (Subcomplex.lift_ι _ _)))

/-- The constant path at `x` ends at `f x`: the map `f` factors through the constant paths. -/
theorem constPath_finish (f : X ⟶ Y) : constPath f ≫ finish f = f := by
  rw [finish, ← Category.assoc, constPath_path, Category.assoc, constArrow_comp_evalArrow,
    Category.comp_id]

/-- The first map of the factorisation has a retraction: a constant path is sent to its start. -/
theorem exists_retraction (f : X ⟶ Y) : ∃ r, (factorisation f).ι ≫ r = 𝟙 X :=
  ⟨mappingPathSpace.start f, constPath_start f⟩

/-- The end point map takes the target of the edge. -/
theorem finish_app (f : X ⟶ Y) (v : (mappingPathSpace f) _⦋0⦌) :
    (finish f).app _ v = Y.δ 0 (edgeOfArrowVertex ((path f).app _ v)) :=
  ArrowVertex.evalAt_one_app _

/-- The vertices that the end point map reaches are those equivalent to a vertex in the image. -/
theorem mem_range_finish_iff (f : X ⟶ Y) (y : Y _⦋0⦌) :
    y ∈ Set.range ((finish f).app (op ⦋0⦌)) ↔
      ∃ (x : X _⦋0⦌) (e : Y _⦋1⦌), Y.IsInvertibleEdge e ∧ Y.δ 1 e = f.app _ x ∧ Y.δ 0 e = y := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, _, (vertexPair f v).2.1, (vertexPair f v).2.2, (finish_app f v).symm⟩
  · rintro ⟨x, e, he, hx, rfl⟩
    obtain ⟨v, hv⟩ := (bijective_vertexPair f).2 ⟨(x, e), he, hx⟩
    exact ⟨v, (finish_app f v).trans (congrArg (fun p ↦ Y.δ 0 p.1.2) hv)⟩

/-- From one point of the walking isomorphism the end point map reaches the other one. -/
theorem exists_finish_coherentIso :
    ∃ v, (finish (const coherentIso.x₀ : Δ[0] ⟶ coherentIso.{u})).app (op ⦋0⦌) v =
      coherentIso.x₁ := by
  refine (mem_range_finish_iff _ _).2 ⟨stdSimplex.obj₀Equiv.symm 0, coherentIso.hom.edge, ?_, ?_,
    coherentIso.hom.tgt_eq⟩
  · exact ⟨coherentIso.invStructHom.ofEq rfl⟩
  · exact coherentIso.hom.src_eq.trans (ArrowVertex.const_app _ _).symm

/-- From the initial vertex of `Δ[1]` the end point map does not reach the other vertex. -/
theorem not_exists_finish_stdSimplex :
    ¬ ∃ v, (finish (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[1] : SSet.{u}))).app
      (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 1 := by
  intro h
  obtain ⟨x, e, he, h₁, h₀⟩ := (mem_range_finish_iff _ _).1 h
  have := (h₁.symm.trans (ends_eq_of_isInvertibleEdge e he)).trans h₀
  rw [ArrowVertex.const_app] at this
  exact absurd (stdSimplex.obj₀Equiv.symm.injective this) (by decide)

/-- The induced map respects the starts of paths. -/
theorem map_start {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') :
    map a b h ≫ mappingPathSpace.start f' = mappingPathSpace.start f ≫ a :=
  pullback.lift_fst _ _ _

/-- The induced map sends a path `γ` to `b γ`. -/
theorem map_path {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') :
    map a b h ≫ path f' = path f ≫ (ihom Δ[1]).map b :=
  (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (pullback.snd f ((invertiblePaths Y).ι ≫ evalArrow Y 0) ≫ ·)
      (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _).symm))

/-- The induced map respects the ends of paths. -/
theorem map_finish {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') :
    map a b h ≫ finish f' = finish f ≫ b := by
  rw [finish, ← Category.assoc, map_path, Category.assoc, map_comp_evalArrow, ← Category.assoc]
  rfl

/-- The identity square induces the identity. -/
theorem map_id (f : X ⟶ Y) (h : f ≫ 𝟙 Y = 𝟙 X ≫ f) : map (𝟙 X) (𝟙 Y) h = 𝟙 _ :=
  hom_ext (by rw [map_start, Category.comp_id, Category.id_comp])
    ((map_path _ _ h).trans ((congrArg (path f ≫ ·) ((ihom Δ[1]).map_id Y)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- Two squares next to each other induce the composite. -/
theorem map_comp {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (h' : f' ≫ b' = a' ≫ f'')
    (h'' : f ≫ b ≫ b' = (a ≫ a') ≫ f'') :
    map a b h ≫ map a' b' h' = map (a ≫ a') (b ≫ b') h'' := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, map_start, reassoc_of% (map_start a b h), map_start]
  · rw [Category.assoc, map_path, reassoc_of% (map_path a b h), map_path]
    exact congrArg (path f ≫ ·) ((ihom Δ[1]).map_comp b b').symm

/-- The induced map sends constant paths to constant paths. -/
theorem constPath_map {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') : constPath f ≫ map a b h = a ≫ constPath f' := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, map_start, reassoc_of% (constPath_start f), Category.assoc,
      constPath_start, Category.comp_id]
  · rw [Category.assoc, map_path, reassoc_of% (constPath_path f), constArrow_comp_map,
      Category.assoc, constPath_path, reassoc_of% h]

end Published3.InvertiblePathSpaceSanity
