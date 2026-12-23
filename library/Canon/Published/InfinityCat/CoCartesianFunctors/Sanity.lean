/-
Tests for the functors over a base that preserve coCartesian edges.
-/
import Canon.Export.Higher.RelativeNerve
import Canon.InfinityCat.LinearFunctors
import Canon.Published.InfinityCat.CoCartesianFunctors

namespace Published.InfinityCat.CoCartesianFunctorsSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open _root_.InfinityCat

variable {X Y S K : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- The vertices are the maps over the base that carry coCartesian edges to coCartesian edges. -/
theorem vertex_mem_coCartesianFunctors_iff (p : X ⟶ S) (q : Y ⟶ S) (F : X ⟶ Y) :
    homVertexEquiv X Y F ∈ (coCartesianFunctors p q).obj (op ⦋0⦌) ↔
      F ≫ q = p ∧ ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e) := by
  have hF : ((ihom X).map q).app (op ⦋0⦌) (homVertexEquiv X Y F) = homVertexEquiv X S (F ≫ q) :=
    rfl
  refine and_congr ?_ ⟨fun h => ?_, fun h v => ?_⟩
  · exact (vertex_mem_fibre_iff _ _ _).trans (by rw [hF, Equiv.apply_eq_iff_eq])
  · simpa using h (𝟙 _)
  · obtain rfl := Subsingleton.elim v (𝟙 _)
    simpa using h

/-- A simplex of the simplicial set of maps that lies over `p` has vertices over `p`. -/
theorem vertex_comp_eq {Δ : SimplexCategoryᵒᵖ} {x : ((ihom X).obj Y).obj Δ}
    (hx : x ∈ (fibre ((ihom X).map q) (homVertexEquiv X S p)).obj Δ) (v : ⦋0⦌ ⟶ Δ.unop) :
    (homVertexEquiv X Y).symm (((ihom X).obj Y).map v.op x) ≫ q = p := by
  have h := (vertex_mem_fibre_iff _ _ _).1
    ((fibre ((ihom X).map q) (homVertexEquiv X S p)).map v.op hx)
  obtain ⟨F, hF⟩ := (homVertexEquiv X Y).surjective (((ihom X).obj Y).map v.op x)
  rw [← hF] at h ⊢
  rw [Equiv.symm_apply_apply]
  exact (homVertexEquiv X S).injective h

/-- Not every map over the base preserves coCartesian edges: in the nerve of the pointed finite sets
the inclusion of the full simplicial subset on `{*}` and `{*, 1, 2}` into its union with an edge
from `{*}` to `{*, 1}` does not. -/
theorem exists_notMem_coCartesianFunctors (g : NFin.{u} _⦋1⦌)
    (h₁ : SimplicialObject.δ NFin.{u} 1 g = NFin.pt 0)
    (h₀ : SimplicialObject.δ NFin.{u} 0 g = NFin.pt 1) :
    homVertexEquiv _ _ (Subcomplex.homOfLE (le_sup_left :
        fullSubcomplex NFin.{u} {NFin.pt 0, NFin.pt 2} ≤
          fullSubcomplex NFin.{u} {NFin.pt 0, NFin.pt 2} ⊔ Subcomplex.ofSimplex g)) ∉
      (coCartesianFunctors (fullSubcomplex NFin.{u} {NFin.pt 0, NFin.pt 2}).ι
        (fullSubcomplex NFin.{u} {NFin.pt 0, NFin.pt 2} ⊔
          Subcomplex.ofSimplex g).ι).obj (op ⦋0⦌) := by
  obtain ⟨e, he⟩ := exists_edge_not_isCoCartesianEdge_sup g h₁ h₀
  exact fun h => he (((vertex_mem_coCartesianFunctors_iff _ _ _).1 h).2 e
    (isCoCartesianEdge_fullSubcomplex_ι _ e))

/-- Over the nerve of the pointed finite sets these are the symmetric monoidal functors. -/
theorem coCartesianFunctors_eq_funTensor (p : X ⟶ NFin.{u}) (q : Y ⟶ NFin.{u}) :
    coCartesianFunctors p q = FunTensor p q := by
  ext Δ x
  exact and_congr_right fun hx => forall_congr' fun v =>
    (and_iff_right (vertex_comp_eq hx v)).symm

/-- Over the base of monoidal infinity-categories these are the functors linear over it. -/
theorem coCartesianFunctors_eq_linearFunctors (p : X ⟶ NDelta.{u} 1) (q : Y ⟶ NDelta.{u} 1) :
    coCartesianFunctors p q = linearFunctors (𝟙 _) p q := by
  ext Δ x
  refine and_congr_right fun hx => forall_congr' fun v => ?_
  refine Iff.trans ?_ (and_iff_right (vertex_comp_eq hx v)).symm
  rw [Category.comp_id, Category.comp_id]
  rfl

/-- The mapping property is natural: a change of the parameters of a family composes the map that
belongs to it. -/
theorem curryFamily_comp {K' : SSet.{u}} (f : K' ⟶ K) {h : X ⊗ K ⟶ Y} (hh : IsFunctorFamily p q h) :
    ∃ hh' : IsFunctorFamily p q (X ◁ f ≫ h), curryFamily ⟨_, hh'⟩ = f ≫ curryFamily ⟨h, hh⟩ := by
  have h1 : (f ≫ curryFamily ⟨h, hh⟩) ≫ (coCartesianFunctors p q).ι =
      MonoidalClosed.curry (X ◁ f ≫ h) := by
    rw [Category.assoc, curryFamily_comp_ι, MonoidalClosed.curry_natural_left]
  have h2 := isFunctorFamily_uncurry (f ≫ curryFamily ⟨h, hh⟩)
  rw [h1, MonoidalClosed.uncurry_curry] at h2
  exact ⟨h2, by rw [← cancel_mono (coCartesianFunctors p q).ι, h1, curryFamily_comp_ι]⟩

/-- The map given by a family takes a vertex `k` to the functor `h (-, k)`. -/
theorem curryFamily_app {h : X ⊗ K ⟶ Y} (hh : IsFunctorFamily p q h) (k : K _⦋0⦌) :
    ((curryFamily ⟨h, hh⟩).app _ k).1 = homVertexEquiv X Y (lift (𝟙 X) (SSet.const k) ≫ h) :=
  ((homVertexEquiv X Y).symm_apply_eq).1 (homVertexEquiv_symm_curry_app h k)

/-- The projection away from the parameters is a family of functors from the relative nerve of a
diagram to itself, and the map given by it is constant at the identity. -/
theorem curryFamily_relativeNerve {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u}) (K : SSet.{u}) :
    ∃ h : IsFunctorFamily (Export.relativeNerve.proj F) (Export.relativeNerve.proj F)
      (fst (Export.relativeNerve F) K),
      curryFamily ⟨_, h⟩ ≫ (coCartesianFunctors _ _).ι = SSet.const (homVertexEquiv _ _ (𝟙 _)) := by
  refine ⟨⟨rfl, fun k e he => ?_⟩, ?_⟩
  · rwa [lift_fst]
  · rw [curryFamily_comp_ι, ← curry_fst_comp, Category.comp_id]

end Published.InfinityCat.CoCartesianFunctorsSanity
