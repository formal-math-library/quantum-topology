import Canon.InfinityCat.CoCartesianSections.Sanity
import Canon.InfinityCat.StronglyInitial.Sanity
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Published2.InfinityCat.StrictTransport

/-!
# Tests for the strict transport of a coCartesian fibration

* The vertices of the value at `i` are the coCartesian sections under `i`, and a morphism of `I`
  acts on them by composition.
* For a coCartesian fibration the value at `i` is equivalent to the fibre over `i`.
* The action of a morphism `u` transports an object of a fibre along a coCartesian edge over `u`.
* The strict transport of the identity of `N(I)` is a point at every object.
-/

namespace Published2.StrictTransportSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.CoCartesianSectionsSanity

variable {I : Type u} [Category.{u} I] {X : SSet.{u}} (q : X ⟶ nerve I) {i j : I}

/-- The vertices of the value at `i` are the coCartesian sections of `q` under `i`. -/
theorem vertex_mem_iff (s : nerve (Under i) ⟶ X) (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ((homVertexEquiv _ X s, t) : ((ihom (nerve (Under i))).obj X ⊗ Δ[0]) _⦋0⦌) ∈
        (strictTransportObj q i).obj (op ⦋0⦌) ↔
      IsCoCartesianSection q (nerveMap (Under.forget i)) s := by
  rw [strictTransportObj, vertex_mem_coCartesianSections_iff, lift_fst_assoc, Category.id_comp]

/-- The section of a vertex of the value at `i`. -/
noncomputable abbrev sectionOf (x : ((strictTransport q).obj i) _⦋0⦌) : nerve (Under i) ⟶ X :=
  (homVertexEquiv _ X).symm x.1.1

/-- The section of a vertex is coCartesian. -/
theorem isCoCartesianSection_sectionOf (x : ((strictTransport q).obj i) _⦋0⦌) :
    IsCoCartesianSection q (nerveMap (Under.forget i)) (sectionOf q x) := by
  rw [← vertex_mem_iff q _ x.1.2, Equiv.apply_symm_apply]
  exact x.2

/-- A morphism `u : i ⟶ j` acts by composition with the nerve of the functor from the objects under
`j` to those under `i`. -/
theorem sectionOf_map (u : i ⟶ j) (x : ((strictTransport q).obj i) _⦋0⦌) :
    sectionOf q (((strictTransport q).map u).app _ x) = nerveMap (Under.map u) ≫ sectionOf q x :=
  rfl

/-- The value at `i` of a section under `i`. -/
noncomputable abbrev valueAt (x : ((strictTransport q).obj i) _⦋0⦌) : X _⦋0⦌ :=
  (sectionOf q x).app _ (nerveEquiv.symm (Under.mk (𝟙 i)))

/-- The action of a morphism `u` is the transport along a coCartesian edge over `u`. -/
theorem exists_isCoCartesianEdge (u : i ⟶ j) (x : ((strictTransport q).obj i) _⦋0⦌) :
    ∃ e : SSet.Edge (valueAt q x) (valueAt q (((strictTransport q).map u).app _ x)),
      IsCoCartesianEdge q e.edge ∧ q.app _ e.edge = ComposableArrows.mk₁ u := by
  have h := isCoCartesianSection_sectionOf q x
  let m : Under.mk (𝟙 i) ⟶ (Under.map u).obj (Under.mk (𝟙 j)) := Under.homMk u (by simp)
  refine ⟨(nerve.edgeMk m).map (sectionOf q x), h.2 _, ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h.1 (op ⦋1⦌)) (nerve.edgeMk m).edge).trans ?_
  exact nerveMap_app_mk₁ (Under.forget i) m

/-- For a coCartesian fibration the value at `i` is equivalent to the fibre over `i`, by
evaluation. -/
theorem exists_trivialFibration (hq : IsCoCartesianFibration q) {Y : SSet.{u}} {t : Y ⟶ X}
    {π : Y ⟶ Δ[0]} (sq : IsPullback t π q (SSet.const (nerveEquiv.symm i))) :
    ∃ e : (strictTransport q).obj i ⟶ Y,
      (∀ x, t.app _ (e.app _ x) = valueAt q x) ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp e := by
  have hi : IsStronglyInitial (X := nerve (Under i)) (nerveEquiv.symm (Under.mk (𝟙 i))) :=
    (StronglyInitialSanity.isStronglyInitial_nerve_iff _).2 ⟨Under.mkIdInitial⟩
  have hg : lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) (𝟙 (Δ[0] : SSet.{u})) ≫
      fst (nerve (Under i)) Δ[0] ≫ nerveMap (Under.forget i) = SSet.const (nerveEquiv.symm i) := by
    rw [lift_fst_assoc]
    exact (SSet.const_comp _ _).trans
      (congrArg SSet.const (nerveMap_app_mk₀ (Under.forget i) (Under.mk (𝟙 i))))
  rw [← hg] at sq
  obtain ⟨e, -, he, h⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial hi sq
  exact ⟨e, fun x => (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌)) x).trans
    (coCartesianSectionsEval_vertex q (fst (nerve (Under i)) Δ[0] ≫ nerveMap (Under.forget i))
      (nerveEquiv.symm (Under.mk (𝟙 i))) x), h⟩

/-- The strict transport of the identity of `N(I)` is a point at every object. -/
theorem isIso_toPoint (i : I) :
    IsIso ((strictTransportObj (𝟙 (nerve I)) i).ι ≫ snd _ _) :=
  isIso_proj_id _

end Published2.StrictTransportSanity
