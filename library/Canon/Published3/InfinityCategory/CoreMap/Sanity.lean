/-
Tests for the map of cores that a map of infinity-categories induces.
-/
import Canon.InfinityCat.ClassifyingDiagram.Sanity
import Canon.Published3.InfinityCategory.CoreMap

/-!
# Tests for `Published3.InfinityCore`

* The map of cores of `φ` is the only one that agrees with `φ` on the core.  It is functorial.
* A map from a Kan complex to `X` comes from a unique map to the core of `X`, and composition with
  `φ` corresponds to composition with the map of cores.
* Example: for the nerve of a functor `F` the map of cores sends an isomorphism `f` to `F f`.
* The inclusion of the set `{0, 1}` in the ordered set `{0 < 1}` is not an isomorphism of nerves,
  but it is one of cores.
-/

namespace Published3.InfinityCoreSanity

universe v u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.ClassifyingDiagramSanity
open InfinityCore

variable {X Y Z K : SSet.{u}}

/-- Property: the map of cores of `φ` is the only map of cores that agrees with `φ`. -/
theorem eq_map_iff (φ : X ⟶ Y) (ψ : (core X : SSet.{u}) ⟶ (core Y : SSet.{u})) :
    ψ = map φ ↔ ψ ≫ (core Y).ι = (core X).ι ≫ φ := by
  rw [← cancel_mono (core Y).ι]
  rfl

/-- Property: the map of cores of the identity is the identity. -/
theorem map_id (X : SSet.{u}) : map (𝟙 X) = 𝟙 (core X : SSet.{u}) :=
  rfl

/-- Property: the map of cores of a composite is the composite of the maps of cores. -/
theorem map_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) : map (φ ≫ ψ) = map φ ≫ map ψ :=
  rfl

/-- Property: a map from a Kan complex to `X` comes from a unique map to the core of `X`. -/
theorem existsUnique_comp_ι [KanComplex K] (f : K ⟶ X) :
    ∃! g : K ⟶ (core X : SSet.{u}), g ≫ (core X).ι = f := by
  refine ⟨Subcomplex.lift f ?_, rfl, fun g hg ↦ (cancel_mono (core X).ι).1 hg⟩
  rintro Δ _ ⟨s, rfl⟩ e
  exact EquivalenceSanity.isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply f e.op s)
    ((EquivalenceSanity.isInvertibleEdge_of_kanComplex (Edge.mk' (K.map e.op s))).map f)

/-- Example: for the nerve of a functor `F`, the map of cores sends the edge of an isomorphism `f`
to the edge of `F f`. -/
theorem map_nerveMap_edge {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) {a b : C}
    (f : a ⟶ b) [IsIso f] :
    (map (nerveMap F)).app _ ⟨(nerve.edgeMk f).edge, (edgeMk_mem_core_nerve_iff f).2 ‹_›⟩ =
      ⟨(nerve.edgeMk (F.map f)).edge, (edgeMk_mem_core_nerve_iff _).2 inferInstance⟩ :=
  Subtype.ext (nerveMap_app_mk₁ F f)

/-- Property: all vertices of a simplex of the core of the nerve of a partially ordered set are
equal. -/
theorem obj_eq_of_mem_core_nerve {P : Type u} [PartialOrder P] {n : ℕ} {s : (nerve P) _⦋n⦌}
    (hs : s ∈ (core (nerve P)).obj (op ⦋n⦌)) (i : Fin (n + 1)) : s.obj i = s.obj 0 :=
  le_antisymm (EquivalenceSanity.le_of_isInvertibleEdge (hs (SimplexCategory.mkOfLe 0 i i.zero_le)))
    (leOfHom (s.map (homOfLE i.zero_le)))

/-- Example: the inclusion of the set `{0, 1}` in the ordered set `{0 < 1}` is an isomorphism of
cores. -/
theorem isIso_map_nerveMap_discrete :
    IsIso (map (nerveMap (Discrete.functor (id : Fin 2 → Fin 2)))) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun Δ ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro s t h
    refine Subtype.ext (CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _)
    exact Discrete.ext (congrArg (fun q ↦ (q.1 : ComposableArrows (Fin 2) _).obj i) h)
  · intro s
    refine ⟨⟨(Functor.const _).obj ⟨s.1.obj 0⟩, fun e ↦ ?_⟩, Subtype.ext ?_⟩
    · refine EquivalenceSanity.isInvertibleEdge_of_edge_eq
        (f := nerve.edgeMk (𝟙 (⟨s.1.obj 0⟩ : Discrete (Fin 2)))) ?_
        ((EquivalenceSanity.isInvertibleEdge_nerve_iff _).2 inferInstance)
      exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    · exact CategoryTheory.Functor.ext (fun i ↦ (obj_eq_of_mem_core_nerve s.2 i).symm)
        fun _ _ _ ↦ Subsingleton.elim _ _

/-- Non-example: the inclusion of the set `{0, 1}` in the ordered set `{0 < 1}` is not an
isomorphism of nerves. -/
theorem not_isIso_nerveMap_discrete :
    ¬ IsIso (nerveMap (Discrete.functor (id : Fin 2 → Fin 2))) := by
  intro h
  obtain ⟨s, hs⟩ := ((isIso_iff_bijective _).1 ((NatTrans.isIso_iff_isIso_app _).1 h (op ⦋1⦌))).2
    (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  have h0 : (s.obj 0).as = (0 : Fin 2) := congrArg (fun q : ComposableArrows (Fin 2) 1 ↦ q.obj 0) hs
  have h1 : (s.obj 1).as = (1 : Fin 2) := congrArg (fun q : ComposableArrows (Fin 2) 1 ↦ q.obj 1) hs
  exact absurd (h0.symm.trans ((Discrete.eq_of_hom (s.map' 0 1)).trans h1)) (by decide)

end Published3.InfinityCoreSanity
