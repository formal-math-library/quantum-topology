import Canon.Lemmas.Links2.ManifoldSpace.Point
import Canon.Published2.FamilyLoops.Sanity
import Canon.Published2.ManifoldSpace.Loops

/-!
# Tests for loops in spaces of submanifolds

* A loop is empty over the boundary of the cube, and loops of dimension zero are the families
  themselves.
* A point that runs through the line from one end to the other is a loop; a point that stays where
  it is is none.
* A family comes from a subspace exactly when its members belong to it.
-/

namespace Published2.ManifoldSpace.LoopsSanity

open CategoryTheory Opposite Set HigherBord
open scoped ContDiff Simplicial Topology unitInterval

universe u v

section General

variable {V : Type u} {Y : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]
  {n : ℕ∞} {d : ℕ} {U : Set V} {ξ : Y → Submodule ℝ V}
  {G G' : Subfunctor (structuredFamilies n d U ξ)}

/-- A loop is empty over the boundary of the cube. -/
theorem member_eq_empty {hG : emptyFamily n d U ξ (op (TopCat.of PUnit)) ∈ G.obj _} {q : ℕ}
    {P : TopCat.{0}} (s : FamilyLoops.LoopFamily G.toFunctor ⟨emptyFamily n d U ξ _, hG⟩ q P)
    (p : P) {t : Fin q → I} (ht : t ∈ Cube.boundary (Fin q)) : s.family.1.member (p, t) = ∅ :=
  congrFun (congrArg (fun W => StructuredFamily.member W.1) s.restrict_boundary)
    (p, (⟨t, ht⟩ : Cube.boundary (Fin q)))

/-- Loops of dimension zero are the families themselves. -/
theorem nonempty_loopSpace_zero_iso (hG : emptyFamily n d U ξ (op (TopCat.of PUnit)) ∈ G.obj _) :
    Nonempty (loopSpace G hG 0 ≅ SimplexCategory.toTop₀.op ⋙ G.toFunctor) :=
  (FamilyLoops.Sanity.nonempty_loops_zero_iso G.toFunctor (fun E _ =>
    ⟨fun _ _ => Subtype.ext (StructuredFamily.ext (funext fun p : E => isEmptyElim p))⟩) _).map
      (Functor.isoWhiskerLeft _)

/-- The inclusion of a subspace does not change the loops. -/
theorem family_loopSpaceInclusion (h : G ≤ G')
    (hG : emptyFamily n d U ξ (op (TopCat.of PUnit)) ∈ G.obj _) (q : ℕ) {L : SimplexCategoryᵒᵖ}
    (s : (loopSpace G hG q).obj L) :
    (FamilyLoops.LoopFamily.family ((loopSpaceInclusion h hG q).app L s)).1 =
      (FamilyLoops.LoopFamily.family s).1 :=
  rfl

/-- A loop comes from a subspace exactly when its members belong to it. -/
theorem exists_loopSpaceInclusion_app_eq_iff (h : G ≤ G')
    (hG : emptyFamily n d U ξ (op (TopCat.of PUnit)) ∈ G.obj _) (q : ℕ) {L : SimplexCategoryᵒᵖ}
    (s : (loopSpace G' (h _ hG) q).obj L) : (∃ s', (loopSpaceInclusion h hG q).app L s' = s) ↔
      (FamilyLoops.LoopFamily.family s).1 ∈ G.obj _ := by
  constructor
  · rintro ⟨s', rfl⟩
    exact (FamilyLoops.LoopFamily.family s').2
  · intro hs
    have h1 := congrArg Subtype.val (FamilyLoops.LoopFamily.restrict_boundary s)
    exact ⟨⟨⟨_, hs⟩, Subtype.ext h1⟩, rfl⟩

end General

section Point

/-- A point that runs through the line is a loop. -/
theorem exists_loop (n : ℕ∞) : ∃ s : (loopSpace (⊤ : Subfunctor (structuredFamilies n 0 univ
    fun _ : Unit => (⊥ : Submodule ℝ ℝ))) trivial 1).obj (op ⦋0⦌), ∀ p t x,
      (x, ()) ∈ StructuredFamily.member (FamilyLoops.LoopFamily.family s).1 (p, t) ↔
        t 0 * (1 - t 0) * x = 2 * t 0 - 1 := by
  have h := (isStructuredFamily_point n).comp
    (g := fun z : SimplexCategory.toTop₀.obj ⦋0⦌ × (Fin 1 → I) => (z.2 0 : ℝ)) (by fun_prop)
  refine ⟨⟨⟨⟨_, h⟩, trivial⟩, Subtype.ext (StructuredFamily.ext (funext ?_))⟩,
    fun _ _ _ => Iff.rfl⟩
  rintro ⟨p, t, i, hi⟩
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain rfl := Subsingleton.elim i 0
  have h1 : (t 0 : ℝ) * (1 - t 0) * x.1 = 2 * t 0 - 1 := hx
  obtain h2 | h2 := hi
  · norm_num [h2] at h1
  · norm_num [h2] at h1

/-- A point that stays where it is is no loop. -/
theorem exists_member_ne {n : ℕ∞} (s : (loopSpace (⊤ : Subfunctor (structuredFamilies n 0 univ
    fun _ : Unit => (⊥ : Submodule ℝ ℝ))) trivial 1).obj (op ⦋0⦌))
    (p : SimplexCategory.toTop₀.obj ⦋0⦌) :
    ∃ t, StructuredFamily.member (FamilyLoops.LoopFamily.family s).1 (p, t) ≠ {(0, ())} :=
  ⟨0, fun h => singleton_ne_empty _ (h.symm.trans (member_eq_empty s p ⟨0, .inl rfl⟩))⟩

/-- Loops in the subspace of the empty manifold are empty. -/
theorem member_eq_empty_of_singleton (s : (loopSpace (subspace 0 0 univ
    (fun _ : Unit => (⊥ : Submodule ℝ ℝ)) {∅}) (fun _ => rfl) 1).obj (op ⦋0⦌))
    (p : SimplexCategory.toTop₀.obj ⦋0⦌ × (Fin 1 → I)) :
    StructuredFamily.member (FamilyLoops.LoopFamily.family s).1 p = ∅ :=
  (FamilyLoops.LoopFamily.family s).2 p

end Point

end Published2.ManifoldSpace.LoopsSanity
