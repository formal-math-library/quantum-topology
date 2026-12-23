/-
Tests for admissible ribbon graphs.
-/
import Canon.Published3.CGP.ColouredTriple
import Canon.Published3.RibbonGraph.Admissible
import Canon.CGP.AdmissibleTriple
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.RibbonGraph.RoundSphere

/-!
# Tests for `Published3.RibbonGraph.IsAdmissible`

* The unknot of the 3-sphere coloured by `X` is `I`-admissible exactly when `X` lies in `I`.  For
  the projective weight modules of the unrolled quantum group of `sl(2)` the unknot coloured by
  `V_α` is admissible when `α` is not an integer, and is not admissible when `α` is an integer that
  `r` does not divide.
* The empty graph is not admissible.
* A graph given by a drawing is admissible exactly when some ribbon of the drawing has its colour
  in `I`; equivalently, some point of the ribbons has.
* For the class of projective objects this is the condition `Published3.HasProjectiveEdge`.
* Diffeomorphisms preserve admissibility, and a larger class has more admissible graphs.
* On a connected manifold, a compatible triple with an integral class is admissible in the sense of
  Blanchet, Costantino, Geer and Patureau-Mirand exactly when its graph is.
-/

namespace Published3.RibbonGraph.AdmissibleSanity

open CategoryTheory RibbonGraphB Set QuantumGroup UnrolledSl2 AlgebraicTopology
open scoped Manifold ContDiff

section General

universe u

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold J' ∞ M'] {o' : Manifold.Orientation J' M'}

/-- Value, the unknot. The unknot of the 3-sphere coloured by `X` is `I`-admissible exactly when
`X` is an object of `I`. -/
theorem isAdmissible_unknot_iff (I : ObjectProperty C) (X : C) (d : Bool) :
    IsAdmissible I (roundGraph X d) ↔ I X := by
  constructor
  · rintro ⟨e, Y, h, hY⟩
    obtain ⟨-, rfl⟩ := (isEdge_roundGraph_iff X d).1 h
    exact hY
  · exact fun h => ⟨_, X, (isEdge_roundGraph_iff X d).2 ⟨rfl, rfl⟩, h⟩

/-- Agreement. For the class of projective objects, the admissible graphs are those with an edge
whose colour is projective. -/
theorem isAdmissible_isProjective_iff (T : InManifold C o) :
    IsAdmissible (isProjective C) T ↔ HasProjectiveEdge T :=
  Iff.rfl

/-- Non-example. The empty graph has no edge, so it is not admissible, for any class `I`. -/
theorem not_isAdmissible_void (I : ObjectProperty C) (o : Manifold.Orientation J M) :
    ¬ IsAdmissible I (InManifold.void o : InManifold C o) := by
  rintro ⟨e, X, h, -⟩
  exact InManifold.not_isEdge_of_strands_eq_empty rfl e X h

/-- Value, a drawn graph. A graph given by a drawing is `I`-admissible exactly when the colour of
one of the ribbons of the drawing is an object of `I`. -/
theorem isAdmissible_graph_iff (I : ObjectProperty C) (P : InManifold.Drawing C o) :
    IsAdmissible I P.graph ↔ ∃ ρ, I (P.diagram.colouring.ribbon ρ) := by
  constructor
  · rintro ⟨e, X, h, hX⟩
    obtain ⟨ρ, rfl⟩ := h.exists_ribbon
    exact ⟨ρ, hX⟩
  · exact fun ⟨ρ, h⟩ => ⟨_, _, P.isEdge ρ, h⟩

/-- Value, in terms of points. A ribbon graph is `I`-admissible exactly when a point of its ribbons
and annuli has its colour in `I`. -/
theorem isAdmissible_iff_strands (I : ObjectProperty C) (T : InManifold C o) :
    IsAdmissible I T ↔ ∃ z ∈ T.strands, I z.2.2.2 := by
  constructor
  · rintro ⟨e, X, h, hX⟩
    obtain ⟨x, hx⟩ := h.nonempty
    obtain ⟨z, hz, -, rfl⟩ := h.exists_mem_strands hx
    exact ⟨z, hz, hX⟩
  · rintro ⟨z, hz, hX⟩
    obtain ⟨e, -, he⟩ := T.exists_isEdge_of_mem_strands hz
    exact ⟨e, _, he, hX⟩

/-- Property. A graph that is admissible for a class of objects is admissible for every larger
class. -/
theorem isAdmissible_mono {I K : ObjectProperty C} (h : I ≤ K) {T : InManifold C o}
    (hT : IsAdmissible I T) : IsAdmissible K T := by
  obtain ⟨e, X, he, hX⟩ := hT
  exact ⟨e, X, he, h X hX⟩

/-- Property. An orientation-preserving diffeomorphism that carries one ribbon graph onto another
preserves admissibility. -/
theorem isAdmissible_of_carries {I : ObjectProperty C} {T : InManifold C o} {T' : InManifold C o'}
    {ψ : M ≃ₘ^∞⟮J, J'⟯ M'} (hψ : o.Preserves o' ψ) (hC : T.Carries ψ T') (hT : IsAdmissible I T) :
    IsAdmissible I T' := by
  obtain ⟨e, X, he, hX⟩ := hT
  exact ⟨_, X, he.image hψ hC, hX⟩

/-- Link with admissible triples. On a connected manifold, a compatible triple `(M, T, w)` whose
class `w` is integral is admissible exactly when the ribbon graph `T` is admissible for the class
of projective weight modules. -/
theorem isAdmissible_triple_iff [ConnectedSpace M] (r : ℕ) [NeZero r]
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hT : CGP.IsCompatible r T w)
    (hw : ∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    CGP.IsAdmissible r T w ↔ IsAdmissible (isProjective (WeightModuleB r)) T := by
  rw [isAdmissible_iff_strands]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨y, γ, -, hγ⟩ | ⟨z, hz, -, hP⟩ := h (Classical.arbitrary M)
    · obtain ⟨n, hn⟩ := hw y γ
      exact absurd hn (hγ n)
    · exact ⟨z, hz, hP⟩
  · rintro ⟨z, hz, hP⟩
    refine ⟨hT, fun x => Or.inr ⟨z, hz, ?_, hP⟩⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _

end General

/-- Example. For `α` not an integer, the unknot of the 3-sphere coloured by the simple projective
module `V_α` is admissible for the ideal of projective weight modules. -/
theorem isAdmissible_unknot_typical (r : ℕ) [NeZero r] {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (d : Bool) :
    IsAdmissible (isProjective (WeightModuleB r)) (roundGraph (typicalModule r α) d) :=
  (isAdmissible_unknot_iff _ _ d).2 (WeightModuleB.projective_typicalModule (Or.inl hα))

/-- Non-example. For an integer `β` not divisible by `r`, the unknot of the 3-sphere coloured by the
module `V_β`, which is not projective, is not admissible for the ideal of projective weight
modules, although it has an edge. -/
theorem not_isAdmissible_unknot_integer (r : ℕ) [NeZero r] {β : ℤ} (hβ : ¬ (r : ℤ) ∣ β) (d : Bool) :
    ¬ IsAdmissible (isProjective (WeightModuleB r)) (roundGraph (typicalModule r β) d) := fun h =>
  CGP.not_isProjective_typicalModule hβ ((isAdmissible_unknot_iff _ _ d).1 h)

end Published3.RibbonGraph.AdmissibleSanity
