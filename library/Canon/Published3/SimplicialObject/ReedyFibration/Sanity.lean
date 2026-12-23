/-
Tests for Reedy fibrations of simplicial spaces.
-/
import Canon.Lemmas.Export.Higher.ReedyFibrantExamples
import Canon.Published3.SimplicialObject.ReedyFibration
import Canon.Published3.SimplicialObject.RelativeMatchingMap.Sanity

/-!
# Tests for `Published3.IsReedyFibration`

* The map from a simplicial space to the point is a Reedy fibration exactly if the simplicial space
  is Reedy fibrant, as discrete ones are.
* A constant simplicial space with an edge between two vertices is a non-example, even if the map to
  the point is a Kan fibration in each degree.
* In degree zero a Reedy fibration is a Kan fibration.
* The relative matching maps may be replaced by the Leibniz weighted limits along the inclusions of
  the boundaries in the simplices.
-/

namespace Published3.ReedyFibrationSanity

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra RelativeMatchingMapSanity
open SSet.modelCategoryQuillen

universe u

variable {X Y : SimplicialObject SSet.{u}}

/-- Property: the condition says that the Leibniz weighted limits of the map along the inclusions of
the boundaries in the simplices are Kan fibrations. -/
theorem isReedyFibration_iff_isLeibnizWeightedLocal (f : X ⟶ Y) :
    IsReedyFibration f ↔ Functor.IsLeibnizWeightedLocal J.rlp I.{0} f := by
  constructor
  · rintro h _ _ _ ⟨n⟩
    obtain ⟨e⟩ := nonempty_iso_leibniz (n := n) f
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      (J.rlp.arrow_mk_iso_iff e).1 ((fibration_iff _).1 (h n))⟩
  · intro h n
    obtain ⟨_, _, _, _, _, h⟩ := h _ (boundary_ι_mem_I n)
    obtain ⟨e⟩ := nonempty_iso_leibniz (n := n) f
    exact (fibration_iff _).2 ((J.rlp.arrow_mk_iso_iff e).2 h)

/-- Property: a map to the point is a Reedy fibration exactly if its source is Reedy fibrant. -/
theorem isReedyFibration_iff_isReedyFibrant (hY : ∀ m, Nonempty (IsTerminal (Y.obj m)))
    (f : X ⟶ Y) : IsReedyFibration f ↔ Export.IsReedyFibrant X := by
  have key : ∀ n, Fibration (relativeMatchingMap n f) ↔
      J.rlp (Functor.weightedLimFlipObjMap (SSet.boundary.{0} n).ι X) := by
    intro n
    have h : ∀ {Z : SSet.{u}} (a b : Z ⟶ SimplicialObject.matchingObject n Y), a = b := fun a b =>
      Functor.weightedLimObjObj.hom_ext fun {j} _ => (hY j).some.hom_ext _ _
    have : IsIso (Y.matchingMap n) :=
      ⟨(hY (op ⦋n⦌)).some.from _, (hY (op ⦋n⦌)).some.hom_ext _ _, h _ _⟩
    refine Iff.trans ?_
      (SSet.DiscreteBisimplicial.weightedLimFlipObjMap_stdSimplex_iff X J.rlp _).symm
    rw [fibration_iff, ← J.rlp.cancel_right_of_respectsIso _ (pullback.fst _ _),
      relativeMatchingMap_fst]
    rfl
  constructor
  · rintro h _ _ _ ⟨n⟩
    exact ⟨inferInstance, inferInstance, (key n).1 (h n)⟩
  · intro h n
    obtain ⟨_, _, h⟩ := h _ (boundary_ι_mem_I n)
    exact (key n).2 h

/-- Example: the map from a simplicial space with discrete levels to the point is a Reedy
fibration. -/
theorem isReedyFibration_discrete (K : SSet.{0}) :
    IsReedyFibration (terminal.from (K ⋙ SimplicialObject.const Type)) :=
  (isReedyFibration_iff_isReedyFibrant
    (fun m => ⟨IsTerminal.isTerminalObj ((evaluation _ _).obj m) _ terminalIsTerminal⟩) _).2
    (Export.isReedyFibrant_comp_const K)

/-- Non-example: a constant simplicial space with an edge between two vertices. -/
theorem not_isReedyFibration_const {K : SSet.{0}} (e : K _⦋1⦌) (he : K.δ 0 e ≠ K.δ 1 e) :
    ¬ IsReedyFibration (terminal.from ((Functor.const SimplexCategoryᵒᵖ).obj K)) := fun h =>
  Export.not_isReedyFibrant_const e he ((isReedyFibration_iff_isReedyFibrant
    (fun m => ⟨IsTerminal.isTerminalObj ((evaluation _ _).obj m) _ terminalIsTerminal⟩) _).1 h)

/-- Example: the identity of every simplicial space, fibrant or not, is a Reedy fibration. -/
theorem isReedyFibration_id (X : SimplicialObject SSet.{u}) : IsReedyFibration (𝟙 X) := by
  intro n
  have h : Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) (𝟙 X) = 𝟙 _ :=
    Functor.weightedLimObjObj.hom_ext fun {j} _ => by simp
  have : IsIso (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) (𝟙 X)) := by
    rw [h]
    infer_instance
  have : IsIso (relativeMatchingMap n (𝟙 X)) := by
    have h := relativeMatchingMap_snd (𝟙 X) (n := n)
    rw [← isIso_comp_right_iff _ (pullback.snd _ _), h]
    infer_instance
  infer_instance

/-- Property: in degree zero a Reedy fibration is a Kan fibration. -/
theorem IsReedyFibration.fibration_app_zero {f : X ⟶ Y} (h : IsReedyFibration f) :
    Fibration (f.app (op ⦋0⦌)) := by
  have he : ∀ j, IsEmpty ((∂Δ[0] : SSet.{0}).obj j) := fun j =>
    ⟨fun σ => SSet.boundary_zero.le j σ.2⟩
  have : IsIso (Functor.weightedLimObjMap (∂Δ[0] : SSet.{0}) f) :=
    ⟨(Functor.isLimitWeightedLimCone (∂Δ[0] : SSet.{0}) X).lift (fun j σ => (he j).elim σ)
      fun i _ σ => (he i).elim σ,
      Functor.weightedLimObjObj.hom_ext fun {j} σ => (he j).elim σ,
      Functor.weightedLimObjObj.hom_ext fun {j} σ => (he j).elim σ⟩
  have := h 0
  rw [← relativeMatchingMap_snd f]
  infer_instance

end Published3.ReedyFibrationSanity
