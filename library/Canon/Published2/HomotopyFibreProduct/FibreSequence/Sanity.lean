/-
Tests for `Canon.Published2.HomotopyFibreProduct.FibreSequence`.
-/
import Canon.Published2.HomotopyFibreProduct.FibreSequence
import Canon.Published2.HomotopyFibreProduct.MappingPathMaps
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Tests for fibre sequences of simplicial spaces

* For Kan complexes the map to the homotopy fibre is a weak homotopy equivalence.
* The fibre of a levelwise Kan fibration gives a fibre sequence, in particular the homotopy fibre in
  the mapping path space of any map of diagrams of Kan complexes.
* Over the one-point space the sequence is a fibre sequence exactly when its first map is a weak
  homotopy equivalence in each level; the empty space is not the fibre of the point.
* In a fibre sequence whose last two members are Segal spaces the first is a Segal space when its
  levels are Kan complexes.
-/

namespace Published2.FibreSequenceSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopyFibreProduct
open HomotopicalAlgebra SSet.modelCategoryQuillen

variable {J : Type*} [Category J] {M E A : J ⥤ SSet.{u}}

/-- For diagrams of Kan complexes with a constant composite: the map from `M` to the homotopy fibre of
`p` over the point is a weak homotopy equivalence in each level. -/
theorem isFibreSequence_iff {j : M ⟶ E} {p : E ⟶ A} {a : (Functor.const J).obj Δ[0] ⟶ A}
    (hE : ∀ i, SSet.KanComplex (E.obj i)) (hA : ∀ i, SSet.KanComplex (A.obj i))
    (w : ∀ i, j.app i ≫ p.app i = SSet.stdSimplex.isTerminalObj₀.from (M.obj i) ≫ a.app i) :
    IsFibreSequence j p a ↔ ∀ i, IsWeakEquivalence
      (hoPullback.lift (w i) : M.obj i ⟶ (homotopyFibre p a).obj i) := by
  refine forall_congr' fun i => ?_
  have := hE i
  have := hA i
  have := kanComplex_stdSimplex_zero.{u}
  exact isHomotopyPullback_iff (w i)

/-- A map of diagrams of Kan complexes which is a Kan fibration in each level forms a fibre sequence
with its fibre over a point. -/
theorem isFibreSequence_of_isPullback {j : M ⟶ E} {p : E ⟶ A} {a : (Functor.const J).obj Δ[0] ⟶ A}
    (hE : ∀ i, SSet.KanComplex (E.obj i)) (hA : ∀ i, SSet.KanComplex (A.obj i))
    (hp : ∀ i, Fibration (p.app i)) (h : IsPullback j (toPoint M) p a) : IsFibreSequence j p a := by
  intro i
  have := hE i
  have := hA i
  have := hp i
  have := kanComplex_stdSimplex_zero.{u}
  exact .of_isWeakEquivalence_lift (h.app i).w
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst (h.app i))

/-- The homotopy fibre of a map of diagrams of Kan complexes forms a fibre sequence with the mapping
path fibration. -/
theorem isFibreSequence_endpoint {X Z : J ⥤ SSet.{u}} (f : X ⟶ Z)
    (z : (Functor.const J).obj Δ[0] ⟶ Z) (hX : ∀ i, SSet.KanComplex (X.obj i))
    (hZ : ∀ i, SSet.KanComplex (Z.obj i)) :
    IsFibreSequence (homotopyFibre.incl f z) (mappingPathSpace.endpoint f) z := by
  refine isFibreSequence_of_isPullback (fun i => ?_) hZ (fun i => ?_)
    (.of_forall_isPullback_app fun i => ?_)
  · have := hX i
    have := hZ i
    exact kanComplex_hoPullback (f.app i) (𝟙 (Z.obj i))
  · have := hX i
    have := hZ i
    exact fibration_hoPullback_snd (f.app i) (𝟙 (Z.obj i))
  · have e : (toPoint (homotopyFibre f z)).app i = hoPullback.snd (f.app i) (z.app i) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [e]
    exact isPullback_hoPullback_map_snd_of_eq (z.app i) (f.app i) (𝟙 (Z.obj i)) (by simp)

/-- A sequence `M ⟶ E ⟶ *` of diagrams of Kan complexes that ends in the one-point space is a fibre
sequence exactly when the map from `M` to `E` is a weak homotopy equivalence in each level. -/
theorem isFibreSequence_toPoint_iff (j : M ⟶ E) (hE : ∀ i, SSet.KanComplex (E.obj i)) :
    IsFibreSequence j (toPoint E) (𝟙 _) ↔ ∀ i, IsWeakEquivalence (j.app i) := by
  refine forall_congr' fun i => ?_
  have := hE i
  have := kanComplex_stdSimplex_zero.{u}
  have : SSet.KanComplex (((Functor.const J).obj (Δ[0] : SSet.{u})).obj i) :=
    kanComplex_stdSimplex_zero
  have w : j.app i ≫ (toPoint E).app i = SSet.stdSimplex.isTerminalObj₀.from (M.obj i) ≫
      NatTrans.app (𝟙 ((Functor.const J).obj (Δ[0] : SSet.{u}))) i :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h := isWeakEquivalence_hoPullback_fst_of_isIso ((toPoint E).app i)
    (NatTrans.app (𝟙 ((Functor.const J).obj (Δ[0] : SSet.{u}))) i)
  refine (isHomotopyPullback_iff w).trans ⟨fun h' => ?_, fun h' => ?_⟩
  · have := h'.comp h
    rwa [hoPullback.lift_fst] at this
  · exact h.of_comp_right (by rwa [hoPullback.lift_fst])

/-- The empty space is not the fibre of the one-point space over its point. -/
theorem not_isFibreSequence_empty (i : J)
    (j : (Functor.const J).obj (discrete.obj PEmpty.{u + 1}) ⟶ (Functor.const J).obj Δ[0]) :
    ¬ IsFibreSequence j (toPoint _) (𝟙 _) := by
  intro h
  have h' := (isFibreSequence_toPoint_iff j fun _ => kanComplex_stdSimplex_zero).1 h i
  obtain ⟨c, -⟩ := h'.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨x, -⟩ := SSet.π₀.mk_surjective c
  exact PEmpty.elim x

/-- In a fibre sequence `M ⟶ E ⟶ A` with Segal spaces `E` and `A` the simplicial space `M` is a Segal
space when its levels are Kan complexes. -/
theorem isSegalSpace_of_isFibreSequence {M E A : SimplicialObject SSet.{u}} {j : M ⟶ E} {p : E ⟶ A}
    {a : (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] ⟶ A} (h : IsFibreSequence j p a)
    (hM : ∀ n : ℕ, SSet.KanComplex (M _⦋n⦌)) (hE : IsSegalSpace E) (hA : IsSegalSpace A) :
    IsSegalSpace M := by
  have := kanComplex_stdSimplex_zero.{u}
  let φ : M ⟶ levelwise p a :=
    { app := fun n => hoPullback.lift (h n).w
      naturality := fun n n' θ => by
        refine hoPullback.hom_ext ?_ ?_ ?_ <;>
          simp [levelwise, hoPullbackFunctor, pathSpace.const_map] }
  have hS := isSegalSpace_hoPullbackFunctor p a hE hA (isSegalSpace_const Δ[0])
  refine (isSegalSpace_iff_of_isWeakEquivalence φ (fun n => ?_) hM hS.1).2 hS
  have := hE.1 n
  have := hA.1 n
  exact (h (op ⦋n⦌)).isWeakEquivalence_lift

end Published2.FibreSequenceSanity
