import Canon.TangleGeneral.Slices.Proofs.Slice
import Canon.TangleGeneral.Values.Proofs.Forced.Members

/-!
# Tangles without critical points of the time have degenerate boxes

Products with the interval of the framed point give all tangles without critical points of the
time up to weak equivalence.  A square of the plane in a part equivalent to a diagram without
the time is, up to paths, degenerate in the time.

## Main results

* `TangleGeneral.Values.surjective_mapπ₀_of_forgetTime`: what is equivalent to a diagram without
  the time is constant in the time, on components.
* `TangleGeneral.Values.exists_degenerate_of_forgetTime`: **squares of a part equivalent to a
  diagram without the time are degenerate.**
-/

open CategoryTheory Simplicial Opposite HigherCat.Bridge HigherTangle
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart
open TangleGeneral.Slices (forgetTime)

noncomputable section

namespace TangleGeneral.Values

/-- A diagram equivalent to one read from the directions before the time has every map which is
invertible there surjective on components. -/
theorem surjective_mapπ₀_of_forgetTime {e n : ℕ} {W : Local.Diagram (e + n)}
    {R : Local.Diagram (e + (n + 1))} (φ : forgetTime e n ⋙ W ⟶ R)
    (hφ : ∀ K, HigherCat.IsWeakEquivalence (φ.app K))
    {K K' : (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ} (f : K ⟶ K')
    (hf : IsIso ((forgetTime e n).map f)) : Function.Surjective (SSet.mapπ₀ (R.map f)) := by
  have hW : IsIso ((forgetTime e n ⋙ W).map f) :=
    inferInstanceAs (IsIso (W.map ((forgetTime e n).map f)))
  have h : Function.Surjective (SSet.mapπ₀ (φ.app K ≫ R.map f)) := by
    rw [← φ.naturality f]
    exact ((HigherCat.isWeakEquivalence_of_isIso _).comp (hφ K')).bijective_mapπ₀.2
  intro c
  obtain ⟨b, hb⟩ := h c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective b
  refine ⟨SSet.π₀.mk ((φ.app K).app (op ⦋0⦌) x), ?_⟩
  rw [← hb, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  rfl

/-- A map of plane indices which is invertible in the first direction is invertible in all
directions before the last. -/
theorem isIso_planeIndex_map_castSucc {J J' : Fin 2 → SimplexCategory} (θ : J ⟶ J')
    (hθ : IsIso (θ 0)) (j : ℕ) (i : Fin (j + 1)) :
    IsIso ((planeIndex j).map θ i.castSucc) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hθ
  | succ j ih =>
    induction i using Fin.cases with
    | zero => exact inferInstanceAs (IsIso (𝟙 (⦋1⦌ : SimplexCategory)))
    | succ i => exact ih i

/-- A degeneracy in the time is invertible once the time is forgotten. -/
theorem isIso_forgetTime_planeIndex {J J' : Fin 2 → SimplexCategory} (θ : J ⟶ J')
    (hθ : IsIso (θ 0)) (j : ℕ) :
    IsIso ((forgetTime (j + 1) 0).map ((planeIndex j).map θ).op) := by
  have : IsIso ((HigherCat.initFunctor (j + 1)).map ((planeIndex j).map θ)) :=
    (isIso_pi_iff _).2 (isIso_planeIndex_map_castSucc θ hθ j)
  exact inferInstanceAs (IsIso ((HigherCat.initFunctor (j + 1)).map ((planeIndex j).map θ)).op)

/-- A square of a subdiagram which is equivalent to a diagram without the time is, up to paths,
degenerate in the time. -/
theorem exists_degenerate_of_forgetTime {j : ℕ} {W : Local.Diagram (j + 1)}
    {T : Local.Diagram (j + 2)} {R : Local.Sub T} (φ : forgetTime (j + 1) 0 ⋙ W ⟶ R.toDiagram)
    (hφ : ∀ K, HigherCat.IsWeakEquivalence (φ.app K))
    (x : (((NUpleSimplicialSpace.cells 1 (plane j T)) _⦋1⦌) _⦋1⦌) _⦋0⦌) (hx : R.Mem x) :
    ∃ z : (((NUpleSimplicialSpace.cells 1 (plane j T)) _⦋1⦌) _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk x = SSet.π₀.mk
        ((((NUpleSimplicialSpace.cells 1 (plane j T)) _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) z) := by
  let θ : cellIndex 1 1 ⟶ cellIndex 1 0 := (cellIndexFunctor 1 2).map
    ((𝟙 ⦋1⦌, SimplexCategory.σ (0 : Fin 1)) :
      ((⦋1⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))
  obtain ⟨c, hc⟩ := surjective_mapπ₀_of_forgetTime φ hφ ((planeIndex j).map θ).op
    (isIso_forgetTime_planeIndex θ (inferInstanceAs (IsIso (𝟙 (⦋1⦌ : SimplexCategory)))) j)
    (SSet.π₀.mk (⟨_, hx⟩ : (R.toDiagram.obj _) _⦋0⦌))
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨z.1, ?_⟩
  have e := congrArg (SSet.mapπ₀ (R.ι.app _)) hc
  rw [SSet.mapπ₀_mk] at e
  exact ((SSet.mapπ₀_mk _ _).symm.trans e.symm).trans (SSet.mapπ₀_mk _ _)

end TangleGeneral.Values

end
