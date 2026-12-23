/-
Bar constructions of the natural numbers with a constant last direction, as targets of field
theories with non-trivial loops at the unit.
-/
import Canon.HigherCat.Extension.Sanity
import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.BarParallel
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.PrTensor.FramedFieldTheory.Witnesses.LoopValueComplete

/-!
# Bar constructions extended by a constant direction

The `k`-fold bar construction of the natural numbers, with a constant last direction, has one
object, one morphism in each dimension below `k` and the natural numbers as `k`-morphisms: its
`k`-fold loops at the unit are not all trivial.

## Main results

* `HigherCat.barExtension.exists_loop_two`, `HigherCat.barExtension.exists_loop_three`: for
  `k = 2` and `k = 3` some loop is not equivalent to the iterated identity of the unit.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat.NUpleSimplicialSpace

namespace HigherCat

/-- The `k`-fold bar construction of the natural numbers in any universe, extended by a constant
last direction. -/
noncomputable def barExtension (k : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{u} (k + 1) :=
  (barGamma k).obj (AddCommMonCat.of (ULift.{u} ℕ)) ⋙ extensionFunctor k

namespace barExtension

/-- Its levels are Kan complexes. -/
theorem kanComplex_obj_obj (k : ℕ) (m : SegalGamma) (M : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((barExtension.{u} k).obj m).obj M) :=
  barGamma.kanComplex_obj_obj k (ULift.{u} ℕ) m _

/-- The levels of its value at `⟨0⟩` are weakly contractible. -/
theorem isWeakEquivalence_toUnit_obj_zero (k : ℕ) (M : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((barExtension.{u} k).obj (0 : ℕ)).obj M)) :=
  (isSymmetricMonoidal_barGamma (k := k) (ULift.{u} ℕ)).isWeakEquivalence_toUnit_obj_zero _

/-- Its value at `⟨1⟩` is complete. -/
theorem isCompleteNFoldSegal_obj_one (k : ℕ) :
    IsCompleteNFoldSegal ((barExtension.{u} k).obj (1 : ℕ)) :=
  isCompleteNFoldSegal_extensionFunctor_obj
    ((bar_isCompleteNFoldSegal fun _ _ h => funext fun i =>
      ULift.ext _ _ (Nat.eq_zero_of_add_eq_zero_right (congrArg (fun c => (c i).down) h))).of_iso
        (barGammaObjIso (k := k) (ULift.{u} ℕ) 1).symm)

/-- At a shape whose first `k` entries are `⦋1⦌` it has a cell that comes from no cell of the
unit part, even up to paths. -/
theorem exists_cell_ne_unit (k : ℕ) {K : Fin (k + 1) → SimplexCategory}
    (hK : ∀ i : Fin k, K i.castSucc = ⦋1⦌) :
    ∃ p : (((barExtension.{u} k).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      ∀ z : (((barExtension.{u} k).obj (0 : ℕ)).obj (op K)) _⦋0⦌,
        SSet.π₀.mk ((((barExtension.{u} k).map (SegalGamma.unitHom (1 : ℕ))).app (op K)).app
          (op ⦋0⦌) z) ≠ SSet.π₀.mk p := by
  obtain ⟨f, hf⟩ := (boxSubmonoid.eval_corner_bijective (A := ULift.{u} ℕ)
    (m := fun i : Fin k => K i.castSucc) (funext hK)).2 (ULift.up 1)
  refine ⟨fun _ => f, fun z h => ?_⟩
  have h' := congrFun (congrArg (π₀DiscreteEquiv _) h) (0 : Fin 1)
  have hz : (0 : boxSubmonoid (ULift.{u} ℕ) fun i : Fin k => K i.castSucc) = f := by
    refine Eq.trans ?_ h'
    change (0 : boxSubmonoid (ULift.{u} ℕ) fun i : Fin k => K i.castSucc) =
      gammaPush (SegalGamma.unitHom (1 : ℕ)).hom.toFun z 0
    exact (Fintype.sum_empty (fun i : Fin 0 =>
      if (SegalGamma.unitHom (1 : ℕ)).hom.toFun i.succ = (0 : Fin 1).succ then z i else 0)).symm
  rw [← hz] at hf
  exact zero_ne_one (congrArg ULift.down hf)

/-- For `k = 2`: some 2-fold loop at the unit is not equivalent to the iterated identity. -/
theorem exists_loop_two (e : ((barExtension.{u} 2).obj (0 : ℕ)).Obj) :
    ∃ ℓ : (iteratedLooping 2 (n := 1) ((barExtension.{u} 2).obj (1 : ℕ))
        (gammaBase (barExtension.{u} 2) e (1 : ℕ))).Obj,
      ¬ IsEquivalentObj _
        (iteratedLooping.base 2 (n := 1) ((barExtension.{u} 2).obj (1 : ℕ))
          (gammaBase (barExtension.{u} 2) e (1 : ℕ))) ℓ := by
  obtain ⟨p, hp⟩ := exists_cell_ne_unit 2 (K := loopIndex 2 (zeroIndex 1)) fun i => by
    fin_cases i <;> rfl
  refine closedCells.exists_loop_not_isEquivalentObj_base 2 (barExtension.{u} 2) e
    (kanComplex_obj_obj 2) (isWeakEquivalence_toUnit_obj_zero 2)
    (isCompleteNFoldSegal_obj_one 2) (p := p) ?_ hp
  refine haveSameFaces_of_subsingleton (fun i hi => ⟨fun c c' => ?_⟩) _ _
  exact barGamma.cell_eq_of_len_eq_zero (A := ULift.{u} ℕ)
    (K := fun a : Fin 2 => CubeBoundary.zeroAt (loopIndex 2 (zeroIndex 1)) i a.castSucc)
    (i := ⟨i, hi⟩) (by rw [CubeBoundary.zeroAt_len]; exact if_pos (Fin.ext rfl)) c c'

/-- For `k = 3`: some 3-fold loop at the unit is not equivalent to the iterated identity. -/
theorem exists_loop_three (e : ((barExtension.{u} 3).obj (0 : ℕ)).Obj) :
    ∃ ℓ : (iteratedLooping 3 (n := 1) ((barExtension.{u} 3).obj (1 : ℕ))
        (gammaBase (barExtension.{u} 3) e (1 : ℕ))).Obj,
      ¬ IsEquivalentObj _
        (iteratedLooping.base 3 (n := 1) ((barExtension.{u} 3).obj (1 : ℕ))
          (gammaBase (barExtension.{u} 3) e (1 : ℕ))) ℓ := by
  obtain ⟨p, hp⟩ := exists_cell_ne_unit 3 (K := loopIndex 3 (zeroIndex 1)) fun i => by
    fin_cases i <;> rfl
  refine closedCells.exists_loop_not_isEquivalentObj_base 3 (barExtension.{u} 3) e
    (kanComplex_obj_obj 3) (isWeakEquivalence_toUnit_obj_zero 3)
    (isCompleteNFoldSegal_obj_one 3) (p := p) ?_ hp
  refine haveSameFaces_of_subsingleton (fun i hi => ⟨fun c c' => ?_⟩) _ _
  exact barGamma.cell_eq_of_len_eq_zero (A := ULift.{u} ℕ)
    (K := fun a : Fin 3 => CubeBoundary.zeroAt (loopIndex 3 (zeroIndex 1)) i a.castSucc)
    (i := ⟨i, hi⟩) (by rw [CubeBoundary.zeroAt_len]; exact if_pos (Fin.ext rfl)) c c'

end barExtension

end HigherCat
