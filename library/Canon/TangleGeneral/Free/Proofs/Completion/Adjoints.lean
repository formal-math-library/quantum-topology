import Canon.Bridge.Proofs.HigherCat.Duals.Completion
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.HigherCat.KMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.KTuplyMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Components
import Canon.TangleGeneral.Assembly.Proofs.Replacement
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerParts

/-!
# Adjoints in an inner completion

An inner completion meets every path component of every level, since it is a completion at each
value of the first indices. So an inner completion with the Segal condition has adjoints in all
dimensions as soon as the images of the cells of its source have adjoints in injectively fibrant
spaces.

## Main results

* `TangleGeneral.Free.surjective_mapπ₀_of_isInnerCompletion`
* `TangleGeneral.Free.hasAdjoints_of_innerCompletion`
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon.MultiSimplicialSpace (HasAdjointsAt HoldsAt IsInnerCompletion)

namespace TangleGeneral.Free

variable {k n : ℕ}

/-- An inner completion is surjective on the path components of every level. -/
theorem surjective_mapπ₀_of_isInnerCompletion {X Y : NUpleSimplicialSpace.{0} (k + n)}
    {c : X ⟶ Y} (hc : IsInnerCompletion c) (L : Fin (k + n) → SimplexCategory) :
    Function.Surjective (SSet.mapπ₀ (c.app (op L))) := by
  have e : (Canon.MultiSimplex.innerIncl fun i ↦ L (Fin.castAdd n i)).obj
      (fun i ↦ L (Fin.natAdd k i)) = L :=
    funext fun i ↦ by
      induction i using Fin.addCases <;> simp
  have h := (hc.level fun i ↦ L (Fin.castAdd n i)).surjective_π₀ fun i ↦ L (Fin.natAdd k i)
  exact e ▸ h

/-- An inner completion which is a k-monoidal space has adjoints in all dimensions, if every cell
of the source has both adjoints after any map to an injectively fibrant space. -/
theorem hasAdjoints_of_innerCompletion {T₀ T : NUpleSimplicialSpace.{0} (k + n)} {c : T₀ ⟶ T}
    (hc : IsInnerCompletion c) (hT : IsKMonoidal k 0 T)
    (hcell : ∀ (R : NUpleSimplicialSpace.{0} (k + n)) (Φ : T₀ ⟶ R),
      Canon.IsInjectivelyFibrant R → ∀ j, 1 ≤ j → j < k + n → ∀ x,
        HasAdjointsAt j R ((Φ.app (op (Canon.MultiSimplex.cell j (k + n)))).app _ x)) :
    HasAdjoints T := by
  intro j hj hjN
  have kT : ∀ K, SSet.KanComplex (T.obj K) := fun K ↦ hT.1.2.1 K.unop
  let u : T ⟶ Canon.InjectiveReplacement.obj T := Canon.InjectiveReplacement.unit T
  have hR : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj T) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant kT
  have hu := isWeakEquivalence_unit_app T
  have sR : Canon.MultiSimplicialSpace.IsNFoldSegalSpace (Canon.InjectiveReplacement.obj T) :=
    (Bridge.canon_isNFoldSegalSpace hT.1.1 kT).of_levelwise (F := u)
      (fun K ↦ (Bridge.isWeakEquivalence_iff _).2 (hu K)) hR.kanComplex_obj
  refine Bridge.AdmitsAdjointCells.admitsAdjoints kT
    ((Bridge.admitsAdjointCells_cells_iff j u kT hR.kanComplex_obj hu).2
      (Bridge.admitsAdjointCells_of_forall hj hjN hR (fun i _ ↦ sR.isSegal i) (fun _ ↦ sR)
        fun z ↦ ?_))
  obtain ⟨d, hd⟩ := (hu (op (Canon.MultiSimplex.cell j (k + n)))).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨a, ha⟩ := surjective_mapπ₀_of_isInnerCompletion hc
    (Canon.MultiSimplex.cell j (k + n)) d
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  have hz : SSet.π₀.mk (((c ≫ u).app (op (Canon.MultiSimplex.cell j (k + n)))).app _ x) =
      SSet.π₀.mk z := by
    rw [← hd, ← ha, SSet.mapπ₀_mk]
    exact (SSet.mapπ₀_mk _ _).symm
  exact ⟨HoldsAt.congr hz (hcell _ (c ≫ u) hR j hj hjN x).1,
    HoldsAt.congr hz (hcell _ (c ≫ u) hR j hj hjN x).2⟩

end TangleGeneral.Free
