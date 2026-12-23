import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.Pointed
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting

/-!
# Pointed maps out of a pushout

Coherent transformations turn pushouts along monomorphisms into strict pullbacks along Kan
fibrations.  So for a pushout `j : A₀ ⟶ A` of a monomorphism `i : B₀ ⟶ B`, the strict fibre of
restriction along `j` over a constant map is that of restriction along `i`, and both homotopy
fibres are equivalent to it: pointed maps out of `j` are those out of `i`.  This applies to a
cell glued to a base along its boundary.

## Main results

* `TangleGeneral.Local.isPullback_coherentNat_precomp`: pushouts become pullbacks.
* `TangleGeneral.Local.isWeakEquivalence_pointedMap_of_isPushout`: pointed maps out of a pushout.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {A₀ A B₀ B : NUpleSimplicialSpace.{u} N} {f₀ : B₀ ⟶ A₀} {i : B₀ ⟶ B}
  {j : A₀ ⟶ A} {f : B ⟶ A}

/-- Coherent transformations turn a pushout of sources into a pullback. -/
theorem isPullback_coherentNat_precomp (sq : IsPushout f₀ i j f)
    (C : NUpleSimplicialSpace.{u} N) :
    IsPullback (coherentNat.precomp j C) (coherentNat.precomp f C) (coherentNat.precomp f₀ C)
      (coherentNat.precomp i C) :=
  (Canon.mapSpace.isPullback_precomp sq (Canon.InjectiveReplacement.obj C)).of_iso
    (Bridge.coherentNatIso A C).symm (Bridge.coherentNatIso A₀ C).symm
    (Bridge.coherentNatIso B C).symm (Bridge.coherentNatIso B₀ C).symm
    (by simp [Bridge.precomp_eq]) (by simp [Bridge.precomp_eq])
    (by simp [Bridge.precomp_eq]) (by simp [Bridge.precomp_eq])

/-- **Pointed maps out of a pushout of a monomorphism.** For a pushout `j` of a monomorphism
`i`, restriction of the maps pointed along `j` to maps pointed along `i` is a weak equivalence
into a target with Kan levels. -/
theorem isWeakEquivalence_pointedMap_of_isPushout [Mono i] (sq : IsPushout f₀ i j f)
    {C : NUpleSimplicialSpace.{u} N} (hC : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.map f₀ f sq.w.symm C x) := by
  let r {U V : NUpleSimplicialSpace.{u} N} (a : U ⟶ V) := coherentNat.precomp a C
  let z (U : NUpleSimplicialSpace.{u} N) : Δ[0] ⟶ coherentNat U C :=
    SSet.const (coherentNat.ofNatTrans (U.constAt x))
  have hsq := isPullback_coherentNat_precomp sq C
  have hi : Fibration (r i) := Bridge.fibration_precomp i hC
  have hj : Fibration (r j) :=
    (fibration_iff _).2 (MorphismProperty.of_isPullback hsq.flip ((fibration_iff _).1 hi))
  have hz : z A₀ ≫ r f₀ = z B₀ := by
    rw [SSet.const_comp, coherentNat.precomp_ofNatTrans, NUpleSimplicialSpace.comp_constAt]
  have hl := isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback (r j) (z A₀))
  refine hl.of_comp_left ?_
  have hr := isWeakEquivalence_hoPullback_lift_of_fibration_fst
    ((IsPullback.of_hasPullback (r j) (z A₀)).flip.paste_vert hsq).flip
  rw [pointedMapSpace.map, hoPullback.lift_map]
  convert hr using 2 <;> first | exact hz.symm | simp [r]

end TangleGeneral.Local
