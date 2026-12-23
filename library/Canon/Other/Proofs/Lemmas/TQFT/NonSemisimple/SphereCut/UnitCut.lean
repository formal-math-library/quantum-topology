import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.PairRow
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.UnitState

/-!
# Cutting the sphere of the unit

A cut of the identity of a surface into a test and a state goes along a relabelling of the
surface. So a cut of the sphere of the pair of ends `V₀` gives one of `Ŝ₀` into a test and any
ball of the unit.

## Main results

* `Canon.IsStatePairing.exists_cut_relabel`
* `Canon.IsStatePairing.exists_cut_gradingSphere_zero`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
    IsComposite S.identityCylinder M M)
  (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)

namespace IsStatePairing

include hC hU hA hL hP hZ in
/-- A cut of an identity into a test and a state goes along a relabelling. -/
theorem exists_cut_relabel {A B : DecoratedSurface r} (L : Relabelling A B)
    {Bc : DecoratedCobordism (empty r) A} {Bd : DecoratedCobordism A (empty r)}
    (hcut : ∃ (N : DecoratedCobordism A A) (c : ℂ),
      c ≠ 0 ∧ IsComposite Bd Bc N ∧ ActsAs P c A.identityCylinder N) :
    ∃ (N : DecoratedCobordism B B) (c : ℂ), c ≠ 0 ∧
      IsComposite (Bd.relabelIn L.symm) (Bc.relabel L) N ∧
        ActsAs P c B.identityCylinder N := by
  obtain ⟨N, c, hc, hN, hact⟩ := hcut
  refine ⟨(N.relabel L).relabelIn L.symm, c, hc,
    (hN.relabel L).relabelIn hC hU hA hL L.symm, ?_⟩
  have h := (hact.comp_right hC hU hA hP hZ (isComposite_relabel_identityCylinder _ L)
    (isComposite_relabel_identityCylinder N L)).relabelIn hC hU hA hL hP hZ L.symm
  have e := ((isDiffeomorphic_relabel_identityCylinder hU hL L).relabelIn L.symm).trans
    (isDiffeomorphic_relabelIn_symm B.identityCylinder L).symm
  simpa only [one_mul] using (e.symm.actsAs hU hP hZ).trans hC h

variable (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y →
  X.IsExtendedCGPInvariant x → Y.IsExtendedCGPInvariant x)

include hC hU hA hL hP hZ hI in
/-- **Cutting the sphere of the unit.** A cut of the sphere of the pair of ends `V₀` gives one of
`Ŝ₀` into a test and any given ball of the unit. -/
theorem exists_cut_gradingSphere_zero (hr : ¬ 4 ∣ r)
    {Bu : DecoratedCobordism (empty r) (gradingSphere r 0)} (hBu : Bu.IsUnitBall)
    {Bc : DecoratedCobordism (empty r) (SphereRow.pair r).sphere}
    {Bd : DecoratedCobordism (SphereRow.pair r).sphere (empty r)}
    (hcut : ∃ (N : DecoratedCobordism (SphereRow.pair r).sphere (SphereRow.pair r).sphere)
      (c : ℂ), c ≠ 0 ∧ IsComposite Bd Bc N ∧
        ActsAs P c (SphereRow.pair r).sphere.identityCylinder N) :
    ∃ (N : DecoratedCobordism (gradingSphere r 0) (gradingSphere r 0)) (c : ℂ), c ≠ 0 ∧
      IsComposite (Bd.relabelIn (SphereRow.pairRelabelling r).symm) Bu N ∧
        ActsAs P c (gradingSphere r 0).identityCylinder N :=
  exists_cut_unitBall hC hU hA hP hZ hI hr hBu
    (exists_cut_relabel hC hU hA hL hP hZ (SphereRow.pairRelabelling r) hcut)

end IsStatePairing

end Canon

end
