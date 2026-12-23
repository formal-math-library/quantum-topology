import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.MergeUndo

/-!
# The snake in degree zero

Two balls of the unit are the pair created beside a sphere of degree zero: by the right unit law
the first of them disappears into the pants, so the snake acts as the test beside the second ball,
which is a multiple of the identity as the sphere of degree zero is cut there.

Existence, uniqueness and associativity of composites, the left unit, existence and uniqueness of
the values, the right unit law of pants and the cut along `Ŝ₀` are hypotheses here.

## Main results

* `Canon.IsStatePairing.exists_snake_zero`
-/

noncomputable section

open Set Function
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
  (hPuR : ∀ {k l : ℤ} {B : DecoratedSurface r}
    {Bu : DecoratedCobordism (empty r) (gradingSphere r k)}
    {Q : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r k))
      (gradingSphere r l)} {R},
      Bu.IsUnitBall → Q.IsPants l k →
        IsComposite ((gradingSphere r l).identityCylinder.disjointSum Bu) Q R →
          ∀ {W X}, IsComposite W (B.identityCylinder.disjointSum
              (R.relabelIn (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)) X →
            universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) X =
              universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) W)
  {Bu : DecoratedCobordism (empty r) (gradingSphere r 0)} (hBu : Bu.IsUnitBall)
  {Bd : DecoratedCobordism (gradingSphere r 0) (empty r)}
  (hcut : ∃ (N : DecoratedCobordism (gradingSphere r 0) (gradingSphere r 0)) (c : ℂ), c ≠ 0 ∧
    IsComposite Bd Bu N ∧ ActsAs P c (gradingSphere r 0).identityCylinder N)

namespace DecoratedCobordism

include hC hU hA hL in
/-- A test beside a state is the test followed by the state. -/
private theorem isComposite_test_beside_state {S T : DecoratedSurface r}
    (B : DecoratedCobordism S (empty r)) (K : DecoratedCobordism (empty r) T) :
    IsComposite B (K.relabel (Relabelling.ofEmptyLeft (empty r) T))
      ((B.disjointSum K).relabelIn (Relabelling.sumEmpty S (empty r)).symm) := by
  have : IsEmpty (empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  let Z := (empty r).identityCylinder
  let σ₀ := Relabelling.sumEmpty (empty r) (empty r)
  let τ := Relabelling.sumEmpty S (empty r)
  let eT := (Relabelling.sumComm (empty r) T).trans (Relabelling.sumEmpty T (empty r))
  have h : IsComposite (B.disjointSum Z) (Z.disjointSum K) (B.disjointSum K) :=
    (isComposite_identityCylinder B).disjointUnion (hL K) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
  have e : (B.relabel σ₀.symm).IsDiffeomorphic ((B.disjointSum Z).relabelIn τ.symm) :=
    (((isDiffeomorphic_relabelIn_symm B τ).trans
      ((isDiffeomorphic_relabel_sumEmpty B Z rfl).symm.relabelIn τ.symm)).relabel σ₀.symm).trans
      ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
        ((isDiffeomorphic_relabel_symm _ σ₀).symm.relabelIn τ.symm))
  have e₀ : ((Z.disjointSum K).relabel eT).IsDiffeomorphic
      (K.relabelIn ((Relabelling.sumComm (empty r) (empty r)).trans σ₀)) :=
    (isDiffeomorphic_relabel_relabel _ _ _).symm.trans
      (((isDiffeomorphic_relabel_sumComm Z K).relabel _).trans
        ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
          (((isDiffeomorphic_relabel_sumEmpty K Z rfl).relabelIn _).trans
            (isDiffeomorphic_relabelIn_relabelIn _ _ _))))
  have eK : (K.relabel eT.symm).IsDiffeomorphic ((Z.disjointSum K).relabelIn σ₀.symm) :=
    (((isDiffeomorphic_relabelIn_refl K).symm.trans
      ((isDiffeomorphic_relabelIn_congr _ (L := Relabelling.refl (empty r))
        (L' := σ₀.symm.trans ((Relabelling.sumComm (empty r) (empty r)).trans σ₀))
          fun x ↦ isEmptyElim x).trans
          (isDiffeomorphic_relabelIn_relabelIn _ _ _).symm)).relabel eT.symm).trans
      ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
        (((e₀.symm.relabel eT.symm).trans
          (isDiffeomorphic_relabel_symm _ eT).symm).relabelIn σ₀.symm))
  exact ((h.relabelIn hC hU hA hL τ.symm).of_isDiffeomorphic e.symm (isDiffeomorphic_refl _)
    (isDiffeomorphic_refl _)).relabelIn_middle hC hU |>.of_isDiffeomorphic
      (isDiffeomorphic_refl _) eK.symm (isDiffeomorphic_refl _)

end DecoratedCobordism

namespace IsStatePairing

include hC hU hA hL hP hZ hPuR hBu hcut in
/-- **The snake in degree zero.** A pair created beside a sphere of degree zero, one capped with
it by pants and a test the sphere is cut at, acts as a non-zero multiple of the identity. -/
theorem exists_snake_zero
    {Q : DecoratedCobordism ((gradingSphere r 0).disjointUnion (gradingSphere r 0))
      (gradingSphere r 0)} (hQ₁ : Q.IsPants 0 0) :
    ∃ (E : DecoratedCobordism (empty r)
        ((gradingSphere r 0).disjointUnion (gradingSphere r 0))) (a : ℂ), a ≠ 0 ∧
      ∀ {R S}, IsComposite Q Bd R →
        IsComposite (((gradingSphere r 0).identityCylinder.disjointSum E).relabelIn
            (Relabelling.sumEmpty (gradingSphere r 0) (empty r)).symm)
          ((R.disjointSum (gradingSphere r 0).identityCylinder).relabelIn
            (Relabelling.sumAssoc (gradingSphere r 0) (gradingSphere r 0)
              (gradingSphere r 0)).symm) S →
        ActsAs P a S ((gradingSphere r 0).identityCylinder.relabel
          (Relabelling.ofEmptyLeft (empty r) (gradingSphere r 0))) := by
  let O := gradingSphere r 0
  let ID := O.identityCylinder
  let o := Relabelling.ofEmptyLeft (empty r) O
  let σ := (Relabelling.sumEmpty O (empty r)).symm
  obtain ⟨N, c, hc, hN, hcut⟩ := hcut
  obtain ⟨E, hE⟩ := hC Bu ((Bu.disjointSum ID).relabelIn o)
  refine ⟨E, c⁻¹, inv_ne_zero hc, fun {R S} hR hS ↦ ?_⟩
  -- the first ball disappears into the pants
  obtain ⟨R₃, hR₃⟩ := hC (ID.disjointSum Bu) Q
  obtain ⟨R', hR'⟩ := hC (ID.disjointSum Bu) R
  obtain ⟨K, hK⟩ := hC R₃ Bd
  have eR : R'.IsDiffeomorphic K := (hA _ _ _ _ _ _ _ hR₃ hK hR hR').symm
  have h₁ : ActsAs P 1 (R₃.relabelIn σ) ID := fun B W _ _ hX hX' ↦ by
    rw [one_smul, hPuR hBu hQ₁ hR₃ hX]
    exact hP.vector_eq hU hZ (isComposite_identityCylinder W) (hX'.of_isDiffeomorphic
      (isDiffeomorphic_refl _)
      (isDisjointUnion_identityCylinder B O).isDiffeomorphic_disjointSum.symm
      (isDiffeomorphic_refl _))
  have h₂ : ActsAs P (1 * 1) (R'.relabelIn σ) Bd :=
    ((eR.relabelIn σ).actsAs hU hP hZ).trans hC
      (ActsAs.comp_right hC hU hA hP hZ h₁ (hK.relabelIn hC hU hA hL σ) (hL Bd))
  -- the creation in two steps
  let T := (R'.disjointSum ID).relabelIn (((Relabelling.refl O).sum o).trans
    (Relabelling.sumAssoc O (empty r) O).symm)
  have eT : T.IsDiffeomorphic ((R'.relabelIn σ).disjointSum ID) :=
    ((isDiffeomorphic_refl _).disjointSum (isDiffeomorphic_relabelIn_refl _).symm).trans
      ((isDiffeomorphic_disjointSum_relabelIn _ σ _ (Relabelling.refl O)).trans
        (isDiffeomorphic_relabelIn_congr _ (by rintro (x | x) <;> rfl))) |>.symm
  let U₀ := (ID.disjointSum Bu).relabelIn σ
  have hCr : IsComposite U₀ (ID.disjointSum ((Bu.disjointSum ID).relabelIn o))
      ((ID.disjointSum E).relabelIn σ) :=
    ((isComposite_identityCylinder ID).disjointUnion hE (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)).relabelIn
        hC hU hA hL σ
  obtain ⟨S', hS'⟩ := hC U₀ T
  have eS : S.IsDiffeomorphic S' :=
    hA _ _ _ _ _ _ _ hCr hS (isComposite_bracket hC hU hA hL hR' o) hS'
  -- the second ball stands beside the test
  have hU₀ : IsComposite U₀ (Bd.disjointSum ID) ((Bd.disjointSum Bu).relabelIn σ) :=
    ((hL Bd).disjointUnion (isComposite_identityCylinder Bu) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)).relabelIn
        hC hU hA hL σ
  have h₃ : ActsAs P (1 * (1 * 1)) T (Bd.disjointSum ID) :=
    (eT.actsAs hU hP hZ).trans hC (ActsAs.beside_right hC hU hA hL hP hZ h₂ O)
  have h₄ : ActsAs P (1 * (1 * (1 * 1))) S ((Bd.disjointSum Bu).relabelIn σ) :=
    (eS.actsAs hU hP hZ).trans hC (ActsAs.comp_left hC hU hA hP hZ h₃ hS' hU₀)
  -- the cut
  have e : ((Bd.disjointSum Bu).relabelIn σ).IsDiffeomorphic (N.relabel o) :=
    hU _ _ _ _ (isComposite_test_beside_state hC hU hA hL Bd Bu) (hN.relabel o)
  have h₅ : ActsAs P c⁻¹ (N.relabel o) (ID.relabel o) :=
    ActsAs.comp_right hC hU hA hP hZ (hcut.symm hc) (isComposite_relabel_identityCylinder N o)
      (isComposite_relabel_identityCylinder ID o)
  simpa using h₄.trans hC ((e.actsAs hU hP hZ).trans hC h₅)

end IsStatePairing

end Canon

end
