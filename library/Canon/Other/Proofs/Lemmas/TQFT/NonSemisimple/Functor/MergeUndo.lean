import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ActsAs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.MergeInjective

/-!
# Pants are undone by a pair of opposite spheres

A pair of opposite grading spheres created beside the large sphere of pants, one of which is merged
with it, undoes the pants up to a non-zero scalar: by associativity the first of the pair merges
with the second small sphere instead, the sphere of degree zero between them is cut into a ball
backwards and a ball, the snake so formed is an identity and the ball is the unit. So merging with
pants is injective.

Existence, uniqueness and associativity of composites, the left unit, existence and uniqueness of
the values, existence, associativity and the unit law of pants, the cut along `Ŝ₀` and the snake
are hypotheses here.

## Main results

* `Canon.DecoratedCobordism.isComposite_bracket`;
* `Canon.IsStatePairing.injective_merge_of_snake`.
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
  (hQ : ∀ k l n : ℤ, n = k + l → ∃ Q : DecoratedCobordism
    ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r n), Q.IsPants k l)
  (hPA : ∀ {k l p kl lp n : ℤ} {B : DecoratedSurface r}
    {Q₁ : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r kl)}
    {Q₂ : DecoratedCobordism ((gradingSphere r kl).disjointUnion (gradingSphere r p))
      (gradingSphere r n)}
    {Q₁' : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r p))
      (gradingSphere r lp)}
    {Q₂' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r lp))
      (gradingSphere r n)} {R R'},
      Q₁.IsPants k l → Q₂.IsPants kl p → Q₁'.IsPants l p → Q₂'.IsPants k lp →
        IsComposite (Q₁.disjointSum (gradingSphere r p).identityCylinder) Q₂ R →
          IsComposite ((gradingSphere r k).identityCylinder.disjointSum Q₁') Q₂' R' →
            ∀ {W X X'}, IsComposite W (B.identityCylinder.disjointSum R) X →
              IsComposite W (B.identityCylinder.disjointSum
                  (R'.relabelIn (Relabelling.sumAssoc _ _ _))) X' →
                universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X =
                  universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X')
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
  (hsnake : ∀ {l : ℤ} {Q : DecoratedCobordism
      ((gradingSphere r l).disjointUnion (gradingSphere r (-l))) (gradingSphere r 0)},
    Q.IsPants l (-l) → ∃ (E : DecoratedCobordism (empty r)
        ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (a : ℂ), a ≠ 0 ∧
      ∀ {R S}, IsComposite Q Bd R →
        IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
            (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)
          ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
            (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
              (gradingSphere r l)).symm) S →
        ActsAs P a S ((gradingSphere r l).identityCylinder.relabel
          (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l))))

namespace DecoratedCobordism

variable {R S T U V : DecoratedSurface r}

include hC hU hA hL in
/-- A cobordism followed by the creation of a pair is the creation followed by the cobordism. -/
private theorem isComposite_creation (Q : DecoratedCobordism S T)
    (E : DecoratedCobordism (empty r) U) {L}
    (h : IsComposite ((S.identityCylinder.disjointSum E).relabelIn
        (Relabelling.sumEmpty S (empty r)).symm) (Q.disjointSum U.identityCylinder) L) :
    IsComposite Q ((T.identityCylinder.disjointSum E).relabelIn
      (Relabelling.sumEmpty T (empty r)).symm) L := by
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  let σ := Relabelling.sumEmpty T (empty r)
  let τ := Relabelling.sumEmpty S (empty r)
  have h₁ : IsComposite (Q.disjointSum (empty r).identityCylinder)
      (T.identityCylinder.disjointSum E) (Q.disjointSum E) :=
    (isComposite_identityCylinder Q).disjointUnion (hL E) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
  have h₂ : IsComposite (S.identityCylinder.disjointSum E) (Q.disjointSum U.identityCylinder)
      (Q.disjointSum E) :=
    (hL Q).disjointUnion (isComposite_identityCylinder E) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
  have e : (Q.relabel σ.symm).IsDiffeomorphic
      ((Q.disjointSum (empty r).identityCylinder).relabelIn τ.symm) :=
    (((isDiffeomorphic_relabelIn_symm Q τ).trans
      ((isDiffeomorphic_relabel_sumEmpty Q (empty r).identityCylinder rfl).symm.relabelIn
        τ.symm)).relabel σ.symm).trans ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
          ((isDiffeomorphic_relabel_symm _ σ).symm.relabelIn τ.symm))
  exact ((h₁.relabelIn hC hU hA hL τ.symm).of_isDiffeomorphic e.symm (isDiffeomorphic_refl _)
    (hU _ _ _ _ (h₂.relabelIn hC hU hA hL τ.symm) h)).relabelIn_middle hC hU

include hC hU hA hL in
/-- Two cobordisms in the two right places of three, then one on the two left places. -/
theorem isComposite_bracket {A X O D E' : DecoratedSurface r}
    {F : DecoratedCobordism X O} {Q : DecoratedCobordism (A.disjointUnion O) U} {R}
    (h : IsComposite (A.identityCylinder.disjointSum F) Q R)
    (l : Relabelling E' (X.disjointUnion D)) :
    IsComposite (A.identityCylinder.disjointSum ((F.disjointSum D.identityCylinder).relabelIn l))
      ((Q.disjointSum D.identityCylinder).relabelIn (Relabelling.sumAssoc A O D).symm)
      ((R.disjointSum D.identityCylinder).relabelIn
        (((Relabelling.refl A).sum l).trans (Relabelling.sumAssoc A X D).symm)) := by
  let α := Relabelling.sumAssoc A O D
  let β := Relabelling.sumAssoc A X D
  have e : ((A.identityCylinder.disjointSum
      ((F.disjointSum D.identityCylinder).relabelIn l)).relabel α.symm).IsDiffeomorphic
      (((A.identityCylinder.disjointSum F).disjointSum D.identityCylinder).relabelIn
        (((Relabelling.refl A).sum l).trans β.symm)) :=
    ((((isDiffeomorphic_relabelIn_refl _).symm.disjointSum (isDiffeomorphic_refl _)).trans
      (isDiffeomorphic_disjointSum_relabelIn _ (Relabelling.refl A) _ l)).relabel α.symm).trans
      ((((((isDiffeomorphic_relabelIn_symm _ β).trans
        ((isDiffeomorphic_relabel_sumAssoc _ _ _).symm.relabelIn β.symm)).relabelIn _).trans
          (isDiffeomorphic_relabelIn_relabelIn _ _ _)).relabel α.symm).trans
            ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
              ((isDiffeomorphic_relabel_symm _ α).symm.relabelIn _)))
  exact (((h.disjointUnion (isComposite_identityCylinder D.identityCylinder)
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)).relabelIn hC hU hA hL _).of_isDiffeomorphic e.symm
      (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)).relabelIn_middle hC hU

end DecoratedCobordism

namespace IsStatePairing

include hC hU hA hL hP hZ hQ hPA hPuR hBu hcut hsnake in
/-- Some cobordism undoes pants up to a non-zero scalar. -/
theorem exists_undo_pants {k l n : ℤ}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} (hQ₁ : Q.IsPants k l) :
    ∃ (Q' : DecoratedCobordism (gradingSphere r n)
        ((gradingSphere r k).disjointUnion (gradingSphere r l))) (c : ℂ) (K : _), c ≠ 0 ∧
      IsComposite Q Q' K ∧ ActsAs P c K
        ((gradingSphere r k).disjointUnion (gradingSphere r l)).identityCylinder := by
  let A := gradingSphere r k
  let D := gradingSphere r l
  let D' := gradingSphere r (-l)
  let O := gradingSphere r 0
  let G := gradingSphere r n
  obtain ⟨Q₂, hQ₂⟩ := hQ n (-l) k (by rw [hQ₁.1]; ring)
  obtain ⟨Q₁', hQ₁'⟩ := hQ l (-l) 0 (add_neg_cancel l).symm
  obtain ⟨Q₂', hQ₂'⟩ := hQ k 0 k (add_zero k).symm
  obtain ⟨E, a, ha, hS⟩ := hsnake hQ₁'
  obtain ⟨N, c, hc, hN, hcut⟩ := hcut
  let Cr := fun X : DecoratedSurface r ↦ (X.identityCylinder.disjointSum E).relabelIn
    (Relabelling.sumEmpty X (empty r)).symm
  obtain ⟨Q', hQ'⟩ := hC (Cr G) ((Q₂.disjointSum D.identityCylinder).relabelIn
    (Relabelling.sumAssoc G D' D).symm)
  obtain ⟨K, hK⟩ := hC Q Q'
  refine ⟨Q', c * a, K, mul_ne_zero hc ha, hK, ?_⟩
  -- the creation first, then both pants
  obtain ⟨L₁, hL₁⟩ := hC (Cr (A.disjointUnion D))
    (Q.disjointSum (D'.disjointUnion D).identityCylinder)
  obtain ⟨R, hR⟩ := hC (Q.disjointSum D'.identityCylinder) Q₂
  have h₁ : IsComposite (Q.disjointSum (D'.disjointUnion D).identityCylinder)
      ((Q₂.disjointSum D.identityCylinder).relabelIn (Relabelling.sumAssoc G D' D).symm)
      ((R.disjointSum D.identityCylinder).relabelIn
        (Relabelling.sumAssoc (A.disjointUnion D) D' D).symm) := by
    exact (((hR.disjointUnion (isComposite_identityCylinder D.identityCylinder)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _)).relabelIn hC hU hA hL _).of_isDiffeomorphic
        (((((isDiffeomorphic_relabel_symm _ (Relabelling.sumAssoc G D' D)).trans
          (((isDiffeomorphic_relabel_sumAssoc _ _ _).trans
            (((isDiffeomorphic_refl Q).disjointSum
              (isDisjointUnion_identityCylinder D' D).isDiffeomorphic_disjointSum.symm).relabelIn
                _)).relabel (Relabelling.sumAssoc G D' D).symm)).trans
          (isDiffeomorphic_relabelIn_relabel _ _ _)).relabelIn _).trans
            (isDiffeomorphic_relabelIn_symm _ _).symm)
        (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)).relabelIn_middle hC hU
  obtain ⟨K₁, hK₁⟩ := hC (Cr (A.disjointUnion D)) ((R.disjointSum D.identityCylinder).relabelIn
        (Relabelling.sumAssoc (A.disjointUnion D) D' D).symm)
  have e₁ : K.IsDiffeomorphic K₁ := by
    obtain ⟨K', hK'⟩ := hC L₁ ((Q₂.disjointSum D.identityCylinder).relabelIn
      (Relabelling.sumAssoc G D' D).symm)
    exact (hA _ _ _ _ _ _ _ (isComposite_creation hC hU hA hL Q E hL₁) hK' hQ' hK).symm.trans
      (hA _ _ _ _ _ _ _ hL₁ hK' h₁ hK₁)
  -- the other bracketing
  obtain ⟨R', hR'⟩ := hC (A.identityCylinder.disjointSum Q₁') Q₂'
  have hA₁ : ActsAs P 1 R (R'.relabelIn (Relabelling.sumAssoc _ _ _)) := fun _ _ _ _ hX hX' ↦ by
    rw [one_smul]
    exact hPA hQ₁ hQ₂ hQ₁' hQ₂' hR hR' hX hX'
  let P' := D'.disjointUnion D
  let α := Relabelling.sumAssoc A D D'
  let αD := Relabelling.sumAssoc D D' D
  let αP := Relabelling.sumAssoc A D P'
  let αK := Relabelling.sumAssoc (A.disjointUnion D) D' D
  obtain ⟨K₂, hK₂⟩ := hC (Cr (A.disjointUnion D))
    (((R'.relabelIn α).disjointSum D.identityCylinder).relabelIn αK.symm)
  have e₂ : ActsAs P 1 K₁ K₂ := ActsAs.comp_left hC hU hA hP hZ (ActsAs.relabelIn hC hU hA hL hP hZ
    (ActsAs.beside_right hC hU hA hL hP hZ hA₁ D) αK.symm) hK₁ hK₂
  obtain ⟨Z, hZD⟩ := hC (Cr D) ((Q₁'.disjointSum D.identityCylinder).relabelIn αD.symm)
  obtain ⟨K₃, hK₃⟩ := hC (A.identityCylinder.disjointSum Z)
    ((Q₂'.disjointSum D.identityCylinder).relabelIn (Relabelling.sumAssoc A O D).symm)
  have e₃ : K₂.IsDiffeomorphic K₃ := by
    have eCr : (A.identityCylinder.disjointSum (Cr D)).IsDiffeomorphic
        ((Cr (A.disjointUnion D)).relabel αP) :=
      (((isDiffeomorphic_relabelIn_relabel _ _ _).trans
        (((((isDisjointUnion_identityCylinder A D).isDiffeomorphic_disjointSum.disjointSum
          (isDiffeomorphic_refl E)).relabel αP).trans
            (isDiffeomorphic_relabel_sumAssoc _ _ _)).relabelIn _)).trans
        ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
          ((isDiffeomorphic_relabelIn_congr _ (L' := (Relabelling.refl A).sum
            (Relabelling.sumEmpty D (empty r)).symm) (by rintro (x | x) <;> rfl)).trans
            ((isDiffeomorphic_disjointSum_relabelIn _ _ _ _).symm.trans
              ((isDiffeomorphic_relabelIn_refl _).disjointSum (isDiffeomorphic_refl _)))))).symm
    obtain ⟨K', hK'⟩ := hC (A.identityCylinder.disjointSum (Cr D))
      ((R'.disjointSum D.identityCylinder).relabelIn
        (((Relabelling.refl A).sum αD.symm).trans
          (Relabelling.sumAssoc A (D.disjointUnion D') D).symm))
    have eV : (((R'.relabelIn α).disjointSum D.identityCylinder).relabelIn αK.symm).relabelIn
        αP.symm |>.IsDiffeomorphic ((R'.disjointSum D.identityCylinder).relabelIn
          (((Relabelling.refl A).sum αD.symm).trans
            (Relabelling.sumAssoc A (D.disjointUnion D') D).symm)) :=
      ((((((isDiffeomorphic_refl _).disjointSum (isDiffeomorphic_relabelIn_refl _).symm).trans
        (isDiffeomorphic_disjointSum_relabelIn _ _ _ (Relabelling.refl D))).relabelIn _).trans
          (isDiffeomorphic_relabelIn_relabelIn _ _ _)).relabelIn _).trans
        ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
          (isDiffeomorphic_relabelIn_congr _ (by rintro (x | x | x | x) <;> rfl)))
    have h₄ : IsComposite (Cr (A.disjointUnion D))
        (((R'.relabelIn α).disjointSum D.identityCylinder).relabelIn αK.symm) K' := by
      have h := IsComposite.relabel_left αP.symm (hK'.of_isDiffeomorphic eCr eV.symm
        (isDiffeomorphic_refl _))
      exact h.of_isDiffeomorphic (isDiffeomorphic_relabel_symm _ αP).symm (isDiffeomorphic_refl _)
        (isDiffeomorphic_refl _)
    exact (hU _ _ _ _ hK₂ h₄).trans (hA _ _ _ _ _ _ _
      ((isComposite_identityCylinder A.identityCylinder).disjointUnion hZD
        (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
        (isDisjointUnion_disjointSum _ _)) hK₃
      (isComposite_bracket hC hU hA hL hR' αD.symm) hK').symm
  -- the cut and the snake
  let o := Relabelling.ofEmptyLeft (empty r) D
  obtain ⟨Z₁, hZ₁⟩ := hC Z (N.disjointSum D.identityCylinder)
  have e₄ : ActsAs P c Z Z₁ :=
    ActsAs.comp_left hC hU hA hP hZ (ActsAs.beside_right hC hU hA hL hP hZ hcut D)
      ((isComposite_identityCylinder Z).of_isDiffeomorphic (isDiffeomorphic_refl _)
        (isDisjointUnion_identityCylinder O D).isDiffeomorphic_disjointSum (isDiffeomorphic_refl _))
      hZ₁
  obtain ⟨R₀, hR₀⟩ := hC Q₁' Bd
  obtain ⟨S, hS₀⟩ := hC Z (Bd.disjointSum D.identityCylinder)
  let ID := D.identityCylinder
  have hBd : IsComposite (Q₁'.disjointSum ID) (Bd.disjointSum ID) (R₀.disjointSum ID) :=
    hR₀.disjointUnion (isComposite_identityCylinder _) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
  have hsn : ActsAs P a S (ID.relabel o) :=
    hS hR₀ (hZD.assoc hC hA hS₀ (hBd.relabelIn hC hU hA hL αD.symm))
  have hBN : IsComposite (Bd.disjointSum ID) (Bu.disjointSum ID) (N.disjointSum ID) :=
    hN.disjointUnion (isComposite_identityCylinder _) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
  obtain ⟨Z₂, hZ₂⟩ := hC S (Bu.disjointSum ID)
  have hW : IsComposite (ID.relabel o) (Bu.disjointSum ID) ((Bu.disjointSum ID).relabelIn o) :=
    IsComposite.relabel_left o (hL ((Bu.disjointSum ID).relabelIn o))
  have e₅ : ActsAs P (c * (1 * a)) Z ((Bu.disjointSum ID).relabelIn o) :=
    e₄.trans hC (((hA _ _ _ _ _ _ _ hS₀ hZ₂ hBN hZ₁).symm.actsAs hU hP hZ).trans hC
      (ActsAs.comp_right hC hU hA hP hZ hsn hZ₂ hW))
  -- the unit
  obtain ⟨R₃, hR₃⟩ := hC (A.identityCylinder.disjointSum Bu) Q₂'
  let σ := (Relabelling.sumEmpty A (empty r)).symm
  have hA₃ : ActsAs P 1 (R₃.relabelIn σ) A.identityCylinder := fun B W _ _ hX hX' ↦ by
    rw [one_smul, hPuR hBu hQ₂' hR₃ hX]
    exact hP.vector_eq hU hZ (isComposite_identityCylinder W) (hX'.of_isDiffeomorphic
      (isDiffeomorphic_refl _)
      (isDisjointUnion_identityCylinder B A).isDiffeomorphic_disjointSum.symm
      (isDiffeomorphic_refl _))
  have h₆ := isComposite_bracket hC hU hA hL hR₃ o
  have e₆ : ActsAs P (c * (1 * a)) K₃ _ :=
    ActsAs.comp_right hC hU hA hP hZ (ActsAs.beside_left hC hU hA hP hZ e₅ A) hK₃ h₆
  have e₇ : ((R₃.disjointSum ID).relabelIn (((Relabelling.refl A).sum o).trans
      (Relabelling.sumAssoc A (empty r) D).symm)).IsDiffeomorphic
        ((R₃.relabelIn σ).disjointSum ID) :=
    ((isDiffeomorphic_refl _).disjointSum (isDiffeomorphic_relabelIn_refl _).symm).trans
      ((isDiffeomorphic_disjointSum_relabelIn _ σ _ (Relabelling.refl D)).trans
        (isDiffeomorphic_relabelIn_congr _ (by rintro (x | x) <;> rfl))) |>.symm
  have e₈ : ActsAs P 1 ((R₃.relabelIn σ).disjointSum ID) (A.disjointUnion D).identityCylinder := by
    simpa only [one_mul] using (ActsAs.beside_right hC hU hA hL hP hZ hA₃ D).trans hC
      ((isDisjointUnion_identityCylinder A D).isDiffeomorphic_disjointSum.symm.actsAs hU hP hZ)
  simpa only [one_mul, mul_one] using (e₁.actsAs hU hP hZ).trans hC (e₂.trans hC
    ((e₃.actsAs hU hP hZ).trans hC (e₆.trans hC ((e₇.actsAs hU hP hZ).trans hC e₈))))

include hC hU hA hL hP hZ hQ hPA hPuR hBu hcut hsnake in
/-- Pants beside an identity merge injectively. -/
theorem injective_merge_of_snake {k l n : ℤ} {B : DecoratedSurface r}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} (hQ₁ : Q.IsPants k l) {f}
    (hf : IsStateSpaceMap P (B.identityCylinder.disjointSum Q) f) : Function.Injective f := by
  refine injective_merge hP hZ hU hA (fun {k' l' n' B' Q₀} hQ₀ ↦ ?_) hQ₁ hf
  obtain ⟨Q', c, K, hc, hK, h⟩ :=
    exists_undo_pants hC hU hA hL hP hZ hQ hPA hPuR hBu hcut hsnake hQ₀
  refine ⟨Q', c, hc, fun {W X Y} hX hY ↦ h ?_ ((isComposite_identityCylinder W).of_isDiffeomorphic
    (isDiffeomorphic_refl _) (isDisjointUnion_identityCylinder _ _).isDiffeomorphic_disjointSum
    (isDiffeomorphic_refl _))⟩
  exact hX.assoc hC hA hY ((isComposite_identityCylinder B'.identityCylinder).disjointUnion hK
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _))

end IsStatePairing

end Canon

end
