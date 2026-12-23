import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.MergeUndo
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallUnique

/-!
# The left unit of pants from the right one

Let `λ` be pants with the unit ball glued into the left small sphere. By associativity and the
right unit law, pants after `1 ⊔ λ` are pants, so `λ` is idempotent. If the snake of opposite
spheres is an identity, some cobordism undoes pants, and pants with the spheres exchanged undo the
ball on the left by the right unit law. So `λ` is undone up to a non-zero scalar, and it is the
identity.

Existence, uniqueness and associativity of composites, the left unit, existence and uniqueness of
the values, existence and associativity of pants, their right unit law, the cut along `Ŝ₀` and the
snake are hypotheses here.

## Main results

* `Canon.IsStatePairing.actsAs_unit_left`, `Canon.IsStatePairing.vector_eq_unit_left`.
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

variable {S T U : DecoratedSurface r}

include hC hU hA hL in
/-- A cobordism followed by a creation on its left is the creation followed by the cobordism. -/
private theorem isComposite_creation_left (Q : DecoratedCobordism S T)
    (E : DecoratedCobordism (empty r) U) {L}
    (h : IsComposite ((E.disjointSum S.identityCylinder).relabelIn
        (Relabelling.ofEmptyLeft (empty r) S)) (U.identityCylinder.disjointSum Q) L) :
    IsComposite Q ((E.disjointSum T.identityCylinder).relabelIn
      (Relabelling.ofEmptyLeft (empty r) T)) L := by
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  let Z := (empty r).identityCylinder
  let oS := Relabelling.ofEmptyLeft (empty r) S
  let σS := Relabelling.sumEmpty S (empty r)
  let eT := (Relabelling.sumComm (empty r) T).trans (Relabelling.sumEmpty T (empty r))
  let cS := Relabelling.sumComm (empty r) S
  have e₀ : ((Z.disjointSum Q).relabel eT).IsDiffeomorphic (Q.relabelIn (cS.trans σS)) :=
    (isDiffeomorphic_relabel_relabel _ _ _).symm.trans
      (((isDiffeomorphic_relabel_sumComm Z Q).relabel _).trans
        ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
          (((isDiffeomorphic_relabel_sumEmpty Q Z rfl).relabelIn cS).trans
            (isDiffeomorphic_relabelIn_relabelIn _ _ _))))
  have e : (Q.relabel eT.symm).IsDiffeomorphic ((Z.disjointSum Q).relabelIn oS) :=
    (((isDiffeomorphic_relabelIn_refl _).symm.trans
      ((isDiffeomorphic_relabelIn_congr _ (L := Relabelling.refl S)
        (L' := oS.trans (cS.trans σS)) fun _ ↦ rfl).trans
          (isDiffeomorphic_relabelIn_relabelIn _ _ _).symm)).relabel eT.symm).trans
      ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
        (((e₀.symm.relabel eT.symm).trans
          (isDiffeomorphic_relabel_symm _ eT).symm).relabelIn oS))
  have h₁ : IsComposite (Z.disjointSum Q) (E.disjointSum T.identityCylinder) (E.disjointSum Q) :=
    (hL E).disjointUnion (isComposite_identityCylinder Q) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
  have h₂ : IsComposite (E.disjointSum S.identityCylinder) (U.identityCylinder.disjointSum Q)
      (E.disjointSum Q) :=
    (isComposite_identityCylinder E).disjointUnion (hL Q) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
  exact (((h₁.relabelIn hC hU hA hL oS).of_isDiffeomorphic e.symm (isDiffeomorphic_refl _)
    (hU _ _ _ _ (h₂.relabelIn hC hU hA hL oS) h)).relabelIn_middle hC hU).of_isDiffeomorphic
      (isDiffeomorphic_refl _) (isDiffeomorphic_relabelIn_congr _ fun _ ↦ rfl)
      (isDiffeomorphic_refl _)

end DecoratedCobordism

namespace IsStatePairing

include hC hU hA hL hP hZ hQ hPA hPuR hBu in
/-- Pants with the ball on their left, taken twice, act as taken once. -/
private theorem actsAs_unit_left_twice {l : ℤ}
    {Q₂ : DecoratedCobordism ((gradingSphere r 0).disjointUnion (gradingSphere r l))
      (gradingSphere r l)} (hQ₂ : Q₂.IsPants 0 l) {R₆}
    (hR₆ : IsComposite (Bu.disjointSum (gradingSphere r l).identityCylinder) Q₂ R₆) {Y}
    (hY : IsComposite (R₆.relabelIn (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l)))
      (R₆.relabelIn (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l))) Y) :
    ActsAs P 1 Y (R₆.relabelIn (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l))) := by
  let D := gradingSphere r l
  let O := gradingSphere r 0
  let ID := D.identityCylinder
  let o := Relabelling.ofEmptyLeft (empty r) D
  let Λ := R₆.relabelIn o
  let U₀ := (Bu.disjointSum ID).relabelIn o
  let α := Relabelling.sumAssoc O O D
  have hΛ : IsComposite U₀ Q₂ Λ := hR₆.relabelIn hC hU hA hL o
  obtain ⟨Q₁, hQ₁⟩ := hQ 0 0 0 (add_zero 0).symm
  obtain ⟨R, hR⟩ := hC (Q₁.disjointSum ID) Q₂
  obtain ⟨R', hR'⟩ := hC (O.identityCylinder.disjointSum Q₂) Q₂
  obtain ⟨R₃, hR₃⟩ := hC (O.identityCylinder.disjointSum Bu) Q₁
  have hA₁ : ActsAs P 1 R (R'.relabelIn α) := fun _ _ _ _ hW hW' ↦ by
    rw [one_smul]
    exact hPA hQ₁ hQ₂ hQ₂ hQ₂ hR hR' hW hW'
  have h₀ : ActsAs P (1 * 1) (R.relabelIn α.symm) R' :=
    (ActsAs.relabelIn hC hU hA hL hP hZ hA₁ α.symm).trans hC
      (((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
        ((isDiffeomorphic_relabelIn_congr _ (L' := Relabelling.refl _)
          fun x ↦ α.toDiffeomorph.apply_symm_apply x).trans
            (isDiffeomorphic_relabelIn_refl _))).actsAs hU hP hZ)
  -- the ball in the middle merges into the left sphere
  let σ := (Relabelling.sumEmpty O (empty r)).symm
  have hA₃ : ActsAs P 1 (R₃.relabelIn σ) O.identityCylinder := fun B W _ _ hX hX' ↦ by
    rw [one_smul, hPuR hBu hQ₁ hR₃ hX]
    exact hP.vector_eq hU hZ (isComposite_identityCylinder W) (hX'.of_isDiffeomorphic
      (isDiffeomorphic_refl _)
      (isDisjointUnion_identityCylinder B O).isDiffeomorphic_disjointSum.symm
      (isDiffeomorphic_refl _))
  let L := ((Relabelling.refl O).sum o).trans (Relabelling.sumAssoc O (empty r) D).symm
  let T := (R₃.disjointSum ID).relabelIn L
  have eT : T.IsDiffeomorphic ((R₃.relabelIn σ).disjointSum ID) :=
    ((isDiffeomorphic_refl _).disjointSum (isDiffeomorphic_relabelIn_refl _).symm).trans
      ((isDiffeomorphic_disjointSum_relabelIn _ σ _ (Relabelling.refl D)).trans
        (isDiffeomorphic_relabelIn_congr _ (by rintro (x | x) <;> rfl))) |>.symm
  have e₁ : ActsAs P (1 * (1 * 1)) T (O.disjointUnion D).identityCylinder :=
    (eT.actsAs hU hP hZ).trans hC ((ActsAs.beside_right hC hU hA hL hP hZ hA₃ D).trans hC
      ((isDisjointUnion_identityCylinder O D).isDiffeomorphic_disjointSum.symm.actsAs hU hP hZ))
  have hb : IsComposite (O.identityCylinder.disjointSum U₀)
      ((Q₁.disjointSum ID).relabelIn α.symm) T :=
    isComposite_bracket hC hU hA hL hR₃ o
  obtain ⟨K, hK⟩ := hC (O.identityCylinder.disjointSum U₀) (R.relabelIn α.symm)
  obtain ⟨K₂, hK₂⟩ := hC T Q₂
  have eK : K.IsDiffeomorphic K₂ :=
    (hA _ _ _ _ _ _ _ hb hK₂ (hR.relabelIn hC hU hA hL α.symm) hK).symm
  have e₂ : ActsAs P (1 * (1 * (1 * 1))) K Q₂ :=
    (eK.actsAs hU hP hZ).trans hC (ActsAs.comp_right hC hU hA hP hZ e₁ hK₂ (hL Q₂))
  obtain ⟨K', hK'⟩ := hC (O.identityCylinder.disjointSum U₀) R'
  have e₃ : ActsAs P ((1 * 1)⁻¹ * (1 * (1 * (1 * 1)))) K' Q₂ :=
    ((ActsAs.comp_left hC hU hA hP hZ h₀ hK hK').symm (by norm_num)).trans hC e₂
  -- pants after the identity beside `λ`, entered through the ball on the left
  have hK'' : IsComposite (O.identityCylinder.disjointSum Λ) Q₂ K' := by
    have h := (isComposite_identityCylinder O.identityCylinder).disjointUnion hΛ
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _)
    obtain ⟨K₁, hK₁⟩ := hC (O.identityCylinder.disjointSum Λ) Q₂
    exact hK₁.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
      (hA _ _ _ _ _ _ _ h hK₁ hR' hK')
  obtain ⟨V, hV⟩ := hC U₀ (O.identityCylinder.disjointSum Λ)
  obtain ⟨Y', hY'⟩ := hC V Q₂
  have eY : Y'.IsDiffeomorphic Y :=
    hU _ _ _ _ ((isComposite_creation_left hC hU hA hL Λ Bu hV).assoc hC hA hY' hΛ) hY
  have h₁ : IsComposite U₀ K' Y :=
    (hV.assoc hC hA (hY'.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _) eY)
      hK'')
  simpa using ActsAs.comp_left hC hU hA hP hZ e₃ h₁ hΛ

include hC hU hA hL hP hZ hQ hPA hPuR hBu hcut hsnake in
/-- Pants with the ball on their left act as the identity. -/
theorem actsAs_unit_left {l : ℤ}
    {Q₂ : DecoratedCobordism ((gradingSphere r 0).disjointUnion (gradingSphere r l))
      (gradingSphere r l)} (hQ₂ : Q₂.IsPants 0 l) {R₆}
    (hR₆ : IsComposite (Bu.disjointSum (gradingSphere r l).identityCylinder) Q₂ R₆) :
    ActsAs P 1 (R₆.relabelIn (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l)))
      (gradingSphere r l).identityCylinder := by
  let D := gradingSphere r l
  let O := gradingSphere r 0
  let ID := D.identityCylinder
  let o := Relabelling.ofEmptyLeft (empty r) D
  let σ := (Relabelling.sumEmpty D (empty r)).symm
  let Λ := R₆.relabelIn o
  let U₀ := (Bu.disjointSum ID).relabelIn o
  have hΛ : IsComposite U₀ Q₂ Λ := hR₆.relabelIn hC hU hA hL o
  obtain ⟨Q', c, K, hc, hK, hundo⟩ :=
    exists_undo_pants hC hU hA hL hP hZ hQ hPA hPuR hBu hcut hsnake hQ₂
  -- pants with the spheres exchanged undo the ball on the left
  obtain ⟨Q₃, hQ₃⟩ := hQ l 0 l (add_zero l).symm
  obtain ⟨R₃, hR₃⟩ := hC (ID.disjointSum Bu) Q₃
  have hA₃ : ActsAs P 1 (R₃.relabelIn σ) ID := fun B W _ _ hX hX' ↦ by
    rw [one_smul, hPuR hBu hQ₃ hR₃ hX]
    exact hP.vector_eq hU hZ (isComposite_identityCylinder W) (hX'.of_isDiffeomorphic
      (isDiffeomorphic_refl _)
      (isDisjointUnion_identityCylinder B D).isDiffeomorphic_disjointSum.symm
      (isDiffeomorphic_refl _))
  have e : (U₀.relabel (Relabelling.sumComm O D)).IsDiffeomorphic
      ((ID.disjointSum Bu).relabelIn σ) :=
    (isDiffeomorphic_relabelIn_relabel _ _ _).trans
      (((isDiffeomorphic_relabel_sumComm Bu ID).relabelIn o).trans
        ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
          (isDiffeomorphic_relabelIn_congr _ fun _ ↦ rfl)))
  have hJ : IsComposite U₀ (Q₃.relabelIn (Relabelling.sumComm O D)) (R₃.relabelIn σ) :=
    ((hR₃.relabelIn hC hU hA hL σ).of_isDiffeomorphic e.symm (isDiffeomorphic_refl _)
      (isDiffeomorphic_refl _)).relabelIn_middle hC hU
  -- so the pants with the ball are undone up to the scalar
  obtain ⟨L₂, hL₂⟩ := hC Λ Q'
  have e₂ : ActsAs P c L₂ U₀ :=
    ActsAs.comp_left hC hU hA hP hZ hundo (hΛ.assoc hC hA hL₂ hK) (isComposite_identityCylinder U₀)
  obtain ⟨G, hG⟩ := hC Q' (Q₃.relabelIn (Relabelling.sumComm O D))
  obtain ⟨L, hL₃⟩ := hC L₂ (Q₃.relabelIn (Relabelling.sumComm O D))
  have e₁ : ActsAs P c L ID := by
    simpa using (ActsAs.comp_right hC hU hA hP hZ e₂ hL₃ hJ).trans hC hA₃
  -- idempotent and undone, they act as the identity
  have hΛG : IsComposite Λ G L := hL₂.assoc hC hA hL₃ hG
  obtain ⟨Y, hY⟩ := hC Λ Λ
  obtain ⟨L', hL'⟩ := hC Y G
  have e₃ : ActsAs P 1 L' L := ActsAs.comp_right hC hU hA hP hZ
    (actsAs_unit_left_twice hC hU hA hL hP hZ hQ hPA hPuR hBu hQ₂ hR₆ hY) hL' hΛG
  have e₄ : ActsAs P c L' Λ := ActsAs.comp_left hC hU hA hP hZ e₁ (hY.assoc hC hA hL' hΛG)
    (isComposite_identityCylinder Λ)
  simpa [inv_mul_cancel₀ hc] using (e₄.symm hc).trans hC (e₃.trans hC e₁)

include hC hU hA hL hP hZ hQ hPA hPuR hBu hcut hsnake in
/-- Composites with pants with a ball on their left have the vectors of the states. -/
theorem vector_eq_unit_left {k l : ℤ} {B : DecoratedSurface r}
    {Bk : DecoratedCobordism (empty r) (gradingSphere r k)}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r l)} {R}
    (hBk : Bk.IsUnitBall) (hQ₂ : Q.IsPants k l)
    (hR : IsComposite (Bk.disjointSum (gradingSphere r l).identityCylinder) Q R) {W X}
    (hX : IsComposite W (B.identityCylinder.disjointSum
      (R.relabelIn (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l)))) X) :
    universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) X =
      universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) W := by
  obtain rfl : k = 0 := hBk.1
  have hR₆ := hR.of_isDiffeomorphic ((hBk.isDiffeomorphic hBu).disjointSum
    (isDiffeomorphic_refl _)) (isDiffeomorphic_refl _) (isDiffeomorphic_refl R)
  refine (actsAs_unit_left hC hU hA hL hP hZ hQ hPA hPuR hBu hcut hsnake hQ₂ hR₆ hX
    ((isComposite_identityCylinder W).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDisjointUnion_identityCylinder _ _).isDiffeomorphic_disjointSum
      (isDiffeomorphic_refl _))).trans (one_smul ℂ _)

end IsStatePairing

end Canon

end
