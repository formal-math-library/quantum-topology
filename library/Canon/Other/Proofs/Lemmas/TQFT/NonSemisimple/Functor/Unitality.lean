import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Exchange

/-!
# The unit of the product of states

The product of a state with the class of the ball with one arc is the state followed by a cobordism
of spheres beside an identity: the pants with the ball glued into one entrance. So `u₀` is a unit
for `Pᵗ` when that cobordism gives the class of the state.

Existence, uniqueness and associativity of composites, the left unit, existence and uniqueness of
the values, and the existence of pants, their uniqueness and their unit law after composition with
states are hypotheses here.

## Main results

* `Canon.IsStatePairing.pantsProduct_left_unitality`,
  `Canon.IsStatePairing.pantsProduct_right_unitality`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- The sum with the empty cylinder on the left, entered from one empty surface. -/
private theorem isDiffeomorphic_empty_disjointSum {A : DecoratedSurface r}
    (W : DecoratedCobordism (empty r) A) :
    (((empty r).identityCylinder.disjointSum W).relabelIn
        (Relabelling.ofEmptyLeft (empty r) (empty r))).IsDiffeomorphic
      (W.relabel (Relabelling.ofEmptyLeft (empty r) A)) := by
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  have h := isDisjointUnion_emptyLeft (A := empty r) (B := empty r) W
    (empty r).identityCylinder rfl
  exact (h.isDiffeomorphic_disjointSum.symm.relabelIn _).trans
    ((isDiffeomorphic_relabelIn_changeEmptyIn _ _).trans (isDiffeomorphic_changeEmptyIn _))

/-- The sum with the empty cylinder on the right, entered from one empty surface. -/
private theorem isDiffeomorphic_disjointSum_empty {A : DecoratedSurface r}
    (W : DecoratedCobordism (empty r) A) :
    ((W.disjointSum (empty r).identityCylinder).relabelIn
        (Relabelling.ofEmptyLeft (empty r) (empty r))).IsDiffeomorphic
      (W.relabel (Relabelling.sumEmpty A (empty r)).symm) := by
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  have h := isDisjointUnion_emptyRight (A := empty r) (B := empty r) W
    (empty r).identityCylinder rfl
  exact (h.isDiffeomorphic_disjointSum.symm.relabelIn _).trans
    ((isDiffeomorphic_relabelIn_changeEmptyIn _ _).trans (isDiffeomorphic_changeEmptyIn _))

variable {P : StatePairing r}
  (hPuL : ∀ {k l : ℤ} {B : DecoratedSurface r}
    {Bu : DecoratedCobordism (empty r) (gradingSphere r k)}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r l)} {R},
      Bu.IsUnitBall → Q.IsPants k l →
        IsComposite (Bu.disjointSum (gradingSphere r l).identityCylinder) Q R →
          ∀ {W X}, IsComposite W (B.identityCylinder.disjointSum
              (R.relabelIn (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l)))) X →
            universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) X =
              universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) W)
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
  {S : DecoratedSurface r}

include hPuL in
/-- The unit beside pants on the left, with target of equal degree, keeps classes. -/
private theorem lof_eq_of_unit_left {m k : ℤ} (hk : k = m)
    {Bu : DecoratedCobordism (empty r) (gradingSphere r (-0))} (hB : Bu.IsUnitBall)
    {Q : DecoratedCobordism ((gradingSphere r (-0)).disjointUnion (gradingSphere r (-m)))
      (gradingSphere r (-k))} (hQ : Q.IsPants (-0) (-m)) {R}
    (hR : IsComposite (Bu.disjointSum (gradingSphere r (-m)).identityCylinder) Q R) {W X}
    (hX : IsComposite W (S.identityCylinder.disjointSum
      (R.relabelIn (Relabelling.ofEmptyLeft (empty r) (gradingSphere r (-m))))) X) :
    DirectSum.lof ℂ ℤ (fun j ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-j)))) k
      (universalSpace.vector (P _) X) =
    DirectSum.lof ℂ ℤ (fun j ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-j)))) m
      (universalSpace.vector (P _) W) := by
  subst hk
  exact congrArg _ (hPuL hB hQ hR hX)

include hPuR in
/-- The unit beside pants on the right, with target of equal degree, keeps classes. -/
private theorem lof_eq_of_unit_right {m k : ℤ} (hk : k = m)
    {Bu : DecoratedCobordism (empty r) (gradingSphere r (-0))} (hB : Bu.IsUnitBall)
    {Q : DecoratedCobordism ((gradingSphere r (-m)).disjointUnion (gradingSphere r (-0)))
      (gradingSphere r (-k))} (hQ : Q.IsPants (-m) (-0)) {R}
    (hR : IsComposite ((gradingSphere r (-m)).identityCylinder.disjointSum Bu) Q R) {W X}
    (hX : IsComposite W (S.identityCylinder.disjointSum
      (R.relabelIn (Relabelling.sumEmpty (gradingSphere r (-m)) (empty r)).symm)) X) :
    DirectSum.lof ℂ ℤ (fun j ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-j)))) k
      (universalSpace.vector (P _) X) =
    DirectSum.lof ℂ ℤ (fun j ↦ decoratedStateSpace P (S.disjointUnion (gradingSphere r (-j)))) m
      (universalSpace.vector (P _) W) := by
  subst hk
  exact congrArg _ (hPuR hB hQ hR hX)

variable (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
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
  (hQu : ∀ {k l n : ℤ} {B : DecoratedSurface r} {I I' : DecoratedCobordism B B}
    {Q Q' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} {K K'},
      Q.IsPants k l → Q'.IsPants k l → I.IsIdentity → I'.IsIdentity →
        DecoratedCobordism.IsDisjointUnion I Q K → DecoratedCobordism.IsDisjointUnion I' Q' K' →
          ∀ {W X X'}, IsComposite W K X → IsComposite W K' X' →
            universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X =
              universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X')

include hPuL hC hU hA hL hP hZ hQ hQu in
/-- `u₀` is a left unit for `Pᵗ`. -/
theorem IsStatePairing.pantsProduct_left_unitality
    {M : DecoratedCobordism ((empty r).disjointUnion S) S}
    (hM : M.IsMappingCylinder (leftUnitor S) (isOrientationPreserving_leftUnitor S))
    {a} (ha : IsGradedStateSpaceMap P M a) {μ} (hμ : IsPantsProduct P (empty r) S μ)
    {u} (hu : IsUnitMap P u) :
    a ∘ₗ μ ∘ₗ u.rTensor _ = (TensorProduct.lid ℂ (gradedStateSpace P S)).toLinearMap := by
  refine TensorProduct.ext (LinearMap.ext_ring (DirectSum.linearMap_ext _ fun m ↦
    LinearMap.ext_on_range universalSpace.span_vector fun W ↦ ?_))
  show a (μ (u 1 ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W))) =
    (1 : ℂ) • DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W)
  obtain ⟨⟨_, B, _, hB, -, -⟩, hu⟩ := hu
  let L₀ := Relabelling.ofEmptyLeft (empty r) (gradingSphere r (-0))
  have hXu : IsUnitState (B.relabel L₀) := ⟨B, _, hB,
    (isIdentity_identityCylinder _).relabel L₀, isComposite_relabel_identityCylinder B L₀⟩
  rw [one_smul, hu _ hXu]
  obtain ⟨X, hX⟩ := exists_isProductState hC hQ (B.relabel L₀) W
  obtain ⟨Q, hQ₁⟩ := hQ (-0) (-m) (-(0 + m)) (by ring)
  obtain ⟨Y, hY⟩ := hC (((B.relabel L₀).disjointSum W).changeEmptyIn (B := empty r))
    ((((empty r).disjointUnion S).identityCylinder.disjointSum Q).relabelIn
      (Relabelling.sumFour (empty r) S (gradingSphere r (-0)) (gradingSphere r (-m))))
  rw [hμ.1 0 m _ W X hX, hP.vector_eq_union_exchange hC hU hA hL hZ hQu hQ₁ hX hY]
  obtain ⟨R, hR⟩ := hC (B.disjointSum (gradingSphere r (-m)).identityCylinder) Q
  let e := Relabelling.ofEmptyLeft (empty r) (empty r)
  let o := Relabelling.ofEmptyLeft (empty r) (gradingSphere r (-m))
  have h₁ := (hL (B.relabel L₀)).disjointUnion (isComposite_identityCylinder W)
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)
  have h₂ := ((isComposite_changeEmptyIn_of_isComposite hC hU hA
    ((isDiffeomorphic_relabelIn_changeEmptyIn _ e).symm.trans (isDiffeomorphic_empty_disjointSum W))
    h₁).of_isDiffeomorphic (isDiffeomorphic_refl _)
      ((isDiffeomorphic_empty_disjointSum B).symm.disjointSum (isDiffeomorphic_refl _))
      (isDiffeomorphic_refl _)).assoc hC hA hY
        (isComposite_exchange_left hC hU hA hL (Y := S) hR e)
  obtain ⟨J, K, f, hJ, hK, hf, hFf⟩ := ha (0 + m)
  let v := (Relabelling.ofEmptyLeft (empty r) S).symm
  let D := gradingSphere r (-(0 + m))
  have eK : K.IsDiffeomorphic
      ((((empty r).disjointUnion S).disjointUnion D).identityCylinder.relabel (v.sumRight D)) :=
    hK.isDiffeomorphic ((isDisjointUnion_identityCylinder _ _).relabel v (v.sumRight D)
      (fun _ ↦ rfl) fun _ ↦ rfl) (hM.isDiffeomorphic ((isIdentity_identityCylinder _).relabel v))
      (hJ.isDiffeomorphic (isIdentity_identityCylinder _))
  rw [hFf, (hf Y).2 (Y.relabel (v.sumRight D))
    ((isComposite_relabel_identityCylinder Y _).of_isDiffeomorphic (isDiffeomorphic_refl _)
      eK.symm (isDiffeomorphic_refl _))]
  have h₃ := (IsComposite.relabelIn_middle hC hU
    ((h₂.relabel (v.sumRight D)).of_isDiffeomorphic (isDiffeomorphic_refl _)
      ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
        ((((((isDisjointUnion_disjointSum _ R).relabel v (v.sumRight D) (fun _ ↦ rfl)
          fun _ ↦ rfl).isDiffeomorphic_disjointSum).trans
            (((isDiffeomorphic_relabel_identityCylinder hU hL v).disjointSum
              (isDiffeomorphic_relabelIn_symm R o)).trans
                (isDiffeomorphic_disjointSum_relabelIn _ v _ o.symm))).relabelIn _).trans
                  (isDiffeomorphic_relabelIn_relabelIn _ _ _)))
      (isDiffeomorphic_refl _))).of_isDiffeomorphic (isDiffeomorphic_refl _)
        ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
          ((isDiffeomorphic_relabelIn_congr _ (L' := Relabelling.refl _) ?_).trans
            (isDiffeomorphic_relabelIn_refl _))) (isDiffeomorphic_refl _)
  · exact lof_eq_of_unit_left hPuL (zero_add m) hB hQ₁ hR h₃
  · rintro (x | x) <;> rfl

include hPuR hC hU hA hL hP hZ hQ hQu in
/-- `u₀` is a right unit for `Pᵗ`. -/
theorem IsStatePairing.pantsProduct_right_unitality
    {M : DecoratedCobordism (S.disjointUnion (empty r)) S}
    (hM : M.IsMappingCylinder (rightUnitor S) (isOrientationPreserving_rightUnitor S))
    {b} (hb : IsGradedStateSpaceMap P M b) {μ} (hμ : IsPantsProduct P S (empty r) μ)
    {u} (hu : IsUnitMap P u) :
    b ∘ₗ μ ∘ₗ u.lTensor _ = (TensorProduct.rid ℂ (gradedStateSpace P S)).toLinearMap := by
  refine TensorProduct.ext (DirectSum.linearMap_ext _ fun m ↦
    LinearMap.ext_on_range universalSpace.span_vector fun W ↦ LinearMap.ext_ring ?_)
  show b (μ (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W) ⊗ₜ[ℂ] u 1)) =
    (1 : ℂ) • DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W)
  obtain ⟨⟨_, B, _, hB, -, -⟩, hu⟩ := hu
  let L₀ := Relabelling.ofEmptyLeft (empty r) (gradingSphere r (-0))
  have hXu : IsUnitState (B.relabel L₀) := ⟨B, _, hB,
    (isIdentity_identityCylinder _).relabel L₀, isComposite_relabel_identityCylinder B L₀⟩
  rw [one_smul, hu _ hXu]
  obtain ⟨X, hX⟩ := exists_isProductState hC hQ W (B.relabel L₀)
  obtain ⟨Q, hQ₁⟩ := hQ (-m) (-0) (-(m + 0)) (by ring)
  obtain ⟨Y, hY⟩ := hC ((W.disjointSum (B.relabel L₀)).changeEmptyIn (B := empty r))
    (((S.disjointUnion (empty r)).identityCylinder.disjointSum Q).relabelIn
      (Relabelling.sumFour S (empty r) (gradingSphere r (-m)) (gradingSphere r (-0))))
  rw [hμ.1 m 0 W _ X hX, hP.vector_eq_union_exchange hC hU hA hL hZ hQu hQ₁ hX hY]
  obtain ⟨R, hR⟩ := hC ((gradingSphere r (-m)).identityCylinder.disjointSum B) Q
  let e := Relabelling.ofEmptyLeft (empty r) (empty r)
  let o := (Relabelling.sumEmpty (gradingSphere r (-m)) (empty r)).symm
  have h₁ := (isComposite_identityCylinder W).disjointUnion (hL (B.relabel L₀))
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)
  have h₂ := ((isComposite_changeEmptyIn_of_isComposite hC hU hA
    ((isDiffeomorphic_relabelIn_changeEmptyIn _ e).symm.trans (isDiffeomorphic_disjointSum_empty W))
    h₁).of_isDiffeomorphic (isDiffeomorphic_refl _)
      ((isDiffeomorphic_refl _).disjointSum (isDiffeomorphic_empty_disjointSum B).symm)
      (isDiffeomorphic_refl _)).assoc hC hA hY
        (isComposite_exchange_right hC hU hA hL (X := S) hR e)
  obtain ⟨J, K, f, hJ, hK, hf, hFf⟩ := hb (m + 0)
  let v := Relabelling.sumEmpty S (empty r)
  let D := gradingSphere r (-(m + 0))
  have eK : K.IsDiffeomorphic
      (((S.disjointUnion (empty r)).disjointUnion D).identityCylinder.relabel (v.sumRight D)) :=
    hK.isDiffeomorphic ((isDisjointUnion_identityCylinder _ _).relabel v (v.sumRight D)
      (fun _ ↦ rfl) fun _ ↦ rfl) (hM.isDiffeomorphic ((isIdentity_identityCylinder _).relabel v))
      (hJ.isDiffeomorphic (isIdentity_identityCylinder _))
  rw [hFf, (hf Y).2 (Y.relabel (v.sumRight D))
    ((isComposite_relabel_identityCylinder Y _).of_isDiffeomorphic (isDiffeomorphic_refl _)
      eK.symm (isDiffeomorphic_refl _))]
  have h₃ := (IsComposite.relabelIn_middle hC hU
    ((h₂.relabel (v.sumRight D)).of_isDiffeomorphic (isDiffeomorphic_refl _)
      ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
        ((((((isDisjointUnion_disjointSum _ R).relabel v (v.sumRight D) (fun _ ↦ rfl)
          fun _ ↦ rfl).isDiffeomorphic_disjointSum).trans
            (((isDiffeomorphic_relabel_identityCylinder hU hL v).disjointSum
              (isDiffeomorphic_relabelIn_symm R o)).trans
                (isDiffeomorphic_disjointSum_relabelIn _ v _ o.symm))).relabelIn _).trans
                  (isDiffeomorphic_relabelIn_relabelIn _ _ _)))
      (isDiffeomorphic_refl _))).of_isDiffeomorphic (isDiffeomorphic_refl _)
        ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
          ((isDiffeomorphic_relabelIn_congr _ (L' := Relabelling.refl _) ?_).trans
            (isDiffeomorphic_relabelIn_refl _))) (isDiffeomorphic_refl _)
  · exact lof_eq_of_unit_right hPuR (add_zero m) hB hQ₁ hR h₃
  · rintro (x | x) <;> rfl

end Canon

end
