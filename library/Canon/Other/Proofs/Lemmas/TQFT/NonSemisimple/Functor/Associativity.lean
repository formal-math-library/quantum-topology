import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Exchange

/-!
# The product of states is associative

Both iterated products of three states are the disjoint sum of the three followed by an exchange
and by two pairs of pants one after the other beside an identity, in the two bracketings. So
`Pᵗ` commutes with the associators when these two cobordisms of spheres give one class after
composition with every state.

Existence, uniqueness and associativity of composites, the left unit, existence and uniqueness of
the values, and the existence of pants, their uniqueness and associativity after composition with
states are hypotheses here.

## Main result

* `Canon.IsStatePairing.pantsProduct_assoc`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- The two sums of three states entered from one empty surface differ by the associator. -/
private theorem isDiffeomorphic_changeEmptyIn_relabel_sumAssoc {A B C : DecoratedSurface r}
    (W : DecoratedCobordism (empty r) A) (W' : DecoratedCobordism (empty r) B)
    (W'' : DecoratedCobordism (empty r) C) :
    (((W.disjointSum W').changeEmptyIn (B := empty r)).disjointSum W'').changeEmptyIn
        (B := empty r) |>.relabel (Relabelling.sumAssoc A B C) |>.IsDiffeomorphic
      ((W.disjointSum ((W'.disjointSum W'').changeEmptyIn (B := empty r))).changeEmptyIn
        (B := empty r)) := by
  let e := Relabelling.ofEmptyLeft (empty r) (empty r)
  let o := Relabelling.refl (empty r)
  have hl : ((((W.disjointSum W').changeEmptyIn (B := empty r)).disjointSum W'').changeEmptyIn
      (B := empty r)).IsDiffeomorphic
        (((W.disjointSum W').disjointSum W'').relabelIn (e.trans (e.sum o))) :=
    (isDiffeomorphic_relabelIn_changeEmptyIn _ e).symm.trans
      (((((isDiffeomorphic_relabelIn_changeEmptyIn _ e).symm.disjointSum
        (isDiffeomorphic_relabelIn_refl W'').symm).trans
          (isDiffeomorphic_disjointSum_relabelIn _ e _ o)).relabelIn e).trans
            (isDiffeomorphic_relabelIn_relabelIn _ _ _))
  have hr : ((W.disjointSum ((W'.disjointSum W'').changeEmptyIn (B := empty r))).changeEmptyIn
      (B := empty r)).IsDiffeomorphic
        ((W.disjointSum (W'.disjointSum W'')).relabelIn (e.trans (o.sum e))) :=
    (isDiffeomorphic_relabelIn_changeEmptyIn _ e).symm.trans
      (((((isDiffeomorphic_relabelIn_refl W).symm.disjointSum
        (isDiffeomorphic_relabelIn_changeEmptyIn _ e).symm).trans
          (isDiffeomorphic_disjointSum_relabelIn _ o _ e)).relabelIn e).trans
            (isDiffeomorphic_relabelIn_relabelIn _ _ _))
  exact ((hl.relabel _).trans ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
    (((isDiffeomorphic_relabel_sumAssoc W W' W'').relabelIn _).trans
      ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
        (isDiffeomorphic_relabelIn_congr _ isEmptyElim))))).trans hr.symm

variable (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
    IsComposite S.identityCylinder M M)
  {P : StatePairing r} (hP : IsStatePairing P)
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
  {S T U : DecoratedSurface r}

include hPA in
/-- The two pairs of pants one after the other, with targets of equal degree, give one class after
composition with a state. -/
private theorem lof_eq_of_exchanges {m n p k k' : ℤ} (hk : k = k')
    {Q₁ : DecoratedCobordism ((gradingSphere r (-m)).disjointUnion (gradingSphere r (-n)))
      (gradingSphere r (-(m + n)))} (hQ₁ : Q₁.IsPants (-m) (-n))
    {Q₂ : DecoratedCobordism ((gradingSphere r (-(m + n))).disjointUnion (gradingSphere r (-p)))
      (gradingSphere r (-k))} (hQ₂ : Q₂.IsPants (-(m + n)) (-p))
    {Q₁' : DecoratedCobordism ((gradingSphere r (-n)).disjointUnion (gradingSphere r (-p)))
      (gradingSphere r (-(n + p)))} (hQ₁' : Q₁'.IsPants (-n) (-p))
    {Q₂' : DecoratedCobordism ((gradingSphere r (-m)).disjointUnion (gradingSphere r (-(n + p))))
      (gradingSphere r (-k'))} (hQ₂' : Q₂'.IsPants (-m) (-(n + p))) {R R'}
    (hR : IsComposite (Q₁.disjointSum (gradingSphere r (-p)).identityCylinder) Q₂ R)
    (hR' : IsComposite ((gradingSphere r (-m)).identityCylinder.disjointSum Q₁') Q₂' R')
    {E : DecoratedSurface r}
    (L : Relabelling E ((S.disjointUnion (T.disjointUnion U)).disjointUnion
      (((gradingSphere r (-m)).disjointUnion (gradingSphere r (-n))).disjointUnion
        (gradingSphere r (-p)))))
    (L' : Relabelling E ((S.disjointUnion (T.disjointUnion U)).disjointUnion
      ((gradingSphere r (-m)).disjointUnion
        ((gradingSphere r (-n)).disjointUnion (gradingSphere r (-p))))))
    (hLL : ∀ x, (L.trans ((Relabelling.refl _).sum (Relabelling.sumAssoc _ _ _))).toDiffeomorph x =
      L'.toDiffeomorph x) {W X X'}
    (hX : IsComposite W
      (((S.disjointUnion (T.disjointUnion U)).identityCylinder.disjointSum R).relabelIn L) X)
    (hX' : IsComposite W
      (((S.disjointUnion (T.disjointUnion U)).identityCylinder.disjointSum R').relabelIn L') X') :
    DirectSum.lof ℂ ℤ (fun j ↦ decoratedStateSpace P
        ((S.disjointUnion (T.disjointUnion U)).disjointUnion (gradingSphere r (-j)))) k
      (universalSpace.vector (P _) X) =
    DirectSum.lof ℂ ℤ (fun j ↦ decoratedStateSpace P
        ((S.disjointUnion (T.disjointUnion U)).disjointUnion (gradingSphere r (-j)))) k'
      (universalSpace.vector (P _) X') := by
  subst hk
  refine congrArg _ (hPA hQ₁ hQ₂ hQ₁' hQ₂' hR hR' (hX.relabel_left L) ?_)
  refine IsComposite.relabel_left L (hX'.of_isDiffeomorphic (isDiffeomorphic_refl W) ?_
    (isDiffeomorphic_refl X'))
  refine (((isDiffeomorphic_relabelIn_refl _).symm.disjointSum (isDiffeomorphic_refl _)).trans
    (isDiffeomorphic_disjointSum_relabelIn _ (Relabelling.refl _) R'
      (Relabelling.sumAssoc _ _ _))).relabelIn L |>.trans
        ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
          (isDiffeomorphic_relabelIn_congr _ hLL)) |>.symm

include hC hU hA hL hP hZ hQ hQu hPA in
/-- The products of three states in the two bracketings have one class after the associator. -/
theorem IsStatePairing.pantsProduct_assoc {M : DecoratedCobordism
      ((S.disjointUnion T).disjointUnion U) (S.disjointUnion (T.disjointUnion U))}
    (hM : M.IsMappingCylinder (Diffeomorph.sumAssoc (𝓡 2) _ ∞ _ _)
      (isOrientationPreserving_sumAssoc _ _ _ (by simp)))
    {a} (ha : IsGradedStateSpaceMap P M a) {μ₁ μ₂ μ₁' μ₂'}
    (hμ₁ : IsPantsProduct P S T μ₁) (hμ₂ : IsPantsProduct P (S.disjointUnion T) U μ₂)
    (hμ₁' : IsPantsProduct P T U μ₁') (hμ₂' : IsPantsProduct P S (T.disjointUnion U) μ₂') :
    a ∘ₗ μ₂ ∘ₗ μ₁.rTensor _ =
      μ₂' ∘ₗ μ₁'.lTensor _ ∘ₗ (TensorProduct.assoc ℂ _ _ _).toLinearMap := by
  refine TensorProduct.ext (TensorProduct.ext (DirectSum.linearMap_ext _ fun m ↦
    LinearMap.ext_on_range universalSpace.span_vector fun W ↦ DirectSum.linearMap_ext _ fun n ↦
      LinearMap.ext_on_range universalSpace.span_vector fun W' ↦ DirectSum.linearMap_ext _ fun p ↦
        LinearMap.ext_on_range universalSpace.span_vector fun W'' ↦ ?_))
  show a (μ₂ (μ₁ (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W) ⊗ₜ[ℂ]
      DirectSum.lof ℂ ℤ _ n (universalSpace.vector _ W')) ⊗ₜ[ℂ]
        DirectSum.lof ℂ ℤ _ p (universalSpace.vector _ W''))) =
    μ₂' (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W) ⊗ₜ[ℂ]
      μ₁' (DirectSum.lof ℂ ℤ _ n (universalSpace.vector _ W') ⊗ₜ[ℂ]
        DirectSum.lof ℂ ℤ _ p (universalSpace.vector _ W'')))
  -- the first bracketing
  obtain ⟨X₁, hX₁⟩ := exists_isProductState hC hQ W W'
  obtain ⟨Q₁, hQ₁⟩ := hQ (-m) (-n) (-(m + n)) (by ring)
  obtain ⟨Y₁, hY₁⟩ := hC ((W.disjointSum W').changeEmptyIn (B := empty r))
    (((S.disjointUnion T).identityCylinder.disjointSum Q₁).relabelIn
      (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n))))
  rw [hμ₁.1 m n W W' X₁ hX₁, hP.vector_eq_union_exchange hC hU hA hL hZ hQu hQ₁ hX₁ hY₁]
  obtain ⟨X₂, hX₂⟩ := exists_isProductState hC hQ Y₁ W''
  obtain ⟨Q₂, hQ₂⟩ := hQ (-(m + n)) (-p) (-(m + n + p)) (by ring)
  obtain ⟨Y₂, hY₂⟩ := hC ((Y₁.disjointSum W'').changeEmptyIn (B := empty r))
    ((((S.disjointUnion T).disjointUnion U).identityCylinder.disjointSum Q₂).relabelIn
      (Relabelling.sumFour (S.disjointUnion T) U (gradingSphere r (-(m + n)))
        (gradingSphere r (-p))))
  rw [hμ₂.1 (m + n) p Y₁ W'' X₂ hX₂, hP.vector_eq_union_exchange hC hU hA hL hZ hQu hQ₂ hX₂ hY₂]
  obtain ⟨R, hR⟩ := hC (Q₁.disjointSum (gradingSphere r (-p)).identityCylinder) Q₂
  have h₂ := (isComposite_changeEmptyIn_of_isComposite hC hU hA (isDiffeomorphic_refl _)
    (hY₁.disjointUnion (isComposite_identityCylinder W'') (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _))).assoc hC hA hY₂
        (isComposite_exchange_left hC hU hA hL (Y := U) hR
          (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n))))
  obtain ⟨J, K, f, hJ, hK, hf, hFf⟩ := ha (m + n + p)
  let α := Relabelling.sumAssoc S T U
  let D := gradingSphere r (-(m + n + p))
  have eK : K.IsDiffeomorphic
      ((((S.disjointUnion T).disjointUnion U).disjointUnion D).identityCylinder.relabel
        (α.sumRight D)) :=
    hK.isDiffeomorphic ((isDisjointUnion_identityCylinder _ _).relabel α (α.sumRight D)
      (fun _ ↦ rfl) fun _ ↦ rfl) (hM.isDiffeomorphic ((isIdentity_identityCylinder _).relabel α))
      (hJ.isDiffeomorphic (isIdentity_identityCylinder _))
  rw [hFf, (hf Y₂).2 (Y₂.relabel (α.sumRight D))
    ((isComposite_relabel_identityCylinder Y₂ _).of_isDiffeomorphic (isDiffeomorphic_refl _)
      eK.symm (isDiffeomorphic_refl _))]
  have h₃ := (h₂.relabel (α.sumRight D)).of_isDiffeomorphic (isDiffeomorphic_refl _)
    ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
      ((((((isDisjointUnion_disjointSum _ R).relabel α (α.sumRight D) (fun _ ↦ rfl)
        fun _ ↦ rfl).isDiffeomorphic_disjointSum).trans
          (((isDiffeomorphic_relabel_identityCylinder hU hL α).disjointSum
            (isDiffeomorphic_relabelIn_refl R).symm).trans
              (isDiffeomorphic_disjointSum_relabelIn _ α R
                (Relabelling.refl _)))).relabelIn _).trans
                (isDiffeomorphic_relabelIn_relabelIn _ _ _))) (isDiffeomorphic_refl _)
  -- the second bracketing
  obtain ⟨X₁', hX₁'⟩ := exists_isProductState hC hQ W' W''
  obtain ⟨Q₁', hQ₁'⟩ := hQ (-n) (-p) (-(n + p)) (by ring)
  obtain ⟨Y₁', hY₁'⟩ := hC ((W'.disjointSum W'').changeEmptyIn (B := empty r))
    (((T.disjointUnion U).identityCylinder.disjointSum Q₁').relabelIn
      (Relabelling.sumFour T U (gradingSphere r (-n)) (gradingSphere r (-p))))
  rw [hμ₁'.1 n p W' W'' X₁' hX₁', hP.vector_eq_union_exchange hC hU hA hL hZ hQu hQ₁' hX₁' hY₁']
  obtain ⟨X₂', hX₂'⟩ := exists_isProductState hC hQ W Y₁'
  obtain ⟨Q₂', hQ₂'⟩ := hQ (-m) (-(n + p)) (-(m + (n + p))) (by ring)
  obtain ⟨Y₂', hY₂'⟩ := hC ((W.disjointSum Y₁').changeEmptyIn (B := empty r))
    (((S.disjointUnion (T.disjointUnion U)).identityCylinder.disjointSum Q₂').relabelIn
      (Relabelling.sumFour S (T.disjointUnion U) (gradingSphere r (-m))
        (gradingSphere r (-(n + p)))))
  rw [hμ₂'.1 m (n + p) W Y₁' X₂' hX₂',
    hP.vector_eq_union_exchange hC hU hA hL hZ hQu hQ₂' hX₂' hY₂']
  obtain ⟨R', hR'⟩ := hC ((gradingSphere r (-m)).identityCylinder.disjointSum Q₁') Q₂'
  have h₂' := (isComposite_changeEmptyIn_of_isComposite hC hU hA (isDiffeomorphic_refl _)
    ((isComposite_identityCylinder W).disjointUnion hY₁' (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _))).assoc hC hA hY₂'
        (isComposite_exchange_right hC hU hA hL (X := S) hR'
          (Relabelling.sumFour T U (gradingSphere r (-n)) (gradingSphere r (-p))))
  have h₃' := (IsComposite.relabelIn_middle hC hU (h₂'.of_isDiffeomorphic
    (isDiffeomorphic_changeEmptyIn_relabel_sumAssoc W W' W'').symm (isDiffeomorphic_refl _)
      (isDiffeomorphic_refl _))).of_isDiffeomorphic (isDiffeomorphic_refl _)
        (isDiffeomorphic_relabelIn_relabelIn _ _ _) (isDiffeomorphic_refl _)
  refine lof_eq_of_exchanges hPA (add_assoc m n p) hQ₁ hQ₂ hQ₁' hQ₂' hR hR' _ _ ?_ h₃ h₃'
  rintro (((x | x) | (x | x)) | (x | x)) <;> rfl

end Canon

end
