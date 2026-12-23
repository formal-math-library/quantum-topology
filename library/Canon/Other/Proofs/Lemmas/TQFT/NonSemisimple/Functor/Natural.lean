import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CylinderSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Products
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionFour

/-!
# The product of states is natural

The maps induced by cobordisms commute with `Pᵗ`: the exchange of the middle parts commutes with
cobordisms side by side, and the pants with a cobordism beside them.

Existence, uniqueness and associativity of composites, the left unit, existence and uniqueness of
the values, and existence of pants and their uniqueness after composition with states are
hypotheses here.

## Main result

* `Canon.IsStatePairing.pantsProduct_natural`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
    IsComposite S.identityCylinder M M)
  {S S' T T' : DecoratedSurface r}

include hC hU hA hL in
/-- The union followed by an exchange and pants is the exchange and pants followed by the union
of all. -/
theorem isComposite_union_exchange {A B A' B' C : DecoratedSurface r}
    {M : DecoratedCobordism S S'} {N : DecoratedCobordism T T'} {K}
    (hK : DecoratedCobordism.IsDisjointUnion M N K) {I : DecoratedCobordism A A'}
    {J : DecoratedCobordism B B'} {IJ} (hIJ : DecoratedCobordism.IsDisjointUnion I J IJ)
    {Q : DecoratedCobordism (A'.disjointUnion B') C}
    {Q' : DecoratedCobordism (A.disjointUnion B) C} (hQ : IsComposite IJ Q Q')
    {KM} (hKM : DecoratedCobordism.IsDisjointUnion M I KM) {KN}
    (hKN : DecoratedCobordism.IsDisjointUnion N J KN) {U₂}
    (hU₂ : DecoratedCobordism.IsDisjointUnion KM KN U₂) {K₀'}
    (hK₀' : DecoratedCobordism.IsDisjointUnion (S'.disjointUnion T').identityCylinder Q K₀') {G'}
    (hG' : IsComposite (((S'.disjointUnion A').disjointUnion
      (T'.disjointUnion B')).identityCylinder.relabel
      (Relabelling.sumFour S' T' A' B')) K₀' G')
    {V} (hV : DecoratedCobordism.IsDisjointUnion K Q' V) {H}
    (hH : IsComposite (((S.disjointUnion A).disjointUnion
      (T.disjointUnion B)).identityCylinder.relabel
      (Relabelling.sumFour S T A B)) V H) :
    IsComposite U₂ G' H := by
  let U₄ := (M.disjointSum N).disjointSum (I.disjointSum J)
  have h₁ : IsComposite U₄ K₀' V :=
    (isComposite_identityCylinder (M.disjointSum N)).disjointUnion
      (hQ.of_isDiffeomorphic hIJ.isDiffeomorphic_disjointSum (isDiffeomorphic_refl Q)
        (isDiffeomorphic_refl Q'))
      (isDisjointUnion_disjointSum _ _) hK₀' (isDisjointUnion_disjointSum _ _)
      |>.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
        (hV.isDiffeomorphic (isDisjointUnion_disjointSum _ _) hK.isDiffeomorphic_disjointSum
          (isDiffeomorphic_refl Q')).symm
  have e : U₂.IsDiffeomorphic ((M.disjointSum I).disjointSum (N.disjointSum J)) :=
    hU₂.isDiffeomorphic_disjointSum.trans
      (hKM.isDiffeomorphic_disjointSum.disjointSum hKN.isDiffeomorphic_disjointSum)
  have h₂ := (isComposite_relabel_identityCylinder U₂
    (Relabelling.sumFour S' T' A' B')).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDiffeomorphic_refl _)
      ((e.relabel _).trans (isDiffeomorphic_relabel_sumFour M I N J))
  obtain ⟨H', hH'⟩ := hC (U₄.relabelIn (Relabelling.sumFour S T A B)) K₀'
  have h₃ : IsComposite U₂ G' H' := h₂.assoc hC hA hH' hG'
  have h₄ := IsComposite.relabel_left (Relabelling.sumFour S T A B)
    (hL (U₄.relabelIn (Relabelling.sumFour S T A B)))
  exact h₃.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
    (hU _ _ _ _ (h₄.assoc hC hA hH' h₁) hH)

variable {P : StatePairing r} (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)

include hC hA hP hZ in
/-- States of one class keep one class after composition. -/
theorem IsStatePairing.vector_eq_of_isComposite {A B : DecoratedSurface r}
    {G : DecoratedCobordism A B} {W W' : DecoratedCobordism (empty r) A} {X X'}
    (e : universalSpace.vector (P A) W = universalSpace.vector (P A) W')
    (h : IsComposite W G X) (h' : IsComposite W' G X') :
    universalSpace.vector (P B) X = universalSpace.vector (P B) X' :=
  universalSpace.ext_evaluate fun N ↦ by
    obtain ⟨N', hN⟩ := hP.exists_test hC hA hZ G N
    rw [universalSpace.evaluate_vector, universalSpace.evaluate_vector, hN W X h, hN W' X' h']
    simpa using congrArg (universalSpace.evaluate N') e

variable (hQ : ∀ k l n : ℤ, n = k + l → ∃ Q : DecoratedCobordism
    ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r n), Q.IsPants k l)
  (hQu : ∀ {k l n : ℤ} {B : DecoratedSurface r} {I I' : DecoratedCobordism B B}
    {Q Q' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} {K K'},
      Q.IsPants k l → Q'.IsPants k l → I.IsIdentity → I'.IsIdentity →
        DecoratedCobordism.IsDisjointUnion I Q K → DecoratedCobordism.IsDisjointUnion I' Q' K' →
          ∀ {W X X'}, IsComposite W K X → IsComposite W K' X' →
            universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X =
              universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X')

include hC hU hA hL hP hZ hQ hQu in
/-- The product of the composites of two states has the class of the product followed by the
union. -/
theorem IsStatePairing.vector_product_natural {m n : ℤ} {M : DecoratedCobordism S S'}
    {N : DecoratedCobordism T T'} {K} (hK : DecoratedCobordism.IsDisjointUnion M N K)
    {I : DecoratedCobordism (gradingSphere r (-m)) (gradingSphere r (-m))} (hI : I.IsIdentity)
    {KM} (hKM : DecoratedCobordism.IsDisjointUnion M I KM)
    {J : DecoratedCobordism (gradingSphere r (-n)) (gradingSphere r (-n))} (hJ : J.IsIdentity)
    {KN} (hKN : DecoratedCobordism.IsDisjointUnion N J KN)
    {L : DecoratedCobordism (gradingSphere r (-(m + n))) (gradingSphere r (-(m + n)))}
    (hI' : L.IsIdentity) {KK} (hKK : DecoratedCobordism.IsDisjointUnion K L KK)
    {W W' X} (hX : IsProductState W W' X) {W₁} (hW₁ : IsComposite W KM W₁) {W₂}
    (hW₂ : IsComposite W' KN W₂) {X'} (hX' : IsProductState W₁ W₂ X') {X₁}
    (hX₁ : IsComposite X KK X₁) :
    universalSpace.vector (P _) X₁ = universalSpace.vector (P _) X' := by
  obtain ⟨Q, hQ'⟩ := hQ (-m) (-n) (-(m + n)) (by ring)
  obtain ⟨K₀, hK₀⟩ := exists_isDisjointUnion (S.disjointUnion T).identityCylinder Q
  obtain ⟨K₀', hK₀'⟩ := exists_isDisjointUnion (S'.disjointUnion T').identityCylinder Q
  obtain ⟨G, hG⟩ := hC (((S.disjointUnion (gradingSphere r (-m))).disjointUnion
    (T.disjointUnion (gradingSphere r (-n)))).identityCylinder.relabel
      (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n)))) K₀
  obtain ⟨G', hG'⟩ := hC (((S'.disjointUnion (gradingSphere r (-m))).disjointUnion
    (T'.disjointUnion (gradingSphere r (-n)))).identityCylinder.relabel
      (Relabelling.sumFour S' T' (gradingSphere r (-m)) (gradingSphere r (-n)))) K₀'
  -- the two routes from the union
  obtain ⟨IJ, hIJ⟩ := exists_isDisjointUnion I J
  obtain ⟨V, hV⟩ := exists_isDisjointUnion K Q
  obtain ⟨H, hH⟩ := hC (((S.disjointUnion (gradingSphere r (-m))).disjointUnion
    (T.disjointUnion (gradingSphere r (-n)))).identityCylinder.relabel
      (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n)))) V
  obtain ⟨U, hW⟩ := exists_isDisjointUnion W W'
  obtain ⟨U₂, hU₂⟩ := exists_isDisjointUnion KM KN
  obtain ⟨U', hW'⟩ := exists_isDisjointUnion W₁ W₂
  have hQ₁ : IsComposite IJ Q Q := (hL Q).of_isDiffeomorphic
    ((isDisjointUnion_identityCylinder _ _).isDiffeomorphic hIJ
      ((isIdentity_identityCylinder _).isDiffeomorphic hI)
      ((isIdentity_identityCylinder _).isDiffeomorphic hJ))
    (isDiffeomorphic_refl Q) (isDiffeomorphic_refl Q)
  have h₁ : IsComposite U₂ G' H :=
    isComposite_union_exchange hC hU hA hL hK hIJ hQ₁ hKM hKN hU₂ hK₀' hG' hV hH
  have h₂ : IsComposite K₀ KK V := (hL K).disjointUnion
    ((isComposite_identityCylinder Q).of_isDiffeomorphic (isDiffeomorphic_refl Q)
      ((isIdentity_identityCylinder _).isDiffeomorphic hI') (isDiffeomorphic_refl Q)) hK₀ hKK hV
  obtain ⟨Y, hY⟩ := hC (U.changeEmptyIn (B := empty r)) H
  obtain ⟨Y₀, hY₀⟩ := hC (U.changeEmptyIn (B := empty r)) G
  obtain ⟨Y₁, hY₁⟩ := hC Y₀ KK
  obtain ⟨Z, hZ'⟩ := hC (U'.changeEmptyIn (B := empty r)) G'
  obtain ⟨GK, hGK⟩ := hC G KK
  have eH : GK.IsDiffeomorphic H := hU _ _ _ _ (hG.assoc hC hA hGK h₂) hH
  calc universalSpace.vector (P _) X₁
      = universalSpace.vector (P _) Y₁ := hP.vector_eq_of_isComposite hC hA hZ
        (hP.vector_eq_exchange hC hU hA hZ hQu hQ' hK₀ hG hX hW hY₀) hX₁ hY₁
    _ = universalSpace.vector (P _) Y := hP.vector_eq hU hZ
        ((hY₀.assoc hC hA hY₁ hGK).of_isDiffeomorphic (isDiffeomorphic_refl _) eH
          (isDiffeomorphic_refl _)) hY
    _ = universalSpace.vector (P _) Z := hP.vector_eq hU hZ hY
        ((isComposite_changeEmptyIn_of_isComposite hC hU hA (isDiffeomorphic_refl _)
          (hW₁.disjointUnion hW₂ hW hU₂ hW')).assoc hC hA hZ' h₁)
    _ = universalSpace.vector (P _) X' :=
        (hP.vector_eq_exchange hC hU hA hZ hQu hQ' hK₀' hG' hX' hW' hZ').symm

include hC hU hA hL hP hZ hQ hQu in
/-- The maps induced by cobordisms commute with `Pᵗ`. -/
theorem IsStatePairing.pantsProduct_natural {M : DecoratedCobordism S S'}
    {N : DecoratedCobordism T T'} {K} (hK : DecoratedCobordism.IsDisjointUnion M N K) {F G H}
    (hF : IsGradedStateSpaceMap P M F) (hG : IsGradedStateSpaceMap P N G)
    (hH : IsGradedStateSpaceMap P K H) {μ μ'} (hμ : IsPantsProduct P S T μ)
    (hμ' : IsPantsProduct P S' T' μ') : H ∘ₗ μ = μ' ∘ₗ TensorProduct.map F G := by
  refine TensorProduct.ext (DirectSum.linearMap_ext _ fun m ↦
    LinearMap.ext_on_range universalSpace.span_vector fun W ↦ DirectSum.linearMap_ext _ fun n ↦
      LinearMap.ext_on_range universalSpace.span_vector fun W' ↦ ?_)
  show H (μ (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W) ⊗ₜ[ℂ]
      DirectSum.lof ℂ ℤ _ n (universalSpace.vector _ W'))) =
    μ' (F (DirectSum.lof ℂ ℤ _ m (universalSpace.vector _ W)) ⊗ₜ[ℂ]
      G (DirectSum.lof ℂ ℤ _ n (universalSpace.vector _ W')))
  obtain ⟨X, hX⟩ := exists_isProductState hC hQ W W'
  obtain ⟨I, KM, f, hI, hKM, hf, hFf⟩ := hF m
  obtain ⟨J, KN, g, hJ, hKN, hg, hGg⟩ := hG n
  obtain ⟨L, KK, h, hI', hKK, hh, hHh⟩ := hH (m + n)
  obtain ⟨W₁, hW₁⟩ := hC W KM
  obtain ⟨W₂, hW₂⟩ := hC W' KN
  obtain ⟨X', hX'⟩ := exists_isProductState hC hQ W₁ W₂
  obtain ⟨X₁, hX₁⟩ := hC X KK
  rw [hμ.1 m n W W' X hX, hHh, (hh X).2 X₁ hX₁, hFf, (hf W).2 W₁ hW₁, hGg, (hg W').2 W₂ hW₂,
    hμ'.1 m n W₁ W₂ X' hX',
    hP.vector_product_natural hC hU hA hL hZ hQ hQu hK hI hKM hJ hKN hI' hKK hX hW₁ hW₂ hX' hX₁]

end Canon

end
