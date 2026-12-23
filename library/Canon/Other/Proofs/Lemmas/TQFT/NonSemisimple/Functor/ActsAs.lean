import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Exchange
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelComm

/-!
# Cobordisms that act alike on state spaces

Two cobordisms between the same surfaces act alike up to a scalar if, beside the identity of every
surface and after composition with every state, their classes differ by that scalar. This passes
through composites and through disjoint sums with identities on either side.

Existence, uniqueness and associativity of composites, the left unit and existence and uniqueness
of the values are hypotheses here.

## Main definitions

* `Canon.DecoratedCobordism.ActsAs P c K K'`.

## Main results

* `Canon.DecoratedCobordism.ActsAs.comp_left`, `Canon.DecoratedCobordism.ActsAs.comp_right`;
* `Canon.DecoratedCobordism.ActsAs.vector_eq_smul_of_sum`;
* `Canon.DecoratedCobordism.ActsAs.beside_left`, `Canon.DecoratedCobordism.ActsAs.beside_right`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r} {S S' T T' U : DecoratedSurface r}

/-- Beside every identity and after every state, `K` gives `c` times the class that `K'` gives. -/
def DecoratedCobordism.ActsAs (P : StatePairing r) (c : ℂ) (K K' : DecoratedCobordism S T) :
    Prop :=
  ∀ ⦃B : DecoratedSurface r⦄ ⦃W X X'⦄, IsComposite W (B.identityCylinder.disjointSum K) X →
    IsComposite W (B.identityCylinder.disjointSum K') X' →
      universalSpace.vector (P (B.disjointUnion T)) X =
        c • universalSpace.vector (P (B.disjointUnion T)) X'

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

include hC hA hP hZ in
/-- Composition with a cobordism keeps the ratio of two classes. -/
theorem IsStatePairing.vector_eq_smul_of_isComposite {A B : DecoratedSurface r}
    {G : DecoratedCobordism A B} {W W' : DecoratedCobordism (empty r) A} {c : ℂ} {X X'}
    (e : universalSpace.vector (P A) W = c • universalSpace.vector (P A) W')
    (h : IsComposite W G X) (h' : IsComposite W' G X') :
    universalSpace.vector (P B) X = c • universalSpace.vector (P B) X' :=
  universalSpace.ext_evaluate fun N ↦ by
    obtain ⟨N', hN⟩ := hP.exists_test hC hA hZ G N
    simpa [map_smul, hN W X h, hN W' X' h'] using congrArg (universalSpace.evaluate N') e

namespace DecoratedCobordism

variable {K K' K'' : DecoratedCobordism S T} {c c' : ℂ}

include hU hP hZ in
/-- Diffeomorphic cobordisms act alike. -/
theorem IsDiffeomorphic.actsAs (h : K.IsDiffeomorphic K') : ActsAs P 1 K K' :=
  fun _ _ _ _ hX hX' ↦ by
    rw [one_smul]
    exact hP.vector_eq hU hZ hX (hX'.of_isDiffeomorphic (isDiffeomorphic_refl _)
      ((isDiffeomorphic_refl _).disjointSum h.symm) (isDiffeomorphic_refl _))

include hC in
/-- Acting alike is transitive. -/
theorem ActsAs.trans (h : ActsAs P c K K') (h' : ActsAs P c' K' K'') :
    ActsAs P (c * c') K K'' := fun B W _ _ hX hX'' ↦ by
  obtain ⟨X', hX'⟩ := hC W (B.identityCylinder.disjointSum K')
  rw [h hX hX', h' hX' hX'', smul_smul]

/-- Acting alike is symmetric, with the inverse scalar. -/
theorem ActsAs.symm (hc : c ≠ 0) (h : ActsAs P c K K') : ActsAs P c⁻¹ K' K :=
  fun _ _ _ _ hX' hX ↦ by rw [h hX hX', inv_smul_smul₀ hc]

include hC hU hA hP hZ in
/-- Acting alike passes through composites on the left. -/
theorem ActsAs.comp_left {J : DecoratedCobordism U S} {L L' : DecoratedCobordism U T}
    (h : ActsAs P c K K') (h₁ : IsComposite J K L) (h₁' : IsComposite J K' L') :
    ActsAs P c L L' := fun B W _ _ hX hX' ↦ by
  obtain ⟨W₁, hW₁⟩ := hC W (B.identityCylinder.disjointSum J)
  obtain ⟨Y, hY⟩ := hC W₁ (B.identityCylinder.disjointSum K)
  obtain ⟨Y', hY'⟩ := hC W₁ (B.identityCylinder.disjointSum K')
  have e := (isComposite_identityCylinder B.identityCylinder).disjointUnion h₁
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)
  have e' := (isComposite_identityCylinder B.identityCylinder).disjointUnion h₁'
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)
  rw [hP.vector_eq hU hZ hX (hW₁.assoc hC hA hY e), hP.vector_eq hU hZ hX' (hW₁.assoc hC hA hY' e'),
    h hY hY']

include hC hU hA hL hP hZ in
/-- Acting alike passes through relabellings of the incoming surface. -/
theorem ActsAs.relabelIn (h : ActsAs P c K K') (Li : Relabelling U S) :
    ActsAs P c (K.relabelIn Li) (K'.relabelIn Li) :=
  h.comp_left hC hU hA hP hZ ((hL K).relabelIn hC hU hA hL Li)
    ((hL K').relabelIn hC hU hA hL Li)

include hC hU hA hP hZ in
/-- Acting alike passes through composites on the right. -/
theorem ActsAs.comp_right {J : DecoratedCobordism T U} {L L' : DecoratedCobordism S U}
    (h : ActsAs P c K K') (h₁ : IsComposite K J L) (h₁' : IsComposite K' J L') :
    ActsAs P c L L' := fun B W _ _ hX hX' ↦ by
  obtain ⟨W₁, hW₁⟩ := hC W (B.identityCylinder.disjointSum K)
  obtain ⟨W₁', hW₁'⟩ := hC W (B.identityCylinder.disjointSum K')
  obtain ⟨Y, hY⟩ := hC W₁ (B.identityCylinder.disjointSum J)
  obtain ⟨Y', hY'⟩ := hC W₁' (B.identityCylinder.disjointSum J)
  have e := (isComposite_identityCylinder B.identityCylinder).disjointUnion h₁
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)
  have e' := (isComposite_identityCylinder B.identityCylinder).disjointUnion h₁'
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)
  rw [hP.vector_eq hU hZ hX (hW₁.assoc hC hA hY e),
    hP.vector_eq hU hZ hX' (hW₁'.assoc hC hA hY' e')]
  exact hP.vector_eq_smul_of_isComposite hC hA hZ (h hW₁ hW₁') hY hY'

include hC hU hA hP hZ in
/-- Acting alike, read through relabellings of both ends of the sum with an identity. -/
theorem ActsAs.vector_eq_smul_of_sum (h : ActsAs P c K K') {A A' B : DecoratedSurface r}
    (Li : Relabelling A (B.disjointUnion S)) (Lo : Relabelling (B.disjointUnion T) A')
    {V V' : DecoratedCobordism A A'}
    (hV : (((B.identityCylinder.disjointSum K).relabel Lo).relabelIn Li).IsDiffeomorphic V)
    (hV' : (((B.identityCylinder.disjointSum K').relabel Lo).relabelIn Li).IsDiffeomorphic V')
    {W X X'} (hX : IsComposite W V X) (hX' : IsComposite W V' X') :
    universalSpace.vector (P A') X = c • universalSpace.vector (P A') X' := by
  have key : ∀ {M : DecoratedCobordism S T} {Y},
      IsComposite (W.relabel Li) (B.identityCylinder.disjointSum M) Y →
        IsComposite W (((B.identityCylinder.disjointSum M).relabel Lo).relabelIn Li)
          (Y.relabel Lo) := fun hY ↦
    (hY.relabel Lo).relabelIn_middle hC hU
  obtain ⟨Y, hY⟩ := hC (W.relabel Li) (B.identityCylinder.disjointSum K)
  obtain ⟨Y', hY'⟩ := hC (W.relabel Li) (B.identityCylinder.disjointSum K')
  rw [hP.vector_eq hU hZ (hX.of_isDiffeomorphic (isDiffeomorphic_refl _) hV.symm
      (isDiffeomorphic_refl _)) (key hY),
    hP.vector_eq hU hZ (hX'.of_isDiffeomorphic (isDiffeomorphic_refl _) hV'.symm
      (isDiffeomorphic_refl _)) (key hY')]
  exact hP.vector_eq_smul_of_isComposite hC hA hZ (h hY hY')
    (isComposite_relabel_identityCylinder Y Lo) (isComposite_relabel_identityCylinder Y' Lo)

include hC hU hA hP hZ in
/-- Acting alike passes to sums with an identity on the left. -/
theorem ActsAs.beside_left (h : ActsAs P c K K') (C : DecoratedSurface r) :
    ActsAs P c (C.identityCylinder.disjointSum K) (C.identityCylinder.disjointSum K') :=
  fun B _ _ _ hX hX' ↦ by
  have key : ∀ (M : DecoratedCobordism S T),
      ((((B.disjointUnion C).identityCylinder.disjointSum M).relabel
          (Relabelling.sumAssoc B C T)).relabelIn (Relabelling.sumAssoc B C S).symm).IsDiffeomorphic
        (B.identityCylinder.disjointSum (C.identityCylinder.disjointSum M)) := fun M ↦
    (((((isDisjointUnion_identityCylinder B C).isDiffeomorphic_disjointSum.disjointSum
      (isDiffeomorphic_refl M)).relabel _).trans
        (isDiffeomorphic_relabel_sumAssoc _ _ _)).relabelIn _).trans
      ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
        ((isDiffeomorphic_relabelIn_congr _ (L' := Relabelling.refl _) fun x ↦
          (Relabelling.sumAssoc B C S).toDiffeomorph.apply_symm_apply x).trans
            (isDiffeomorphic_relabelIn_refl _)))
  exact h.vector_eq_smul_of_sum hC hU hA hP hZ _ _ (key K) (key K') hX hX'

include hC hU hA hL hP hZ in
/-- Acting alike passes to sums with an identity on the right. -/
theorem ActsAs.beside_right (h : ActsAs P c K K') (C : DecoratedSurface r) :
    ActsAs P c (K.disjointSum C.identityCylinder) (K'.disjointSum C.identityCylinder) :=
  fun B _ _ _ hX hX' ↦ by
  let o := Relabelling.refl B
  have key : ∀ (M : DecoratedCobordism S T),
      (((B.identityCylinder.disjointSum (C.identityCylinder.disjointSum M)).relabel
          (o.sum (Relabelling.sumComm C T))).relabelIn
            (o.sum (Relabelling.sumComm S C))).IsDiffeomorphic
        (B.identityCylinder.disjointSum (M.disjointSum C.identityCylinder)) := fun M ↦
    (((isDiffeomorphic_disjointSum_relabel _ o _ _).symm.trans
      (((isDiffeomorphic_relabel_identityCylinder hU hL o).trans
        (isDiffeomorphic_relabelIn_refl _)).disjointSum
          (isDiffeomorphic_relabel_sumComm _ _))).relabelIn _).trans
      ((((isDiffeomorphic_relabelIn_refl _).symm.disjointSum (isDiffeomorphic_refl _)).trans
        (isDiffeomorphic_disjointSum_relabelIn _ o _ _)).relabelIn _ |>.trans
          ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
            ((isDiffeomorphic_relabelIn_congr _ (L' := Relabelling.refl _)
              (by rintro (x | x | x) <;> rfl)).trans (isDiffeomorphic_relabelIn_refl _))))
  exact ActsAs.vector_eq_smul_of_sum hC hU hA hP hZ (h.beside_left hC hU hA hP hZ C) _ _
    (key K) (key K') hX hX'

end DecoratedCobordism

end Canon

end
