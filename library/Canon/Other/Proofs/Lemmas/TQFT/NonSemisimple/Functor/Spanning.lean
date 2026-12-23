import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Exchange
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Maps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelCalculus
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelComm

/-!
# Families of cobordisms that span the states

A family of cobordisms into a surface spans when, beside every other surface, the composites of
states with them span the state space. Spanning families compose, are carried along relabellings
and their disjoint sums span the disjoint union.

Existence, uniqueness and associativity of composites, the left unit and existence and uniqueness
of the values are hypotheses here.

## Main definitions

* `Canon.IsSpanningStateFamily`

## Main results

* `Canon.IsSpanningStateFamily.comp`, `Canon.IsSpanningStateFamily.relabel`;
* `Canon.IsSpanningStateFamily.disjointSum`.
-/

noncomputable section

open Set Function

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- Beside every surface `B`, the states of `S` are combinations of composites of states with the
members of the family and the cylinder of `B`. -/
def IsSpanningStateFamily (P : StatePairing r) {S : DecoratedSurface r} {ι : Type}
    {R : ι → DecoratedSurface r} (G : ∀ j, DecoratedCobordism (R j) S) : Prop :=
  ∀ B : DecoratedSurface r, Submodule.span ℂ {x | ∃ j W X,
    IsComposite W ((G j).disjointSum B.identityCylinder) X ∧
      universalSpace.vector (P (S.disjointUnion B)) X = x} = ⊤

namespace DecoratedCobordism

variable {R S : DecoratedSurface r}

/-- Relabelling the outgoing surface by a diffeomorphism that is the identity changes nothing. -/
theorem isDiffeomorphic_relabel_of_eq (M : DecoratedCobordism R S) (L : Relabelling S S)
    (h : ∀ x, L.toDiffeomorph x = x) : (M.relabel L).IsDiffeomorphic M :=
  ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl,
    fun y ↦ congrArg M.bordism.outFace (L.toDiffeomorph.symm_apply_eq.2 (h y).symm),
    M.graph.isCarriedBy_id, ContinuousMap.id _,
    fun _ hp ↦ (postcomp_basePoints M.bordism L).subset hp, fun _ ↦ rfl, rfl⟩

end DecoratedCobordism

namespace IsSpanningStateFamily

variable {P : StatePairing r} {S T : DecoratedSurface r} {ι : Type} {R : ι → DecoratedSurface r}
  {G : ∀ j, DecoratedCobordism (R j) S}

/-- A family indexed along a surjection spans as the family does. -/
theorem reindex {ι' : Type} {e : ι' → ι} (he : Surjective e) (hG : IsSpanningStateFamily P G) :
    IsSpanningStateFamily P fun j ↦ G (e j) := fun B ↦ by
  rw [eq_top_iff, ← hG B]
  refine Submodule.span_mono ?_
  rintro x ⟨j, W, X, h⟩
  obtain ⟨i, rfl⟩ := he j
  exact ⟨i, W, X, h⟩

variable (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
    IsComposite S.identityCylinder M M)

include hP hZ hC hU hA in
/-- A spanning family followed by spanning families into its sources spans. -/
theorem comp (hG : IsSpanningStateFamily P G) {κ : Type} {p : κ → ι} {Q : κ → DecoratedSurface r}
    {H : ∀ k, DecoratedCobordism (Q k) (R (p k))} {K : ∀ k, DecoratedCobordism (Q k) S}
    (hH : ∀ j, IsSpanningStateFamily P (S := R j) (ι := {k // p k = j})
      fun k ↦ k.2 ▸ H k.1)
    (hK : ∀ k, IsComposite (H k) (G (p k)) (K k)) : IsSpanningStateFamily P K := fun B ↦ by
  rw [eq_top_iff, ← hG B, Submodule.span_le]
  rintro _ ⟨j, W, X, hX, rfl⟩
  obtain ⟨f, hf⟩ := IsStatePairing.exists_isStateSpaceMap hP hZ hU hA
    ((G j).disjointSum B.identityCylinder)
  rw [← (hf W).2 X hX]
  have hW : universalSpace.vector (P _) W ∈ (⊤ : Submodule ℂ _) := trivial
  rw [← hH j B] at hW
  have := Submodule.mem_map_of_mem (f := f) hW
  rw [Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨⟨k, rfl⟩, W₂, W₁, h₂, rfl⟩, rfl⟩
  obtain ⟨U, hU₁⟩ := (hf W₁).1
  exact ⟨k, W₂, U, h₂.assoc hC hA hU₁ ((hK k).disjointUnion
    (isComposite_identityCylinder B.identityCylinder) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)), ((hf W₁).2 U hU₁).symm⟩

omit hP hZ hC hU hA hL in
/-- The cylinder of a relabelling spans. -/
theorem of_relabelling (L : Relabelling S T) :
    IsSpanningStateFamily P fun _ : Unit ↦ S.identityCylinder.relabel L := fun B ↦ by
  rw [eq_top_iff, ← universalSpace.span_vector, Submodule.span_le]
  rintro _ ⟨W, rfl⟩
  refine Submodule.subset_span ⟨(), W.relabel (L.symm.sum (Relabelling.refl B)), W, ?_, rfl⟩
  refine (isComposite_relabel_identityCylinder _
    (L.sum (Relabelling.refl B))).of_isDiffeomorphic (isDiffeomorphic_refl _) ?_ ?_
  · exact ((isDisjointUnion_identityCylinder S B).isDiffeomorphic_disjointSum.relabel _).trans
      ((isDiffeomorphic_disjointSum_relabel _ L _ _).symm.trans
        ((isDiffeomorphic_refl _).disjointSum (isDiffeomorphic_relabel_of_eq _ _ fun _ ↦ rfl)))
  · refine (isDiffeomorphic_relabel_relabel _ _ _).trans (isDiffeomorphic_relabel_of_eq _ _ ?_)
    rintro (x | x)
    · exact congrArg Sum.inl (L.toDiffeomorph.apply_symm_apply x)
    · rfl

include hP hZ hC hU hA in
/-- A spanning family relabelled on the outgoing surface spans. -/
theorem relabel (hG : IsSpanningStateFamily P G) (L : Relabelling S T) :
    IsSpanningStateFamily P fun j ↦ (G j).relabel L :=
  (of_relabelling L).comp hP hZ hC hU hA (p := fun _ : ι ↦ ()) (H := G)
    (fun _ ↦ hG.reindex (e := fun k : {_k : ι // () = ()} ↦ k.1) fun j ↦ ⟨⟨j, rfl⟩, rfl⟩)
    fun j ↦ isComposite_relabel_identityCylinder (G j) L

include hP hZ hC hU hA hL in
/-- A spanning family relabelled on the incoming surfaces spans. -/
theorem relabelIn (hG : IsSpanningStateFamily P G) {Q : ι → DecoratedSurface r}
    (L : ∀ j, Relabelling (Q j) (R j)) : IsSpanningStateFamily P fun j ↦ (G j).relabelIn (L j) := by
  refine hG.comp hP hZ hC hU hA (p := id) (H := fun j ↦ (Q j).identityCylinder.relabel (L j))
    (fun j ↦ ?_) fun j ↦ IsComposite.relabel_left (L j) (hL ((G j).relabelIn (L j)))
  intro B
  rw [eq_top_iff, ← of_relabelling (P := P) (L j) B]
  refine Submodule.span_mono ?_
  rintro x ⟨_, W, X, h⟩
  exact ⟨⟨j, rfl⟩, W, X, h⟩

include hP hZ hU hA in
/-- A spanning family beside a cylinder spans. -/
theorem disjointSum_identityCylinder (hG : IsSpanningStateFamily P G) (S' : DecoratedSurface r) :
    IsSpanningStateFamily P fun j ↦ (G j).disjointSum S'.identityCylinder := fun B ↦ by
  let α := Relabelling.sumAssoc S S' B
  obtain ⟨f, hf⟩ := IsStatePairing.exists_isStateSpaceMap hP hZ hU hA
    ((S.disjointUnion (S'.disjointUnion B)).identityCylinder.relabel α.symm)
  rw [eq_top_iff, ← universalSpace.span_vector, Submodule.span_le]
  rintro _ ⟨Z, rfl⟩
  have hZ' : universalSpace.vector (P _) Z = f (universalSpace.vector (P _) (Z.relabel α)) := by
    obtain ⟨U, hU₁⟩ := (hf (Z.relabel α)).1
    rw [(hf _).2 U hU₁]
    exact (IsStatePairing.vector_eq_of_isDiffeomorphic hP hZ
      ((hU _ _ _ _ hU₁ (isComposite_relabel_identityCylinder (Z.relabel α) α.symm)).trans
        ((isDiffeomorphic_relabel_relabel _ _ _).trans
          (isDiffeomorphic_relabel_of_eq _ _ α.toDiffeomorph.symm_apply_apply)))).symm
  have hmem : universalSpace.vector (P _) (Z.relabel α) ∈ (⊤ : Submodule ℂ _) := trivial
  rw [← hG (S'.disjointUnion B)] at hmem
  have := Submodule.mem_map_of_mem (f := f) hmem
  rw [Submodule.map_span, ← hZ'] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨j, W, X, hX, rfl⟩, rfl⟩
  obtain ⟨U, hU₁⟩ := (hf X).1
  refine ⟨j, W.relabel (Relabelling.sumAssoc (R j) S' B).symm, U, IsComposite.relabel_left _ ?_,
    ((hf X).2 U hU₁).symm⟩
  refine (hX.relabel α.symm).of_isDiffeomorphic (isDiffeomorphic_refl _) ?_
    (hU _ _ _ _ (isComposite_relabel_identityCylinder X α.symm) hU₁)
  refine ((((isDiffeomorphic_refl (G j)).disjointSum
    (isDisjointUnion_identityCylinder S' B).isDiffeomorphic_disjointSum).trans
      (isDiffeomorphic_relabelIn_symm _ (Relabelling.sumAssoc (R j) S' B))).relabel α.symm).trans ?_
  refine (((isDiffeomorphic_relabel_sumAssoc (G j) S'.identityCylinder B.identityCylinder).symm
    |>.relabelIn (Relabelling.sumAssoc (R j) S' B).symm).relabel α.symm).trans ?_
  exact (isDiffeomorphic_relabelIn_relabel _ _ _).trans
    (((isDiffeomorphic_relabel_relabel _ _ _).trans
      (isDiffeomorphic_relabel_of_eq _ _ α.toDiffeomorph.symm_apply_apply)).relabelIn _)

include hP hZ hC hU hA hL in
/-- A cylinder beside a spanning family spans. -/
theorem identityCylinder_disjointSum (hG : IsSpanningStateFamily P G) (S' : DecoratedSurface r) :
    IsSpanningStateFamily P fun j ↦ S'.identityCylinder.disjointSum (G j) := by
  have h := ((hG.disjointSum_identityCylinder hP hZ hU hA S').relabel hP hZ hC hU hA
    (Relabelling.sumComm S S')).relabelIn hP hZ hC hU hA hL
      fun j ↦ Relabelling.sumComm S' (R j)
  intro B
  rw [eq_top_iff, ← h B]
  refine Submodule.span_mono ?_
  rintro x ⟨j, W, X, hX, hx⟩
  refine ⟨j, W, X, hX.of_isDiffeomorphic (isDiffeomorphic_refl _) ?_ (isDiffeomorphic_refl _), hx⟩
  refine IsDiffeomorphic.disjointSum ?_ (isDiffeomorphic_refl _)
  exact ((isDiffeomorphic_relabel_sumComm (G j) S'.identityCylinder).relabelIn _).trans
    ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
      ((isDiffeomorphic_relabelIn_congr _ (L' := Relabelling.refl _)
        fun x ↦ by rcases x with x | x <;> rfl).trans (isDiffeomorphic_relabelIn_refl _)))

include hP hZ hC hU hA hL in
/-- The disjoint sums of two spanning families span. -/
theorem disjointSum (hG : IsSpanningStateFamily P G) {ι' : Type} {R' : ι' → DecoratedSurface r}
    {G' : ∀ k, DecoratedCobordism (R' k) T} (hG' : IsSpanningStateFamily P G') :
    IsSpanningStateFamily P fun q : ι × ι' ↦ (G q.1).disjointSum (G' q.2) := by
  refine (hG.disjointSum_identityCylinder hP hZ hU hA T).comp hP hZ hC hU hA
    (p := Prod.fst) (H := fun q : ι × ι' ↦ (R q.1).identityCylinder.disjointSum (G' q.2))
    (fun j ↦ ?_) fun q ↦ (hL (G q.1)).disjointUnion (isComposite_identityCylinder (G' q.2))
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _)
  intro B
  rw [eq_top_iff, ← hG'.identityCylinder_disjointSum hP hZ hC hU hA hL (R j) B]
  refine Submodule.span_mono ?_
  rintro x ⟨k, W, X, h⟩
  exact ⟨⟨(j, k), rfl⟩, W, X, h⟩

end IsSpanningStateFamily

end Canon

end
