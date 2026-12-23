import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Spanning

/-!
# Spanning families from a combination of factored endomorphisms

If every state beside every surface is one fixed combination of its composites with cobordisms of
a surface to itself, and each of these is a composite through another surface, then the second
halves span.

Existence, uniqueness and associativity of composites and existence and uniqueness of the values
are hypotheses here.

## Main results

* `Canon.IsSpanningStateFamily.of_vector_eq_sum`
-/

noncomputable section

open Set Function

namespace Canon.IsSpanningStateFamily

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r} (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')

include hP hZ hC hU hA in
/-- Second halves of cobordisms of which every state beside every surface is a combination
span. -/
theorem of_vector_eq_sum {S : DecoratedSurface r} {ι : Type} [Fintype ι]
    {R : ι → DecoratedSurface r} {A : ∀ i, DecoratedCobordism S (R i)}
    {G : ∀ i, DecoratedCobordism (R i) S} {M : ι → DecoratedCobordism S S}
    (hM : ∀ i, IsComposite (A i) (G i) (M i)) (a : ι → ℂ)
    (h : ∀ (B : DecoratedSurface r) (W : DecoratedCobordism (empty r) (B.disjointUnion S))
      (X : ι → DecoratedCobordism (empty r) (B.disjointUnion S)),
        (∀ i, IsComposite W (B.identityCylinder.disjointSum (M i)) (X i)) →
          universalSpace.vector (P (B.disjointUnion S)) W =
            ∑ i, a i • universalSpace.vector (P (B.disjointUnion S)) (X i)) :
    IsSpanningStateFamily P G := fun B ↦ by
  rw [eq_top_iff, ← universalSpace.span_vector, Submodule.span_le]
  rintro _ ⟨W, rfl⟩
  set c := Relabelling.sumComm B S
  -- `B` on the other side
  set W' := W.relabel c.symm
  choose X hX using fun i ↦ hC W' (B.identityCylinder.disjointSum (M i))
  obtain ⟨f, hf⟩ := IsStatePairing.exists_isStateSpaceMap hP hZ hU hA
    ((B.disjointUnion S).identityCylinder.relabel c)
  have hfW : ∀ Z, f (universalSpace.vector (P _) Z) =
      universalSpace.vector (P _) (Z.relabel c) := fun Z ↦
    (hf Z).2 _ (isComposite_relabel_identityCylinder Z c)
  have hW : universalSpace.vector (P _) W = f (universalSpace.vector (P _) W') := by
    rw [hfW]
    exact (IsStatePairing.vector_eq_of_isDiffeomorphic hP hZ
      ((isDiffeomorphic_relabel_relabel _ _ _).trans
        (isDiffeomorphic_relabel_of_eq _ _ c.toDiffeomorph.apply_symm_apply))).symm
  rw [hW, h B W' X hX, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul, hfW]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hside : IsComposite (W'.relabel (Relabelling.sumComm B S))
      ((M i).disjointSum B.identityCylinder) ((X i).relabel c) :=
    IsComposite.relabel_left _ (((hX i).relabel c).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDiffeomorphic_relabel_sumComm B.identityCylinder (M i)) (isDiffeomorphic_refl _))
  obtain ⟨Y, hY⟩ := hC (W'.relabel (Relabelling.sumComm B S))
    ((A i).disjointSum B.identityCylinder)
  obtain ⟨U, hYU⟩ := hC Y ((G i).disjointSum B.identityCylinder)
  have hU' := hY.assoc hC hA hYU ((hM i).disjointUnion
    (isComposite_identityCylinder B.identityCylinder) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _))
  exact ⟨i, Y, (X i).relabel c, hYU.of_isDiffeomorphic (isDiffeomorphic_refl _)
    (isDiffeomorphic_refl _) (hU _ _ _ _ hU' hside), rfl⟩

end Canon.IsSpanningStateFamily

end
