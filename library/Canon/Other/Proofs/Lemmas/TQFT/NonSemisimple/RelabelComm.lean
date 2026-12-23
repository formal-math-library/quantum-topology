import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelCalculus

/-!
# Disjoint sums of decorated cobordisms in either order and with empty parts

Two cobordisms side by side in either order are the same cobordism between the exchanged surfaces,
and an empty cobordism without weight beside another one changes nothing.

## Main results

* `Canon.DecoratedCobordism.isDiffeomorphic_relabel_sumComm`,
  `Canon.DecoratedCobordism.isDiffeomorphic_relabel_sumEmpty`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {R R' S S' : DecoratedSurface r} (M : DecoratedCobordism R S)
  (N : DecoratedCobordism R' S')

private lemma map_pair {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Type} [AddCommGroup A] {s : Set X} {t : Set Y} {u : Set Z} (a : C(X, Y))
    (ha : MapsTo a s t) (f : C(Y, Z)) (hf : MapsTo f t u) (b : C(X, Z)) (hb : MapsTo b s u)
    (e : ∀ x, f (a x) = b x) (c : RelativeCohomologyOne Z A u) {d : RelativeCohomologyOne X A s}
    (hd : RelativeCohomologyOne.map b hb c = d) :
    RelativeCohomologyOne.map a ha (RelativeCohomologyOne.map f hf c) = d :=
  ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (RelativeCohomologyOne.map_congr (g := b) (ContinuousMap.ext e) _ hb _)).trans hd

/-- The two orders of a disjoint sum are diffeomorphic. -/
theorem isDiffeomorphic_relabel_sumComm :
    ((M.disjointSum N).relabel (Relabelling.sumComm S S')).IsDiffeomorphic
      ((N.disjointSum M).relabelIn (Relabelling.sumComm R R')) := by
  have hin : ∀ x, (M.disjointSum N).bordism.inFace x = Sum.swap
      ((N.disjointSum M).bordism.inFace (Sum.swap x)) := by
    rintro (x | x) <;> rfl
  have hout : ∀ y, (M.disjointSum N).bordism.outFace y = Sum.swap
      ((N.disjointSum M).bordism.outFace (Sum.swap y)) := by
    rintro (y | y) <;> rfl
  let U := M.disjointSum N
  let V := N.disjointSum M
  let φ : U.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ V.Carrier :=
    Diffeomorph.sumComm (collarModel 2) M.Carrier ∞ N.Carrier
  have hφ : MDifferentiable (collarModel 2) (collarModel 2) φ := φ.mdifferentiable (by simp)
  have hcar : EmbeddedRibbonGraph.IsCarriedBy φ U.graph V.graph := by
    refine EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq φ.contMDiff φ.injective
      (fun x ↦ (φ.mfderivToContinuousLinearEquiv (by simp) x).injective) ?_ ?_
    · exact (M.graph.strandsAlong_disjointSum_sumElim N.graph (g := φ) hφ).trans
        ((union_comm _ _).trans
          (N.graph.strandsAlong_disjointSum_sumElim M.graph (g := id) mdifferentiable_id).symm)
    · exact (M.graph.couponsAlong_disjointSum_sumElim N.graph φ).trans
        ((union_comm _ _).trans (N.graph.couponsAlong_disjointSum_sumElim M.graph id).symm)
  have him : ∀ x, φ x ∈ V.graph.image → x ∈ U.graph.image := fun x hx ↦ by
    obtain ⟨y, hy, e⟩ := hcar.image_eq.symm.subset hx
    exact φ.injective e ▸ hy
  let f : C(U.Complement, V.Complement) :=
    ⟨fun p ↦ ⟨φ p.1, fun h ↦ p.2 (him _ h)⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' U.basePoints) (Subtype.val ⁻¹' V.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨_, (Relabelling.sumComm R R').range_basePoint.le ⟨x, hx, rfl⟩,
        (Sum.swap_swap _).symm.trans (congrArg Sum.swap ((hin x).symm.trans e))⟩
    · exact Or.inr ⟨_, (Relabelling.sumComm S S').range_basePoint.le ⟨y, hy, rfl⟩,
        (Sum.swap_swap _).symm.trans (congrArg Sum.swap ((hout y).symm.trans e))⟩
  have hω : RelativeCohomologyOne.map f hf V.omega = U.omega := by
    refine eq_sumClass M N _ ?_ ?_
    · exact map_pair (M.complementInl N) (fun _ h ↦ (M.inl_mem_sumBase N).2 h) f hf
        (N.complementInr M) (fun _ h ↦ (N.inr_mem_sumBase M).2 h) (fun _ ↦ Subtype.ext rfl)
        V.omega (N.map_complementInr_sumClass M)
    · exact map_pair (M.complementInr N) (fun _ h ↦ (M.inr_mem_sumBase N).2 h) f hf
        (N.complementInl M) (fun _ h ↦ (N.inl_mem_sumBase M).2 h) (fun _ ↦ Subtype.ext rfl)
        V.omega (N.map_complementInl_sumClass M)
  refine ⟨add_comm _ _, φ, isOrientationPreserving_sumComm _ _, ?_, ?_, hcar,
    f, fun p hp ↦ (precomp_basePoints V.bordism _).superset
      (hf ((postcomp_basePoints U.bordism _).subset hp)), fun _ ↦ rfl,
    RelativeCohomologyOne.map_map_id hω _ _ _⟩
  · rintro (x | x) <;> rfl
  · rintro (y | y) <;> rfl

/-- An empty cobordism without weight beside another changes nothing. -/
theorem isDiffeomorphic_relabel_sumEmpty [IsEmpty N.Carrier] [IsEmpty R'.surface.carrier]
    [IsEmpty S'.surface.carrier] (hN : N.weight = 0) :
    ((M.disjointSum N).relabel (Relabelling.sumEmpty S S')).IsDiffeomorphic
      (M.relabelIn (Relabelling.sumEmpty R R')) := by
  let U := M.disjointSum N
  let φ : U.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.Carrier :=
    Diffeomorph.sumEmpty (collarModel 2) M.Carrier (M' := N.Carrier) ∞
  have hφ : MDifferentiable (collarModel 2) (collarModel 2) φ := φ.mdifferentiable (by simp)
  have : IsEmpty (Fin N.graph.numCoupons) := Function.isEmpty fun c ↦ N.graph.coupon c 0
  have hcar : EmbeddedRibbonGraph.IsCarriedBy φ U.graph M.graph := by
    refine EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq φ.contMDiff φ.injective
      (fun x ↦ (φ.mfderivToContinuousLinearEquiv (by simp) x).injective) ?_ ?_
    · refine (M.graph.strandsAlong_disjointSum_sumElim N.graph (g := φ) hφ).trans ?_
      have h0 : N.graph.strandsAlong (collarModel 2) (φ ∘ Sum.inr) univ = ∅ :=
        eq_empty_iff_forall_notMem.2 fun _ ⟨e, t, _, _, _⟩ ↦ isEmptyElim (N.graph.curve e t)
      exact (congrArg₂ (· ∪ ·) rfl h0).trans (union_empty _)
    · refine (M.graph.couponsAlong_disjointSum_sumElim N.graph φ).trans ?_
      have h0 : N.graph.couponsAlong (φ ∘ Sum.inr) = ∅ := range_eq_empty _
      exact (congrArg₂ (· ∪ ·) rfl h0).trans (union_empty _)
  have him : ∀ x, φ x ∈ M.graph.image → x ∈ U.graph.image := fun x hx ↦ by
    obtain ⟨y, hy, e⟩ := hcar.image_eq.symm.subset hx
    exact φ.injective e ▸ hy
  let f : C(U.Complement, M.Complement) :=
    ⟨fun p ↦ ⟨φ p.1, fun h ↦ p.2 (him _ h)⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' U.basePoints) (Subtype.val ⁻¹' M.basePoints) := by
    rintro p (⟨x | x, hx, e⟩ | ⟨y | y, hy, e⟩)
    · exact Or.inl ⟨x, (Relabelling.sumEmpty R R').range_basePoint.le ⟨_, hx, rfl⟩,
        show _ = φ p.1 by rw [← e]; rfl⟩
    · exact isEmptyElim x
    · exact Or.inr ⟨y, (Relabelling.sumEmpty S S').range_basePoint.le ⟨_, hy, rfl⟩,
        show _ = φ p.1 by rw [← e]; rfl⟩
    · exact isEmptyElim y
  have hω : RelativeCohomologyOne.map f hf M.omega = U.omega := by
    refine eq_sumClass M N _ ?_ ?_
    · exact map_pair (M.complementInl N) (fun _ h ↦ (M.inl_mem_sumBase N).2 h) f hf
        (ContinuousMap.id M.Complement) (mapsTo_id _) (fun _ ↦ Subtype.ext rfl)
        M.omega (RelativeCohomologyOne.map_id _)
    · exact (RelativeCohomologyOne.eq_zero_of_isEmpty _).trans
        (RelativeCohomologyOne.eq_zero_of_isEmpty _).symm
  refine ⟨by show M.weight + N.weight = M.weight; rw [hN, add_zero], φ,
    isOrientationPreserving_sumEmpty _ _ (by simp), ?_, ?_, hcar,
    f, fun p hp ↦ (precomp_basePoints M.bordism (Relabelling.sumEmpty R R')).superset
      (hf ((postcomp_basePoints U.bordism _).subset hp)), fun _ ↦ rfl,
    RelativeCohomologyOne.map_map_id hω _ _ _⟩
  · rintro (x | x)
    exacts [rfl, isEmptyElim x]
  · intro y
    rfl

omit N in
/-- Relabelling the outgoing surface and back changes nothing. -/
theorem isDiffeomorphic_relabel_symm {T : DecoratedSurface r} (L : Relabelling S T) :
    M.IsDiffeomorphic ((M.relabel L).relabel L.symm) := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl,
    fun y ↦ congrArg M.bordism.outFace (L.toDiffeomorph.symm_apply_apply y).symm,
    M.graph.isCarriedBy_id, ContinuousMap.id _,
    fun _ hp ↦ (postcomp_basePoints (M.relabel L).bordism L.symm).superset
      ((postcomp_basePoints M.bordism L).superset hp), fun _ ↦ rfl, ?_⟩
  exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    ((RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_id _))

end Canon.DecoratedCobordism

end
