/-
Tests for connected sums at several points.
-/
import Canon.Published3.Topology.SumAtPoints
import Canon.TopManifold.ConnectedSum
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Tests for connected sums at several points

* At one point of oriented manifolds this is the connected sum `TopManifold.IsConnectedSum`.
* The sum of a space and copies of `ℝⁿ`, one for each point, is the punctured space.
* At no points it is the disjoint union.  At one or more points it is not the disjoint union of the
  punctured spaces.
* The points are distinct, and the balls determine the sum up to a homeomorphism.
-/

namespace Published3.SumAtPointsSanity

open Set Topology EuclideanGeometry

universe u

variable {n : ℕ} {ι M N P P' : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace P] [TopologicalSpace P'] {i₁ : ι → EuclideanSpace ℝ (Fin n) → M}
  {i₂ : ι → EuclideanSpace ℝ (Fin n) → N} {j₁ : {x // ∀ k, x ≠ i₁ k 0} → P}
  {j₂ : {y // ∀ k, y ≠ i₂ k 0} → P}

/-! ### Properties -/

/-- The points of the first space are distinct. -/
theorem center_injective (h : IsSumAtPoints i₁ i₂ j₁ j₂) : Function.Injective fun k => i₁ k 0 := by
  intro k l hkl
  by_contra hne
  exact disjoint_left.1 (h.disjoint_left k l hne) (mem_range_self 0) ⟨0, hkl.symm⟩

/-- A point of a punctured ball of the first space is no centre of a ball. -/
theorem apply_ne_center (h : IsSumAtPoints i₁ i₂ j₁ j₂) {k : ι} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) (l : ι) : i₁ k v ≠ i₁ l 0 := by
  intro hl
  obtain rfl : k = l := by
    by_contra hne
    exact disjoint_left.1 (h.disjoint_left k l hne) (mem_range_self v) ⟨0, hl.symm⟩
  exact hv ((h.isOpenEmbedding_left k).injective hl)

/-- The sum is a quotient of the disjoint union of the punctured spaces. -/
theorem isQuotientMap (h : IsSumAtPoints i₁ i₂ j₁ j₂) : IsQuotientMap (Sum.elim j₁ j₂) :=
  (h.isOpenEmbedding_inl.isOpenMap.sumElim h.isOpenEmbedding_inr.isOpenMap).isQuotientMap
    (h.isOpenEmbedding_inl.continuous.sumElim h.isOpenEmbedding_inr.continuous)
    (range_eq_univ.1 ((Sum.elim_range _ _).trans h.union_range))

/-- The balls determine the sum up to a homeomorphism. -/
theorem exists_homeomorph (h : IsSumAtPoints i₁ i₂ j₁ j₂) {j₁' : {x // ∀ k, x ≠ i₁ k 0} → P'}
    {j₂' : {y // ∀ k, y ≠ i₂ k 0} → P'} (h' : IsSumAtPoints i₁ i₂ j₁' j₂') :
    ∃ e : P ≃ₜ P', (∀ x, e (j₁ x) = j₁' x) ∧ ∀ y, e (j₂ y) = j₂' y := by
  have key : ∀ s t, Sum.elim j₁ j₂ s = Sum.elim j₁ j₂ t ↔
      Sum.elim j₁' j₂' s = Sum.elim j₁' j₂' t := by
    rintro (x | x) (y | y)
    · exact h.isOpenEmbedding_inl.injective.eq_iff.trans
        h'.isOpenEmbedding_inl.injective.eq_iff.symm
    · exact (h.eq_iff x y).trans (h'.eq_iff x y).symm
    · exact eq_comm.trans (((h.eq_iff y x).trans (h'.eq_iff y x).symm).trans eq_comm)
    · exact h.isOpenEmbedding_inr.injective.eq_iff.trans
        h'.isOpenEmbedding_inr.injective.eq_iff.symm
  let q : C(_, P) := ⟨_, (isQuotientMap h).continuous⟩
  let q' : C(_, P') := ⟨_, (isQuotientMap h').continuous⟩
  let f : C(P, P') := IsQuotientMap.lift (f := q) (isQuotientMap h) q' fun s t => (key s t).1
  let g : C(P', P) := IsQuotientMap.lift (f := q') (isQuotientMap h') q fun s t => (key s t).2
  have hf : ∀ s, f (q s) = q' s := DFunLike.congr_fun
    (IsQuotientMap.lift_comp (f := q) (isQuotientMap h) q' fun s t => (key s t).1)
  have hg : ∀ s, g (q' s) = q s := DFunLike.congr_fun
    (IsQuotientMap.lift_comp (f := q') (isQuotientMap h') q fun s t => (key s t).2)
  exact ⟨⟨⟨f, g, (isQuotientMap h).surjective.forall.2 fun s => by
    exact (congrArg g (hf s)).trans (hg s), (isQuotientMap h').surjective.forall.2 fun s => by
    exact (congrArg f (hg s)).trans (hf s)⟩, f.continuous, g.continuous⟩,
    fun x => hf (Sum.inl x), fun y => hf (Sum.inr y)⟩

/-- At no points the sum is the disjoint union. -/
theorem isSumAtPoints_sum [IsEmpty ι] :
    IsSumAtPoints i₁ i₂ (fun x => (Sum.inl x.1 : M ⊕ N)) fun y => Sum.inr y.1 :=
  ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    IsOpenEmbedding.inl.comp
      (IsOpen.isOpenEmbedding_subtypeVal (by simp : IsOpen {x | ∀ k, x ≠ i₁ k 0})),
    IsOpenEmbedding.inr.comp
      (IsOpen.isOpenEmbedding_subtypeVal (by simp : IsOpen {y | ∀ k, y ≠ i₂ k 0})),
    eq_univ_of_forall fun s => s.casesOn (fun x => Or.inl ⟨⟨x, isEmptyElim⟩, rfl⟩)
      fun y => Or.inr ⟨⟨y, isEmptyElim⟩, rfl⟩,
    fun _ _ => ⟨fun h => (Sum.inl_ne_inr h).elim, fun ⟨k, _⟩ => isEmptyElim k⟩⟩

/-- At one or more points the sum is not the disjoint union of the punctured spaces, in positive
dimension. -/
theorem not_isSumAtPoints_sum [NeZero n] [Nonempty ι] :
    ¬ IsSumAtPoints i₁ i₂ Sum.inl Sum.inr := by
  intro h
  obtain ⟨k⟩ := ‹Nonempty ι›
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have hv' : inversion 0 1 v ≠ 0 := fun h0 => hv ((inversion_eq_center one_ne_zero).1 h0)
  have hy : ∀ l, i₂ k (inversion 0 1 v) ≠ i₂ l 0 := by
    intro l hl
    obtain rfl : k = l := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint_right k l hne) (mem_range_self _) ⟨0, hl.symm⟩
    exact hv' ((h.isOpenEmbedding_right k).injective hl)
  exact Sum.inl_ne_inr ((h.eq_iff ⟨i₁ k v, apply_ne_center h hv⟩ ⟨_, hy⟩).2 ⟨k, v, rfl, rfl⟩)

/-! ### Examples -/

/-- The connected sum of oriented manifolds is the sum at one point, with the orientations of both
manifolds. -/
theorem isConnectedSum_iff (X Y Z : TopManifold.OrientedManifold.{u} n) :
    TopManifold.IsConnectedSum X Y Z ↔
      ∃ (i₁ : EuclideanSpace ℝ (Fin n) → X.carrier) (i₂ : EuclideanSpace ℝ (Fin n) → Y.carrier)
        (j₁ : X.carrier → Z.carrier) (j₂ : Y.carrier → Z.carrier),
        IsSumAtPoints (fun _ : Unit => i₁) (fun _ => i₂) (fun x => j₁ x) (fun y => j₂ y) ∧
          X.orientation.PreservesOn Z.orientation j₁ {i₁ 0}ᶜ ∧
            Y.orientation.PreservesOn Z.orientation j₂ {i₂ 0}ᶜ := by
  have hinv : ∀ {v : EuclideanSpace ℝ (Fin n)}, v ≠ 0 → inversion 0 1 v ≠ 0 := fun hv h0 =>
    hv ((inversion_eq_center one_ne_zero).1 h0)
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
    refine ⟨i₁, i₂, j₁, j₂, ⟨fun _ => h₁, fun _ => h₂, fun _ _ h => (h rfl).elim,
      fun _ _ h => (h rfl).elim, ?_, ?_, ?_, fun x y => ⟨fun h => ?_, ?_⟩⟩, h₅, h₆⟩
    · exact h₃.comp (Homeomorph.subtype (.refl _) fun x => by simp).isOpenEmbedding
    · exact h₄.comp (Homeomorph.subtype (.refl _) fun x => by simp).isOpenEmbedding
    · refine eq_univ_of_forall fun z => ?_
      rcases (h₇.symm ▸ mem_univ z : z ∈ j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ) with
        ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨⟨x, fun _ => hx⟩, rfl⟩
      · exact Or.inr ⟨⟨y, fun _ => hy⟩, rfl⟩
    · have hz : j₁ x ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ := ⟨⟨x, x.2 (), rfl⟩, y, y.2 (), h.symm⟩
      rw [h₈] at hz
      obtain ⟨-, ⟨v, hv, rfl⟩, hvx⟩ := hz
      have hv1 : i₁ v ≠ i₁ 0 := fun h0 => hv (h₁.injective h0)
      have hv2 : i₂ (inversion 0 1 v) ≠ i₂ 0 := fun h0 => hinv hv (h₂.injective h0)
      refine ⟨(), v, congrArg Subtype.val (@h₃.injective ⟨x, x.2 ()⟩ ⟨_, hv1⟩ hvx.symm), ?_⟩
      exact congrArg Subtype.val (@h₄.injective ⟨y, y.2 ()⟩ ⟨_, hv2⟩
        (h.symm.trans (hvx.symm.trans (h₉ v hv))))
    · rintro ⟨-, v, hx, hy⟩
      have hv : v ≠ 0 := fun h0 => x.2 () (hx.trans (congrArg i₁ h0))
      exact (congrArg j₁ hx).trans ((h₉ v hv).trans (congrArg j₂ hy).symm)
  · rintro ⟨i₁, i₂, j₁, j₂, h, h₅, h₆⟩
    have hv1 : ∀ {v}, v ≠ 0 → i₁ v ≠ i₁ 0 := fun hv h0 =>
      hv ((h.isOpenEmbedding_left ()).injective h0)
    have hv2 : ∀ {v}, v ≠ 0 → i₂ (inversion 0 1 v) ≠ i₂ 0 := fun hv h0 =>
      hinv hv ((h.isOpenEmbedding_right ()).injective h0)
    have hv3 : ∀ {v}, v ≠ 0 → j₁ (i₁ v) = j₂ (i₂ (inversion 0 1 v)) := fun {v} hv =>
      (h.eq_iff ⟨i₁ v, fun _ => hv1 hv⟩ ⟨_, fun _ => hv2 hv⟩).2 ⟨(), v, rfl, rfl⟩
    refine ⟨i₁, i₂, j₁, j₂, h.isOpenEmbedding_left (), h.isOpenEmbedding_right (), ?_, ?_, h₅, h₆,
      ?_, ?_, fun v hv => ?_⟩
    · exact h.isOpenEmbedding_inl.comp
        (Homeomorph.subtype (.refl _) fun x => by simp).isOpenEmbedding
    · exact h.isOpenEmbedding_inr.comp
        (Homeomorph.subtype (.refl _) fun x => by simp).isOpenEmbedding
    · refine eq_univ_of_forall fun z => ?_
      rcases (h.union_range.symm ▸ mem_univ z : z ∈ _ ∪ _) with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨x, x.2 (), rfl⟩
      · exact Or.inr ⟨y, y.2 (), rfl⟩
    · ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
        obtain ⟨-, v, hv, -⟩ := (h.eq_iff ⟨x, fun _ => hx⟩ ⟨y, fun _ => hy⟩).1 hyx.symm
        exact ⟨x, ⟨v, fun h0 => hx (hv.trans (congrArg i₁ h0)), hv.symm⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨⟨_, hv1 hv, rfl⟩, _, hv2 hv, (hv3 hv).symm⟩
    · exact hv3 hv

/-- The sum of a space and `m` copies of `ℝⁿ`, one for each of `m` points, is the punctured space.
-/
theorem isSumAtPoints_puncture {m : ℕ} {i : Fin m → EuclideanSpace ℝ (Fin n) → M}
    (h : ∀ k, IsOpenEmbedding (i k)) (hd : ∀ k l, k ≠ l → Disjoint (range (i k)) (range (i l))) :
    ∃ j : {y : Fin m × EuclideanSpace ℝ (Fin n) // ∀ k, y ≠ (k, 0)} → {x // ∀ k, x ≠ i k 0},
      (∀ y, (j y : M) = i y.1.1 (inversion 0 1 y.1.2)) ∧ IsSumAtPoints i Prod.mk id j := by
  have hi : IsOpenEmbedding fun y : Fin m × EuclideanSpace ℝ (Fin n) => i y.1 y.2 := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun k => (h k).continuous) (fun y z hyz => ?_)
      (isOpenMap_prod_of_discrete_left.2 fun k => (h k).isOpenMap)
    have hk : y.1 = z.1 := by
      by_contra hne
      exact disjoint_left.1 (hd _ _ hne) (mem_range_self y.2) ⟨z.2, hyz.symm⟩
    exact Prod.ext hk ((h z.1).injective (by rwa [hk] at hyz))
  let S := {y : Fin m × EuclideanSpace ℝ (Fin n) // ∀ k, y ≠ (k, 0)}
  have h0 : ∀ y : S, y.1.2 ≠ 0 := fun y hy => y.2 y.1.1 (Prod.ext rfl hy)
  let e : S → S := fun y => ⟨(y.1.1, inversion 0 1 y.1.2), fun k hk =>
    h0 y ((inversion_eq_center one_ne_zero).1 (congrArg Prod.snd hk))⟩
  have hc : Continuous e := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_const.inversion continuous_const (continuous_snd.comp continuous_subtype_val)
      h0)).subtype_mk _
  have he : Function.Involutive e := fun y =>
    Subtype.ext (Prod.ext rfl (inversion_inversion _ one_ne_zero _))
  have hS : IsOpen {y : Fin m × EuclideanSpace ℝ (Fin n) | ∀ k, y ≠ (k, 0)} := by
    have hs : {y : Fin m × EuclideanSpace ℝ (Fin n) | ∀ k, y ≠ (k, 0)} = Prod.snd ⁻¹' {0}ᶜ :=
      ext fun y => ⟨fun hy h0 => hy y.1 (Prod.ext rfl h0), fun hy k hk =>
        hy (congrArg Prod.snd hk)⟩
    exact hs ▸ isOpen_compl_singleton.preimage continuous_snd
  have hF := (hi.comp hS.isOpenEmbedding_subtypeVal).comp
    (Homeomorph.mk he.toPerm hc hc).isOpenEmbedding
  have hd' : ∀ k l : Fin m, k ≠ l →
      Disjoint (range (Prod.mk (β := EuclideanSpace ℝ (Fin n)) k)) (range (Prod.mk l)) :=
    fun k l hkl => disjoint_left.2 fun _ ⟨v, hv⟩ ⟨w, hw⟩ =>
      hkl (congrArg Prod.fst (hv.trans hw.symm))
  refine ⟨fun y => ⟨i y.1.1 (inversion 0 1 y.1.2), fun k hk =>
      (e y).2 k (hi.injective (a₁ := (e y).1) (a₂ := (k, 0)) hk)⟩, fun y => rfl,
    h, fun k => ?_, hd, hd', .id, ?_, eq_univ_of_forall fun z => Or.inl ⟨z, rfl⟩,
    fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · refine .of_continuous_injective_isOpenMap (by fun_prop) (Prod.mk_right_injective k)
      fun U hU => ?_
    rw [← singleton_prod]
    exact (isOpen_discrete _).prod hU
  · exact ⟨hF.isEmbedding.codRestrict {x | ∀ k, x ≠ i k 0} _, _, hF.isOpen_range, ext fun x =>
      ⟨fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩, fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩⟩⟩
  · exact ⟨y.1.1, inversion 0 1 y.1.2, congrArg Subtype.val hxy,
      Prod.ext rfl (inversion_inversion _ one_ne_zero _).symm⟩
  · rintro ⟨k, v, hx, hy⟩
    refine Subtype.ext (hx.trans ?_)
    simp [hy, inversion_inversion]

end Published3.SumAtPointsSanity
