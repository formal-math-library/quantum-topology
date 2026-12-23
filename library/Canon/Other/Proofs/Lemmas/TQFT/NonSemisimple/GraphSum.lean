import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# Ribbon graphs side by side

Ribbon graphs in two manifolds give one in their disjoint union: it covers the two images, its
coupons and strands are those of the two, and the free ends of the first come first.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  (T : EmbeddedRibbonGraph κ Coupon I M) (T' : EmbeddedRibbonGraph κ Coupon I M')

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ M'] in
lemma injective_mfderiv_inl (x : M) : Injective (mfderiv I I (@Sum.inl M M') x) := fun a b h ↦ by
  rw [mfderiv_sumInl (q := x) (p := Sum.inl x)] at h
  exact h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ M'] in
lemma injective_mfderiv_inr (x : M') : Injective (mfderiv I I (@Sum.inr M M') x) := fun a b h ↦ by
  rw [mfderiv_sumInr (q' := x)] at h
  exact h

/-- A ribbon graph in the first part of a disjoint union. -/
def mapInl : EmbeddedRibbonGraph κ Coupon I (M ⊕ M') :=
  T.map ContMDiff.inl Sum.inl_injective injective_mfderiv_inl

/-- A ribbon graph in the second part of a disjoint union. -/
def mapInr : EmbeddedRibbonGraph κ Coupon I (M ⊕ M') :=
  T'.map ContMDiff.inr Sum.inr_injective injective_mfderiv_inr

omit [FiniteDimensional ℝ E] in
lemma image_mapInl : (T.mapInl (M' := M')).image = Sum.inl '' T.image :=
  T.image_map _ _ _

omit [FiniteDimensional ℝ E] in
lemma image_mapInr : (T'.mapInr (M := M)).image = Sum.inr '' T'.image :=
  T'.image_map _ _ _

omit [FiniteDimensional ℝ E] in
lemma disjoint_image_mapInl_mapInr : Disjoint (T.mapInl (M' := M')).image T'.mapInr.image := by
  rw [image_mapInl, image_mapInr]
  exact disjoint_left.2 fun _ ⟨_, _, e⟩ ⟨_, _, e'⟩ ↦ Sum.inl_ne_inr (e.trans e'.symm)

/-- Two ribbon graphs side by side. -/
protected def disjointSum : EmbeddedRibbonGraph κ Coupon I (M ⊕ M') :=
  T.mapInl.union T'.mapInr (T.disjoint_image_mapInl_mapInr T')

/-- The strands of two graphs side by side are those of the two. -/
def strandEquiv : (T.disjointSum T').Strand ≃ T.Strand ⊕ T'.Strand :=
  (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)

omit [FiniteDimensional ℝ E] in
/-- A strand of two graphs side by side is a strand of one of them, carried into the union. -/
lemma strand_cases (e : (T.disjointSum T').Strand) :
    (∃ e₁ : T.Strand, T.strandEquiv T' e = Sum.inl e₁ ∧
      (T.disjointSum T').band e = T.mapInl.band e₁ ∧
      (T.disjointSum T').domain e = T.domain e₁ ∧
      (T.disjointSum T').strandColour e = T.strandColour e₁) ∨
    ∃ e₂ : T'.Strand, T.strandEquiv T' e = Sum.inr e₂ ∧
      (T.disjointSum T').band e = T'.mapInr.band e₂ ∧
      (T.disjointSum T').domain e = T'.domain e₂ ∧
      (T.disjointSum T').strandColour e = T'.strandColour e₂ := by
  rcases e with i | i
  · obtain ⟨i, rfl⟩ : ∃ j, finSumFinEquiv j = i := ⟨_, finSumFinEquiv.apply_symm_apply i⟩
    rcases i with i | i
    · exact .inl ⟨Sum.inl i, congrArg (fun j ↦ Equiv.sumSumSumComm _ _ _ _ (Sum.inl j))
          (finSumFinEquiv.symm_apply_apply (Sum.inl i)), Fin.append_left _ _ i, rfl,
        Fin.append_left _ _ i⟩
    · exact .inr ⟨Sum.inl i, congrArg (fun j ↦ Equiv.sumSumSumComm _ _ _ _ (Sum.inl j))
          (finSumFinEquiv.symm_apply_apply (Sum.inr i)), Fin.append_right _ _ i, rfl,
        Fin.append_right _ _ i⟩
  · obtain ⟨i, rfl⟩ : ∃ j, finSumFinEquiv j = i := ⟨_, finSumFinEquiv.apply_symm_apply i⟩
    rcases i with i | i
    · exact .inl ⟨Sum.inr i, congrArg (fun j ↦ Equiv.sumSumSumComm _ _ _ _ (Sum.inr j))
          (finSumFinEquiv.symm_apply_apply (Sum.inl i)),
        congrArg (Sum.elim T.mapInl.edge T'.mapInr.edge) (finSumFinEquiv.symm_apply_apply _), rfl,
        congrArg (Sum.elim T.edgeColour T'.edgeColour) (finSumFinEquiv.symm_apply_apply _)⟩
    · exact .inr ⟨Sum.inr i, congrArg (fun j ↦ Equiv.sumSumSumComm _ _ _ _ (Sum.inr j))
          (finSumFinEquiv.symm_apply_apply (Sum.inr i)),
        congrArg (Sum.elim T.mapInl.edge T'.mapInr.edge) (finSumFinEquiv.symm_apply_apply _), rfl,
        congrArg (Sum.elim T.edgeColour T'.edgeColour) (finSumFinEquiv.symm_apply_apply _)⟩

omit [FiniteDimensional ℝ E] in
/-- Every strand of one of two graphs is one of the two side by side. -/
lemma exists_strand_inl (e₁ : T.Strand) : ∃ e : (T.disjointSum T').Strand,
    (T.disjointSum T').band e = T.mapInl.band e₁ ∧
      (T.disjointSum T').domain e = T.domain e₁ ∧
      (T.disjointSum T').strandColour e = T.strandColour e₁ := by
  rcases T.strand_cases T' ((T.strandEquiv T').symm (Sum.inl e₁)) with
    ⟨e, h, hb⟩ | ⟨e, h, -⟩
  · rw [Equiv.apply_symm_apply] at h
    obtain rfl := Sum.inl_injective h
    exact ⟨_, hb⟩
  · rw [Equiv.apply_symm_apply] at h
    exact absurd h Sum.inl_ne_inr

omit [FiniteDimensional ℝ E] in
/-- Every strand of the second of two graphs is one of the two side by side. -/
lemma exists_strand_inr (e₂ : T'.Strand) : ∃ e : (T.disjointSum T').Strand,
    (T.disjointSum T').band e = T'.mapInr.band e₂ ∧
      (T.disjointSum T').domain e = T'.domain e₂ ∧
      (T.disjointSum T').strandColour e = T'.strandColour e₂ := by
  rcases T.strand_cases T' ((T.strandEquiv T').symm (Sum.inr e₂)) with
    ⟨e, h, -⟩ | ⟨e, h, hb⟩
  · rw [Equiv.apply_symm_apply] at h
    exact absurd h Sum.inr_ne_inl
  · rw [Equiv.apply_symm_apply] at h
    obtain rfl := Sum.inr_injective h
    exact ⟨_, hb⟩

omit [FiniteDimensional ℝ E] in
lemma curve_of_band {e : (T.disjointSum T').Strand} {e₁ : T.Strand}
    (h : (T.disjointSum T').band e = T.mapInl.band e₁) :
    (T.disjointSum T').curve e = Sum.inl ∘ T.curve e₁ :=
  funext fun t ↦ (congrArg Bundle.TotalSpace.proj (congrFun h t)).trans
    (T.curve_map _ _ _ e₁ t)

omit [FiniteDimensional ℝ E] in
lemma curve_of_band_inr {e : (T.disjointSum T').Strand} {e₂ : T'.Strand}
    (h : (T.disjointSum T').band e = T'.mapInr.band e₂) :
    (T.disjointSum T').curve e = Sum.inr ∘ T'.curve e₂ :=
  funext fun t ↦ (congrArg Bundle.TotalSpace.proj (congrFun h t)).trans
    (T'.curve_map _ _ _ e₂ t)

omit [FiniteDimensional ℝ E] in
/-- Two graphs side by side cover the two images. -/
lemma image_disjointSum :
    (T.disjointSum T').image = Sum.inl '' T.image ∪ Sum.inr '' T'.image := by
  apply Subset.antisymm
  · rintro x (hx | hx) <;> obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    · rcases T.strand_cases T' e with ⟨e₁, -, hb, hd, -⟩ | ⟨e₂, -, hb, hd, -⟩
      · exact .inl ⟨_, .inl (mem_iUnion.2 ⟨e₁, t, hd ▸ ht, rfl⟩),
          (congrFun (T.curve_of_band T' hb) t).symm⟩
      · exact .inr ⟨_, .inl (mem_iUnion.2 ⟨e₂, t, hd ▸ ht, rfl⟩),
          (congrFun (T.curve_of_band_inr T' hb) t).symm⟩
    · obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective e
      show Sum.elim T.mapInl.coupon T'.mapInr.coupon (finSumFinEquiv.symm (finSumFinEquiv c)) t ∈ _
      rw [Equiv.symm_apply_apply]
      rcases c with c | c
      exacts [.inl ⟨_, T.coupon_mem_image c ht, rfl⟩, .inr ⟨_, T'.coupon_mem_image c ht, rfl⟩]
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> rcases hx with hx | hx <;>
      obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    · obtain ⟨e', hb, hd, -⟩ := T.exists_strand_inl T' e
      exact .inl (mem_iUnion.2 ⟨e', t, hd ▸ ht, congrFun (T.curve_of_band T' hb) t⟩)
    · refine .inr (mem_iUnion.2 ⟨finSumFinEquiv (Sum.inl e), t, ht, ?_⟩)
      show Sum.elim T.mapInl.coupon T'.mapInr.coupon
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl e))) t = _
      rw [Equiv.symm_apply_apply]
      rfl
    · obtain ⟨e', hb, hd, -⟩ := T.exists_strand_inr T' e
      exact .inl (mem_iUnion.2 ⟨e', t, hd ▸ ht, congrFun (T.curve_of_band_inr T' hb) t⟩)
    · refine .inr (mem_iUnion.2 ⟨finSumFinEquiv (Sum.inr e), t, ht, ?_⟩)
      show Sum.elim T.mapInl.coupon T'.mapInr.coupon
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr e))) t = _
      rw [Equiv.symm_apply_apply]
      rfl

omit [FiniteDimensional ℝ E] in
/-- The coupons of two graphs side by side are those of the two. -/
lemma couponsAlong_disjointSum :
    (T.disjointSum T').couponsAlong id =
      T.couponsAlong Sum.inl ∪ T'.couponsAlong Sum.inr := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
    have h : ∀ d, d = c → ((Sum.elim T.mapInl.label T'.mapInr.label d,
        fun p : Icc (0 : ℝ × ℝ) 1 ↦ id (Sum.elim T.mapInl.coupon T'.mapInr.coupon d p)) :
        CouponLabel κ Coupon × _) ∈ T.couponsAlong Sum.inl ∪ T'.couponsAlong Sum.inr := by
      rintro d rfl
      rcases d with d | d
      exacts [.inl ⟨d, rfl⟩, .inr ⟨d, rfl⟩]
    exact h _ (finSumFinEquiv.symm_apply_apply c)
  · rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · refine ⟨finSumFinEquiv (Sum.inl c), ?_⟩
      show ((Sum.elim T.mapInl.label T'.mapInr.label (finSumFinEquiv.symm (finSumFinEquiv _)),
        fun p : Icc (0 : ℝ × ℝ) 1 ↦ id (Sum.elim T.mapInl.coupon T'.mapInr.coupon
          (finSumFinEquiv.symm (finSumFinEquiv _)) p)) : CouponLabel κ Coupon × _) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · refine ⟨finSumFinEquiv (Sum.inr c), ?_⟩
      show ((Sum.elim T.mapInl.label T'.mapInr.label (finSumFinEquiv.symm (finSumFinEquiv _)),
        fun p : Icc (0 : ℝ × ℝ) 1 ↦ id (Sum.elim T.mapInl.coupon T'.mapInr.coupon
          (finSumFinEquiv.symm (finSumFinEquiv _)) p)) : CouponLabel κ Coupon × _) = _
      rw [Equiv.symm_apply_apply]
      rfl

omit [FiniteDimensional ℝ E] in
lemma velocity_of_band {e : (T.disjointSum T').Strand} {e₁ : T.Strand}
    (hb : (T.disjointSum T').band e = T.mapInl.band e₁)
    (hd : (T.disjointSum T').domain e = T.domain e₁) {t : ℝ} (ht : t ∈ T.domain e₁) :
    (T.disjointSum T').velocity e t =
      mfderiv I I (@Sum.inl M M') (T.curve e₁ t) (T.velocity e₁ t) := by
  have h : (T.disjointSum T').curve e = T.mapInl.curve e₁ :=
    funext fun u ↦ congrArg Bundle.TotalSpace.proj (congrFun hb u)
  refine Eq.trans ?_ (T.velocity_map (M := M) (N := M ⊕ M') ContMDiff.inl Sum.inl_injective
    injective_mfderiv_inl e₁ ht)
  unfold velocity
  rw [h, hd]
  rfl

omit [FiniteDimensional ℝ E] in
lemma velocity_of_band_inr {e : (T.disjointSum T').Strand} {e₂ : T'.Strand}
    (hb : (T.disjointSum T').band e = T'.mapInr.band e₂)
    (hd : (T.disjointSum T').domain e = T'.domain e₂) {t : ℝ} (ht : t ∈ T'.domain e₂) :
    (T.disjointSum T').velocity e t =
      mfderiv I I (@Sum.inr M M') (T'.curve e₂ t) (T'.velocity e₂ t) := by
  have h : (T.disjointSum T').curve e = T'.mapInr.curve e₂ :=
    funext fun u ↦ congrArg Bundle.TotalSpace.proj (congrFun hb u)
  refine Eq.trans ?_ (T'.velocity_map (M := M') (N := M ⊕ M') ContMDiff.inr Sum.inr_injective
    injective_mfderiv_inr e₂ ht)
  unfold velocity
  rw [h, hd]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The strands of two graphs side by side, with their bands, are those of the two. -/
lemma strandsAlong_disjointSum :
    (T.disjointSum T').strandsAlong I id univ =
      T.strandsAlong I Sum.inl univ ∪ T'.strandsAlong I Sum.inr univ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨e, t, ht, -, rfl⟩
    rcases T.strand_cases T' e with ⟨e₁, -, hb, hd, hc⟩ | ⟨e₂, -, hb, hd, hc⟩
    · refine .inl ⟨e₁, t, hd ▸ ht, mem_univ _, ?_⟩
      simp only [differential, mfderiv_id, T.velocity_of_band T' hb hd (hd ▸ ht), hc, id]
      exact Prod.ext rfl (Prod.ext ((congrFun hb t).trans (T.band_map _ _ _ e₁ t)) rfl)
    · refine .inr ⟨e₂, t, hd ▸ ht, mem_univ _, ?_⟩
      simp only [differential, mfderiv_id, T.velocity_of_band_inr T' hb hd (hd ▸ ht), hc, id]
      exact Prod.ext rfl (Prod.ext ((congrFun hb t).trans (T'.band_map _ _ _ e₂ t)) rfl)
  · rintro _ (⟨e₁, t, ht, -, rfl⟩ | ⟨e₂, t, ht, -, rfl⟩)
    · obtain ⟨e, hb, hd, hc⟩ := T.exists_strand_inl T' e₁
      refine ⟨e, t, hd ▸ ht, mem_univ _, ?_⟩
      simp only [differential, mfderiv_id, T.velocity_of_band T' hb hd ht, hc, id]
      exact Prod.ext rfl (Prod.ext ((congrFun hb t).trans (T.band_map _ _ _ e₁ t)).symm rfl)
    · obtain ⟨e, hb, hd, hc⟩ := T.exists_strand_inr T' e₂
      refine ⟨e, t, hd ▸ ht, mem_univ _, ?_⟩
      simp only [differential, mfderiv_id, T.velocity_of_band_inr T' hb hd ht, hc, id]
      exact Prod.ext rfl (Prod.ext ((congrFun hb t).trans (T'.band_map _ _ _ e₂ t)).symm rfl)

end EmbeddedRibbonGraph

end Canon

end
