import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphSum

/-!
# Strands and coupons carried along composite maps

What a ribbon graph covers along a composite is the image of what it covers along the first map;
so two graphs side by side, carried along a map out of the disjoint union, cover what the two
cover along its restrictions.

## Main results

* `Canon.EmbeddedRibbonGraph.strandsAlong_disjointSum_sumElim`,
  `Canon.EmbeddedRibbonGraph.couponsAlong_disjointSum_sumElim`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P]

/-- What a strand covers, carried along a map. -/
def pushStrand (I : ModelWithCorners ℝ E H) (g : N → P) (q : κ × TangentBundle I N × Set E) :
    κ × TangentBundle I P × Set E :=
  (q.1, ⟨g q.2.1.proj, differential I I g q.2.1.proj q.2.1.2⟩,
    (fun v : E ↦ (differential I I g q.2.1.proj v : E)) '' q.2.2)

omit [FiniteDimensional ℝ E] in
theorem strandsAlong_comp (T : EmbeddedRibbonGraph κ Coupon I M) {f : M → N} {g : N → P}
    (hf : MDifferentiable I I f) (hg : MDifferentiable I I g) :
    T.strandsAlong I (g ∘ f) univ = pushStrand I g '' T.strandsAlong I f univ := by
  have key : ∀ e t, ((T.strandColour e,
      ⟨(g ∘ f) (T.curve e t), differential I I (g ∘ f) (T.curve e t) (T.band e t).2⟩,
      (fun a : ℝ ↦ a • differential I I (g ∘ f) (T.curve e t) (T.velocity e t)) '' Ioi 0) :
        κ × TangentBundle I P × Set E) = pushStrand I g (T.strandColour e,
      ⟨f (T.curve e t), differential I I f (T.curve e t) (T.band e t).2⟩,
      (fun a : ℝ ↦ a • differential I I f (T.curve e t) (T.velocity e t)) '' Ioi 0) := fun e t ↦ by
    rw [differential_comp (hg _) (hf _)]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show _ = (fun v : E ↦ (differential I I g (f (T.curve e t)) v : E)) '' _
    rw [image_image]
    refine image_congr fun a _ ↦ ?_
    exact ((differential I I g (f (T.curve e t))).map_smul a _).symm
  ext q
  constructor
  · rintro ⟨e, t, ht, -, rfl⟩
    exact ⟨_, ⟨e, t, ht, mem_univ _, rfl⟩, (key e t).symm⟩
  · rintro ⟨_, ⟨e, t, ht, -, rfl⟩, rfl⟩
    exact ⟨e, t, ht, mem_univ _, (key e t).symm⟩

omit [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace P]
  [ChartedSpace H P] in
theorem couponsAlong_comp (T : EmbeddedRibbonGraph κ Coupon I M) (f : M → N) (g : N → P) :
    T.couponsAlong (g ∘ f) = (fun c ↦ (c.1, g ∘ c.2)) '' T.couponsAlong f :=
  range_comp (fun c : CouponLabel κ Coupon × ((Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) → N) ↦
    (c.1, g ∘ c.2)) fun c ↦ (T.label c, fun p ↦ f (T.coupon c p))

omit [FiniteDimensional ℝ E] in
/-- Two graphs side by side along a map out of the union cover what each covers along it. -/
theorem strandsAlong_disjointSum_sumElim (T : EmbeddedRibbonGraph κ Coupon I M)
    (T' : EmbeddedRibbonGraph κ Coupon I M') {g : M ⊕ M' → P} (hg : MDifferentiable I I g) :
    (T.disjointSum T').strandsAlong I g univ =
      T.strandsAlong I (g ∘ Sum.inl) univ ∪ T'.strandsAlong I (g ∘ Sum.inr) univ := by
  rw [T.strandsAlong_comp (ContMDiff.inl.mdifferentiable one_ne_zero) hg,
    T'.strandsAlong_comp (ContMDiff.inr.mdifferentiable one_ne_zero) hg, ← image_union,
    ← T.strandsAlong_disjointSum T', ← (T.disjointSum T').strandsAlong_comp mdifferentiable_id hg]
  rfl

omit [FiniteDimensional ℝ E] [TopologicalSpace P] [ChartedSpace H P] in
/-- So do their coupons. -/
theorem couponsAlong_disjointSum_sumElim (T : EmbeddedRibbonGraph κ Coupon I M)
    (T' : EmbeddedRibbonGraph κ Coupon I M') (g : M ⊕ M' → P) :
    (T.disjointSum T').couponsAlong g =
      T.couponsAlong (g ∘ Sum.inl) ∪ T'.couponsAlong (g ∘ Sum.inr) := by
  rw [T.couponsAlong_comp Sum.inl g, T'.couponsAlong_comp Sum.inr g, ← image_union,
    ← T.couponsAlong_disjointSum T', ← (T.disjointSum T').couponsAlong_comp id g]
  rfl

end Canon.EmbeddedRibbonGraph

end
