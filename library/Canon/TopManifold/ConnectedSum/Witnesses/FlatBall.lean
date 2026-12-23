/-
Locally flat balls in a manifold extend to coordinate balls.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.SubmanifoldBicollar

/-!
# Locally flat balls

The outside of a locally flat ball is a manifold whose boundary near the ball is a sphere.  A collar
of the sphere extends the ball to an open embedding of Euclidean space, so the tame balls of a
connected sum may be taken to be the locally flat ones.

Route: Connelly's proof of Brown's collaring theorem, as in
`Canon.Lemmas.TopManifold.BoundaryCollar`, for a compact boundary of a manifold which need not be
compact.

## Main results

* `TopManifold.exists_homeomorph_underGraph_of_isCompact`: segments below a compact boundary are
  absorbed.
* `TopManifold.exists_isOpenEmbedding_of_isSubmanifold`: a locally flat ball off the boundary
  extends to an open embedding of `ℝⁿ`.
* `TopManifold.isSubmanifold_image_closedBall`: the closed unit ball of a chart is locally flat.
-/

namespace TopManifold

open Set Topology Metric

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- **Absorption of segments over a compact boundary**: for a manifold with compact boundary the
union of `X × 0` with the segments of length one below the boundary points is homeomorphic to `X`,
the lower ends going to the boundary points. -/
theorem exists_homeomorph_underGraph_of_isCompact [NormalSpace X] (hX : IsTopologicalManifold n X)
    (hY : IsCompact (boundary n X)) :
    ∃ e : underGraph (boundary n X) (fun _ => -1) ≃ₜ X, ∀ y (hy : y ∈ boundary n X),
      e ⟨(y, -1), Or.inr ⟨hy, le_rfl, by norm_num⟩⟩ = y := by
  have : T2Space X := hX.t2Space
  have hsmall : ∀ x ∈ boundary n X, ∃ (B W C : Set X) (c : X × ℝ → X) (φ : C(X, ℝ)),
      IsCollarChart (boundary n X) B W C c ∧ (∀ z ∉ W, φ z = 0) ∧
      (∀ z, φ z ∈ Icc (0 : ℝ) 1) ∧ ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, φ z = 1 := by
    intro x hx
    obtain ⟨B, W, C, c, hW, hxW, h⟩ := exists_isCollarChart hX hx
    obtain ⟨U, hU, hxU, hUW⟩ := normal_exists_closure_subset isClosed_singleton hW
      (singleton_subset_iff.2 hxW)
    obtain ⟨φ, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl
      isClosed_closure (disjoint_compl_left.mono_right hUW)
    exact ⟨B, W, C, c, φ, h, fun z hz => h0 hz, h01, U, hU, singleton_subset_iff.1 hxU,
      fun z hz => h1 (subset_closure hz)⟩
  choose! B W C c φ hchart hφ0 hφ01 U hU hxU hφU using hsmall
  obtain ⟨t, htY, ht⟩ := hY.elim_nhds_subcover U fun x hx => (hU x hx).mem_nhds (hxU x hx)
  classical
  set w : Finset X → X → ℝ := fun s z => -max 0 (1 - ∑ i ∈ s, φ i z) with hw
  have hwc : ∀ s, Continuous (w s) := fun s => (continuous_const.max (continuous_const.sub
    (continuous_finsetSum _ fun i _ => (φ i).continuous))).neg
  have hw0 : ∀ s z, w s z ≤ 0 := fun s z => neg_nonpos.2 (le_max_left _ _)
  have hwe : w ∅ = fun _ => -1 := funext fun z => by simp [hw]
  have step : ∀ s ⊆ t, ∃ e : underGraph (boundary n X) (fun _ => -1) ≃ₜ
      underGraph (boundary n X) (w s), ∀ z : underGraph (boundary n X) (fun _ => -1),
        z.1.1 ∈ boundary n X → z.1.2 = -1 → (e z).1 = (z.1.1, w s z.1.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [hwe]
      exact ⟨Homeomorph.refl _, fun z _ hz => Prod.ext rfl hz⟩
    | insert i s his ih =>
      intro hst
      obtain ⟨e, he⟩ := ih fun j hj => hst (Finset.mem_insert_of_mem hj)
      have hi : i ∈ boundary n X := htY i (hst (Finset.mem_insert_self i s))
      obtain ⟨e', he', -⟩ := (hchart i hi).exists_homeomorph hY.isClosed (hwc s) (hwc (insert i s))
        (hw0 s) (hw0 _) fun y hy => by simp [hw, Finset.sum_insert his, hφ0 i hi y hy.2]
      refine ⟨e.trans e', fun z hzY hz => ?_⟩
      have h1 := he z hzY hz
      show (e' (e z)).1 = _
      rw [he' (e z) (by rw [h1]; exact hzY) (by rw [h1]), h1]
  obtain ⟨e, he⟩ := step t Finset.Subset.rfl
  have hwt : ∀ y ∈ boundary n X, w t y = 0 := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
    have h1 : 1 ≤ ∑ j ∈ t, φ j y := by
      rw [← hφU i (htY i hi) y hyi]
      exact Finset.single_le_sum (fun j hj => (hφ01 j (htY j hj) y).1) hi
    simp [hw, max_eq_left (sub_nonpos.2 h1)]
  have hflat : ∀ z ∈ underGraph (boundary n X) (w t), z.2 = 0 := by
    rintro z (hz | ⟨hzY, hz1, hz2⟩)
    · exact hz
    · rw [hwt _ hzY] at hz1
      exact le_antisymm hz2 hz1
  let p : underGraph (boundary n X) (w t) ≃ₜ X :=
    { toFun := fun z => z.1.1
      invFun := fun x => ⟨(x, 0), Or.inl rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl (hflat _ z.2).symm)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _ }
  exact ⟨e.trans p, fun y hy => congrArg Prod.fst (he ⟨(y, -1), _⟩ hy rfl)⟩

/-- **A flat ball extends to a coordinate ball**: an embedding of the closed unit ball in a manifold
without boundary whose image has a flat frontier extends to an open embedding of `ℝⁿ`. -/
theorem exists_isOpenEmbedding_of_flatSide {n : ℕ} {N : Type*} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N]
    (hN : ∀ x : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin (n + 1))), x ∈ φ.source)
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → N} (hφ : IsEmbedding φ)
    (h : ∀ x ∈ frontier (range φ), IsFlatSideAt n (range φ) x) :
    ∃ i : EuclideanSpace ℝ (Fin (n + 1)) → N, IsOpenEmbedding i ∧
      ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, i x = φ x := by
  choose chart hchart using hN
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N :=
    { atlas := range chart
      chartAt := chart
      mem_chart_source := hchart
      chart_mem_atlas := fun x => mem_range_self x }
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1))) N
  have hN : ∀ x : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin (n + 1))), x ∈ φ.source :=
    fun x => ⟨chart x, hchart x⟩
  set K := range φ with hK
  have hKc : IsCompact K := isCompact_range hφ.continuous
  -- the sphere goes to the frontier
  have hfr : ∀ x, φ x ∈ frontier K ↔ ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := fun x => by
    have h₁ := preimage_boundary (n := n + 1) hφ.toHomeomorph
    rw [boundary_of_flatSide hN h, boundary_closedBall] at h₁
    exact Set.ext_iff.1 h₁ x
  -- the outside, a manifold with compact boundary
  set Q : Set N := closure Kᶜ with hQ
  have hfrQ : frontier Q = frontier K :=
    Subset.antisymm (frontier_closure_subset.trans (frontier_compl K).subset) fun x hx =>
      (h x hx).closure_compl.mem_frontier
  have h' : ∀ x ∈ frontier Q, IsFlatSideAt n Q x := fun x hx => (h x (hfrQ ▸ hx)).closure_compl
  have hQm : IsTopologicalManifold (n + 1) Q := isTopologicalManifold_of_flatSide hN h'
  have hbQ : boundary (n + 1) Q = Subtype.val ⁻¹' frontier K := hfrQ ▸ boundary_of_flatSide hN h'
  have hbQc : IsCompact (boundary (n + 1) Q) := by
    rw [hbQ]
    exact isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_preimage
      (hKc.of_isClosed_subset isClosed_frontier hKc.isClosed.frontier_subset)
  obtain ⟨e, he⟩ := exists_homeomorph_underGraph_of_isCompact hQm hbQc
  have hfrQ' : ∀ {z}, z ∈ frontier K → z ∈ Q := fun hz => by
    rw [frontier_eq_closure_inter_closure] at hz
    exact hz.2
  let V := {x : EuclideanSpace ℝ (Fin (n + 1)) // 1 ≤ ‖x‖}
  have hV0 : ∀ x : V, 0 < ‖x.1‖ := fun x => one_pos.trans_le x.2
  have hu : ∀ x : V, ‖‖x.1‖⁻¹ • x.1‖ = 1 := fun x => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hV0 x).ne']
  let u : V → closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun x =>
    ⟨‖x.1‖⁻¹ • x.1, mem_closedBall_zero_iff.2 (hu x).le⟩
  have huc : Continuous u := ((continuous_subtype_val.norm.inv₀ fun x => (hV0 x).ne').smul
    continuous_subtype_val).subtype_mk _
  let w : V → underGraph (boundary (n + 1) Q) (fun _ => -1) := fun x =>
    ⟨(⟨φ (u x), hfrQ' ((hfr _).2 (hu x))⟩, -‖x.1‖⁻¹), Or.inr ⟨by rw [hbQ]; exact (hfr _).2 (hu x),
      neg_le_neg (inv_le_one_of_one_le₀ x.2), neg_nonpos.2 (inv_nonneg.2 (norm_nonneg _))⟩⟩
  have hwc : Continuous w := (((hφ.continuous.comp huc).subtype_mk _).prodMk
    (continuous_subtype_val.norm.inv₀ fun x => (hV0 x).ne').neg).subtype_mk _
  have hwi : Function.Injective w := fun x y hxy => by
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (congrArg Subtype.val hxy)
    have h3 := inv_injective (neg_injective h2)
    have h4 : ‖x.1‖⁻¹ • x.1 = ‖y.1‖⁻¹ • y.1 :=
      congrArg Subtype.val (hφ.injective (congrArg Subtype.val h1))
    rw [h3] at h4
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero (hV0 y).ne') h4)
  -- the two definitions agree on the sphere
  have hsph : ∀ (x : V) (hx : ‖x.1‖ = 1),
      (e (w x) : N) = φ ⟨x.1, mem_closedBall_zero_iff.2 hx.le⟩ := by
    intro x hx
    have hux : u x = ⟨x.1, mem_closedBall_zero_iff.2 hx.le⟩ := Subtype.ext (by simp [u, hx])
    have hb : (⟨φ (u x), hfrQ' ((hfr _).2 (hu x))⟩ : Q) ∈ boundary (n + 1) Q := by
      rw [hbQ]
      exact (hfr _).2 (hu x)
    have hw : w x = ⟨(⟨φ (u x), hfrQ' ((hfr _).2 (hu x))⟩, -1), Or.inr ⟨hb, le_rfl, by norm_num⟩⟩ :=
      Subtype.ext (Prod.ext rfl (by simp [w, hx]))
    rw [← hux, hw, he _ hb]
  -- a point of the outside in the ball lies on the sphere
  have hmeet : ∀ (x : V) y, (e (w x) : N) = φ y → ‖x.1‖ = 1 ∧ x.1 = y := by
    intro x y hxy
    have hy : ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := (hfr y).1 (by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure (mem_range_self y), hxy ▸ (e (w x)).2⟩)
    have hyx : (⟨y.1, hy.ge⟩ : V) = x :=
      hwi (e.injective (Subtype.ext ((hsph ⟨y.1, hy.ge⟩ hy).trans hxy.symm)))
    exact ⟨hyx ▸ hy, hyx ▸ rfl⟩
  classical
  let i : EuclideanSpace ℝ (Fin (n + 1)) → N := fun x =>
    if hx : ‖x‖ ≤ 1 then φ ⟨x, mem_closedBall_zero_iff.2 hx⟩ else e (w ⟨x, (not_le.1 hx).le⟩)
  have hi₁ : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, i x = φ x := fun x =>
    dif_pos (mem_closedBall_zero_iff.1 x.2)
  have hi₂ : ∀ x : V, i x.1 = e (w x) := fun x => by
    by_cases hx : ‖x.1‖ ≤ 1
    · exact (dif_pos hx).trans (hsph x (le_antisymm hx x.2)).symm
    · exact dif_neg hx
  have hic : Continuous i := by
    have c₁ : ContinuousOn i (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
      (hφ.continuous.congr fun x => (hi₁ x).symm)
    have c₂ : ContinuousOn i {x | 1 ≤ ‖x‖} := continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp (e.continuous.comp hwc)).congr fun x => (hi₂ x).symm)
    refine continuousOn_univ.1 ((c₁.union_of_isClosed c₂ isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)).mono fun x _ => ?_)
    exact (le_total ‖x‖ 1).imp mem_closedBall_zero_iff.2 id
  have hii : Function.Injective i := by
    intro x y hxy
    rcases le_total ‖x‖ 1 with hx | hx <;> rcases le_total ‖y‖ 1 with hy | hy
    · rw [hi₁ ⟨x, mem_closedBall_zero_iff.2 hx⟩, hi₁ ⟨y, mem_closedBall_zero_iff.2 hy⟩] at hxy
      exact congrArg Subtype.val (hφ.injective hxy)
    · rw [hi₁ ⟨x, mem_closedBall_zero_iff.2 hx⟩, hi₂ ⟨y, hy⟩] at hxy
      exact (hmeet ⟨y, hy⟩ ⟨x, _⟩ hxy.symm).2.symm
    · rw [hi₂ ⟨x, hx⟩, hi₁ ⟨y, mem_closedBall_zero_iff.2 hy⟩] at hxy
      exact (hmeet ⟨x, hx⟩ ⟨y, _⟩ hxy).2
    · rw [hi₂ ⟨x, hx⟩, hi₂ ⟨y, hy⟩] at hxy
      exact congrArg Subtype.val (hwi (e.injective (Subtype.ext hxy)))
  exact ⟨i, IsOpenEmbedding.of_continuous_injective_isOpenMap hic hii
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin (n + 1))) rfl
      continuous_id Function.injective_id (fun p => ⟨.refl _, mem_univ p⟩) hN hic hii), hi₁⟩

/-- **A locally flat ball off the boundary extends to a coordinate ball.** -/
theorem exists_isOpenEmbedding_of_isSubmanifold {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → M} (hφ : IsEmbedding φ)
    (h : IsSubmanifold n n (range φ)) (hb : ∀ x, φ x ∉ boundary n M) :
    ∃ i : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding i ∧
      ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, i x = φ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hW : IsOpen (boundary (m + 1) M)ᶜ := (isClosed_boundary_of_forall_exists_chart fun x =>
    h.1.exists_halfSpace_chart x).isOpen_compl
  set W := (boundary (m + 1) M)ᶜ
  have hv : IsOpenEmbedding (Subtype.val : W → M) := hW.isOpenEmbedding_subtypeVal
  have hWm : IsTopologicalManifold (m + 1) W := h.1.of_isOpen hW
  have hWb : boundary (m + 1) W = ∅ := by
    rw [boundary_subtype_of_isOpen hW]
    exact eq_empty_of_forall_notMem fun x hx => x.2 hx
  let ψ : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → W := fun x => ⟨φ x, hb x⟩
  have hψ : IsEmbedding ψ := hφ.codRestrict _ hb
  have hmem : ∀ y : W, y ∈ range ψ ↔ (y : M) ∈ range φ := fun y =>
    ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have hsub : IsSubmanifold (m + 1) (m + 1) (range ψ) := by
    refine ⟨hWm, le_rfl, fun x hx => ?_⟩
    have : Nonempty W := ⟨x⟩
    let e := hv.toOpenPartialHomeomorph (Subtype.val : W → M)
    have key : ∀ (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))) (T : Set _),
        x.1 ∈ Φ.source → Φ '' (Φ.source ∩ range φ) = Φ.target ∩ T → x ∈ (e.trans Φ).source ∧
          (e.trans Φ) '' ((e.trans Φ).source ∩ range ψ) = (e.trans Φ).target ∩ T := by
      intro Φ T hxΦ hΦ
      refine ⟨by simpa [e] using hxΦ, image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
      rw [hmem]
      exact mem_iff_of_image_source_inter_eq Φ hΦ (by simpa [e] using hy)
    rcases h.2.2 x.1 ((hmem x).1 hx) with
      ⟨Φ, hxΦ, hΦ⟩ | ⟨_, ⟨-, Φ, hxΦ, h0, -⟩ | ⟨hk, Φ, hxΦ, h0, hΦ⟩⟩
    · exact Or.inl ⟨_, key Φ _ hxΦ hΦ⟩
    · exact absurd (show x.1 ∈ boundary (m + 1) M from ⟨Φ, hxΦ, h0⟩) x.2
    · exact Or.inr ⟨inferInstance, Or.inr ⟨hk, _, (key Φ _ hxΦ hΦ).1, h0, (key Φ _ hxΦ hΦ).2⟩⟩
  have := hWm.t2Space
  have := hWm.secondCountableTopology
  obtain ⟨i, hi, hiφ⟩ := exists_isOpenEmbedding_of_flatSide (hWm.boundary_eq_empty_iff.1 hWb) hψ
    (hsub.isFlatSideAt hWb (isCompact_range hψ.continuous).isClosed)
  exact ⟨_, hv.comp hi, fun x => congrArg Subtype.val (hiφ x)⟩

/-- The closed unit ball of a chart is a submanifold. -/
theorem isSubmanifold_image_closedBall {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifold n M) {i : EuclideanSpace ℝ (Fin n) → M} (hi : IsOpenEmbedding i) :
    IsSubmanifold n n (i '' closedBall 0 1) := by
  refine ⟨hM, le_rfl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h := isSubmanifold_closedDisc (n := n) le_rfl
  have e : i ⁻¹' (i '' closedBall 0 1) =
      {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1 ∧ x ∈ coordPlane n n} := by
    rw [hi.injective.preimage_image, coordPlane_self]
    ext x
    simp
  rcases h.2.2 x ⟨mem_closedBall_zero_iff.1 hx, coordPlane_self n ▸ mem_univ x⟩ with h | ⟨hn, h | h⟩
  · exact Or.inl (HasFlatChartAt.of_isOpenEmbedding hi (e ▸ h))
  · exact Or.inr ⟨hn, Or.inl (HasBoundaryChartAt.of_isOpenEmbedding hi (e ▸ h))⟩
  · exact Or.inr ⟨hn, Or.inr (HasInteriorBoundaryChartAt.of_isOpenEmbedding hi (e ▸ h))⟩

end TopManifold
