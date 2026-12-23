/-
The boundary of a combinatorial manifold is a piecewise linear invariant.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.AdjacentVolumes
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Invariance of the boundary

The space of the boundary of a combinatorial manifold with boundary is unchanged by subdivision,
and piecewise affine bijections of such manifolds carry boundary onto boundary.

## Main results

* `HandleCalculus.space_boundary_of_subdivision`: subdivisions.
* `HandleCalculus.image_space_boundary_of_faces`, `HandleCalculus.image_space_boundary`:
  simplicial isomorphisms and piecewise affine bijections.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation
open Canon Canon.Ends Filter Topology Matrix

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {m : ℕ} {T T₁ : SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- From a point of an open simplex one may move a little in every direction of its plane. -/
theorem eventually_mem_convexHull {r : Finset E} {z : E} (hz : z ∈ openFace r) {v : E → ℝ}
    (hv : ∑ x ∈ r, v x = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 - t) • z + t • ∑ x ∈ r, v x • x ∈ convexHull ℝ (r : Set E) := by
  obtain ⟨w, hw, hw1, rfl⟩ := hz
  have : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ r, 0 < (1 - t) * w x + t * v x := by
    refine (Finset.eventually_all r).2 fun x hx ↦ ?_
    have hc : ContinuousAt (fun t : ℝ ↦ (1 - t) * w x + t * v x) 0 := by fun_prop
    exact hc.eventually_mem (isOpen_Ioi.mem_nhds (by simpa using hw x hx))
  filter_upwards [nhdsWithin_le_nhds this] with t ht
  refine Finset.mem_convexHull'.2 ⟨fun x ↦ (1 - t) * w x + t * v x, fun x hx ↦ (ht x hx).le, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hv]
    ring
  · simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- Near the middle of a free facet the space is its top simplex. -/
theorem exists_nhds_free (hT : T.IsCombinatorialManifoldWithBoundary (m + 1)) {h w : Finset E}
    (hh : h ∈ T.faces) (hhc : h.card = m + 1) {z : E} (hz : z ∈ openFace h) (hhw : h ⊆ w)
    (huniq : ∀ r ∈ T.faces, h ⊆ r → r.card = m + 2 → r = w) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ T.space ∩ U ⊆ convexHull ℝ (w : Set E) := by
  obtain ⟨U, hU, hzU, hU'⟩ := exists_star_nhds hT.1 hh hz
  refine ⟨U, hU, hzU, fun y hy ↦ ?_⟩
  obtain ⟨r, hr, hhr, hyr⟩ := hU' y hy
  refine convexHull_mono (Finset.coe_subset.2 ?_) (openFace_subset_convexHull r hyr)
  have := card_le_of_isCombinatorialManifoldWithBoundary hT hr
  rcases (Finset.card_le_card hhr).eq_or_lt with he | hlt
  · rwa [← Finset.eq_of_subset_of_card_le hhr he.ge]
  · exact (huniq r hr hhr (by omega)).le

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An ordered listing of a simplex with its first point given. -/
theorem exists_listing {s : Finset E} {n : ℕ} (hs : s.card = n) :
    ∃ k : Fin n → E, Function.Injective k ∧ Finset.univ.image k = s := by
  let e := s.equivFinOfCardEq hs
  have hinj : Function.Injective fun i ↦ (e.symm i : E) :=
    Subtype.val_injective.comp e.symm.injective
  exact ⟨_, hinj, Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ ↦ (e.symm i).2)
    (by rw [Finset.card_image_of_injective _ hinj]; simp [hs])⟩

/-- The free facets of a subdivision are the facets inside the free facets. -/
private theorem free_iff (hT : T.IsCombinatorialManifoldWithBoundary (m + 1))
    (hT₁ : T₁.IsCombinatorialManifoldWithBoundary (m + 1)) (hsub : IsSubdivision T₁ T)
    {h : Finset E} (hh : h ∈ T₁.faces) (hhc : h.card = m + 1) :
    (∃! w, w ∈ T₁.faces ∧ h ⊆ w ∧ w.card = m + 2) ↔
      ∃ u ∈ T.faces, u.card = m + 1 ∧ (∃! w, w ∈ T.faces ∧ u ⊆ w ∧ w.card = m + 2) ∧
        openFace h ⊆ openFace u := by
  obtain ⟨r, hr, hhr⟩ := hsub.exists_openFace_subset hh
  obtain ⟨z, hz⟩ := openFace_nonempty (T₁.nonempty_of_mem_faces hh)
  have hrc : m + 1 ≤ r.card := hhc ▸ Canon.card_le_of_openFace_subset (T₁.indep hh) hhr
  have hspace : ∀ {y}, y ∈ T₁.space ↔ y ∈ T.space := fun {y} ↦ by rw [hsub.space_eq]
  constructor
  · rintro ⟨w, ⟨hw, hhw, hwc⟩, huniq⟩
    obtain ⟨U, hU, hzU, hUw⟩ := exists_nhds_free hT₁ hh hhc hz hhw
      fun s hs hhs hsc ↦ huniq s ⟨hs, hhs, hsc⟩
    obtain ⟨a, haw, hah⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show h.card < w.card by omega)
    obtain ⟨R, hR, hwR⟩ := hsub.exists_face w hw
    have hnear : ∀ y, ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 - t) • z + t • y ∈ U := fun y ↦ by
      have hc : ContinuousAt (fun t : ℝ ↦ (1 - t) • z + t • y) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hc.eventually_mem (hU.mem_nhds (by simpa using hzU)))
    have hrle := card_le_of_isCombinatorialManifoldWithBoundary hT hr
    rcases hrc.eq_or_lt with hrc' | hrlt
    · -- inside a facet, which then is free
      refine ⟨r, hr, hrc'.symm, ?_, hhr⟩
      obtain ⟨R', hR', hrR', hR'c⟩ := exists_topFace hT hr
      refine ⟨R', ⟨hR', hrR', hR'c⟩, fun S ⟨hS, hrS, hSc⟩ ↦ ?_⟩
      have key : ∀ S ∈ T.faces, r ⊆ S → S.card = m + 2 → S ⊆ R := by
        intro S hS hrS hSc
        obtain ⟨x, hxS, hxr⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show r.card < S.card by omega)
        have hS' : insert x r = S := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hxS hrS) (by rw [Finset.card_insert_of_notMem hxr]; omega)
        obtain ⟨t, ⟨ht0, ht1⟩, htU⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
          (hnear x)).exists
        have hmem : (1 - t) • z + t • x ∈ openFace S := by
          obtain ⟨v, hv, hv1, hvz⟩ := hhr hz
          refine hS' ▸ ⟨fun y ↦ if y = x then t else (1 - t) * v y, fun y hy ↦ ?_, ?_, ?_⟩
          · rcases Finset.mem_insert.1 hy with rfl | hy
            · simpa using ht0
            · simp only
              rw [if_neg (fun e : y = x ↦ hxr (e ▸ hy))]
              exact mul_pos (by linarith) (hv y hy)
          · rw [Finset.sum_insert hxr, if_pos rfl, Finset.sum_congr rfl fun y hy ↦
              if_neg (fun e : y = x ↦ hxr (e ▸ hy)), ← Finset.mul_sum, hv1]
            ring
          · rw [Finset.sum_insert hxr]
            simp only [if_true]
            rw [Finset.sum_congr rfl fun y hy ↦ by
              rw [if_neg (fun e : y = x ↦ hxr (e ▸ hy)), mul_smul], ← Finset.smul_sum, hvz,
              add_comm]
        exact face_subset_of_mem hS hR hmem (convexHull_min hwR (convex_convexHull ℝ _)
          (hUw ⟨hspace.2 (openFace_subset_space hS hmem), htU⟩))
      have hRc := card_le_of_isCombinatorialManifoldWithBoundary hT hR
      have h1 := key S hS hrS hSc
      have h2 := key R' hR' hrR' hR'c
      rw [Finset.eq_of_subset_of_card_le h1 (by omega),
        Finset.eq_of_subset_of_card_le h2 (by omega)]
    · -- inside a top simplex a facet is not free
      exfalso
      obtain ⟨v, hv, hv1, hvz⟩ := hhr hz
      have hwr : ∀ y ∈ w, y ∈ convexHull ℝ (r : Set E) := by
        intro y hy
        have hrR : r ⊆ R := face_subset_of_mem hr hR (hhr hz) (convexHull_min hwR
          (convex_convexHull ℝ _) (convexHull_mono (Finset.coe_subset.2 hhw)
            (openFace_subset_convexHull h hz)))
        have hRc := card_le_of_isCombinatorialManifoldWithBoundary hT hR
        rw [Finset.eq_of_subset_of_card_le hrR (by omega)]
        exact hwR hy
      obtain ⟨va, -, hva1, hvaa⟩ := Finset.mem_convexHull'.1 (hwr a haw)
      have hsum : ∑ x ∈ r, (2 * v x - va x) = 1 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hv1, hva1]; norm_num
      have hy : ∑ x ∈ r, (2 * v x - va x) • x = (2 : ℝ) • z - a := by
        simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hvz, hvaa]
      obtain ⟨t, ⟨ht0, -⟩, htr, htU⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
        ((eventually_mem_convexHull (hhr hz) hsum).and (hnear _))).exists
      have hx := hUw ⟨hspace.2 (T.convexHull_subset_space hr htr), htU⟩
      rw [hy] at hx
      obtain ⟨q, hq0, hq1, hqx⟩ := Finset.mem_convexHull'.1 hx
      obtain ⟨p, hp, hp1, hpz⟩ := hz
      have hw' : insert a h = w := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset haw hhw) (by rw [Finset.card_insert_of_notMem hah]; omega)
      have := weights_unique (T₁.indep hw) (w := q)
        (w' := fun y ↦ if y = a then -t else (1 + t) * p y)
        (by
          rw [hq1, ← hw', Finset.sum_insert hah, if_pos rfl, Finset.sum_congr rfl fun y hy ↦
            if_neg (fun e : y = a ↦ hah (e ▸ hy)), ← Finset.mul_sum, hp1]
          ring)
        (by
          rw [hqx, ← hw', Finset.sum_insert hah, if_pos rfl, Finset.sum_congr rfl fun y hy ↦ by
            rw [if_neg (fun e : y = a ↦ hah (e ▸ hy)), mul_smul], ← Finset.smul_sum, hpz]
          module) a haw
      rw [if_pos rfl] at this
      linarith [hq0 a haw]
  · rintro ⟨u, hu, huc, ⟨S, ⟨hS, huS, hSc⟩, huniq⟩, hhu⟩
    obtain ⟨w, hw, hhw, hwc⟩ := exists_topFace hT₁ hh
    refine ⟨w, ⟨hw, hhw, hwc⟩, fun w' ⟨hw', hhw', hw'c⟩ ↦ ?_⟩
    by_contra hne
    obtain ⟨k, hk, hkimg⟩ := exists_listing huc
    obtain ⟨l, hl, hlimg⟩ := exists_listing hhc
    obtain ⟨s, hsS, hsu⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show u.card < S.card by omega)
    have hsk : Function.Injective (Fin.cons s k : Fin (m + 2) → E) :=
      Fin.cons_injective_iff.2 ⟨by
        rintro ⟨i, rfl⟩
        exact hsu (hkimg ▸ Finset.mem_image_of_mem k (Finset.mem_univ i)), hk⟩
    have hskimg : Finset.univ.image (Fin.cons s k : Fin (m + 2) → E) = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ ↦
        Fin.cases (by simpa using hsS) (fun j ↦ by
          simpa using huS (hkimg ▸ Finset.mem_image_of_mem k (Finset.mem_univ j))) i)
        (by rw [Finset.card_image_of_injective _ hsk, Finset.card_fin]; omega)
    have hskf : T.IsOrderedFace (Fin.cons s k : Fin (m + 2) → E) := ⟨hsk, hskimg.symm ▸ hS⟩
    obtain ⟨P, -, hP1, hP⟩ := exists_coords k (p := l) fun i ↦ by
      rw [hkimg]
      exact convexHull_subset_of_openFace_subset hhu (subset_convexHull ℝ _
        (hlimg ▸ Finset.mem_image_of_mem l (Finset.mem_univ i)))
    have key : ∀ x, (∃ r ∈ T₁.faces, r.card = m + 2 ∧ h ⊆ r ∧ x ∈ r ∧ x ∉ h) →
        T₁.IsOrderedFace (Fin.cons x l : Fin (m + 2) → E) ∧
          ∃ (α : ℝ) (p : Fin (m + 1) → ℝ), 0 < α ∧ α + ∑ j, p j = 1 ∧
            x = α • s + ∑ j, p j • k j := by
      rintro x ⟨r', hr', hr'c, hhr', hxr', hxh⟩
      have hinj : Function.Injective (Fin.cons x l : Fin (m + 2) → E) :=
        Fin.cons_injective_iff.2 ⟨by
          rintro ⟨i, rfl⟩
          exact hxh (hlimg ▸ Finset.mem_image_of_mem l (Finset.mem_univ i)), hl⟩
      have himg : Finset.univ.image (Fin.cons x l : Fin (m + 2) → E) = r' :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ ↦
          Fin.cases (by simpa using hxr') (fun j ↦ by
            simpa using hhr' (hlimg ▸ Finset.mem_image_of_mem l (Finset.mem_univ j))) i)
          (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]; omega)
      refine ⟨⟨hinj, himg.symm ▸ hr'⟩, ?_⟩
      obtain ⟨R, hR, hr'R⟩ := hsub.exists_face r' hr'
      have huR : u ⊆ R := face_subset_of_mem hu hR (hhu hz) (convexHull_min hr'R
        (convex_convexHull ℝ _) (convexHull_mono (Finset.coe_subset.2 hhr')
          (openFace_subset_convexHull h hz)))
      have hRc : R.card = m + 2 := le_antisymm
        (card_le_of_isCombinatorialManifoldWithBoundary hT hR)
        (hr'c ▸ card_le_of_cover (finite_singleton R) (fun _ e ↦ by rw [e]) (T₁.indep hr')
          (by simpa using convexHull_min hr'R (convex_convexHull ℝ _)))
      obtain rfl := huniq R ⟨hR, huR, hRc⟩
      obtain ⟨M, hM0, hM1, hM⟩ := exists_coords (Fin.cons s k : Fin (m + 2) → E) (p := (Fin.cons x l : Fin (m + 2) → E))
        fun i ↦ by
        rw [hskimg]
        exact convexHull_min hr'R (convex_convexHull ℝ _) (subset_convexHull ℝ _
          (Finset.mem_coe.2 (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      have hMx := hM 0
      rw [Fin.sum_univ_succ] at hMx
      refine ⟨M 0 0, fun j ↦ M 0 j.succ, (hM0 0 0).lt_of_ne fun h0 ↦ ?_,
        by rw [← Fin.sum_univ_succ]; exact hM1 0, by simpa using hMx⟩
      refine det_ne_zero hM1 hM (affineIndependent_of_isOrderedFace'
        (⟨hinj, himg.symm ▸ hr'⟩ : T₁.IsOrderedFace _)) ?_
      refine det_eq_zero_of_column_eq_zero 0 (Fin.cases h0.symm fun i ↦ ?_)
      have := congrFun (weights_eq (affineIndependent_of_isOrderedFace' hskf) (w := M i.succ)
        (v := Fin.cons 0 (P i)) (by rw [hM1, Fin.sum_cons, hP1, zero_add]) (by
          rw [← hM i.succ, Fin.cons_succ, hP i, Fin.sum_univ_succ (n := m + 1)]
          simp)) 0
      simpa using this
    obtain ⟨a, haw, hah⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show h.card < w.card by omega)
    obtain ⟨b, hbw, hbh⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show h.card < w'.card by omega)
    obtain ⟨hfa, α, p, hα, hp1, hpa⟩ := key a ⟨w, hw, hwc, hhw, haw, hah⟩
    obtain ⟨hfb, β, q, hβ, hq1, hqb⟩ := key b ⟨w', hw', hw'c, hhw', hbw, hbh⟩
    have hab : a ≠ b := fun e ↦ hne <| by
      rw [← Finset.eq_of_subset_of_card_le (Finset.insert_subset haw hhw)
          (by rw [Finset.card_insert_of_notMem hah]; omega),
        ← Finset.eq_of_subset_of_card_le (Finset.insert_subset hbw hhw')
          (by rw [Finset.card_insert_of_notMem hbh]; omega), e]
    have hli : AffineIndependent ℝ l :=
      affineIndependent_of_isOrderedFace' (K := T₁) ⟨hl, hlimg.symm ▸ hh⟩
    have hPdet : P.det ≠ 0 := det_ne_zero hP1 hP hli
    set R : Fin (m + 1) → ℝ := fun j ↦ q j - β / α * p j with hR
    set γ : Fin (m + 1) → ℝ := R ᵥ* P⁻¹ with hγ
    have hγP : γ ᵥ* P = R := by
      rw [hγ, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hPdet), vecMul_one]
    have hγ1 : ∑ j, γ j = 1 - β / α := by
      have h1 : ∑ j, R j = ∑ j, γ j := by
        rw [← hγP]
        simp only [vecMul, dotProduct]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, hP1]
      rw [← h1, hR]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show ∑ j, q j = 1 - β by linarith, show ∑ j, p j = 1 - α by linarith]
      field_simp
      ring
    have hb : b = (β / α) • a + ∑ j, γ j • l j := by
      have h1 : ∑ j, γ j • l j = ∑ j, R j • k j := by
        rw [← hγP]
        simp only [hP, vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, mul_smul]
        exact Finset.sum_comm
      rw [h1, hqb, hpa, hR]
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [smul_add, smul_smul, div_mul_cancel₀ β hα.ne']
      abel
    have := opposite_sides hfa hfb hab (α := Fin.cons (β / α) γ)
      (by simp [hγ1]) (by simpa using hb)
    simp only [Fin.cons_zero] at this
    linarith [div_pos hβ hα]

/-- **A subdivision has the same boundary.** -/
theorem space_boundary_of_subdivision (hT : T.IsCombinatorialManifoldWithBoundary (m + 1))
    (hT₁ : T₁.IsCombinatorialManifoldWithBoundary (m + 1)) (hsub : IsSubdivision T₁ T) :
    (T₁.boundary (m + 1)).space = (T.boundary (m + 1)).space := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, ⟨-, h, hh, hsh, hhc, hfree⟩, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨u, hu, huc, hufree, hhu⟩ := (free_iff hT hT₁ hsub hh hhc).1 hfree
    exact mem_space_iff.2 ⟨u, ⟨hu, u, hu, subset_rfl, huc, hufree⟩,
      convexHull_subset_of_openFace_subset hhu (convexHull_mono (Finset.coe_subset.2 hsh) hxs)⟩
  · intro x hx
    obtain ⟨s, ⟨-, u, hu, hsu, huc, hufree⟩, hxs⟩ := mem_space_iff.1 hx
    have hxu := convexHull_mono (Finset.coe_subset.2 hsu) hxs
    have hclosed : IsClosed (T₁.boundary (m + 1)).space :=
      (hT₁.1.subset fun r hr ↦ hr.1).isClosed_biUnion fun r _ ↦ r.finite_toSet.isClosed_convexHull ℝ
    -- small simplices at `x` in the free facet meet the finer boundary
    obtain ⟨k, hk, hkimg⟩ := exists_listing huc
    have hki : AffineIndependent ℝ k :=
      affineIndependent_of_isOrderedFace' (K := T) ⟨hk, hkimg.symm ▸ hu⟩
    set C := {r ∈ T₁.faces | convexHull ℝ (r : Set E) ⊆ convexHull ℝ (u : Set E)} with hC
    have hCcov : convexHull ℝ (u : Set E) ⊆ ⋃ r ∈ C, convexHull ℝ (r : Set E) := fun y hy ↦ by
      obtain ⟨r, hr, hyr⟩ := Canon.exists_face_mem_openFace T₁
        (hsub.space_eq.symm ▸ T.convexHull_subset_space hu hy)
      obtain ⟨R, hR, hrR⟩ := hsub.exists_openFace_subset hr
      exact mem_iUnion₂.2 ⟨r, ⟨hr, (convexHull_subset_of_openFace_subset hrR).trans
        (convexHull_mono (Finset.coe_subset.2 (face_subset_of_mem hR hu (hrR hyr) hy)))⟩,
        openFace_subset_convexHull r hyr⟩
    have hCc : ∀ r ∈ C, r.card ≤ m + 1 := fun r hr ↦
      card_le_of_cover (finite_singleton u) (by simp [huc]) (T₁.indep hr.1) (by simpa using hr.2)
    have hnear : ∀ ε > (0 : ℝ), ε < 1 →
        ∃ y ∈ (T₁.boundary (m + 1)).space, ‖y - x‖ ≤ ε * ∑ i, ‖k i - x‖ := by
      intro ε hε hε1
      let p : Fin (m + 1) → E := fun i ↦ (1 - ε) • x + ε • k i
      have hku : ∀ i, k i ∈ convexHull ℝ (u : Set E) := fun i ↦
        subset_convexHull ℝ _ (hkimg ▸ Finset.mem_image_of_mem k (Finset.mem_univ i))
      have hpu : ∀ i, p i ∈ convexHull ℝ (u : Set E) := fun i ↦
        convex_convexHull ℝ _ hxu (hku i) (by linarith) hε.le (by ring)
      have hpi : AffineIndependent ℝ p := by
        rw [affineIndependent_iff_of_fintype]
        intro w hw hw0
        rw [Finset.univ.weightedVSub_eq_linear_combination hw] at hw0
        refine fun i ↦ hki.eq_zero_of_sum_eq_zero hw ?_ i (Finset.mem_univ i)
        simp only [p, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, zero_smul,
          zero_add, smul_comm _ ε, ← Finset.smul_sum] at hw0
        exact (smul_eq_zero.1 hw0).resolve_left hε.ne'
      obtain ⟨r, hr, hrc, A, y, hA0, hA1, -, hy, hyi, hyr⟩ := exists_common_simplex
        (hT₁.1.subset fun r hr ↦ hr.1 : C.Finite) hCc hpi
        ((convexHull_min (range_subset_iff.2 hpu) (convex_convexHull ℝ _)).trans hCcov)
      obtain ⟨ρ, hρ, hrρ⟩ := hsub.exists_openFace_subset hr.1
      obtain ⟨z, hz⟩ := openFace_nonempty (T₁.nonempty_of_mem_faces hr.1)
      have hρu : ρ = u := Finset.eq_of_subset_of_card_le
        (face_subset_of_mem hρ hu (hrρ hz) (hr.2 (openFace_subset_convexHull r hz)))
        (huc.trans_le (hrc.ge.trans (Canon.card_le_of_openFace_subset (T₁.indep hr.1) hrρ)))
      refine ⟨y 0, mem_space_iff.2 ⟨r, ⟨hr.1, r, hr.1, subset_rfl, hrc,
        (free_iff hT hT₁ hsub hr.1 hrc).2 ⟨u, hu, huc, hufree, hρu ▸ hrρ⟩⟩, hyr 0⟩, ?_⟩
      have he : y 0 - x = ∑ j, A 0 j • (ε • (k j - x)) := by
        rw [hy 0]
        simp only [p, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_smul, hA1, sub_smul, one_smul]
        abel
      rw [he, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hle : A 0 j ≤ 1 := hA1 0 ▸ Finset.single_le_sum (fun l _ ↦ hA0 0 l) (Finset.mem_univ j)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hA0 0 j), Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_left (by positivity) hle
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    set D := ∑ i, ‖k i - x‖ with hD
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    obtain ⟨y, hy, hle⟩ := hnear (min (1 / 2) (δ / (D + 1))) (by positivity)
      ((min_le_left _ _).trans_lt (by norm_num))
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖y - x‖ ≤ min (1 / 2) (δ / (D + 1)) * D := hle
      _ ≤ δ / (D + 1) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD0
      _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] in
/-- A simplicial isomorphism carries boundary onto boundary. -/
theorem image_space_boundary_of_faces {S : SimplicialComplex ℝ E} {S' : SimplicialComplex ℝ F}
    {g : E → F} (hfaces : S'.faces = Finset.image g '' S.faces) (hinj : InjOn g S.space)
    (himage : ∀ s ∈ S.faces, g '' convexHull ℝ (s : Set E) =
      convexHull ℝ ((s.image g : Finset F) : Set F)) :
    g '' (S.boundary (m + 1)).space = (S'.boundary (m + 1)).space := by
  have hv : ∀ s ∈ S.faces, (s : Set E) ⊆ S.space := fun s hs ↦
    (subset_convexHull ℝ _).trans (S.convexHull_subset_space hs)
  have hcard : ∀ s ∈ S.faces, (s.image g).card = s.card := fun s hs ↦
    Finset.card_image_of_injOn (hinj.mono (hv s hs))
  have hmem : ∀ s ∈ S.faces, s.image g ∈ S'.faces := fun s hs ↦ hfaces ▸ ⟨s, hs, rfl⟩
  have hle : ∀ s ∈ S.faces, ∀ t ∈ S.faces, s.image g ⊆ t.image g → s ⊆ t := by
    intro s hs t ht h x hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem g hx))
    exact hinj (hv t ht hy) (hv s hs hx) he ▸ hy
  have hfree : ∀ h ∈ S.faces,
      ((∃! w, w ∈ S.faces ∧ h ⊆ w ∧ w.card = m + 2) ↔
        ∃! w, w ∈ S'.faces ∧ h.image g ⊆ w ∧ w.card = m + 2) := fun h hh ↦ by
    constructor
    · rintro ⟨w, ⟨hw, hhw, hwc⟩, huniq⟩
      refine ⟨w.image g, ⟨hmem w hw, Finset.image_subset_image hhw, hcard w hw ▸ hwc⟩, ?_⟩
      rintro v ⟨hv', hhv, hvc⟩
      obtain ⟨v₀, hv₀, rfl⟩ := (hfaces ▸ hv' : v ∈ Finset.image g '' S.faces)
      rw [huniq v₀ ⟨hv₀, hle h hh v₀ hv₀ hhv, hcard v₀ hv₀ ▸ hvc⟩]
    · rintro ⟨w, ⟨hw, hhw, hwc⟩, huniq⟩
      obtain ⟨w₀, hw₀, rfl⟩ := (hfaces ▸ hw : w ∈ Finset.image g '' S.faces)
      refine ⟨w₀, ⟨hw₀, hle h hh w₀ hw₀ hhw, hcard w₀ hw₀ ▸ hwc⟩, ?_⟩
      rintro v ⟨hv', hhv, hvc⟩
      have he := huniq (v.image g)
        ⟨hmem v hv', Finset.image_subset_image hhv, (hcard v hv').trans hvc⟩
      exact (hle v hv' w₀ hw₀ he.le).antisymm (hle w₀ hw₀ v hv' he.ge)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, ⟨hs, h, hh, hsh, hhc, hf⟩, hxs⟩ := mem_space_iff.1 hx
    exact mem_space_iff.2 ⟨s.image g, ⟨hmem s hs, h.image g, hmem h hh,
      Finset.image_subset_image hsh, (hcard h hh).trans hhc, (hfree h hh).1 hf⟩,
      himage s hs ▸ mem_image_of_mem g hxs⟩
  · intro hy
    obtain ⟨s, ⟨-, h, hh, hsh, hhc, hf⟩, hys⟩ := mem_space_iff.1 hy
    obtain ⟨h₀, hh₀, rfl⟩ := (hfaces ▸ hh : h ∈ Finset.image g '' S.faces)
    obtain ⟨x, hx, rfl⟩ :=
      (himage h₀ hh₀).symm ▸ convexHull_mono (Finset.coe_subset.2 hsh) hys
    exact ⟨x, mem_space_iff.2 ⟨h₀, ⟨hh₀, h₀, hh₀, subset_rfl, (hcard h₀ hh₀) ▸ hhc,
      (hfree h₀ hh₀).2 hf⟩, hx⟩, rfl⟩


/-- **Piecewise affine bijections carry boundary onto boundary.** -/
theorem image_space_boundary {K' : SimplicialComplex ℝ F}
    (hT : T.IsCombinatorialManifoldWithBoundary (m + 1))
    (hK' : K'.IsCombinatorialManifoldWithBoundary (m + 1)) {g : E → F}
    (hg : IsPiecewiseAffineBijOn g T.space K'.space) :
    g '' (T.boundary (m + 1)).space = (K'.boundary (m + 1)).space := by
  obtain ⟨S, S', hS, hS', hsub, hsub', hfaces, haff⟩ :=
    GluingSpines.exists_common_subdivisions hT.1 hK'.1 hg
  have hSm : S.IsCombinatorialManifoldWithBoundary (m + 1) :=
    isCombinatorialManifoldWithBoundary_of_bijOn hT hS (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hsub.space_eq ▸ bijOn_id _⟩
  have hS'm : S'.IsCombinatorialManifoldWithBoundary (m + 1) :=
    isCombinatorialManifoldWithBoundary_of_bijOn hK' hS' (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ F) _,
        hsub'.space_eq ▸ bijOn_id _⟩
  rw [← space_boundary_of_subdivision hT hSm hsub, ← space_boundary_of_subdivision hK' hS'm hsub']
  refine image_space_boundary_of_faces hfaces (hsub.space_eq ▸ hg.bijOn.injOn) fun s hs ↦ ?_
  obtain ⟨a, ha⟩ := haff s hs
  rw [ha.image_eq, Finset.coe_image, (ha.mono (subset_convexHull ℝ _)).image_eq]
  exact (a : E →ᵃ[ℝ] F).image_convexHull _

end HandleCalculus
