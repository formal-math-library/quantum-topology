import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LocalBall
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.CoveringChains
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable

/-!
# Cellular chains in singular chains

Over the skeleton of dimension `n` of a finite CW complex, or of a covering of it, a chain of
degree `n` with boundary over the skeleton below is a combination of cells up to a boundary and a
chain over the skeleton below, and in another degree it is such a chain up to a boundary. The
coefficients of the cells are determined.
-/

noncomputable section

open Metric Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {E : Type} [TopologicalSpace E] {p : E → X} {n k : ℕ}

/-- The closed cell of a lift, in the part of the covering over its skeleton. -/
def liftedClosedBall (q : CellMapLift p n) :
    C(closedBall (0 : Fin n → ℝ) 1, skeletonOver p n) :=
  ⟨fun v ↦ ⟨q.2.1 v, mem_preimage.2 ((q.2.2 _).symm ▸ range_cellMap_subset q.1 ⟨v, rfl⟩)⟩,
    q.2.1.continuous.subtype_mk _⟩

omit [TopologicalSpace E] in
/-- The lifted centres avoid what lies over the lower skeleton. -/
theorem preimage_skeletonLT_subset_compl_liftedCenters (p : E → X) (k : ℕ) :
    Subtype.val ⁻¹' (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) ⊆
      (liftedCenters p k)ᶜ := by
  rintro y hy ⟨a, ha⟩
  exact cellMap_notMem_skeletonLT a (v := ⟨0, mem_closedBall_self zero_le_one⟩)
    (by simp) (show cellCenter k a ∈ _ from ha ▸ hy)

/-- The radial simplex of a lifted cell and its half agree away from the centres. -/
theorem isNullAway_liftedClosedBall_sub (hp : IsCoveringMap p) (q : CellMapLift p n) :
    IsNullAway (liftedCenters p n)
      (SingularSimplex.toChain ((liftedClosedBall q).comp (simplexToCube n)) -
        pushChain (liftedBall q) n (shrunkCubeSimplex n).toChain) := by
  have h := (isNullAway_sub_shrunkCubeSimplex n).pushChain (liftedClosedBall q)
    (B := liftedCenters p n) fun v hv ⟨a, ha⟩ ↦ hv (by
      obtain ⟨q', -, hq'⟩ := exists_cellMapLift_center hp a (e := q.2.1 v) ha.symm
      exact (eq_of_cellMapLift_eq hp (v' := ⟨0, mem_closedBall_self zero_le_one⟩) (by simp)
        hq'.symm).2)
  rw [map_sub, pushChain_toChain, ← pushChain_comp] at h
  exact h

/-- The boundary of a lifted cell lies over the skeleton below. -/
theorem d_toChain_liftedClosedBall_mem (q : CellMapLift p n) :
    (singularChainComplex (skeletonOver p n)).d n (n - 1)
        (SingularSimplex.toChain ((liftedClosedBall q).comp (simplexToCube n))) ∈
      chainsWithin (Subtype.val ⁻¹'
        (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X))) (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    show singularBoundary _ n _ ∈ _
    rw [← ContinuousMap.comp_id ((liftedClosedBall q).comp _), ← pushChain_toChain,
      ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin _ ?_ (singularBoundary_id_mem_simplexFrontier n)
    intro t ht
    show p (q.2.1 (simplexToCube (n + 1) t)) ∈
      (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X)
    rw [q.2.2]
    obtain ⟨i, hi⟩ := ht
    exact cellMap_mem_skeletonLT_of_norm_eq _ (norm_simplexToCube_of_eq_zero t hi)

variable [RelCWComplex.Finite (univ : Set X)]

/-- A chain of degree `n` over the skeleton of dimension `n`, with boundary over the skeleton
below, is a combination of lifted cells up to a boundary and a chain over the skeleton below. -/
theorem exists_sub_sum_cellMapLift_mem (hp : IsCoveringMap p) {z : singularChains E n}
    (hz : z ∈ chainsWithin (skeletonOver p n) n)
    (hd : (singularChainComplex E).d n (n - 1) z ∈ chainsWithin
      (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) (n - 1)) :
    ∃ (s : Finset (CellMapLift p n)) (m : CellMapLift p n → ℤ),
      ∃ w ∈ chainsWithin (skeletonOver p n) (n + 1),
        z - ∑ q ∈ s, m q • SingularSimplex.toChain (q.2.1.comp (simplexToCube n)) -
          singularBoundary E n w ∈
            chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) n := by
  obtain ⟨z, rfl⟩ := exists_pushChain_eq hz
  set V := (Subtype.val : skeletonOver p n → E) ⁻¹'
    (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X))
  have hd' : (singularChainComplex _).d n (n - 1) z ∈ chainsWithin V (n - 1) := by
    rcases n with _ | n
    · simp
    · have h : pushChain (subtypeInclusion (skeletonOver p (n + 1))) n
          (singularBoundary _ n z) ∈ chainsWithin
            (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X)) n := by
        rw [pushChain_singularBoundary]
        exact hd
      have := chainRestriction_mem_preimage (U := skeletonOver p (n + 1)) h
      rwa [chainRestriction_pushChain] at this
  obtain ⟨b, c, hc, hzc⟩ := exists_eq_sum_liftedBall_add hp
    (chainsWithin_mono (preimage_skeletonLT_subset_compl_liftedCenters p n) hd')
  choose m hm using fun q ↦ exists_isNullAway_sub_zsmul_shrunkCubeSimplex n (hc q)
  let σ := fun q : CellMapLift p n ↦
    SingularSimplex.toChain ((liftedClosedBall q).comp (simplexToCube n))
  have hsum : IsNullAway (liftedCenters p n) (z - ∑ q ∈ c.support, m q • σ q) := by
    have h1 : IsNullAway (liftedCenters p n)
        (z - c.sum fun q ↦ pushChain (liftedBall q) n) := ⟨b, by rwa [sub_right_comm]⟩
    have h2 : IsNullAway (liftedCenters p n)
        (∑ q ∈ c.support, (pushChain (liftedBall q) n (c q) - m q • σ q)) := by
      refine Finset.sum_induction _ _ (fun _ _ ↦ IsNullAway.add)
        (isNullAway_of_mem (zero_mem _)) fun q _ ↦ ?_
      have h3 := ((hm q).pushChain (liftedBall q) (B := liftedCenters p n)
        fun v hv hvA ↦ hv ((mem_liftedCenters_iff hp q).1 hvA)).sub
          ((isNullAway_liftedClosedBall_sub hp q).zsmul (m q))
      rw [map_sub, map_zsmul, zsmul_sub, sub_sub, add_sub_cancel] at h3
      exact h3
    have h4 := h1.add h2
    rwa [Finset.sum_sub_distrib, Finsupp.sum, sub_add_sub_cancel] at h4
  obtain ⟨a, ha⟩ := hsum
  have hdr : (singularChainComplex _).d n (n - 1)
      (z - ∑ q ∈ c.support, m q • σ q - singularBoundary _ n a) ∈ chainsWithin V (n - 1) := by
    rcases n with _ | n
    · simp
    · show singularBoundary _ n _ ∈ _
      rw [map_sub, map_sub, singularBoundary_boundary, sub_zero, map_sum]
      refine sub_mem hd' (sum_mem fun q _ ↦ ?_)
      rw [map_zsmul]
      exact zsmul_mem (d_toChain_liftedClosedBall_mem q) _
  obtain ⟨w, hw⟩ := exists_sub_boundary_mem_of_mem_compl hp ha hdr
  refine ⟨c.support, m, pushChain (subtypeInclusion _) (n + 1) (a + w),
    pushChain_mem _ (fun y ↦ y.2) _, ?_⟩
  have := pushChain_mem_chainsWithin (subtypeInclusion (skeletonOver p n)) (fun y hy ↦ hy) hw
    (B := p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X))
  simp only [map_sub, map_sum, map_zsmul, σ, pushChain_toChain, ← pushChain_singularBoundary,
    map_add] at this ⊢
  convert this using 1
  rw [sub_add_eq_sub_sub]
  rfl

/-- Outside the degree of its skeleton, a chain with boundary over the skeleton below is a chain
over that skeleton up to a boundary. -/
theorem exists_sub_boundary_mem_preimage_skeletonLT (hp : IsCoveringMap p) (hnk : n ≠ k)
    {z : singularChains E n} (hz : z ∈ chainsWithin (skeletonOver p k) n)
    (hd : (singularChainComplex E).d n (n - 1) z ∈ chainsWithin
      (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) (n - 1)) :
    ∃ w ∈ chainsWithin (skeletonOver p k) (n + 1), z - singularBoundary E n w ∈
      chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) n := by
  obtain ⟨z, rfl⟩ := exists_pushChain_eq hz
  set V := (Subtype.val : skeletonOver p k → E) ⁻¹'
    (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X))
  have hd' : (singularChainComplex _).d n (n - 1) z ∈ chainsWithin V (n - 1) := by
    rcases n with _ | n
    · simp
    · have h : pushChain (subtypeInclusion (skeletonOver p k)) n
          (singularBoundary _ n z) ∈ chainsWithin
            (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) n := by
        rw [pushChain_singularBoundary]
        exact hd
      have := chainRestriction_mem_preimage (U := skeletonOver p k) h
      rwa [chainRestriction_pushChain] at this
  obtain ⟨b, c, hc, hzc⟩ := exists_eq_sum_liftedBall_add hp
    (chainsWithin_mono (preimage_skeletonLT_subset_compl_liftedCenters p k) hd')
  have hsum : IsNullAway (liftedCenters p k) z := by
    have h1 : IsNullAway (liftedCenters p k)
        (z - c.sum fun q ↦ pushChain (liftedBall q) n) := ⟨b, by rwa [sub_right_comm]⟩
    have h2 : IsNullAway (liftedCenters p k) (c.sum fun q ↦ pushChain (liftedBall q) n) :=
      Finset.sum_induction _ _ (fun _ _ ↦ IsNullAway.add) (isNullAway_of_mem (zero_mem _))
        fun q _ ↦ (isNullAway_centre_of_ne hnk (hc q)).pushChain (liftedBall q)
          fun v hv hvA ↦ hv ((mem_liftedCenters_iff hp q).1 hvA)
    simpa using h1.add h2
  obtain ⟨a, ha⟩ := hsum
  have hdr : (singularChainComplex _).d n (n - 1) (z - singularBoundary _ n a) ∈
      chainsWithin V (n - 1) := by
    rcases n with _ | n
    · simp
    · show singularBoundary _ n _ ∈ _
      rw [map_sub, singularBoundary_boundary, sub_zero]
      exact hd'
  obtain ⟨w, hw⟩ := exists_sub_boundary_mem_of_mem_compl hp ha hdr
  refine ⟨pushChain (subtypeInclusion _) (n + 1) (a + w), pushChain_mem _ (fun y ↦ y.2) _, ?_⟩
  have := pushChain_mem_chainsWithin (subtypeInclusion (skeletonOver p k)) (fun y hy ↦ hy) hw
    (B := p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X))
  simp only [map_sub, ← pushChain_singularBoundary, map_add] at this ⊢
  rwa [sub_add_eq_sub_sub]

/-- No non-zero multiple of a lifted cell is null away from its centre. -/
theorem eq_zero_of_isNullAway_liftedBall (hp : IsCoveringMap p) (q : CellMapLift p n) {m : ℤ}
    (h : IsNullAway {liftedBall q ⟨0, mem_ball_self one_pos⟩}
      (m • pushChain (liftedBall q) n (shrunkCubeSimplex n).toChain)) : m = 0 := by
  have := t2Space_of_isCoveringMap hp
  have he := isOpenEmbedding_liftedBall hp q
  let e := he.isEmbedding.toHomeomorph
  let o : ball (0 : Fin n → ℝ) 1 := ⟨0, mem_ball_self one_pos⟩
  have hmaps : MapsTo (e : C(ball (0 : Fin n → ℝ) 1, range (liftedBall q))) {o}ᶜ
      ((Subtype.val : range (liftedBall q) → _) ⁻¹' {liftedBall q o})ᶜ :=
    fun v hv hv' ↦ hv (he.injective hv')
  have hback : MapsTo (e.symm : C(range (liftedBall q), ball (0 : Fin n → ℝ) 1))
      ((Subtype.val : range (liftedBall q) → _) ⁻¹' {liftedBall q o})ᶜ {o}ᶜ :=
    fun y hy (hy' : e.symm y = o) ↦ hy (congrArg Subtype.val (e.symm_apply_eq.1 hy'))
  have h1 := (IsNullAway.of_pushChain (U := range (liftedBall q)) isClosed_singleton
    (singleton_subset_iff.2 (by rw [he.isOpen_range.interior_eq]; exact mem_range_self o))
    (((isCycleAway_shrunkCubeSimplex n).zsmul m).pushChain _ hmaps)
    (by rw [← pushChain_comp, map_zsmul]; exact h)).pushChain _ hback
  have hid : ∀ c, pushChain (e.symm : C(range (liftedBall q), ball (0 : Fin n → ℝ) 1)) n
      (pushChain (e : C(ball (0 : Fin n → ℝ) 1, range (liftedBall q))) n c) = c := fun c ↦ by
    rw [← pushChain_comp]
    exact (congrArg (pushChain · n c) (ContinuousMap.ext e.symm_apply_apply)).trans (pushChain_id c)
  rw [hid] at h1
  exact eq_zero_of_isNullAway_shrunkCubeSimplex n m h1

/-- A combination of lifted cells that is a boundary over the skeleton modulo the chains over the
skeleton below has all coefficients zero. -/
theorem eq_zero_of_sum_cellMapLift_mem (hp : IsCoveringMap p) (s : Finset (CellMapLift p n))
    (m : CellMapLift p n → ℤ) {w : singularChains E (n + 1)}
    (hw : w ∈ chainsWithin (skeletonOver p n) (n + 1))
    (h : (∑ q ∈ s, m q • SingularSimplex.toChain (q.2.1.comp (simplexToCube n))) -
      singularBoundary E n w ∈
        chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) n)
    {q₀ : CellMapLift p n} (hq₀ : q₀ ∈ s) : m q₀ = 0 := by
  classical
  refine eq_zero_of_isNullAway_liftedBall hp q₀ ?_
  obtain ⟨w', rfl⟩ := exists_pushChain_eq hw
  let σ := fun q : CellMapLift p n ↦
    SingularSimplex.toChain ((liftedClosedBall q).comp (simplexToCube n))
  let r := (∑ q ∈ s, m q • σ q) - singularBoundary _ n w'
  have hr : IsNullAway (liftedCenters p n) r := by
    have e : pushChain (subtypeInclusion (skeletonOver p n)) n r =
        (∑ q ∈ s, m q • SingularSimplex.toChain (q.2.1.comp (simplexToCube n))) -
          singularBoundary E n (pushChain (subtypeInclusion _) (n + 1) w') := by
      simp only [r, σ, map_sub, map_sum, map_zsmul, pushChain_toChain, pushChain_singularBoundary]
      rfl
    have := chainRestriction_mem_preimage (U := skeletonOver p n) h
    rw [← e, chainRestriction_pushChain] at this
    exact isNullAway_of_mem (chainsWithin_mono
      (preimage_skeletonLT_subset_compl_liftedCenters p n) this)
  let o : ball (0 : Fin n → ℝ) 1 := ⟨0, mem_ball_self one_pos⟩
  have hpt : liftedBall q₀ o ∈ liftedCenters p n := (mem_liftedCenters_iff hp _).2 rfl
  have hsum : IsNullAway {liftedBall q₀ o} (m q₀ • σ q₀) := by
    have h1 := (hr.mono (singleton_subset_iff.2 hpt)).add (isNullAway_boundary w')
    simp only [r, sub_add_cancel] at h1
    have h2 : IsNullAway {liftedBall q₀ o} (∑ q ∈ s.erase q₀, m q • σ q) := by
      refine isNullAway_of_mem (sum_mem fun q hq ↦ zsmul_mem (toChain_mem_chainsOf ?_) _)
      rintro _ ⟨t, rfl⟩ he
      exact Finset.ne_of_mem_erase hq (eq_of_cellMapLift_eq hp
        (v' := inclusion ball_subset_closedBall o) (by simp [o]) (congrArg Subtype.val he)).1
    have h3 := h1.sub h2
    rwa [← Finset.add_sum_erase _ _ hq₀, add_sub_cancel_right] at h3
  have := hsum.sub (((isNullAway_liftedClosedBall_sub hp q₀).mono
    (singleton_subset_iff.2 hpt)).zsmul (m q₀))
  rwa [zsmul_sub, sub_sub_cancel] at this

section Base

omit [T2Space X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] in
/-- The identity is a covering map. -/
theorem isCoveringMap_id : IsCoveringMap (id : X → X) := fun x ↦
  IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      (Homeomorph.prodPUnit _).symm, fun _ ↦ rfl⟩

/-- In the complex itself, a chain of degree `n` in the skeleton of dimension `n` with boundary in
the skeleton below is a combination of cells up to a boundary and a chain in the skeleton
below. -/
theorem exists_sub_sum_cells_mem [Fintype (Cell X n)] {z : singularChains X n}
    (hz : z ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) n)
    (hd : (singularChainComplex X).d n (n - 1) z ∈
      chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) (n - 1)) :
    ∃ m : Cell X n → ℤ,
      ∃ w ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) (n + 1),
        z - ∑ a, m a • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n)) -
          singularBoundary X n w ∈
            chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) n := by
  classical
  obtain ⟨s, m, w, hw, h⟩ := exists_sub_sum_cellMapLift_mem (p := id)
    isCoveringMap_id hz hd
  let ι : Cell X n → CellMapLift (id : X → X) n := fun a ↦ ⟨a, cellMap n a, fun _ ↦ rfl⟩
  refine ⟨fun a ↦ if ι a ∈ s then m (ι a) else 0, w, hw, ?_⟩
  have hι : ∀ q, ι q.1 = q := fun ⟨a, L, hL⟩ ↦
    Sigma.ext rfl (heq_of_eq (Subtype.ext (ContinuousMap.ext fun v ↦ (hL v).symm)))
  have e : ∑ a, (if ι a ∈ s then m (ι a) else 0) •
        SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n)) =
      ∑ q ∈ s, m q • SingularSimplex.toChain (q.2.1.comp (simplexToCube n)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (ι · ∈ s)))
      (fun a _ ha ↦ by simp [show ι a ∉ s by simpa using ha])]
    refine (Finset.sum_nbij' (fun q ↦ q.1) ι (fun q hq ↦ by simpa [hι q] using hq)
      (fun a ha ↦ by simpa using ha) (fun q _ ↦ hι q) (fun a _ ↦ rfl) fun q hq ↦ ?_).symm
    rw [hι q, if_pos hq]
    congr 2
    exact ContinuousMap.ext fun t ↦ q.2.2 _
  rw [e]
  exact h

/-- In the complex itself, below the degree of its skeleton a chain with boundary in the skeleton
below is a chain in that skeleton up to a boundary. -/
theorem exists_sub_boundary_mem_skeletonLT (hnk : n < k) {z : singularChains X n}
    (hz : z ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X) n)
    (hd : (singularChainComplex X).d n (n - 1) z ∈
      chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) (n - 1)) :
    ∃ w ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X) (n + 1),
      z - singularBoundary X n w ∈
        chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) n :=
  exists_sub_boundary_mem_preimage_skeletonLT (p := id) isCoveringMap_id hnk.ne hz hd

/-- A combination of cells that is a boundary in the skeleton modulo the chains of the skeleton
below has all coefficients zero. -/
theorem eq_zero_of_sum_cells_mem [Fintype (Cell X n)] (m : Cell X n → ℤ)
    {w : singularChains X (n + 1)}
    (hw : w ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) (n + 1))
    (h : (∑ a, m a • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n))) -
      singularBoundary X n w ∈
        chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) n) : m = 0 := by
  classical
  funext a₀
  let ι : Cell X n → CellMapLift (id : X → X) n := fun a ↦ ⟨a, cellMap n a, fun _ ↦ rfl⟩
  refine eq_zero_of_sum_cellMapLift_mem (p := id) isCoveringMap_id (Finset.univ.image ι)
    (fun q ↦ m q.1) hw ?_ (q₀ := ι a₀) (Finset.mem_image_of_mem _ (Finset.mem_univ a₀))
  rw [Finset.sum_image fun a _ b _ e ↦ congrArg Sigma.fst e]
  exact h

end Base

end Canon

end
