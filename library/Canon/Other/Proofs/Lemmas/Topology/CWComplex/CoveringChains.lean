import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LocalDegree
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SkeletonHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism
import Mathlib.Topology.Homotopy.Lifting

/-!
# Chains over the skeleta in a covering of a CW complex

In a covering of a finite CW complex, a chain over the skeleton of dimension `n` whose boundary
lies over the skeleton below is, up to a boundary there, a chain over the lower skeleton and chains
in the lifted open cells whose boundaries miss the lifted centres.
-/

noncomputable section

open Metric Set Topology

namespace Canon

/-- Chains pushed by maps homotopic relative to a subset that contains their boundary differ by a
boundary and a chain in the image of that subset. -/
theorem exists_pushChain_sub_mem_of_homotopicRel {A T : Type} [TopologicalSpace A]
    [TopologicalSpace T] {f g : C(A, T)} {B : Set A} (h : f.HomotopicRel g B) {n : ℕ}
    {c : singularChains A n}
    (hd : (singularChainComplex A).d n (n - 1) c ∈ chainsWithin B (n - 1)) :
    ∃ w, pushChain f n c - pushChain g n c - singularBoundary T n w ∈
      chainsWithin (f '' B) n := by
  obtain ⟨F⟩ := h
  cases n with
  | zero =>
    obtain ⟨w, hw⟩ := exists_boundary_eq_pushChain_sub (f := g) (g := f) ⟨F.toHomotopy.symm⟩ c
    exact ⟨w, by rw [hw, sub_self]; exact zero_mem _⟩
  | succ n =>
    let G : C(A × ℝ, T) := ⟨fun q ↦ F (projIcc 0 1 zero_le_one q.2, q.1), by fun_prop⟩
    refine ⟨-pushChain G (n + 2) (prismChain A 1 (n + 1) c), ?_⟩
    have h1 : G.comp ((ContinuousMap.id A).prodMk (ContinuousMap.const _ (1 : ℝ))) = g :=
      ContinuousMap.ext fun a ↦ by simp [G, projIcc_right]
    have h0 : G.comp ((ContinuousMap.id A).prodMk (ContinuousMap.const _ (0 : ℝ))) = f :=
      ContinuousMap.ext fun a ↦ by simp [G, projIcc_left]
    rw [map_neg, ← pushChain_singularBoundary, singularBoundary_prismChain, map_sub, map_sub,
      ← pushChain_comp, ← pushChain_comp, h1, h0]
    convert neg_mem (pushChain_mem_chainsWithin G (B := f '' B) ?_
      (prismChain_mem_chainsWithin 1 (A := B) (c := singularBoundary A n c) hd)) using 1
    · abel
    rintro ⟨a, s⟩ ⟨ha, -⟩
    exact ⟨a, ha, (F.eq_fst (projIcc 0 1 zero_le_one s) ha).symm⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {E : Type} [TopologicalSpace E] {p : E → X} {n k : ℕ}

/-- A lift of the characteristic map of a cell to a space over the complex. -/
abbrev CellMapLift (p : E → X) (n : ℕ) : Type :=
  Σ a : Cell X n, {L : C(closedBall (0 : Fin n → ℝ) 1, E) // ∀ v, p (L v) = cellMap n a v}

omit [T2Space X] in
/-- A lifted cell passes through every point over the centre of a cell. -/
theorem exists_cellMapLift_center (hp : IsCoveringMap p) (a : Cell X n) {e : E}
    (he : p e = cellCenter n a) :
    ∃ q : CellMapLift p n, q.1 = a ∧ q.2.1 ⟨0, mem_closedBall_self zero_le_one⟩ = e := by
  have := (convex_closedBall (0 : Fin n → ℝ) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  have := (convex_closedBall (0 : Fin n → ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L, ⟨hL, hpL⟩, -⟩ := hp.existsUnique_continuousMap_lifts (cellMap n a)
    ⟨0, mem_closedBall_self zero_le_one⟩ e he
  exact ⟨⟨a, L, fun v ↦ congrFun hpL v⟩, rfl, hL⟩

/-- Lifted open cells meet only when they are equal. -/
theorem eq_of_cellMapLift_eq (hp : IsCoveringMap p) {q q' : CellMapLift p n}
    {v v' : closedBall (0 : Fin n → ℝ) 1} (hv' : ‖(v' : Fin n → ℝ)‖ < 1)
    (h : q.2.1 v = q'.2.1 v') : q = q' ∧ v = v' := by
  obtain ⟨a, L, hL⟩ := q
  obtain ⟨a', L', hL'⟩ := q'
  obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1
    (sigma_eq_of_cellMap_eq hv' (((hL v).symm.trans (congrArg p h)).trans (hL' v')))
  obtain rfl := eq_of_heq hh
  have := (convex_closedBall (0 : Fin n → ℝ) 1).isPreconnected
  have := isPreconnected_iff_preconnectedSpace.1 this
  obtain rfl : L = L' := DFunLike.ext' <| hp.eq_of_comp_eq L.continuous L'.continuous
    (funext fun w ↦ (hL w).trans (hL' w).symm) v h
  exact ⟨rfl, rfl⟩

/-- The part of the covering over the skeleton of dimension at most `n`. -/
abbrev skeletonOver (p : E → X) (n : ℕ) : Set E :=
  p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X)

/-- A lifted open cell, in the part of the covering over its skeleton. -/
def liftedBall (q : CellMapLift p n) : C(ball (0 : Fin n → ℝ) 1, skeletonOver p n) :=
  ⟨fun v ↦ ⟨q.2.1 (inclusion ball_subset_closedBall v),
    mem_preimage.2 ((q.2.2 _).symm ▸ range_cellMap_subset q.1 ⟨_, rfl⟩)⟩,
    (q.2.1.continuous.comp (continuous_inclusion _)).subtype_mk _⟩

/-- The lifted centres of the cells of dimension `n`. -/
def liftedCenters (p : E → X) (n : ℕ) : Set (skeletonOver p n) :=
  {y | p y ∈ range (cellCenter (X := X) n)}

theorem mem_liftedCenters_iff (hp : IsCoveringMap p) (q : CellMapLift p n)
    {v : ball (0 : Fin n → ℝ) 1} :
    liftedBall q v ∈ liftedCenters p n ↔ v = ⟨0, mem_ball_self one_pos⟩ := by
  refine ⟨fun ⟨a, ha⟩ ↦ Subtype.ext ?_, fun h ↦ ⟨q.1, ?_⟩⟩
  · obtain ⟨q', -, hq'⟩ := exists_cellMapLift_center hp a (e := (liftedBall q v).1) ha.symm
    exact ((congrArg Subtype.val (eq_of_cellMapLift_eq hp
      (v' := inclusion ball_subset_closedBall v) (mem_ball_zero_iff.1 v.2) hq').2).symm : _)
  · subst h
    exact (q.2.2 _).symm

variable [RelCWComplex.Finite (univ : Set X)]

omit [T2Space X] in
theorem finite_range_cellCenter (n : ℕ) : (range (cellCenter (X := X) n)).Finite :=
  have := finite_cell (X := X) n
  finite_range _

theorem isClosed_liftedCenters (hp : IsCoveringMap p) : IsClosed (liftedCenters p n) :=
  (finite_range_cellCenter n).isClosed.preimage (hp.continuous.comp continuous_subtype_val)

theorem isOpenEmbedding_liftedBall (hp : IsCoveringMap p) (q : CellMapLift p n) :
    IsOpenEmbedding (liftedBall q) := by
  have hq := hp.restrictPreimage (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X)
  refine hq.isLocalHomeomorph.isOpenEmbedding_of_comp ?_ (liftedBall q).continuous
  convert isOpenEmbedding_cellsMap_ball q.1 using 1
  exact funext fun v ↦ Subtype.ext (q.2.2 _)

/-- The inverse of a lifted open cell, as a map of chains forgetting the other simplices. -/
def cellRestriction (hp : IsCoveringMap p) (q : CellMapLift p n) (i : ℕ) :
    singularChains (skeletonOver p n) i →+ singularChains (ball (0 : Fin n → ℝ) 1) i :=
  (pushChain ((isOpenEmbedding_liftedBall hp q).isEmbedding.toHomeomorph.symm :
    C(range (liftedBall q), ball (0 : Fin n → ℝ) 1)) i).comp (chainRestriction _ i)

theorem cellRestriction_pushChain [DecidableEq (CellMapLift p n)] (hp : IsCoveringMap p)
    (q q' : CellMapLift p n) {i : ℕ} (c : singularChains (ball (0 : Fin n → ℝ) 1) i) :
    cellRestriction hp q i (pushChain (liftedBall q') i c) = if q' = q then c else 0 := by
  refine (DFunLike.congr_fun (singularChains_addHom_ext
    (f := (cellRestriction hp q i).comp (pushChain (liftedBall q') i))
    (g := if q' = q then AddMonoidHom.id _ else 0) fun σ ↦ ?_) c).trans (by split <;> rfl)
  simp only [AddMonoidHom.comp_apply, pushChain_toChain, cellRestriction, chainRestriction,
    evalChain_toChain]
  split_ifs with h hq hq
  · subst hq
    rw [pushChain_toChain, AddMonoidHom.id_apply]
    congr 1
    exact ContinuousMap.ext fun t ↦
      (isOpenEmbedding_liftedBall hp q').isEmbedding.toHomeomorph.symm_apply_apply (σ t)
  · obtain ⟨v, hv⟩ := h (mem_range_self (stdSimplex.vertex 0))
    exact absurd (eq_of_cellMapLift_eq hp (mem_ball_zero_iff.1 v.2)
      (congrArg Subtype.val hv).symm).1 hq
  · exact absurd (by subst hq; exact fun y ⟨t, ht⟩ ↦ ⟨σ t, ht⟩) h
  · rw [map_zero, AddMonoidHom.zero_apply]

theorem cellRestriction_mem_chainsWithin (hp : IsCoveringMap p) (q : CellMapLift p n) {i : ℕ}
    {c : singularChains (skeletonOver p n) i} (hc : c ∈ chainsWithin (liftedCenters p n)ᶜ i) :
    cellRestriction hp q i c ∈
      chainsWithin {(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin n → ℝ) 1)}ᶜ i := by
  refine pushChain_mem_chainsWithin _ ?_ (chainRestriction_mem_preimage hc)
  rintro ⟨_, v, rfl⟩ hy (h : _ = _)
  exact hy ((mem_liftedCenters_iff hp q).2 (Eq.trans
    ((isOpenEmbedding_liftedBall hp q).isEmbedding.toHomeomorph.symm_apply_apply v).symm h))

/-- A chain over a skeleton whose boundary misses the lifted centres is, up to a boundary, a sum
of chains in the lifted open cells and a chain missing the centres. -/
theorem exists_eq_sum_liftedBall_add (hp : IsCoveringMap p) {i : ℕ}
    {z : singularChains (skeletonOver p n) i} (hz : IsCycleAway (liftedCenters p n) z) :
    ∃ (b : singularChains (skeletonOver p n) (i + 1))
      (c : CellMapLift p n →₀ singularChains (ball (0 : Fin n → ℝ) 1) i),
      (∀ q, IsCycleAway {⟨0, mem_ball_self one_pos⟩} (c q)) ∧
      z - singularBoundary _ i b - c.sum (fun q ↦ pushChain (liftedBall q) i) ∈
        chainsWithin (liftedCenters p n)ᶜ i := by
  classical
  let U := fun q : CellMapLift p n ↦ range (liftedBall q)
  have hU : ∀ q, IsOpen (U q) := fun q ↦ (isOpenEmbedding_liftedBall hp q).isOpen_range
  have hAU : liftedCenters p n ⊆ ⋃ q, U q := by
    rintro y ⟨a, ha⟩
    obtain ⟨q, -, hq⟩ := exists_cellMapLift_center hp a ha.symm
    exact mem_iUnion.2 ⟨q, ⟨0, mem_ball_self one_pos⟩, Subtype.ext hq⟩
  obtain ⟨b, u, hu, v, hv, huv⟩ := exists_split_of_smallBoundary (isOpen_iUnion hU)
    (isClosed_liftedCenters hp) hAU
    (chainsWithin_le_smallChains (U := fun j : Bool ↦ cond j (⋃ q, U q) (liftedCenters p n)ᶜ)
      false hz)
  let Φ := Finsupp.liftAddHom fun q : CellMapLift p n ↦ pushChain (liftedBall q) i
  obtain ⟨c, hc⟩ : u ∈ Φ.range := by
    refine chainsOf_le (fun σ hσ ↦ ?_) hu
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hσ ⟨stdSimplex.vertex 0, rfl⟩)
    have := (convex_stdSimplex ℝ (Fin (i + 1))).isPreconnected
    have := isPreconnected_iff_preconnectedSpace.1 this
    have hσq : range σ ⊆ U q := (isPreconnected_range σ.continuous).subset_left_of_subset_union
      (hU q) (isOpen_biUnion fun r (_ : r ≠ q) ↦ hU r)
      (disjoint_left.2 fun y ⟨v, hv⟩ hy' ↦ by
        obtain ⟨r, hr, w, hw⟩ := mem_iUnion₂.1 hy'
        exact hr (eq_of_cellMapLift_eq hp (mem_ball_zero_iff.1 v.2)
          (congrArg Subtype.val (hw.trans hv.symm))).1)
      (fun y hy ↦ by
        obtain ⟨r, hr⟩ := mem_iUnion.1 (hσ hy)
        rcases eq_or_ne r q with rfl | h
        · exact Or.inl hr
        · exact Or.inr (mem_iUnion₂.2 ⟨r, h, hr⟩))
      ⟨_, ⟨stdSimplex.vertex 0, rfl⟩, hq⟩
    let e := (isOpenEmbedding_liftedBall hp q).isEmbedding.toHomeomorph
    refine ⟨Finsupp.single q (SingularSimplex.toChain ((e.symm : C(U q, _)).comp
      ⟨fun t ↦ ⟨σ t, hσq ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩)), ?_⟩
    rw [Finsupp.liftAddHom_apply_single, pushChain_toChain]
    exact congrArg _ (ContinuousMap.ext fun t ↦
      congrArg Subtype.val (e.apply_symm_apply ⟨σ t, hσq ⟨t, rfl⟩⟩))
  refine ⟨b, c, fun q ↦ ?_, ?_⟩
  · cases i with
    | zero => exact isCycleAway_zero _
    | succ i =>
      have hbu : singularBoundary _ i u ∈ chainsWithin (liftedCenters p n)ᶜ i := by
        rw [show u = z - singularBoundary _ (i + 1) b - v from eq_sub_of_add_eq huv, map_sub,
          map_sub, singularBoundary_boundary, sub_zero]
        exact sub_mem (isCycleAway_succ.1 hz) (singularBoundary_mem_chainsWithin hv)
      have := cellRestriction_mem_chainsWithin hp q hbu
      rw [← hc, Finsupp.liftAddHom_apply, map_finsuppSum, map_finsuppSum] at this
      simp only [← pushChain_singularBoundary, cellRestriction_pushChain] at this
      rw [Finsupp.sum_ite_eq'] at this
      split_ifs at this with hq
      · exact isCycleAway_succ.2 this
      · rw [Finsupp.notMem_support_iff.1 hq]
        exact isCycleAway_succ.2 (by rw [map_zero]; exact zero_mem _)
  · show _ - Φ c ∈ _
    rw [hc, ← huv, add_sub_cancel_left]
    exact hv

/-- A chain over a skeleton that misses the lifted centres and has its boundary over the skeleton
below is, up to a boundary, a chain over the skeleton below. -/
theorem exists_sub_boundary_mem_of_mem_compl (hp : IsCoveringMap p) {i : ℕ}
    {z : singularChains (skeletonOver p k) i}
    (hz : z ∈ chainsWithin (liftedCenters p k)ᶜ i)
    (hd : (singularChainComplex _).d i (i - 1) z ∈ chainsWithin
      (Subtype.val ⁻¹' (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X))) (i - 1)) :
    ∃ w, z - singularBoundary _ i w ∈ chainsWithin
      (Subtype.val ⁻¹' (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X))) i := by
  let S : Set X := RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ)
  let A : Set (skeletonOver p k) := (liftedCenters p k)ᶜ
  let B : Set (skeletonOver p k) :=
    Subtype.val ⁻¹' (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X))
  obtain ⟨g, ⟨F⟩, hg⟩ := exists_homotopicRel_mapsTo_skeletonLT (X := X) (k := k)
  have hq := hp.restrictPreimage (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)
  let π : C(A, ↥(cellCenters X k)ᶜ) := ⟨fun y ↦ ⟨_, fun ⟨a, ha⟩ ↦ y.2
      ⟨a, congrArg Subtype.val ha⟩⟩,
    (hq.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let H : C(unitInterval × A, (RelCWComplex.skeletonLT (univ : Set X) (k + 1 : ℕ) : Set X)) :=
    F.toHomotopy.toContinuousMap.comp ((ContinuousMap.id _).prodMap π)
  have H0 : ∀ a : A, H (0, a) = S.restrictPreimage p a.1 := fun a ↦
    F.apply_zero (π a)
  let G := hq.liftHomotopy H (subtypeInclusion A) H0
  let g' : C(A, skeletonOver p k) := G.comp ((ContinuousMap.const A 1).prodMk (ContinuousMap.id A))
  have hG : ∀ t a, S.restrictPreimage p (G (t, a)) = H (t, a) := fun t a ↦
    congrFun (hq.liftHomotopy_lifts H (subtypeInclusion A) H0) (t, a)
  have hfix : ∀ t, ∀ a ∈ Subtype.val ⁻¹' B, G (t, a) = (a : skeletonOver p k) := fun t a ha ↦ by
    show G (t, a) = subtypeInclusion A a
    rw [← hq.liftHomotopy_zero H (subtypeInclusion A) H0 a]
    refine hq.const_of_comp (g := fun t ↦ G (t, a)) (by fun_prop) (fun s s' ↦ ?_) t 0
    rw [hG, hG]
    exact (F.eq_fst s ha).trans (F.eq_fst s' ha).symm
  obtain ⟨z', rfl⟩ := exists_pushChain_eq hz
  have hd' : (singularChainComplex A).d i (i - 1) z' ∈
      chainsWithin (Subtype.val ⁻¹' B) (i - 1) := by
    cases i with
    | zero => simp
    | succ i =>
      show singularBoundary A i z' ∈ _
      have hd' : pushChain (subtypeInclusion A) i (singularBoundary A i z') ∈ chainsWithin B i := by
        rw [pushChain_singularBoundary]
        exact hd
      have := chainRestriction_mem_preimage (U := A) hd'
      rwa [chainRestriction_pushChain] at this
  obtain ⟨w, hw⟩ := exists_pushChain_sub_mem_of_homotopicRel (f := subtypeInclusion A) (g := g')
    ⟨{ toFun := G
       map_zero_left := hq.liftHomotopy_zero H (subtypeInclusion A) H0
       map_one_left := fun a ↦ rfl
       prop' := hfix }⟩ hd'
  refine ⟨w, ?_⟩
  have hg' : pushChain g' i z' ∈ chainsWithin B i := pushChain_mem _ (fun a ↦ by
    show p (G (1, a)).1 ∈ (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)
    rw [show p (G (1, a)).1 = (H (1, a) : X) from congrArg Subtype.val (hG 1 a)]
    exact (congrArg Subtype.val (F.apply_one (π a))).symm ▸ hg _) _
  have := add_mem (chainsWithin_mono (B := B) (by rintro _ ⟨a, ha, rfl⟩; exact ha) hw) hg'
  convert this using 1
  abel

end Canon

end
