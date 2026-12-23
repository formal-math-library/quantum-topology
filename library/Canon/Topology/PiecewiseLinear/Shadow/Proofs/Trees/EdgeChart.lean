/-
Model charts at the interior points of the three-cells of the edges.
-/
import Canon.Lemmas.HandleCalculus.Shadow.Defs
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Collar
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.StarGerms

/-!
# Model charts across the cell of an edge

Where a set is a product along the collars of the two four-cells at a three-cell and a star of at
most three half lines in that cell, the two collars glue to a chart in which it is the product of
the star with a line.

## Main results

* `HandleCalculus.Shadow.exists_isLocalModel_of_two_collars`.
* `HandleCalculus.Shadow.BlockDecomposition.exists_isLocalModel_edge`: the case of a block
  decomposition.
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Ends Geometry Geometry.SimplicialComplex SpineModel

namespace HandleCalculus.Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two four-cells meeting in their top facets only, and a three-cell in both, in which a set that
is a product along both collars is a star: near the centre of the star it has a model chart. -/
theorem exists_isLocalModel_of_two_collars {X W : Set E} {φ ψ : (Fin 4 → ℝ) → E}
    (hφ : IsPLEmbeddingOn (Icc (-1) 1) φ) (hψ : IsPLEmbeddingOn (Icc (-1) 1) ψ)
    (hmeet : φ '' Icc (-1) 1 ∩ ψ '' Icc (-1) 1 ⊆ φ '' openTop ∩ ψ '' openTop)
    {d : ℝ} (hd : 0 < d)
    (hXφ : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
      (φ p ∈ X ↔ φ (Fin.snoc (Fin.init p) 1) ∈ X))
    (hXψ : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
      (ψ p ∈ X ↔ ψ (Fin.snoc (Fin.init p) 1) ∈ X))
    {χ : (Fin 3 → ℝ) → E} (hχ : IsPLEmbeddingOn (Icc (-1) 1) χ)
    (hχφ : χ '' Icc (-1) 1 ⊆ φ '' openTop) (hχψ : χ '' Icc (-1) 1 ⊆ ψ '' openTop)
    {Γ : Set (Fin 3 → ℝ)} (hΓ : ∀ p ∈ Icc (-1 : Fin 3 → ℝ) 1, χ p ∈ X ↔ p ∈ Γ)
    {q : Fin 3 → ℝ} (hq : ∀ i, |q i| < 1) {D : Finset (Fin 3 → ℝ)} (hstar : IsStarAt Γ q D)
    (hne : D.Nonempty) (h3 : D.card ≤ 3) (hW : φ '' Icc (-1) 1 ∪ ψ '' Icc (-1) 1 ⊆ W)
    (hn : φ '' Icc (-1) 1 ∪ ψ '' Icc (-1) 1 ∈ 𝓝[W] (χ q)) :
    ∃ m, (m = disc ∨ (m = halfDisc ∧ D.card = 1) ∨ m = tripleLine) ∧
      IsLocalModel X W m (χ q) := by
  classical
  obtain ⟨C, m, hm, hC, hgerm⟩ := hstar.exists_hasGerm hne h3
  have hbox : {p : Fin 3 → ℝ | ∀ i, |p i| < 1} ∈ 𝓝 q := by
    refine IsOpen.mem_nhds ?_ hq
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const
  obtain ⟨ρ, hρ, hρbox⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hbox
  set ε := min (min ρ d) 1 with hε
  have hεpos : 0 < ε := lt_min (lt_min hρ hd) one_pos
  have hεd : ε ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := min_le_right _ _
  set x : Fin 4 → ℝ := Fin.snoc q 0 with hx
  set K : Set (Fin 4 → ℝ) := Icc (x - Function.const _ ε) (x + Function.const _ ε) with hK
  have hKmem : ∀ z ∈ K, (Fin.init z : Fin 3 → ℝ) ∈ Icc (-1 : Fin 3 → ℝ) 1 ∧ |z 3| ≤ ε := by
    intro z hz
    have h : ∀ i, |z i - x i| ≤ ε := fun i => abs_le.2 ⟨by
      linarith [show x i - ε ≤ z i from hz.1 i], by linarith [show z i ≤ x i + ε from hz.2 i]⟩
    constructor
    · have : (Fin.init z : Fin 3 → ℝ) ∈ Metric.closedBall q ρ := by
        refine (dist_pi_le_iff hρ.le).2 fun i => ?_
        have := h i.castSucc
        rw [hx, Fin.snoc_castSucc] at this
        exact this.trans ((min_le_left _ _).trans (min_le_left _ _))
      exact ⟨fun i => (abs_lt.1 (hρbox this i)).1.le, fun i => (abs_lt.1 (hρbox this i)).2.le⟩
    · have := h (Fin.last 3)
      rwa [hx, Fin.snoc_last, sub_zero] at this
  have hy : ∀ z ∈ K, χ (Fin.init z) ∈ φ '' openTop ∧ χ (Fin.init z) ∈ ψ '' openTop := fun z hz =>
    ⟨hχφ (mem_image_of_mem χ (hKmem z hz).1), hχψ (mem_image_of_mem χ (hKmem z hz).1)⟩
  set F : (Fin 4 → ℝ) → E := fun z => if 0 ≤ z 3 then collar φ (χ (Fin.init z)) (z 3)
    else collar ψ (χ (Fin.init z)) (-z 3) with hF
  have hFpos : ∀ z, 0 ≤ z 3 → F z = collar φ (χ (Fin.init z)) (z 3) := fun z h => if_pos h
  have hFneg : ∀ z ∈ K, z 3 ≤ 0 → F z = collar ψ (χ (Fin.init z)) (-z 3) := fun z hz h => by
    rcases h.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · rw [hFpos z h.ge, h, neg_zero, collar_zero hφ.1 (hy z hz).1, collar_zero hψ.1 (hy z hz).2]
  have hdepth : ∀ z ∈ K, (0 ≤ z 3 → z 3 ∈ Icc (0 : ℝ) 2 ∧ z 3 ≤ d) ∧
      (z 3 ≤ 0 → -z 3 ∈ Icc (0 : ℝ) 2 ∧ -z 3 ≤ d) := fun z hz => by
    have := abs_le.1 (hKmem z hz).2
    simp only [mem_Icc]
    exact ⟨fun h => ⟨⟨h, by linarith⟩, by linarith⟩, fun h => ⟨⟨by linarith, by linarith⟩,
      by linarith⟩⟩
  have hinit : ∀ S, S ⊆ K → IsPiecewiseAffineOn (fun z : Fin 4 → ℝ => χ (Fin.init z)) S :=
    fun S hS => (isPiecewiseAffineOn_of_isPLEmbeddingOn hχ).comp (isPiecewiseAffineOn_init S)
      fun z hz => (hKmem z (hS hz)).1
  have hcoord : Continuous fun z : Fin 4 → ℝ => z 3 := continuous_apply _
  have hFpa : IsPiecewiseAffineOn F K := by
    have hsplit : K = (K ∩ {z | 0 ≤ z 3}) ∪ (K ∩ {z | z 3 ≤ 0}) := by
      ext z
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · exact fun h => (le_total 0 (z 3)).imp (And.intro h) (And.intro h)
      · exact fun h => h.elim And.left And.left
    rw [hsplit]
    refine IsPiecewiseAffineOn.union (isClosed_Icc.inter (isClosed_le continuous_const hcoord))
      (isClosed_Icc.inter (isClosed_le hcoord continuous_const))
      ((isPiecewiseAffineOn_collar hφ (hinit _ inter_subset_left) (isPiecewiseAffineOn_coord 3)
        (fun z hz => (hy z hz.1).1) fun z hz => ((hdepth z hz.1).1 hz.2).1).congr
          fun z hz => hFpos z hz.2)
      ((isPiecewiseAffineOn_collar hψ (hinit _ inter_subset_left)
        ((isPiecewiseAffineOn_const_mul (-1) (isPiecewiseAffineOn_coord 3)).congr fun z _ => by
          simp) (fun z hz => (hy z hz.1).2) fun z hz => ((hdepth z hz.1).2 hz.2).1).congr
          fun z hz => hFneg z hz.1 hz.2)
  have hcases : ∀ z ∈ K, (0 ≤ z 3 ∧ F z = collar φ (χ (Fin.init z)) (z 3)) ∨
      (z 3 ≤ 0 ∧ F z = collar ψ (χ (Fin.init z)) (-z 3)) := fun z hz =>
    (le_total 0 (z 3)).imp (fun h => ⟨h, hFpos z h⟩) fun h => ⟨h, hFneg z hz h⟩
  have hzero : ∀ z ∈ K, ∀ w ∈ K, 0 ≤ z 3 → w 3 ≤ 0 →
      collar φ (χ (Fin.init z)) (z 3) = collar ψ (χ (Fin.init w)) (-w 3) →
      χ (Fin.init z) = χ (Fin.init w) ∧ z 3 = w 3 := fun z hz w hw h h' he => by
    have hm := hmeet ⟨collar_mem_image hφ.1 (hy z hz).1 ((hdepth z hz).1 h).1,
      he ▸ collar_mem_image hψ.1 (hy w hw).2 ((hdepth w hw).2 h').1⟩
    have hz0 := eq_zero_of_collar_mem hφ.1 (hy z hz).1 ((hdepth z hz).1 h).1 hm.1
    have hw0 := eq_zero_of_collar_mem hψ.1 (hy w hw).2 ((hdepth w hw).2 h').1 (he ▸ hm.2)
    rw [hz0, hw0, collar_zero hφ.1 (hy z hz).1, collar_zero hψ.1 (hy w hw).2] at he
    exact ⟨he, by linarith⟩
  have hFinj : InjOn F K := by
    intro z hz w hw he
    suffices h : χ (Fin.init z) = χ (Fin.init w) ∧ z 3 = w 3 by
      have h' := hχ.1 (hKmem z hz).1 (hKmem w hw).1 h.1
      rw [← Fin.snoc_init_self z, ← Fin.snoc_init_self w, h']
      exact congrArg _ h.2
    rcases hcases z hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases hcases w hw with ⟨h', e'⟩ | ⟨h', e'⟩ <;>
      rw [e, e'] at he
    · exact eq_of_collar_eq hφ.1 (hy z hz).1 (hy w hw).1 ((hdepth z hz).1 h).1
        ((hdepth w hw).1 h').1 he
    · exact hzero z hz w hw h h' he
    · exact (hzero w hw z hz h' h he.symm).imp Eq.symm Eq.symm
    · refine (eq_of_collar_eq hψ.1 (hy z hz).2 (hy w hw).2 ((hdepth z hz).2 h).1
        ((hdepth w hw).2 h').1 he).imp_right neg_inj.1
  have hxK : K ∈ 𝓝 x := pi_Icc_mem_nhds
    (fun i => by simp only [Pi.sub_apply, Function.const_apply]; linarith)
    (fun i => by simp only [Pi.add_apply, Function.const_apply]; linarith)
  have hFx : F x = χ q := by
    have h0 : x 3 = 0 := Fin.snoc_last (α := fun _ => ℝ) _ _
    rw [hFpos x h0.ge, h0, collar_zero hφ.1 (hy x (mem_of_mem_nhds hxK)).1, hx, Fin.init_snoc]
  have hFX : ∀ z ∈ K, F z ∈ X ↔ (Fin.init z : Fin 3 → ℝ) ∈ Γ := fun z hz => by
    rw [← hΓ _ (hKmem z hz).1]
    rcases hcases z hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact collar_mem_iff hφ.1 hXφ (hy z hz).1 ((hdepth z hz).1 h).1 ((hdepth z hz).1 h).2
    · exact collar_mem_iff hψ.1 hXψ (hy z hz).2 ((hdepth z hz).2 h).1 ((hdepth z hz).2 h).2
  have hball : ∀ p ∈ Metric.ball q ε, p ∈ Icc (-1 : Fin 3 → ℝ) 1 := fun p hp => by
    have := hρbox (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
      ((min_le_left _ _).trans (min_le_left _ _))) hp)
    exact ⟨fun i => (abs_lt.1 (this i)).1.le, fun i => (abs_lt.1 (this i)).2.le⟩
  have hlift : ∀ p ∈ Metric.ball q ε, ∀ h : ℝ, |h| ≤ ε → (Fin.snoc p h : Fin 4 → ℝ) ∈ K := by
    intro p hp h hh
    rw [Metric.mem_ball, dist_pi_lt_iff hεpos] at hp
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> induction i using Fin.lastCases <;>
      simp only [hx, Pi.sub_apply, Pi.add_apply, Function.const_apply, Fin.snoc_last,
        Fin.snoc_castSucc]
    · linarith [(abs_le.1 hh).1]
    · next i => linarith [(abs_lt.1 (hp i)).1]
    · linarith [(abs_le.1 hh).2]
    · next i => linarith [(abs_lt.1 (hp i)).2]
  have hcover : F '' K ∈ 𝓝[φ '' Icc (-1) 1 ∪ ψ '' Icc (-1) 1] (χ q) := by
    have hc : ContinuousOn χ (Metric.ball q ε) := hχ.continuousOn.mono hball
    rw [nhdsWithin_union]
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_exists_collar_eq hφ Metric.isOpen_ball hc (hχ.1.mono hball)
        (fun p hp => hχφ (mem_image_of_mem χ (hball p hp))) (Metric.mem_ball_self hεpos) hεpos]
        with y ⟨p, hp, h, hh, he⟩
      refine ⟨Fin.snoc p h, hlift p hp h (by rw [abs_of_nonneg hh.1]; exact hh.2), ?_⟩
      have e3 : (Fin.snoc p h : Fin 4 → ℝ) 3 = h := Fin.snoc_last (α := fun _ => ℝ) _ _
      rw [hFpos _ (e3.symm ▸ hh.1), e3, Fin.init_snoc, he]
    · filter_upwards [eventually_exists_collar_eq hψ Metric.isOpen_ball hc (hχ.1.mono hball)
        (fun p hp => hχψ (mem_image_of_mem χ (hball p hp))) (Metric.mem_ball_self hεpos) hεpos]
        with y ⟨p, hp, h, hh, he⟩
      have hmem := hlift p hp (-h) (by rw [abs_neg, abs_of_nonneg hh.1]; exact hh.2)
      refine ⟨Fin.snoc p (-h), hmem, ?_⟩
      have e3 : (Fin.snoc p (-h) : Fin 4 → ℝ) 3 = -h := Fin.snoc_last (α := fun _ => ℝ) _ _
      rw [hFneg _ hmem (by rw [e3]; linarith [hh.1]), e3, neg_neg, Fin.init_snoc, he]
  refine ⟨m, hm, hFx ▸ hC.isLocalModel_image (isCompactPolyhedron_Icc _ _) hxK hFpa hFinj ?_ ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases hcases z hz with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact hW (Or.inl (collar_mem_image hφ.1 (hy z hz).1 ((hdepth z hz).1 h).1))
    · exact hW (Or.inr (collar_mem_image hψ.1 (hy z hz).2 ((hdepth z hz).2 h).1))
  · rw [hFx]
    exact nhdsWithin_le_of_mem hn hcover
  · refine HasGerm.comap IsPLAut.refl hgerm ?_
    filter_upwards [hxK] with z hz
    exact hFX z hz

/-- Across the cell of an edge a set which is a product along the collars of the two four-cells
has a model chart where it is a star of at most three half lines. -/
theorem BlockDecomposition.exists_isLocalModel_edge [DecidableEq E] {X W N : Set E}
    (B : BlockDecomposition W N) {φ : E → (Fin 4 → ℝ) → E}
    (hφ : ∀ v, {v} ∈ B.simplices → IsPLEmbeddingOn (Icc (-1) 1) (φ v) ∧
      φ v '' Icc (-1) 1 = B.cell {v} ∧
      ∀ t ∈ B.simplices, ({v} : Finset E) ⊂ t → B.cell t ⊆ φ v '' openTop)
    {d : ℝ} (hd : 0 < d)
    (hX : ∀ v, {v} ∈ B.simplices → ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
      (φ v p ∈ X ↔ φ v (Fin.snoc (Fin.init p) 1) ∈ X))
    {u v : E} (huv : u ≠ v) (he : ({u, v} : Finset E) ∈ B.simplices)
    {χ : (Fin 3 → ℝ) → E} (hχ : IsPLEmbeddingOn (Icc (-1) 1) χ)
    (hχe : χ '' Icc (-1) 1 ⊆ B.cell {u, v}) {Γ : Set (Fin 3 → ℝ)}
    (hΓ : ∀ p ∈ Icc (-1 : Fin 3 → ℝ) 1, χ p ∈ X ↔ p ∈ Γ)
    {q : Fin 3 → ℝ} (hq : ∀ i, |q i| < 1) {D : Finset (Fin 3 → ℝ)} (hstar : IsStarAt Γ q D)
    (hne : D.Nonempty) (h3 : D.card ≤ 3)
    (hn : B.cell {u} ∪ B.cell {v} ∈ 𝓝[W] (χ q)) :
    ∃ m, (m = disc ∨ (m = halfDisc ∧ D.card = 1) ∨ m = tripleLine) ∧
      IsLocalModel X W m (χ q) := by
  have hu : ({u} : Finset E) ∈ B.simplices :=
    B.down_closed _ he _ (by simp) (Finset.singleton_nonempty u)
  have hv : ({v} : Finset E) ∈ B.simplices :=
    B.down_closed _ he _ (by simp) (Finset.singleton_nonempty v)
  obtain ⟨hφu, himu, htu⟩ := hφ u hu
  obtain ⟨hφv, himv, htv⟩ := hφ v hv
  have hsu : ({u} : Finset E) ⊂ {u, v} := by
    rw [Finset.ssubset_iff_of_subset (by simp)]
    exact ⟨v, by simp, by simp [huv.symm]⟩
  have hsv : ({v} : Finset E) ⊂ {u, v} := by
    rw [Finset.ssubset_iff_of_subset (by simp)]
    exact ⟨u, by simp, by simp [huv]⟩
  have hsub : B.cell {u} ∪ B.cell {v} ⊆ W := union_subset
    (((subset_biUnion_of_mem (u := B.cell) hu).trans B.iUnion_cell.le).trans B.subset)
    (((subset_biUnion_of_mem (u := B.cell) hv).trans B.iUnion_cell.le).trans B.subset)
  refine exists_isLocalModel_of_two_collars hφu hφv ?_ hd (hX u hu) (hX v hv) hχ
    (hχe.trans (htu _ he hsu)) (hχe.trans (htv _ he hsv)) hΓ hq hstar hne h3
    (by rwa [himu, himv]) (by rwa [himu, himv])
  rw [himu, himv]
  classical
  intro y hy
  have hy' : y ∈ B.cell {u, v} := by
    have := B.cell_inter _ hu _ hv (by convert he using 1; ext; simp)
    rw [this] at hy
    convert hy using 2
    ext; simp
  exact ⟨htu _ he hsu hy', htv _ he hsv hy'⟩

end HandleCalculus.Shadow
