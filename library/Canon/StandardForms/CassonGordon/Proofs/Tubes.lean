/-
A doubly cut splitting as a compression along tubes.
-/
import Canon.StandardForms.CassonGordon
import Canon.StandardForms.CassonGordon.Proofs.CapProfile
import Canon.StandardForms.CassonGordon.Proofs.Compressed

/-!
# The doubly cut surface as a compressed surface

The charts of a pair of disc systems, with their heights scaled to `1`, are tubes about its discs,
and the two sides of the function cutting along both systems are the pieces compressed along them,
with the profile of the caps as half-thickness.

## Main results

* `StandardForms.CassonGordon.isWeaklyReducingCollection_pair`
* `StandardForms.CassonGordon.isCompression_pair`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h f₀ : N → ℝ}

/-- The chart about a disc with the height of its slab scaled to `1`. -/
def scaledTube (D : DiscSystem h) (i : Fin D.card) :
    PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) N ∞ where
  toFun p := D.chart i (p.1, D.height i * p.2)
  invFun x := (((D.chart i).symm x).1, ((D.chart i).symm x).2 / D.height i)
  source := {p | (p.1, D.height i * p.2) ∈ (D.chart i).source}
  target := (D.chart i).target
  map_source' _ hp := (D.chart i).map_source hp
  map_target' x hx := by
    show (_, D.height i * (_ / D.height i)) ∈ (D.chart i).source
    rw [mul_div_cancel₀ _ (D.height_pos i).ne']
    exact (D.chart i).map_target hx
  left_inv' p hp := by
    show ((((D.chart i).symm _)).1, _ / D.height i) = p
    rw [(D.chart i).left_inv hp, mul_div_cancel_left₀ _ (D.height_pos i).ne']
  right_inv' x hx := by
    show D.chart i (_, D.height i * (_ / D.height i)) = x
    rw [mul_div_cancel₀ _ (D.height_pos i).ne']
    exact (D.chart i).right_inv hx
  open_source := (D.chart i).open_source.preimage
    (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  open_target := (D.chart i).open_target
  contMDiffOn_toFun := (D.isMeridianChart i).contMDiffOn.comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff.contMDiffOn fun _ hp => hp
  contMDiffOn_invFun :=
    (contDiff_fst.prodMk (contDiff_snd.div_const (D.height i))).contMDiff.comp_contMDiffOn
      (D.isMeridianChart i).contMDiffOn_symm

/-- The cylinder of a scaled tube lies in the slab. -/
theorem mem_slab_of_mem_cylinder (D : DiscSystem h) (i : Fin D.card) {q : ℂ × ℝ}
    (hq : q ∈ cylinder) : (q.1, D.height i * q.2) ∈ slab (D.height i) := by
  have hτ := D.height_pos i
  refine ⟨closedBall_subset_closedBall (by linarith) hq.1, abs_le.1 ?_⟩
  rw [abs_mul, abs_of_pos hτ]
  exact mul_le_of_le_one_right hτ.le (abs_le.2 hq.2)

/-- A scaled tube is a tube about its disc. -/
theorem isTube_scaledTube (D : DiscSystem h) (i : Fin D.card) {H : Set N}
    (hH : H = {x | 0 ≤ h x}) : IsTube H (D.disc i) (scaledTube D i) := by
  refine ⟨fun q hq => D.slab_subset i (mem_slab_of_mem_cylinder D i hq), ?_, fun p hp => ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨z, u⟩, ⟨hz, rfl : u = 0⟩, rfl⟩
      exact ⟨z, hz, show D.chart i _ = D.chart i _ by rw [mul_zero]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, show D.chart i _ = D.chart i _ by rw [mul_zero]⟩
  · subst hH
    exact (D.isMeridianChart i).nonneg_iff hp

/-- Regions of the tubes are found in the slabs, in scaled coordinates. -/
theorem mem_iUnion_scaledTube_iff (D : DiscSystem h) {A : Set (ℂ × ℝ)} (hA : A ⊆ cylinder)
    (x : N) :
    x ∈ ⋃ i, scaledTube D i '' A ↔
      ∃ i, ∃ p ∈ slab (D.height i), D.chart i p = x ∧ (p.1, p.2 / D.height i) ∈ A := by
  rw [mem_iUnion]
  refine exists_congr fun i => ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨_, mem_slab_of_mem_cylinder D i (hA hq), rfl, ?_⟩
    rwa [mul_div_cancel_left₀ _ (D.height_pos i).ne']
  · rintro ⟨p, -, rfl, hq⟩
    exact ⟨_, hq, show D.chart i _ = _ by rw [mul_div_cancel₀ _ (D.height_pos i).ne']⟩

/-- At a point of a slab membership in the regions of the tubes is read in that slab. -/
theorem chart_mem_iUnion_scaledTube_iff (D : DiscSystem h) {A : Set (ℂ × ℝ)} (hA : A ⊆ cylinder)
    (i : Fin D.card) {p : ℂ × ℝ} (hp : p ∈ slab (D.height i)) :
    D.chart i p ∈ ⋃ i, scaledTube D i '' A ↔ (p.1, p.2 / D.height i) ∈ A := by
  rw [mem_iUnion_scaledTube_iff D hA]
  refine ⟨?_, fun h => ⟨i, p, hp, rfl, h⟩⟩
  rintro ⟨j, q, hq, he, hqA⟩
  obtain ⟨rfl, rfl⟩ := D.chart_eq hq hp he
  exact hqA

/-- Off the slabs there is no point of the regions of the tubes. -/
theorem notMem_iUnion_scaledTube (D : DiscSystem h) {A : Set (ℂ × ℝ)} (hA : A ⊆ cylinder)
    {x : N} (hx : x ∉ D.slabs) : x ∉ ⋃ i, scaledTube D i '' A := fun h => by
  obtain ⟨i, p, hp, rfl, -⟩ := (mem_iUnion_scaledTube_iff D hA x).1 h
  exact hx (D.mem_slabs hp)

/-- A regular neighbourhood lies in the cylinder. -/
theorem closedNeighbourhood_subset_cylinder {σ : ℂ → ℝ}
    (hσ : ∀ z ∈ closedBall (0 : ℂ) 1, σ z ≤ 1) : closedNeighbourhood σ ⊆ cylinder := fun _ hq =>
  ⟨mem_closedBall_zero_iff.2 hq.1,
    abs_le.1 (hq.2.trans (hσ _ (mem_closedBall_zero_iff.2 hq.1)))⟩

/-- The nonnegative side of a double cut is the compressed piece. -/
theorem compressedPiece_eq {k₁ k₂ g : N → ℝ} (hneg : ∀ x, k₂ x = -k₁ x) (D₁ : DiscSystem k₁)
    (D₂ : DiscSystem k₂) (hd : Disjoint D₁.slabs D₂.slabs)
    (h₁ : ∀ i, ∀ p ∈ slab (D₁.height i),
      (0 < g (D₁.chart i p) ↔ 0 < handleModel (D₁.height i) p) ∧
        (g (D₁.chart i p) = 0 ↔ handleModel (D₁.height i) p = 0))
    (h₂ : ∀ i, ∀ p ∈ slab (D₂.height i),
      (0 < -g (D₂.chart i p) ↔ 0 < handleModel (D₂.height i) p) ∧
        (-g (D₂.chart i p) = 0 ↔ handleModel (D₂.height i) p = 0))
    (hoff : ∀ x, x ∉ D₁.slabs → x ∉ D₂.slabs → (0 ≤ g x ↔ 0 ≤ k₁ x))
    {σ : ℂ → ℝ} (hσ : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < σ z ∧ σ z ≤ 1)
    (hprof : ∀ τ, 0 < τ → ∀ (z : ℂ) (u : ℝ),
      (0 ≤ handleModel τ (z, τ * u) ↔ ‖z‖ ≤ 1 ∧ σ z ≤ |u|) ∧
      (|u| ≤ 1 → (handleModel τ (z, τ * u) ≤ 0 ↔ 1 ≤ ‖z‖ ∨ |u| ≤ σ z))) :
    {x | 0 ≤ g x} = ({x | 0 ≤ k₁ x} \ ⋃ i, scaledTube D₁ i '' openNeighbourhood σ) ∪
      ⋃ i, scaledTube D₂ i '' closedNeighbourhood σ := by
  have hcl := closedNeighbourhood_subset_cylinder (σ := σ) fun z hz => (hσ z hz).2
  have hop : openNeighbourhood σ ⊆ cylinder := fun _ hq => hcl ⟨hq.1, hq.2.le⟩
  ext x
  rw [mem_union, Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq]
  rcases D₁.notMem_slabs_or x with hn₁ | ⟨i, p, hp, rfl⟩
  · rcases D₂.notMem_slabs_or x with hn₂ | ⟨i, p, hp, rfl⟩
    · rw [hoff x hn₁ hn₂]
      exact ⟨fun h0 => Or.inl ⟨h0, notMem_iUnion_scaledTube D₁ hop hn₁⟩,
        fun h' => h'.elim And.left fun h' => absurd h' (notMem_iUnion_scaledTube D₂ hcl hn₂)⟩
    · rw [chart_mem_iUnion_scaledTube_iff D₂ hcl i hp,
        and_iff_left (notMem_iUnion_scaledTube D₁ hop hn₁)]
      set τ := D₂.height i
      have hτ := D₂.height_pos i
      set u := p.2 / τ
      have hp' : (p.1, τ * u) = p := by rw [mul_div_cancel₀ _ hτ.ne']
      have hu : |u| ≤ 1 := by
        rw [abs_div, abs_of_pos hτ, div_le_one hτ]
        exact abs_le.2 hp.2
      obtain ⟨hpos, hzero⟩ := h₂ i p hp
      have hg : 0 ≤ g (D₂.chart i p) ↔ handleModel τ p ≤ 0 := by
        rw [← not_lt, ← neg_pos, hpos, not_lt]
      have hk : 0 ≤ k₁ (D₂.chart i p) ↔ 1 ≤ ‖p.1‖ := by
        rw [← not_lt, ← neg_pos, ← hneg, (D₂.isMeridianChart i).pos_iff p (D₂.slab_subset i hp),
          not_lt]
      have := (hprof τ hτ p.1 u).2 hu
      rw [hp'] at this
      rw [hg, this, hk]
      refine ⟨fun h' => ?_, fun h' => h'.imp_right And.right⟩
      by_cases hz : 1 ≤ ‖p.1‖
      · exact Or.inl hz
      · exact Or.inr ⟨(not_le.1 hz).le, h'.resolve_left hz⟩
  · have hn₂ : D₁.chart i p ∉ D₂.slabs := disjoint_left.1 hd (D₁.mem_slabs hp)
    rw [or_iff_left (notMem_iUnion_scaledTube D₂ hcl hn₂),
      chart_mem_iUnion_scaledTube_iff D₁ hop i hp]
    set τ := D₁.height i
    have hτ := D₁.height_pos i
    set u := p.2 / τ
    have hp' : (p.1, τ * u) = p := by rw [mul_div_cancel₀ _ hτ.ne']
    obtain ⟨hpos, hzero⟩ := h₁ i p hp
    have hg : 0 ≤ g (D₁.chart i p) ↔ 0 ≤ handleModel τ p := by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hpos, eq_comm (a := (0 : ℝ)), hzero,
        eq_comm (a := (0 : ℝ))]
    have := (hprof τ hτ p.1 u).1
    rw [hp'] at this
    rw [hg, this, (D₁.isMeridianChart i).nonneg_iff (D₁.slab_subset i hp)]
    exact ⟨fun h' => ⟨h'.1, fun hm => (hm.2.trans_le h'.2).false⟩,
      fun h' => ⟨h'.1, not_lt.1 fun hlt => h'.2 ⟨h'.1, hlt⟩⟩⟩

/-- The zero set of a smooth function regular on it is a smooth surface. -/
theorem isSmoothSurface_zeros [T2Space N] [IsManifold (𝓡 3) ∞ N] {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) :
    Manifold3.IsSmoothSurface {x | g x = 0} := by
  intro x hx
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v ≠ (0 : ℝ) := by
    by_contra hc
    push Not at hc
    exact hreg x hx (ContinuousLinearMap.ext hc)
  obtain ⟨ψ, hxψ, -, hψg, hψ, hψ'⟩ :=
    exists_levelCoordinates isOpen_univ hg.contMDiffOn (mem_univ x) hv
  let L := FourPuncturedSphere.pictureEquiv
  let φ := ψ.transHomeomorph L.toHomeomorph
  refine ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target,
    L.contDiff.contMDiff.comp_contMDiffOn hψ,
    hψ'.comp L.symm.contDiff.contMDiff.contMDiffOn fun y hy => hy⟩, hxψ, ?_⟩
  have hlast : ∀ q : ℂ × ℝ, L q 2 = q.2 := fun q => by simp [L]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨hys, hy⟩, rfl⟩
    refine ⟨φ.map_source hys, fun i hi => ?_⟩
    obtain rfl : i = 2 := by omega
    show L (ψ y) 2 = 0
    rw [hlast, hψg y hys]
    exact hy
  · rintro p ⟨hp, hp2⟩
    refine ⟨φ.symm p, ⟨φ.map_target hp, ?_⟩, φ.right_inv hp⟩
    show g (φ.symm p) = 0
    rw [← hψg _ (φ.map_target hp), ← hlast]
    have h2 := hp2 (2 : Fin 3) le_rfl
    rwa [← show φ (φ.symm p) = p from φ.right_inv hp] at h2

variable {P : SystemPair f₀ h}

/-- The discs of a pair with disjoint slabs are pairwise different. -/
theorem injective_pairDiscs (hd : Disjoint P.left.slabs P.right.slabs) :
    Injective (Sum.elim P.left.disc P.right.disc) := by
  have hne : ∀ {k : N → ℝ} (D : DiscSystem k) i, D.chart i (0, 0) ∈ D.disc i := fun D i =>
    ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
  · exact congrArg _ (by_contra fun hne' => disjoint_left.1 (P.left.pairwise_disjoint hne')
      (P.left.disc_subset_slab i (hne _ i)) (P.left.disc_subset_slab j (hij ▸ hne _ i)))
  · exact (disjoint_left.1 hd (P.left.discs_subset_slabs (mem_iUnion.2 ⟨i, hne _ i⟩))
      (P.right.discs_subset_slabs (mem_iUnion.2 ⟨j, hij ▸ hne P.left i⟩))).elim
  · exact (disjoint_left.1 hd (P.left.discs_subset_slabs (mem_iUnion.2 ⟨j, hne _ j⟩))
      (P.right.discs_subset_slabs (mem_iUnion.2 ⟨i, hij ▸ hne P.left j⟩))).elim
  · exact congrArg _ (by_contra fun hne' => disjoint_left.1 (P.right.pairwise_disjoint hne')
      (P.right.disc_subset_slab i (hne _ i)) (P.right.disc_subset_slab j (hij ▸ hne _ i)))

/-- The discs of a pair with disjoint slabs and essential rims are a weakly reducing collection. -/
theorem isWeaklyReducingCollection_pair [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hd : Disjoint P.left.slabs P.right.slabs)
    (hE₁ : CassonGordon.EssentialRims P.left) (hE₂ : CassonGordon.EssentialRims P.right)
    (hl : 0 < P.left.card) (hr : 0 < P.right.card)
    (hS₁ : frontier {x | 0 ≤ h x} = {x | h x = 0})
    (hS₂ : frontier {x | h x ≤ 0} = {x | h x = 0}) :
    IsWeaklyReducingCollection {x | 0 ≤ h x} {x | h x ≤ 0} (range P.left.disc)
      (range P.right.disc) := by
  have h1 := fun i => isEssentialDiscIn_disc P.left hE₁ rfl hS₁ i
  have h2 := fun i => isEssentialDiscIn_disc P.right hE₂ (H := {x | h x ≤ 0}) (by simp)
    (hS₂.trans (by simp)) i
  refine ⟨finite_range _, finite_range _, ⟨_, mem_range_self (⟨0, hl⟩ : Fin P.left.card)⟩,
    ⟨_, mem_range_self (⟨0, hr⟩ : Fin P.right.card)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (h1 i).1
  · rintro _ ⟨i, rfl⟩
    exact (h2 i).1
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact (P.left.pairwise_disjoint fun e => hij (congrArg _ e)).mono
      (P.left.disc_subset_slab i) (P.left.disc_subset_slab j)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact (P.right.pairwise_disjoint fun e => hij (congrArg _ e)).mono
      (P.right.disc_subset_slab i) (P.right.disc_subset_slab j)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hd.mono (inter_subset_left.trans ((subset_iUnion _ i).trans P.left.discs_subset_slabs))
      (inter_subset_left.trans ((subset_iUnion _ j).trans P.right.discs_subset_slabs))

/-- **The two sides of a double cut are a compression** along the discs of the pair. -/
theorem isCompression_pair [T2Space N] [IsManifold (𝓡 3) ∞ N] (C : PairCut P)
    (hl : 0 < P.left.card) :
    IsCompression {x | 0 ≤ h x} {x | h x ≤ 0} (range P.left.disc) (range P.right.disc)
      {x | 0 ≤ C.g x} {x | C.g x ≤ 0} := by
  obtain ⟨σ, hσc, hσ, hprof⟩ := exists_capProfile
  set d := Sum.elim P.left.disc P.right.disc
  have hinj : Injective d := injective_pairDiscs C.disjoint_slabs
  let T : Fin P.left.card ⊕ Fin P.right.card → PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) N ∞ :=
    Sum.elim (scaledTube P.left) (scaledTube P.right)
  let e := Function.extend d T fun _ => scaledTube P.left ⟨0, hl⟩
  have he₁ : ∀ i, e (P.left.disc i) = scaledTube P.left i := fun i =>
    hinj.extend_apply T _ (Sum.inl i)
  have he₂ : ∀ i, e (P.right.disc i) = scaledTube P.right i := fun i =>
    hinj.extend_apply T _ (Sum.inr i)
  have hcyl : ∀ {k : N → ℝ} (D : DiscSystem k) i,
      scaledTube D i '' cylinder ⊆ D.chart i '' slab (D.height i) := by
    rintro k D i _ ⟨q, hq, rfl⟩
    exact ⟨_, mem_slab_of_mem_cylinder D i hq, rfl⟩
  refine ⟨e, fun _ => σ, ?_, ?_, ?_, fun D _ => ⟨hσc, hσ⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [he₁]
    exact isTube_scaledTube P.left i rfl
  · rintro _ ⟨i, rfl⟩
    rw [he₂]
    exact isTube_scaledTube P.right i (by simp)
  · intro D hD E hE hne
    simp only [Function.onFun]
    rcases hD with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hE with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [he₁, he₂]
    · exact (P.left.pairwise_disjoint fun e' => hne (congrArg _ e')).mono (hcyl _ i) (hcyl _ j)
    · exact C.disjoint_slabs.mono ((hcyl _ i).trans (subset_iUnion_of_subset i Subset.rfl))
        ((hcyl _ j).trans (subset_iUnion_of_subset j Subset.rfl))
    · exact C.disjoint_slabs.symm.mono ((hcyl _ i).trans (subset_iUnion_of_subset i Subset.rfl))
        ((hcyl _ j).trans (subset_iUnion_of_subset j Subset.rfl))
    · exact (P.right.pairwise_disjoint fun e' => hne (congrArg _ e')).mono (hcyl _ i) (hcyl _ j)
  · simp only [biUnion_range, he₁, he₂]
    refine compressedPiece_eq (fun _ => rfl) P.left P.right C.disjoint_slabs
      (pos_iff_chart_left C) (fun i p hp => pos_iff_chart_right C i hp)
      (fun x hx₁ hx₂ => ?_) (fun z hz => ⟨(hσ z hz).1, (hσ z hz).2.1⟩) hprof
    obtain ⟨hp, hz⟩ := pos_iff_off C hx₁ hx₂
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hp, eq_comm, hz, eq_comm]
  · simp only [biUnion_range, he₁, he₂]
    rw [show {x | C.g x ≤ 0} = {x | 0 ≤ -C.g x} by simp,
      show {x | h x ≤ 0} = {x | 0 ≤ -h x} by simp]
    refine compressedPiece_eq (k₁ := fun x => -h x) (g := fun x => -C.g x)
      (fun x => (neg_neg (h x)).symm) P.right P.left
      C.disjoint_slabs.symm (fun i p hp => pos_iff_chart_right C i hp)
      (fun i p hp => by simpa only [neg_neg] using pos_iff_chart_left C i hp)
      (fun x hx₁ hx₂ => ?_) (fun z hz => ⟨(hσ z hz).1, (hσ z hz).2.1⟩) hprof
    rw [neg_nonneg, neg_nonneg, ← not_lt, ← not_lt, (pos_iff_off C hx₂ hx₁).1]
  · rw [show {x | 0 ≤ C.g x} ∩ {x | C.g x ≤ 0} = {x | C.g x = 0} from
      Set.ext fun x => ⟨fun hx => le_antisymm hx.2 hx.1, fun (hx : C.g x = 0) => ⟨hx.ge, hx.le⟩⟩]
    exact isSmoothSurface_zeros C.isCut_left'.contMDiff C.isCut_left'.regular

end StandardForms.CassonGordon
