import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Homotopy.Lifting

/-!
# Collared walls in a simply connected space

A locally finite disjoint family of connected walls with collars in a simply connected space:
each wall has a side function, the lift of a map to the circle, so it separates the space, and
each side is slid off the open collar.

## Main definitions

* `Canon.CollaredWalls`: walls with disjoint collars.
* `Canon.CollaredWalls.core`: what is left outside the open collars not in a given set.

## Main results

* `Canon.CollaredWalls.exists_isSide`: a wall has a side function.
* `Canon.CollaredWalls.IsSide.exists_slide`: sliding a side along its collar.
-/

noncomputable section

open Set Topology Function

namespace Canon

/-- Walls in `W` with disjoint collars of width two on both sides. -/
structure CollaredWalls (ι W : Type*) [TopologicalSpace W] where
  /-- The walls. -/
  wall : ι → Set W
  /-- The collars. -/
  collar : ∀ i, wall i × Icc (-2 : ℝ) 2 → W
  /-- The walls are connected. -/
  isConnected : ∀ i, IsConnected (wall i)
  /-- The collars are closed embeddings. -/
  isClosedEmbedding : ∀ i, IsClosedEmbedding (collar i)
  /-- The middle of a collar is its wall. -/
  collar_zero : ∀ i x, collar i (x, ⟨0, by norm_num⟩) = x
  /-- The open collars are open. -/
  isOpen_inside : ∀ i, IsOpen (collar i '' {q | |(q.2 : ℝ)| < 2})
  /-- The collars are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (collar i)) (range (collar j))
  /-- The collars are locally finite. -/
  locallyFinite : LocallyFinite fun i => range (collar i)

namespace CollaredWalls

variable {ι W : Type*} [TopologicalSpace W] (𝒲 : CollaredWalls ι W)

/-- The open collar of width one of a wall. -/
def slab (i : ι) : Set W := 𝒲.collar i '' {q | |(q.2 : ℝ)| < 1}

/-- What is left outside the slabs of the walls not in `F`. -/
def core (F : Set ι) : Set W := (⋃ i ∈ Fᶜ, 𝒲.slab i)ᶜ

/-- The heights of a collar read backwards. -/
def reverseHeight : Icc (-2 : ℝ) 2 ≃ₜ Icc (-2 : ℝ) 2 where
  toFun t := ⟨-t, by obtain ⟨h1, h2⟩ := t.2; constructor <;> linarith⟩
  invFun t := ⟨-t, by obtain ⟨h1, h2⟩ := t.2; constructor <;> linarith⟩
  left_inv t := by simp
  right_inv t := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem image_comp_reverseHeight (i : ι) (r : ℝ) :
    (fun q : 𝒲.wall i × Icc (-2 : ℝ) 2 => 𝒲.collar i (q.1, reverseHeight q.2)) ''
        {q | |(q.2 : ℝ)| < r} =
      𝒲.collar i '' {q | |(q.2 : ℝ)| < r} := by
  ext w
  constructor <;> rintro ⟨q, hq, rfl⟩ <;>
    exact ⟨(q.1, reverseHeight q.2), by simpa [reverseHeight] using hq, by simp [reverseHeight]⟩

/-- The same walls with the collars read backwards. -/
def flip : CollaredWalls ι W where
  wall := 𝒲.wall
  collar i q := 𝒲.collar i (q.1, reverseHeight q.2)
  isConnected := 𝒲.isConnected
  isClosedEmbedding i := (𝒲.isClosedEmbedding i).comp
    ((Homeomorph.refl _).prodCongr reverseHeight).isClosedEmbedding
  collar_zero i x := by simpa [reverseHeight] using 𝒲.collar_zero i x
  isOpen_inside i := by
    rw [image_comp_reverseHeight]
    exact 𝒲.isOpen_inside i
  disjoint i j hij := ((𝒲.disjoint hij).mono_left
    (range_subset_iff.2 fun q => mem_range_self _)).mono_right
      (range_subset_iff.2 fun q => mem_range_self _)
  locallyFinite := 𝒲.locallyFinite.subset fun _ => range_subset_iff.2 fun q => mem_range_self _

@[simp] theorem flip_slab (i : ι) : 𝒲.flip.slab i = 𝒲.slab i := 𝒲.image_comp_reverseHeight i 1

@[simp] theorem flip_core (F : Set ι) : 𝒲.flip.core F = 𝒲.core F := by simp [core]

theorem isOpen_slab (i : ι) : IsOpen (𝒲.slab i) := by
  have hV : IsClosed (𝒲.collar i '' {q | |(q.2 : ℝ)| < 1}ᶜ) := (𝒲.isClosedEmbedding i).isClosedMap _
    (isOpen_lt (by fun_prop) continuous_const).isClosed_compl
  have : 𝒲.slab i =
      𝒲.collar i '' {q | |(q.2 : ℝ)| < 2} \ 𝒲.collar i '' {q | |(q.2 : ℝ)| < 1}ᶜ := by
    rw [slab, ← image_sdiff (𝒲.isClosedEmbedding i).injective]
    congr 1
    ext q
    simp only [mem_ofPred_eq, mem_sdiff, mem_compl_iff, not_not]
    exact ⟨fun h => ⟨h.trans (by norm_num), h⟩, And.right⟩
  rw [this]
  exact (𝒲.isOpen_inside i).sdiff hV

theorem slab_subset_range (i : ι) : 𝒲.slab i ⊆ range (𝒲.collar i) := image_subset_range _ _

theorem isClosed_core (F : Set ι) : IsClosed (𝒲.core F) :=
  (isOpen_biUnion fun i _ => 𝒲.isOpen_slab i).isClosed_compl

theorem mem_core {F : Set ι} {w : W} : w ∈ 𝒲.core F ↔ ∀ i ∉ F, w ∉ 𝒲.slab i := by
  simp [core]

theorem core_mono {F G : Set ι} (h : F ⊆ G) : 𝒲.core F ⊆ 𝒲.core G := fun _ hw =>
  𝒲.mem_core.2 fun i hi => 𝒲.mem_core.1 hw i fun hF => hi (h hF)

theorem collar_notMem_slab {i j : ι} (h : i ≠ j) (q : 𝒲.wall i × Icc (-2 : ℝ) 2) :
    𝒲.collar i q ∉ 𝒲.slab j :=
  fun hq => disjoint_left.1 (𝒲.disjoint h) (mem_range_self q) (𝒲.slab_subset_range j hq)

theorem range_collar_subset_core {i : ι} {F : Set ι} (hi : i ∈ F) :
    range (𝒲.collar i) ⊆ 𝒲.core F := by
  rintro _ ⟨q, rfl⟩
  exact 𝒲.mem_core.2 fun j hj => 𝒲.collar_notMem_slab (fun h : i = j => hj (h ▸ hi)) q

theorem collar_notMem_slab_self {i : ι} {q : 𝒲.wall i × Icc (-2 : ℝ) 2}
    (h : 1 ≤ |(q.2 : ℝ)|) : 𝒲.collar i q ∉ 𝒲.slab i := fun ⟨r, hr, hrq⟩ => by
  rw [(𝒲.isClosedEmbedding i).injective hrq] at hr
  exact not_lt.2 h hr

theorem isPreconnected_range_collar (i : ι) : IsPreconnected (range (𝒲.collar i)) := by
  have : PreconnectedSpace (𝒲.wall i) := Subtype.preconnectedSpace (𝒲.isConnected i).isPreconnected
  have : PreconnectedSpace (Icc (-2 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Icc
  exact isPreconnected_range (𝒲.isClosedEmbedding i).continuous

/-- A side function of the wall `i`: the height in its slab, at least one in size elsewhere. -/
structure IsSide (i : ι) (L : C(W, ℝ)) : Prop where
  /-- In the slab it is the height. -/
  apply_collar : ∀ q, |(q.2 : ℝ)| ≤ 1 → L (𝒲.collar i q) = q.2
  /-- Elsewhere it is at least one in size. -/
  one_le_abs : ∀ w ∉ 𝒲.slab i, 1 ≤ |L w|

variable {𝒲} {i : ι} {L : C(W, ℝ)}

theorem IsSide.flip (hL : 𝒲.IsSide i L) : 𝒲.flip.IsSide i (-L) where
  apply_collar q hq := by
    show -L (𝒲.collar i _) = _
    rw [hL.apply_collar _ (by simpa [reverseHeight] using hq)]
    simp [reverseHeight]
  one_le_abs w hw := by
    rw [flip_slab] at hw
    simpa using hL.one_le_abs w hw

/-- A preconnected set off the slab lies on one side. -/
theorem IsSide.one_le_of_isPreconnected (hL : 𝒲.IsSide i L) {S : Set W} (hS : IsPreconnected S)
    (hd : Disjoint S (𝒲.slab i)) {w : W} (hw : w ∈ S) (h : 0 ≤ L w) {y : W} (hy : y ∈ S) :
    1 ≤ L y := by
  by_contra h1
  rcases le_abs.1 (hL.one_le_abs y (disjoint_left.1 hd hy)) with h2 | h2
  · exact h1 h2
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hy hw L.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (L y) (L w) from ⟨by linarith, h⟩)
  have := hL.one_le_abs z (disjoint_left.1 hd hz)
  rw [hz0] at this
  norm_num at this

/-- The side function has the sign of the height on the whole collar. -/
theorem IsSide.zero_le_collar_iff (hL : 𝒲.IsSide i L) (q : 𝒲.wall i × Icc (-2 : ℝ) 2) :
    0 ≤ L (𝒲.collar i q) ↔ 0 ≤ (q.2 : ℝ) := by
  by_cases hq : |(q.2 : ℝ)| ≤ 1
  · rw [hL.apply_collar q hq]
  rw [not_le] at hq
  let S : Set W := 𝒲.collar i '' ((fun t => (q.1, t)) ''
    ((↑) ⁻¹' (if 0 ≤ (q.2 : ℝ) then Icc (1 : ℝ) 2 else Icc (-2) (-1))))
  have hS : IsPreconnected S := by
    refine (IsPreconnected.image (IsInducing.subtypeVal.isPreconnected_image.1 ?_) _
      (continuous_const.prodMk continuous_id).continuousOn).image _
        (𝒲.isClosedEmbedding i).continuous.continuousOn
    split_ifs <;>
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (Icc_subset_Icc (by norm_num) (by norm_num))]
      <;> exact isPreconnected_Icc
  have hd : Disjoint S (𝒲.slab i) := disjoint_left.2 fun _ ⟨_, ⟨t, ht, he⟩, hw⟩ => by
    subst hw he
    refine 𝒲.collar_notMem_slab_self ?_
    simp only [mem_preimage] at ht
    rw [le_abs]
    split_ifs at ht
    exacts [.inl ht.1, .inr (by linarith [ht.2])]
  by_cases h0 : 0 ≤ (q.2 : ℝ)
  · refine iff_of_true (zero_le_one.trans (hL.one_le_of_isPreconnected hS hd
      (w := 𝒲.collar i (q.1, ⟨1, by norm_num⟩)) ?_
      (by rw [hL.apply_collar _ (by simp)]; simp) ?_)) h0
    · exact ⟨_, ⟨⟨1, by norm_num⟩, by simp [h0], rfl⟩, rfl⟩
    · rw [abs_of_nonneg h0] at hq
      exact ⟨q, ⟨q.2, by simp [h0, hq.le, q.2.2.2], rfl⟩, rfl⟩
  · refine iff_of_false (fun h => ?_) h0
    have h1 := hL.one_le_of_isPreconnected hS hd (w := 𝒲.collar i q) ?_ h
      (y := 𝒲.collar i (q.1, ⟨-1, by norm_num⟩)) ⟨_, ⟨⟨-1, by norm_num⟩, by simp [h0], rfl⟩, rfl⟩
    · rw [hL.apply_collar _ (by simp)] at h1
      norm_num at h1
    · rw [abs_of_neg (not_le.1 h0)] at hq
      exact ⟨q, ⟨q.2, by simp [h0, q.2.2.1]; linarith, rfl⟩, rfl⟩

/-- The side function vanishes exactly on the wall. -/
theorem IsSide.eq_zero_iff (hL : 𝒲.IsSide i L) (w : W) : L w = 0 ↔ w ∈ 𝒲.wall i := by
  constructor
  · intro h
    by_cases hw : w ∈ 𝒲.slab i
    · obtain ⟨q, hq, rfl⟩ := hw
      rw [hL.apply_collar q (le_of_lt hq)] at h
      obtain ⟨x, t⟩ := q
      obtain rfl : t = ⟨0, by norm_num⟩ := Subtype.ext h
      exact (𝒲.collar_zero i x).symm ▸ x.2
    · have := hL.one_le_abs w hw
      rw [h] at this
      norm_num at this
  · intro hw
    have h := hL.apply_collar (⟨w, hw⟩, ⟨0, by norm_num⟩) (by simp)
    rwa [𝒲.collar_zero] at h

variable (𝒲)

/-- In a simply connected space every collared wall has a side function. -/
theorem exists_isSide [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] (i : ι) :
    ∃ L, 𝒲.IsSide i L := by
  let φ : 𝒲.wall i × Icc (-2 : ℝ) 2 → ℝ := fun q => Real.pi * (max (-1) (min 1 (q.2 : ℝ)) + 1)
  let θ : W → Circle := extend (𝒲.collar i) (fun q => Circle.exp (φ q)) 1
  have hin : ∀ q, θ (𝒲.collar i q) = Circle.exp (φ q) := fun q =>
    (𝒲.isClosedEmbedding i).injective.extend_apply _ _ q
  have hone : ∀ w ∉ 𝒲.slab i, θ w = 1 := fun w hw => by
    by_cases hr : w ∈ range (𝒲.collar i)
    · obtain ⟨q, rfl⟩ := hr
      rw [hin]
      have hq : 1 ≤ |(q.2 : ℝ)| := not_lt.1 fun h => hw ⟨q, h, rfl⟩
      rcases le_abs.1 hq with h | h
      · simp only [φ]
        rw [min_eq_left h, max_eq_right (by norm_num), show Real.pi * (1 + 1) = 2 * Real.pi by ring]
        exact Circle.exp_two_pi
      · simp only [φ]
        rw [min_eq_right (by linarith), max_eq_left (by linarith), neg_add_cancel, mul_zero]
        exact Circle.exp_zero
    · exact extend_apply' _ _ _ hr
  have hθ : Continuous θ := by
    rw [← continuousOn_univ, ← union_compl_self (𝒲.slab i)]
    refine ((ContinuousOn.union_of_isClosed (s := range (𝒲.collar i)) (t := (𝒲.slab i)ᶜ) ?_
      (continuousOn_const.congr hone) (𝒲.isClosedEmbedding i).isClosed_range
      (𝒲.isOpen_slab i).isClosed_compl)).mono
        (union_subset_union_left _ (𝒲.slab_subset_range i))
    rw [continuousOn_iff_continuous_domRestrict]
    refine (show Continuous fun w => Circle.exp
      (φ ((𝒲.isClosedEmbedding i).isEmbedding.toHomeomorph.symm w)) by fun_prop).congr fun w => ?_
    obtain ⟨q, hq⟩ := w.2
    obtain rfl : w = (𝒲.isClosedEmbedding i).isEmbedding.toHomeomorph q := Subtype.ext hq.symm
    simp [hin, Set.domRestrict]
  obtain ⟨x₀, hx₀⟩ := (𝒲.isConnected i).nonempty
  let z : 𝒲.wall i × Icc (-2 : ℝ) 2 := (⟨x₀, hx₀⟩, ⟨0, by norm_num⟩)
  obtain ⟨H, ⟨hH0, hH⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨θ, hθ⟩ : C(W, Circle)) (𝒲.collar i z) Real.pi (by simp [hin, φ, z])
  have hHθ : ∀ w, Circle.exp (H w) = θ w := fun w => congrFun hH w
  refine ⟨⟨fun w => H w / Real.pi - 1, by fun_prop⟩, ⟨fun q hq => ?_, fun w hw => ?_⟩⟩
  · have : PreconnectedSpace (𝒲.wall i) :=
      Subtype.preconnectedSpace (𝒲.isConnected i).isPreconnected
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    let κ : 𝒲.wall i × Icc (-1 : ℝ) 1 → 𝒲.wall i × Icc (-2 : ℝ) 2 := fun p =>
      (p.1, ⟨p.2, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)
    have hκ : Continuous κ := by fun_prop
    have heq := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun p => H (𝒲.collar i (κ p))) (g₂ := fun p => φ (κ p))
      (H.continuous.comp ((𝒲.isClosedEmbedding i).continuous.comp hκ))
      ((show Continuous φ by fun_prop).comp hκ)
      (funext fun p => (hHθ _).trans (hin _)) (⟨x₀, hx₀⟩, ⟨0, by norm_num⟩)
      (by simpa [φ, κ, z] using hH0)
    have h := congrFun heq (q.1, ⟨q.2, abs_le.1 hq⟩)
    simp only [κ, φ] at h
    show H (𝒲.collar i q) / Real.pi - 1 = q.2
    rw [h, min_eq_right (abs_le.1 hq).2, max_eq_right (abs_le.1 hq).1]
    field_simp
    ring
  · obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 ((hHθ w).trans (hone w hw))
    show 1 ≤ |H w / Real.pi - 1|
    rw [hk, show (k : ℝ) * (2 * Real.pi) / Real.pi - 1 = ((2 * k - 1 : ℤ) : ℝ) by
      push_cast; field_simp]
    exact_mod_cast Int.one_le_abs (by omega)

variable {𝒲}

/-- A side slides along its collar by a map of the heights that fixes two. -/
theorem IsSide.exists_slide (hL : 𝒲.IsSide i L) {a : ℝ → ℝ} (ha : Continuous a) (ha2 : a 2 = 2)
    (hmaps : MapsTo a (Icc 0 2) (Icc 0 2)) :
    ∃ g : W → W, ContinuousOn g {w | 0 ≤ L w} ∧
      (∀ q (h : 0 ≤ (q.2 : ℝ)), g (𝒲.collar i q) = 𝒲.collar i (q.1,
        ⟨a q.2, (Icc_subset_Icc (by norm_num) le_rfl) (hmaps ⟨h, q.2.2.2⟩)⟩)) ∧
      ∀ w ∉ range (𝒲.collar i), g w = w := by
  let a' : Icc (-2 : ℝ) 2 → Icc (-2 : ℝ) 2 := fun t => projIcc _ _ (by norm_num) (a t)
  let g : W → W := extend (𝒲.collar i) (fun q => 𝒲.collar i (q.1, a' q.2)) id
  have hin : ∀ q, g (𝒲.collar i q) = 𝒲.collar i (q.1, a' q.2) := fun q =>
    (𝒲.isClosedEmbedding i).injective.extend_apply _ _ q
  have hout : ∀ w ∉ range (𝒲.collar i), g w = w := fun w hw => extend_apply' _ _ _ hw
  refine ⟨g, ?_, fun q h => ?_, hout⟩
  · refine ((ContinuousOn.union_of_isClosed (s := range (𝒲.collar i))
      (t := {w | 0 ≤ L w} \ 𝒲.collar i '' {q | |(q.2 : ℝ)| < 2}) ?_ ?_
      (𝒲.isClosedEmbedding i).isClosed_range
      ((isClosed_le continuous_const L.continuous).sdiff (𝒲.isOpen_inside i))).mono fun w hw => ?_)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (show Continuous fun w => 𝒲.collar i
        (((𝒲.isClosedEmbedding i).isEmbedding.toHomeomorph.symm w).1,
          a' ((𝒲.isClosedEmbedding i).isEmbedding.toHomeomorph.symm w).2) from
        (𝒲.isClosedEmbedding i).continuous.comp (by fun_prop)).congr fun w => ?_
      obtain ⟨q, hq⟩ := w.2
      obtain rfl : w = (𝒲.isClosedEmbedding i).isEmbedding.toHomeomorph q := Subtype.ext hq.symm
      simp [hin, Set.domRestrict]
    · refine continuousOn_id.congr fun w ⟨hw, hwO⟩ => ?_
      by_cases hr : w ∈ range (𝒲.collar i)
      · obtain ⟨q, rfl⟩ := hr
        have h0 := (hL.zero_le_collar_iff q).1 hw
        have h2 : (q.2 : ℝ) = 2 := le_antisymm q.2.2.2 (not_lt.1 fun h => hwO ⟨q, by
          show |(q.2 : ℝ)| < 2
          rwa [abs_of_nonneg h0], rfl⟩)
        rw [hin, id]
        refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
        simp [a', h2, ha2]
      · exact hout w hr
    · by_cases hO : w ∈ 𝒲.collar i '' {q | |(q.2 : ℝ)| < 2}
      exacts [.inl (image_subset_range _ _ hO), .inr ⟨hw, hO⟩]
  · rw [hin]
    exact congrArg _ (Prod.ext rfl (projIcc_of_mem (show (-2 : ℝ) ≤ 2 by norm_num) _))


end CollaredWalls

end Canon
