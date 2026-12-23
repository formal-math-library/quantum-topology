import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.LocallyConstant.Basic

/-!
# A band of a surface and what is left off it

A closed set has a band of half width two whose inside is open, and meets a further closed set
where the band does. Maps of the heights that fix plus and minus two move the band and fix what is
off it. So the complement of the set retracts onto the core, what is left off the band of half
width one, and the boundary of the core is squeezed onto the union of the two sets.

## Main definitions

* `Canon.SurfaceBand`: the band.
* `Canon.SurfaceBand.core`, `Canon.SurfaceBand.edge`
* `Canon.SurfaceBand.bandMap`: heights over corresponding points.
* `Canon.SurfaceBand.slide`: the homotopy moving the heights.

## Main results

* `Canon.SurfaceBand.exists_path_core`: a path off the set between core points goes into the core.
-/

noncomputable section

open Set Filter Topology Function
open scoped unitInterval

namespace Canon

/-- A band of half width two round `S`, product along `A₀`. -/
structure SurfaceBand {M : Type*} [TopologicalSpace M] (A₀ S : Set M) where
  /-- The band. -/
  band : S × Icc (-2 : ℝ) 2 → M
  /-- The band is a closed embedding. -/
  isClosedEmbedding : IsClosedEmbedding band
  /-- Its inside is open. -/
  isOpen_inside : IsOpen (band '' {q | |(q.2 : ℝ)| < 2})
  /-- Its middle is the set. -/
  band_zero : ∀ x, band (x, ⟨0, by norm_num⟩) = x
  /-- It meets `A₀` over the points of `A₀`. -/
  band_mem_iff : ∀ q, band q ∈ A₀ ↔ (q.1 : M) ∈ A₀

namespace SurfaceBand

/-- A height read forwards or backwards. -/
def turn (ε : Bool) (t : Icc (-2 : ℝ) 2) : Icc (-2 : ℝ) 2 :=
  ⟨if ε then (t : ℝ) else -t, by
    split_ifs
    exacts [t.2, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩]⟩

theorem turn_turn (ε : Bool) (t : Icc (-2 : ℝ) 2) : turn ε (turn ε t) = t := by
  cases ε <;> simp [turn]

@[simp] theorem abs_turn (ε : Bool) (t : Icc (-2 : ℝ) 2) : |(turn ε t : ℝ)| = |(t : ℝ)| := by
  cases ε <;> simp [turn]

/-- The heights of size at least one are squeezed onto all the heights. -/
def squeeze (t : ℝ) : ℝ :=
  max (2 * t - 2) 0 + min (2 * t + 2) 0

theorem continuous_squeeze : Continuous squeeze := by
  unfold squeeze
  fun_prop

theorem squeeze_neg (t : ℝ) : squeeze (-t) = -squeeze t := by
  unfold squeeze
  rcases le_total 1 t with h | h <;> rcases le_total t (-1) with h' | h'
  · linarith
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_left (by linarith),
      min_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_right (by linarith)]
    ring

theorem squeeze_two : squeeze 2 = 2 := by norm_num [squeeze]

theorem squeeze_neg_two : squeeze (-2) = -2 := by rw [squeeze_neg, squeeze_two]

theorem squeeze_one : squeeze 1 = 0 := by norm_num [squeeze]

theorem squeeze_neg_one : squeeze (-1) = 0 := by rw [squeeze_neg, squeeze_one, neg_zero]

theorem squeeze_mem {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) : squeeze t ∈ Icc (-2 : ℝ) 2 := by
  unfold squeeze
  rcases le_total (2 * t - 2) 0 with h | h
  · rw [max_eq_right h, zero_add]
    exact ⟨le_min (by linarith [ht.1]) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  · rw [max_eq_left h, min_eq_right (by linarith), add_zero]
    exact ⟨by linarith, by linarith [ht.2]⟩

/-- Above one the squeezed heights are positive. -/
theorem squeeze_pos {t : ℝ} (ht : 1 < t) : 0 < squeeze t := by
  rw [squeeze, max_eq_left (by linarith), min_eq_right (by linarith)]
  linarith

/-- A nonzero height is pushed out of the open unit interval, with its sign. -/
def pushOut (t : ℝ) : ℝ :=
  if 0 < t then max t 1 else min t (-1)

theorem one_le_abs_pushOut (t : ℝ) : 1 ≤ |pushOut t| := by
  unfold pushOut
  split_ifs
  · exact (le_max_right t 1).trans (le_abs_self _)
  · exact le_abs.2 (.inr (by linarith [min_le_right t (-1)]))

theorem pushOut_eq_self {t : ℝ} (ht : 1 ≤ |t|) : pushOut t = t := by
  unfold pushOut
  rcases le_abs.1 ht with h | h
  · rw [if_pos (one_pos.trans_le h), max_eq_left h]
  · rw [if_neg (by linarith), min_eq_left (by linarith)]

theorem pushOut_mem {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) : pushOut t ∈ Icc (-2 : ℝ) 2 := by
  unfold pushOut
  split_ifs
  · exact ⟨le_max_of_le_right (by norm_num), max_le ht.2 (by norm_num)⟩
  · exact ⟨le_min ht.1 (by norm_num), min_le_of_right_le (by norm_num)⟩

theorem continuousAt_pushOut {t : ℝ} (ht : t ≠ 0) : ContinuousAt pushOut t := by
  rcases ht.lt_or_gt with h | h
  · exact (continuous_id.min continuous_const).continuousAt.congr
      (eventuallyEq_of_mem (Iio_mem_nhds h) fun s hs => (if_neg (not_lt.2 (le_of_lt hs))).symm)
  · exact (continuous_id.max continuous_const).continuousAt.congr
      (eventuallyEq_of_mem (Ioi_mem_nhds h) fun s hs => (if_pos hs).symm)

variable {M : Type*} [TopologicalSpace M] {A₀ S : Set M} (u : SurfaceBand A₀ S)

/-- The open band of half width one. -/
def slab : Set M :=
  u.band '' {q | |(q.2 : ℝ)| < 1}

/-- What is left off the open band of half width one. -/
def core : Set M :=
  u.slabᶜ

/-- The part of `A₀` in the core with the two copies of `S`. -/
def edge : Set M :=
  A₀ ∩ u.core ∪ u.band '' {q | |(q.2 : ℝ)| = 1}

theorem band_mem_slab_iff (q : S × Icc (-2 : ℝ) 2) : u.band q ∈ u.slab ↔ |(q.2 : ℝ)| < 1 :=
  u.isClosedEmbedding.injective.mem_set_image

theorem band_mem_core_iff (q : S × Icc (-2 : ℝ) 2) : u.band q ∈ u.core ↔ 1 ≤ |(q.2 : ℝ)| := by
  rw [core, mem_compl_iff, band_mem_slab_iff, not_lt]

theorem isOpen_slab : IsOpen u.slab := by
  have hV : IsClosed (u.band '' {q | |(q.2 : ℝ)| < 1}ᶜ) := u.isClosedEmbedding.isClosedMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const).isClosed_compl
  have : u.slab = u.band '' {q | |(q.2 : ℝ)| < 2} \ u.band '' {q | |(q.2 : ℝ)| < 1}ᶜ := by
    rw [slab, ← image_sdiff u.isClosedEmbedding.injective]
    congr 1
    ext q
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_compl_iff, not_not]
    exact ⟨fun h => ⟨h.trans (by norm_num), h⟩, And.right⟩
  rw [this]
  exact u.isOpen_inside.sdiff hV

theorem isClosed_core : IsClosed u.core :=
  u.isOpen_slab.isClosed_compl

theorem core_subset_compl : u.core ⊆ Sᶜ := fun x hx h =>
  hx ⟨(⟨x, h⟩, ⟨0, by norm_num⟩), by simp, u.band_zero ⟨x, h⟩⟩

theorem edge_subset_core : u.edge ⊆ u.core :=
  union_subset inter_subset_right
    (image_subset_iff.2 fun q hq => (u.band_mem_core_iff q).2 (le_of_eq (Eq.symm hq)))

theorem band_mem_iff_mem (q : S × Icc (-2 : ℝ) 2) : u.band q ∈ S ↔ (q.2 : ℝ) = 0 := by
  constructor
  · intro h
    rw [← u.isClosedEmbedding.injective (u.band_zero ⟨u.band q, h⟩)]
  · intro h
    rw [show q = (q.1, ⟨0, by norm_num⟩) from Prod.ext rfl (Subtype.ext h), u.band_zero]
    exact q.1.2

/-- The heights of the band over corresponding points, turned along some components. -/
def bandMap {M' : Type*} [TopologicalSpace M'] {S' : Set M'} (g : S ≃ₜ S') {ε : S → Bool}
    (hε : IsLocallyConstant ε) :
    S × Icc (-2 : ℝ) 2 ≃ₜ S' × Icc (-2 : ℝ) 2 where
  toFun q := (g q.1, turn (ε q.1) q.2)
  invFun q := (g.symm q.1, turn (ε (g.symm q.1)) q.2)
  left_inv q := by simp [turn_turn]
  right_inv q := by simp [turn_turn]
  continuous_toFun := by
    have h : Continuous fun q : Bool × Icc (-2 : ℝ) 2 => turn q.1 q.2 :=
      continuous_prod_of_discrete_left.2 fun i => by
        cases i <;> simp only [turn, Bool.false_eq_true, if_false, if_true] <;> fun_prop
    exact (g.continuous.comp continuous_fst).prodMk
      (h.comp ((hε.continuous.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := by
    have h : Continuous fun q : Bool × Icc (-2 : ℝ) 2 => turn q.1 q.2 :=
      continuous_prod_of_discrete_left.2 fun i => by
        cases i <;> simp only [turn, Bool.false_eq_true, if_false, if_true] <;> fun_prop
    exact (g.symm.continuous.comp continuous_fst).prodMk
      (h.comp ((hε.continuous.comp (g.symm.continuous.comp continuous_fst)).prodMk
        continuous_snd))

/-- The height `t` moved the fraction `s` of the way to `f t`. -/
def moveHeight (f : ℝ → ℝ) (s : I) (t : Icc (-2 : ℝ) 2) : Icc (-2 : ℝ) 2 :=
  projIcc (-2) 2 (by norm_num) ((1 - (s : ℝ)) * t + s * f t)

theorem coe_moveHeight {f : ℝ → ℝ} {t : Icc (-2 : ℝ) 2} (hf : f t ∈ Icc (-2 : ℝ) 2) (s : I) :
    (moveHeight f s t : ℝ) = (1 - (s : ℝ)) * t + s * f t := by
  rw [moveHeight, projIcc_of_mem]
  exact (convex_Icc (-2 : ℝ) 2) t.2 hf (sub_nonneg.2 s.2.2) s.2.1 (by ring)

theorem moveHeight_zero (f : ℝ → ℝ) (t : Icc (-2 : ℝ) 2) : moveHeight f 0 t = t := by
  simp [moveHeight]

theorem moveHeight_eq_self {f : ℝ → ℝ} {t : Icc (-2 : ℝ) 2} (hf : f t = t) (s : I) :
    moveHeight f s t = t := by
  rw [moveHeight, hf, ← add_mul, sub_add_cancel, one_mul, projIcc_val]

/-- Squeezing commutes with turning. -/
theorem moveHeight_squeeze_turn (ε : Bool) (s : I) (t : Icc (-2 : ℝ) 2) :
    moveHeight squeeze s (turn ε t) = turn ε (moveHeight squeeze s t) := by
  refine Subtype.ext ?_
  rw [coe_moveHeight (squeeze_mem (turn ε t).2)]
  cases ε <;> simp [turn, coe_moveHeight (squeeze_mem t.2), squeeze_neg]
  ring

/-- A height one in size is squeezed to the middle. -/
theorem moveHeight_squeeze_one {t : Icc (-2 : ℝ) 2} (ht : |(t : ℝ)| = 1) :
    moveHeight squeeze 1 t = ⟨0, by norm_num⟩ := by
  refine Subtype.ext ?_
  rw [coe_moveHeight (squeeze_mem t.2)]
  rcases (abs_eq one_pos.le).1 ht with h | h <;> simp [h, squeeze_one, squeeze_neg_one]

/-- The homotopy that moves the heights in the band and fixes what is off it. -/
def slide (f : ℝ → ℝ) : I × M → M :=
  extend (Prod.map id u.band) (fun q => u.band (q.2.1, moveHeight f q.1 q.2.2)) Prod.snd

theorem slide_band (f : ℝ → ℝ) (s : I) (q : S × Icc (-2 : ℝ) 2) :
    u.slide f (s, u.band q) = u.band (q.1, moveHeight f s q.2) :=
  (injective_id.prodMap u.isClosedEmbedding.injective).extend_apply _ _ (s, q)

theorem slide_of_notMem (f : ℝ → ℝ) (s : I) {z : M} (hz : z ∉ range u.band) :
    u.slide f (s, z) = z :=
  extend_apply' _ _ _ fun ⟨q, hq⟩ => hz ⟨q.2, congrArg Prod.snd hq⟩

/-- Moving heights keeps `A₀`. -/
theorem slide_mem (f : ℝ → ℝ) (s : I) {z : M} (hz : z ∈ A₀) : u.slide f (s, z) ∈ A₀ := by
  by_cases h : z ∈ range u.band
  · obtain ⟨q, rfl⟩ := h
    rw [slide_band, u.band_mem_iff]
    exact (u.band_mem_iff q).1 hz
  · rwa [u.slide_of_notMem f s h]

theorem slide_zero (f : ℝ → ℝ) (z : M) : u.slide f (0, z) = z := by
  by_cases hz : z ∈ range u.band
  · obtain ⟨q, rfl⟩ := hz
    rw [slide_band, moveHeight_zero]
  · exact u.slide_of_notMem f 0 hz

theorem slide_pushOut_of_mem_core {z : M} (hz : z ∈ u.core) (s : I) :
    u.slide pushOut (s, z) = z := by
  by_cases h : z ∈ range u.band
  · obtain ⟨q, rfl⟩ := h
    rw [slide_band, moveHeight_eq_self (pushOut_eq_self ((u.band_mem_core_iff q).1 hz))]
  · exact u.slide_of_notMem _ s h

theorem slide_pushOut_one_mem_core (z : M) : u.slide pushOut (1, z) ∈ u.core := by
  by_cases h : z ∈ range u.band
  · obtain ⟨q, rfl⟩ := h
    rw [slide_band, band_mem_core_iff, coe_moveHeight (pushOut_mem q.2.2)]
    simpa using one_le_abs_pushOut (q.2 : ℝ)
  · rw [u.slide_of_notMem _ 1 h]
    exact fun hs => h (image_subset_range _ _ hs)

/-- The moved band is continuous on a set over which the map of the heights is continuous, as it
fixes plus and minus two. -/
theorem continuousOn_slide {f : ℝ → ℝ} (h2 : f 2 = 2) (h2' : f (-2) = -2) {Z : Set M}
    (hf : ∀ q, u.band q ∈ Z → ContinuousAt f (q.2 : ℝ)) :
    ContinuousOn (u.slide f) ((univ : Set I) ×ˢ Z) := by
  let O : Set M := u.band '' {q | |(q.2 : ℝ)| < 2}
  have hO : ∀ z ∉ O, ∀ s, u.slide f (s, z) = z := fun z hz s => by
    by_cases h : z ∈ range u.band
    · obtain ⟨q, rfl⟩ := h
      rw [slide_band, moveHeight_eq_self]
      have h2q : 2 ≤ |(q.2 : ℝ)| := not_lt.1 fun h => hz ⟨q, h, rfl⟩
      rcases le_abs.1 h2q with h | h
      · rw [le_antisymm q.2.2.2 h, h2]
      · rw [le_antisymm (by linarith) q.2.2.1, h2']
    · exact u.slide_of_notMem f s h
  have hcover : (univ : Set I) ×ˢ Z ⊆
      univ ×ˢ (range u.band ∩ Z) ∪ univ ×ˢ (Oᶜ ∩ Z) := fun p hp => by
    by_cases h : p.2 ∈ range u.band
    · exact .inl ⟨mem_univ _, h, hp.2⟩
    · exact .inr ⟨mem_univ _, fun hm => h (image_subset_range _ _ hm), hp.2⟩
  rintro ⟨s, z⟩ ⟨-, hz⟩
  refine ContinuousWithinAt.mono (.union ?_ ?_) hcover
  · by_cases h : z ∈ range u.band
    · obtain ⟨q, rfl⟩ := h
      have hj : IsClosedEmbedding (Prod.map id u.band : I × (S × Icc (-2 : ℝ) 2) → I × M) :=
        IsClosedEmbedding.id.prodMap u.isClosedEmbedding
      refine ContinuousWithinAt.mono ?_ (show univ ×ˢ (range u.band ∩ Z) ⊆
        range (Prod.map id u.band : I × (S × Icc (-2 : ℝ) 2) → I × M) from fun p hp => by
          rw [range_prodMap, range_id]
          exact ⟨mem_univ _, hp.2.1⟩)
      show Tendsto (u.slide f) (𝓝[range (Prod.map id u.band)] Prod.map id u.band (s, q)) _
      rw [← hj.isInducing.map_nhds_eq, tendsto_map'_iff]
      refine (show ContinuousAt (u.slide f ∘ Prod.map id u.band) (s, q) from ?_)
      rw [show u.slide f ∘ Prod.map id u.band =
        fun p : I × (S × Icc (-2 : ℝ) 2) => u.band (p.2.1, moveHeight f p.1 p.2.2) from
          funext fun p => u.slide_band f p.1 p.2]
      refine u.isClosedEmbedding.continuous.continuousAt.comp (.prodMk (by fun_prop) ?_)
      refine continuous_projIcc.continuousAt.comp ?_
      have hval : Continuous fun p : I × (S × Icc (-2 : ℝ) 2) => (p.2.2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      have : ContinuousAt (fun p : I × (S × Icc (-2 : ℝ) 2) => f p.2.2) (s, q) :=
        (hf q hz).comp_of_eq hval.continuousAt rfl
      fun_prop
    · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
      have := closure_mono (t := univ ×ˢ range u.band)
        (prod_mono subset_rfl inter_subset_left) hc
      rw [closure_prod_eq, u.isClosedEmbedding.isClosed_range.closure_eq] at this
      exact this.2
  · by_cases h : z ∈ O
    · refine continuousWithinAt_of_notMem_closure fun hc => ?_
      have := closure_mono (t := univ ×ˢ Oᶜ) (prod_mono subset_rfl inter_subset_left) hc
      rw [closure_prod_eq, u.isOpen_inside.isClosed_compl.closure_eq] at this
      exact this.2 h
    · exact continuous_snd.continuousWithinAt.congr (fun p hp => hO p.2 hp.2.1 p.1) (hO z h s)

theorem continuousOn_slide_pushOut : ContinuousOn (u.slide pushOut) ((univ : Set I) ×ˢ Sᶜ) :=
  u.continuousOn_slide (pushOut_eq_self (by norm_num)) (pushOut_eq_self (by norm_num))
    fun q hq => continuousAt_pushOut fun h => hq ((u.band_mem_iff_mem q).2 h)

theorem continuous_slide_squeeze : Continuous (u.slide squeeze) := by
  rw [← continuousOn_univ, ← univ_prod_univ]
  exact u.continuousOn_slide squeeze_two squeeze_neg_two fun _ _ => continuous_squeeze.continuousAt

/-- A path off the set between points of the core is homotopic to one in the core. -/
theorem exists_path_core {x y : M} (hx : x ∈ u.core) (hy : y ∈ u.core) (η : Path x y)
    (hη : ∀ t, η t ∉ S) : ∃ η' : Path x y, (∀ t, η' t ∈ u.core) ∧ η.Homotopic η' := by
  have hcurve : Continuous fun q : I × I => u.slide pushOut (q.1, η q.2) :=
    u.continuousOn_slide_pushOut.comp_continuous (f := fun q : I × I => (q.1, η q.2)) (by fun_prop)
      fun q => ⟨mem_univ _, hη q.2⟩
  refine ⟨⟨⟨fun t => u.slide pushOut (1, η t),
    hcurve.comp (continuous_const.prodMk continuous_id)⟩, ?_, ?_⟩,
    fun t => u.slide_pushOut_one_mem_core _, ⟨?_⟩⟩
  · simp [u.slide_pushOut_of_mem_core hx]
  · simp [u.slide_pushOut_of_mem_core hy]
  · exact
      { toFun := fun q => u.slide pushOut (q.1, η q.2)
        continuous_toFun := hcurve
        map_zero_left := fun t => u.slide_zero _ _
        map_one_left := fun t => rfl
        prop' := fun s t ht => by
          rcases ht with rfl | rfl
          · simp [u.slide_pushOut_of_mem_core hx]
          · simp [u.slide_pushOut_of_mem_core hy] }

end SurfaceBand

end Canon
