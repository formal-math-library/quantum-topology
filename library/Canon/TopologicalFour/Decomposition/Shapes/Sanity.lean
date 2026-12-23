/-
Tests for starlike, starlike-equivalent, recursively starlike-equivalent sets, null collections.
-/
import Canon.TopologicalFour.Decomposition.Shapes
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Tests for the shapes of decomposition elements

* Closed balls and segments are starlike; the empty set, an open ball and two points are not.
* Along each ray from the origin a starlike set is an initial closed segment.
* A starlike set is starlike-equivalent, the notion is invariant under homeomorphisms, and
  two points are not starlike-equivalent.
* A starlike-equivalent set is recursively so; every such set is nonempty, closed and connected.
* An interval is recursively starlike-equivalent in two steps, with a genuine collapse.
* Finite collections of bounded sets, the points of a line and shrinking intervals form null
  collections, infinitely many unit intervals do not.
-/

namespace TopologicalFour.Decomposition.ShapesTests

open Set Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A closed ball of a finite-dimensional space is starlike. -/
theorem isStarlike_closedBall [FiniteDimensional ℝ V] (c : V) {r : ℝ} (hr : 0 ≤ r) :
    IsStarlike (closedBall c r) :=
  have := FiniteDimensional.proper ℝ V
  ⟨isCompact_closedBall c r, c, mem_closedBall_self hr,
    (convex_closedBall c r).starConvex (mem_closedBall_self hr)⟩

/-- A segment is starlike. -/
theorem isStarlike_segment (a b : V) : IsStarlike (segment ℝ a b) :=
  ⟨segment_eq_image ℝ a b ▸ isCompact_Icc.image (by fun_prop), a, left_mem_segment ℝ a b,
    (convex_segment a b).starConvex (left_mem_segment ℝ a b)⟩

/-- The empty set is not starlike. -/
theorem not_isStarlike_empty : ¬ IsStarlike (∅ : Set V) := fun ⟨_, _, hc, _⟩ => hc

/-- The open unit interval is not starlike, as it is not compact. -/
theorem not_isStarlike_Ioo : ¬ IsStarlike (Ioo (0 : ℝ) 1) := fun h => by
  have := h.1.isClosed.closure_eq
  rw [closure_Ioo zero_ne_one] at this
  have h0 : (0 : ℝ) ∈ Ioo (0 : ℝ) 1 := this ▸ left_mem_Icc.2 zero_le_one
  exact lt_irrefl _ h0.1

/-- A starlike set is preconnected. -/
theorem isPreconnected_of_isStarlike {s : Set V} (h : IsStarlike s) : IsPreconnected s :=
  let ⟨_, hc, hs⟩ := h.2
  (hs.isPathConnected hc).isConnected.isPreconnected

/-- Two points are not starlike. -/
theorem not_isStarlike_pair : ¬ IsStarlike ({0, 1} : Set ℝ) := fun h => by
  have := (isPreconnected_of_isStarlike h).Icc_subset (mem_insert _ _)
    (mem_insert_of_mem _ rfl) (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  simp at this

/-- Along a ray from the origin a starlike set is an initial closed segment: with a point it
contains all points nearer to the origin, and it is closed. -/
theorem ray_of_isStarlike {s : Set V} {c : V} (h : StarConvex ℝ c s) (hs : IsCompact s) (ξ : V) :
    IsClosed {t : ℝ | c + t • ξ ∈ s} ∧
      ∀ t t' : ℝ, 0 ≤ t' → t' ≤ t → c + t • ξ ∈ s → c + t' • ξ ∈ s := by
  refine ⟨hs.isClosed.preimage (by fun_prop), fun t t' h0 hle hmem => ?_⟩
  rcases eq_or_lt_of_le (h0.trans hle) with ht | ht
  · obtain rfl : t' = t := le_antisymm hle (ht ▸ h0)
    exact hmem
  · have := h hmem (a := 1 - t' / t) (b := t' / t)
      (sub_nonneg.2 ((div_le_one ht).2 hle)) (div_nonneg h0 ht.le) (by ring)
    rwa [smul_add, smul_smul, div_mul_cancel₀ _ ht.ne', ← add_assoc, ← add_smul,
      sub_add_cancel, one_smul] at this

section Equivalent

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- A starlike set is starlike-equivalent. -/
theorem isStarlikeEquivalent_of_isStarlike {s : Set V} (h : IsStarlike s) :
    IsStarlikeEquivalent V s :=
  ⟨OpenPartialHomeomorph.refl V, subset_univ _, by
    rwa [OpenPartialHomeomorph.refl_apply, image_id]⟩

/-- A homeomorphism carries starlike-equivalent sets to starlike-equivalent sets. -/
theorem isStarlikeEquivalent_image (h : X ≃ₜ X') {K : Set X} (hK : IsStarlikeEquivalent V K) :
    IsStarlikeEquivalent V (h '' K) := by
  obtain ⟨e, he, hs⟩ := hK
  refine ⟨h.symm.transOpenPartialHomeomorph e, ?_, ?_⟩
  · rintro - ⟨x, hx, rfl⟩
    simpa using he hx
  · rw [image_image]
    simpa using hs

/-- A starlike-equivalent set is preconnected. -/
theorem isPreconnected_of_isStarlikeEquivalent {K : Set X} (hK : IsStarlikeEquivalent V K) :
    IsPreconnected K := by
  obtain ⟨e, he, hs⟩ := hK
  have hsub : e '' K ⊆ e.target := fun _ ⟨_, hx, hy⟩ => hy ▸ e.map_source (he hx)
  rw [← e.symm_image_image_of_subset_source he]
  exact (isPreconnected_of_isStarlike hs).image _ (e.continuousOn_symm.mono hsub)

/-- Two points of a line are not starlike-equivalent. -/
theorem not_isStarlikeEquivalent_pair : ¬ IsStarlikeEquivalent V ({0, 1} : Set ℝ) := fun h => by
  have := (isPreconnected_of_isStarlikeEquivalent h).Icc_subset (mem_insert _ _)
    (mem_insert_of_mem _ rfl) (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  simp at this

end Equivalent

section Recursive

variable {X : Type*} [TopologicalSpace X]

/-- A closed starlike-equivalent set is recursively starlike-equivalent, in one step. -/
theorem isRecursivelyStarlikeEquivalent_of_isStarlikeEquivalent [T1Space X] {K : Set X}
    (hK : IsStarlikeEquivalent V K) (hc : IsClosed K) :
    IsRecursivelyStarlikeEquivalent V K := by
  obtain ⟨e, he, hs⟩ := hK
  obtain ⟨-, ⟨x, hx, -⟩, -⟩ := id hs.2
  refine ⟨1, fun i => if i = 0 then {x} else K, ⟨x, if_pos rfl⟩, if_neg one_ne_zero,
    fun i _ => ?_, fun i hi => ?_⟩
  · by_cases h : i = 0
    · simp [h]
    · simp [h, hc]
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    refine ⟨by simpa using hx, X, inferInstance, id, ⟨Topology.IsQuotientMap.id, fun a b => ?_⟩,
      e, by simpa using he, by simpa using hs⟩
    simp only [id, if_pos, mem_singleton_iff]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨ha, hb⟩ => ha.trans hb.symm⟩

/-- A single point is recursively starlike-equivalent, in no step. -/
theorem isRecursivelyStarlikeEquivalent_singleton [T1Space X] (x : X) :
    IsRecursivelyStarlikeEquivalent V ({x} : Set X) :=
  ⟨0, fun _ => {x}, ⟨x, rfl⟩, rfl, fun _ _ => isClosed_singleton, fun i hi => absurd hi i.not_lt_zero⟩

/-- A recursively starlike-equivalent set is nonempty, closed and connected. -/
theorem isConnected_of_isRecursivelyStarlikeEquivalent {K : Set X}
    (hK : IsRecursivelyStarlikeEquivalent V K) : IsClosed K ∧ IsConnected K := by
  obtain ⟨k, F, ⟨x, hx⟩, rfl, hcl, hstep⟩ := hK
  refine ⟨hcl k le_rfl, ?_⟩
  suffices ∀ i ≤ k, IsConnected (F i) from this k le_rfl
  intro i
  induction i with
  | zero => exact fun _ => hx ▸ isConnected_singleton
  | succ i ih =>
    intro hi
    obtain ⟨hsub, Y, _, q, hq, hs⟩ := hstep i (Nat.lt_of_succ_le hi)
    have hconn := ih ((Nat.le_succ i).trans hi)
    refine ⟨hconn.nonempty.mono hsub, isPreconnected_closed_iff.2 ?_⟩
    intro t t' ht ht' hcover h1 h2
    by_contra hne
    have hside : F i ⊆ t ∨ F i ⊆ t' := by
      by_contra hor
      rw [not_or, not_subset, not_subset] at hor
      obtain ⟨⟨a, ha, hat⟩, b, hb, hbt⟩ := hor
      have hat' : a ∈ t' := (hcover (hsub ha)).resolve_left hat
      have hbt' : b ∈ t := (hcover (hsub hb)).resolve_right hbt
      exact hne ((isPreconnected_closed_iff.1 hconn.isPreconnected t t' ht ht'
        (hsub.trans hcover) ⟨b, hb, hbt'⟩ ⟨a, ha, hat'⟩).mono
          (inter_subset_inter_left _ hsub))
    have hFi := hcl i ((Nat.le_succ i).trans hi)
    have himg : ∀ s : Set X, IsClosed s → s ⊆ F (i + 1) → IsClosed (q '' s) := by
      intro s hs' _
      rw [← hq.1.isClosed_preimage]
      by_cases hm : (s ∩ F i).Nonempty
      · obtain ⟨a, has, haF⟩ := hm
        convert hs'.union hFi using 1
        ext y
        constructor
        · rintro ⟨z, hz, hzy⟩
          rcases (hq.2 z y).1 hzy with rfl | ⟨-, hy⟩
          exacts [Or.inl hz, Or.inr hy]
        · rintro (hy | hy)
          exacts [⟨y, hy, rfl⟩, ⟨a, has, hq.eq_of_mem haF hy⟩]
      · convert hs' using 1
        ext y
        refine ⟨fun ⟨z, hz, hzy⟩ => ?_, fun hy => ⟨y, hy, rfl⟩⟩
        rcases (hq.2 z y).1 hzy with rfl | ⟨hzF, -⟩
        exacts [hz, absurd ⟨z, hz, hzF⟩ hm]
    have hF := hcl (i + 1) hi
    obtain ⟨y, hy, ⟨a, ⟨ha, haF⟩, hay⟩, b, ⟨hb, hbF⟩, hby⟩ :=
      isPreconnected_closed_iff.1 (isPreconnected_of_isStarlikeEquivalent hs)
        (q '' (t ∩ F (i + 1))) (q '' (t' ∩ F (i + 1)))
        (himg _ (ht.inter hF) inter_subset_right) (himg _ (ht'.inter hF) inter_subset_right)
        (by
          rintro _ ⟨z, hz, rfl⟩
          exact (hcover hz).imp (fun h => ⟨z, ⟨h, hz⟩, rfl⟩) fun h => ⟨z, ⟨h, hz⟩, rfl⟩)
        (let ⟨z, hz, hzt⟩ := h1; ⟨q z, mem_image_of_mem _ hz, z, ⟨hzt, hz⟩, rfl⟩)
        (let ⟨z, hz, hzt⟩ := h2; ⟨q z, mem_image_of_mem _ hz, z, ⟨hzt, hz⟩, rfl⟩)
    rcases (hq.2 a b).1 (hay.trans hby.symm) with rfl | ⟨haI, hbI⟩
    · exact hne ⟨a, haF, ha, hb⟩
    · rcases hside with h | h
      · exact hne ⟨b, hbF, h hbI, hb⟩
      · exact hne ⟨a, haF, ha, h haI⟩

/-- The empty set is not recursively starlike-equivalent. -/
theorem not_isRecursivelyStarlikeEquivalent_empty :
    ¬ IsRecursivelyStarlikeEquivalent V (∅ : Set X) := fun h =>
  (isConnected_of_isRecursivelyStarlikeEquivalent h).2.nonempty.ne_empty rfl

end Recursive

/-- A finite collection of bounded sets is null. -/
theorem isNullCollection_of_finite {X : Type*} [PseudoMetricSpace X] {D : Set (Set X)}
    (hD : D.Finite) (hb : ∀ B ∈ D, Bornology.IsBounded B) : IsNullCollection D :=
  ⟨hb, fun _ _ => hD.subset (sep_subset _ _)⟩

/-- The collection of all single points of a line is null, though it is infinite. -/
theorem isNullCollection_singletons :
    IsNullCollection (range fun x : ℝ => ({x} : Set ℝ)) :=
  ⟨by
    rintro _ ⟨x, rfl⟩
    exact Bornology.isBounded_singleton, fun ε hε => finite_empty.subset (by
    rintro _ ⟨⟨x, rfl⟩, h⟩
    simp only [diam_singleton] at h
    exact lt_asymm hε h)⟩

/-- Infinitely many unit intervals do not form a null collection. -/
theorem not_isNullCollection_intervals :
    ¬ IsNullCollection (range fun n : ℕ => Icc (2 * n : ℝ) (2 * n + 1)) := fun h => by
  have hinf : (range fun n : ℕ => Icc (2 * n : ℝ) (2 * n + 1)).Infinite := by
    refine infinite_range_of_injective fun m n hmn => ?_
    have := congrArg sInf hmn
    simpa [csInf_Icc] using this
  refine hinf ((h.2 (1 / 2) (by norm_num)).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨n, rfl⟩, ?_⟩
  rw [Real.diam_Icc (by linarith)]
  norm_num

/-- A null collection may be infinite: the intervals between consecutive reciprocals. -/
theorem isNullCollection_reciprocals :
    IsNullCollection (range fun n : ℕ => Icc (1 / (n + 2) : ℝ) (1 / (n + 1))) ∧
      (range fun n : ℕ => Icc (1 / (n + 2) : ℝ) (1 / (n + 1))).Infinite := by
  have hle : ∀ n : ℕ, (1 / (n + 2) : ℝ) ≤ 1 / (n + 1) := fun n =>
    one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨⟨?_, fun ε hε => ?_⟩, infinite_range_of_injective fun m n hmn => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Metric.isBounded_Icc _ _
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ((finite_Iio N).image fun n : ℕ => Icc (1 / (n + 2) : ℝ) (1 / (n + 1))).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    refine ⟨n, mem_Iio.2 (Nat.lt_of_not_le fun hNn => ?_), rfl⟩
    rw [Real.diam_Icc (hle n)] at hn
    have h1 : (1 / (n + 1) : ℝ) ≤ 1 / (N + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNn)
    have h2 : (0 : ℝ) < 1 / (n + 2) := by positivity
    linarith
  · have h : (1 / (m + 1) : ℝ) = 1 / (n + 1) := by
      rw [← csSup_Icc (hle m), ← csSup_Icc (hle n)]
      exact congrArg sSup hmn
    simpa using h

/-- An interval is recursively starlike-equivalent in two steps, the second one after a genuine
collapse of the first. -/
theorem isRecursivelyStarlikeEquivalent_two_step :
    IsRecursivelyStarlikeEquivalent ℝ (Icc (0 : ℝ) 2) := by
  let F : ℕ → Set ℝ := fun i => Icc 0 (i : ℝ)
  refine ⟨2, F, ⟨0, by simp [F]⟩, by simp [F], fun i _ => isClosed_Icc, fun i hi => ?_⟩
  refine ⟨Icc_subset_Icc_right (by exact_mod_cast i.le_succ), ℝ, inferInstance, ?_⟩
  let q : ℝ → ℝ := fun t => min t 0 + max (t - i) 0
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hqc : Continuous q := by fun_prop
  have hneg : ∀ t ≤ (0 : ℝ), q t = t := fun t ht => by
    simp only [q, min_eq_left ht, max_eq_right (show t - i ≤ 0 by linarith), add_zero]
  have hmid : ∀ t ∈ Icc (0 : ℝ) i, q t = 0 := fun t ht => by
    simp only [q, min_eq_right ht.1, max_eq_right (show t - i ≤ 0 by linarith [ht.2]), add_zero]
  have hpos : ∀ t, (i : ℝ) ≤ t → q t = t - i := fun t ht => by
    simp only [q, min_eq_right (hi0.trans ht), max_eq_left (show 0 ≤ t - i by linarith), zero_add]
  let s : ℝ → ℝ := fun y => if y ≤ 0 then y else y + i
  have hqs : ∀ y, q (s y) = y := fun y => by
    by_cases hy : y ≤ 0
    · simp only [s, if_pos hy, hneg y hy]
    · simp only [s, if_neg hy]; rw [hpos _ (by linarith [not_le.1 hy])]; ring
  have hmono : Monotone q := fun a b hab => by
    simp only [q]
    exact add_le_add (min_le_min_right _ hab) (max_le_max_right _ (by linarith))
  have hbound : ∀ t, t ≤ q t + i ∧ q t ≤ t := fun t => by
    rcases le_total t 0 with h | h
    · rw [hneg t h]; constructor <;> linarith
    · rcases le_total t i with h' | h'
      · rw [hmid t ⟨h, h'⟩]; constructor <;> linarith
      · rw [hpos t h']; constructor <;> linarith
  have hquot : Topology.IsQuotientMap q := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hqc, fun K hK => ?_⟩).isClosedMap.isQuotientMap
      hqc fun y => ⟨s y, hqs y⟩
    obtain ⟨a, ha⟩ := hK.bddBelow
    obtain ⟨b, hb⟩ := hK.bddAbove
    exact isCompact_Icc.of_isClosed_subset (hK.isClosed.preimage hqc) fun t ht =>
      ⟨(ha ht).trans (hbound t).2, (hbound t).1.trans (add_le_add_left (hb ht) _)⟩
  have hout : ∀ t, t ∈ Icc (0 : ℝ) i ∨ s (q t) = t := fun t => by
    rcases le_total t 0 with h | h
    · exact Or.inr (by simp only [hneg t h, s, if_pos h])
    · rcases le_or_gt t i with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · refine Or.inr ?_
        simp only [hpos t h'.le, s, if_neg (not_le.2 (sub_pos.2 h')), sub_add_cancel]
  have hs0 : s 0 = 0 := if_pos le_rfl
  have h0F : (0 : ℝ) ∈ Icc (0 : ℝ) i := ⟨le_rfl, hi0⟩
  refine ⟨q, ⟨hquot, fun x x' => ⟨fun h => ?_, ?_⟩⟩, OpenPartialHomeomorph.refl ℝ,
    subset_univ _, ?_⟩
  · rcases hout x with hx | hx <;> rcases hout x' with hx' | hx'
    · exact Or.inr ⟨hx, hx'⟩
    · rw [← h, hmid x hx, hs0] at hx'
      exact Or.inr ⟨hx, hx' ▸ h0F⟩
    · rw [h, hmid x' hx', hs0] at hx
      exact Or.inr ⟨hx ▸ h0F, hx'⟩
    · exact Or.inl (hx.symm.trans ((congrArg s h).trans hx'))
  · rintro (rfl | ⟨hx, hx'⟩)
    exacts [rfl, (hmid x hx).trans (hmid x' hx').symm]
  · rw [OpenPartialHomeomorph.refl_apply, image_id,
      show q '' Icc (0 : ℝ) ((i + 1 : ℕ) : ℝ) = Icc (0 : ℝ) 1 from ?_]
    · exact ⟨isCompact_Icc, 0, left_mem_Icc.2 zero_le_one,
        (convex_Icc (0 : ℝ) 1).starConvex (left_mem_Icc.2 zero_le_one)⟩
    · push_cast
      refine Subset.antisymm (image_subset_iff.2 fun t ht => ?_) fun y hy => ?_
      · rcases le_total t i with h | h
        · rw [mem_preimage, hmid t ⟨ht.1, h⟩]; exact left_mem_Icc.2 zero_le_one
        · rw [mem_preimage, hpos t h]; exact ⟨by linarith, by linarith [ht.2]⟩
      · refine ⟨s y, ?_, hqs y⟩
        by_cases h : y ≤ 0
        · simp only [s, if_pos h]; exact ⟨hy.1, by linarith⟩
        · simp only [s, if_neg h]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

end TopologicalFour.Decomposition.ShapesTests
