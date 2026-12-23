import Canon.Published2.CoverNerve
import Canon.Lemmas.SimplicialComplex.OnFinsupp

/-!
# Tests for the nerve of a covering

Every simplicial complex is the nerve of the covering of its polyhedron by the open stars of the
vertices. The coordinates of a canonical map are the functions of the partition of unity.
-/

namespace Published2.CoverNerveSanity

open scoped Classical
open Geometry Geometry.SimplicialComplex coverNerve

variable {ι κ X : Type*} {U : ι → Set X}

/-! ### The nerve -/

/-- A set of indices is a simplex exactly if it is nonempty and the sets have a common point. -/
theorem mem_iff {s : Finset ι} : s ∈ coverNerve U ↔ s.Nonempty ∧ ∃ x, ∀ i ∈ s, x ∈ U i :=
  and_congr_right fun _ => exists_congr fun _ => Set.mem_iInter₂

/-- The vertices are the indices of the nonempty sets. -/
theorem singleton_mem_iff {i : ι} : {i} ∈ coverNerve U ↔ (U i).Nonempty := by
  simp [mem_iff, Set.Nonempty]

/-- Two vertices span an edge exactly if the two sets meet. -/
theorem pair_mem_iff {i j : ι} : {i, j} ∈ coverNerve U ↔ (U i ∩ U j).Nonempty := by
  simp [mem_iff, Set.Nonempty]

/-- A refinement gives a simplicial map of the nerves. -/
theorem map_le {V : κ → Set X} {r : κ → ι} (h : ∀ k, V k ⊆ U (r k)) :
    (coverNerve V).map r ≤ coverNerve U := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨hs, x, hx⟩ := mem_iff.1 hs
  refine mem_iff.2 ⟨hs.image r, x, fun i hi => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
  exact h k (hx k hk)

/-- A simplicial complex is the nerve of the open stars of its vertices. -/
theorem coverNerve_star (K : PreAbstractSimplicialComplex ι) :
    coverNerve (fun i => {x | x ∈ (onFinsupp (𝕜 := ℝ) K).space ∧ 0 < x i}) = K := by
  refine SetLike.ext fun s => mem_iff.trans ⟨?_, fun hs => ?_⟩
  · rintro ⟨⟨i, hi⟩, x, hx⟩
    obtain ⟨t, ht, -, -, h0⟩ := (mem_space_onFinsupp K x).1 (hx i hi).1
    refine (K.isRelLowerSet_faces ht).2 (fun j hj => ?_) ⟨i, hi⟩
    by_contra h
    exact (hx j hj).2.ne' (h0 j h)
  · have hne := (K.isRelLowerSet_faces hs).1
    have hc : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
    refine ⟨hne, Finsupp.indicator s fun _ _ => (s.card : ℝ)⁻¹, fun i hi => ⟨?_, ?_⟩⟩
    · refine (mem_space_onFinsupp K _).2 ⟨s, hs, fun i => ?_, ?_, fun i hi => ?_⟩
      · rw [Finsupp.indicator_apply]
        split_ifs
        exacts [(inv_pos.2 hc).le, le_rfl]
      · rw [Finset.sum_congr rfl fun i hi => Finsupp.indicator_of_mem hi _, Finset.sum_const,
          nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
      · exact Finsupp.indicator_of_notMem hi _
    · rw [Finsupp.indicator_of_mem hi]
      exact inv_pos.2 hc

/-- The nerve of three sets that meet in pairs but have no common point is the boundary of a
triangle: here the sets are the complements of the points of a set with three elements. -/
theorem mem_coverNerve_compl {s : Finset (Fin 3)} :
    s ∈ coverNerve (fun i : Fin 3 => ({i}ᶜ : Set (Fin 3))) ↔ s.Nonempty ∧ s ≠ Finset.univ := by
  rw [mem_iff, ne_eq, Finset.eq_univ_iff_forall, not_forall]
  refine and_congr_right fun _ => exists_congr fun x => ?_
  exact ⟨fun h hx => h x hx rfl, fun h i hi hix => h (hix ▸ hi)⟩

/-- The nerve of the covering of the line by the intervals of length two around the integers is the
line with a vertex at every integer. -/
theorem mem_coverNerve_intervals {s : Finset ℤ} :
    s ∈ coverNerve (fun n : ℤ => Set.Ioo (n - 1 : ℝ) (n + 1)) ↔ ∃ n, s = {n} ∨ s = {n, n + 1} := by
  rw [mem_iff]
  constructor
  · rintro ⟨hs, x, hx⟩
    obtain ⟨m, hm⟩ : ∃ m, m = s.min' hs := ⟨_, rfl⟩
    have hms : m ∈ s := hm ▸ s.min'_mem hs
    have h {n} (hn : n ∈ s) : n = m ∨ n = m + 1 := by
      have h1 : (n : ℝ) < (m + 2 : ℤ) := by
        push_cast
        linarith [(hx n hn).1, (hx m hms).2]
      have h2 : m ≤ n := hm ▸ s.min'_le n hn
      have h3 := Int.cast_lt.1 h1
      omega
    refine ⟨m, ?_⟩
    by_cases h1 : m + 1 ∈ s
    · refine Or.inr (Finset.ext fun n => ⟨fun hn => by simpa using h hn, fun hn => ?_⟩)
      rcases Finset.mem_insert.1 hn with rfl | hn
      exacts [hms, Finset.mem_singleton.1 hn ▸ h1]
    · refine Or.inl (Finset.eq_singleton_iff_unique_mem.2 ⟨hms, fun n hn => ?_⟩)
      exact (h hn).resolve_right fun h' => h1 (h' ▸ hn)
  · rintro ⟨n, rfl | rfl⟩
    · exact ⟨Finset.singleton_nonempty n, n, by simp⟩
    · refine ⟨Finset.insert_nonempty _ _, n + 1 / 2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Set.mem_Ioo]
      push_cast
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### The geometric realisation -/

/-- The linear map that sends the unit vectors to the unit vectors preserves the coordinates. -/
theorem linearCombination_apply (y : ι →₀ ℝ) (i : ι) :
    Finsupp.linearCombination ℝ (fun i => (lp.single ⊤ i 1 : lp (fun _ : ι => ℝ) ⊤)) y i = y i := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, lp.coeFn_add, Pi.add_apply, hy, hz, Finsupp.add_apply]
  | single j a =>
    rw [Finsupp.linearCombination_single, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
      Pi.single_apply, Finsupp.single_apply]
    simp [eq_comm]

/-- The realisation is the image of the standard one under the linear map that preserves the
coordinates. -/
theorem space_realization : (realization U).space =
    Finsupp.linearCombination ℝ (fun i => (lp.single ⊤ i 1 : lp (fun _ : ι => ℝ) ⊤)) ''
      (onFinsupp (𝕜 := ℝ) (coverNerve U)).space := by
  have h (s : Finset ι) := (Finsupp.linearCombination ℝ fun i =>
    (lp.single ⊤ i 1 : lp (fun _ : ι => ℝ) ⊤)).image_convexHull
      ((s.image fun i => Finsupp.single i (1 : ℝ) : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))
  simp only [Finset.coe_image, Set.image_image, Finsupp.linearCombination_single, one_smul] at h
  ext x
  rw [mem_space_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    rw [Finset.coe_image, ← h] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, mem_space_iff.2 ⟨_, ⟨s, hs, rfl⟩, ?_⟩, rfl⟩
    rwa [Finset.coe_image]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hy⟩ := mem_space_iff.1 hy
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    rw [Finset.coe_image, ← h]
    rw [Finset.coe_image] at hy
    exact ⟨y, hy, rfl⟩

/-- The points of the realisation: the families with nonnegative members of sum one that vanish
outside of a simplex. -/
theorem mem_space_realization {x : lp (fun _ : ι => ℝ) ⊤} : x ∈ (realization U).space ↔
    ∃ s ∈ coverNerve U, (∀ i, 0 ≤ x i) ∧ ∑ i ∈ s, x i = 1 ∧ ∀ i ∉ s, x i = 0 := by
  rw [space_realization, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [linearCombination_apply]
    exact (mem_space_onFinsupp _ y).1 hy
  · rintro ⟨s, hs, hx⟩
    refine ⟨Finsupp.onFinset s x fun i hi => ?_, (mem_space_onFinsupp _ _).2 ⟨s, hs, hx⟩, ?_⟩
    · by_contra h
      exact hi (hx.2.2 i h)
    · exact lp.ext (funext fun i => linearCombination_apply _ i)

/-- The nerve of three sets that meet in pairs but have no common point does not contain the centre
of the triangle. -/
theorem notMem_space_realization_compl (x : lp (fun _ : Fin 3 => ℝ) ⊤) (hx : ∀ i, x i = 1 / 3) :
    x ∉ (realization fun i : Fin 3 => ({i}ᶜ : Set (Fin 3))).space := by
  rw [mem_space_realization]
  rintro ⟨s, hs, -, -, h⟩
  refine (mem_coverNerve_compl.1 hs).2 (Finset.eq_univ_iff_forall.2 fun i => ?_)
  by_contra hi
  have := h i hi
  rw [hx] at this
  norm_num at this

/-! ### Canonical maps -/

variable [TopologicalSpace X]

/-- The coordinates of a canonical map are the functions of the partition of unity. -/
theorem canonicalMap_apply (f : PartitionOfUnity ι X) (hf : ∀ i, Function.support (f i) ⊆ U i)
    (x : X) (i : ι) : (canonicalMap f hf x).1 i = f i x := by
  refine (congrArg (fun y : lp (fun _ : ι => ℝ) ⊤ => y i)
    (f.sum_finsupport_smul_eq_finsum fun i _ => lp.single ⊤ i 1).symm).trans ?_
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rw [ite_eq_left_iff, f.mem_finsupport, Function.mem_support, not_not]
  exact Eq.symm

/-- The canonical map of a segment with the weights `1 - t` and `t` runs through an edge with
constant speed. -/
theorem canonicalMap_unitInterval (f : PartitionOfUnity (Fin 2) unitInterval)
    (h : ∀ t, f 0 t = 1 - t ∧ f 1 t = t) (t : unitInterval) :
    (canonicalMap f (U := fun i => Function.support (f i)) (fun _ => subset_rfl) t).1 0 = 1 - t ∧
      (canonicalMap f (U := fun i => Function.support (f i)) (fun _ => subset_rfl) t).1 1 = t := by
  rw [canonicalMap_apply, canonicalMap_apply]
  exact h t

/-- A paracompact Hausdorff space has a map into the nerve of every open covering such that the
inverse image of the open star of every vertex lies in the set of this vertex. -/
theorem exists_map [T2Space X] [ParacompactSpace X] (hU : ∀ i, IsOpen (U i))
    (hc : ⋃ i, U i = Set.univ) :
    ∃ g : C(X, (realization U).space), ∀ x i, 0 < (g x).1 i → x ∈ U i := by
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hc.ge
  have hf' i : Function.support (f i) ⊆ U i := (subset_tsupport _).trans (hf i)
  refine ⟨canonicalMap f hf', fun x i hx => hf' i ?_⟩
  rw [canonicalMap_apply] at hx
  exact hx.ne'

end Published2.CoverNerveSanity
