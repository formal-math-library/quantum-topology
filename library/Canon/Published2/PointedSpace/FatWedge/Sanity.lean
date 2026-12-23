import Canon.Published2.PointedSpace.FatWedge
import Mathlib.Analysis.Complex.Circle
import Mathlib.InformationTheory.Hamming

/-!
# Tests for the fat wedge

The number of coordinates off the base point is the Hamming distance.  The skeleta of a torus grow
from the base point to the whole torus, each is closed and is the union of the coordinate subtori,
and a new skeleton adds the open cells.  The case `d = 1` is the wedge sum: as a set for two spaces,
and with its topology for any finite number.
-/

namespace Published2.PointedSpace.Sanity

open Set Function

variable {ι : Type*} {X : ι → Type*}

/-- The number of coordinates off the base point is the Hamming distance to it. -/
theorem mem_fatWedge_iff_hammingDist [Fintype ι] [∀ i, DecidableEq (X i)] {b x : ∀ i, X i} {d : ℕ} :
    x ∈ fatWedge b d ↔ hammingDist x b ≤ d := by
  rw [fatWedge, mem_ofPred_eq, hammingDist, ← ncard_coe_finset]
  simp

variable [Finite ι]

/-- The fat wedge is the union of the products of at most `d` of the spaces. -/
theorem mem_fatWedge_iff_exists {b x : ∀ i, X i} {d : ℕ} :
    x ∈ fatWedge b d ↔ ∃ s : Set ι, s.ncard ≤ d ∧ ∀ i ∉ s, x i = b i := by
  refine ⟨fun h => ⟨_, h, fun i hi => by simpa using hi⟩, fun ⟨s, hs, h⟩ => ?_⟩
  exact (ncard_le_ncard fun i (hi : x i ≠ b i) => by_contra fun his => hi (h i his)).trans hs

/-- For `d = 0` only the base point is left. -/
theorem fatWedge_zero (b : ∀ i, X i) : fatWedge b 0 = {b} := by
  ext x
  rw [fatWedge, mem_ofPred_eq, Nat.le_zero, ncard_eq_zero, eq_empty_iff_forall_notMem]
  simp [funext_iff]

/-- The fat wedges grow with `d`. -/
theorem fatWedge_mono (b : ∀ i, X i) {d e : ℕ} (h : d ≤ e) : fatWedge b d ⊆ fatWedge b e :=
  fun _ hx => le_trans hx h

/-- If `d` is the number of the spaces, then the fat wedge is the whole product. -/
theorem fatWedge_card (b : ∀ i, X i) : fatWedge b (Nat.card ι) = univ :=
  eq_univ_of_forall fun _ => ncard_le_card _

/-- For one less than the number of spaces the fat wedge consists of the points with some
coordinate at the base point. -/
theorem mem_fatWedge_card_sub_one [Nonempty ι] {b x : ∀ i, X i} :
    x ∈ fatWedge b (Nat.card ι - 1) ↔ ∃ i, x i = b i := by
  have h : 0 < Nat.card ι := Nat.card_pos
  have h1 := eq_univ_iff_ncard {i | x i ≠ b i}
  have h2 := ncard_le_card {i | x i ≠ b i}
  have h3 : {i | x i ≠ b i} = univ ↔ ¬ ∃ i, x i = b i := by simp [eq_univ_iff_forall]
  rw [← not_iff_not, ← h3, h1, fatWedge, mem_ofPred_eq]
  lia

/-- Passing from `d` to `d + 1` adds the open cells: for each set `s` of `d + 1` indices the points
that are off the base point exactly in the coordinates from `s`. -/
theorem fatWedge_succ_diff (b : ∀ i, X i) (d : ℕ) :
    fatWedge b (d + 1) \ fatWedge b d =
      ⋃ s : {s : Set ι // s.ncard = d + 1}, {x | ∀ i, x i = b i ↔ i ∉ s.1} := by
  ext x
  simp only [fatWedge, mem_sdiff, mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨{i | x i ≠ b i}, by lia, fun i => by simp⟩
  · rintro ⟨s, hs, h⟩
    have : {i | x i ≠ b i} = s := by ext i; simp [h]
    lia

/-- For two spaces and `d = 1` it is the wedge sum, the union of the two axes of the product. -/
theorem fatWedge_one_pair {X : Fin 2 → Type*} (b : ∀ i, X i) :
    piFinTwoEquiv X '' fatWedge b 1 = univ ×ˢ {b 1} ∪ {b 0} ×ˢ univ := by
  ext ⟨x, y⟩
  have h := mem_fatWedge_card_sub_one (b := b) (x := (piFinTwoEquiv X).symm (x, y))
  rw [Nat.card_fin] at h
  rw [(piFinTwoEquiv X).image_eq_preimage_symm, mem_preimage, h]
  simp [or_comm]

/-- A point with one coordinate off the base point lies on the wedge sum. -/
theorem update_mem_fatWedge [DecidableEq ι] (b : ∀ i, X i) (i : ι) (x : X i) :
    update b i x ∈ fatWedge b 1 :=
  mem_fatWedge_iff_exists.2 ⟨{i}, by simp, fun j hj => by rw [update_of_ne hj]⟩

variable [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)]

/-- The fat wedge of spaces with closed points is closed in the product. -/
theorem isClosed_fatWedge (b : ∀ i, X i) (d : ℕ) : IsClosed (fatWedge b d) := by
  have : fatWedge b d =
      ⋃ s : {s : Set ι // s.ncard ≤ d}, ⋂ i : {i // i ∉ s.1}, {x | x i = b i} := by
    ext x
    simp [mem_fatWedge_iff_exists]
  rw [this]
  refine isClosed_iUnion_of_finite fun s => isClosed_iInter fun i => ?_
  exact isClosed_singleton.preimage (continuous_apply i.1)

/-- The case `d = 1` has the topology of the wedge sum: a map on it is continuous if and only if it
is so on each of the spaces. -/
theorem continuous_fatWedge_one_iff [Nonempty ι] [DecidableEq ι] {b : ∀ i, X i} {Z : Type*}
    [TopologicalSpace Z] {f : fatWedge b 1 → Z} :
    Continuous f ↔ ∀ i, Continuous fun x => f ⟨update b i x, update_mem_fatWedge b i x⟩ := by
  refine ⟨fun h i => h.comp ((continuous_const.update i continuous_id).subtype_mk _), fun h => ?_⟩
  let A : ι → Set (fatWedge b 1) := fun i => {x | ∀ j, j ≠ i → x.1 j = b j}
  refine (locallyFinite_of_finite A).continuous ?_ (fun i => ?_) fun i => ?_
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨s, hs, h⟩ := mem_fatWedge_iff_exists.1 x.2
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨Classical.arbitrary ι, fun j _ => h j (notMem_empty j)⟩
    · exact ⟨i, fun j hj => h j fun hjs => hj (((ncard_le_one_iff s.toFinite).1 hs) hjs hi)⟩
  · simp only [A, ofPred_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_singleton.preimage ((continuous_apply j).comp continuous_subtype_val)
  · refine ContinuousOn.congr (f := fun x => f ⟨update b i (x.1 i), update_mem_fatWedge b i _⟩)
      ((h i).comp ((continuous_apply i).comp continuous_subtype_val)).continuousOn fun x hx => ?_
    refine congrArg f (Subtype.ext (funext fun j => ?_))
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hx j hj]

/-- On the torus of dimension three the point `(-1, -1, 1)` is on the skeleton of dimension two and
not on that of dimension one. -/
theorem mem_torus_skeleton :
    ![-1, -1, 1] ∈ fatWedge (fun _ : Fin 3 => (1 : Circle)) 2 ∧
      ![-1, -1, 1] ∉ fatWedge (fun _ : Fin 3 => (1 : Circle)) 1 := by
  have h : (-1 : Circle) ≠ 1 := Circle.neg_ne_self 1
  have h1 : {i : Fin 3 | (![-1, -1, 1] : Fin 3 → Circle) i ≠ 1} = {0, 1} := by
    ext i
    fin_cases i <;> simp [h]
  have h2 : ({0, 1} : Set (Fin 3)).ncard = 2 := ncard_pair (by decide)
  simp only [fatWedge, mem_ofPred_eq, h1, h2]
  decide

end Published2.PointedSpace.Sanity
