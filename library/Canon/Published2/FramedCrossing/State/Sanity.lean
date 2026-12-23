import Canon.Lemmas.Skein.ModuleLift
import Canon.Published2.FramedCrossing.Basic.Sanity
import Canon.Published2.FramedCrossing.State

/-!
# Tests for the Kauffman states of framed links

* With one crossing the two states are the two smoothings, without a crossing there is one state,
  the link, and several crossings may be smoothed one after the other.
* In the Kauffman bracket skein module a framed link is the sum of its states, each with the
  coefficient `A` for every `0`-smoothing and `A⁻¹` for every `∞`-smoothing.
* The two states of the standard picture of a crossing differ, and a state of a Hopf link is a
  framed knot.
-/

namespace Published2.StateSmoothingTests

open Set Skein FramedCrossing
open scoped Manifold ContDiff

section Sets

variable {M ι : Type*} {φ : ι → EuclideanSpace ℝ (Fin 3) → M} (s : ι → Bool) (L : Set M)

private theorem mem_iff {x : M} : x ∈ stateSmoothing φ s L ↔
    (x ∈ L ∧ ∀ i, x ∉ φ i '' standardBall) ∨
      ∃ i, x ∈ φ i '' ((if s i then inftySmoothing else zeroSmoothing) ∩ standardBall) := by
  simp only [stateSmoothing, mem_union, mem_sdiff, mem_iUnion, not_exists]

/-- Without crossings the link is its only state. -/
theorem stateSmoothing_of_isEmpty [IsEmpty ι] : stateSmoothing φ s L = L := by
  ext x
  simp [mem_iff]

/-- The states of a link with one crossing are its two smoothings. -/
theorem stateSmoothing_of_unique [Unique ι] :
    stateSmoothing φ s L = smoothing (φ default) (s default) L := by
  ext x
  simp only [mem_iff, smoothing, mem_union, mem_sdiff, Unique.forall_iff, Unique.exists_iff]

/-- Outside the balls the link is kept. -/
theorem stateSmoothing_sdiff :
    stateSmoothing φ s L \ ⋃ i, φ i '' standardBall = L \ ⋃ i, φ i '' standardBall :=
  sdiff_union_sdiff_self
    (iUnion_mono fun _ => image_mono inter_subset_right) L

variable {s L}

/-- The crossings may be smoothed one after the other. -/
theorem smoothing_stateSmoothing {φ : Option ι → EuclideanSpace ℝ (Fin 3) → M} {s : Option ι → Bool}
    (hd : ∀ i, Disjoint (φ none '' standardBall) (φ (some i) '' standardBall)) :
    smoothing (φ none) (s none) (stateSmoothing (fun i => φ (some i)) (fun i => s (some i)) L) =
      stateSmoothing φ s L := by
  ext x
  have h : ∀ i, x ∈ φ (some i) '' ((if s (some i) then inftySmoothing else zeroSmoothing) ∩
      standardBall) → x ∉ φ none '' standardBall := fun i hx hx' =>
    disjoint_left.1 (hd i) hx' (image_mono inter_subset_right hx)
  simp only [mem_iff, smoothing, mem_union, mem_sdiff, Option.forall, Option.exists]
  constructor
  · rintro (⟨⟨h1, h2⟩ | h1, h3⟩ | h1)
    · exact Or.inl ⟨h1, h3, h2⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)
  · rintro (⟨h1, h2, h3⟩ | h1 | ⟨i, hi⟩)
    · exact Or.inl ⟨Or.inl ⟨h1, h3⟩, h2⟩
    · exact Or.inr h1
    · exact Or.inl ⟨Or.inr ⟨i, hi⟩, h i hi⟩

private theorem mem_restrict_iff {T : Finset ι} {x : M} :
    x ∈ stateSmoothing (fun j : T => φ j) (fun j => s j) L ↔
      (x ∈ L ∧ ∀ i ∈ T, x ∉ φ i '' standardBall) ∨
        ∃ i ∈ T, x ∈ φ i '' ((if s i then inftySmoothing else zeroSmoothing) ∩ standardBall) := by
  rw [mem_iff, Subtype.forall, Subtype.exists]
  exact or_congr Iff.rfl ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, hx⟩, fun ⟨i, hi, hx⟩ => ⟨i, hi, hx⟩⟩

/-- One more crossing, `i`, is smoothed. -/
private theorem smoothing_stateSmoothing_insert [DecidableEq ι] {T : Finset ι} {s' : ι → Bool}
    {i : ι} (hd : Pairwise (Function.onFun Disjoint fun i => φ i '' standardBall)) (hi : i ∉ T)
    (hs : ∀ j ∈ T, s' j = s j) :
    smoothing (φ i) (s' i) (stateSmoothing (fun j : T => φ j) (fun j => s j) L) =
      stateSmoothing (fun j : (insert i T : Finset ι) => φ j) (fun j => s' j) L := by
  ext x
  rw [mem_restrict_iff, smoothing, mem_union, mem_sdiff, mem_restrict_iff, Finset.forall_mem_insert,
    Finset.exists_mem_insert]
  constructor
  · rintro (⟨⟨h1, h2⟩ | ⟨j, hj, hx⟩, h3⟩ | h2)
    · exact Or.inl ⟨h1, h3, h2⟩
    · exact Or.inr (Or.inr ⟨j, hj, (hs j hj).symm ▸ hx⟩)
    · exact Or.inr (Or.inl h2)
  · rintro (⟨h1, h2, h3⟩ | h2 | ⟨j, hj, hx⟩)
    · exact Or.inl ⟨Or.inl ⟨h1, h3⟩, h2⟩
    · exact Or.inr h2
    · exact Or.inl ⟨Or.inr ⟨j, hj, hs j hj ▸ hx⟩, fun hx' =>
        disjoint_left.1 (hd (ne_of_mem_of_not_mem hj hi).symm) hx'
          (image_mono inter_subset_right hx)⟩

end Sets

section StateSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ι : Type*} [DecidableEq ι]
  {φ : ι → EuclideanSpace ℝ (Fin 3) → M} {L : Set M}

/-- **The state sum.** The framed link `L` has the crossings `φ i`; for a finite set `T` of
crossings and a subset `t` of `T` let `K T t` be the framed link with the `∞`-smoothing at the
crossings in `t` and the `0`-smoothing at the other ones of `T`, which still has the remaining
crossings. Then `L` is in the skein module the sum of its states at `T`, each with the coefficient
`A` for every `0`-smoothing and `A⁻¹` for every `∞`-smoothing. -/
theorem mk_eq_sum_states (R : Type*) [CommRing R] (A : Rˣ)
    (hd : Pairwise (Function.onFun Disjoint fun i => φ i '' standardBall))
    {K : Finset ι → Finset ι → FramedLink I M}
    (hK : ∀ T t, (K T t : Set M) =
      stateSmoothing (fun i : T => φ i) (fun i => decide (i.1 ∈ t)) L)
    (hc : ∀ T t, ∀ i ∉ T, ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (j k : Fin n),
      IsCrossing o b (φ i) j k ∧ (K T t : Set M) = bandSet b) (T : Finset ι) :
    SkeinModule.mk o R A (K ∅ ∅) = ∑ t ∈ T.powerset,
      ((A : R) ^ (T \ t).card * ((A⁻¹ : Rˣ) : R) ^ t.card) • SkeinModule.mk o R A (K T t) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [ih, Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := fun h => hi (Finset.mem_powerset.1 ht h)
    have h0 := smoothing_stateSmoothing_insert (L := L) (s := fun j => decide (j ∈ t))
      (s' := fun j => decide (j ∈ t)) hd hi fun _ _ => rfl
    have h1 := smoothing_stateSmoothing_insert (L := L) (s := fun j => decide (j ∈ t))
      (s' := fun j => decide (j ∈ insert i t)) hd hi fun j hj => by
        simp [ne_of_mem_of_not_mem hj hi]
    rw [← hK, ← hK, decide_eq_false hit] at h0
    rw [← hK, ← hK, decide_eq_true (Finset.mem_insert_self i t)] at h1
    obtain ⟨n, b, j, k, hb, hL⟩ := hc T t i hi
    have h := SkeinModule.mk_skeinTriple o R A ((FramedCrossingTests.isSkeinTriple_iff (K T t)
      (K (insert i T) t) (K (insert i T) (insert i t))).2 ⟨φ i, n, b, j, k, hb, hL, h0.symm,
        h1.symm⟩)
    rw [h, smul_add, smul_smul, smul_smul, Finset.insert_sdiff_of_notMem _ hit,
      Finset.card_insert_of_notMem (fun h => hi (Finset.mem_sdiff.1 h).1),
      Finset.card_insert_of_notMem hit, Finset.insert_sdiff_insert]
    congr 2
    · ring
    · rw [Finset.sdiff_insert_of_notMem hi]
      ring

end StateSum

/-- Both states of the Hopf link at one of its crossings are framed knots. -/
theorem exists_framedKnot_hopf : ∃ φ : Unit → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    ∀ s : Unit → Bool, ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) = stateSmoothing φ s (bandSet HopfTriple.plusBands) ∧
        L.numComponentsB = 1 := by
  obtain ⟨φ, h⟩ := FramedCrossingTests.isCrossing_hopf
  refine ⟨fun _ => φ, fun s => ?_⟩
  obtain ⟨L, hL, hn⟩ := FramedCrossingTests.exists_framedLink_smoothing h (by decide) (s ())
  exact ⟨L, hL.trans (stateSmoothing_of_unique (φ := fun _ : Unit => φ) s _).symm, by omega⟩

/-- The `0`-smoothing of the standard picture passes through a point of the second quadrant, which
the `∞`-smoothing avoids. -/
theorem mem_stateSmoothing_iff (s : Bool) : (!₂[-(3 / 4), 3 / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈
    stateSmoothing (fun _ : Unit => id) (fun _ => s) ∅ ↔ s = false := by
  have h : (!₂[-(3 / 4), 3 / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro k
    fin_cases k <;> norm_num [abs_le]
  have h0 : smoothAbs 0 = 1 := by
    simp [smoothAbs, Real.smoothTransition.one_of_one_le]
  have h1 : smoothAbs (3 / 4 + 3 / 4) = 3 / 2 := by
    rw [smoothAbs, Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero,
      Real.sqrt_mul_self (by norm_num)]
    norm_num
  rw [stateSmoothing_of_unique]
  cases s
  · simp [smoothing, h, zeroSmoothing, h0]
    norm_num [abs_le]
  · simp [smoothing, h, inftySmoothing, h1]
    norm_num [abs_of_pos]

/-- The crossing itself is removed. -/
theorem notMem_stateSmoothing_crossingTangle (s : Bool) :
    (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∉
      stateSmoothing (fun _ : Unit => id) (fun _ => s) crossingTangle := by
  have h : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro k
    fin_cases k <;> norm_num [abs_le]
  rw [stateSmoothing_of_unique]
  cases s <;> simp [smoothing, h, zeroSmoothing, inftySmoothing]

/-- Outside the ball nothing is added. -/
theorem notMem_stateSmoothing_empty (s : Bool) : (!₂[4, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉
    stateSmoothing (fun _ : Unit => id) (fun _ => s) ∅ := by
  have h : (!₂[4, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ standardBall := fun h => by
    have := h 0
    norm_num [abs_le] at this
  rw [stateSmoothing_of_unique]
  simp [smoothing, h]

end Published2.StateSmoothingTests
