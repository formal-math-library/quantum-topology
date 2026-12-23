import Canon.Tangle.BraidSet
import Canon.Topology.Knot.Braid
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Tests for `Canon.Topology.Knot.Braid`

Named tests for the notions of the module. The section on the strands computes the crossings of
the generators and of short words. The section on deformations shows that continuous braids
deform to the smooth braids in a box and cancels a letter against its inverse. The section on the writhe of a braid word checks the
value on the standard braid words of the figure-eight knot and of the trefoils, the sign
convention on single letters, additivity, the behaviour under inversion, and that the writhe
only depends on the braid that the word presents.
-/

namespace GeometricBraid

section Strands

/-- The fixed points stand on the line `y = 0` in the order of their numbers, from left to right,
so they are distinct and the neighbours of a strand are its neighbours on the line. -/
theorem strictMono_basePoint : ∀ n : ℕ, StrictMono (fun j : Fin n => (basePoint j).1) ∧
    ∀ j : Fin n, (basePoint j).2 = 0 :=
  fun _ => ⟨fun _ _ h => Nat.cast_lt.2 (Fin.lt_def.1 h), fun _ => rfl⟩

/-- The three points of `GeometricBraid 3` stand on the line `y = 0`, one unit apart. -/
theorem basePoint_three :
    basePoint (0 : Fin 3) = (0, 0) ∧ basePoint (1 : Fin 3) = (1, 0) ∧
      basePoint (2 : Fin 3) = (2, 0) := by
  simp [basePoint]

/-- The trivial braid is pure and all its strands are vertical, so any two moments of a strand
have the same point, and distinct strands never meet. -/
theorem refl_vertical (n : ℕ) :
    (refl n).perm = 1 ∧ ∀ (j : Fin n) (s t : unitInterval),
      (refl n).strand j s = (refl n).strand j t ∧ ((refl n).strand j t).2 = 0 :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- In the crossing at the places `1, 2` the left strand moves right by one, the right strand
moves left by one and the strands at the places `0` and `3` stay. -/
theorem generatorShift_values :
    generatorShift 1 1 = 1 ∧ generatorShift 1 2 = -1 ∧ generatorShift 1 0 = 0 ∧
      generatorShift 1 3 = 0 := by
  norm_num [generatorShift]

/-- A crossing has no net displacement: the shifts of all the strands add up to `0`. -/
theorem sum_generatorShift {n i : ℕ} (h : i + 1 < n) :
    ∑ j ∈ Finset.range n, generatorShift i j = 0 := by
  simp [generatorShift, Finset.sum_sub_distrib, h, (i.lt_succ_self).trans h]

/-- Halfway through a positive crossing of the places `0, 1` both strands are over `x = 1/2`, the
one coming from the left at `y = -1/4` and the one coming from the right at `y = 1/4`, while the
third strand stands still. -/
theorem generatorStrand_positive_mid :
    generatorStrand (0 : Fin (3 - 1)) true 0 ⟨1 / 2, by norm_num, by norm_num⟩ =
        (1 / 2, -(1 / 4)) ∧
      generatorStrand (0 : Fin (3 - 1)) true 1 ⟨1 / 2, by norm_num, by norm_num⟩ =
        (1 / 2, 1 / 4) ∧
      generatorStrand (0 : Fin (3 - 1)) true 2 ⟨1 / 2, by norm_num, by norm_num⟩ = (2, 0) := by
  norm_num [generatorShift]

/-- Halfway through a negative crossing of the places `0, 1` the strand coming from the left is
at `y = 1/4` and the one coming from the right at `y = -1/4`. -/
theorem generatorStrand_negative_mid :
    generatorStrand (0 : Fin (3 - 1)) false 0 ⟨1 / 2, by norm_num, by norm_num⟩ =
        (1 / 2, 1 / 4) ∧
      generatorStrand (0 : Fin (3 - 1)) false 1 ⟨1 / 2, by norm_num, by norm_num⟩ =
        (1 / 2, -(1 / 4)) := by
  norm_num [generatorShift]

/-- The two crossings at one place are mirror images in the plane `y = 0`. -/
theorem generatorStrand_mirror {n : ℕ} (i : Fin (n - 1)) (j : Fin n) (t : unitInterval) :
    generatorStrand i false j t =
      ((generatorStrand i true j t).1, -(generatorStrand i true j t).2) := by
  simp

/-- The strands of an elementary braid meet at no time, and in the middle of a positive crossing
`σ_{i+1}` the strands `i` and `i + 1` are over one point of the picture, `i` on the side of the
viewer. The shift of a strand is the distance it moves to the right. -/
theorem generatorStrand_disjoint_and_over {n : ℕ} (i : Fin (n - 1)) :
    (∀ (p : Bool) (t : unitInterval) (j k : Fin n), j ≠ k →
        generatorStrand i p j t ≠ generatorStrand i p k t) ∧
      (∀ j : Fin n, (generatorStrand i true j 1).1 - (generatorStrand i true j 0).1 =
        generatorShift i j) ∧
      (generatorStrand i true ⟨i, by omega⟩ ⟨1 / 2, by norm_num, by norm_num⟩).2 < 0 ∧
      0 < (generatorStrand i true ⟨i + 1, by omega⟩ ⟨1 / 2, by norm_num, by norm_num⟩).2 ∧
      (generatorStrand i true ⟨i, by omega⟩ ⟨1 / 2, by norm_num, by norm_num⟩).1 =
        (generatorStrand i true ⟨i + 1, by omega⟩ ⟨1 / 2, by norm_num, by norm_num⟩).1 := by
  refine ⟨fun p t j k h e => h (injective_generatorStrand_apply i p t e), fun j => ?_, ?_, ?_, ?_⟩
  · simp only [generatorStrand_apply, Set.Icc.coe_one, Set.Icc.coe_zero]
    ring
  · norm_num [generatorShift]
  · norm_num [generatorShift]
  · norm_num [generatorShift]
    ring

/-- The shifts are what keeps the strands of `σ₁³` and `σ₁σ₂⁻¹σ₁σ₂⁻¹` apart: two strands are at
distinct points at all times. -/
theorem ofWord_trefoil_figureEight_disjoint (t : unitInterval) :
    (ofWord ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))).strand 0 t ≠
        (ofWord ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))).strand 1 t ∧
      (ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 0 t ≠
        (ofWord ([(0, true), (1, false), (0, true), (1, false)] :
          List (Fin (3 - 1) × Bool))).strand 2 t :=
  ⟨fun e => absurd ((ofWord _).injective t e) (by decide),
    fun e => absurd ((ofWord _).injective t e) (by decide)⟩

/-- A generator exchanges its two places, so the strands end at the exchanged points. -/
theorem generator_exchanges :
    (generator (0 : Fin (3 - 1)) true).perm 0 = 1 ∧
      (generator (0 : Fin (3 - 1)) true).perm 1 = 0 ∧
      (generator (0 : Fin (3 - 1)) true).perm 2 = 2 ∧
      (generator (0 : Fin (3 - 1)) true).strand 0 1 = (1, 0) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change generatorStrand (0 : Fin (3 - 1)) true 0 1 = (1, 0)
  norm_num [generatorShift, basePoint]

/-- In the middle of `σ₁` the strand from the left is in front of the picture plane, at
`y = -1/4`, and in the middle of its inverse it is behind, at `y = 1/4`. -/
theorem generator_strand_mid :
    (generator (0 : Fin (3 - 1)) true).strand 0 ⟨1 / 2, by norm_num, by norm_num⟩ =
        (1 / 2, -(1 / 4)) ∧
      (generator (0 : Fin (3 - 1)) false).strand 0 ⟨1 / 2, by norm_num, by norm_num⟩ =
        (1 / 2, 1 / 4) := by
  constructor
  · change generatorStrand (0 : Fin (3 - 1)) true 0 _ = _
    norm_num [generatorShift]
  · change generatorStrand (0 : Fin (3 - 1)) false 0 _ = _
    norm_num [generatorShift]

/-- The permutation of a concatenation of words is that of the first followed by that of the
second. -/
theorem ofWord_perm_append {n : ℕ} (u v : List (Fin (n - 1) × Bool)) :
    (ofWord (u ++ v)).perm = (ofWord u).perm.trans (ofWord v).perm := by
  induction u with
  | nil => rfl
  | cons l u ih => simp only [List.cons_append, ofWord, trans, ih, Equiv.trans_assoc]

/-- Reading from the left, `σ₁σ₂` takes the first strand across both crossings to the last
place, and the other two strands one place back. -/
theorem ofWord_perm_two_letters :
    ((ofWord ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool))).perm 0,
      (ofWord ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool))).perm 1,
      (ofWord ([(0, true), (1, true)] : List (Fin (3 - 1) × Bool))).perm 2) = (2, 0, 1) := by
  simp only [ofWord, trans, generator, refl]
  decide

/-- The word `σ₁σ₂⁻¹σ₁σ₂⁻¹`, whose closure is the figure-eight knot, permutes the three places
in one cycle, and `σ₁³`, whose closure is the trefoil, exchanges its two places. -/
theorem ofWord_perm_figureEight_trefoil :
    ((ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).perm 0,
      (ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).perm 1,
      (ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).perm 2) =
        (1, 2, 0) ∧
      (ofWord ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))).perm 0 = 1 := by
  simp only [ofWord, trans, generator, refl]
  decide

/-- A quarter of the way through `σ₁σ₂⁻¹` the first strand is in the middle of the positive
crossing with the second, and the third strand has not moved. -/
theorem ofWord_first_crossing :
    (ofWord ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 0
        ⟨1 / 4, by norm_num, by norm_num⟩ = (1 / 2, -(1 / 4)) ∧
      (ofWord ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 2
        ⟨1 / 4, by norm_num, by norm_num⟩ = (2, 0) := by
  constructor
  · change ((generatorStrand (0 : Fin (3 - 1)) true 0).trans _) _ = _
    erw [Path.trans_apply, dif_pos (by norm_num)]
    norm_num [generatorShift]
  · change ((generatorStrand (0 : Fin (3 - 1)) true 2).trans _) _ = _
    erw [Path.trans_apply, dif_pos (by norm_num)]
    norm_num [generatorShift]

/-- Five eighths of the way through `σ₁σ₂⁻¹` the first strand is in the middle of the negative
crossing at the last two places. -/
theorem ofWord_second_crossing :
    (ofWord ([(0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 0
        ⟨5 / 8, by norm_num, by norm_num⟩ = (3 / 2, 1 / 4) := by
  change ((generatorStrand (0 : Fin (3 - 1)) true 0).trans
    ((generatorStrand (1 : Fin (3 - 1)) false 1).trans (Path.refl (basePoint (2 : Fin 3))))) _ = _
  erw [Path.trans_apply, dif_neg (by norm_num), Path.trans_apply, dif_pos (by norm_num)]
  norm_num [generatorShift]

open Set unitInterval in
/-- Smooth tangles in a slab that satisfy the conditions on a braid give braids: if `n` disjoint
smooth arcs rise with positive vertical speed from the points `(j, 0)` at height `0` to the
points `(π j, 0)` at height `1`, then there is a `GeometricBraid` with permutation `π` whose
strands, drawn against the height, sweep out the same arcs. -/
theorem exists_geometricBraid_of_tangle {n : ℕ} (π : Equiv.Perm (Fin n))
    (γ : Fin n → ℝ → (ℝ × ℝ) × ℝ) (hγ : ∀ j, ContDiff ℝ ⊤ (γ j))
    (h0 : ∀ j, γ j 0 = (basePoint j, 0)) (h1 : ∀ j, γ j 1 = (basePoint (π j), 1))
    (hup : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (fun s => (γ j s).2) s)
    (hdisj : ∀ j k, j ≠ k → Disjoint (γ j '' Icc 0 1) (γ k '' Icc 0 1)) :
    ∃ β : GeometricBraid n, β.perm = π ∧
      ∀ j, range (fun t : I => (β.strand j t, (t : ℝ))) = γ j '' Icc 0 1 := by
  have hc : ∀ j, Continuous (γ j) := fun j => (hγ j).continuous
  have hm : ∀ j, StrictMonoOn (fun s => (γ j s).2) (Icc 0 1) := fun j =>
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hc j).snd.continuousOn fun s hs =>
      hup j s (interior_subset hs)
  have hmem : ∀ j (s : I), (γ j s).2 ∈ Icc (0 : ℝ) 1 := fun j s => by
    constructor
    · simpa [h0] using (hm j).monotoneOn (left_mem_Icc.2 zero_le_one) s.2 s.2.1
    · simpa [h1] using (hm j).monotoneOn s.2 (right_mem_Icc.2 zero_le_one) s.2.2
  let e : Fin n → I ≃ I := fun j =>
    Equiv.ofBijective (fun s => ⟨(γ j s).2, hmem j s⟩)
      ⟨fun s t h => Subtype.ext ((hm j).injOn s.2 t.2 (congrArg Subtype.val h)), fun t => by
        obtain ⟨s, hs, h⟩ := intermediate_value_Icc zero_le_one (hc j).snd.continuousOn
          (show (t : ℝ) ∈ Icc (γ j 0).2 (γ j 1).2 by simp [h0, h1])
        exact ⟨⟨s, hs⟩, Subtype.ext h⟩⟩
  have he : ∀ j, Continuous (e j).symm := fun j =>
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e j)
      (((hc j).snd.comp continuous_subtype_val).subtype_mk _)
  have hs : ∀ j (t : I), γ j ((e j).symm t) = ((γ j ((e j).symm t)).1, (t : ℝ)) := fun j t =>
    Prod.ext rfl (congrArg Subtype.val ((e j).apply_symm_apply t))
  have e0 : ∀ j, (e j).symm 0 = 0 := fun j =>
    (e j).symm_apply_eq.2 (Subtype.ext (congrArg Prod.snd (h0 j)).symm)
  have e1 : ∀ j, (e j).symm 1 = 1 := fun j =>
    (e j).symm_apply_eq.2 (Subtype.ext (congrArg Prod.snd (h1 j)).symm)
  refine ⟨⟨π, fun j =>
    { toFun := fun t => (γ j ((e j).symm t)).1
      continuous_toFun := (hc j).fst.comp (continuous_subtype_val.comp (he j))
      source' := by simp [e0, h0]
      target' := by simp [e1, h1] }, fun t j k h => ?_⟩, rfl, fun j => ?_⟩
  · by_contra hjk
    refine Set.disjoint_left.1 (hdisj j k hjk) (mem_image_of_mem _ ((e j).symm t).2) ?_
    refine ⟨((e k).symm t : ℝ), ((e k).symm t).2, ?_⟩
    rw [hs j t, hs k t]
    exact Prod.ext h.symm rfl
  · refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, ((e j).symm t).2, hs j t⟩) ?_
    rintro _ ⟨s, hs', rfl⟩
    refine ⟨e j ⟨s, hs'⟩, Prod.ext ?_ rfl⟩
    simp

/-- Two strands in the plane `y = 0` cannot exchange their places: they would meet on the way,
so every braid on two strands that exchanges them leaves the plane. -/
theorem no_planar_exchange :
    ¬ ∃ β : GeometricBraid 2, β.perm = Equiv.swap 0 1 ∧
      ∀ (j : Fin 2) (t : unitInterval), (β.strand j t).2 = 0 := by
  rintro ⟨β, hp, hy⟩
  let f : unitInterval → ℝ := fun t => (β.strand 0 t).1 - (β.strand 1 t).1
  have hf : Continuous f := (β.strand 0).continuous.fst.sub (β.strand 1).continuous.fst
  have h0 : f 0 = -1 := by
    show (β.strand 0 0).1 - (β.strand 1 0).1 = -1
    rw [(β.strand 0).source, (β.strand 1).source]
    simp [basePoint]
  have h1 : f 1 = 1 := by
    show (β.strand 0 1).1 - (β.strand 1 1).1 = 1
    rw [(β.strand 0).target, (β.strand 1).target, hp]
    simp [basePoint]
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hf
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) by simp [h0, h1])
  exact absurd (β.injective t (Prod.ext (sub_eq_zero.1 ht) ((hy 0 t).trans (hy 1 t).symm))) (by decide)

end Strands

section Deformations

open scoped unitInterval

variable {n : ℕ}

/-- Every braid can be deformed, through braids with the same end points, into one whose strands
are polynomial in the height: continuous strands bring in no wild braid. -/
theorem exists_polynomial_deformation (β : GeometricBraid n) :
    ∃ γ : GeometricBraid n, γ.perm = β.perm ∧
      (∀ j, ∃ p q : Polynomial ℝ, ∀ t : I, γ.strand j t = (p.eval (t : ℝ), q.eval (t : ℝ))) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : I,
        Function.Injective fun j => (1 - s) • β.strand j t + s • γ.strand j t := by
  -- the differences of two strands form a compact set avoiding the origin
  let K : Set (ℝ × ℝ) :=
    ⋃ e ∈ {e : Fin n × Fin n | e.1 ≠ e.2}, Set.range fun t => β.strand e.1 t - β.strand e.2 t
  have hK : IsClosed K := (Set.toFinite _).isClosed_biUnion fun e _ =>
    (isCompact_range ((β.strand e.1).continuous.sub (β.strand e.2).continuous)).isClosed
  have h0 : (0 : ℝ × ℝ) ∈ Kᶜ := by
    simp only [K, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range, not_exists]
    exact fun e he t h => he (β.injective t (sub_eq_zero.1 h))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 0 h0
  have sep : ∀ j k, j ≠ k → ∀ t, δ ≤ ‖β.strand j t - β.strand k t‖ := fun j k hjk t => by
    by_contra h
    exact hball (mem_ball_zero_iff.2 (not_le.1 h)) (Set.mem_biUnion (x := (j, k)) hjk ⟨t, rfl⟩)
  -- approximation of one coordinate with the same values at the ends
  have approx : ∀ f : C(I, ℝ), ∃ p : Polynomial ℝ, p.eval 0 = f 0 ∧ p.eval 1 = f 1 ∧
      ∀ t : I, |p.eval (t : ℝ) - f t| < δ / 3 := by
    intro f
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (Set.IccExtend zero_le_one f)
      (f.continuous.Icc_extend' (h := zero_le_one)).continuousOn (δ / 6) (by positivity)
    have hp' : ∀ t : I, |p.eval (t : ℝ) - f t| < δ / 6 := fun t => by
      simpa [Set.IccExtend_of_mem _ _ t.2] using hp t t.2
    refine ⟨p + (1 - Polynomial.X) * Polynomial.C (f 0 - p.eval 0) +
      Polynomial.X * Polynomial.C (f 1 - p.eval 1), by simp, by simp, fun t => ?_⟩
    have a := abs_lt.1 (hp' 0)
    have b := abs_lt.1 (hp' 1)
    have c := abs_lt.1 (hp' t)
    have ht := t.2.1
    have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at a b
    rw [abs_lt]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a.1.le ht', mul_le_mul_of_nonneg_left a.2.le ht',
      mul_le_mul_of_nonneg_left b.1.le ht, mul_le_mul_of_nonneg_left b.2.le ht]
  choose p p0 p1 hp using fun j => approx ⟨fun t => (β.strand j t).1, by fun_prop⟩
  choose q q0 q1 hq using fun j => approx ⟨fun t => (β.strand j t).2, by fun_prop⟩
  simp only [ContinuousMap.coe_mk] at p0 p1 hp q0 q1 hq
  have close : ∀ j (t : I),
      ‖((p j).eval (t : ℝ), (q j).eval (t : ℝ)) - β.strand j t‖ < δ / 3 := fun j t =>
    max_lt (hp j t) (hq j t)
  have inj : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : I, Function.Injective fun j =>
      (1 - s) • β.strand j t + s • ((p j).eval (t : ℝ), (q j).eval (t : ℝ)) := by
    intro s hs t j k h
    by_contra hjk
    simp only at h
    have e : β.strand j t - β.strand k t =
        s • ((β.strand j t - ((p j).eval (t : ℝ), (q j).eval (t : ℝ))) +
          (((p k).eval (t : ℝ), (q k).eval (t : ℝ)) - β.strand k t)) := by
      linear_combination (norm := module) h
    have := sep j k hjk t
    rw [e, norm_smul, Real.norm_of_nonneg hs.1] at this
    have hn := (norm_add_le (β.strand j t - ((p j).eval (t : ℝ), (q j).eval (t : ℝ)))
      (((p k).eval (t : ℝ), (q k).eval (t : ℝ)) - β.strand k t))
    rw [norm_sub_rev (β.strand j t)] at hn
    nlinarith [close j t, close k t, hs.1, hs.2, norm_nonneg ((β.strand j t -
      ((p j).eval (t : ℝ), (q j).eval (t : ℝ))) + (((p k).eval (t : ℝ), (q k).eval (t : ℝ)) -
      β.strand k t))]
  refine ⟨⟨β.perm, fun j =>
    { toFun := fun t => ((p j).eval (t : ℝ), (q j).eval (t : ℝ))
      continuous_toFun := by fun_prop
      source' := by simp [p0, q0]
      target' := by simp [p1, q1] }, fun t => ?_⟩, rfl, fun j => ⟨p j, q j, fun _ => rfl⟩,
    fun s hs t => by simpa using inj s hs t⟩
  simpa using inj 1 ⟨zero_le_one, le_rfl⟩ t

/-- Drawn in the unit box by an injective map of the plane onto the open cross-section, a braid
deforms into a braid in the sense of `TangleB.IsBraidSet`, with the same permutation: the
continuous strands give the tangles of the definition by tangles, up to deformation. -/
theorem exists_deformation_isBraidSet (β : GeometricBraid n) :
    ∃ γ : GeometricBraid n, γ.perm = β.perm ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : I,
        Function.Injective fun j => (1 - s) • β.strand j t + s • γ.strand j t) ∧
      TangleB.IsBraidSet 0 1 0 1 (fun j : Fin n => 1 / 2 + Real.arctan j / Real.pi) β.perm
        {z | ∃ (j : Fin n) (t : I), z = (1 / 2 + Real.arctan (γ.strand j t).1 / Real.pi,
          2 * Real.arctan (γ.strand j t).2 / Real.pi, 1 - (t : ℝ))} := by
  obtain ⟨γ, hperm, hpoly, hdef⟩ := exists_polynomial_deformation β
  refine ⟨γ, hperm, hdef, ?_⟩
  rw [← hperm]
  choose p q hpq using hpoly
  let a : Fin n → ℝ → ℝ × ℝ × ℝ := fun j s =>
    (1 / 2 + Real.arctan ((p j).eval s) / Real.pi,
      2 * Real.arctan ((q j).eval s) / Real.pi, 1 - s)
  have hcd : ∀ r : Polynomial ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) fun s => r.eval s := fun r => by
    simpa [Polynomial.coe_aeval_eq_eval] using r.contDiff_aeval (𝕜 := ℝ) (↑(⊤ : ℕ∞))
  have ha : ∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (a j) := fun j =>
    ((contDiff_const.add ((Real.contDiff_arctan.comp (hcd (p j))).div_const _))).prodMk
      ((((contDiff_const.mul (Real.contDiff_arctan.comp (hcd (q j)))).div_const _)).prodMk
        (contDiff_const.sub contDiff_id))
  have hz : ∀ j s, (deriv (a j) s).2.2 = -1 := fun j s => by
    have h := (((ha j).differentiable (by simp)) s).hasDerivAt
    have h2 : HasDerivAt (fun r => (a j r).2.2) (deriv (a j) s).2.2 s := h.snd.snd
    exact h2.unique (by simpa using (hasDerivAt_id s).const_sub 1)
  have hbox : ∀ j s, (0 < (a j s).1 ∧ (a j s).1 < 1) ∧ -1 < (a j s).2.1 ∧ (a j s).2.1 < 1 := by
    intro j s
    have u := Real.arctan_mem_Ioo ((p j).eval s)
    have v := Real.arctan_mem_Ioo ((q j).eval s)
    have hπ := Real.pi_pos
    simp only [a]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> linarith [u.1, u.2, v.1, v.2]
  have hend : ∀ j, a j 0 = (1 / 2 + Real.arctan j / Real.pi, 0, 1) ∧
      a j 1 = (1 / 2 + Real.arctan (γ.perm j) / Real.pi, 0, 0) := fun j => by
    have s0 := (hpq j 0).symm.trans (γ.strand j).source
    have s1 := (hpq j 1).symm.trans (γ.strand j).target
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, basePoint, Prod.mk.injEq] at s0 s1
    simp [a, s0.1, s0.2, s1.1, s1.2]
  have heq : ∀ j (t : I), a j t = (1 / 2 + Real.arctan (γ.strand j t).1 / Real.pi,
      2 * Real.arctan (γ.strand j t).2 / Real.pi, 1 - (t : ℝ)) := fun j t => by simp [a, hpq j t]
  let T : TangleB n 0 :=
    { width := 1
      height := 1
      width_pos := one_pos
      height_pos := one_pos
      arc := a
      circle := fun c => c.elim0
      arc_contDiff := ha
      circle_contDiff := fun c => c.elim0
      circle_periodic := fun c => c.elim0
      arc_deriv_ne_zero := fun j s _ h => by
        have := hz j s
        rw [h] at this
        norm_num at this
      circle_deriv_ne_zero := fun c => c.elim0
      arc_injective := fun j k s hs r hr h => by
        obtain rfl : s = r := by linarith [show 1 - s = 1 - r from congrArg (fun z => z.2.2) h]
        simp only [a, Prod.mk.injEq, add_right_inj, and_true] at h
        have hπ := Real.pi_ne_zero
        field_simp at h
        refine ⟨γ.injective ⟨s, hs⟩ ?_, rfl⟩
        simp only [hpq, Prod.mk.injEq]
        exact ⟨Real.arctan_injective h.1, Real.arctan_injective h.2⟩
      circle_injective := fun c => c.elim0
      arc_ne_circle := fun _ c => c.elim0
      arc_mem_openBox := fun j s hs =>
        ⟨(hbox j s).1.1, (hbox j s).1.2, (hbox j s).2.1, (hbox j s).2.2,
          show 0 < 1 - s by linarith [hs.2], show 1 - s < 1 by linarith [hs.1]⟩
      circle_mem_openBox := fun c => c.elim0
      arc_zero_mem := fun j => ⟨(hbox j 0).1.1, (hbox j 0).1.2, by rw [(hend j).1],
        Or.inr (by rw [(hend j).1])⟩
      arc_one_mem := fun j => ⟨(hbox j 1).1.1, (hbox j 1).1.2, by rw [(hend j).2],
        Or.inl (by rw [(hend j).2])⟩ }
  refine ⟨sub_zero 1, T, (sub_zero 1).symm, (sub_zero 1).symm, ?_, fun j => ?_,
    fun j s _ => by show (deriv (a j) s).2.2 ≠ 0; rw [hz]; norm_num⟩
  · simp only [Prod.mk_zero_zero, add_zero, Set.image_id']
    ext z
    simp only [TangleB.carrier, Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_range,
      IsEmpty.exists_iff, or_false, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, t, rfl⟩
      exact ⟨j, t, t.2, heq j t⟩
    · rintro ⟨j, s, hs, rfl⟩
      exact ⟨j, ⟨s, hs⟩, heq j ⟨s, hs⟩⟩
  · simp only [Prod.mk_zero_zero, add_zero, T, (hend j).1, (hend j).2]

/-- During the first half of the time the braid of a word runs through its first letter. -/
theorem ofWord_cons_left (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (j : Fin n)
    (t : I) (h : (t : ℝ) ≤ 1 / 2) :
    (ofWord (l :: w)).strand j t =
      generatorStrand l.1 l.2 j ⟨2 * t, by linarith [t.2.1], by linarith⟩ := by
  change ((generatorStrand l.1 l.2 j).trans _) t = _
  erw [Path.trans_apply, dif_pos h]

/-- During the second half of the time the braid of a word runs through the other letters. -/
theorem ofWord_cons_right (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (j : Fin n)
    (t : I) (h : ¬(t : ℝ) ≤ 1 / 2) :
    (ofWord (l :: w)).strand j t = (ofWord w).strand ((generator l.1 l.2).perm j)
      ⟨2 * t - 1, by linarith [not_le.1 h], by linarith [t.2.2]⟩ := by
  change ((generatorStrand l.1 l.2 j).trans _) t = _
  erw [Path.trans_apply, dif_neg h]
  rfl

/-- `σ₁³`, whose closure is the trefoil, is three crossings in which the two strands take turns
to be over. -/
theorem ofWord_trefoil_crossings :
    ((ofWord ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))).strand 0
        ⟨1 / 4, by norm_num, by norm_num⟩ = (1 / 2, -(1 / 4))) ∧
      ((ofWord ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))).strand 0
        ⟨5 / 8, by norm_num, by norm_num⟩ = (1 / 2, 1 / 4)) ∧
      ((ofWord ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))).strand 0
        ⟨13 / 16, by norm_num, by norm_num⟩ = (1 / 2, -(1 / 4))) ∧
      ((ofWord ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))).strand 1
        ⟨1 / 4, by norm_num, by norm_num⟩ = (1 / 2, 1 / 4)) ∧
      ((ofWord ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))).strand 1
        ⟨5 / 8, by norm_num, by norm_num⟩ = (1 / 2, -(1 / 4))) ∧
      ((ofWord ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool))).strand 1
        ⟨13 / 16, by norm_num, by norm_num⟩ = (1 / 2, 1 / 4)) := by
  norm_num [ofWord_cons_left, ofWord_cons_right, generator, generatorShift, Equiv.swap_apply_def,
    Fin.ext_iff]

/-- `σ₁σ₂⁻¹σ₁σ₂⁻¹`, whose closure is the figure-eight knot: in the middle of its four crossings
the over strands (`y < 0`) are those that start at the places `0`, `2`, `1`, `0`. -/
theorem ofWord_figureEight_crossings :
    ((ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 0
        ⟨1 / 4, by norm_num, by norm_num⟩ = (1 / 2, -(1 / 4))) ∧
      ((ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 1
        ⟨1 / 4, by norm_num, by norm_num⟩ = (1 / 2, 1 / 4)) ∧
      ((ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 0
        ⟨5 / 8, by norm_num, by norm_num⟩ = (3 / 2, 1 / 4)) ∧
      ((ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 2
        ⟨5 / 8, by norm_num, by norm_num⟩ = (3 / 2, -(1 / 4))) ∧
      ((ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 1
        ⟨13 / 16, by norm_num, by norm_num⟩ = (1 / 2, -(1 / 4))) ∧
      ((ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 2
        ⟨13 / 16, by norm_num, by norm_num⟩ = (1 / 2, 1 / 4)) ∧
      ((ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 0
        ⟨29 / 32, by norm_num, by norm_num⟩ = (3 / 2, -(1 / 4))) ∧
      ((ofWord ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))).strand 1
        ⟨29 / 32, by norm_num, by norm_num⟩ = (3 / 2, 1 / 4)) := by
  norm_num [ofWord_cons_left, ofWord_cons_right, generator, generatorShift, Equiv.swap_apply_def,
    Fin.ext_iff]

/-- A crossing moves a strand by its shift, and the crossing at the same place that follows takes
it back by the opposite shift. -/
theorem generator_perm_eq_add_generatorShift (i : Fin (n - 1)) (b : Bool) (j : Fin n) :
    generatorShift i ((generator i b).perm j) = -generatorShift i j ∧
      (((generator i b).perm j : ℕ) : ℝ) = j + generatorShift i j := by
  simp only [generator, generatorShift, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all

/-- `σ₁³` and `σ₁σ₂⁻¹σ₁σ₂⁻¹` are built letter by letter from elementary crossings: at the end of
each letter the first strand has moved by the shift of that crossing, and in the middle of the
second and of the fourth letter it is on the strand of that crossing. -/
theorem ofWord_trefoil_figureEight_letters :
    let w : List (Fin (2 - 1) × Bool) := [(0, true), (0, true), (0, true)]
    let v : List (Fin (3 - 1) × Bool) := [(0, true), (1, false), (0, true), (1, false)]
    ((ofWord w).strand 0 ⟨1 / 2, by norm_num, by norm_num⟩).1 = generatorShift 0 0 ∧
      ((ofWord w).strand 0 ⟨3 / 4, by norm_num, by norm_num⟩).1 =
        generatorShift 0 0 + generatorShift 0 1 ∧
      ((ofWord w).strand 0 1).1 = generatorShift 0 0 + generatorShift 0 1 + generatorShift 0 0 ∧
      ((ofWord v).strand 0 1).1 =
        generatorShift 0 0 + generatorShift 1 1 + generatorShift 0 2 + generatorShift 1 2 ∧
      (ofWord w).strand 0 ⟨5 / 8, by norm_num, by norm_num⟩ =
        generatorStrand (0 : Fin (2 - 1)) true 1 ⟨1 / 2, by norm_num, by norm_num⟩ ∧
      (ofWord v).strand 0 ⟨29 / 32, by norm_num, by norm_num⟩ =
        generatorStrand (1 : Fin (3 - 1)) false 2 ⟨1 / 2, by norm_num, by norm_num⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ofWord_cons_left, ofWord_cons_right, ofWord, trans, refl, basePoint, generator,
      generatorShift, Equiv.swap_apply_def, Fin.ext_iff]

/-- In a letter followed by its inverse the two strands stay on their own sides of the plane
`y = 0`: strand `j` is displaced by a multiple of its shift, and towards `y < 0` or `y > 0` as the
sign of the letter and of the shift say. -/
theorem ofWord_cancel_sides (i : Fin (n - 1)) (b : Bool) (t : I) :
    ∃ u v : ℝ, 0 ≤ v ∧ ∀ j : Fin n, (ofWord [(i, b), (i, !b)]).strand j t =
      ((j : ℝ) + u * generatorShift i j, -((if b then 1 else -1) * v * generatorShift i j)) := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · refine ⟨2 * t, 2 * t * (1 - 2 * t), by nlinarith [t.2.1], fun j => ?_⟩
    cases b <;> simp [ofWord_cons_left _ _ _ _ h]
  by_cases h' : (2 * (t : ℝ) - 1) ≤ 1 / 2
  · refine ⟨1 - 2 * (2 * t - 1), 2 * (2 * t - 1) * (1 - 2 * (2 * t - 1)),
      by nlinarith [not_le.1 h], fun j => ?_⟩
    rw [ofWord_cons_right _ _ j t h]
    erw [ofWord_cons_left _ _ _ _ h']
    simp only [generatorStrand_apply, (generator_perm_eq_add_generatorShift i b j).1,
      (generator_perm_eq_add_generatorShift i b j).2]
    cases b <;> simp <;> ring
  · refine ⟨0, 0, le_rfl, fun j => ?_⟩
    rw [ofWord_cons_right _ _ j t h]
    erw [ofWord_cons_right _ _ _ _ h']
    simp [ofWord, refl, generator, basePoint, Path.refl]
    rfl

/-- An elementary crossing followed by the opposite one can be deformed to the trivial braid
through braids with fixed end points: `σ_{i+1}σ_{i+1}⁻¹` is trivial, and so is
`σ_{i+1}⁻¹σ_{i+1}`. -/
theorem ofWord_cancel_deformation (i : Fin (n - 1)) (b : Bool) :
    (ofWord [(i, b), (i, !b)]).perm = Equiv.refl _ ∧
    ∃ H : ℝ → Fin n → I → ℝ × ℝ, (∀ j, Continuous fun p : ℝ × I => H p.1 j p.2) ∧
      (∀ j t, H 0 j t = (ofWord [(i, b), (i, !b)]).strand j t ∧ H 1 j t = basePoint j) ∧
      (∀ (j : Fin n) (t : I) (h : (t : ℝ) ≤ 1 / 2),
        H 0 j t = generatorStrand i b j ⟨2 * t, by linarith [t.2.1], by linarith⟩) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, (∀ j, H s j 0 = basePoint j ∧ H s j 1 = basePoint j) ∧
        ∀ t, Function.Injective fun j => H s j t := by
  let β := ofWord [(i, b), (i, !b)]
  have hperm : β.perm = Equiv.refl _ := by
    ext j
    simp [β, ofWord, trans, generator, refl]
  let c : ℝ := if b then 1 else -1
  have hc : c ≠ 0 := by cases b <;> simp [c]
  have key : ∀ t : I, ∃ u v : ℝ, 0 ≤ v ∧ ∀ j : Fin n,
      β.strand j t = ((j : ℝ) + u * generatorShift i j, -(c * v * generatorShift i j)) :=
    ofWord_cancel_sides i b
  refine ⟨hperm, fun s j t => ((j : ℝ) + (1 - s) * ((β.strand j t).1 - j),
      (1 - s) * ((β.strand j t).2 - s * c * (t * (1 - t)) * generatorShift i j)),
    fun j => by fun_prop, fun j t => by simp [β, basePoint],
    fun j t h => by simp [β, ofWord_cons_left _ _ _ _ h],
    fun s hs => ⟨fun j => ?_, fun t j k h => ?_⟩⟩
  · have h0 := (β.strand j).source
    have h1 := (β.strand j).target
    simp only [hperm, Equiv.refl_apply] at h1
    have a0 := congrArg Prod.fst h0
    have b0 := congrArg Prod.snd h0
    have a1 := congrArg Prod.fst h1
    have b1 := congrArg Prod.snd h1
    simp only [basePoint] at a0 b0 a1 b1
    simp [basePoint, a0, b0, a1, b1]
  obtain ⟨u, v, hv, huv⟩ := key t
  simp only [huv, Prod.mk.injEq, add_sub_cancel_left] at h
  by_cases hw : (1 - s) * (c * (v + s * (t * (1 - t)))) = 0
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact Fin.ext (by simpa using h.1)
    have hvs : v + s * ((t : ℝ) * (1 - t)) = 0 := by
      simpa [sub_ne_zero.2 hs1.symm, hc] using hw
    have htt : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)
    have hst : v = 0 ∧ s * ((t : ℝ) * (1 - t)) = 0 :=
      ⟨by nlinarith [mul_nonneg hs.1 htt], by nlinarith [mul_nonneg hs.1 htt]⟩
    rcases mul_eq_zero.1 hst.2 with rfl | ht0
    · apply β.injective t
      simp only [huv, Prod.mk.injEq]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have e : t = 0 ∨ t = 1 := (mul_eq_zero.1 ht0).imp (fun e => Subtype.ext e)
        fun e => Subtype.ext (show (t : ℝ) = 1 by linarith)
      have e' : ∀ j, β.strand j t = basePoint j := fun j => by
        rcases e with rfl | rfl
        · exact (β.strand j).source
        · simp [hperm]
      have d : ∀ j : Fin n, u * generatorShift i j = 0 := fun j => by
        have := congrArg Prod.fst ((huv j).symm.trans (e' j))
        simpa [basePoint] using this
      simp only [d, mul_zero, add_zero] at h
      exact Fin.ext (by exact_mod_cast h.1)
  · have e : generatorShift i j = generatorShift i k := by
      refine mul_left_cancel₀ hw ?_
      linear_combination -h.2
    rw [e, add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h.1

end Deformations

section Writhe

/-- The word `σ₁σ₂⁻¹σ₁σ₂⁻¹` on three strands, whose closure is the figure-eight knot, has
writhe `0`: two positive and two negative letters. -/
theorem wordWrithe_figureEight :
    wordWrithe ([(0, true), (1, false), (0, true), (1, false)] : List (Fin 2 × Bool)) = 0 := by
  decide

/-- The word `σ₁³` on two strands, whose closure is a trefoil, has writhe `3`. -/
theorem wordWrithe_sigma_cubed :
    wordWrithe ([(0, true), (0, true), (0, true)] : List (Fin 1 × Bool)) = 3 := by
  decide

/-- The word `σ₁⁻³` on two strands, whose closure is the mirror trefoil, has writhe `-3`. -/
theorem wordWrithe_sigma_inv_cubed :
    wordWrithe ([(0, false), (0, false), (0, false)] : List (Fin 1 × Bool)) = -3 := by
  decide

/-- The word `σ₁σ₂σ₃⁻¹σ₂` on four strands has writhe `2`, although it has four letters: the
writhe is not the length of the word. -/
theorem wordWrithe_mixed_word :
    wordWrithe ([(0, true), (1, true), (2, false), (1, true)] : List (Fin 3 × Bool)) = 2 ∧
      ([(0, true), (1, true), (2, false), (1, true)] : List (Fin 3 × Bool)).length = 4 := by
  decide

/-- The empty word, which presents the trivial braid, has writhe `0`. -/
theorem wordWrithe_empty_word {m : ℕ} : wordWrithe ([] : List (Fin m × Bool)) = 0 :=
  rfl

/-- A single generator `σᵢ` has writhe `1`. -/
theorem wordWrithe_generator {m : ℕ} (i : Fin m) : wordWrithe [(i, true)] = 1 := by
  simp [wordWrithe]

/-- A single inverse generator `σᵢ⁻¹` has writhe `-1`. -/
theorem wordWrithe_generator_inv {m : ℕ} (i : Fin m) : wordWrithe [(i, false)] = -1 := by
  simp [wordWrithe]

/-- Putting a letter `σᵢ^{±1}` in front of a word changes the writhe by `±1`. -/
theorem wordWrithe_letter_cons {m : ℕ} (i : Fin m) (b : Bool) (w : List (Fin m × Bool)) :
    wordWrithe ((i, b) :: w) = (if b then 1 else -1) + wordWrithe w := by
  simp [wordWrithe]

/-- The writhe of a product of two words is the sum of their writhes. -/
theorem wordWrithe_product {m : ℕ} (u v : List (Fin m × Bool)) :
    wordWrithe (u ++ v) = wordWrithe u + wordWrithe v := by
  simp only [wordWrithe, List.map_append, List.sum_append]

/-- The power `σᵢᵏ`, written as `k` letters, has writhe `k`. -/
theorem wordWrithe_generator_pow {m : ℕ} (i : Fin m) (k : ℕ) :
    wordWrithe (List.replicate k (i, true)) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, wordWrithe_letter_cons, ih, if_pos rfl]
    push_cast
    ring

/-- The power `σᵢ⁻ᵏ`, written as `k` inverse letters, has writhe `-k`. -/
theorem wordWrithe_generator_inv_pow {m : ℕ} (i : Fin m) (k : ℕ) :
    wordWrithe (List.replicate k (i, false)) = -(k : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, wordWrithe_letter_cons, ih, if_neg Bool.false_ne_true]
    push_cast
    ring

/-- The inverse word, with the letters in the opposite order and every exponent negated, has
the opposite writhe. -/
theorem wordWrithe_inverse_word {m : ℕ} (w : List (Fin m × Bool)) :
    wordWrithe (w.map fun l => (l.1, !l.2)).reverse = -wordWrithe w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [List.map_cons, List.reverse_cons, wordWrithe_product, ih, wordWrithe_letter_cons]
    cases b <;> simp [wordWrithe]

/-- Reversing the order of the letters does not change the writhe. -/
theorem wordWrithe_reverse_word {m : ℕ} (w : List (Fin m × Bool)) :
    wordWrithe w.reverse = wordWrithe w := by
  simp [wordWrithe, List.sum_reverse]

/-- The writhe has the parity of the number of letters, and is at most that number in absolute
value. -/
theorem wordWrithe_natAbs_le_length {m : ℕ} (w : List (Fin m × Bool)) :
    (wordWrithe w).natAbs ≤ w.length ∧ (wordWrithe w - w.length) % 2 = 0 := by
  induction w with
  | nil => exact ⟨le_rfl, rfl⟩
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [wordWrithe_letter_cons, List.length_cons]
    cases b <;> constructor <;> simp <;> omega

/-- Deleting a letter next to its inverse does not change the writhe. -/
theorem wordWrithe_free_cancellation {m : ℕ} (u v : List (Fin m × Bool)) (i : Fin m)
    (b : Bool) : wordWrithe (u ++ (i, b) :: (i, !b) :: v) = wordWrithe (u ++ v) := by
  rw [wordWrithe_product, wordWrithe_product, wordWrithe_letter_cons, wordWrithe_letter_cons]
  cases b <;> simp

/-- The braid relation `σₖσₖ₊₁σₖ = σₖ₊₁σₖσₖ₊₁`, applied inside a word, does not change the
writhe. -/
theorem wordWrithe_braid_relation {m : ℕ} (u v : List (Fin m × Bool)) (k k' : Fin m)
    (b : Bool) :
    wordWrithe (u ++ (k, b) :: (k', b) :: (k, b) :: v) =
      wordWrithe (u ++ (k', b) :: (k, b) :: (k', b) :: v) := by
  simp only [wordWrithe_product, wordWrithe_letter_cons]

/-- Exchanging two adjacent letters does not change the writhe. -/
theorem wordWrithe_commutation {m : ℕ} (u v : List (Fin m × Bool)) (i j : Fin m)
    (a b : Bool) :
    wordWrithe (u ++ (i, a) :: (j, b) :: v) = wordWrithe (u ++ (j, b) :: (i, a) :: v) := by
  simp only [wordWrithe_product, wordWrithe_letter_cons]
  ring

/-- The writhe is the exponent sum: the homomorphism from the free group on the generators to
the integers that sends every generator to `1` takes the class of a word to its writhe. -/
theorem wordWrithe_eq_exponent_sum {m : ℕ} (w : List (Fin m × Bool)) :
    FreeGroup.lift (fun _ : Fin m => Multiplicative.ofAdd (1 : ℤ)) (FreeGroup.mk w) =
      Multiplicative.ofAdd (wordWrithe w) := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [List.map_cons, List.prod_cons, ih, wordWrithe_letter_cons, ofAdd_add]
    cases b <;> simp

/-- Two words with the same class in the free group on the generators have the same writhe. -/
theorem wordWrithe_eq_of_freeGroup_eq {m : ℕ} (u v : List (Fin m × Bool))
    (h : FreeGroup.mk u = FreeGroup.mk v) : wordWrithe u = wordWrithe v := by
  have e := congrArg (FreeGroup.lift (fun _ : Fin m => Multiplicative.ofAdd (1 : ℤ))) h
  rw [wordWrithe_eq_exponent_sum, wordWrithe_eq_exponent_sum] at e
  exact Multiplicative.ofAdd.injective e

/-- Two words that present the same element of the braid group, the free group on the generators
modulo the far-commutation and braid relators, have the same writhe: the writhe is a function of
the braid. -/
theorem wordWrithe_well_defined_on_braids {m : ℕ} (u v : List (Fin m × Bool))
    (h : (FreeGroup.mk u : FreeGroup (Fin m) ⧸ Subgroup.normalClosure
        {r : FreeGroup (Fin m) |
          (∃ i j : Fin m, ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) ∧
            r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) ∨
          ∃ k k' : Fin m, (k : ℕ) + 1 = k' ∧
            r = FreeGroup.of k * FreeGroup.of k' * FreeGroup.of k *
              (FreeGroup.of k' * FreeGroup.of k * FreeGroup.of k')⁻¹}) = FreeGroup.mk v) :
    wordWrithe u = wordWrithe v := by
  have hker : Subgroup.normalClosure
      {r : FreeGroup (Fin m) |
        (∃ i j : Fin m, ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) ∧
          r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) ∨
        ∃ k k' : Fin m, (k : ℕ) + 1 = k' ∧
          r = FreeGroup.of k * FreeGroup.of k' * FreeGroup.of k *
            (FreeGroup.of k' * FreeGroup.of k * FreeGroup.of k')⁻¹} ≤
      (FreeGroup.lift fun _ : Fin m => Multiplicative.ofAdd (1 : ℤ)).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro r (⟨i, j, -, rfl⟩ | ⟨k, k', -, rfl⟩) <;> simp [MonoidHom.mem_ker]
  have e := congrArg (QuotientGroup.lift _
    (FreeGroup.lift fun _ : Fin m => Multiplicative.ofAdd (1 : ℤ)) hker) h
  rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk, wordWrithe_eq_exponent_sum,
    wordWrithe_eq_exponent_sum] at e
  exact Multiplicative.ofAdd.injective e

/-- The writhe is not determined by the permutation of the strands: `σ₁` and `σ₁⁻¹` induce the
same transposition and have different writhes. -/
theorem wordWrithe_not_function_of_perm :
    (ofWord ([(0, true)] : List (Fin (2 - 1) × Bool))).perm =
        (ofWord ([(0, false)] : List (Fin (2 - 1) × Bool))).perm ∧
      wordWrithe ([(0, true)] : List (Fin (2 - 1) × Bool)) ≠
        wordWrithe ([(0, false)] : List (Fin (2 - 1) × Bool)) :=
  ⟨rfl, by decide⟩

end Writhe

end GeometricBraid
