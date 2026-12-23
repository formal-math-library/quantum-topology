/-
Tests of the convex polyhedra of the Klein model, `Published3.KleinModel.polyhedron`,
`Published3.KleinModel.IsPolyhedron` and `Published3.KleinModel.HasCompactFaces`.
-/
import Canon.Geometry.Hyperbolic.PolarHyperplane
import Canon.Lemmas.Links3.Hyperbolic.KleinFace
import Canon.Lemmas.Links3.Hyperbolic.KleinPlane
import Canon.Published3.Hyperbolic.KleinPolyhedron
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Published3.KleinModel

open Set Metric

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Set (E × ℝ)}

/-- Without any half-space the polyhedron is the whole hyperbolic space. -/
theorem polyhedron_empty : polyhedron (∅ : Set (E × ℝ)) = ball 0 1 := by
  ext x
  simp [polyhedron]

/-- Hyperbolic space itself is a polyhedron without proper faces. -/
theorem hasCompactFaces_empty : HasCompactFaces (∅ : Set (E × ℝ)) where
  nonempty := ⟨0, by simp [polyhedron]⟩
  ne_zero _ h := h.elim
  meets_ball _ h := h.elim
  finite_meets _ _ := by simp
  isCompact_face _ h := h.elim

/-- Intersections of half-spaces are convex. -/
theorem convex_polyhedron (A : Set (E × ℝ)) : Convex ℝ (polyhedron A) := by
  have h : polyhedron A = ball 0 1 ∩ ⋂ q ∈ A, {x | inner ℝ q.1 x ≤ q.2} := by
    ext x
    simp [polyhedron]
  rw [h]
  exact (convex_ball 0 1).inter (convex_iInter₂ fun q _ =>
    convex_halfSpace_le (innerₗ E q.1).isLinear q.2)

/-- A face is compact exactly when the plane has no point at infinity in common with the polyhedron.
-/
theorem isCompact_face_iff [FiniteDimensional ℝ E] {q : E × ℝ}
    (hq : ∃ x ∈ polyhedron A, inner ℝ q.1 x = q.2) :
    IsCompact {x ∈ polyhedron A | inner ℝ q.1 x = q.2} ↔
      ∀ x, ‖x‖ = 1 → (∀ p ∈ A, inner ℝ p.1 x ≤ p.2) → inner ℝ q.1 x ≠ q.2 := by
  obtain ⟨y, hy, hyq⟩ := hq
  exact ⟨fun h x => Links.inner_ne_of_isCompact h hy hyq, Links.isCompact_face⟩

/-- The planes that meet the open unit ball are those with `|c| < ‖a‖`. -/
theorem IsPolyhedron.abs_lt_norm (h : IsPolyhedron A) {q : E × ℝ} (hq : q ∈ A) :
    |q.2| < ‖q.1‖ := by
  simpa using (Links.exists_norm_lt_inner_eq_iff (h.ne_zero q hq)).1 (h.meets_ball q hq)

end

/-- In the hyperboloid model the polyhedron is the set of points that are not on the positive side
of any of the hyperplanes. -/
theorem mem_polyhedron_iff {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    x ∈ polyhedron A ↔ ∀ q ∈ A, (√(1 - ‖x‖ ^ 2))⁻¹ • (Fin.snoc x 1 : Fin (n + 1) → ℝ) ∉
      (Hyperboloid.polarHyperplane (Fin.snoc q.1 q.2 : Fin (n + 1) → ℝ)).2 := by
  have hs : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hr : 0 < (√(1 - ‖x‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hs)
  have hL : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      Hyperboloid.lorentzInner (t • (Fin.snoc x 1 : Fin (n + 1) → ℝ)) (Fin.snoc y c) =
        t * (inner ℝ y x - c) := by
    intro t y c
    simp only [Hyperboloid.lorentzInner, Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last,
      smul_eq_mul, mul_one, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sub,
      Finset.mul_sum, mul_assoc]
  have hX : (√(1 - ‖x‖ ^ 2))⁻¹ • (Fin.snoc x 1 : Fin (n + 1) → ℝ) ∈
      Hyperboloid.upperHyperboloid n := by
    refine ⟨?_, by simpa using hr⟩
    have h2 : (√(1 - ‖x‖ ^ 2))⁻¹ • (Fin.snoc x 1 : Fin (n + 1) → ℝ) =
        Fin.snoc ((√(1 - ‖x‖ ^ 2))⁻¹ • x) (√(1 - ‖x‖ ^ 2))⁻¹ := by
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    nth_rewrite 2 [h2]
    rw [hL, real_inner_smul_left, real_inner_self_eq_norm_sq, ← mul_sub_one, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hs.le]
    field_simp
    ring
  refine ⟨fun h q hq h' => ?_, fun h => ⟨hx, fun q hq => not_lt.1 fun h' => h q hq ⟨hX, ?_⟩⟩⟩
  · have := h'.2
    rw [hL] at this
    nlinarith [h.2 q hq]
  · rw [hL]
    exact mul_pos hr (sub_pos.2 h')

/-- The hyperbolic line has no points at infinity. -/
theorem polyhedron_line : polyhedron (∅ : Set (ℝ × ℝ)) = Ioo (-1) 1 := by
  ext x
  simp [polyhedron, abs_lt]

/-- A half-space whose boundary only touches the sphere at infinity is not bounded by a plane of
hyperbolic space. -/
theorem not_isPolyhedron_tangent : ¬ IsPolyhedron {((1 : ℝ), (1 : ℝ))} := fun h => by
  obtain ⟨x, hx, h1⟩ := h.meets_ball _ rfl
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at h1
  rw [h1, norm_one] at hx
  exact lt_irrefl _ hx

/-- The equation `0 = 0` describes no plane. -/
theorem not_isPolyhedron_zero : ¬ IsPolyhedron {((0 : ℝ), (0 : ℝ))} := fun h =>
  h.ne_zero _ rfl rfl

/-- Two half-planes that face each other have no common point and define no polyhedron. -/
theorem not_isPolyhedron_disjoint :
    ¬ IsPolyhedron {((1 : ℝ), (-1 / 2 : ℝ)), ((-1 : ℝ), (-1 / 2 : ℝ))} := fun h => by
  obtain ⟨x, -, hx⟩ := h.nonempty
  have h1 := hx _ (Or.inl rfl)
  have h2 := hx _ (Or.inr rfl)
  simp only [RCLike.inner_apply, conj_trivial] at h1 h2
  linarith

/-- The strip between two lines is a polyhedron whose faces reach infinity. -/
theorem strip : IsPolyhedron (range fun s : Bool =>
      ((EuclideanSpace.single 0 (if s then 1 else -1) : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ))) ∧
    ¬ HasCompactFaces (range fun s : Bool =>
      ((EuclideanSpace.single 0 (if s then 1 else -1) : EuclideanSpace ℝ (Fin 2)),
        (1 / 2 : ℝ))) := by
  refine ⟨⟨⟨0, by simp, ?_⟩, ?_, ?_, fun r _ => (finite_range _).subset fun q h => h.1⟩,
    fun h => ?_⟩
  · rintro _ ⟨s, rfl⟩
    simp
  · rintro _ ⟨s, rfl⟩
    cases s <;> simp
  · rintro _ ⟨s, rfl⟩
    refine (Links.exists_norm_lt_inner_eq_iff ?_).2 ?_ <;> cases s <;> simp <;> norm_num
  · refine Links.inner_ne_of_isCompact (h.isCompact_face _ ⟨true, rfl⟩ ⟨0, ⟨by simp, ?_⟩, by simp⟩)
      (y := !₂[1 / 2, 0]) ⟨?_, ?_⟩ (by simp [EuclideanSpace.inner_single_left])
      (u := !₂[1 / 2, √3 / 2]) ?_ ?_ (by simp [EuclideanSpace.inner_single_left])
    · rintro _ ⟨s, rfl⟩
      simp
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' one_pos]
      norm_num
    · rintro _ ⟨s, rfl⟩
      cases s <;> norm_num [EuclideanSpace.inner_single_left]
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [div_pow]
      norm_num
    · rintro _ ⟨s, rfl⟩
      cases s <;> simp [EuclideanSpace.inner_single_left]

/-- A line of the hyperbolic plane is a polyhedron without proper faces, also when one of its
half-planes is bounded by a line that touches it at infinity only. -/
theorem hasCompactFaces_line : HasCompactFaces ({(!₂[0, 1], 0), (!₂[0, -1], 0), (!₂[1, 1], 1)} :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ)) where
  nonempty := ⟨0, by simp [polyhedron]⟩
  ne_zero := by
    rintro _ (rfl | rfl | rfl) h
    · simpa using congrArg (· 1) h
    · simpa using congrArg (· 1) h
    · simpa using congrArg (· 1) h
  meets_ball := by
    rintro _ (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · refine ⟨!₂[1 / 2, 1 / 2], ?_, ?_⟩
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' one_pos]
        norm_num
      · norm_num [PiLp.inner_apply, Fin.sum_univ_two]
  finite_meets _ _ := (toFinite _).subset fun _ h => h.1
  isCompact_face := by
    have h1 (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ polyhedron ({(!₂[0, 1], 0), (!₂[0, -1], 0),
        (!₂[1, 1], 1)} : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) : x 1 = 0 ∧ x 0 < 1 := by
      have h2 := hx.2 _ (.inl rfl)
      have h3 := hx.2 _ (.inr (.inl rfl))
      simp [PiLp.inner_apply, Fin.sum_univ_two] at h2 h3
      exact ⟨le_antisymm h2 h3, (le_abs_self _).trans_lt ((PiLp.norm_apply_le x 0).trans_lt hx.1)⟩
    rintro _ (rfl | rfl | rfl) ⟨x, hx, hne⟩
    · exact absurd (by simp [PiLp.inner_apply, Fin.sum_univ_two, (h1 x hx).1]) hne
    · exact absurd (by simp [PiLp.inner_apply, Fin.sum_univ_two, (h1 x hx).1]) hne
    · refine (finite_empty.subset fun y hy => ?_).isCompact
      exfalso
      have h2 := h1 y hy.1
      have h3 := hy.2
      simp [PiLp.inner_apply, Fin.sum_univ_two, h2.1] at h3
      linarith [h2.2]

/-- The half-planes tangent to a smaller disc meet in this disc, which is no polyhedron. -/
theorem disc : polyhedron {q : EuclideanSpace ℝ (Fin 2) × ℝ | ‖q.1‖ = 1 ∧ q.2 = 1 / 2} =
      closedBall 0 (1 / 2) ∧
    ¬ IsPolyhedron {q : EuclideanSpace ℝ (Fin 2) × ℝ | ‖q.1‖ = 1 ∧ q.2 = 1 / 2} := by
  constructor
  · ext x
    rw [mem_closedBall_zero_iff]
    refine ⟨fun h => ?_, fun h => ⟨by linarith, ?_⟩⟩
    · by_cases hx : x = 0
      · simp [hx]
      · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
        have := h.2 (‖x‖⁻¹ • x, 1 / 2)
          ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], rfl⟩
        rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hn, one_mul] at this
    · rintro ⟨a, c⟩ ⟨ha, hc⟩
      dsimp only at ha hc ⊢
      have := real_inner_le_norm a x
      rw [ha] at this
      linarith
  · intro h
    have := (Icc_infinite (zero_lt_one (α := ℝ))).to_subtype
    refine infinite_of_injective_forall_mem (f := fun t : Icc (0 : ℝ) 1 =>
      ((!₂[(t : ℝ), √(1 - (t : ℝ) ^ 2)] : EuclideanSpace ℝ (Fin 2)), (1 / 2 : ℝ))) ?_ ?_
      (h.finite_meets (1 / 2) (by norm_num))
    · intro t t' ht
      have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => q.1 0) ht
      exact Subtype.ext (by simpa using this)
    · intro t
      have hn : ‖(!₂[(t : ℝ), √(1 - (t : ℝ) ^ 2)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        have h1 : 0 ≤ 1 - (t : ℝ) ^ 2 := by nlinarith [t.2.1, t.2.2]
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.sq_sqrt h1]
      refine ⟨⟨hn, rfl⟩, (Links.exists_norm_le_inner_eq_iff fun h0 => ?_).2 ?_⟩
      · dsimp only at h0
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      · dsimp only
        rw [hn, mul_one, abs_of_pos (by norm_num)]

/-- A small cube about the centre is a polyhedron with compact faces. -/
theorem cube : HasCompactFaces (range fun p : Fin 3 × Bool =>
    ((EuclideanSpace.single p.1 (if p.2 then 1 else -1) : EuclideanSpace ℝ (Fin 3)),
      (1 / 2 : ℝ))) where
  nonempty := ⟨0, by simp, by
    rintro _ ⟨⟨i, s⟩, rfl⟩
    simp⟩
  ne_zero := by
    rintro _ ⟨⟨i, s⟩, rfl⟩
    cases s <;> simp
  meets_ball := by
    rintro _ ⟨⟨i, s⟩, rfl⟩
    refine (Links.exists_norm_lt_inner_eq_iff ?_).2 ?_ <;> cases s <;> simp <;> norm_num
  finite_meets _ _ := (finite_range _).subset fun _ h => h.1
  isCompact_face _ _ _ := Links.isCompact_face fun x hx h => by
    exfalso
    have h1 : ∀ i, x i ^ 2 ≤ 1 / 4 := fun i => by
      have h1 := h _ ⟨(i, true), rfl⟩
      have h2 := h _ ⟨(i, false), rfl⟩
      simp only [EuclideanSpace.inner_single_left, if_true, conj_trivial, Bool.false_eq_true,
        if_false] at h1 h2
      nlinarith
    have h2 : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := EuclideanSpace.real_norm_sq_eq x
    rw [hx, Fin.sum_univ_three] at h2
    linarith [h1 0, h1 1, h1 2]

/-- A polyhedron may have infinitely many half-spaces, as long as their planes tend to infinity. -/
theorem infinite_halfSpaces :
    HasCompactFaces (range fun n : ℕ => ((1 : ℝ), 1 - 1 / (n + 2 : ℝ))) := by
  have hpos : ∀ n : ℕ, 0 < 1 / (n + 2 : ℝ) ∧ 1 / (n + 2 : ℝ) ≤ 1 / 2 := fun n =>
    ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith [n.cast_nonneg (α := ℝ)])⟩
  refine ⟨⟨⟨0, by simp, ?_⟩, ?_, ?_, fun r hr => ?_⟩,
    fun q hq _ => Links.isCompact_face fun x hx h hn => ?_⟩
  · rintro _ ⟨n, rfl⟩
    have := hpos n
    simp only [inner_zero_right]
    linarith
  · rintro _ ⟨n, rfl⟩
    exact one_ne_zero
  · rintro _ ⟨n, rfl⟩
    have := hpos n
    refine (Links.exists_norm_lt_inner_eq_iff one_ne_zero).2 ?_
    rw [abs_of_nonneg (by linarith), norm_one]
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - r))
    refine ((finite_lt_nat N).image fun n : ℕ => ((1 : ℝ), 1 - 1 / (n + 2 : ℝ))).subset ?_
    rintro _ ⟨⟨n, rfl⟩, h⟩
    refine ⟨n, ?_, rfl⟩
    have h1 := (Links.exists_norm_le_inner_eq_iff (one_ne_zero (α := ℝ))).1 h
    have h2 := hpos n
    rw [abs_of_nonneg (by linarith), norm_one, mul_one] at h1
    have h3 : 1 - r ≤ 1 / (n + 2 : ℝ) := by linarith
    rw [le_one_div (by linarith) (by positivity)] at h3
    have : (n : ℝ) < N := by linarith
    exact_mod_cast this
  · obtain ⟨n, rfl⟩ := hq
    have h1 := h _ ⟨n, rfl⟩
    have h2 := hpos n
    simp only [RCLike.inner_apply, conj_trivial, mul_one] at hn h1
    rw [hn, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hx
    linarith

end Published3.KleinModel
