import Canon.Topology.Knot.StringLink.Monoid.Core
import Canon.Topology.Knot.StringLink.Monoid.Core.Widening.CheckStackingClass
import Canon.Topology.Knot.StringLink.Monoid.Core.Widening.FurtherChecks2
import Canon.Clasper.TrivialStringLink
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for the string links over a marking

The pattern over two points of the plane, the ends and interiors of strands, a strand that is not
monotone in height, the stack of that strand on itself, a retracing path that is no strand, and the
trivial string link with its vertical strands.
-/

namespace SurfaceMarking

open Set unitInterval
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓢 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-! ### The pattern -/

/-- The pattern has no circle and one interval for each marked point. -/
theorem pattern_shape (x : SurfaceMarking 𝓢 S n) :
    Fintype.card x.pattern.circles = 0 ∧ Nat.card x.pattern.arcs = n :=
  ⟨Fintype.card_empty, Nat.card_fin n⟩

/-- The initial end of the `i`-th interval is below the `i`-th point and the final one above. -/
theorem pattern_ends (x : SurfaceMarking 𝓢 S n) (i : Fin n) :
    x.pattern.endpoint (i, false) = (x.point i, 0) ∧
      x.pattern.endpoint (i, true) = (x.point i, 1) :=
  ⟨rfl, rfl⟩

/-- Over the two points `0` and `1` of the plane the first interval starts at `(0, 0)` and the
second one ends at `(1, 1)`. -/
theorem pattern_ends_plane :
    ∃ x : SurfaceMarking 𝓘(ℝ, ℂ) ℂ 2, x.pattern.endpoint ((0 : Fin 2), false) = ((0 : ℂ), 0) ∧
      x.pattern.endpoint ((1 : Fin 2), true) = ((1 : ℂ), 1) := by
  obtain ⟨x, hx⟩ := (exists_point_eq_iff (𝓢 := 𝓘(ℝ, ℂ)) (S := ℂ)
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) ![(0 : ℂ), 1]).2
    ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp_all, fun i => by
      rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _⟩
  refine ⟨x, ?_, ?_⟩ <;> simp [pattern, hx]

/-! ### String links -/

namespace StringLink

variable {x : SurfaceMarking 𝓢 S n}

/-- The `i`-th strand runs from `(x i, 0)` to `(x i, 1)`. -/
theorem strand_ends (γ : StringLink x) (i : Fin n) :
    γ.toFun (.inr ⟨i, 0⟩) = (x.point i, 0) ∧ γ.toFun (.inr ⟨i, 1⟩) = (x.point i, 1) :=
  ⟨γ.toFun_boundaryPoint (i, false), γ.toFun_boundaryPoint (i, true)⟩

/-- Strands are embedded and pairwise disjoint. -/
theorem strands_disjoint (γ : StringLink x) {i j : Fin n} {s t : I}
    (h : γ.toFun (.inr ⟨i, s⟩) = γ.toFun (.inr ⟨j, t⟩)) : i = j ∧ s = t := by
  obtain ⟨T, T_injective, T_centre, -⟩ := γ.tame
  rw [← T_centre, ← T_centre] at h
  have hst := Sum.inr.inj (Prod.mk.inj (T_injective h)).1
  cases hst
  exact ⟨rfl, rfl⟩

/-- Away from its ends a strand stays in the interior of the cylinder. -/
theorem strand_interior (γ : StringLink x) (i : Fin n) {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    γ.toFun (.inr ⟨i, t⟩) ∈ (𝓢.prod (𝓡∂ 1)).interior (S × Icc (0 : ℝ) 1) := by
  refine γ.mem_interior _ ?_
  rintro ⟨⟨j, b⟩, e⟩
  cases b <;> cases Sum.inr.inj e
  exacts [h0 rfl, h1 rfl]

/-- Over no point there is just one string link. -/
theorem unique_of_no_points (x : SurfaceMarking 𝓢 S 0) (γ γ' : StringLink x) :
    γ.toFun = γ'.toFun := by
  ext1 p
  rcases p with ⟨⟨⟩, _⟩ | ⟨i, _⟩
  exact i.elim0

/-- Every strand of the trivial string link is run at unit speed over its marked point. -/
theorem trivial_strand (x : SurfaceMarking 𝓢 S n) (i : Fin n) (t : I) :
    (trivial x).toFun (.inr ⟨i, t⟩) = (x.point i, t) :=
  rfl

/-- The strands of the trivial string link are the vertical segments. -/
theorem range_trivial_strand (x : SurfaceMarking 𝓢 S n) (i : Fin n) :
    range (fun t => (trivial x).toFun (.inr ⟨i, t⟩)) = {x.point i} ×ˢ univ := by
  ext ⟨p, t⟩
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    exact ⟨rfl, mem_univ _⟩
  · rintro ⟨rfl : p = x.point i, -⟩
    exact ⟨t, rfl⟩

/-- The trivial string link meets each level exactly in the marked points. -/
theorem trivial_level (x : SurfaceMarking 𝓢 S n) (t : I) :
    {p | (p, t) ∈ range (trivial x).toFun} = range x.point := by
  ext p
  constructor
  · rintro ⟨⟨⟨⟩, _⟩ | ⟨i, s⟩, hs⟩
    exact ⟨i, (Prod.mk.inj hs).1⟩
  · rintro ⟨i, rfl⟩
    exact ⟨.inr ⟨i, t⟩, rfl⟩

/-- A smooth string link over the same points is trivial in the sense of
`Clasper.StringLink.IsTrivial` exactly when strand for strand it has the same image as
`trivial x`. -/
theorem isTrivial_iff_range_eq (x : SurfaceMarking 𝓢 S n) (γ : Clasper.StringLink 𝓢 x.point) :
    γ.IsTrivial ↔
      ∀ i, range (γ.arc i) = range fun t => (trivial x).toFun (.inr ⟨i, t⟩) :=
  forall_congr' fun i => by rw [range_trivial_strand]

end StringLink

/-! ### A strand whose height goes up, down and up again -/

/-- The plane marked at the origin, with the unit square about the origin. -/
noncomputable def originMarking : SurfaceMarking 𝓘(ℝ, ℂ) ℂ 1 where
  point _ := 0
  point_mem_interior _ := by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _
  exists_squares := by
    refine ⟨⟨fun p => ⟨(p.2.1 : ℝ) - 1 / 2, (p.2.2 : ℝ) - 1 / 2⟩, ?_⟩, ?_, fun i => ?_⟩
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_snd.fst).sub continuous_const |>.prodMk
          ((continuous_subtype_val.comp continuous_snd.snd).sub continuous_const))
    · rintro ⟨i, s, u⟩ ⟨j, s', u'⟩ h
      obtain ⟨hs, hu⟩ := Complex.ext_iff.1 h
      exact Prod.ext (Subsingleton.elim i j)
        (Prod.ext (Subtype.ext (sub_left_inj.1 hs)) (Subtype.ext (sub_left_inj.1 hu)))
    · apply Complex.ext <;> simp

/-- The sideways displacement `16 t (1 - t) (1 - 2 t)` of the wavy strand. -/
noncomputable def wave (t : I) : ℝ :=
  16 * (t : ℝ) * (1 - t) * (1 - 2 * t)

/-- The tilt `a / (1 + |a|)` of the levels over the first coordinate `a`. -/
noncomputable def tilt (a : ℝ) : ℝ :=
  a / (1 + |a|)

/-- The tilt is continuous. -/
theorem continuous_tilt : Continuous tilt :=
  continuous_id.div (continuous_const.add continuous_abs) fun a => by positivity

/-- The tilt is smaller than one in absolute value. -/
theorem abs_tilt_lt (a : ℝ) : |tilt a| < 1 := by
  have h : (0 : ℝ) < 1 + |a| := by positivity
  rw [tilt, abs_div, abs_of_pos h, div_lt_one h]
  linarith

/-- The height `t + g t (1 - t)` to which the tilt `g` of a point carries the height `t`. -/
noncomputable def tiltedHeight (a : ℝ) (t : I) : Icc (0 : ℝ) 1 :=
  ⟨(t : ℝ) + tilt a * t * (1 - t), by
    obtain ⟨hl, hr⟩ := abs_lt.1 (abs_tilt_lt a)
    constructor <;> nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)]⟩

/-- For each tilt the height is injective in `t`. -/
theorem tiltedHeight_injective (a : ℝ) : Function.Injective (tiltedHeight a) := by
  intro t t' h
  have h' : (t : ℝ) + tilt a * t * (1 - t) = t' + tilt a * t' * (1 - t') := congrArg Subtype.val h
  obtain ⟨hl, hr⟩ := abs_lt.1 (abs_tilt_lt a)
  have factor : ((t : ℝ) - t') * (1 + tilt a * (1 - t - t')) = 0 := by linear_combination h'
  rcases mul_eq_zero.1 factor with e | e
  · exact Subtype.ext (sub_eq_zero.1 e)
  · exfalso
    have small : |1 - (t : ℝ) - t'| ≤ 1 :=
      abs_le.2 ⟨by linarith [t.2.2, t'.2.2], by linarith [t.2.1, t'.2.1]⟩
    have one : |tilt a * (1 - t - t')| = 1 := by
      rw [show tilt a * (1 - t - t') = -1 by linarith]
      simp
    rw [abs_mul] at one
    nlinarith [abs_nonneg (tilt a), abs_tilt_lt a, abs_nonneg (1 - (t : ℝ) - t')]

/-- A thickened wavy strand: the square of side one about `(wave t, t)` in the level of height
`t`, lifted to the tilted heights. -/
noncomputable def wavyTube : C(I × I × I, ℂ × Icc (0 : ℝ) 1) where
  toFun p := (⟨(p.2.1 : ℝ) - 1 / 2 + wave p.1, (p.2.2 : ℝ) - 1 / 2⟩,
    tiltedHeight ((p.2.1 : ℝ) - 1 / 2 + wave p.1) p.1)
  continuous_toFun := by
    have a_continuous : Continuous fun p : I × I × I => (p.2.1 : ℝ) - 1 / 2 + wave p.1 := by
      unfold wave
      fun_prop
    refine (Complex.equivRealProdCLM.symm.continuous.comp (a_continuous.prodMk
      (by fun_prop : Continuous fun p : I × I × I => (p.2.2 : ℝ) - 1 / 2))).prodMk
      (Continuous.subtype_mk ?_ _)
    exact (continuous_subtype_val.comp continuous_fst).add
      (((continuous_tilt.comp a_continuous).mul (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))

/-- The thickened wavy strand is embedded. -/
theorem wavyTube_injective : Function.Injective wavyTube := by
  rintro ⟨t, s, u⟩ ⟨t', s', u'⟩ h
  obtain ⟨hz, hh⟩ := Prod.mk.inj h
  obtain ⟨hre, him⟩ := Complex.ext_iff.1 hz
  simp only at hre him hh
  rw [hre] at hh
  obtain rfl : t = t' := tiltedHeight_injective _ hh
  obtain rfl : s = s' := Subtype.ext (by linarith)
  obtain rfl : u = u' := Subtype.ext (sub_left_inj.1 him)
  rfl

/-- The wavy string knot in the thickened plane: one strand from `(0, 0)` to `(0, 1)` that moves
sideways and whose height is not monotone. -/
noncomputable def wavyKnot : StringLink originMarking where
  toFun := wavyTube.comp ⟨fun p => ((originMarking.arcCoord p).2, ⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩
  toFun_boundaryPoint := by
    rintro ⟨i, b⟩
    cases b
    · change wavyTube (0, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
        ((0 : ℂ), 0)
      exact Prod.ext (Complex.ext (by simp [wavyTube, wave]) (by simp [wavyTube]))
        (Subtype.ext (by simp [wavyTube, tiltedHeight]))
    · change wavyTube (1, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
        ((0 : ℂ), 1)
      exact Prod.ext (Complex.ext (by simp [wavyTube, wave]) (by simp [wavyTube]))
        (Subtype.ext (by simp [wavyTube, tiltedHeight]))
  mem_interior := by
    rintro (⟨⟨⟩, _⟩ | ⟨i, t⟩) notEnd
    rw [ModelWithCorners.interior_prod, ← ModelWithCorners.compl_boundary (M := Icc (0 : ℝ) 1),
      boundary_Icc, ModelWithCorners.interior_eq_univ]
    have t0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => notEnd ⟨(i, false), by
      rw [show t = 0 from Subtype.ext h.symm]; rfl⟩
    have t1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => notEnd ⟨(i, true), by
      rw [show t = 1 from Subtype.ext h]; rfl⟩
    refine ⟨mem_univ _, ?_⟩
    obtain ⟨hl, hr⟩ := abs_lt.1 (abs_tilt_lt ((1 / 2 : ℝ) - 1 / 2 + wave t))
    rintro (bottom | top)
    · have : (t : ℝ) + tilt ((1 / 2 : ℝ) - 1 / 2 + wave t) * t * (1 - t) = 0 :=
        congrArg Subtype.val bottom
      nlinarith [mul_pos t0 (sub_pos.2 t1)]
    · have : (t : ℝ) + tilt ((1 / 2 : ℝ) - 1 / 2 + wave t) * t * (1 - t) = 1 :=
        congrArg Subtype.val top
      nlinarith [mul_pos t0 (sub_pos.2 t1)]
  tame := by
    refine ⟨wavyTube.comp ⟨fun p => ((originMarking.arcCoord p.1).2, p.2), by fun_prop⟩, ?_,
      fun _ => rfl, fun e s u => ?_⟩
    · rintro ⟨p, a⟩ ⟨p', a'⟩ h
      obtain ⟨ht, ha⟩ := Prod.mk.inj (wavyTube_injective h)
      exact Prod.ext (originMarking.arcCoord_injective (Prod.ext (Subsingleton.elim _ _) ht)) ha
    · obtain ⟨i, b⟩ := e
      rw [ModelWithCorners.boundary_prod, boundary_Icc]
      refine Or.inl ⟨mem_univ _, ?_⟩
      cases b
      · exact Or.inl (Subtype.ext (by
          simp [wavyTube, tiltedHeight, arcCoord, LinkPattern.boundaryPoint]))
      · exact Or.inr (Subtype.ext (by
          simp [wavyTube, tiltedHeight, arcCoord, LinkPattern.boundaryPoint]))

/-- A string link need not climb: on the wavy knot the height at `9/20` exceeds that at
`11/20`. -/
theorem exists_strand_not_monotone :
    ∃ (γ : StringLink originMarking) (a b : I), a < b ∧
      ((γ.toFun (.inr ⟨(0 : Fin 1), b⟩)).2 : ℝ) < (γ.toFun (.inr ⟨(0 : Fin 1), a⟩)).2 := by
  refine ⟨wavyKnot, ⟨9 / 20, by norm_num, by norm_num⟩, ⟨11 / 20, by norm_num, by norm_num⟩,
    by rw [← Subtype.coe_lt_coe]; norm_num, ?_⟩
  simp only [wavyKnot, wavyTube, arcCoord, tiltedHeight, wave, tilt, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, Sum.elim_inr]
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-! ### Stacking, and a retracing path -/

/-- At the bottom and at the top the thickened wavy strand is the square of the marking. -/
theorem wavyTube_ends (s u : I) :
    wavyTube (0, s, u) = (⟨(s : ℝ) - 1 / 2, (u : ℝ) - 1 / 2⟩, 0) ∧
      wavyTube (1, s, u) = (⟨(s : ℝ) - 1 / 2, (u : ℝ) - 1 / 2⟩, 1) := by
  constructor <;>
    exact Prod.ext (Complex.ext (by simp [wavyTube, wave]) (by simp [wavyTube]))
      (Subtype.ext (by simp [wavyTube, tiltedHeight]))

/-- Strictly between the ends the tilted heights are strictly between `0` and `1`. -/
theorem tiltedHeight_mem_Ioo (a : ℝ) {t : I} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    (tiltedHeight a t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hl, hr⟩ := abs_lt.1 (abs_tilt_lt a)
  change (t : ℝ) + tilt a * t * (1 - t) ∈ Ioo (0 : ℝ) 1
  constructor <;> nlinarith [mul_pos h0 (sub_pos.2 h1)]

/-- Two string links compose by stacking: the lower half of the stack of the wavy knot on itself is
the wavy knot at half height and so is the upper half, and the two thickenings meet at height
`1/2`. -/
theorem exists_stack_wavy :
    ∃ γ : StringLink originMarking, ∀ t : I,
      γ.toFun (.inr ⟨(0 : Fin 1), t⟩) =
        if (t : ℝ) ≤ 1 / 2 then
          StringLinkStacking.lo (wavyKnot.toFun (.inr ⟨(0 : Fin 1), StringLinkStacking.dblLo t⟩))
        else
          StringLinkStacking.hi
            (wavyKnot.toFun (.inr ⟨(0 : Fin 1), StringLinkStacking.dblHi t⟩)) := by
  let W : C(I × I × I, ℂ × Icc (0 : ℝ) 1) :=
    ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then
        StringLinkStacking.lo (wavyTube (StringLinkStacking.dblLo p.1, p.2))
      else StringLinkStacking.hi (wavyTube (StringLinkStacking.dblHi p.1, p.2)), by
      have h_lo : Continuous (StringLinkStacking.lo (S := ℂ)) := by
        unfold StringLinkStacking.lo
        fun_prop
      have h_hi : Continuous (StringLinkStacking.hi (S := ℂ)) := by
        unfold StringLinkStacking.hi
        fun_prop
      have d_lo : Continuous StringLinkStacking.dblLo := by
        unfold StringLinkStacking.dblLo
        fun_prop
      have d_hi : Continuous StringLinkStacking.dblHi := by
        unfold StringLinkStacking.dblHi
        fun_prop
      have clo : Continuous fun p : I × I × I =>
          StringLinkStacking.lo (wavyTube (StringLinkStacking.dblLo p.1, p.2)) :=
        h_lo.comp (wavyTube.continuous.comp ((d_lo.comp continuous_fst).prodMk continuous_snd))
      have chi : Continuous fun p : I × I × I =>
          StringLinkStacking.hi (wavyTube (StringLinkStacking.dblHi p.1, p.2)) :=
        h_hi.comp (wavyTube.continuous.comp ((d_hi.comp continuous_fst).prodMk continuous_snd))
      refine Continuous.if_le clo chi (continuous_subtype_val.comp continuous_fst) continuous_const
        ?_
      rintro ⟨t, s, u⟩ (ht : (t : ℝ) = 1 / 2)
      have hl : StringLinkStacking.dblLo t = (1 : I) := Subtype.ext
        (by rw [StringLinkStacking.dblLo_val t ht.le, ht]; norm_num)
      have hh : StringLinkStacking.dblHi t = (0 : I) := Subtype.ext
        (by rw [StringLinkStacking.dblHi_val t ht.ge, ht]; norm_num)
      change StringLinkStacking.lo (wavyTube (StringLinkStacking.dblLo t, s, u)) =
        StringLinkStacking.hi (wavyTube (StringLinkStacking.dblHi t, s, u))
      rw [hl, hh, (wavyTube_ends s u).1, (wavyTube_ends s u).2]
      exact Prod.ext rfl (Subtype.ext (by simp [StringLinkStacking.lo, StringLinkStacking.hi]))⟩
  have W_upper : ∀ (t : I) (q : I × I), ¬ (t : ℝ) ≤ 1 / 2 → 1 / 2 < ((W (t, q)).2 : ℝ) := by
    intro t q ht
    have hd := StringLinkStacking.dblHi_val t (le_of_not_ge ht)
    have h0 : 0 < (StringLinkStacking.dblHi t : ℝ) := by linarith
    have pos : 0 < ((wavyTube (StringLinkStacking.dblHi t, q)).2 : ℝ) := by
      rcases lt_or_eq_of_le (StringLinkStacking.dblHi t).2.2 with h1 | h1
      · exact (tiltedHeight_mem_Ioo _ h0 h1).1
      · obtain ⟨s, u⟩ := q
        rw [show StringLinkStacking.dblHi t = (1 : I) from Subtype.ext h1, (wavyTube_ends s u).2]
        norm_num
    simp only [W, ContinuousMap.coe_mk, if_neg ht]
    change 1 / 2 < (1 + ((wavyTube (StringLinkStacking.dblHi t, q)).2 : ℝ)) / 2
    linarith
  have W_lower : ∀ (t : I) (q : I × I), (t : ℝ) ≤ 1 / 2 → ((W (t, q)).2 : ℝ) ≤ 1 / 2 := by
    intro t q ht
    simp only [W, ContinuousMap.coe_mk, if_pos ht]
    change ((wavyTube (StringLinkStacking.dblLo t, q)).2 : ℝ) / 2 ≤ 1 / 2
    linarith [(wavyTube (StringLinkStacking.dblLo t, q)).2.2.2]
  have W_injective : Function.Injective W := by
    rintro ⟨t, q⟩ ⟨t', q'⟩ h
    by_cases ht : (t : ℝ) ≤ 1 / 2 <;> by_cases ht' : (t' : ℝ) ≤ 1 / 2
    · simp only [W, ContinuousMap.coe_mk, if_pos ht, if_pos ht'] at h
      have h2 := congrArg (fun r => StringLinkStacking.dblLo r.2) h
      simp only [StringLinkStacking.dblLo_lo] at h2
      have h1 := congrArg Prod.fst h
      simp only [StringLinkStacking.lo] at h1
      obtain ⟨hd, hq⟩ := Prod.mk.inj (wavyTube_injective (Prod.ext h1 h2))
      have := congrArg Subtype.val hd
      rw [StringLinkStacking.dblLo_val t ht, StringLinkStacking.dblLo_val t' ht'] at this
      exact Prod.ext (Subtype.ext (by linarith)) hq
    · exact absurd (congrArg (fun r => (r.2 : ℝ)) h)
        ((W_lower t q ht).trans_lt (W_upper t' q' ht')).ne
    · exact absurd (congrArg (fun r => (r.2 : ℝ)) h)
        ((W_lower t' q' ht').trans_lt (W_upper t q ht)).ne'
    · simp only [W, ContinuousMap.coe_mk, if_neg ht, if_neg ht'] at h
      have h2 := congrArg (fun r => StringLinkStacking.dblHi r.2) h
      simp only [StringLinkStacking.dblHi_hi] at h2
      have h1 := congrArg Prod.fst h
      simp only [StringLinkStacking.hi] at h1
      obtain ⟨hd, hq⟩ := Prod.mk.inj (wavyTube_injective (Prod.ext h1 h2))
      have := congrArg Subtype.val hd
      rw [StringLinkStacking.dblHi_val t (le_of_not_ge ht),
        StringLinkStacking.dblHi_val t' (le_of_not_ge ht')] at this
      exact Prod.ext (Subtype.ext (by linarith)) hq
  have W0 : ∀ s u : I, W (0, s, u) = (⟨(s : ℝ) - 1 / 2, (u : ℝ) - 1 / 2⟩, 0) := by
    intro s u
    have hd : StringLinkStacking.dblLo (0 : I) = (0 : I) :=
      Subtype.ext (by rw [StringLinkStacking.dblLo_val _ (by norm_num)]; norm_num)
    simp only [W, ContinuousMap.coe_mk, if_pos (show ((0 : I) : ℝ) ≤ 1 / 2 by norm_num), hd,
      (wavyTube_ends s u).1]
    exact Prod.ext rfl (Subtype.ext (by simp [StringLinkStacking.lo]))
  have W1 : ∀ s u : I, W (1, s, u) = (⟨(s : ℝ) - 1 / 2, (u : ℝ) - 1 / 2⟩, 1) := by
    intro s u
    have hd : StringLinkStacking.dblHi (1 : I) = (1 : I) :=
      Subtype.ext (by rw [StringLinkStacking.dblHi_val _ (by norm_num)]; norm_num)
    simp only [W, ContinuousMap.coe_mk, if_neg (show ¬ ((1 : I) : ℝ) ≤ 1 / 2 by norm_num), hd,
      (wavyTube_ends s u).2]
    exact Prod.ext rfl (Subtype.ext (by simp [StringLinkStacking.hi]))
  let mid : I × I := (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
  refine ⟨{ toFun := W.comp ⟨fun p => ((originMarking.arcCoord p).2, mid), by fun_prop⟩
            toFun_boundaryPoint := ?_, mem_interior := ?_, tame := ?_ }, fun t => rfl⟩
  · rintro ⟨i, b⟩
    cases b
    · exact (W0 mid.1 mid.2).trans (Prod.ext (Complex.ext (by simp [mid, pattern, originMarking])
        (by simp [mid, pattern, originMarking])) rfl)
    · exact (W1 mid.1 mid.2).trans (Prod.ext (Complex.ext (by simp [mid, pattern, originMarking])
        (by simp [mid, pattern, originMarking])) rfl)
  · rintro (⟨⟨⟩, _⟩ | ⟨i, t⟩) notEnd
    rw [ModelWithCorners.interior_prod, ← ModelWithCorners.compl_boundary (M := Icc (0 : ℝ) 1),
      boundary_Icc, ModelWithCorners.interior_eq_univ]
    have ne0 : t ≠ 0 := fun h => notEnd ⟨(i, false), by rw [h]; rfl⟩
    have ne1 : t ≠ 1 := fun h => notEnd ⟨(i, true), by rw [h]; rfl⟩
    refine ⟨mem_univ _, ?_⟩
    have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => ne0 (Subtype.ext h.symm)
    have t1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ne1 (Subtype.ext h)
    have key : ((W (t, mid)).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · refine ⟨?_, (W_lower t mid ht).trans_lt (by norm_num)⟩
        have hd := StringLinkStacking.dblLo_val t ht
        simp only [W, ContinuousMap.coe_mk, if_pos ht]
        change 0 < ((wavyTube (StringLinkStacking.dblLo t, mid)).2 : ℝ) / 2
        rcases lt_or_eq_of_le (StringLinkStacking.dblLo t).2.2 with h1 | h1
        · exact div_pos (tiltedHeight_mem_Ioo _ (by linarith) h1).1 two_pos
        · rw [show StringLinkStacking.dblLo t = (1 : I) from Subtype.ext h1,
            (wavyTube_ends mid.1 mid.2).2]
          norm_num
      · refine ⟨lt_trans (by norm_num) (W_upper t mid ht), ?_⟩
        have hd := StringLinkStacking.dblHi_val t (le_of_not_ge ht)
        simp only [W, ContinuousMap.coe_mk, if_neg ht]
        change (1 + ((wavyTube (StringLinkStacking.dblHi t, mid)).2 : ℝ)) / 2 < 1
        have h2 := (tiltedHeight_mem_Ioo ((mid.1 : ℝ) - 1 / 2 + wave (StringLinkStacking.dblHi t))
          (t := StringLinkStacking.dblHi t) (by linarith) (by linarith)).2
        change (1 + (tiltedHeight _ _ : ℝ)) / 2 < 1
        linarith
    rintro (bottom | top)
    · exact key.1.ne' (congrArg Subtype.val bottom)
    · exact key.2.ne (congrArg Subtype.val top)
  · refine ⟨W.comp ⟨fun p => ((originMarking.arcCoord p.1).2, p.2), by fun_prop⟩, ?_,
      fun _ => rfl, fun e s u => ?_⟩
    · rintro ⟨p, a⟩ ⟨p', a'⟩ h
      obtain ⟨ht, ha⟩ := Prod.mk.inj (W_injective h)
      exact Prod.ext (originMarking.arcCoord_injective (Prod.ext (Subsingleton.elim _ _) ht)) ha
    · obtain ⟨i, b⟩ := e
      rw [ModelWithCorners.boundary_prod, boundary_Icc]
      refine Or.inl ⟨mem_univ _, ?_⟩
      cases b
      · exact Or.inl (congrArg Prod.snd (W0 s u))
      · exact Or.inr (congrArg Prod.snd (W1 s u))

/-- A path that runs up, back and up again along the vertical line is no string link, although it
has the ends of the pattern and stays inside between them. -/
theorem exists_not_stringLink :
    ∃ f : C(originMarking.pattern.Source, ℂ × Icc (0 : ℝ) 1),
      (∀ e, f (originMarking.pattern.boundaryPoint e) = originMarking.pattern.endpoint e) ∧
        (∀ p ∉ originMarking.pattern.sourceBoundary,
          f p ∈ (𝓘(ℝ, ℂ).prod (𝓡∂ 1)).interior (ℂ × Icc (0 : ℝ) 1)) ∧
        ¬ ∃ γ : StringLink originMarking, γ.toFun = f := by
  let h : I → Icc (0 : ℝ) 1 := fun t => ⟨(t : ℝ) + 8 / 3 * t * (1 - t) * (1 - 2 * t), by
    obtain ⟨a, b⟩ := t.2
    constructor <;> nlinarith [sq_nonneg ((t : ℝ) - 3 / 4), sq_nonneg ((t : ℝ) - 1 / 4),
      mul_nonneg a (sub_nonneg.2 b)]⟩
  have h_continuous : Continuous h := Continuous.subtype_mk (by fun_prop) _
  refine ⟨⟨fun p => ((0 : ℂ), h (originMarking.arcCoord p).2),
    continuous_const.prodMk (h_continuous.comp (continuous_snd.comp (map_continuous _)))⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨i, b⟩
    cases b
    · refine Prod.ext rfl (Subtype.ext ?_)
      change (0 : ℝ) + 8 / 3 * 0 * (1 - 0) * (1 - 2 * 0) = 0
      norm_num
    · refine Prod.ext rfl (Subtype.ext ?_)
      change (1 : ℝ) + 8 / 3 * 1 * (1 - 1) * (1 - 2 * 1) = 1
      norm_num
  · rintro (⟨⟨⟩, _⟩ | ⟨i, t⟩) notEnd
    rw [ModelWithCorners.interior_prod, ← ModelWithCorners.compl_boundary (M := Icc (0 : ℝ) 1),
      boundary_Icc, ModelWithCorners.interior_eq_univ]
    have ne0 : t ≠ 0 := fun e => notEnd ⟨(i, false), by rw [e]; rfl⟩
    have ne1 : t ≠ 1 := fun e => notEnd ⟨(i, true), by rw [e]; rfl⟩
    have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => ne0 (Subtype.ext e.symm)
    have t1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ne1 (Subtype.ext e)
    refine ⟨mem_univ _, ?_⟩
    rintro (bottom | top)
    · have e : (t : ℝ) + 8 / 3 * t * (1 - t) * (1 - 2 * t) = 0 := congrArg Subtype.val bottom
      nlinarith [mul_nonneg t0.le (sq_nonneg ((t : ℝ) - 3 / 4))]
    · have e : (t : ℝ) + 8 / 3 * t * (1 - t) * (1 - 2 * t) = 1 := congrArg Subtype.val top
      nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sq_nonneg ((t : ℝ) - 1 / 4))]
  · rintro ⟨γ, hγ⟩
    have eq : γ.toFun (.inr ⟨(0 : Fin 1), ⟨1 / 4, by norm_num, by norm_num⟩⟩) =
        γ.toFun (.inr ⟨(0 : Fin 1), ⟨3 / 4, by norm_num, by norm_num⟩⟩) := by
      rw [hγ]
      exact Prod.ext rfl (Subtype.ext (by simp [h, arcCoord]; norm_num))
    exact absurd (congrArg Subtype.val (StringLink.strands_disjoint γ eq).2) (by norm_num)

/-- A marking can carry more than one string link. -/
theorem exists_not_subsingleton_stringLink :
    ∃ x : SurfaceMarking 𝓘(ℝ, ℂ) ℂ 1, ¬ Subsingleton (StringLink x) := by
  refine ⟨originMarking, fun h => ?_⟩
  obtain ⟨γ, a, b, hab, hlt⟩ := exists_strand_not_monotone
  rw [Subsingleton.elim γ (StringLink.trivial originMarking)] at hlt
  exact absurd hlt (not_lt.2 hab.le)

end SurfaceMarking
