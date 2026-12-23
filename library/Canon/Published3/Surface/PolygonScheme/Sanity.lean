/-
Tests for polygons with their sides identified in pairs.
-/
import Canon.Published3.Surface.PolygonScheme
import Canon.Published3.Surface.ClosedSurfaceType
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Basic
import Canon.Lemmas.Surface.DiscType
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tests for polygons with their sides identified in pairs

* `isTypeOf_sphere`, `isTypeOf_orientable`, `isTypeOf_nonorientable`: the polygons of the
  classification give the sphere, the closed orientable surface of genus `g` and the closed
  nonorientable surface with `g` crosscaps.
* `word_orientable`: the word of the orientable surface is the long relator of its fundamental
  group.
* `even_length_word`: a polygon with its sides identified in pairs has an even number of sides, so
  that a triangle has no such identification.
-/

namespace Published3.PolygonSchemeSanity

open PolygonScheme Set

section General

variable {A : Type*} [DecidableEq A] (P : PolygonScheme A)

/-- A Hausdorff space is the surface of a polygon if the polygon has a continuous map onto it that
identifies the right points. -/
theorem nonempty_homeomorph {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : Metric.closedBall (0 : ℂ) 1 → X} (hf : Continuous f) (hs : Function.Surjective f)
    (h : ∀ x y, f x = f y ↔ Quot.mk P.Glued x = Quot.mk P.Glued y) :
    Nonempty (P.Surface ≃ₜ X) := by
  let e : P.Surface → X := Quot.lift f fun x y hxy => (h x y).mpr (Quot.sound hxy)
  have hc : Continuous e := continuous_quot_lift _ hf
  have hb : Function.Bijective e := by
    refine ⟨fun a b => ?_, fun z => ?_⟩
    · induction a using Quot.ind with | mk x => ?_
      induction b using Quot.ind with | mk y => ?_
      exact (h x y).mp
    · obtain ⟨x, rfl⟩ := hs z
      exact ⟨Quot.mk _ x, rfl⟩
  have : CompactSpace P.Surface := inferInstanceAs (CompactSpace (Quot P.Glued))
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hb)⟩

/-- The letter in a place of a word that is put together from blocks of equal length. -/
theorem getElem?_flatMap {α β : Type*} {f : α → List β} {m : ℕ} (hm : ∀ a, (f a).length = m)
    (l : List α) (i : ℕ) {j : ℕ} (hj : j < m) :
    (l.flatMap f)[m * i + j]? = l[i]?.bind fun a => (f a)[j]? := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => rw [mul_zero, zero_add, List.getElem?_append_left (by rw [hm]; exact hj)]; simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [hm]; nlinarith), hm,
        show m * (i + 1) + j - m = m * i + j by rw [mul_add, mul_one]; omega, ih]
      simp

/-- A polygon with its sides identified in pairs has an even number of sides. -/
theorem even_length_word : Even P.word.length := by
  rw [← List.length_map (f := Prod.fst), ← List.sum_toFinset_count_eq_length]
  refine Finset.even_sum _ fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  rw [P.count_letter x hx]
  exact even_two

end General

section Words

/-- The word of the closed orientable surface is the relator of its fundamental group. -/
theorem word_orientable (g : ℕ) : (orientable g).word = FlatConnection.surfaceWord g :=
  rfl

/-- The word of the sphere is trivial in the free group, as the sphere is simply connected. -/
theorem mk_word_sphere : FreeGroup.mk sphere.word = 1 :=
  mul_inv_cancel (FreeGroup.of ())

end Words

section Sphere

open OnePoint Filter Topology Bornology ComplexConjugate

/-- The map `z ↦ z + z⁻¹` of the closed unit disc onto the Riemann sphere. -/
noncomputable def fold (z : Metric.closedBall (0 : ℂ) 1) : OnePoint ℂ :=
  if (z : ℂ) = 0 then ∞ else (((z : ℂ) + (z : ℂ)⁻¹ : ℂ) : OnePoint ℂ)

theorem fold_eq_fold_iff (x y : Metric.closedBall (0 : ℂ) 1) :
    fold x = fold y ↔ x = y ∨ ‖(x : ℂ)‖ = 1 ∧ (y : ℂ) = conj (x : ℂ) := by
  have hx := mem_closedBall_zero_iff.mp x.2
  have hy := mem_closedBall_zero_iff.mp y.2
  unfold fold
  by_cases hx0 : (x : ℂ) = 0 <;> by_cases hy0 : (y : ℂ) = 0
  · simp [hx0, hy0, Subtype.ext_iff]
  · simp [hx0, Ne.symm hy0, hy0, Subtype.ext_iff]
  · refine iff_of_false (by simp [hx0, hy0]) fun h => ?_
    rcases h with h | ⟨-, h⟩
    · exact hx0 (h ▸ hy0)
    · exact hx0 (by simpa [hy0] using h.symm)
  rw [if_neg hx0, if_neg hy0, OnePoint.coe_eq_coe, Subtype.ext_iff]
  have key : (x : ℂ) + (x : ℂ)⁻¹ = y + (y : ℂ)⁻¹ ↔ ((x : ℂ) - y) * (x * y - 1) = 0 := by
    rw [← sub_eq_zero]
    have : (x : ℂ) + (x : ℂ)⁻¹ - (y + (y : ℂ)⁻¹) = ((x : ℂ) - y) * (x * y - 1) / (x * y) := by
      field_simp
      ring
    rw [this, div_eq_zero_iff, or_iff_left (mul_ne_zero hx0 hy0)]
  rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine or_congr_right ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
  · have h1 : ‖(x : ℂ)‖ * ‖(y : ℂ)‖ = 1 := by rw [← norm_mul, h, norm_one]
    have h2 : ‖(x : ℂ)‖ = 1 := by
      refine le_antisymm hx ?_
      nlinarith [norm_nonneg (x : ℂ), norm_nonneg (y : ℂ)]
    refine ⟨h2, ?_⟩
    rw [← Complex.inv_eq_conj h2]
    exact eq_inv_of_mul_eq_one_right h
  · rw [h', Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    norm_num

theorem continuous_fold : Continuous fold := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : (z : ℂ) = 0
  · have h0 : Tendsto (fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ)) (𝓝[≠] z) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h := (continuous_subtype_val.tendsto z).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
        rwa [hz] at h
      · filter_upwards [self_mem_nhdsWithin] with x hx h
        exact hx (Subtype.ext (h.trans hz.symm))
    have h1 : Tendsto (fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ) + (x : ℂ)⁻¹) (𝓝[≠] z)
        (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right _ (-1)
        (tendsto_norm_atTop_iff_cobounded.mpr ((tendsto_inv₀_nhdsNE_zero).comp h0)))
      have h2 := norm_sub_norm_le (x : ℂ)⁻¹ (-(x : ℂ))
      have h3 := mem_closedBall_zero_iff.mp x.2
      rw [norm_neg, sub_neg_eq_add, add_comm (x : ℂ)⁻¹] at h2
      dsimp only [Function.comp_apply]
      linarith
    rw [ContinuousAt, ← pure_sup_nhdsNE, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    have h4 : fold z = ∞ := if_pos hz
    rw [h4, nhds_infty_eq]
    refine Tendsto.mono_right ?_ le_sup_left
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine (tendsto_map.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (if_neg fun h => hx (Subtype.ext (h.trans hz.symm))).symm
  · have h1 : ContinuousAt (fun x : Metric.closedBall (0 : ℂ) 1 =>
        (((x : ℂ) + (x : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) z :=
      OnePoint.continuous_coe.continuousAt.comp
        (continuous_subtype_val.continuousAt.add (continuous_subtype_val.continuousAt.inv₀ hz))
    refine h1.congr ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually_ne hz] with x hx
    exact (if_neg hx).symm

theorem surjective_fold : Function.Surjective fold := by
  intro w
  induction w using OnePoint.rec with
  | infty => exact ⟨⟨0, by simp⟩, by simp [fold]⟩
  | coe w =>
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (w ^ 2 - 4)
    have h1 : (w + s) / 2 * ((w - s) / 2) = 1 := by linear_combination hs / 4
    have h2 : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∃ z', z * z' = 1 ∧ z + z' = w := by
      rcases le_total ‖(w + s) / 2‖ 1 with h | h
      · exact ⟨_, h, _, h1, by ring⟩
      · refine ⟨(w - s) / 2, ?_, (w + s) / 2, by rw [mul_comm, h1], by ring⟩
        have h3 := congrArg norm h1
        rw [norm_mul, norm_one] at h3
        nlinarith [norm_nonneg ((w - s) / 2)]
    obtain ⟨z, hz, z', hzz, hw⟩ := h2
    refine ⟨⟨z, mem_closedBall_zero_iff.mpr hz⟩, ?_⟩
    rw [fold, if_neg (left_ne_zero_of_mul_eq_one hzz), ← eq_inv_of_mul_eq_one_right hzz, hw]

/-- Two points of the polygon of the sphere are identified exactly if they are equal or conjugate
points of the boundary circle. -/
theorem sphere_mk_eq_iff (x y : Metric.closedBall (0 : ℂ) 1) :
    Quot.mk sphere.Glued x = Quot.mk sphere.Glued y ↔
      x = y ∨ ‖(x : ℂ)‖ = 1 ∧ (y : ℂ) = conj (x : ℂ) := by
  have h0 : ∀ t : unitInterval, (sphere.sidePoint (0 : Fin 2) t : ℂ) = Circle.exp (Real.pi * t) :=
    fun t => by
      simp only [sidePoint, sphere]
      congr 2
      simp
      ring
  have h1 : ∀ t : unitInterval, (sphere.sidePoint (1 : Fin 2) t : ℂ) =
      conj (Circle.exp (Real.pi * t) : ℂ) := fun t => by
    rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, ← mul_one (Circle.exp (-_)),
      ← Circle.exp_two_pi, ← Circle.exp_add]
    simp only [sidePoint, sphere]
    congr 2
    simp
    ring
  have h2 : ∀ {x y}, sphere.Glued x y → fold x = fold y := by
    rintro _ _ ⟨r, s, t, -, rfl, rfl⟩
    rw [fold_eq_fold_iff]
    have hn : ‖(sphere.sidePoint r t : ℂ)‖ = 1 := Circle.norm_coe _
    change Fin 2 at r s
    fin_cases r <;> fin_cases s
    · exact Or.inl rfl
    · exact Or.inr ⟨hn, (h1 t).trans (congrArg conj (h0 t).symm)⟩
    · exact Or.inr ⟨hn, (h0 t).trans ((Complex.conj_conj _).symm.trans (congrArg conj (h1 t).symm))⟩
    · exact Or.inl rfl
  refine ⟨fun h => ?_, ?_⟩
  · rw [← fold_eq_fold_iff]
    exact congrArg (Quot.lift fold fun x y => h2) h
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    have hx' : (x : ℂ) = Circle.exp (Complex.arg x) := by
      have h := Complex.norm_mul_exp_arg_mul_I (x : ℂ)
      rw [hx, Complex.ofReal_one, one_mul] at h
      rw [Circle.coe_exp, h]
    have hpi := Real.pi_pos
    rcases le_total 0 (Complex.arg x) with h | h
    · refine Quot.sound ⟨(0 : Fin 2), (1 : Fin 2), ⟨Complex.arg x / Real.pi, by positivity,
        (div_le_one hpi).mpr (Complex.arg_le_pi _)⟩, rfl, Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [h0, mul_div_cancel₀ _ hpi.ne', ← hx']
      · rw [h1, mul_div_cancel₀ _ hpi.ne', ← hx', hy]
    · refine Quot.sound ⟨(1 : Fin 2), (0 : Fin 2), ⟨-Complex.arg x / Real.pi, by
        have := neg_nonneg.mpr h
        positivity, (div_le_one hpi).mpr (by linarith [Complex.neg_pi_lt_arg x])⟩, rfl,
        Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [h1, mul_div_cancel₀ _ hpi.ne', Circle.exp_neg, Circle.coe_inv_eq_conj,
          Complex.conj_conj, ← hx']
      · rw [h0, mul_div_cancel₀ _ hpi.ne', Circle.exp_neg, Circle.coe_inv_eq_conj, ← hx', hy]

/-- The polygon of the sphere gives a sphere. -/
theorem isTypeOf_sphere : (ClosedSurfaceType.orientable 0).IsTypeOf sphere.Surface := by
  obtain ⟨e⟩ := nonempty_homeomorph sphere continuous_fold surjective_fold fun x y =>
    (fold_eq_fold_iff x y).trans (sphere_mk_eq_iff x y).symm
  obtain ⟨e'⟩ := Surface.FoldedSphere.nonempty_homeomorph_onePoint
  exact Surface.isOfType_of_homeomorph_standard (e.trans e')

end Sphere

section Orientable

open Canon.Skein (polygonCode polygonEdgeCode)

variable {g : ℕ}

/-- The polygon of the orientable surface of genus `g` has `4g` sides. -/
theorem length_word_orientable (g : ℕ) : (orientable g).word.length = 4 * g := by
  simp [orientable, List.length_flatMap, mul_comm]

/-- The sides `4i` and `4i + 2` of the polygon of the orientable surface have the letter `a_i`, the
sides `4i + 1` and `4i + 3` the letter `b_i`, and the second side of each pair is run backwards. -/
theorem get_word_orientable (r : Fin (orientable g).word.length) :
    ((orientable g).word.get r).1.1.val = r / 4 ∧ ((orientable g).word.get r).1.2.val = r % 2 ∧
      ((orientable g).word.get r).2 = decide ((r : ℕ) % 4 < 2) := by
  have hr : (r : ℕ) < 4 * g := r.2.trans_eq (length_word_orientable g)
  have h := getElem?_flatMap (f := fun i : Fin g =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]) (m := 4)
    (fun _ => rfl) (List.finRange g) (r / 4) (j := r % 4) (Nat.mod_lt _ four_pos)
  rw [Nat.div_add_mod, List.getElem?_eq_getElem (l := List.finRange g)
    (by rw [List.length_finRange]; omega), List.getElem_finRange, Option.bind_some] at h
  have h1 : (orientable g).word[(r : ℕ)]? = some ((orientable g).word.get r) :=
    List.getElem?_eq_getElem r.2
  have h2 := h1.symm.trans h
  have h3 : (r : ℕ) % 2 = r % 4 % 2 := by omega
  have h4 : (r : ℕ) % 4 < 4 := Nat.mod_lt _ four_pos
  rw [h3]
  generalize (r : ℕ) % 4 = j at h2 h4 ⊢
  interval_cases j <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h2 <;>
    rw [h2] <;> exact ⟨rfl, rfl, rfl⟩

/-- The point of the boundary circle in the proportion `u / 4g` of a turn. -/
noncomputable def rim (g : ℕ) (u : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp (2 * Real.pi * (u / (4 * g))), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩

theorem sidePoint_orientable (r : Fin (orientable g).word.length) (t : unitInterval) :
    (orientable g).sidePoint r t = rim g (r + if (r : ℕ) % 4 < 2 then (t : ℝ) else 1 - t) := by
  refine Subtype.ext ?_
  simp only [sidePoint, rim, get_word_orientable, length_word_orientable, decide_eq_true_eq]
  congr 2
  push_cast
  ring

theorem polygonCode_rim (hg : 0 < g) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 4 * g) :
    polygonCode g (rim g u) = .inr (if Int.fract u = 0 then none else
      some (⌊u⌋₊ / 4, ⌊u⌋₊ % 2 == 1, if ⌊u⌋₊ % 4 < 2 then Int.fract u else 1 - Int.fract u)) := by
  have hu := Surface.polygonParam_circleExp hg h0 h1
  rw [polygonCode, if_neg (by rw [rim, Circle.norm_coe]; exact lt_irrefl _)]
  simp only [polygonEdgeCode, rim, hu]

theorem rim_turn (hg : 0 < g) : rim g (4 * g) = rim g 0 := by
  have hg' : (4 * g : ℝ) ≠ 0 := by positivity
  refine Subtype.ext ?_
  simp [rim, div_self hg']

/-- The code of a point of a side: its letter and its time on the side, unless it is a corner. -/
theorem polygonCode_sidePoint (hg : 0 < g) (r : Fin (orientable g).word.length)
    (t : unitInterval) : polygonCode g ((orientable g).sidePoint r t) = .inr
      (if (t : ℝ) = 0 ∨ (t : ℝ) = 1 then none else some (r / 4, (r : ℕ) % 2 == 1, (t : ℝ))) := by
  have hr : (r : ℕ) + 1 ≤ 4 * g := r.2.trans_eq (length_word_orientable g)
  have hr' : ((r : ℕ) : ℝ) + 1 ≤ 4 * g := by exact_mod_cast hr
  have ht0 := t.2.1
  have ht1 := t.2.2
  rw [sidePoint_orientable]
  set a : ℝ := if (r : ℕ) % 4 < 2 then (t : ℝ) else 1 - t with ha
  have ha' : 0 ≤ a ∧ a ≤ 1 ∧ ((a = 0 ∨ a = 1) ↔ ((t : ℝ) = 0 ∨ (t : ℝ) = 1)) ∧
      (if (r : ℕ) % 4 < 2 then a else 1 - a) = t := by
    rw [ha]
    split_ifs
    · exact ⟨ht0, ht1, Iff.rfl, rfl⟩
    · refine ⟨by linarith, by linarith, ?_, by ring⟩
      rw [or_comm]
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  obtain ⟨h0, h1, h2, h3⟩ := ha'
  rcases h1.lt_or_eq with h1 | h1
  · have hf : Int.fract ((r : ℝ) + a) = a := by
      rw [Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨h0, h1⟩]
    have hfl : ⌊(r : ℝ) + a⌋₊ = r := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    rw [polygonCode_rim hg (by positivity) (by linarith), hf, hfl, h3]
    refine congrArg _ (if_congr ?_ rfl rfl)
    rw [← h2, or_iff_left h1.ne]
  · rw [if_pos (h2.mp (Or.inr h1)), h1]
    rcases hr'.lt_or_eq with h | h
    · rw [polygonCode_rim hg (by positivity) h, if_pos (by exact_mod_cast Int.fract_natCast _)]
    · rw [h, rim_turn hg, polygonCode_rim hg le_rfl (by positivity), if_pos Int.fract_zero]

/-- Every point of the boundary circle is reached. -/
theorem exists_rim (hg : 0 < g) {x : Metric.closedBall (0 : ℂ) 1} (hx : ‖(x : ℂ)‖ = 1) :
    ∃ u : ℝ, 0 ≤ u ∧ u < 4 * g ∧ x = rim g u := by
  have hg' : (0 : ℝ) < 4 * g := by positivity
  have hpi := Real.pi_pos
  refine ⟨4 * g * Int.fract (Complex.arg x / (2 * Real.pi)),
    mul_nonneg hg'.le (Int.fract_nonneg _), mul_lt_of_lt_one_right hg' (Int.fract_lt_one _),
    Subtype.ext ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I (x : ℂ)
  rw [hx, Complex.ofReal_one, one_mul, ← Circle.coe_exp] at h
  refine h.symm.trans (congrArg _ (Circle.exp_eq_exp.mpr ⟨⌊Complex.arg x / (2 * Real.pi)⌋, ?_⟩))
  rw [Int.fract, mul_div_cancel_left₀ _ hg'.ne']
  field_simp
  ring

/-- A point of the boundary circle as a point of a side. -/
theorem rim_eq_sidePoint {u : ℝ} (h0 : 0 ≤ u) (h1 : ⌊u⌋₊ < (orientable g).word.length) :
    ∃ t : unitInterval, rim g u = (orientable g).sidePoint ⟨⌊u⌋₊, h1⟩ t ∧
      (t : ℝ) = if ⌊u⌋₊ % 4 < 2 then Int.fract u else 1 - Int.fract u := by
  have h2 : u = ⌊u⌋₊ + Int.fract u := by
    rw [natCast_floor_eq_intCast_floor h0, Int.floor_add_fract]
  have h3 := Int.fract_nonneg u
  have h4 := (Int.fract_lt_one u).le
  refine ⟨⟨if ⌊u⌋₊ % 4 < 2 then Int.fract u else 1 - Int.fract u, ?_⟩, ?_, rfl⟩
  · split_ifs
    · exact ⟨h3, h4⟩
    · exact ⟨by linarith, by linarith⟩
  · rw [sidePoint_orientable]
    congr 1
    dsimp only
    split_ifs
    · exact h2
    · rw [sub_sub_cancel]
      exact h2

/-- The corners of the polygon of an orientable surface are all identified. -/
theorem mk_rim_natCast (n : ℕ) (hn : n ≤ 4 * g) :
    Quot.mk (orientable g).Glued (rim g n) = Quot.mk _ (rim g 0) := by
  have glue : ∀ i < g, ∀ j < 2, ∀ t : unitInterval,
      Quot.mk (orientable g).Glued (rim g ((4 * i + j : ℕ) + t)) =
        Quot.mk _ (rim g ((4 * i + j + 2 : ℕ) + (1 - t))) := fun i hi j hj t => by
    have h1 : 4 * i + j + 2 < (orientable g).word.length := by
      rw [length_word_orientable]
      omega
    refine Quot.sound ⟨⟨4 * i + j, by omega⟩, ⟨4 * i + j + 2, h1⟩, t, Prod.ext (Fin.ext ?_)
      (Fin.ext ?_), ?_, ?_⟩
    · rw [(get_word_orientable _).1, (get_word_orientable _).1]
      dsimp only
      omega
    · rw [(get_word_orientable _).2.1, (get_word_orientable _).2.1]
      dsimp only
      omega
    · rw [sidePoint_orientable, if_pos (by dsimp only; omega)]
    · rw [sidePoint_orientable, if_neg (by dsimp only; omega)]
  let V : ℕ → Quot (orientable g).Glued := fun n => Quot.mk _ (rim g n)
  have h0 : ∀ i < g, ∀ j < 2, V (4 * i + j) = V (4 * i + j + 3) := fun i hi j hj => by
    refine Eq.trans (congrArg (fun u => Quot.mk _ (rim g u)) ?_) ((glue i hi j hj 0).trans
      (congrArg (fun u => Quot.mk _ (rim g u)) ?_))
    · simp
    · simp only [Set.Icc.coe_zero]
      push_cast
      ring
  have h1 : ∀ i < g, ∀ j < 2, V (4 * i + j + 1) = V (4 * i + j + 2) := fun i hi j hj => by
    refine Eq.trans (congrArg (fun u => Quot.mk _ (rim g u)) ?_) ((glue i hi j hj 1).trans
      (congrArg (fun u => Quot.mk _ (rim g u)) ?_))
    · simp
    · simp
  have h2 : ∀ i < g, ∀ k ≤ 4, V (4 * i + k) = V (4 * i) := fun i hi k hk => by
    have e0 := h0 i hi 0 two_pos
    have e1 := h1 i hi 0 two_pos
    have e2 := h0 i hi 1 one_lt_two
    have e3 := h1 i hi 1 one_lt_two
    simp only [add_zero, add_assoc, Nat.reduceAdd] at e0 e1 e2 e3
    interval_cases k
    · rfl
    · rw [e1, e3, e0]
    · rw [e3, e0]
    · rw [e0]
    · rw [← e2, e1, e3, e0]
  have h3 : ∀ i ≤ g, V (4 * i) = V 0 := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun hi => (h2 i hi 4 le_rfl).trans (ih (Nat.le_of_succ_le hi))
  have h4 : V n = V 0 := by
    rcases Nat.lt_or_ge (n / 4) g with h | h
    · rw [← Nat.div_add_mod n 4, h2 _ h _ (Nat.mod_lt n four_pos).le, h3 _ h.le]
    · rw [show n = 4 * g by omega, h3 g le_rfl]
  simpa only [V, Nat.cast_zero] using h4

/-- Two points of the polygon are identified exactly if they are equal in the model of the closed
orientable surface as a quotient of the disc. -/
theorem orientable_mk_eq_iff (hg : 0 < g) (x y : Metric.closedBall (0 : ℂ) 1) :
    polygonCode g x = polygonCode g y ↔
      Quot.mk (orientable g).Glued x = Quot.mk (orientable g).Glued y := by
  have hl := length_word_orientable g
  constructor
  · intro h
    have hnorm : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 ∨ ‖(z : ℂ)‖ = 1 := fun z =>
      (mem_closedBall_zero_iff.mp z.2).lt_or_eq
    rcases hnorm x with hx | hx <;> rcases hnorm y with hy | hy
    · rw [polygonCode, polygonCode, if_pos hx, if_pos hy] at h
      rw [Subtype.ext (Sum.inl_injective h)]
    · rw [polygonCode, polygonCode, if_pos hx, if_neg (by rw [hy]; exact lt_irrefl _)] at h
      exact (Sum.inl_ne_inr h).elim
    · rw [polygonCode, polygonCode, if_pos hy, if_neg (by rw [hx]; exact lt_irrefl _)] at h
      exact (Sum.inr_ne_inl h).elim
    obtain ⟨u, hu0, hu1, rfl⟩ := exists_rim hg hx
    obtain ⟨v, hv0, hv1, rfl⟩ := exists_rim hg hy
    have hu2 : ⌊u⌋₊ < 4 * g := (Nat.floor_lt hu0).mpr (by exact_mod_cast hu1)
    have hv2 : ⌊v⌋₊ < 4 * g := (Nat.floor_lt hv0).mpr (by exact_mod_cast hv1)
    have hcorner : ∀ {u : ℝ}, 0 ≤ u → ⌊u⌋₊ < 4 * g → Int.fract u = 0 →
        Quot.mk (orientable g).Glued (rim g u) = Quot.mk _ (rim g 0) := fun {u} h0 h1 h => by
      have h2 : u = ⌊u⌋₊ := by
        rw [natCast_floor_eq_intCast_floor h0, ← add_zero (⌊u⌋ : ℝ), ← h, Int.floor_add_fract]
      rw [h2]
      exact mk_rim_natCast _ h1.le
    rw [polygonCode_rim hg hu0 hu1, polygonCode_rim hg hv0 hv1, Sum.inr_injective.eq_iff] at h
    by_cases h1 : Int.fract u = 0 <;> by_cases h2 : Int.fract v = 0
    · rw [hcorner hu0 hu2 h1, hcorner hv0 hv2 h2]
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    rw [if_neg h1, if_neg h2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h3, h4, h5⟩ := h
    have h6 : ⌊u⌋₊ % 2 = 1 ↔ ⌊v⌋₊ % 2 = 1 := by
      rw [← beq_iff_eq, h4, beq_iff_eq]
    obtain ⟨t, hx', ht⟩ := rim_eq_sidePoint hu0 (hu2.trans_eq hl.symm)
    obtain ⟨t', hy', ht'⟩ := rim_eq_sidePoint hv0 (hv2.trans_eq hl.symm)
    obtain rfl : t = t' := Subtype.ext (by rw [ht, ht', h5])
    rw [hx', hy']
    refine Quot.sound ⟨_, _, t, Prod.ext (Fin.ext ?_) (Fin.ext ?_), rfl, rfl⟩
    · rw [(get_word_orientable _).1, (get_word_orientable _).1]
      exact h3
    · rw [(get_word_orientable _).2.1, (get_word_orientable _).2.1]
      dsimp only
      omega
  · refine congrArg (Quot.lift (polygonCode g) ?_)
    rintro _ _ ⟨r, s, t, hrs, rfl, rfl⟩
    have h1 := congrArg (fun a => a.1.val) hrs
    have h2 := congrArg (fun a => a.2.val) hrs
    rw [(get_word_orientable r).1, (get_word_orientable s).1] at h1
    rw [(get_word_orientable r).2.1, (get_word_orientable s).2.1] at h2
    rw [polygonCode_sidePoint hg, polygonCode_sidePoint hg, h1, h2]

/-- The polygon of the closed orientable surface of genus `g ≥ 1` gives this surface. -/
theorem isTypeOf_orientable (hg : 0 < g) :
    (ClosedSurfaceType.orientable g).IsTypeOf (orientable g).Surface := by
  let q : Metric.closedBall (0 : ℂ) 1 → Canon.Skein.ClosedSurface g := Quotient.mk _
  have hc : Continuous q := continuous_quotient_mk'
  obtain ⟨e⟩ := nonempty_homeomorph (orientable g) hc Quotient.mk_surjective fun x y =>
    Quotient.eq.trans (orientable_mk_eq_iff hg x y)
  exact (StableMappingClass.Moduli.PolygonModel.isOfType_closedSurface g).of_homeomorph e.symm

end Orientable

section Nonorientable

/-- The polygon of the surface with `k` crosscaps has `2k` sides. -/
theorem length_word_nonorientable (k : ℕ) : (nonorientable k).word.length = 2 * k := by
  simp [nonorientable, List.length_flatMap, mul_comm]

/-- The sides `2i` and `2i + 1` of the polygon with `k` crosscaps have the letter `a_i`, and none is
run backwards. -/
theorem get_word_nonorientable {k : ℕ} (r : Fin (nonorientable k).word.length) :
    ((nonorientable k).word.get r).1.1 = r / 2 ∧ ((nonorientable k).word.get r).2 = true := by
  have hr : (r : ℕ) < 2 * k := r.2.trans_eq (length_word_nonorientable k)
  have h := getElem?_flatMap (f := fun i : Fin k => [(i, true), (i, true)]) (m := 2)
    (fun _ => rfl) (List.finRange k) (r / 2) (j := r % 2) (Nat.mod_lt _ two_pos)
  rw [Nat.div_add_mod, List.getElem?_eq_getElem (l := List.finRange k)
    (by rw [List.length_finRange]; omega), List.getElem_finRange, Option.bind_some] at h
  have h1 : (nonorientable k).word[(r : ℕ)]? = some ((nonorientable k).word.get r) :=
    List.getElem?_eq_getElem r.2
  have h2 := h1.symm.trans h
  rcases Nat.mod_two_eq_zero_or_one r with h0 | h0 <;> rw [h0] at h2 <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h2 <;>
    rw [h2] <;> exact ⟨rfl, rfl⟩

/-- The polygon of the nonorientable surface with `k` crosscaps gives this surface. -/
theorem isTypeOf_nonorientable (k : ℕ+) :
    (ClosedSurfaceType.nonorientable k).IsTypeOf (nonorientable k).Surface := by
  refine ⟨k.pos, Quot.mk _, isQuotientMap_quot_mk, fun z w => ?_⟩
  have hk : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.pos
  refine Iff.trans Quot.eq ?_
  have hp : ∀ (r : Fin (nonorientable k).word.length) (t : unitInterval),
      ((nonorientable k).sidePoint r t : ℂ) =
        Circle.exp (Real.pi * ((r : ℕ) + t) / (k : ℕ)) := fun r t => by
    simp only [sidePoint, get_word_nonorientable, length_word_nonorientable, if_true]
    congr 2
    push_cast
    field_simp
  constructor
  · refine fun h => ?_
    induction h with
    | rel x y h =>
      obtain ⟨r, s, t, hrs, rfl, rfl⟩ := h
      have h1 := congrArg Fin.val hrs
      rw [(get_word_nonorientable r).1, (get_word_nonorientable s).1] at h1
      have hr : (r : ℕ) / 2 < k := by
        have := r.2.trans_eq (length_word_nonorientable k)
        omega
      have h2 : ∀ r s : Fin (nonorientable k).word.length, (r : ℕ) / 2 < k → (s : ℕ) = r + 1 →
          (r : ℕ) % 2 = 0 → Surface.CrosscapRel k ((nonorientable k).sidePoint r t)
            ((nonorientable k).sidePoint s t) := fun r s hr hs h0 => by
        have h3 : ((r : ℕ) : ℝ) = 2 * ((r / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (r : ℕ) = 2 * (r / 2))
        refine ⟨⟨r / 2, hr⟩, t, t.2, ?_, ?_⟩
        · rw [hp, h3]
        · rw [hp, hs, Nat.cast_add_one, h3]
      rcases lt_trichotomy (r : ℕ) s with h | h | h
      · exact .rel _ _ (h2 r s hr (by omega) (by omega))
      · rw [Fin.ext h]
        exact .refl _
      · exact .symm _ _ (.rel _ _ (h2 s r (h1 ▸ hr) (by omega) (by omega)))
    | refl x => exact .refl x
    | symm x y _ h => exact h.symm
    | trans x y z _ _ h h' => exact h.trans _ _ _ h'
  · refine Relation.EqvGen.mono (fun x y h => ?_) z w
    obtain ⟨j, s, hs, hx, hy⟩ := h
    have h1 : 2 * (j : ℕ) + 1 < (nonorientable k).word.length := by
      rw [length_word_nonorientable]
      omega
    refine ⟨⟨2 * j, by omega⟩, ⟨2 * j + 1, h1⟩, ⟨s, hs⟩, Fin.ext ?_, Subtype.ext ?_,
      Subtype.ext ?_⟩
    · rw [(get_word_nonorientable _).1, (get_word_nonorientable _).1]
      dsimp only
      omega
    · rw [hp, hx]
      push_cast
      rfl
    · rw [hp, hy]
      push_cast
      rfl

end Nonorientable

end Published3.PolygonSchemeSanity
