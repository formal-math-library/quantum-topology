/-
Tests for moving curves on a surface.
-/
import Canon.Diagram.Marked
import Canon.Lemmas.Links3.Knot.Limacon
import Canon.Lemmas.Links3.Knot.MovingCurvesMap
import Canon.Lemmas.Links3.Knot.MovingCurvesPlane
import Canon.Published3.Knot.MovingCurves
import Canon.Published3.PlaneCurve.Degeneration
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Tests for moving curves

Polynomial arcs in the plane pass through a cusp, a tangency and a triple point, each under the
expected conditions on their coefficients.  The singular moments do not depend on the charts of the
surface.  For closed curves in the plane they agree with those of a family of plane curves, and on
every surface the generic closed curves are the curves of the diagrams.
-/

namespace Published3.MovingCurvesSanity

open Polynomial
open scoped Manifold ContDiff

/-! ### Moving curves -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {ι : Type*}

/-- Property. The points of the curves move continuously. -/
theorem continuous_pos (c : MovingCurves J F ι) (x : c.Point) : Continuous fun t => c.pos t x :=
  (c.contMDiff' x.1).continuous.comp (continuous_id.prodMk continuous_const)

/-- Example. A segment that jumps from one line to another is not a moving curve. -/
theorem not_exists_jump : ¬ ∃ c : MovingCurves 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) Unit,
    c.domain () = Set.Icc 0 1 ∧ ∀ t s, c.toFun t () s = (s, if t < 1 / 2 then 0 else 1) := by
  rintro ⟨c, hd, hc⟩
  have h1 := (continuous_pos c ⟨(), 0, by simp [hd]⟩).snd
  simp only [MovingCurves.pos, hc] at h1
  have h2 : IsClosed {t : ℝ | (if t < 1 / 2 then (0 : ℝ) else 1) = 0} :=
    isClosed_eq h1 continuous_const
  have h3 : {t : ℝ | (if t < 1 / 2 then (0 : ℝ) else 1) = 0} = Set.Iio (1 / 2) := by
    ext t
    by_cases ht : t < 1 / 2 <;> simp
  rw [h3, ← isOpen_compl_iff, Set.compl_Iio] at h2
  have h4 := h2.interior_eq
  rw [interior_Ici] at h4
  exact lt_irrefl (1 / 2 : ℝ) (h4.symm ▸ Set.self_mem_Ici : (1 / 2 : ℝ) ∈ Set.Ioi (1 / 2))

/-- Property. At every time the points of a curve form a connected subset of the surface. -/
theorem isConnected_curve (c : MovingCurves J F ι) (t : ℝ) (i : ι) :
    IsConnected (Set.range fun s : c.domain i => c.pos t ⟨i, s⟩) := by
  have h1 : ConnectedSpace (c.domain i) := isConnected_iff_connectedSpace.1
    ⟨(c.nontrivial' i).nonempty, (c.ordConnected' i).isPreconnected⟩
  exact isConnected_range ((c.contMDiff' i).continuous.comp
    (continuous_const.prodMk continuous_subtype_val))

/-- Property. Curves in space are not curves on a surface. -/
theorem isEmpty_movingCurves_space :
    IsEmpty (MovingCurves (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Unit) := by
  refine ⟨fun c => ?_⟩
  have h := c.finrank_eq_two'
  simp at h

/-- Property. On a closed half-plane the curves do not reach the boundary line. -/
theorem pos_halfPlane (c : MovingCurves (𝓡∂ 2) (EuclideanHalfSpace 2) ι) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : c.Point) : 0 < (c.pos t x).1 0 := by
  have h := c.interior' t ht x.1 x.2 x.2.2
  rw [ModelWithCorners.isInteriorPoint_iff] at h
  have h1 := interior_mono (extChartAt_target_subset_range (I := 𝓡∂ 2) (c.toFun t x.1 x.2)) h
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
  exact h1

/-- Property. A tangency of two branches does not depend on their order. -/
theorem isTangencyAt_comm (c : MovingCurves J F ι) (t : ℝ) (x y : c.Point) :
    c.IsTangencyAt t x y ↔ c.IsTangencyAt t y x := by
  suffices h : ∀ x y, c.IsTangencyAt t x y → c.IsTangencyAt t y x from ⟨h x y, h y x⟩
  intro x y h
  obtain ⟨r, hr, h1⟩ := h.simple
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact h.tangent_ne_zero y (by rw [hr, zero_smul])
  have hx : c.partialDeriv 0 1 t x = r⁻¹ • c.partialDeriv 0 1 t y := by
    rw [hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  refine ⟨h.ne.symm, h.pos_eq.symm, ⟨r⁻¹, hx, ?_⟩, ?_, h.tangent_ne_zero,
    fun z w hzw h2 h3 => h.transversal z w hzw h2 (by rwa [Sym2.eq_swap (a := x)]),
    h.hasNoTriplePoint⟩
  · rw [LinearIndependent.pair_iff] at h1 ⊢
    intro a b hab
    have h2 := h1 (a * r) (-(b * (r⁻¹) ^ 2)) (by
      rw [← hab, hr]
      have : r⁻¹ ^ 2 * r ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr0, one_pow]
      linear_combination (norm := module) (-b * this) • c.partialDeriv 0 2 t x)
    simpa [hr0] using h2
  · have h1 := h.passes
    rw [LinearIndependent.pair_iff] at h1 ⊢
    intro a b hab
    have h2 := h1 (a * r) (-b) (by
      rw [← hab, hr]
      module)
    simpa [hr0] using h2

/-- Property. A triple point of three branches does not depend on their order. -/
theorem isTripleAt_rotate (c : MovingCurves J F ι) (t : ℝ) (x y z : c.Point) :
    (c.IsTripleAt t x y z ↔ c.IsTripleAt t y x z) ∧
      (c.IsTripleAt t x y z ↔ c.IsTripleAt t y z x) := by
  have h1 : ∀ x y z, c.IsTripleAt t x y z → c.IsTripleAt t y x z := fun x y z h => by
    have h2 : ({y, x, z} : Set c.Point) = {x, y, z} := Set.insert_comm _ _ _
    exact ⟨⟨h.ne.1.symm, h.ne.2.2, h.ne.2.1⟩, ⟨h.pos_eq.1.symm, h.pos_eq.1.trans h.pos_eq.2⟩,
      by rw [h2]; exact h.passes, h.tangent_ne_zero, h.transversal, by rw [h2]; exact h.unique⟩
  have h3 : ∀ x y z, c.IsTripleAt t x y z → c.IsTripleAt t y z x := fun x y z h => by
    have h2 : ({y, z, x} : Set c.Point) = {x, y, z} := by
      rw [Set.pair_comm z x, Set.insert_comm]
    exact ⟨⟨h.ne.2.1, h.ne.2.2.symm, h.ne.1.symm⟩, ⟨h.pos_eq.2, (h.pos_eq.1.trans h.pos_eq.2).symm⟩,
      by rw [h2]; exact h.passes, h.tangent_ne_zero, h.transversal, by rw [h2]; exact h.unique⟩
  exact ⟨⟨h1 x y z, h1 y x z⟩, h3 x y z, fun h => h3 z x y (h3 y z x h)⟩

/-- Property. The singular moments do not depend on the charts of the surface.  More generally an
injective local diffeomorphism of surfaces carries them to singular moments of the same kind. -/
theorem singularMoments_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F']
    [ChartedSpace H' F'] [IsManifold J' ∞ F'] [T2Space F'] (h2 : Module.finrank ℝ E' = 2)
    (c : MovingCurves J F ι) {f : F → F'} (hf : IsLocalDiffeomorph J J' ∞ f)
    (hinj : Function.Injective f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y z : c.Point) :
    ((c.map h2 hf).IsGenericAt t ↔ c.IsGenericAt t) ∧
      ((c.map h2 hf).IsCuspAt t x ↔ c.IsCuspAt t x) ∧
      ((c.map h2 hf).IsTangencyAt t x y ↔ c.IsTangencyAt t x y) ∧
      ((c.map h2 hf).IsTripleAt t x y z ↔ c.IsTripleAt t x y z) :=
  ⟨MovingCurves.isGenericAt_map_iff hinj ht, MovingCurves.isCuspAt_map_iff hinj ht x,
    MovingCurves.isTangencyAt_map_iff hinj ht x y, MovingCurves.isTripleAt_map_iff hinj ht x y z⟩

end General

/-! ### Polynomial arcs in the plane -/

theorem partialDeriv_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}
    (c : MovingCurves 𝓘(ℝ, V) V ι) (k l : ℕ) (t : ℝ) (x : c.Point) :
    c.partialDeriv k l t x =
      iteratedDeriv k (fun t' => iteratedDeriv l (c.toFun t' x.1) x.2) t := by
  simp only [MovingCurves.partialDeriv, extChartAt_model_space_eq_id]
  rfl

theorem linearIndependent_iff (u v : ℝ × ℝ) :
    LinearIndependent ℝ ![u, v] ↔ u.1 * v.2 - u.2 * v.1 ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h h0
    have h1 := h v.1 (-u.1) (Prod.ext (by simp; ring) (by simp; linarith))
    have h2 := h v.2 (-u.2) (Prod.ext (by simp; linarith) (by simp; ring))
    have h3 := h 1 0 (Prod.ext (by simpa using h1.2) (by simpa using h2.2))
    exact one_ne_zero h3.1
  · intro h r s hrs
    have h1 : r * u.1 + s * v.1 = 0 := congrArg Prod.fst hrs
    have h2 : r * u.2 + s * v.2 = 0 := congrArg Prod.snd hrs
    constructor
    · have : r * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.2 * h1 - v.1 * h2
      exact (mul_eq_zero.1 this).resolve_right h
    · have : s * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination u.1 * h2 - u.2 * h1
      exact (mul_eq_zero.1 this).resolve_right h

/-- Arcs in the plane given by polynomials on the interval `[-1, 1]`.  The point with parameter `s`
of the `i`-th arc is at the time `e` at `(p i s, q i s)` and moves vertically with the velocity
`r i s`. -/
noncomputable def arcs {ι : Type*} (p q r : ι → ℝ[X]) (e : ℝ) :
    MovingCurves 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ι where
  finrank_eq_two' := by simp
  toFun t i s := ((p i).eval s, (q i).eval s + (t - e) * (r i).eval s)
  domain _ := Set.Icc (-1) 1
  ordConnected' _ := Set.ordConnected_Icc
  nontrivial' _ := ⟨0, by simp, 1, by simp, zero_ne_one⟩
  contMDiff' i := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    have h : ∀ P : ℝ[X], ContDiff ℝ ∞ fun x : ℝ × ℝ => P.eval x.2 := fun P =>
      (P.contDiff_aeval (𝕜 := ℝ) ∞).comp contDiff_snd
    exact (h _).prodMk ((h _).add ((contDiff_fst.sub contDiff_const).mul (h _)))
  interior' _ _ _ _ _ := BoundarylessManifold.isInteriorPoint

section Arcs

variable {ι : Type*} {p q r : ι → ℝ[X]} {e : ℝ}

theorem iteratedDeriv_eval (P Q : ℝ[X]) (l : ℕ) :
    iteratedDeriv l (fun s => (P.eval s, Q.eval s)) =
      fun s => ((derivative^[l] P).eval s, (derivative^[l] Q).eval s) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [(((derivative^[l] P).hasDerivAt s).prodMk ((derivative^[l] Q).hasDerivAt s)).deriv,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem partialDeriv_zero (l : ℕ) (t : ℝ) (x : (arcs p q r e).Point) :
    (arcs p q r e).partialDeriv 0 l t x = ((derivative^[l] (p x.1)).eval x.2.1,
      (derivative^[l] (q x.1)).eval x.2.1 + (t - e) * (derivative^[l] (r x.1)).eval x.2.1) := by
  rw [partialDeriv_eq, iteratedDeriv_zero]
  have h : (arcs p q r e).toFun t x.1 =
      fun s => ((p x.1).eval s, (q x.1 + C (t - e) * r x.1).eval s) :=
    funext fun s => by simp [arcs]
  rw [h, iteratedDeriv_eval]
  simp [-map_sub]

theorem partialDeriv_one (l : ℕ) (t : ℝ) (x : (arcs p q r e).Point) :
    (arcs p q r e).partialDeriv 1 l t x = (0, (derivative^[l] (r x.1)).eval x.2.1) := by
  rw [partialDeriv_eq, iteratedDeriv_one]
  have h : (fun t' => iteratedDeriv l ((arcs p q r e).toFun t' x.1) x.2) =
      fun t' => ((derivative^[l] (p x.1)).eval x.2.1,
      (derivative^[l] (q x.1)).eval x.2.1 + (t' - e) * (derivative^[l] (r x.1)).eval x.2.1) :=
    funext fun t' => by
      have := partialDeriv_zero l t' x
      rwa [partialDeriv_eq, iteratedDeriv_zero] at this
  rw [h]
  have h1 : HasDerivAt (fun t' : ℝ => (derivative^[l] (q x.1)).eval x.2.1 +
      (t' - e) * (derivative^[l] (r x.1)).eval x.2.1) (1 * (derivative^[l] (r x.1)).eval x.2.1) t :=
    (((hasDerivAt_id t).sub_const e).mul_const _).const_add _
  rw [((hasDerivAt_const t _).prodMk h1).deriv, one_mul]

end Arcs

/-- Example. The arc `(s ^ 2 + 3 * s, s ^ 3)` is immersed: it has no cusp, however it moves. -/
theorem not_isCuspAt_bend (r : ℝ[X]) (x : (arcs (fun _ : Unit => X ^ 2 + C 3 * X) (fun _ => X ^ 3)
    (fun _ => r) 0).Point) : ¬ (arcs (fun _ => X ^ 2 + C 3 * X) (fun _ => X ^ 3)
      (fun _ => r) 0).IsCuspAt 0 x := by
  intro h
  have h1 := (partialDeriv_zero 1 0 x).symm.trans ((h.tangent_eq_zero_iff x).2 rfl)
  have h2 : 2 * (x.2 : ℝ) + 3 = 0 := by
    have := congrArg Prod.fst h1
    norm_num at this
    exact this
  have h3 : 3 * (x.2 : ℝ) ^ 2 = 0 := by
    have := congrArg Prod.snd h1
    norm_num at this
    simp [this]
  nlinarith

/-- The arc `(s ^ 2, b * s ^ 3 + s ^ 5)`, which at the time `e` is at rest except for the vertical
velocity `a * s + d` of the point with parameter `s`. -/
noncomputable def kink (a b d e : ℝ) : MovingCurves 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) Unit :=
  arcs (fun _ => X ^ 2) (fun _ => C b * X ^ 3 + X ^ 5) (fun _ => C a * X + C d) e

section Kink

variable {a b d e t : ℝ}

theorem kink_ext {x y : (kink a b d e).Point} (h : (x.2 : ℝ) = y.2) : x = y := by
  obtain ⟨⟨⟩, s⟩ := x
  obtain ⟨⟨⟩, u⟩ := y
  obtain rfl : s = u := Subtype.ext h
  rfl

theorem kink_pos_eq {x y : (kink a b d e).Point} (hxy : x ≠ y)
    (h : (kink a b d e).pos t x = (kink a b d e).pos t y) :
    (x.2 : ℝ) ≠ 0 ∧ (y.2 : ℝ) = -x.2 ∧ b * (x.2 : ℝ) ^ 2 + (x.2 : ℝ) ^ 4 + (t - e) * a = 0 := by
  have h1 : (x.2 : ℝ) ≠ y.2 := fun h0 => hxy (kink_ext h0)
  have h2 : (x.2 : ℝ) ^ 2 = (y.2 : ℝ) ^ 2 := by
    simpa [MovingCurves.pos, kink, arcs] using congrArg Prod.fst h
  have h3 : b * (x.2 : ℝ) ^ 3 + (x.2 : ℝ) ^ 5 + (t - e) * (a * x.2 + d) =
      b * (y.2 : ℝ) ^ 3 + (y.2 : ℝ) ^ 5 + (t - e) * (a * y.2 + d) := by
    simpa [MovingCurves.pos, kink, arcs] using congrArg Prod.snd h
  have h4 : (y.2 : ℝ) = -x.2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h5 | h5
    · exact absurd h5 h1
    · rw [h5, neg_neg]
  have h5 : (x.2 : ℝ) ≠ 0 := fun h0 => h1 (by rw [h4, h0, neg_zero])
  refine ⟨h5, h4, ?_⟩
  rw [h4] at h3
  apply mul_left_cancel₀ h5
  linear_combination h3 / 2

theorem kink_tangent (x : (kink a b d e).Point) : (kink a b d e).partialDeriv 0 1 t x =
    (2 * (x.2 : ℝ), 3 * b * (x.2 : ℝ) ^ 2 + 5 * (x.2 : ℝ) ^ 4 + (t - e) * a) := by
  refine (partialDeriv_zero 1 t x).trans (Prod.ext ?_ ?_)
  · norm_num
  · norm_num
    ring

theorem kink_transversal (hb : 0 ≤ b) (x y : (kink a b d e).Point) (hxy : x ≠ y)
    (h : (kink a b d e).pos t x = (kink a b d e).pos t y) : LinearIndependent ℝ
      ![(kink a b d e).partialDeriv 0 1 t x, (kink a b d e).partialDeriv 0 1 t y] := by
  obtain ⟨h1, h2, h3⟩ := kink_pos_eq hxy h
  rw [linearIndependent_iff, kink_tangent, kink_tangent, h2]
  have h4 : 0 < (x.2 : ℝ) ^ 2 := by positivity
  have h5 : 4 * (x.2 : ℝ) * (2 * (b + 2 * (x.2 : ℝ) ^ 2) * (x.2 : ℝ) ^ 2) ≠ 0 := by positivity
  intro h6
  apply h5
  linear_combination h6 - 4 * x.2 * h3

theorem kink_hasNoTriplePoint (t : ℝ) : (kink a b d e).HasNoTriplePoint t := by
  intro x y z hxy hyz
  by_contra h
  push Not at h
  have h1 := (kink_pos_eq h.1 hxy).2.1
  have h2 := (kink_pos_eq h.2.1 hyz).2.1
  exact h.2.2 (kink_ext (by rw [h2, h1, neg_neg]))

/-- Example. The arc passes through a cusp exactly when the curve has a semicubical cusp and the
tangent vector at the cusp is in motion. -/
theorem isCuspAt_kink_iff (hb : 0 ≤ b) (x : (kink a b d e).Point) :
    (kink a b d e).IsCuspAt t x ↔ t = e ∧ (x.2 : ℝ) = 0 ∧ a ≠ 0 ∧ b ≠ 0 := by
  have h1 : (x.2 : ℝ) = 0 → (kink a b d e).partialDeriv 0 2 t x = (2, 0) := by
    intro hx
    refine (partialDeriv_zero 2 t x).trans (Prod.ext ?_ ?_) <;> norm_num [hx]
  have h2 : (x.2 : ℝ) = 0 → (kink a b d e).partialDeriv 0 3 t x = (0, 6 * b) := by
    intro hx
    refine (partialDeriv_zero 3 t x).trans (Prod.ext ?_ ?_)
    · simp [hx]
    · simp [hx]
      ring
  have h3 : (kink a b d e).partialDeriv 1 1 t x = (0, a) := by
    refine (partialDeriv_one 1 t x).trans (Prod.ext ?_ ?_) <;> simp
  constructor
  · intro h
    have h4 := (h.tangent_eq_zero_iff x).2 rfl
    rw [kink_tangent] at h4
    have hx : (x.2 : ℝ) = 0 := by simpa using congrArg Prod.fst h4
    have h5 := h.unfolds
    have h6 := h.semicubical
    rw [h1 hx, h3, linearIndependent_iff] at h5
    rw [h1 hx, h2 hx, linearIndependent_iff] at h6
    have ha : a ≠ 0 := by simpa using h5
    have h7 : (t - e) * a = 0 := by simpa [hx] using congrArg Prod.snd h4
    exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_right ha), hx, ha, by simpa using h6⟩
  · rintro ⟨rfl, hx, ha, hb0⟩
    refine ⟨fun y => ?_, ?_, ?_, kink_transversal hb, kink_hasNoTriplePoint _⟩
    · rw [kink_tangent]
      constructor
      · intro h
        exact kink_ext (by rw [hx]; simpa using congrArg Prod.fst h)
      · rintro rfl
        simp [hx]
    · rw [h1 hx, h2 hx, linearIndependent_iff]
      simpa using hb0
    · rw [h1 hx, h3, linearIndependent_iff]
      simpa using ha

/-- Example. The arc is generic before and after the cusp. -/
theorem isGenericAt_kink_iff (hb : 0 ≤ b) : (kink a b d e).IsGenericAt t ↔ (t - e) * a ≠ 0 := by
  constructor
  · intro h h0
    refine h.tangent_ne_zero ⟨(), 0, by simp [kink, arcs]⟩ ?_
    rw [kink_tangent]
    simp [h0]
  · intro h
    refine ⟨fun x h0 => h ?_, kink_transversal hb, kink_hasNoTriplePoint t⟩
    rw [kink_tangent] at h0
    have hx : (x.2 : ℝ) = 0 := by simpa using congrArg Prod.fst h0
    simpa [hx] using congrArg Prod.snd h0

/-- Example. The birth of a kink is a motion in general position when it happens between the times
`0` and `1`. -/
theorem isInGeneralPosition_kink_iff (hb : 0 ≤ b) (he : e ∈ Set.Icc (0 : ℝ) 1) :
    (kink a b d e).IsInGeneralPosition ↔ a ≠ 0 ∧ b ≠ 0 ∧ e ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro h
    have h0 : (kink a b d e).partialDeriv 0 1 e ⟨(), 0, by simp [kink, arcs]⟩ = 0 := by
      rw [kink_tangent]
      simp
    rcases h e he with h1 | ⟨he', ⟨x, h1⟩ | ⟨x, y, h1⟩ | ⟨x, y, z, h1⟩⟩
    · exact absurd h0 (h1.tangent_ne_zero _)
    · have h2 := (isCuspAt_kink_iff hb x).1 h1
      exact ⟨h2.2.2.1, h2.2.2.2, he'⟩
    · exact absurd h0 (h1.tangent_ne_zero _)
    · exact absurd h0 (h1.tangent_ne_zero _)
  · rintro ⟨ha, hb0, he'⟩ t ht
    by_cases h : t = e
    · exact .inr ⟨h ▸ he', .inl ⟨⟨(), 0, by simp [kink, arcs]⟩,
        (isCuspAt_kink_iff hb _).2 ⟨h, rfl, ha, hb0⟩⟩⟩
    · exact .inl ((isGenericAt_kink_iff hb).2 (mul_ne_zero (sub_ne_zero.2 h) ha))

end Kink

/-- The arcs `(s, s ^ 2)` and `(ρ * s, b * s ^ 2 + s ^ 4)`, which touch at the origin at the time
`e` and move vertically with the velocities `d 0` and `d 1`. -/
noncomputable def touch (ρ b : ℝ) (d : Fin 2 → ℝ) (e : ℝ) :
    MovingCurves 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Fin 2) :=
  arcs ![X, C ρ * X] ![X ^ 2, C b * X ^ 2 + X ^ 4] (fun i => C (d i)) e

/-- The point of the `i`-th arc at the origin. -/
noncomputable def touchPoint (ρ b : ℝ) (d : Fin 2 → ℝ) (e : ℝ) (i : Fin 2) :
    (touch ρ b d e).Point :=
  ⟨i, 0, by simp [touch, arcs]⟩

section Touch

variable {ρ b e t : ℝ} {d : Fin 2 → ℝ}

theorem touch_tangent_zero {x : (touch ρ b d e).Point} (hx : x.1 = 0) :
    (touch ρ b d e).partialDeriv 0 1 t x = (1, 2 * (x.2 : ℝ)) := by
  refine (partialDeriv_zero 1 t x).trans (Prod.ext ?_ ?_) <;> norm_num [hx]

theorem touch_tangent_one {x : (touch ρ b d e).Point} (hx : x.1 = 1) :
    (touch ρ b d e).partialDeriv 0 1 t x = (ρ, 2 * b * (x.2 : ℝ) + 4 * (x.2 : ℝ) ^ 3) := by
  refine (partialDeriv_zero 1 t x).trans (Prod.ext ?_ ?_)
  · norm_num [hx]
  · norm_num [hx]
    ring

theorem touch_fst_ne (hρ : ρ ≠ 0) {x y : (touch ρ b d e).Point} (hxy : x ≠ y)
    (h : (touch ρ b d e).pos t x = (touch ρ b d e).pos t y) : x.1 ≠ y.1 := by
  obtain ⟨i, s, hs⟩ := x
  obtain ⟨j, u, hu⟩ := y
  rintro (rfl : i = j)
  have h1 := congrArg Prod.fst h
  refine hxy (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
  fin_cases i
  · simpa [MovingCurves.pos, touch, arcs] using h1
  · simpa [MovingCurves.pos, touch, arcs, hρ] using h1

theorem touch_pos_eq {x y : (touch ρ b d e).Point} (hx : x.1 = 0) (hy : y.1 = 1)
    (h : (touch ρ b d e).pos t x = (touch ρ b d e).pos t y) : (x.2 : ℝ) = ρ * y.2 ∧
      (b - ρ ^ 2) * (y.2 : ℝ) ^ 2 + (y.2 : ℝ) ^ 4 = (t - e) * (d 0 - d 1) := by
  have h1 : (x.2 : ℝ) = ρ * y.2 := by
    simpa [MovingCurves.pos, touch, arcs, hx, hy] using congrArg Prod.fst h
  have h2 : (x.2 : ℝ) ^ 2 + (t - e) * d 0 =
      b * (y.2 : ℝ) ^ 2 + (y.2 : ℝ) ^ 4 + (t - e) * d 1 := by
    simpa [MovingCurves.pos, touch, arcs, hx, hy] using congrArg Prod.snd h
  refine ⟨h1, ?_⟩
  rw [h1] at h2
  linear_combination -h2

theorem touch_transversal_iff {x y : (touch ρ b d e).Point} (hx : x.1 = 0) (hy : y.1 = 1)
    (h : (touch ρ b d e).pos t x = (touch ρ b d e).pos t y) : LinearIndependent ℝ
      ![(touch ρ b d e).partialDeriv 0 1 t x, (touch ρ b d e).partialDeriv 0 1 t y] ↔
      (y.2 : ℝ) * (b - ρ ^ 2 + 2 * (y.2 : ℝ) ^ 2) ≠ 0 := by
  rw [linearIndependent_iff, touch_tangent_zero hx, touch_tangent_one hy, (touch_pos_eq hx hy h).1]
  refine Iff.trans (Eq.congr_left ?_).not (mul_ne_zero_iff_left two_ne_zero)
  ring

theorem touch_tangent_ne_zero (hρ : ρ ≠ 0) (x : (touch ρ b d e).Point) :
    (touch ρ b d e).partialDeriv 0 1 t x ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  rcases (by omega : (x.1 : Fin 2) = 0 ∨ (x.1 : Fin 2) = 1) with hx | hx
  · rw [touch_tangent_zero hx] at h1
    exact one_ne_zero h1
  · rw [touch_tangent_one hx] at h1
    exact hρ h1

theorem touch_hasNoTriplePoint (hρ : ρ ≠ 0) (t : ℝ) : (touch ρ b d e).HasNoTriplePoint t := by
  intro x y z hxy hyz
  by_contra h
  push Not at h
  have h1 := touch_fst_ne hρ h.1 hxy
  have h2 := touch_fst_ne hρ h.2.1 hyz
  have h3 := touch_fst_ne hρ h.2.2 (hxy.trans hyz)
  change (x.1 : Fin 2) ≠ y.1 at h1
  omega

/-- Example. The two arcs pass through a tangency exactly when they have different velocities and
different curvatures at the point of contact. -/
theorem isTangencyAt_touch_iff (hρ : ρ ≠ 0) (hb : ρ ^ 2 ≤ b) :
    (touch ρ b d e).IsTangencyAt e (touchPoint ρ b d e 0) (touchPoint ρ b d e 1) ↔
      d 0 ≠ d 1 ∧ b ≠ ρ ^ 2 := by
  have h1 : (touch ρ b d e).partialDeriv 0 1 e (touchPoint ρ b d e 0) = (1, 0) :=
    (touch_tangent_zero rfl).trans (Prod.ext rfl (by simp [touchPoint]))
  have h2 : (touch ρ b d e).partialDeriv 0 1 e (touchPoint ρ b d e 1) = (ρ, 0) :=
    (touch_tangent_one rfl).trans (Prod.ext rfl (by simp [touchPoint]))
  have h3 : (touch ρ b d e).partialDeriv 0 2 e (touchPoint ρ b d e 0) = (0, 2) := by
    refine (partialDeriv_zero 2 e _).trans (Prod.ext ?_ ?_) <;> norm_num [touchPoint]
  have h4 : (touch ρ b d e).partialDeriv 0 2 e (touchPoint ρ b d e 1) = (0, 2 * b) := by
    have h0 : ((touchPoint ρ b d e 1).2 : ℝ) = 0 := rfl
    refine (partialDeriv_zero 2 e _).trans (Prod.ext ?_ ?_)
    · norm_num [touchPoint]
    · norm_num [touchPoint, h0]
      ring
  have h5 : ∀ i, (touch ρ b d e).partialDeriv 1 0 e (touchPoint ρ b d e i) = (0, d i) := by
    intro i
    refine (partialDeriv_one 0 e _).trans (Prod.ext ?_ ?_) <;> simp [touchPoint]
  constructor
  · intro h
    obtain ⟨r, h6, h7⟩ := h.simple
    have h8 := h.passes
    rw [h1, h2] at h6
    have hr : ρ = r := by simpa using congrArg Prod.fst h6
    rw [h1, h3, h4, linearIndependent_iff, ← hr] at h7
    rw [h1, h5, h5, linearIndependent_iff] at h8
    constructor
    · simpa [sub_eq_zero] using h8
    · rintro rfl
      apply h7
      simp
      ring
  · rintro ⟨hd, hb0⟩
    refine ⟨fun h => zero_ne_one (congrArg Sigma.fst h), ?_, ⟨ρ, ?_, ?_⟩, ?_,
      touch_tangent_ne_zero hρ, ?_, touch_hasNoTriplePoint hρ e⟩
    · simp [MovingCurves.pos, touch, touchPoint, arcs]
    · rw [h1, h2]
      simp
    · rw [h1, h3, h4, linearIndependent_iff]
      intro h0
      apply hb0
      have h6 : ρ ^ 2 * 2 - 2 * b = 0 := by simpa using h0
      linear_combination -h6 / 2
    · rw [h1, h5, h5, linearIndependent_iff]
      simpa [sub_eq_zero] using hd
    · have key : ∀ x y : (touch ρ b d e).Point, x.1 = 0 → y.1 = 1 →
          (touch ρ b d e).pos e x = (touch ρ b d e).pos e y →
          x = touchPoint ρ b d e 0 ∧ y = touchPoint ρ b d e 1 := by
        rintro ⟨i, s, hs⟩ ⟨j, u, hu⟩ (rfl : i = 0) (rfl : j = 1) h
        obtain ⟨h6, h7⟩ := touch_pos_eq rfl rfl h
        simp only [sub_self, zero_mul] at h6 h7
        have h8 : u = 0 := by
          by_contra h0
          have h9 : 0 ≤ b - ρ ^ 2 := sub_nonneg.2 hb
          have : 0 < (b - ρ ^ 2) * u ^ 2 + u ^ 4 := by positivity
          linarith
        subst h8
        obtain rfl : s = 0 := by simpa using h6
        exact ⟨rfl, rfl⟩
      intro z w hzw h h6
      exfalso
      apply h6
      have h7 := touch_fst_ne hρ hzw h
      rcases (by omega : (z.1 : Fin 2) = 0 ∧ (w.1 : Fin 2) = 1 ∨
        (z.1 : Fin 2) = 1 ∧ (w.1 : Fin 2) = 0) with h8 | h8
      · obtain ⟨rfl, rfl⟩ := key z w h8.1 h8.2 h
        rfl
      · obtain ⟨rfl, rfl⟩ := key w z h8.2 h8.1 h.symm
        exact Sym2.eq_swap

/-- Example. The arcs are generic before and after the tangency. -/
theorem isGenericAt_touch (hρ : ρ ≠ 0) (hb : ρ ^ 2 ≤ b) (h0 : (t - e) * (d 0 - d 1) ≠ 0) :
    (touch ρ b d e).IsGenericAt t := by
  have key : ∀ x y : (touch ρ b d e).Point, x.1 = 0 → y.1 = 1 →
      (touch ρ b d e).pos t x = (touch ρ b d e).pos t y → LinearIndependent ℝ
        ![(touch ρ b d e).partialDeriv 0 1 t x, (touch ρ b d e).partialDeriv 0 1 t y] := by
    intro x y hx hy h
    rw [touch_transversal_iff hx hy h]
    have h1 := (touch_pos_eq hx hy h).2
    have h2 : (y.2 : ℝ) ≠ 0 := by
      intro h2
      rw [h2] at h1
      exact h0 (by rw [← h1]; ring)
    have h3 : 0 ≤ b - ρ ^ 2 := sub_nonneg.2 hb
    exact mul_ne_zero h2 (by positivity)
  refine ⟨touch_tangent_ne_zero hρ, fun z w hzw h => ?_, touch_hasNoTriplePoint hρ t⟩
  have h7 := touch_fst_ne hρ hzw h
  rcases (by omega : (z.1 : Fin 2) = 0 ∧ (w.1 : Fin 2) = 1 ∨
    (z.1 : Fin 2) = 1 ∧ (w.1 : Fin 2) = 0) with h8 | h8
  · exact key z w h8.1 h8.2 h
  · exact LinearIndependent.pair_symm_iff.1 (key w z h8.2 h8.1 h.symm)

end Touch

/-- Example. The motion of the two arcs through the tangency is in general position. -/
theorem isInGeneralPosition_touch_iff {ρ b e : ℝ} {d : Fin 2 → ℝ} (hρ : ρ ≠ 0) (hb : ρ ^ 2 ≤ b)
    (he : e ∈ Set.Icc (0 : ℝ) 1) :
    (touch ρ b d e).IsInGeneralPosition ↔ d 0 ≠ d 1 ∧ b ≠ ρ ^ 2 ∧ e ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro h
    have h1 : touchPoint ρ b d e 0 ≠ touchPoint ρ b d e 1 := fun h =>
      zero_ne_one (congrArg Sigma.fst h)
    have h2 : (touch ρ b d e).pos e (touchPoint ρ b d e 0) =
        (touch ρ b d e).pos e (touchPoint ρ b d e 1) := by
      simp [MovingCurves.pos, touch, touchPoint, arcs]
    have h3 := (touch_transversal_iff (x := touchPoint ρ b d e 0) (y := touchPoint ρ b d e 1) rfl
      rfl h2).not.2 (by simp [touchPoint])
    rcases h e he with h4 | ⟨he', ⟨x, h4⟩ | ⟨x, y, h4⟩ | ⟨x, y, z, h4⟩⟩
    · exact absurd (h4.transversal _ _ h1 h2) h3
    · exact absurd (h4.transversal _ _ h1 h2) h3
    · have h5 : s(touchPoint ρ b d e 0, touchPoint ρ b d e 1) = s(x, y) := by
        by_contra h5
        exact h3 (h4.transversal _ _ h1 h2 h5)
      have h6 : (touch ρ b d e).IsTangencyAt e (touchPoint ρ b d e 0) (touchPoint ρ b d e 1) := by
        rcases Sym2.eq_iff.1 h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · rwa [h6, h7]
        · rwa [h6, h7, isTangencyAt_comm]
      have h7 := (isTangencyAt_touch_iff hρ hb).1 h6
      exact ⟨h7.1, h7.2, he'⟩
    · exact absurd (h4.transversal _ _ h1 h2) h3
  · rintro ⟨hd, hb0, he'⟩ t ht
    rcases eq_or_ne t e with rfl | h
    · exact .inr ⟨he', .inr (.inl ⟨_, _, (isTangencyAt_touch_iff hρ hb).2 ⟨hd, hb0⟩⟩)⟩
    · exact .inl (isGenericAt_touch hρ hb (mul_ne_zero (sub_ne_zero.2 h) (sub_ne_zero.2 hd)))

/-- Three segments with the slopes `0`, `1` and `-1`, which pass through the origin at the time `e`
and move vertically with the velocities `d 0`, `d 1` and `d 2`. -/
noncomputable def lines (d : Fin 3 → ℝ) (e : ℝ) : MovingCurves 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Fin 3) :=
  arcs (fun _ => X) (fun i => C (![0, 1, -1] i) * X) (fun i => C (d i)) e

/-- The point of the `i`-th segment with the first coordinate `s`. -/
noncomputable def linePoint (d : Fin 3 → ℝ) (e : ℝ) (i : Fin 3) (s : ℝ) (hs : s ∈ Set.Icc (-1) 1) :
    (lines d e).Point :=
  ⟨i, s, hs⟩

section Lines

variable {d : Fin 3 → ℝ} {e t : ℝ}

theorem lines_pos (x : (lines d e).Point) : (lines d e).pos t x =
    ((x.2 : ℝ), ![0, 1, -1] x.1 * (x.2 : ℝ) + (t - e) * d x.1) := by
  simp [MovingCurves.pos, lines, arcs]

theorem lines_tangent (x : (lines d e).Point) :
    (lines d e).partialDeriv 0 1 t x = (1, ![0, 1, -1] x.1) := by
  refine (partialDeriv_zero 1 t x).trans (Prod.ext ?_ ?_) <;> simp

theorem lines_velocity (x : (lines d e).Point) :
    (lines d e).partialDeriv 1 0 t x = (0, d x.1) := by
  refine (partialDeriv_one 0 t x).trans (Prod.ext ?_ ?_) <;> simp

theorem lines_fst_ne {x y : (lines d e).Point} (hxy : x ≠ y)
    (h : (lines d e).pos t x = (lines d e).pos t y) : x.1 ≠ y.1 := by
  obtain ⟨i, s, hs⟩ := x
  obtain ⟨j, u, hu⟩ := y
  rintro (rfl : i = j)
  rw [lines_pos, lines_pos] at h
  exact hxy (Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.fst h))))

theorem lines_transversal (x y : (lines d e).Point) (hxy : x ≠ y)
    (h : (lines d e).pos t x = (lines d e).pos t y) : LinearIndependent ℝ
      ![(lines d e).partialDeriv 0 1 t x, (lines d e).partialDeriv 0 1 t y] := by
  have h1 := lines_fst_ne hxy h
  rw [linearIndependent_iff, lines_tangent, lines_tangent]
  generalize x.1 = i at h1
  generalize y.1 = j at h1
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | norm_num

/-- Value. The three segments have no triple point exactly when they do not pass through one point
of the plane. -/
theorem hasNoTriplePoint_lines_iff (h : ∀ i, |(t - e) * d i| ≤ 1 / 2) :
    (lines d e).HasNoTriplePoint t ↔ (t - e) * (d 1 + d 2 - 2 * d 0) ≠ 0 := by
  constructor
  · intro h1 h2
    have h3 := abs_le.1 (h 0)
    have h4 := abs_le.1 (h 1)
    have hs : (t - e) * d 0 - (t - e) * d 1 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith, by linarith⟩
    rcases h1 (linePoint d e 0 _ hs) (linePoint d e 1 _ hs) (linePoint d e 2 _ hs)
      (by
        rw [lines_pos, lines_pos]
        refine Prod.ext rfl ?_
        simp [linePoint])
      (by
        rw [lines_pos, lines_pos]
        refine Prod.ext rfl ?_
        simp [linePoint]
        linear_combination -h2) with h5 | h5 | h5 <;>
    · have h6 := congrArg Sigma.fst h5
      simp [linePoint] at h6
  · intro h1 x y z hxy hyz
    by_contra hcon
    push Not at hcon
    have h2 := lines_fst_ne hcon.1 hxy
    have h3 := lines_fst_ne hcon.2.1 hyz
    have h4 := lines_fst_ne hcon.2.2 (hxy.trans hyz)
    rw [lines_pos, lines_pos, Prod.mk.injEq] at hxy hyz
    rw [← hyz.1, ← hxy.1] at hyz
    rw [← hxy.1] at hxy
    have h5 := hxy.2
    have h6 := hyz.2
    apply h1
    generalize x.1 = i at *
    generalize y.1 = j at *
    generalize z.1 = k at *
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact absurd rfl h4
      | (simp at h5 h6; linarith)

/-- The points of the segments at the origin. -/
noncomputable def linesOrigin (d : Fin 3 → ℝ) (e : ℝ) (i : Fin 3) : (lines d e).Point :=
  linePoint d e i 0 (by simp)

theorem linesOrigin_ne {i j : Fin 3} (h : i ≠ j) : linesOrigin d e i ≠ linesOrigin d e j :=
  fun h1 => h (congrArg Sigma.fst h1)

theorem lines_pos_linesOrigin (i : Fin 3) : (lines d e).pos e (linesOrigin d e i) = 0 := by
  rw [lines_pos]
  simp [linesOrigin, linePoint]

theorem lines_passes_iff : (∀ u : ℝ × ℝ,
    ∃ w ∈ ({linesOrigin d e 0, linesOrigin d e 1, linesOrigin d e 2} : Set (lines d e).Point),
      LinearIndependent ℝ
        ![(lines d e).partialDeriv 0 1 e w, (lines d e).partialDeriv 1 0 e w - u]) ↔
    d 1 + d 2 ≠ 2 * d 0 := by
  have h1 : ∀ (u : ℝ × ℝ) (i : Fin 3), LinearIndependent ℝ
      ![(lines d e).partialDeriv 0 1 e (linesOrigin d e i),
        (lines d e).partialDeriv 1 0 e (linesOrigin d e i) - u] ↔
      d i - u.2 + ![0, 1, -1] i * u.1 ≠ 0 := by
    intro u i
    rw [linearIndependent_iff, lines_tangent, lines_velocity]
    refine (Eq.congr_left ?_).not
    simp [linesOrigin, linePoint]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, h1]
  constructor
  · intro h h0
    have := h (d 0 - d 1, d 0)
    simp at this
    exact this (by linarith)
  · intro h u
    by_contra hcon
    push Not at hcon
    simp at hcon
    exact h (by linarith [hcon.1, hcon.2.1, hcon.2.2])

/-- Example. The three segments pass through a triple point exactly when they do not go on to meet
in one point. -/
theorem isTripleAt_lines_iff :
    (lines d e).IsTripleAt e (linesOrigin d e 0) (linesOrigin d e 1) (linesOrigin d e 2) ↔
      d 1 + d 2 ≠ 2 * d 0 := by
  constructor
  · exact fun h => lines_passes_iff.1 h.passes
  · intro h
    refine ⟨⟨linesOrigin_ne (by decide), linesOrigin_ne (by decide), linesOrigin_ne (by decide)⟩,
      ⟨by simp only [lines_pos_linesOrigin], by simp only [lines_pos_linesOrigin]⟩,
      lines_passes_iff.2 h, fun x h0 => ?_, lines_transversal, fun x y z hxy hyz hxz h1 h2 => ?_⟩
    · rw [lines_tangent] at h0
      exact one_ne_zero (congrArg Prod.fst h0)
    · have h3 := lines_fst_ne hxy h1
      have h4 := lines_fst_ne hyz h2
      have h5 := lines_fst_ne hxz (h1.trans h2)
      have key : ∀ x y : (lines d e).Point, x.1 ≠ y.1 →
          (lines d e).pos e x = (lines d e).pos e y → x = linesOrigin d e x.1 := by
        rintro ⟨i, s, hs⟩ ⟨j, u, hu⟩ hij h
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        rw [lines_pos, lines_pos, Prod.mk.injEq] at h
        have h6 := h.2
        rw [← h.1] at h6
        change i ≠ j at hij
        change s = 0
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at h6; linarith)
      rw [key x y h3 h1, key y z h4 h2, key z x h5.symm (h1.trans h2).symm]
      have h6 : ({x.1, y.1, z.1} : Set (Fin 3)) = {0, 1, 2} := by
        generalize x.1 = i at *
        generalize y.1 = j at *
        generalize z.1 = k at *
        ext l
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      simpa only [Set.image_insert_eq, Set.image_singleton] using
        congrArg (linesOrigin d e '' ·) h6

/-- Example. The motion of the three segments through the triple point is in general position. -/
theorem isInGeneralPosition_lines_iff (hd : ∀ i, |d i| ≤ 1 / 2) (he : e ∈ Set.Icc (0 : ℝ) 1) :
    (lines d e).IsInGeneralPosition ↔ d 1 + d 2 ≠ 2 * d 0 ∧ e ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro h
    have h1 : ¬ (lines d e).HasNoTriplePoint e := fun h1 => by
      have h0 : ∀ i j, (lines d e).pos e (linesOrigin d e i) =
          (lines d e).pos e (linesOrigin d e j) := fun i j => by simp only [lines_pos_linesOrigin]
      rcases h1 (linesOrigin d e 0) (linesOrigin d e 1) (linesOrigin d e 2) (h0 _ _) (h0 _ _)
        with h2 | h2 | h2
      exacts [linesOrigin_ne (by decide) h2, linesOrigin_ne (by decide) h2,
        linesOrigin_ne (by decide) h2]
    rcases h e he with h4 | ⟨he', ⟨x, h4⟩ | ⟨x, y, h4⟩ | ⟨x, y, z, h4⟩⟩
    · exact absurd h4.hasNoTriplePoint h1
    · exact absurd h4.hasNoTriplePoint h1
    · exact absurd h4.hasNoTriplePoint h1
    · have h5 := h4.unique (linesOrigin d e 0) (linesOrigin d e 1) (linesOrigin d e 2)
        (linesOrigin_ne (by decide)) (linesOrigin_ne (by decide)) (linesOrigin_ne (by decide))
        (by simp only [lines_pos_linesOrigin]) (by simp only [lines_pos_linesOrigin])
      have h6 := h4.passes
      rw [← h5] at h6
      exact ⟨lines_passes_iff.1 h6, he'⟩
  · rintro ⟨h, he'⟩ t ht
    rcases eq_or_ne t e with rfl | h1
    · exact .inr ⟨he', .inr (.inr ⟨_, _, _, isTripleAt_lines_iff.2 h⟩)⟩
    · refine .inl ⟨fun x h0 => ?_, lines_transversal, (hasNoTriplePoint_lines_iff fun i => ?_).2
        (mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h))⟩
      · rw [lines_tangent] at h0
        exact one_ne_zero (congrArg Prod.fst h0)
      · have h2 : |t - e| ≤ 1 := abs_le.2 ⟨by linarith [ht.1, he.2], by linarith [ht.2, he.1]⟩
        rw [abs_mul]
        nlinarith [abs_nonneg (t - e), abs_nonneg (d i), hd i]

end Lines

/-! ### Closed curves in the plane -/

/-- Property. For closed curves in the plane the singular moments and general position agree with
those of a family of plane curves. -/
theorem isInGeneralPosition_iff_planeHomotopy {n : ℕ}
    (c : MovingCurves (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (Fin n))
    (hd : ∀ i, c.domain i = Set.Ico 0 (2 * Real.pi))
    (hp : ∀ t i, Function.Periodic (c.toFun t i) (2 * Real.pi)) :
    (∀ t, ((∃ x, c.IsCuspAt t x) ↔ PlaneHomotopy.IsCuspAt c.toFun t) ∧
      ((∃ x y, c.IsTangencyAt t x y) ↔ PlaneHomotopy.IsTangencyAt c.toFun t) ∧
      ((∃ x y z, c.IsTripleAt t x y z) ↔ PlaneHomotopy.IsTripleAt c.toFun t)) ∧
      (c.IsInGeneralPosition ↔ PlaneHomotopy.IsInGeneralPosition c.toFun) :=
  MovingCurves.isInGeneralPosition_iff_planeHomotopy hd hp

/-- The limaçons with the polar equations `r = t + 1 / 2 + cos s`.  A small loop shrinks until the
time `1 / 2`, when the curve is a cardioid, and disappears. -/
noncomputable def limacons : MovingCurves (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (Fin 1) where
  finrank_eq_two' := by simp
  toFun t _ s := Limacon.limacon (t + 1 / 2) s
  domain _ := Set.Ico 0 (2 * Real.pi)
  ordConnected' _ := Set.ordConnected_Ico
  nontrivial' _ := ⟨0, by simp [Real.pi_pos], Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
    Real.pi_pos.ne⟩
  contMDiff' _ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact Limacon.contDiff_limacon.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  interior' _ _ _ _ _ := BoundarylessManifold.isInteriorPoint

/-- Example. The limaçons pass through the cusp of the cardioid. -/
theorem isCuspAt_limacons : ∃ x, limacons.IsCuspAt (1 / 2) x :=
  ((isInGeneralPosition_iff_planeHomotopy limacons (fun _ => rfl)
    fun t _ => Limacon.periodic_limacon _).1 (1 / 2)).1.2 ⟨⟨_, Filter.univ_mem, fun _ =>
      ⟨(Limacon.contDiff_limacon.comp
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffOn,
        fun _ _ => Limacon.periodic_limacon _⟩⟩, 0, Real.pi,
      Limacon.isCuspTime_limacon (g := fun t => t + 1 / 2) ((hasDerivAt_id _).add_const _)
        one_ne_zero (by norm_num)⟩

/-! ### Diagrams on surfaces -/

section Marked

open Diagram (SameParam)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- The tangent vector of a smooth curve, in the preferred chart at its point. -/
theorem mfderiv_one_eq_deriv {f : ℝ → F} (hf : ContMDiff 𝓘(ℝ, ℝ) J ∞ f) (s : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) J f s (1 : ℝ) : E) = deriv (fun u => extChartAt J (f s) (f u)) s := by
  rw [((hf s).mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    Set.range_id, fderivWithin_univ]
  rfl

theorem mfderiv_add_int_mul {f : ℝ → F} (hf : ContMDiff 𝓘(ℝ, ℝ) J ∞ f)
    (hp : Function.Periodic f (2 * Real.pi)) (s : ℝ) (k : ℤ) :
    (mfderiv 𝓘(ℝ, ℝ) J f (s + k * (2 * Real.pi)) (1 : ℝ) : E) = mfderiv 𝓘(ℝ, ℝ) J f s (1 : ℝ) := by
  have h : f (s + k * (2 * Real.pi)) = f s := hp.int_mul k s
  rw [mfderiv_one_eq_deriv hf, mfderiv_one_eq_deriv hf, h, ← deriv_comp_add_const]
  exact congrArg (deriv · s) (funext fun u => congrArg _ (hp.int_mul k u))

theorem contMDiff_toFun {ι : Type*} (c : MovingCurves J F ι) (t : ℝ) (i : ι) :
    ContMDiff 𝓘(ℝ, ℝ) J ∞ (c.toFun t i) :=
  (c.contMDiff' i).comp (contMDiff_const.prodMk contMDiff_id)

theorem partialDeriv_zero_one {ι : Type*} (c : MovingCurves J F ι) (t : ℝ) (x : c.Point) :
    c.partialDeriv 0 1 t x = mfderiv 𝓘(ℝ, ℝ) J (c.toFun t x.1) x.2 (1 : ℝ) := by
  rw [mfderiv_one_eq_deriv (contMDiff_toFun c t x.1)]
  simp only [MovingCurves.partialDeriv, iteratedDeriv_zero, iteratedDeriv_one]
  rfl

/-- Property. Closed curves are generic at a time exactly when they are the curves
of a marked diagram on the surface. -/
theorem isGenericAt_iff_exists_markedDiagram (c : MovingCurves J F (Fin n))
    (hd : ∀ i, c.domain i = Set.Ico 0 (2 * Real.pi)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i, Function.Periodic (c.toFun t i) (2 * Real.pi)) :
    c.IsGenericAt t ↔ ∃ D : Diagram.MarkedDiagram J F n, ∀ i s, D i s = c.toFun t i s := by
  have hred : ∀ i (s : ℝ), ∃ x : c.Point, x.1 = i ∧ (∃ k : ℤ, s - x.2 = k * (2 * Real.pi)) ∧
      c.pos t x = c.toFun t i s ∧
      c.partialDeriv 0 1 t x = (mfderiv 𝓘(ℝ, ℝ) J (c.toFun t i) s (1 : ℝ) : E) := by
    intro i s
    have h1 : toIcoMod Real.two_pi_pos 0 s ∈ c.domain i := by
      rw [hd]
      simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 s
    have h2 : toIcoMod Real.two_pi_pos 0 s +
        toIcoDiv Real.two_pi_pos 0 s * (2 * Real.pi) = s := by
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    refine ⟨⟨i, _, h1⟩, rfl, ⟨toIcoDiv Real.two_pi_pos 0 s, sub_eq_iff_eq_add'.2 h2.symm⟩, ?_, ?_⟩
    · exact ((hp i).int_mul _ _).symm.trans (congrArg _ h2)
    · rw [partialDeriv_zero_one, ← mfderiv_add_int_mul (contMDiff_toFun c t i) (hp i) _
        (toIcoDiv Real.two_pi_pos 0 s), h2]
  have hsame : ∀ {x y : c.Point}, Diagram.SameParam x.1 y.1 x.2 y.2 → x = y := by
    rintro ⟨i, s, hs⟩ ⟨j, u, hu⟩ ⟨hij, k, hk⟩
    obtain rfl : i = j := hij
    rw [hd] at hs hu
    have h1 := Real.two_pi_pos
    have h2 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      change s - u = _ at hk
      linarith [hs.2, hu.1]
    have h3 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by
      change s - u = _ at hk
      linarith [hs.1, hu.2]
    have h4 : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 h1.le
    have h5 : -1 < k := by exact_mod_cast lt_of_mul_lt_mul_right h3 h1.le
    obtain rfl : k = 0 := by omega
    obtain rfl : s = u := by simpa [sub_eq_zero] using hk
    rfl
  constructor
  · intro h
    have := c.isManifold
    have := c.t2Space
    refine ⟨{ toFun := c.toFun t
              finrank_eq_two' := c.finrank_eq_two'
              contMDiff' := contMDiff_toFun c t
              periodic' := hp
              interior' := fun i s => ?_
              mfderiv_ne_zero' := fun i s h0 => ?_
              transversal' := fun i j s u h1 h2 => ?_
              no_triple' := fun i j k s u v h1 h2 => ?_
              IsAhead := fun _ _ => False
              isAhead_periodic' := fun _ _ => Iff.rfl
              isAhead_crossing' := fun _ _ => False.elim }, fun _ _ => rfl⟩
    · obtain ⟨x, -, -, hx, -⟩ := hred i s
      exact hx ▸ c.interior' t ht x.1 x.2 x.2.2
    · obtain ⟨x, -, -, -, hx⟩ := hred i s
      refine h.tangent_ne_zero x (hx.trans ?_)
      rw [h0]
      rfl
    · obtain ⟨x, rfl, ⟨a, ha⟩, hx, hx'⟩ := hred i s
      obtain ⟨y, rfl, ⟨b, hb⟩, hy, hy'⟩ := hred j u
      rw [← hx', ← hy']
      refine h.transversal x y (fun hxy => h2 ?_) (hx.trans (h1.trans hy.symm))
      subst hxy
      refine ⟨rfl, a - b, ?_⟩
      push_cast
      linear_combination ha - hb
    · obtain ⟨x, rfl, ⟨a, ha⟩, hx, -⟩ := hred i s
      obtain ⟨y, rfl, ⟨b, hb⟩, hy, -⟩ := hred j u
      obtain ⟨z, rfl, ⟨d, hd'⟩, hz, -⟩ := hred k v
      rcases h.hasNoTriplePoint x y z (hx.trans (h1.trans hy.symm)) (hy.trans (h2.trans hz.symm))
        with rfl | rfl | rfl
      · refine .inl ⟨rfl, a - b, ?_⟩
        push_cast
        linear_combination ha - hb
      · refine .inr (.inl ⟨rfl, b - d, ?_⟩)
        push_cast
        linear_combination hb - hd'
      · refine .inr (.inr ⟨rfl, a - d, ?_⟩)
        push_cast
        linear_combination ha - hd'
  · rintro ⟨D, hD⟩
    have hD' : ∀ i, D i = c.toFun t i := fun i => funext (hD i)
    refine ⟨fun x h0 => ?_, fun x y hxy h => ?_, fun x y z hxy hyz => ?_⟩
    · rw [partialDeriv_zero_one, ← hD'] at h0
      exact D.mfderiv_ne_zero' x.1 x.2 (ContinuousLinearMap.ext_ring h0)
    · rw [partialDeriv_zero_one, partialDeriv_zero_one, ← hD', ← hD']
      exact D.transversal ((hD _ _).trans (h.trans (hD _ _).symm)) fun h1 => hxy (hsame h1)
    · exact (D.no_triple ((hD _ _).trans (hxy.trans (hD _ _).symm))
        ((hD _ _).trans (hyz.trans (hD _ _).symm))).imp hsame (Or.imp hsame hsame)

end Marked

/-! ### Tangencies of plane curves -/

/-- Property. When a single plane curve passes through a tangency, it has a tangency in the sense of
`Published3.PlaneCurve.IsTangency` at this moment. -/
theorem isTangency_of_isTangencyAt (c : MovingCurves 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) Unit) (t : ℝ)
    (x y : c.Point) (h : c.IsTangencyAt t x y) :
    PlaneCurve.IsTangency 𝓘(ℝ, ℝ) (c.toFun t ()) (x.2 : ℝ) (y.2 : ℝ) := by
  obtain ⟨⟨⟩, x⟩ := x
  obtain ⟨⟨⟩, y⟩ := y
  have hc : ContDiff ℝ ∞ (c.toFun t ()) :=
    ((c.contMDiff' ()).comp (contMDiff_const.prodMk contMDiff_id)).contDiff
  have hT : ∀ x : c.Point, c.partialDeriv 0 1 t x = deriv (c.toFun t ()) x.2 := fun x => by
    rw [partialDeriv_eq, iteratedDeriv_zero, iteratedDeriv_one]
  obtain ⟨r, hr, -⟩ := h.simple
  have hx := h.tangent_ne_zero ⟨(), x⟩
  have hy := h.tangent_ne_zero ⟨(), y⟩
  rw [hT] at hx hy
  rw [hT, hT] at hr
  have hd : ∀ a b : ℝ, HasDerivAt (c.toFun t () ∘ fun u : ℝ => a + b * u)
      (b • deriv (c.toFun t ()) a) 0 := fun a b => by
    have h1 : HasDerivAt (fun u : ℝ => a + b * u) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
    have h2 : HasDerivAt (c.toFun t ()) (deriv (c.toFun t ()) a) (a + b * 0) := by
      rw [mul_zero, add_zero]
      exact (hc.differentiable (by simp) a).hasDerivAt
    exact h2.scomp 0 h1
  have hs : ∀ a b : ℝ, ContDiff ℝ ∞ fun u : ℝ => a + b * u := fun a b =>
    contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨fun hxy => h.ne (congrArg (Sigma.mk ()) (Subtype.ext hxy)), fun u => x + r * u,
    fun u => y + 1 * u, by simp, by simp, (hs _ _).contMDiff _, (hs _ _).contMDiff _,
    (hc.comp (hs _ _)).contDiffAt, (hc.comp (hs _ _)).contDiffAt, ?_, ?_, fun m hm => ?_⟩
  · rw [(hd x r).deriv, ← hr]
    exact hy
  · rw [(hd y 1).deriv, one_smul]
    exact hy
  · interval_cases m
    · have h0 : c.toFun t () x = c.toFun t () y := h.pos_eq
      simpa using h0
    · rw [iteratedDeriv_one, iteratedDeriv_one, (hd x r).deriv, (hd y 1).deriv, one_smul]
      exact hr.symm

end Published3.MovingCurvesSanity
