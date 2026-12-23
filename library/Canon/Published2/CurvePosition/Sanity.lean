/-
Tests for curves in general position and in minimal position.
-/
import Canon.Published2.CurvePosition
import Canon.Lemmas.Links2.Surface.CurvePosition
import Canon.Lemmas.Links2.Surface.SmoothCrossing
import Canon.Lemmas.Links2.Surface.StraightCurves
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.IntersectionValues

/-!
# Tests for `Published2.CurvePosition`

* Crossing at a point: the local form of `Surface.CrossOnce`; straight curves of different slopes
  of the torus cross at each of their common points, touching circles of the plane do not cross.
* General position: straight curves of two slopes of the torus; two meridians and a longitude.
  Three straight curves through one point, touching circles and a repeated curve are not in
  general position.  Smooth curves in general position in the sense of Goldman are so here.
* Minimal position: straight curves of the torus meet in `|p s - q r|` points and are in minimal
  position; two circles of the plane with two common points are in general position and not in
  minimal position.
-/

namespace Published2.CurvePosition.Sanity

open Set Topology Surface
open scoped Manifold ContDiff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point is no simple closed curve. -/
theorem not_isSimpleClosedCurve_singleton (x : X) : ¬ IsSimpleClosedCurve ({x} : Set X) := by
  rintro ⟨γ, hγ, h⟩
  have h1 : γ 1 = γ (-1) := by
    have a : γ 1 ∈ range γ := mem_range_self _
    have b : γ (-1) ∈ range γ := mem_range_self _
    rw [h, mem_singleton_iff] at a b
    rw [a, b]
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) (hγ.injective h1)
  norm_num at h2

/-! ### Crossing at a point -/

/-- Link with `Surface.CrossOnce`: two curves cross once exactly when they have a single common
point and cross there. -/
theorem crossOnce_iff_crossAt_test {a b : Set X} :
    CrossOnce a b ↔ ∃ x, a ∩ b = {x} ∧ CrossAt a b x :=
  crossOnce_iff_crossAt

/-- A plane chart about a crossing takes the two branches to the two axes. -/
theorem crossAt_iff_exists_chart_test {a b : Set X} {x : X} :
    CrossAt a b x ↔ ∃ φ : ℝ × ℝ → X, IsOpenEmbedding φ ∧
      φ (0, 0) = x ∧ φ ⁻¹' a = {p | p.2 = 0} ∧ φ ⁻¹' b = {p | p.1 = 0} :=
  crossAt_iff_exists_chart

/-- Crossing is symmetric in the two curves. -/
theorem crossAt_comm {a b : Set X} {x : X} : CrossAt a b x ↔ CrossAt b a x :=
  ⟨.symm, .symm⟩

/-- Crossing is invariant under homeomorphisms. -/
theorem crossAt_image_iff (e : X ≃ₜ Y) {a b : Set X} {x : X} :
    CrossAt (e '' a) (e '' b) (e x) ↔ CrossAt a b x :=
  crossAt_image_homeomorph e

/-- Example: straight curves of slopes `(p, q)` and `(r, s)` on the torus, `p s ≠ q r`, cross at
each of their common points. -/
theorem crossAt_torus_slopes {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) {x : Circle × Circle}
    (hx : x ∈ (range fun z : Circle => (z ^ p, z ^ q)) ∩ range fun z : Circle => (z ^ r, z ^ s)) :
    CrossAt (range fun z : Circle => (z ^ p, z ^ q)) (range fun z : Circle => (z ^ r, z ^ s)) x :=
  LocalCrossing.exists_crossOnce_torus_slopes hpq hrs hd hx

/-- Example: the unit circles about `0` and `1` of the plane cross at their common points. -/
theorem crossAt_circles {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1 ∩ Metric.sphere 1 1) :
    CrossAt (Metric.sphere (0 : ℂ) 1) (Metric.sphere 1 1) z :=
  LocalCrossing.exists_crossOnce_circles hz

/-- A crossing is a common point of the two curves. -/
theorem crossAt_mem {a b : Set X} {x : X} (h : CrossAt a b x) : x ∈ a ∩ b :=
  h.1

/-- Non-example: two circles of the plane that touch from outside do not cross. -/
theorem not_crossAt_touching_circles :
    ¬ CrossAt (Metric.sphere (0 : ℂ) 1) (Metric.sphere (2 : ℂ) 1) 1 := by
  refine LocalCrossing.not_crossOnce_of_side (h := fun z => ‖z‖ - 1) (by fun_prop) (fun z => ?_)
    (fun z hz => ?_) ?_
  · rw [mem_sphere_zero_iff_norm, sub_eq_zero]
  · rw [mem_sphere_iff_norm] at hz
    have h2 : ‖(2 : ℂ)‖ ≤ ‖z‖ + ‖z - 2‖ := by
      rw [norm_sub_rev]
      simpa using norm_add_le z (2 - z)
    rw [hz, Complex.norm_ofNat] at h2
    linarith
  · refine (Metric.nhds_basis_ball.frequently_iff).2 fun ε hε => ?_
    set δ := min (ε / 2) (1 / 2) with hδ
    have h0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have h1 : δ ≤ 1 / 2 := min_le_right _ _
    have h2 : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨((1 - δ : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball_iff_norm]
      have : ((1 - δ : ℝ) : ℂ) - 1 = ((-δ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h0]
      exact h2
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith

/-- Non-example: no curve crosses itself. -/
theorem not_crossAt_self (a : Set X) (x : X) : ¬ CrossAt a a x := by
  rintro ⟨-, U, -, -, h⟩
  exact not_crossOnce_self _ h

/-! ### General position -/

/-- Example: straight curves of two different slopes on the torus. -/
theorem inGeneralPosition_torus_slopes {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) :
    InGeneralPosition ![range fun z : Circle => (z ^ p, z ^ q),
      range fun z : Circle => (z ^ r, z ^ s)] :=
  (CurvePosition.arePairwiseMinimal_torus_slopes hpq hrs hd).toInGeneralPosition

/-- Example: two parallel meridians and a longitude of the torus. -/
theorem inGeneralPosition_torus_meridians_longitude :
    InGeneralPosition ![{x : Circle × Circle | x.2 = 1}, {x | x.2 = -1}, {x | x.1 = 1}] := by
  have hne : (1 : Circle) ≠ -1 := fun h => by
    have h3 := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h3
  have h1 : ∀ x ∈ {x : Circle × Circle | x.2 = 1} ∩ {x | x.1 = 1},
      CrossAt {x : Circle × Circle | x.2 = 1} {x | x.1 = 1} x := fun x hx => by
    rw [← Torus.range_slopeMap_one_zero, ← Torus.range_slopeMap_zero_one] at *
    exact crossAt_torus_slopes isCoprime_one_left isCoprime_one_right (by norm_num) hx
  have him : (Homeomorph.mulLeft ((1 : Circle), (-1 : Circle))) '' {x | x.2 = 1} = {x | x.2 = -1} := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      refine ⟨(x.1, 1), rfl, Prod.ext (by simp) ?_⟩
      simpa using hx.symm
  have him' : (Homeomorph.mulLeft ((1 : Circle), (-1 : Circle))) '' {x | x.1 = 1} = {x | x.1 = 1} := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨(x.1, -x.2), hx, Prod.ext (by simp) (by simp)⟩
  have h2 : ∀ x ∈ {x : Circle × Circle | x.2 = -1} ∩ {x | x.1 = 1},
      CrossAt {x : Circle × Circle | x.2 = -1} {x | x.1 = 1} x := by
    rintro x ⟨hx, hx'⟩
    have := (crossAt_image_homeomorph (Homeomorph.mulLeft ((1 : Circle), (-1 : Circle)))).2
      (h1 (1, 1) ⟨rfl, rfl⟩)
    rw [him, him'] at this
    rwa [show x = Homeomorph.mulLeft ((1 : Circle), (-1 : Circle)) (1, 1) from
      Prod.ext (by simpa using hx') (by simpa using hx)]
  refine ⟨fun i => ?_, fun i j hij x hx => ?_, fun i j k hij hjk hik => ?_⟩
  · fin_cases i
    · exact CurveSystem.isSimpleClosedCurve_torus_snd_eq 1
    · exact CurveSystem.isSimpleClosedCurve_torus_snd_eq (-1)
    · exact CurveSystem.isSimpleClosedCurve_torus_fst_eq 1
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact absurd (hx.1.symm.trans hx.2) hne
    · exact h1 x hx
    · exact absurd (hx.2.symm.trans hx.1) hne
    · exact absurd rfl hij
    · exact h2 x hx
    · exact (h1 x (inter_comm _ _ ▸ hx)).symm
    · exact (h2 x (inter_comm _ _ ▸ hx)).symm
    · exact absurd rfl hij
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    have h01 : ¬ (x.2 = 1 ∧ x.2 = -1) := fun h => hne (h.1.symm.trans h.2)
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Link with smooth curves: two smooth simple closed curves of a surface that are in general position
in the sense of `Goldman.MeetsInGeneralPosition`, which asks for independent velocities at the common
points, are in general position. -/
theorem inGeneralPosition_of_meetsInGeneralPosition {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hα : Function.Injective α) (hβ : Function.Injective β)
    (h : Goldman.MeetsInGeneralPosition α β) : InGeneralPosition ![range α, range β] where
  isSimpleClosedCurve i := by
    fin_cases i
    exacts [⟨α, (α.contMDiff.continuous.isClosedEmbedding hα).isEmbedding, rfl⟩,
      ⟨β, (β.contMDiff.continuous.isClosedEmbedding hβ).isEmbedding, rfl⟩]
  crossAt i j hij x hx := by
    have key : ∀ x ∈ range α ∩ range β, CrossAt (range α) (range β) x := by
      rintro _ ⟨⟨s, rfl⟩, t, ht⟩
      exact crossAt_of_linearIndependent α β hα hβ ht.symm (h.2.2.2 s t ht.symm).1
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key x hx
    · exact (key x (inter_comm _ _ ▸ hx)).symm
    · exact absurd rfl hij
  inter_eq_empty i j k hij hjk hik := by omega

/-- Non-example: three straight curves of the torus through one point. -/
theorem not_inGeneralPosition_three_slopes :
    ¬ InGeneralPosition ![range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)),
      range fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ)),
      range fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ))] := by
  intro h
  have h1 := h.inter_eq_empty 0 1 2 (by decide) (by decide) (by decide)
  have : ((1, 1) : Circle × Circle) ∈ (∅ : Set (Circle × Circle)) := by
    rw [← h1]
    exact ⟨⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩, ⟨1, by simp⟩⟩
  exact this

/-- Non-example: touching circles of the plane. -/
theorem not_inGeneralPosition_touching_circles :
    ¬ InGeneralPosition ![Metric.sphere (0 : ℂ) 1, Metric.sphere (2 : ℂ) 1] := by
  intro h
  refine not_crossAt_touching_circles (h.crossAt 0 1 (by decide) 1 ⟨?_, ?_⟩)
  · simp
  · change (1 : ℂ) ∈ Metric.sphere (2 : ℂ) 1
    rw [mem_sphere_iff_norm]
    norm_num

/-- Non-example: a curve listed twice. -/
theorem not_inGeneralPosition_repeated (a : Set X) : ¬ InGeneralPosition ![a, a] := by
  intro h
  obtain ⟨γ, -, hγ⟩ := h.isSimpleClosedCurve 0
  have hx : γ 1 ∈ a := by
    change _ = a at hγ
    exact hγ ▸ mem_range_self _
  exact not_crossAt_self a (γ 1) (h.crossAt 0 1 (by decide) _ ⟨hx, hx⟩)

/-- Non-example: a point of the plane is no closed curve. -/
theorem not_inGeneralPosition_point : ¬ InGeneralPosition fun _ : Unit => ({0} : Set ℂ) :=
  fun h => not_isSimpleClosedCurve_singleton 0 (h.isSimpleClosedCurve ())

/-- One simple closed curve is in general position. -/
theorem inGeneralPosition_single {a : Set X} (ha : IsSimpleClosedCurve a) :
    InGeneralPosition fun _ : Unit => a :=
  ⟨fun _ => ha, fun _ _ h => absurd (Subsingleton.elim _ _) h,
    fun _ _ _ h => absurd (Subsingleton.elim _ _) h⟩

/-- Two curves in general position on a Hausdorff surface have finitely many common points. -/
theorem inGeneralPosition_finite_inter [T2Space X] {ι : Type*} {c : ι → Set X}
    (h : InGeneralPosition c) {i j : ι} (hij : i ≠ j) : (c i ∩ c j).Finite := by
  have hc : ∀ i, IsCompact (c i) := fun i => by
    obtain ⟨γ, hγ, hr⟩ := h.isSimpleClosedCurve i
    exact hr ▸ isCompact_range hγ.continuous
  exact finite_inter_of_crossAt (hc i) (hc j) (h.crossAt i j hij)

/-- General position passes to subfamilies. -/
theorem inGeneralPosition_comp {ι κ : Type*} {c : ι → Set X} (h : InGeneralPosition c) {f : κ → ι}
    (hf : Function.Injective f) : InGeneralPosition (c ∘ f) :=
  ⟨fun i => h.isSimpleClosedCurve (f i), fun _ _ hij => h.crossAt _ _ (hf.ne hij),
    fun _ _ _ hij hjk hik => h.inter_eq_empty _ _ _ (hf.ne hij) (hf.ne hjk) (hf.ne hik)⟩

/-! ### Minimal position -/

/-- Minimal position is symmetric. -/
theorem inMinimalPosition_comm {a b : Set X} : InMinimalPosition a b ↔ InMinimalPosition b a :=
  ⟨.symm, .symm⟩

/-- Minimal position is invariant under homeomorphisms. -/
theorem inMinimalPosition_image (e : X ≃ₜ Y) {a b : Set X} (h : InMinimalPosition a b) :
    InMinimalPosition (e '' a) (e '' b) :=
  h.image e

/-- The definition as a minimum: no pair of curves isotopic to the two has fewer common points. -/
theorem inMinimalPosition_iff_le {a b : Set X} : InMinimalPosition a b ↔
    IsSimpleClosedCurve a ∧ IsSimpleClosedCurve b ∧ (a ∩ b).Finite ∧
      ∀ a' b', IsotopicWithCompactSupport a a' → IsotopicWithCompactSupport b b' →
        (a ∩ b).encard ≤ (a' ∩ b').encard :=
  inMinimalPosition_iff_forall_le

/-- Moving one of the two curves is enough. -/
theorem inMinimalPosition_iff_le_right {a b : Set X} : InMinimalPosition a b ↔
    IsSimpleClosedCurve a ∧ IsSimpleClosedCurve b ∧ (a ∩ b).Finite ∧
      ∀ b', IsotopicWithCompactSupport b b' → (a ∩ b).encard ≤ (a ∩ b').encard :=
  inMinimalPosition_iff_forall_le_right

/-- Disjoint simple closed curves are in minimal position. -/
theorem inMinimalPosition_of_disjoint {a b : Set X} (ha : IsSimpleClosedCurve a)
    (hb : IsSimpleClosedCurve b) (h : Disjoint a b) : InMinimalPosition a b :=
  .of_disjoint ha hb h

/-- Example: straight curves of two different slopes on the torus; they meet in `|p s - q r|`
points. -/
theorem inMinimalPosition_torus_slopes {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) :
    InMinimalPosition (range fun z : Circle => (z ^ p, z ^ q))
      (range fun z : Circle => (z ^ r, z ^ s)) :=
  CurvePosition.inMinimalPosition_torus_slopes hpq hrs hd

/-- Two simple closed curves can be put in minimal position by moving the second, as soon as some
isotopic copies of them have finitely many common points. -/
theorem exists_isotopic_inMinimalPosition {a b : Set X} (ha : IsSimpleClosedCurve a)
    (hb : IsSimpleClosedCurve b) (h : geometricIntersection a b ≠ ⊤) :
    ∃ b', IsotopicWithCompactSupport b b' ∧ InMinimalPosition a b' := by
  obtain ⟨b', hb', he⟩ := exists_isotopic_encard_inter_eq a b
  have hb'' : IsSimpleClosedCurve b' := by
    obtain ⟨k, -, -, -, hk⟩ := id hb'
    exact hk ▸ hb.image (k 1).isEmbedding
  refine ⟨b', hb', ha, hb'', encard_ne_top_iff.1 (he ▸ h), ?_⟩
  rw [he]
  exact geometricIntersection_congr_right a hb'

/-- Non-example: the unit circles about `0` and `1` of the plane have two common points, and an
isotopy separates them. -/
theorem not_inMinimalPosition_circles :
    ¬ InMinimalPosition (Metric.sphere (0 : ℂ) 1) (Metric.sphere 1 1) := by
  intro h
  have h0 := h.encard_inter
  rw [geometricIntersection_complex_eq_zero (isCompact_sphere _ _) (isCompact_sphere _ _),
    encard_eq_zero] at h0
  have : (⟨1 / 2, Real.sqrt (3 / 4)⟩ : ℂ) ∈ (∅ : Set ℂ) := by
    rw [← h0, LocalCrossing.mem_sphere_inter_sphere]
    exact ⟨rfl, Real.sq_sqrt (by norm_num)⟩
  exact this

/-- Non-example: a point is no closed curve, although no isotopy lowers the number of its common
points with a circle around it. -/
theorem not_inMinimalPosition_point :
    ¬ InMinimalPosition ({0} : Set ℂ) (Metric.sphere 0 1) ∧
      ¬ InMinimalPosition (Metric.sphere 0 1) ({0} : Set ℂ) :=
  ⟨fun h => not_isSimpleClosedCurve_singleton 0 h.left,
    fun h => not_isSimpleClosedCurve_singleton 0 h.right⟩

/-! ### Pairwise minimal position -/

/-- Example: straight curves of two different slopes on the torus. -/
theorem arePairwiseMinimal_torus_slopes {p q r s : ℤ} (hpq : IsCoprime p q)
    (hrs : IsCoprime r s) (hd : p * s - q * r ≠ 0) :
    ArePairwiseMinimal ![range fun z : Circle => (z ^ p, z ^ q),
      range fun z : Circle => (z ^ r, z ^ s)] :=
  CurvePosition.arePairwiseMinimal_torus_slopes hpq hrs hd

/-- Non-example: the unit circles about `0` and `1` of the plane are not in minimal position. -/
theorem not_arePairwiseMinimal_circles :
    ¬ ArePairwiseMinimal ![Metric.sphere (0 : ℂ) 1, Metric.sphere 1 1] := fun h =>
  not_inMinimalPosition_circles (h.inMinimalPosition 0 1 (by decide))

/-- These two circles are nevertheless in general position. -/
theorem inGeneralPosition_circles :
    InGeneralPosition ![Metric.sphere (0 : ℂ) 1, Metric.sphere 1 1] := by
  refine ⟨fun i => ?_, fun i j hij x hx => ?_, fun i j k hij hjk hik => by omega⟩
  · fin_cases i
    exacts [isSimpleClosedCurve_sphere 0 one_pos, isSimpleClosedCurve_sphere 1 one_pos]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact crossAt_circles hx
    · exact (crossAt_circles (inter_comm _ _ ▸ hx)).symm
    · exact absurd rfl hij

end Published2.CurvePosition.Sanity
