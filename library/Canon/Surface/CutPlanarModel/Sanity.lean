/-
Tests for planar models of cut surfaces and moves of the punctured plane.
-/
import Canon.Surface.CutPlanarModel
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Surface.HalfTurnLoops
import Canon.Lemmas.Surface.MeridianCut
import Canon.Lemmas.Surface.PlanarMatching.HalfTurns
import Canon.Lemmas.Surface.PuncturedPlaneLoops
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tests for planar models and plane moves

* Points of an embedded annulus off its core lie in the complement of the cores, core points do
  not; the boundary loop of a side stays at height `±1` and winds once, anticlockwise.
* The punctured plane avoids exactly the first `n` natural numbers; it is connected, and its
  fundamental group is free on the loops round the punctures.
* A planar model exists only if the complement of the cores is connected and `2 |ι| = n + 1`; its
  chart determines the ends and the senses of the sides.
* The torus cut along one meridian has a planar model with one puncture; its comparison
  homomorphism sends the loop round the puncture to a loop winding once in the first factor and not
  in the second.  Polar coordinates about a point, the unit circle in the plane and a meridian of
  one of two tori have no planar model.
* A plane move determines its permutation and rotations from its diffeomorphism.  A move that
  neither exchanges nor turns the punctures changes a planar model into another one.
* The half turn of two punctures is a plane move and acts on the fundamental group by Artin's
  formula; a move may turn a puncture through a right angle; the identity acts trivially; a dilation
  about the base point is no move.
-/

noncomputable section

namespace Surface

open Set Filter Topology Function PlanarMatching PlanarMatching.AxisPunctures
open scoped Manifold ContDiff Real

/-! ### Cores and boundary loops -/

theorem mem_coreComplement_id :
    ((1 : Circle), (1 : ℝ)) ∈ coreComplement fun _ : Unit => (id : Circle × ℝ → Circle × ℝ) := by
  simp [coreComplement]

theorem apply_mem_coreComplement {ι X : Type*} {e : ι → Circle × ℝ → X}
    (he : ∀ i, Injective (e i)) (hd : Pairwise (Disjoint on fun i => range (e i))) (i : ι)
    (z : Circle) {s : ℝ} (hs : s ≠ 0) : e i (z, s) ∈ coreComplement e := by
  simp only [coreComplement, mem_compl_iff, mem_iUnion, mem_range, not_exists]
  intro j w h
  rcases eq_or_ne j i with rfl | hne
  · exact hs (congrArg Prod.snd (he j h)).symm
  · exact disjoint_left.1 (hd hne) ⟨_, rfl⟩ ⟨_, h.symm⟩

theorem core_notMem_coreComplement {ι X : Type*} (e : ι → Circle × ℝ → X) (i : ι) (z : Circle) :
    e i (z, 0) ∉ coreComplement e := fun h => h (mem_iUnion.2 ⟨i, z, rfl⟩)

theorem isOpen_coreComplement {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    {e : ι → Circle × ℝ → X} (he : ∀ i, Continuous (e i)) : IsOpen (coreComplement e) :=
  (isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((he i).comp (continuous_id.prodMk continuous_const))).isClosed).isOpen_compl

theorem sideLoop_true_snd (t : unitInterval) :
    (sideLoop (e := (id : Circle × ℝ → Circle × ℝ)) continuous_id true t).2 = 1 := rfl

theorem sideLoop_false_snd (t : unitInterval) :
    (sideLoop (e := (id : Circle × ℝ → Circle × ℝ)) continuous_id false t).2 = -1 := rfl

theorem sideLoop_quarter :
    ((sideLoop (e := (id : Circle × ℝ → Circle × ℝ)) continuous_id true
      ⟨1 / 4, by norm_num, by norm_num⟩).1 : ℂ) = Complex.I := by
  show ((Circle.exp (2 * π * (1 / 4)) : Circle) : ℂ) = Complex.I
  rw [Circle.coe_exp, show ((2 * π * (1 / 4) : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by
    push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-- In the annulus itself, each boundary loop winds once in the angle. -/
theorem fundamentalGroupEquiv_sideLoop (b : Bool) :
    Circle.fundamentalGroupEquiv 1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((sideLoop (e := (id : Circle × ℝ → Circle × ℝ)) continuous_id b).map continuous_fst))) =
      Multiplicative.ofAdd 1 := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff
    ((sideLoop (e := (id : Circle × ℝ → Circle × ℝ)) continuous_id b).map continuous_fst)
    ⟨fun t => 2 * π * t, by fun_prop⟩ (fun t => rfl) 1).2 ?_
  simp

/-! ### The punctured plane -/

theorem natCast_mem_puncturedPlane_iff {n m : ℕ} : (m : ℂ) ∈ puncturedPlane n ↔ n ≤ m := by
  simp only [puncturedPlane, mem_compl_iff, mem_range, Nat.cast_inj, not_exists]
  exact ⟨fun h => not_lt.1 fun hm => h ⟨m, hm⟩ rfl, fun h k hk => by omega⟩

theorem zero_notMem_puncturedPlane_one : (0 : ℂ) ∉ puncturedPlane 1 := fun h => h ⟨0, by simp⟩

theorem puncturedPlane_zero : puncturedPlane 0 = univ := by
  simp [puncturedPlane, range_eq_empty]

theorem puncturedPlane_one : puncturedPlane 1 = {0}ᶜ := by
  rw [puncturedPlane, range_unique]
  simp

/-- The straight way from the base point to a puncture passes no other puncture. -/
theorem eq_of_mem_segment_puncturedPlaneBase :
    ∀ (n : ℕ) (j k : Fin n),
      ((j : ℕ) : ℂ) ∈ segment ℝ (puncturedPlaneBase n : ℂ) ((k : ℕ) : ℂ) → j = k := by
  rintro n j k ⟨a, b, -, -, hab, h⟩
  have ha : a = 0 := by simpa [puncturedPlaneBase] using congrArg Complex.im h
  obtain rfl : b = 1 := by linarith
  exact Fin.ext (Nat.cast_injective (R := ℂ) (by simpa [ha] using h.symm))

theorem isOpen_puncturedPlane (n : ℕ) : IsOpen (puncturedPlane n) :=
  (finite_range _).isClosed.isOpen_compl

theorem isConnected_puncturedPlane (n : ℕ) : IsConnected (puncturedPlane n) :=
  (finite_range _).countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)

/-- The fundamental group of the plane with `n` punctures is free of rank `n`, -/
theorem nonempty_mulEquiv_freeGroup_puncturedPlane :
    ∀ n : ℕ, Nonempty
      (FundamentalGroup (puncturedPlane n) (puncturedPlaneBase n) ≃* FreeGroup (Fin n)) :=
  fun n => let ⟨ψ, _⟩ := exists_mulEquiv_freeGroup_puncturedPlane n; ⟨ψ⟩

/-- and free generators are the loops that go up to a puncture, once round it and back. -/
theorem exists_mulEquiv_puncturedPlane_punctureClass (n : ℕ) :
    ∃ ψ : FundamentalGroup (puncturedPlane n) (puncturedPlaneBase n) ≃* FreeGroup (Fin n),
      ∀ k : Fin n, ψ (punctureClass k) = FreeGroup.of k :=
  exists_mulEquiv_freeGroup_puncturedPlane n

/-! ### Consequences of the definition of a planar model -/

section Laws

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {ι : Type*}
  {I : ModelWithCorners ℝ E H} {e : ι → Circle × ℝ → S} {n : ℕ}

theorem isConnected_coreComplement_of_planarModel (M : PlanarModel I e n) :
    IsConnected (coreComplement e) := by
  rw [← M.target_chart, ← M.chart.image_source_eq_target]
  exact (M.source_chart ▸ isConnected_puncturedPlane n).image _ M.contMDiffOn_chart.continuousOn

theorem card_sides_of_planarModel [Fintype ι] (M : PlanarModel I e n) :
    2 * Fintype.card ι = n + 1 := by
  simpa [mul_comm] using Fintype.card_congr M.endEquiv

theorem isEmpty_planarModel_of_isEmpty [IsEmpty ι] : IsEmpty (PlanarModel I e n) :=
  ⟨fun M => IsEmpty.false (M.endEquiv.symm none).1⟩

/-- Near each end the points of given radius avoid the punctures. -/
theorem eventually_endPoint_mem (l : Option (Fin n)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w : Circle, endPoint l r w ∈ puncturedPlane n := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity)] with
    r ⟨hr, hrn⟩ w
  rintro ⟨k, hk⟩
  have hk1 : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have hrn' : r * ((n : ℝ) + 1) < 1 := by
    have := mul_lt_mul_of_pos_right hrn (show (0 : ℝ) < n + 1 by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  cases l with
  | none =>
    have h := congrArg (‖·‖) hk
    simp only [endPoint, Option.elim, Complex.norm_natCast, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le)] at h
    have : r * ((k : ℕ) : ℝ) = 1 := by rw [h, mul_inv_cancel₀ hr.ne']
    nlinarith
  | some j =>
    simp only [endPoint, Option.elim] at hk
    have h : ‖((((k : ℕ) : ℤ) - (j : ℕ) : ℤ) : ℂ)‖ = r := by
      push_cast
      rw [hk, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    rw [Complex.norm_intCast] at h
    have h1 : |((k : ℕ) : ℤ) - (j : ℕ)| < 1 := by
      have : r < 1 := by nlinarith
      exact_mod_cast h ▸ this
    rw [Int.abs_lt_one_iff.1 h1] at h
    simp at h
    linarith

/-- Near the ends, different ends or different angles give different points. -/
theorem eventually_endPoint_inj (l l' : Option (Fin n)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w w' : Circle, endPoint l r w = endPoint l' r w' →
      l = l' ∧ w = w' := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ((n : ℝ) + 3)⁻¹ by positivity)] with
    r ⟨hr, hrn⟩ w w' h
  have hrn' : r * ((n : ℝ) + 3) < 1 := by
    have := mul_lt_mul_of_pos_right hrn (show (0 : ℝ) < n + 3 by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have hr2 : 2 * r < 1 := by nlinarith
  have hinv : (n : ℝ) + 3 < r⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hr]; linarith
  have far : ∀ (j : Fin n) (a b : Circle),
      ((j : ℕ) : ℂ) + r * (a : ℂ) ≠ ((r⁻¹ : ℝ) : ℂ) * (b : ℂ) := fun j a b hab => by
    have h1 := norm_add_le ((j : ℕ) : ℂ) (r * (a : ℂ))
    rw [hab] at h1
    simp only [Complex.norm_natCast, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (inv_nonneg.2 hr.le)] at h1
    have : ((j : ℕ) : ℝ) ≤ n := by exact_mod_cast j.2.le
    linarith
  cases l with
  | none =>
    cases l' with
    | none =>
      exact ⟨rfl, Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero hr.ne')) h)⟩
    | some j => exact absurd h.symm (far j w' w)
  | some j =>
    cases l' with
    | none => exact absurd h (far j w w')
    | some k =>
      simp only [endPoint, Option.elim] at h
      have hjk : ‖((((j : ℕ) : ℤ) - (k : ℕ) : ℤ) : ℂ)‖ ≤ 2 * r := by
        push_cast
        rw [show ((j : ℕ) : ℂ) - (k : ℕ) = r * (w' : ℂ) - r * (w : ℂ) by linear_combination h]
        refine (norm_sub_le _ _).trans ?_
        simp [abs_of_pos hr, two_mul, Circle.norm_coe]
      rw [Complex.norm_intCast] at hjk
      have h1 : |((j : ℕ) : ℤ) - (k : ℕ)| < 1 := by exact_mod_cast hjk.trans_lt hr2
      have hjk' : j = k := Fin.ext (by have := Int.abs_lt_one_iff.1 h1; omega)
      subst hjk'
      exact ⟨rfl, Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
        (add_left_cancel h))⟩

/-- A model determines the end and the sense of each side from its chart. -/
theorem planarModel_endEquiv_sign_unique (M N : PlanarModel I e n)
    (h : ∀ z ∈ puncturedPlane n, M.chart z = N.chart z) (k : ι × Bool) :
    M.endEquiv k = N.endEquiv k ∧ M.sign k = N.sign k := by
  obtain ⟨r, hMr, hNr, hm, hn, hi⟩ := ((M.eventually_chart_endPoint k).and
    ((N.eventually_chart_endPoint k).and ((eventually_endPoint_mem (M.endEquiv k)).and
      ((eventually_endPoint_mem (N.endEquiv k)).and
        (eventually_endPoint_inj (M.endEquiv k) (N.endEquiv k)))))).exists
  let w : Circle := Circle.exp (π / 2)
  have key := hi (w ^ (M.sign k : ℤ)) (w ^ (N.sign k : ℤ))
    (M.chart.injOn (M.source_chart.symm ▸ hm _) (M.source_chart.symm ▸ hn _)
      ((hMr w).trans ((h _ (hn _)).trans (hNr w)).symm))
  refine ⟨key.1, ?_⟩
  have hw : (w : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hne : ¬ w ^ (((1 : ℤˣ) : ℤ)) = w ^ (((-1 : ℤˣ) : ℤ)) := fun h => by
    have h' := congrArg Subtype.val h
    simp [hw, Complex.inv_I, Complex.ext_iff] at h'
    norm_num at h'
  rcases Int.units_eq_one_or (M.sign k) with a | a <;>
    rcases Int.units_eq_one_or (N.sign k) with b | b <;> rw [a, b] <;>
    simp only [a, b] at key
  · exact absurd key.2 hne
  · exact absurd key.2.symm hne

theorem comparisonHom_fromPath (M : PlanarModel I e n)
    (p : Path (puncturedPlaneBase n) (puncturedPlaneBase n)) :
    M.comparisonHom (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map M.chartMap.continuous)) :=
  rfl

end Laws

/-! ### The torus cut along a meridian -/

/-- The annulus round the meridian `Circle × {1}` of the torus. -/
def torusAnnulus (_ : Unit) (p : Circle × ℝ) : Circle × Circle :=
  (p.1, Circle.exp (2 * Real.arctan p.2))

/-- The sides of the meridian: the positive one at the puncture, the negative one at infinity. -/
def torusEnds : Unit × Bool ≃ Option (Fin 1) where
  toFun k := bif k.2 then some 0 else none
  invFun l := ((), l.isSome)
  left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
  right_inv l := by
    cases l with
    | none => rfl
    | some j => simp [Subsingleton.elim j 0]

/-- The planar model of the torus cut along the meridian. -/
def torusModel : PlanarModel ((𝓡 1).prod (𝓡 1)) torusAnnulus 1 where
  endEquiv := torusEnds
  chart := MeridianCut.chart
  sign := 1
  isSmoothEmbedding _ := MeridianCut.isSmoothEmbedding_annulus
  source_chart := puncturedPlane_one.symm
  target_chart := by
    ext ⟨a, b⟩
    show b ≠ 1 ↔ _
    simp [coreComplement, torusAnnulus, eq_comm]
  contMDiffOn_chart := MeridianCut.contMDiffOn_chart
  contMDiffOn_chart_symm := MeridianCut.contMDiffOn_chart_symm
  eventually_chart_endPoint := by
    rintro ⟨⟨⟩, b⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr w
    cases b with
    | true =>
      simpa [torusEnds, endPoint, torusAnnulus] using
        MeridianCut.chart_of_small hr.1 (hr.2.le.trans (by norm_num)) w
    | false =>
      simpa [torusEnds, endPoint, torusAnnulus] using MeridianCut.chart_of_large hr.1 hr.2.le w
  pairwise_disjoint := fun i j h => absurd (Subsingleton.elim i j) h

/-- The torus cut along a meridian is the plane without one point. -/
theorem exists_planarModel_torus : ∃ M : PlanarModel ((𝓡 1).prod (𝓡 1)) torusAnnulus 1,
    M.endEquiv ((), true) = some 0 ∧ M.endEquiv ((), false) = none ∧ M.sign = 1 :=
  ⟨torusModel, rfl, rfl, rfl⟩

/-- A model of the torus determines the ends and the senses of the sides. -/
theorem planarModel_sign_unique_torus :
    ∀ M N : PlanarModel ((𝓡 1).prod (𝓡 1)) torusAnnulus 1,
      (∀ z ∈ puncturedPlane 1, M.chart z = N.chart z) →
      ∀ k, M.endEquiv k = N.endEquiv k ∧ M.sign k = N.sign k :=
  fun M N h k => planarModel_endEquiv_sign_unique M N h k

/-- The loop through `-i` once round the puncture `0`. -/
def originLoop : Path (puncturedPlaneBase 1) (puncturedPlaneBase 1) where
  toFun t := ⟨(Circle.exp (-(π / 2) + 2 * π * t) : ℂ), by
    rw [puncturedPlane_one]; exact Circle.coe_ne_zero _⟩
  continuous_toFun := continuous_induced_rng.2 (show Continuous fun t : unitInterval =>
    (Circle.exp (-(π / 2) + 2 * π * t) : ℂ) by fun_prop)
  source' := Subtype.ext (by
    show _ = -Complex.I
    simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I])
  target' := Subtype.ext (by
    show _ = -Complex.I
    simp [Circle.exp_add, Circle.exp_two_pi, Circle.coe_exp, Complex.exp_pi_div_two_mul_I])

/-- The comparison homomorphism of the torus model is not trivial: the loop round the puncture
goes to a loop winding once in the first factor. -/
theorem comparisonHom_torus_originLoop :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ _
      (torusModel.comparisonHom (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk originLoop)))) = Multiplicative.ofAdd 1 := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff
    ((originLoop.map torusModel.chartMap.continuous).map continuous_fst)
    ⟨fun t => -(π / 2) + 2 * π * t, by fun_prop⟩ (fun t => ?_) 1).2 ?_
  · show Circle.exp (-(π / 2) + 2 * π * t) =
      Circle.exp (Complex.arg (Circle.exp (-(π / 2) + 2 * π * t) : ℂ))
    rw [Circle.exp_arg]
  simp

/-- The same loop does not wind in the second factor. -/
theorem comparisonHom_torus_originLoop_snd :
    FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ _ (torusModel.comparisonHom
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk originLoop))) = 1 := by
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  show Circle.exp (MeridianCut.height ‖(Circle.exp (-(π / 2) + 2 * π * t) : ℂ)‖) =
    Circle.exp (MeridianCut.height ‖-Complex.I‖)
  rw [Circle.norm_coe, norm_neg, Complex.norm_I]

/-! ### Families of annuli without a planar model -/

/-- Both sides of the origin drawn in the plane by the radius and by its inverse. -/
def polarEdge (_ : Unit) (p : Circle × ℝ) : ℂ :=
  if 0 < p.2 then (p.2 : ℂ) * p.1 else if p.2 < 0 then (((-p.2)⁻¹ : ℝ) : ℂ) * p.1 else 0

/-- Polar coordinates about a point are no annulus: their core is a point. -/
theorem isEmpty_planarModel_polarEdge : IsEmpty (PlanarModel 𝓘(ℝ, ℂ) polarEdge 1) :=
  ⟨fun M => by
    have h := congrArg (fun p : Circle × ℝ => (p.1 : ℂ))
      ((M.isSmoothEmbedding ()).isEmbedding.injective
        (show polarEdge () (1, 0) = polarEdge () (-1, 0) by simp [polarEdge]))
    norm_num at h⟩

/-- The annulus round the unit circle in the plane. -/
def roundAnnulus (_ : Unit) (p : Circle × ℝ) : ℂ := Real.exp p.2 * p.1

theorem isSmoothEmbedding_roundAnnulus (i : Unit) :
    Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (roundAnnulus i) := by
  refine Manifold.isSmoothEmbedding_prod_of_contMDiffOn_leftInverse (by simp)
    (g := fun z => (Circle.exp (Complex.arg z), Real.log ‖z‖)) (U := {0}ᶜ) isOpen_compl_singleton
    (fun p => mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (Circle.coe_ne_zero _))
    ?_ (fun z hz => ?_) fun p => Prod.ext ?_ ?_
  · exact contDiff_mul.contMDiff.comp (((Complex.ofRealCLM.contDiff.comp
      Real.contDiff_exp).contMDiff.comp contMDiff_snd).prodMk_space
      (Manifold.contMDiff_circle_coe.comp contMDiff_fst))
  · exact ((MeridianCut.contMDiffAt_expArg hz).prodMk
      (ContDiffAt.log (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.2 hz)).contMDiffAt).contMDiffWithinAt
  · simp only [roundAnnulus, Complex.arg_real_mul _ (Real.exp_pos _), Circle.exp_arg]
  · simp [roundAnnulus, Circle.norm_coe]

/-- The unit circle separates the plane, so there is no planar model for it. -/
theorem isEmpty_planarModel_roundAnnulus (n : ℕ) :
    IsEmpty (PlanarModel 𝓘(ℝ, ℂ) roundAnnulus n) := by
  refine ⟨fun M => ?_⟩
  have hmem : ∀ z : ℂ, z ∈ coreComplement roundAnnulus ↔ ‖z‖ ≠ 1 := fun z => by
    simp only [coreComplement, roundAnnulus, mem_compl_iff, mem_iUnion, mem_range, not_exists]
    refine ⟨fun h h1 => h () (Circle.exp (Complex.arg z)) ?_, ?_⟩
    · have := Complex.norm_mul_exp_arg_mul_I z
      simpa [Circle.coe_exp, h1] using this
    · rintro h - w rfl
      simp [Circle.norm_coe] at h
  have hc := (isConnected_coreComplement_of_planarModel M).isPreconnected
  obtain ⟨z, hz, hz1⟩ := hc.intermediate_value ((hmem 0).2 (by simp)) ((hmem 2).2 (by simp))
    continuous_norm.continuousOn (show (1 : ℝ) ∈ Icc ‖(0 : ℂ)‖ ‖(2 : ℂ)‖ by simp)
  exact (hmem z).1 hz hz1

/-- A meridian of one of two tori does not cut them into the plane without one point. -/
theorem isEmpty_planarModel_twoTori : IsEmpty (PlanarModel ((𝓡 1).prod (𝓡 1))
    (fun i p => (Sum.inl (torusAnnulus i p) : (Circle × Circle) ⊕ (Circle × Circle))) 1) := by
  refine ⟨fun M => ?_⟩
  have h := (isConnected_coreComplement_of_planarModel M).isPreconnected.subset_isClopen
    isClopen_range_inl ⟨Sum.inl (1, -1), ?_, _, rfl⟩
  · obtain ⟨p, hp⟩ := h (show Sum.inr (1, 1) ∈ _ by simp [coreComplement])
    cases hp
  · have : (1 : Circle) ≠ -1 := fun h => by
      have := congrArg (fun w : Circle => (w : ℂ)) h
      norm_num at this
    simpa [coreComplement, torusAnnulus] using this

/-! ### Plane moves -/

theorem planeMove_perm_rotation_unique {n : ℕ} (h h' : PlaneMove n)
    (he : ∀ z, h.toDiffeomorph z = h'.toDiffeomorph z) (k : Fin n) :
    h.perm k = h'.perm k ∧ h.rotation k = h'.rotation k := by
  have hp : h.perm k = h'.perm k :=
    Fin.ext (Nat.cast_injective (R := ℂ)
      ((h.apply_puncture k).symm.trans ((he _).trans (h'.apply_puncture k))))
  refine ⟨hp, ?_⟩
  obtain ⟨z, ⟨h1, h2⟩, hz⟩ := ((((h.eventually_eq_near k).and (h'.eventually_eq_near k)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {((k : ℕ) : ℂ)}ᶜ))).exists
  have h3 := h1.symm.trans ((he z).trans h2)
  rw [hp, add_right_inj] at h3
  exact Circle.ext (mul_right_cancel₀ (sub_ne_zero.2 hz) h3)

theorem planeMove_rotation_unique_one :
    ∀ h h' : PlaneMove 1, (∀ z, h.toDiffeomorph z = h'.toDiffeomorph z) →
      ∀ k, h.perm k = h'.perm k ∧ h.rotation k = h'.rotation k :=
  fun h h' he k => planeMove_perm_rotation_unique h h' he k

/-- Near an end a move that neither exchanges nor turns the punctures is the identity. -/
theorem eventually_planeMove_endPoint {n : ℕ} (h : PlaneMove n) (hp : h.perm = 1)
    (hr : h.rotation = 1) (l : Option (Fin n)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w : Circle, h.toDiffeomorph (endPoint l r w) = endPoint l r w := by
  cases l with
  | none =>
    obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
      (Metric.cobounded_eq_cocompact (α := ℂ) ▸ h.eventually_eq_id)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (|R| + 1)⁻¹ by positivity)] with r hr w
    refine hR ?_
    have : |R| + 1 < r⁻¹ := (lt_inv_comm₀ hr.1 (by positivity)).1 hr.2
    simp only [mem_ofPred_eq, endPoint, Option.elim, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hr.1).le]
    linarith [le_abs_self R]
  | some j =>
    obtain ⟨ε, hε, hj⟩ := Metric.eventually_nhds_iff.1 (h.eventually_eq_near j)
    filter_upwards [Ioo_mem_nhdsGT hε] with r hrε w
    refine (hj ?_).trans ?_
    · simp [endPoint, Circle.norm_coe, abs_of_pos hrε.1, hrε.2]
    · simp [hp, hr]

/-- A move that neither exchanges nor turns the punctures changes a planar model into another one
with the same ends and senses. -/
theorem exists_planarModel_comp_planeMove {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {ι : Type*}
    {I : ModelWithCorners ℝ E H} {e : ι → Circle × ℝ → S} {n : ℕ} (M : PlanarModel I e n)
    (h : PlaneMove n) (hp : h.perm = 1) (hr : h.rotation = 1) :
    ∃ N : PlanarModel I e n, N.endEquiv = M.endEquiv ∧ N.sign = M.sign ∧
      ∀ z, N.chart z = M.chart (h.toDiffeomorph z) := by
  have hm : MapsTo h.toDiffeomorph (puncturedPlane n) M.chart.source :=
    M.source_chart ▸ h.mapsTo_puncturedPlane
  have hm' : MapsTo h.toDiffeomorph.symm M.chart.source (puncturedPlane n) := by
    rintro z hz ⟨k, hk⟩
    rw [M.source_chart] at hz
    exact hz ⟨h.perm k, (h.apply_puncture k).symm.trans
      ((congrArg _ hk).trans (h.toDiffeomorph.apply_symm_apply z))⟩
  refine ⟨{ M with
    chart :=
      { toFun := fun z => M.chart (h.toDiffeomorph z)
        invFun := fun s => h.toDiffeomorph.symm (M.chart.symm s)
        source := puncturedPlane n
        target := M.chart.target
        map_source' := fun z hz => M.chart.map_source (hm hz)
        map_target' := fun s hs => hm' (M.chart.map_target hs)
        left_inv' := fun z hz => by
          rw [M.chart.left_inv (hm hz), h.toDiffeomorph.symm_apply_apply]
        right_inv' := fun s hs => by
          rw [h.toDiffeomorph.apply_symm_apply, M.chart.right_inv hs] }
    source_chart := rfl
    contMDiffOn_chart := M.contMDiffOn_chart.comp h.toDiffeomorph.contMDiff.contMDiffOn hm
    contMDiffOn_chart_symm := h.toDiffeomorph.symm.contMDiff.comp_contMDiffOn
      M.contMDiffOn_chart_symm
    eventually_chart_endPoint := fun k => ?_ }, rfl, rfl, fun _ => rfl⟩
  filter_upwards [M.eventually_chart_endPoint k, eventually_planeMove_endPoint h hp hr
    (M.endEquiv k)] with r h₁ h₂ w
  exact (congrArg M.chart (h₂ _)).trans (h₁ w)

/-- On the torus cut along a meridian such a move changes every planar model into another one with
the same ends and senses. -/
theorem exists_planarModel_torus_comp_planeMove :
    ∀ (M : PlanarModel ((𝓡 1).prod (𝓡 1)) torusAnnulus 1) (h : PlaneMove 1),
      h.perm = 1 → h.rotation = 1 → ∃ N : PlanarModel ((𝓡 1).prod (𝓡 1)) torusAnnulus 1,
        N.endEquiv = M.endEquiv ∧ N.sign = M.sign ∧ ∀ z, N.chart z = M.chart (h.toDiffeomorph z) :=
  fun M h hp hr => exists_planarModel_comp_planeMove M h hp hr

theorem not_exists_planeMove_dilation :
    ¬ ∃ h : PlaneMove 0, ∀ z, h.toDiffeomorph z = 2 * z + Complex.I := by
  rintro ⟨h, hh⟩
  obtain ⟨z, hz, hne⟩ := (h.eventually_eq_id.and
    (isCompact_singleton (x := -Complex.I)).compl_mem_cocompact).exists
  rw [hh] at hz
  exact hne (mem_singleton_iff.2 (by linear_combination hz))

theorem hom_eq_id_of_forall_apply_eq {n : ℕ} (h : PlaneMove n)
    (he : ∀ z, h.toDiffeomorph z = z) : h.hom = MonoidHom.id _ := by
  refine MonoidHom.ext fun c => ?_
  rw [PlaneMove.hom, FundamentalGroup.mapOfEq_apply]
  induction c using Path.Homotopic.Quotient.ind with | mk p => ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => Subtype.ext (he (p t))))

theorem exists_planeMove_id (n : ℕ) :
    ∃ h : PlaneMove n, h.perm = 1 ∧ h.rotation = 1 ∧ h.hom = MonoidHom.id _ :=
  ⟨{ toDiffeomorph := Diffeomorph.refl _ _ _
     perm := 1
     rotation := 1
     eventually_eq_id := .of_forall fun _ => rfl
     apply_base := rfl
     eventually_eq_near := fun k => .of_forall fun z => by simp }, rfl, rfl,
    hom_eq_id_of_forall_apply_eq _ fun _ => rfl⟩

/-- The turn about `c` by `t` full turns near `c`, which fades out at the distance one. -/
def turn (c : ℂ) (t : ℝ) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toEquiv := (Rotation.rotation c halfProfile contDiff_halfProfile t).toEquiv
  contMDiff_toFun := ((Rotation.contDiff_rotation contDiff_halfProfile).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((Rotation.contDiff_rotation_symm contDiff_halfProfile).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff

theorem turn_of_far {c z : ℂ} (t : ℝ) (h : 4 / 5 ≤ Complex.normSq (z - c)) : turn c t z = z :=
  Rotation.rotation_apply_eq_self contDiff_halfProfile (.inr (halfProfile_of_ge h))

theorem turn_eventually_eq_id (c : ℂ) (t : ℝ) : ∀ᶠ z in cocompact ℂ, turn c t z = z := by
  filter_upwards [(isCompact_closedBall c 1).compl_mem_cocompact] with z hz
  rw [mem_compl_iff, mem_closedBall_iff_norm, not_le] at hz
  exact turn_of_far t (by rw [Complex.normSq_eq_norm_sq]; nlinarith)

theorem turn_eventually_eq_near {c z₀ : ℂ} (t : ℝ) (h : Complex.normSq (z₀ - c) < 2 / 5) :
    ∀ᶠ z in 𝓝 z₀, turn c t z = c + (Circle.exp (2 * π * t) : ℂ) * (z - c) := by
  have hc : Continuous fun z : ℂ => Complex.normSq (z - c) :=
    Complex.continuous_normSq.comp (continuous_id.sub continuous_const)
  filter_upwards [(hc.tendsto z₀).eventually (gt_mem_nhds h)] with z hz
  show c + (z - c) * Rotation.phase halfProfile t (z - c) = _
  rw [Rotation.phase, halfProfile_of_le hz.le, mul_one, Circle.coe_exp, mul_comm (z - c)]

/-- The half turn exchanging the punctures `0` and `1`. -/
def halfTurnMove : PlaneMove 2 where
  toDiffeomorph := turn (1 / 2) (1 / 2)
  perm := Equiv.swap 0 1
  rotation _ := -1
  eventually_eq_id := turn_eventually_eq_id _ _
  apply_base := turn_of_far _ (by norm_num [Complex.normSq_apply])
  eventually_eq_near k := by
    filter_upwards [turn_eventually_eq_near (1 / 2)
      (show Complex.normSq (((k : ℕ) : ℂ) - 1 / 2) < 2 / 5 by
        fin_cases k <;> norm_num [Complex.normSq_apply])] with z hz
    rw [hz, show 2 * π * (1 / 2) = π by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
    fin_cases k <;> (push_cast; simp; try ring)

/-- The quarter turn of the puncture `0`: a move whose rotation is neither trivial nor the half
turn. -/
def quarterTurnMove : PlaneMove 1 where
  toDiffeomorph := turn 0 (1 / 4)
  perm := 1
  rotation _ := Circle.exp (2 * π * (1 / 4))
  eventually_eq_id := turn_eventually_eq_id _ _
  apply_base := turn_of_far _ (by norm_num [Complex.normSq_apply])
  eventually_eq_near k := by
    obtain rfl := Subsingleton.elim k 0
    simpa using turn_eventually_eq_near (c := 0) (z₀ := 0) (1 / 4) (by norm_num)

/-- A move may turn a puncture through a right angle: its differential there is the product with
`i`. -/
theorem exists_planeMove_rightAngle :
    ∃ h : PlaneMove 1, (h.rotation 0 : ℂ) = Complex.I :=
  ⟨quarterTurnMove, by
    show ((Circle.exp (2 * π * (1 / 4)) : Circle) : ℂ) = Complex.I
    rw [Circle.coe_exp, show ((2 * π * (1 / 4) : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]⟩

/-- **Artin's formula**: the anticlockwise half turn of two punctures sends the loop round the first
one to the loop round the second one, and the loop round the second one to the loop round the first
one conjugated by that round the second one. -/
theorem hom_halfTurn : ∀ (h : PlaneMove 2) (θ : ℝ → ℝ), (∀ u, θ u ∈ Icc 0 π) →
    (∀ u ≤ 2 / 5, θ u = π) → (∀ u, 4 / 5 ≤ u → θ u = 0) →
    (∀ z, h.toDiffeomorph z = 1 / 2 + (z - 1 / 2) *
      Complex.exp (θ (Complex.normSq (z - 1 / 2)) * Complex.I)) →
    h.hom (punctureClass 0) = punctureClass 1 ∧
      h.hom (punctureClass 1) = (punctureClass 1)⁻¹ * punctureClass 0 * punctureClass 1 :=
  fun h θ hθ hnear hfar hh =>
    let H := mapOfEq_halfTurn (n := 2) (j := 0) (by norm_num) hθ hnear hfar (f := h.puncturedMap)
      (fun z => (hh z).trans (by simp)) (Subtype.ext h.apply_base)
    ⟨H.1, H.2.1⟩

/-- The half turn is such a move. -/
theorem halfTurnMove_hom_apply : halfTurnMove.hom (punctureClass 0) = punctureClass 1 :=
  (hom_halfTurn halfTurnMove (fun u => π * halfProfile u)
    (fun u => ⟨mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _)⟩)
    (fun u hu => by simp [halfProfile_of_le hu]) (fun u hu => by simp [halfProfile_of_ge hu])
    fun z => by
      show 1 / 2 + (z - 1 / 2) * Rotation.phase halfProfile (1 / 2) (z - 1 / 2) = _
      rw [Rotation.phase]
      congr 5
      ring).1

/-- The half turn acts nontrivially on the fundamental group. -/
theorem halfTurnMove_hom_ne_id : halfTurnMove.hom ≠ MonoidHom.id _ := fun h =>
  have h01 : punctureClass (0 : Fin 2) = punctureClass 1 :=
    (DFunLike.congr_fun h (punctureClass 0)).symm.trans halfTurnMove_hom_apply
  punctureClass_mul_ne (show (0 : Fin 2) ≠ 1 by decide) (by rw [h01])

end Surface

end
