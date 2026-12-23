/-
Surfaces of every type exist; the one-holed torus and the punctured disc.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.StandardModel
import Canon.Surface.Basic.Witnesses.Invariants
import Canon.Surface.Basic.Witnesses.TorusNotSphere

/-!
# Surfaces of every type `(g, n, p)`

For all `g`, `n` and `p` the standard surface of genus `g` contains `n` open discs with pairwise
disjoint closures and `p` further points off the closed discs; what is left after removing them is
a subspace of `ℝ³` of type `(g, n, p)`.  More generally, removing open discs and points from any
closed surface of genus `g` gives a surface of genus `g`, and the torus `Circle × Circle` minus an
explicit open disc is a surface of type `(1, 1, 0)`.

* `Surface.exists_isOfType`: for all `g`, `n`, `p` some subset of `Surface.standard g` has type
  `(g, n, p)`.
* `Surface.IsOfType.compl_discs`: in a space of type `(g, 0, 0)`, the complement of `n` open
  discs with pairwise disjoint closures and of `p` points off the closed discs has type
  `(g, n, p)`.
* `Surface.isOfType_oneHoledTorus`: the set of points `(z, w)` of the torus with
  `Re z + Re w + 3 Re z Re w ≤ 1` has type `(1, 1, 0)`.
* `Surface.IsOfType.compl_finset_of_isPlanarAt`: removing finitely many interior points from a
  surface of type `(g, n, p)` adds as many punctures.
* `Surface.isOfType_puncturedDisc`: the closed unit disc minus its centre has type `(0, 1, 1)`.
-/

open Topology Set Complex

namespace Surface

/-- For all `g`, `n` and `p` there is a surface of genus `g` with `n` boundary circles and `p`
punctures: a subset of the standard surface of genus `g`. -/
theorem exists_isOfType (g n p : ℕ) : ∃ A : Set (standard g), IsOfType A g n p := by
  have hx : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standard g := by simp [standard]
  obtain ⟨D, P, hD, hdisj, hDP, hP⟩ :=
    exists_discs_points (show IsPlanarAt (⟨_, hx⟩ : standard g) from
      StandardModel.exists_chart g ⟨_, hx⟩) n p
  exact ⟨_, D, P, hD, hdisj, hDP, hP, ⟨Homeomorph.refl _⟩⟩

/-- Removing open discs and points from a closed surface: if `M` is a closed surface of genus
`g`, the maps `D j` are open embeddings of the plane into `M` whose closed unit discs are pairwise
disjoint, and `P` is a finite set of points off these closed discs, then the complement of the
open unit discs and of `P` is a surface of genus `g` with as many boundary circles as discs and as
many punctures as points of `P`. -/
theorem IsOfType.compl_discs {M : Type*} [TopologicalSpace M] {g n : ℕ} (h : IsOfType M g 0 0)
    (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1))
    (P : Finset M) (hDP : ∀ j, Disjoint (D j '' Metric.closedBall 0 1) (P : Set M)) :
    IsOfType ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set M))ᶜ g n P.card := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_standard
  have himg : (⋃ j, (fun x => e (D j x)) '' Metric.ball 0 1) ∪
      ((P.map e.toEquiv.toEmbedding : Finset (standard g)) : Set (standard g)) =
      e '' ((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set M)) := by
    rw [Finset.coe_map, image_union, image_iUnion]
    congr 1
    refine iUnion_congr fun j => ?_
    rw [image_image]
  refine ⟨fun j x => e (D j x), P.map e.toEquiv.toEmbedding,
    fun j => e.isOpenEmbedding.comp (hD j), fun i j hij => ?_, fun j => ?_, Finset.card_map _,
    ⟨e.subtype fun x => ?_⟩⟩
  · have h1 : ∀ k, (fun x => e (D k x)) '' Metric.closedBall 0 1 =
        e '' (D k '' Metric.closedBall 0 1) := fun k => (image_image _ _ _).symm
    change Disjoint ((fun x => e (D i x)) '' Metric.closedBall 0 1)
      ((fun x => e (D j x)) '' Metric.closedBall 0 1)
    rw [h1, h1]
    exact (disjoint_image_iff e.injective).2 (hdisj hij)
  · have h1 : (fun x => e (D j x)) '' Metric.closedBall 0 1 =
        e '' (D j '' Metric.closedBall 0 1) := (image_image _ _ _).symm
    rw [h1, Finset.coe_map]
    exact (disjoint_image_iff e.injective).2 (hDP j)
  · rw [himg, mem_compl_iff, mem_compl_iff, e.injective.mem_set_image]

/-- The point of the unit circle with real part `(1 - t²) / (1 + t²)` and imaginary part
`2 t / (1 + t²)`: the inverse of the stereographic projection from `-1`. -/
noncomputable def circleChart (t : ℝ) : Circle :=
  ⟨(((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) + ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) * I, by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    field_simp
    ring⟩

/-- The real part of `Surface.circleChart t`. -/
theorem circleChart_re (t : ℝ) : (circleChart t : ℂ).re = (1 - t ^ 2) / (1 + t ^ 2) := by
  change ((((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) +
    ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) * I).re = _
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]

/-- The imaginary part of `Surface.circleChart t`. -/
theorem circleChart_im (t : ℝ) : (circleChart t : ℂ).im = 2 * t / (1 + t ^ 2) := by
  change ((((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) +
    ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) * I).im = _
  simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add,
    add_zero]

/-- The map `Surface.circleChart` is a homeomorphism from the real line onto the unit circle
minus the point `-1`; its inverse is `z ↦ Im z / (1 + Re z)`. -/
noncomputable def circleChartHomeomorph : ℝ ≃ₜ {z : Circle // 1 + (z : ℂ).re ≠ 0} where
  toFun t := ⟨circleChart t, by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [circleChart_re]
    have : 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity⟩
  invFun z := (z.1 : ℂ).im / (1 + (z.1 : ℂ).re)
  left_inv t := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    change (circleChart t : ℂ).im / (1 + (circleChart t : ℂ).re) = t
    rw [circleChart_re, circleChart_im]
    field_simp
    ring
  right_inv z := by
    obtain ⟨z, hz⟩ := z
    have h1 := circle_re_sq_add_im_sq z
    have hden : 1 + ((z : ℂ).im / (1 + (z : ℂ).re)) ^ 2 = 2 / (1 + (z : ℂ).re) := by
      field_simp
      nlinarith [h1]
    apply Subtype.ext
    apply Subtype.ext
    apply Complex.ext
    · change (circleChart ((z : ℂ).im / (1 + (z : ℂ).re)) : ℂ).re = (z : ℂ).re
      rw [circleChart_re, hden]
      field_simp
      nlinarith [h1]
    · change (circleChart ((z : ℂ).im / (1 + (z : ℂ).re)) : ℂ).im = (z : ℂ).im
      rw [circleChart_im, hden]
      field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
    fun_prop (disch := exact h _)
  continuous_invFun := by
    have h1 : Continuous fun z : {z : Circle // 1 + (z : ℂ).re ≠ 0} => ((z.1 : Circle) : ℂ) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (Complex.continuous_im.comp h1).div (continuous_const.add (Complex.continuous_re.comp h1))
      fun z => z.2

/-- The map `Surface.circleChart` is an open embedding of the real line into the unit circle. -/
theorem isOpenEmbedding_circleChart : IsOpenEmbedding circleChart := by
  have hopen : IsOpen {z : Circle | 1 + (z : ℂ).re ≠ 0} := by
    have hc : Continuous fun z : Circle => 1 + (z : ℂ).re :=
      continuous_const.add (Complex.continuous_re.comp continuous_subtype_val)
    exact isOpen_ne.preimage hc
  exact hopen.isOpenEmbedding_subtypeVal.comp circleChartHomeomorph.isOpenEmbedding

/-- The chart `(s, t) ↦ (circleChart s, circleChart t)` of the torus around the point
`(1, 1)`. -/
noncomputable def torusChart (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (circleChart (v 0), circleChart (v 1))

/-- The chart `Surface.torusChart` is an open embedding of the plane into the torus. -/
theorem isOpenEmbedding_torusChart : IsOpenEmbedding torusChart :=
  ((isOpenEmbedding_circleChart.prodMap isOpenEmbedding_circleChart).comp
    (Homeomorph.piFinTwo fun _ => ℝ).isOpenEmbedding).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isOpenEmbedding

/-- The image of the open unit disc under `Surface.torusChart` is the set of points `(z, w)` of
the torus with `Re z + Re w + 3 Re z Re w > 1`. -/
theorem image_torusChart_ball :
    torusChart '' Metric.ball 0 1 =
      {p : Circle × Circle |
        1 < (p.1 : ℂ).re + (p.2 : ℂ).re + 3 * (p.1 : ℂ).re * (p.2 : ℂ).re} := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv1 : v 0 ^ 2 + v 1 ^ 2 < 1 := by
      have h := mem_ball_zero_iff.1 hv
      have h2 : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h2
    have h0 : 0 < 1 + v 0 ^ 2 := by positivity
    have h1 : 0 < 1 + v 1 ^ 2 := by positivity
    change 1 < (circleChart (v 0) : ℂ).re + (circleChart (v 1) : ℂ).re +
      3 * (circleChart (v 0) : ℂ).re * (circleChart (v 1) : ℂ).re
    rw [circleChart_re, circleChart_re]
    have key : (1 - v 0 ^ 2) / (1 + v 0 ^ 2) + (1 - v 1 ^ 2) / (1 + v 1 ^ 2) +
        3 * ((1 - v 0 ^ 2) / (1 + v 0 ^ 2)) * ((1 - v 1 ^ 2) / (1 + v 1 ^ 2)) - 1 =
        4 * (1 - v 0 ^ 2 - v 1 ^ 2) / ((1 + v 0 ^ 2) * (1 + v 1 ^ 2)) := by
      field_simp
      ring
    have hpos : 0 < 4 * (1 - v 0 ^ 2 - v 1 ^ 2) / ((1 + v 0 ^ 2) * (1 + v 1 ^ 2)) := by
      apply div_pos
      · linarith
      · positivity
    linarith
  · intro hp
    obtain ⟨z, w⟩ := p
    have hp' : 1 < (z : ℂ).re + (w : ℂ).re + 3 * (z : ℂ).re * (w : ℂ).re := hp
    have hz := circle_re_mem z
    have hw := circle_re_mem w
    have hz1 : 0 < 1 + (z : ℂ).re := by
      rcases hz.1.eq_or_lt with h | h
      · exfalso
        rw [← h] at hp'
        linarith [hw.1]
      · linarith
    have hw1 : 0 < 1 + (w : ℂ).re := by
      rcases hw.1.eq_or_lt with h | h
      · exfalso
        rw [← h] at hp'
        linarith [hz.1]
      · linarith
    have hzz := circle_re_sq_add_im_sq z
    have hww := circle_re_sq_add_im_sq w
    refine ⟨!₂[(z : ℂ).im / (1 + (z : ℂ).re), (w : ℂ).im / (1 + (w : ℂ).re)], ?_, ?_⟩
    · rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 : ((z : ℂ).im / (1 + (z : ℂ).re)) ^ 2 =
          (1 - (z : ℂ).re) / (1 + (z : ℂ).re) := by
        field_simp
        nlinarith [hzz]
      have e2 : ((w : ℂ).im / (1 + (w : ℂ).re)) ^ 2 =
          (1 - (w : ℂ).re) / (1 + (w : ℂ).re) := by
        field_simp
        nlinarith [hww]
      rw [e1, e2, div_add_div _ _ hz1.ne' hw1.ne', div_lt_one (mul_pos hz1 hw1)]
      nlinarith
    · have ez := congrArg Subtype.val (circleChartHomeomorph.right_inv ⟨z, hz1.ne'⟩)
      have ew := congrArg Subtype.val (circleChartHomeomorph.right_inv ⟨w, hw1.ne'⟩)
      exact Prod.ext ez ew

/-- **The one-holed torus.**  The torus `Circle × Circle` minus the open disc
`Re z + Re w + 3 Re z Re w > 1` around the point `(1, 1)` is a surface of genus one with one
boundary circle and no punctures. -/
theorem isOfType_oneHoledTorus :
    IsOfType ↥{p : Circle × Circle |
      (p.1 : ℂ).re + (p.2 : ℂ).re + 3 * (p.1 : ℂ).re * (p.2 : ℂ).re ≤ 1} 1 1 0 := by
  have h : IsOfType ↥((⋃ _ : Fin 1, torusChart '' Metric.ball 0 1) ∪
      ((∅ : Finset (Circle × Circle)) : Set (Circle × Circle)))ᶜ 1 1 0 :=
    isOfType_torus.compl_discs (fun _ : Fin 1 => torusChart)
      (fun _ => isOpenEmbedding_torusChart) (Subsingleton.pairwise) ∅ (fun _ => by simp)
  have hset : ((⋃ _ : Fin 1, torusChart '' Metric.ball 0 1) ∪
      ((∅ : Finset (Circle × Circle)) : Set (Circle × Circle)))ᶜ =
      {p : Circle × Circle |
        (p.1 : ℂ).re + (p.2 : ℂ).re + 3 * (p.1 : ℂ).re * (p.2 : ℂ).re ≤ 1} := by
    rw [Finset.coe_empty, union_empty, iUnion_const, image_torusChart_ball]
    ext p
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
  exact h.of_homeomorph (Homeomorph.setCongr hset)

variable {S : Type*} [TopologicalSpace S] {g n p : ℕ} in
/-- Removing interior points adds punctures: the complement of a finite set `V` of points of a
surface of type `(g, n, p)`, each with a neighbourhood homeomorphic to an open subset of the
plane, is a surface of type `(g, n, p + |V|)`. -/
theorem IsOfType.compl_finset_of_isPlanarAt (h : IsOfType S g n p) (V : Finset S)
    (hV : ∀ x ∈ V, IsPlanarAt x) : IsOfType {x : S // x ∉ V} g n (p + V.card) := by
  classical
  obtain ⟨D, P, hD, hpair, hdisj, hcard, ⟨e⟩⟩ := h
  have hU : ∀ x : S, ((e x : standard g)) ∉ P := fun x hx =>
    (e x).2 (Or.inr (Finset.mem_coe.2 hx))
  have hinj : Function.Injective fun x : S => (e x : standard g) :=
    Subtype.val_injective.comp e.injective
  -- the points of `V` go to points off the closed discs
  have hoff : ∀ x ∈ V, ∀ j, (e x : standard g) ∉ D j '' Metric.closedBall 0 1 := by
    rintro x hx j ⟨u, hu, hux⟩
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with hlt | heq
    · exact (e x).2 (Or.inl (mem_iUnion.2 ⟨j, u, mem_ball_zero_iff.2 hlt, hux⟩))
    · exact (not_isPlanarAt_compl_discs_iff D (P : Set (standard g)) (isPlanarAt_standard g)
        (fun j => (hD j).continuous) P.finite_toSet (e x)).2
        (mem_iUnion.2 ⟨j, u, mem_sphere_zero_iff_norm.2 heq, hux⟩)
        ((isPlanarAt_homeomorph_iff e).2 (hV x hx))
  refine ⟨D, P ∪ V.image (fun x => (e x : standard g)), hD, hpair, fun j => ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z hz hz'
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hz') with hP | hVz
    · exact Set.disjoint_left.1 (hdisj j) hz (Finset.mem_coe.2 hP)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hVz
      exact hoff x hx j hz
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hinj, hcard]
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz'
    exact hU x hz
  · have hmem : ∀ x : {x : S // x ∉ V}, ((e x.1 : standard g)) ∈
        ((⋃ j, D j '' Metric.ball 0 1) ∪
          ((P ∪ V.image (fun x => (e x : standard g)) : Finset (standard g)) :
            Set (standard g)))ᶜ := by
      rintro ⟨x, hx⟩ hmem
      rcases hmem with hmem | hmem
      · exact (e x).2 (Or.inl hmem)
      · rcases Finset.mem_union.1 (Finset.mem_coe.1 hmem) with hP | hV'
        · exact hU x hP
        · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hV'
          have hyx' : y = x := hinj hyx
          exact hx (hyx' ▸ hy)
    have hback : ∀ z : ↥((⋃ j, D j '' Metric.ball 0 1) ∪
        ((P ∪ V.image (fun x => (e x : standard g)) : Finset (standard g)) :
          Set (standard g)))ᶜ,
        (z : standard g) ∈ ((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ := by
      rintro ⟨z, hz⟩ hmem
      apply hz
      rcases hmem with hmem | hmem
      · exact Or.inl hmem
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hmem)))
    have hback' : ∀ z : ↥((⋃ j, D j '' Metric.ball 0 1) ∪
        ((P ∪ V.image (fun x => (e x : standard g)) : Finset (standard g)) :
          Set (standard g)))ᶜ, e.symm ⟨z, hback z⟩ ∉ V := by
      rintro ⟨z, hz⟩ hV'
      apply hz
      refine Or.inr (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨_, hV', ?_⟩)))
      simp
    refine ⟨⟨⟨fun x => ⟨(e x.1 : standard g), hmem x⟩, fun z => ⟨e.symm ⟨z, hback z⟩, hback' z⟩,
      ?_, ?_⟩, ?_, ?_⟩⟩
    · rintro ⟨x, hx⟩
      simp
    · rintro ⟨z, hz⟩
      simp
    · exact Continuous.subtype_mk
        (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)) _
    · exact Continuous.subtype_mk (e.symm.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _)) _

/-- **The punctured disc.** The closed unit disc of the plane minus its centre is a surface of
genus zero with one boundary circle and one puncture. -/
theorem isOfType_puncturedDisc :
    IsOfType ↥{x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} 0 1 1 := by
  classical
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hint : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [interior_closedBall _ one_ne_zero]
    exact Metric.mem_ball_self one_pos
  have hpl : IsPlanarAt (⟨0, h0⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    IsPlanarAt.of_mem_interior hint (isPlanarAt_euclideanSpace 0)
  have h := isOfType_closedBall_euclidean.compl_finset_of_isPlanarAt {⟨0, h0⟩}
    (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hpl)
  rw [Finset.card_singleton, zero_add] at h
  have hpos : ∀ y : {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 //
      x ∉ ({⟨0, h0⟩} : Finset (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))},
      0 < ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖ := fun y =>
    norm_pos_iff.2 fun hy => y.2 (Finset.mem_singleton.2 (Subtype.ext hy))
  have hne : ∀ x : ↥{x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖ ∧ ‖x‖ ≤ 1},
      (⟨x.1, mem_closedBall_zero_iff.2 x.2.2⟩ :
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∉
        ({⟨0, h0⟩} : Finset (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := fun x hx =>
    norm_pos_iff.1 x.2.1 (Subtype.ext_iff.1 (Finset.mem_singleton.1 hx))
  exact h.of_homeomorph
    { toFun := fun y => ⟨y.1.1, hpos y, mem_closedBall_zero_iff.1 y.1.2⟩
      invFun := fun x => ⟨⟨x.1, mem_closedBall_zero_iff.2 x.2.2⟩, hne x⟩
      left_inv := fun y => rfl
      right_inv := fun x => rfl
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }

end Surface
