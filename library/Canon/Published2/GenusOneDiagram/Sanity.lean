/-
Tests for the pointed Heegaard diagrams of genus one.
-/
import Canon.FloerAnalysis.Diagram.Sanity
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCross
import Canon.Lemmas.FloerAnalysis.Grid.CliffordCrossing
import Canon.Lemmas.FloerAnalysis.INV.SurfaceCopy
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.HeegaardFloer.CliffordFrame
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Models.FloerAnalysis.SphereCircleFingerData
import Canon.Published2.GenusOneDiagram
import Canon.Published3.Topology.CliffordTorus.Sanity

/-!
# Tests for the pointed Heegaard diagrams of genus one

* The diagram `sphere` is a diagram of the three-sphere.  It has one generator and is admissible.
* The diagrams `parallel` and `bigon` are diagrams of `S² × S¹`.  The first has no generator and is
  not admissible; the second has two generators and is admissible.
* In both the circle `β` is isotopic to `α`, in `bigon` by an isotopy off the basepoint.
-/

namespace Published2.GenusOneDiagram.Sanity

open FloerAnalysis HeegaardFloer Set Topology
open scoped Manifold ContDiff Real

variable {a b : Circle} {p : AngleTorus}

/-! ### The three-sphere -/

/-- The diagram of the three-sphere has one generator. -/
theorem card_generator_sphere (ha : p.1 ≠ a) (hb : p.2 ≠ b) :
    Nat.card (sphere a b p ha hb).Generator = 1 := by
  refine DiagramSanity.card_eq (range ∘ TorusCircles.meridianCurve b)
    (range ∘ TorusCircles.longitudeCurve a) (Set.ncard_eq_one.2 ⟨AngleTorus.mk a b, ?_⟩)
  ext q
  exact ⟨fun h => Prod.ext (TorusCircles.mem_range_longitudeCurve.1 h.2)
    (TorusCircles.mem_range_meridianCurve.1 h.1), fun h => h ▸ ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩⟩

/-- The diagram of the three-sphere is admissible. -/
theorem isAdmissible_sphere (ha : p.1 ≠ a) (hb : p.2 ≠ b) : (sphere a b p ha hb).IsAdmissible :=
  TorusCross.isAdmissibleDiagram_cross ha hb (mem_range_self (0 : Fin 1))

/-- On the Clifford torus the diagram `sphere` is a Heegaard diagram of the three-sphere. -/
theorem isDiagramOf_sphere (ha : p.1 ≠ a) (hb : p.2 ≠ b) :
    (sphere a b p ha hb).IsDiagramOf (Manifold.sphereOrientation 3) := by
  obtain ⟨ι, hc⟩ : ∃ ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2] :=
    ⟨_, Published3.CliffordTorusSanity.coe_torusMap⟩
  obtain ⟨hι, hr⟩ := isEmbedding_and_range_of_coe_eq hc
  have hs := AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hc
  have hd := Manifold3.isHeegaardDiagram_clifford_sphere b a
    (α := fun i => ι ∘ TorusCircles.meridianCurve b i)
    (β := fun i => ι ∘ TorusCircles.longitudeCurve a i)
    (fun _ _ => hc _ _) fun _ _ => hc _ _
  have hp := Manifold3.isPointedHeegaardDiagram_one_iff
    (w := fun _ => ι p) |>.2 ⟨hd, fun q hq => ?_, ?_⟩
  · refine ⟨_, _, ι, hp, ⟨hd.isHeegaardSplitting, hι, hs.1, hs.2, hr,
        fun c c' s t ε hv hv' h => pos_of_isHeegaardCrossing_clifford hc hv hv' h⟩,
      fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2 (fun _ => rfl)
        (hd.lower_isEmbedding i).injective (AngleTorus.contMDiff_fst _) fun s => ?_,
      fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2 (fun _ => rfl)
        (hd.upper_isEmbedding i).injective (AngleTorus.contMDiff_snd _) fun t => ?_,
      fun i j s t h => ?_⟩
    · exact (AngleTorus.deriv_chartAt_fst _ s).trans_ne one_ne_zero
    · exact (AngleTorus.deriv_chartAt_snd _ t).trans_ne Complex.I_ne_zero
    · obtain rfl : s = a := congrArg Prod.fst (hι.injective h)
      obtain rfl : b = t := congrArg Prod.snd (hι.injective h)
      have hl : (fun u => ι (AngleTorus.mk u b)) = Manifold3.cliffordLower b :=
        funext fun u => Subtype.ext ((hc u b).trans (Manifold3.coe_cliffordLower b u).symm)
      have hu : (fun u => ι (AngleTorus.mk s u)) = Manifold3.cliffordUpper s :=
        funext fun u => Subtype.ext ((hc s u).trans (Manifold3.coe_cliffordUpper s u).symm)
      refine ⟨1, ?_⟩
      show Manifold3.IsHeegaardCrossing _ _ _ (fun u => ι (AngleTorus.mk u b))
        (fun u => ι (AngleTorus.mk s u)) s b 1
      rw [hl, hu]
      exact Grid.isHeegaardCrossing_cliffordLower_cliffordUpper b s
  · rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_inter hι.injective] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨c, h⟩ := MOV.exists_isCrossingChart_of_crosses
      (Diag.isCurveFamily_of_isSmoothEmbedding (TorusCircles.isSmoothEmbedding_meridianCurve b)
        Subsingleton.pairwise)
      (Diag.isCurveFamily_of_isSmoothEmbedding (TorusCircles.isSmoothEmbedding_longitudeCurve a)
        Subsingleton.pairwise) (fun i j s t _ => TorusCircles.velocity_cross b a i j s t) hq
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← hr, ← image_univ]
    exact ⟨_, h.imageChart hι⟩
  · rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_union]
    refine ⟨hr ▸ mem_range_self p, fun h => ?_⟩
    exact (hι.injective.mem_set_image.1 h).elim (fun h => hb (TorusCircles.mem_meridian.1 h))
      fun h => ha (TorusCircles.mem_longitude.1 h)

/-! ### Generators, admissibility and isotopies for `S² × S¹` -/

/-- Two points `a` and `b` cut the circle into two arcs: a continuous function that vanishes only
there takes both signs. -/
private theorem exists_sides (hab : a ≠ b) : ∃ f : Circle → ℝ, Continuous f ∧
    (∀ u, f u = 0 ↔ u = a ∨ u = b) ∧ (∃ u, 0 < f u) ∧ ∃ u, f u < 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, b = e * a := ⟨b / a, by simp⟩
  have he : e ≠ 1 := fun h => hab (by rw [h, one_mul])
  have hn : ∀ v : Circle, (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 = 1 := fun v => by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe v
  have h1 : ∀ v : Circle, v ≠ 1 → (v : ℂ).re < 1 := fun v hv => by
    refine lt_of_le_of_ne (by nlinarith [hn v, sq_nonneg (v : ℂ).im]) fun h => hv ?_
    refine Circle.ext (Complex.ext (by simpa using h) ?_)
    have := hn v
    rw [h] at this
    simpa using this
  set x := (e : ℂ).re
  set y := (e : ℂ).im
  have hx : x < 1 := h1 e he
  have hxy : x ^ 2 + y ^ 2 = 1 := hn e
  let g : Circle → ℝ := fun v => (x - 1) * (v : ℂ).im - y * ((v : ℂ).re - 1)
  have hg : Continuous g := by fun_prop
  have hd : 0 < √(2 - 2 * x) := Real.sqrt_pos.2 (by linarith)
  have hd2 : √(2 - 2 * x) ^ 2 = 2 - 2 * x := Real.sq_sqrt (by linarith)
  have hyd : |y| < √(2 - 2 * x) := abs_lt_of_sq_lt_sq (by rw [hd2]; nlinarith) hd.le
  set d := √(2 - 2 * x)
  have hm : ‖(⟨-y / d, (x - 1) / d⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    field_simp
    linarith
  let n : Circle := ⟨⟨-y / d, (x - 1) / d⟩, mem_sphere_zero_iff_norm.2 hm⟩
  have hgn : g n = d + y := by
    show (x - 1) * ((x - 1) / d) - y * (-y / d - 1) = d + y
    field_simp
    linarith
  have hgn' : g (-n) = -d + y := by
    show (x - 1) * (-((x - 1) / d)) - y * (-(-y / d) - 1) = -d + y
    field_simp
    linarith
  rw [abs_lt] at hyd
  refine ⟨fun u => g (u / a), hg.comp (continuous_id.div_const a), fun u => ⟨fun hu => ?_, ?_⟩,
    ⟨n * a, ?_⟩, ⟨-n * a, ?_⟩⟩
  rotate_left
  · rintro (rfl | rfl)
    · show (x - 1) * ((u / u : Circle) : ℂ).im - y * (((u / u : Circle) : ℂ).re - 1) = 0
      simp
    · show g (e * a / a) = 0
      rw [mul_div_cancel_right]
      exact sub_eq_zero.2 (mul_comm _ _)
  · show 0 < g (n * a / a)
    rw [mul_div_cancel_right, hgn]
    linarith
  · show g (-n * a / a) < 0
    rw [mul_div_cancel_right, hgn']
    linarith
  by_cases hv : u / a = 1
  · exact Or.inl (div_eq_one.1 hv)
  · refine Or.inr (div_eq_iff_eq_mul.1 ?_)
    have hr := h1 _ hv
    have hq := hn (u / a)
    have hu' : (x - 1) * ((u / a : Circle) : ℂ).im = y * (((u / a : Circle) : ℂ).re - 1) :=
      sub_eq_zero.1 hu
    generalize (u / a : Circle) = v at hr hq hu'
    have e1 : (v : ℂ).re = x := by
      have h2 : (1 - x) * (1 - (v : ℂ).re) * (((v : ℂ).re - x) * 2) = 0 := by
        linear_combination ((x - 1) * (v : ℂ).im + y * ((v : ℂ).re - 1)) * hu' -
          (x - 1) ^ 2 * hq + ((v : ℂ).re - 1) ^ 2 * hxy
      rcases mul_eq_zero.1 h2 with h | h
      · nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hr)]
      · linarith
    refine Circle.ext (Complex.ext e1 (mul_left_cancel₀ (sub_ne_zero.2 hx.ne) ?_))
    rw [hu', e1, mul_comm]

/-- Two parallel circles have no common point. -/
theorem card_generator_parallel (hab : a ≠ b) (ha : p.1 ≠ a) (hb : p.1 ≠ b) :
    Nat.card (parallel a b p hab ha hb).Generator = 0 := by
  refine DiagramSanity.card_eq (range ∘ TorusCircles.longitudeCurve a)
    (range ∘ TorusCircles.longitudeCurve b) ?_
  have h : (range ∘ TorusCircles.longitudeCurve a) 0 ∩ (range ∘ TorusCircles.longitudeCurve b) 0 =
      ∅ := Set.eq_empty_of_forall_notMem fun q hq => hab
    ((TorusCircles.mem_range_longitudeCurve.1 hq.1).symm.trans
      (TorusCircles.mem_range_longitudeCurve.1 hq.2))
  rw [h, Set.ncard_empty]

/-- The diagram with parallel circles is not admissible. -/
theorem not_isAdmissible_parallel (hab : a ≠ b) (ha : p.1 ≠ a) (hb : p.1 ≠ b) :
    ¬ (parallel a b p hab ha hb).IsAdmissible := by
  intro h
  have h' : Manifold3.IsAdmissibleDiagram univ (TorusCircles.longitudeCurve a)
    (TorusCircles.longitudeCurve b) (range fun _ : Fin 1 => p) := h
  obtain ⟨f, hf, hf0, ⟨u, hu⟩, v, hv⟩ := exists_sides hab
  -- every point off the circles is on the side of the basepoint
  have key : ∀ y, f y ≠ 0 → 0 < f y * f p.1 := fun y hy => by
    set C := univ \ (Manifold3.circleSet (TorusCircles.longitudeCurve a) ∪
      Manifold3.circleSet (TorusCircles.longitudeCurve b)) with hC
    have hmem : ∀ q : AngleTorus, q ∈ C ↔ f q.1 ≠ 0 := fun q => by
      rw [hC, mem_sdiff, mem_union, TorusCircles.mem_longitude, TorusCircles.mem_longitude, Ne, hf0]
      simp
    have hq : AngleTorus.mk y 1 ∈ C := (hmem _).2 hy
    obtain ⟨_, hc, _, rfl⟩ := not_disjoint_iff.1 (h'.not_disjoint_of_inter_eq_empty
      (Set.eq_empty_of_forall_notMem fun q hq => hab ((TorusCircles.mem_longitude.1 hq.1).symm.trans
        (TorusCircles.mem_longitude.1 hq.2))) hq)
    have ho := (isPreconnected_connectedComponentIn.image (s := connectedComponentIn C
      (AngleTorus.mk y 1)) (fun q : AngleTorus => f q.1)
      (hf.comp AngleTorus.continuous_fst).continuousOn).ordConnected
    by_contra hle
    obtain ⟨q, hqC, hq0⟩ := ho.uIcc_subset ⟨_, mem_connectedComponentIn hq, rfl⟩ ⟨p, hc, rfl⟩
      (show (0 : ℝ) ∈ uIcc (f y) (f p.1) from by
        rw [mem_uIcc]
        rcases mul_nonpos_iff.1 (not_lt.1 hle) with h | h
        exacts [Or.inr h.symm, Or.inl h])
    exact (hmem q).1 (connectedComponentIn_subset _ _ hqC) hq0
  linarith [pos_of_mul_pos_right (key u hu.ne') hu.le,
    neg_of_mul_pos_right (key v hv.ne) hv.le]

/-- The diagram `bigon` has two generators, at `(0, 0)` and `(0, π)`. -/
theorem card_generator_bigon (hp : ∀ t ∈ Icc (0 : ℝ) 1, p.1 ≠ Circle.exp (t * (p.2 : ℂ).im)) :
    Nat.card (bigon p hp).Generator = 2 :=
  DiagramSanity.card_generator_bigonDiagram

/-- The diagram `bigon` is admissible. -/
theorem isAdmissible_bigon (hp : ∀ t ∈ Icc (0 : ℝ) 1, p.1 ≠ Circle.exp (t * (p.2 : ℂ).im)) :
    (bigon p hp).IsAdmissible := by
  -- the basepoint is in neither bigon
  have key : ∀ t ∈ Icc (0 : ℝ) 1, TorusBigon.angle p ≠ t * TorusBigon.height p := fun t ht h =>
    hp t ht (by rw [← Circle.exp_arg p.1]; exact congrArg Circle.exp h)
  have hw : TorusBigon.weight p = 0 := by
    unfold TorusBigon.weight
    by_cases h0 : 0 < TorusBigon.angle p
    · have h1 : TorusBigon.height p < TorusBigon.angle p := by
        by_contra h1
        have h2 := h0.trans_le (not_lt.1 h1)
        exact key _ ⟨div_nonneg h0.le h2.le, (div_le_one h2).2 (not_lt.1 h1)⟩
          (div_mul_cancel₀ _ h2.ne').symm
      simp [h0, h1]
    · have h1 : ¬ TorusBigon.height p < TorusBigon.angle p := fun h1 => by
        have h2 := h1.trans_le (not_lt.1 h0)
        exact key _ ⟨div_nonneg_of_nonpos (not_lt.1 h0) h2.le, (div_le_one_of_neg h2).2 h1.le⟩
          (div_mul_cancel₀ _ h2.ne).symm
      simp [h0, h1]
  have hC : p ∈ univ \ (Manifold3.circleSet TorusBigon.lowerCurve ∪
      Manifold3.circleSet TorusBigon.upperCurve) := by
    refine ⟨mem_univ _, ?_⟩
    rintro (h | h)
    · exact key 0 ⟨le_rfl, zero_le_one⟩ (by rw [zero_mul]; exact TorusBigon.mem_circleSet_lower.1 h)
    · exact key 1 ⟨zero_le_one, le_rfl⟩ (by rw [one_mul]; exact TorusBigon.mem_circleSet_upper.1 h)
  have h := TorusBigon.mem_connectedComponentIn hC
  rw [if_pos hw] at h
  intro φ hφ
  refine TorusBigon.isAdmissibleDiagram φ ⟨hφ.1, ?_, hφ.2.2⟩
  rintro _ rfl
  have hb : TorusBigon.basepoint ∈ connectedComponentIn (univ \
      (Manifold3.circleSet TorusBigon.lowerCurve ∪ Manifold3.circleSet TorusBigon.upperCurve)) p :=
    connectedComponentIn_eq h ▸
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
  exact (hφ.1 p hC _ hb).trans (hφ.2.1 p (mem_range_self (0 : Fin 1)))

/-- In `bigon` the circle `β` is a translate of `α` by an isotopy off the basepoint. -/
theorem isSmoothCircleIsotopy_bigon
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, p.1 ≠ Circle.exp (t * (p.2 : ℂ).im)) :
    IsSmoothCircleIsotopy {p} (bigon p hp).lower (bigon p hp).upper := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.1 * q.2.im :=
    contDiff_fst.mul (Complex.imCLM.contDiff.comp contDiff_snd)
  refine ⟨fun i q => TorusCross.graph (fun z => q.1 * z.im) i q.2,
    fun i => TorusCross.contMDiff_graph_family hg i, ?_, ?_, fun t ht =>
    ⟨fun i => ⟨TorusCross.isSmoothEmbedding_graph (hg.comp (contDiff_const.prodMk contDiff_id)) i,
      ?_⟩,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩⟩
  · simp only [zero_mul, TorusCross.graph, Circle.exp_zero]
    rfl
  · simp only [one_mul]
    rfl
  · rw [disjoint_singleton_right]
    rintro ⟨u, hu⟩
    obtain rfl : u = p.2 := congrArg Prod.snd hu
    exact hp t ht (congrArg Prod.fst hu).symm

/-- In `parallel` the circle `β` is a translate of `α` by an isotopy. -/
theorem isSmoothCircleIsotopy_parallel (hab : a ≠ b) (ha : p.1 ≠ a) (hb : p.1 ≠ b) :
    IsSmoothCircleIsotopy ∅ (parallel a b p hab ha hb).lower (parallel a b p hab ha hb).upper := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
      (a : ℂ).arg + q.1 * ((b : ℂ).arg - (a : ℂ).arg) :=
    contDiff_const.add (contDiff_fst.mul contDiff_const)
  refine ⟨fun i q =>
      TorusCross.graph (fun _ => (a : ℂ).arg + q.1 * ((b : ℂ).arg - (a : ℂ).arg)) i q.2,
    fun i => TorusCross.contMDiff_graph_family hg i, ?_, ?_, fun t ht =>
    ⟨fun i => ⟨TorusCross.isSmoothEmbedding_graph
      (g := fun _ => (a : ℂ).arg + t * ((b : ℂ).arg - (a : ℂ).arg)) contDiff_const i,
        disjoint_empty _⟩,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩⟩
  · simp only [zero_mul, add_zero, TorusCross.graph, Circle.exp_arg]
    rfl
  · simp only [one_mul, add_sub_cancel, TorusCross.graph, Circle.exp_arg]
    rfl

/-! ### The diagrams of `S² × S¹` -/

/-- A map of the torus that is multiplication by a complex number in the plane is holomorphic. -/
private theorem contMDiff_of_proj {F : AngleTorus → AngleTorus} (c d : ℂ)
    (h : ∀ z, F (AngleTorus.proj z) = AngleTorus.proj (c * z + d)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ F := fun q => by
  have hF : F =ᶠ[𝓝 q] fun q' => AngleTorus.proj (c * (chartAt ℂ q q' +
      (((q.1 : ℂ).arg : ℂ) + ((q.2 : ℂ).arg : ℂ) * Complex.I)) + d) := by
    filter_upwards [(chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)] with q' hq'
    rw [← h, ← AngleTorus.chart_symm_eq_proj]
    exact congrArg F ((chartAt ℂ q).left_inv hq').symm
  have hproj : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ AngleTorus.proj := fun z => by
    rw [contMDiffAt_iff]
    refine ⟨AngleTorus.continuous_proj.continuousAt, ?_⟩
    obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (AngleTorus.proj z) z
      (mem_chart_source ℂ _)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, modelWithCornersSelf_coe, range_id, id]
    exact ((contDiffAt_id.add (contDiffAt_const (c := c))).congr_of_eventuallyEq
      hc).contDiffWithinAt
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hF
  exact (hproj _).comp q ((((contDiff_const.mul (contDiff_id.add contDiff_const)).add
    contDiff_const).contMDiff _).comp q (contMDiffAt_extChartAt (I := 𝓘(ℂ))))

/-- The torus turned by a quarter. -/
private noncomputable def quarterTurn : AngleTorus ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AngleTorus where
  toFun q := AngleTorus.mk (q.2 * Circle.exp π) q.1⁻¹
  invFun q := AngleTorus.mk q.2⁻¹ (q.1 * (Circle.exp π)⁻¹)
  left_inv q := Prod.ext (inv_inv _) (mul_inv_cancel_right _ _)
  right_inv q := Prod.ext (inv_mul_cancel_right _ _) (inv_inv _)
  contMDiff_toFun := contMDiff_of_proj (-Complex.I) π fun z => by
    show AngleTorus.mk (Circle.exp z.im * Circle.exp π) (Circle.exp z.re)⁻¹ = _
    simp [AngleTorus.proj, Circle.exp_add, Circle.exp_neg]
  contMDiff_invFun := contMDiff_of_proj Complex.I (-(π * Complex.I)) fun z => by
    show AngleTorus.mk (Circle.exp z.im)⁻¹ (Circle.exp z.re * (Circle.exp π)⁻¹) = _
    simp [AngleTorus.proj, Circle.exp_add, Circle.exp_neg]

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The torus of two angles as the common boundary of the two solid tori of `S² × S¹`: the first
angle goes along the circle and the second along the equator of the sphere. -/
private theorem inclusion_quarterTurn (q : AngleTorus) :
    SphereCircleFinger.inclusion (quarterTurn q) = Manifold3.SphereCircle.equator q.1 q.2 := by
  show Manifold3.SphereCircle.equator q.1⁻¹⁻¹ (q.2 * Circle.exp π * Circle.exp π) = _
  rw [inv_inv, mul_assoc, SphereCircleFinger.half_mul_half, mul_one]

/-- The diagram `bigon` is a Heegaard diagram of `S² × S¹`. -/
theorem isDiagramOf_bigon (hp : ∀ t ∈ Icc (0 : ℝ) 1, p.1 ≠ Circle.exp (t * (p.2 : ℂ).im)) :
    (bigon p hp).IsDiagramOf SphereCircleModel.orientation := by
  have hm := Manifold3.SphereCircle.equator_mem p.1 p.2
  have hz : SphereCircleFinger.inclusion (quarterTurn p) ∈
      (Manifold3.SphereCircle.lower ∩ Manifold3.SphereCircle.upper) \
      (Manifold3.circleSet SphereCircleFinger.lowerCircle ∪
        Manifold3.circleSet SphereCircleFinger.upperCircle) := by
    rw [inclusion_quarterTurn]
    refine ⟨hm, ?_⟩
    rintro (h | h)
    · refine hp 0 ⟨le_rfl, zero_le_one⟩ ?_
      rw [zero_mul, Circle.exp_zero]
      exact (SphereCircleFinger.mem_lowerCircle hm).1 h
    · refine hp 1 ⟨zero_le_one, le_rfl⟩ ?_
      rw [one_mul, ← SphereCircleFinger.height_equator p.1 p.2]
      exact (SphereCircleFinger.mem_upperCircle hm).1 h
  have h := INV.isComplexHeegaardDiagram_comp quarterTurn
    (SphereCircleFinger.isComplexHeegaardDiagram hz)
  have hl : (fun i => SphereCircleFinger.inclusion ∘ SphereCircleFinger.lowerCurve i) =
      fun i => (SphereCircleFinger.inclusion ∘ quarterTurn) ∘ TorusBigon.lowerCurve i :=
    funext fun i => (SphereCircleFinger.inclusion_comp_lowerCurve i).trans
      (funext fun u => (inclusion_quarterTurn (AngleTorus.mk 1 u)).symm)
  have hu : (fun i => SphereCircleFinger.inclusion ∘ SphereCircleFinger.upperCurve i) =
      fun i => (SphereCircleFinger.inclusion ∘ quarterTurn) ∘ TorusBigon.upperCurve i :=
    funext fun i => (SphereCircleFinger.inclusion_comp_upperCurve i).trans (funext fun u =>
      (inclusion_quarterTurn (AngleTorus.mk (Circle.exp (u : ℂ).im) u)).symm)
  rw [hl, hu] at h
  exact ⟨_, _, _, h⟩

/-- The diagram `parallel` is a Heegaard diagram of `S² × S¹`. -/
theorem isDiagramOf_parallel (hab : a ≠ b) (ha : p.1 ≠ a) (hb : p.1 ≠ b) :
    (parallel a b p hab ha hb).IsDiagramOf SphereCircleModel.orientation := by
  have hs := INV.isSurfaceComplexStructure_comp quarterTurn
    SphereCircleFinger.isSurfaceComplexStructure
  have hc : ∀ (c : Circle) (i : Fin 1), (SphereCircleFinger.inclusion ∘ quarterTurn) ∘
      TorusCircles.longitudeCurve c i = Manifold3.SphereCircle.equator c := fun c i =>
    funext fun u => inclusion_quarterTurn _
  have he : ∀ (c : Circle) (i : Fin 1), Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞
      ((SphereCircleFinger.inclusion ∘ quarterTurn) ∘ TorusCircles.longitudeCurve c i) := fun c i =>
    SmoothEmbedding.isSmoothEmbedding_comp_circle hs.contMDiff hs.injective_mfderiv
      (fun _ => rfl) (by rw [hc]; exact Manifold3.SphereCircle.equator_injective c)
      (AngleTorus.contMDiff_snd c) fun t =>
        (AngleTorus.deriv_chartAt_snd c t).trans_ne Complex.I_ne_zero
  refine ⟨_, _, SphereCircleFinger.inclusion ∘ quarterTurn, ?_, hs, he a, he b, fun i j s t h => ?_⟩
  · have h := Manifold3.SphereCircle.isPointedHeegaardDiagram_equator hab ha.symm hb.symm p.2
    rw [← show (fun i => (SphereCircleFinger.inclusion ∘ quarterTurn) ∘
          TorusCircles.longitudeCurve a i) = fun _ => Manifold3.SphereCircle.equator a from
        funext (hc a),
      ← show (fun i => (SphereCircleFinger.inclusion ∘ quarterTurn) ∘
          TorusCircles.longitudeCurve b i) = fun _ => Manifold3.SphereCircle.equator b from
        funext (hc b), ← inclusion_quarterTurn p] at h
    exact h
  · exact (hab (congrArg Prod.fst (hs.isEmbedding.injective h))).elim

end Published2.GenusOneDiagram.Sanity
