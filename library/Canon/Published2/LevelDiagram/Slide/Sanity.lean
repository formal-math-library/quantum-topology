/-
Tests for handle slides of framed links given by embedded solid tori.
-/
import Canon.Kirby.BandSum.Sanity
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Links2.FramedLinks.BandSumMap
import Canon.Lemmas.Links2.LevelDiagram.StadiumTubes
import Canon.Published2.LevelDiagram.FramedLink.Sanity
import Canon.Published2.LevelDiagram.Slide

/-!
# Tests for handle slides of framed links given by embedded solid tori

* Of three unit circles side by side in a plane of `ℝ³`, the first is slid over the second: it
  becomes the stadium around both.
* The other circles are kept, the new circle runs along the old one and along the parallel of the
  other one, no circle is slid over itself, and no slide leaves the link as it was.
* The band lies in the three-manifold, misses the other circles, and does not pass between a circle
  and its parallel. The framing counts: the solid torus around the new circle cannot be turned.
* Embeddings carry slides to slides; so there are slides in the levels of four-manifolds.
-/

namespace Published2.LevelDiagram.SlideSanity

open scoped Manifold ContDiff
open Kirby Published2.FramedLinks Published2.Links.LevelDiagram Real Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {m n : ℕ} {Y : Set M} {i j : Fin n} {b : ℝ × ℝ → M}
  {T T' : Fin n → ℝ × ℂ → M}

/-! ### The circles of a slide -/

/-- **Property.** The other circles are kept. -/
theorem apply_zero_eq (h : IsSlideAlong I Y i j b T T') {k : Fin n} (hk : k ≠ i) (t : ℝ) :
    T' k (t, 0) = T k (t, 0) :=
  congrArg Bundle.TotalSpace.proj (congrFun (h.parallelFraming_eq k hk) t)

/-- **Property.** The solid tori before and after a slide are embedded. -/
theorem injective_disc (h : IsSlideAlong I Y i j b T T') (k : Fin n) (t : ℝ) :
    (Function.Injective fun w => T k (t, w)) ∧ Function.Injective fun w => T' k (t, w) :=
  ⟨fun w w' e => (h.isFramedLink_left.injective k k t t w w' e).2.1,
    fun w w' e => (h.isFramedLink_right.injective k k t t w w' e).2.1⟩

/-- The three knots of a slide: the circle, the parallel and the new circle. -/
theorem exists_isBandSum (h : IsSlideAlong I Y i j b T T') : ∃ K₁ K₂ K : Knot.Link I M 1,
    (∀ t, K₁ 0 t = T i (t, 0)) ∧ (∀ t, K₂ 0 t = T j (t, 1)) ∧ (∀ t, K 0 t = T' i (t, 0)) ∧
      IsBandSum b K₁ K₂ K := by
  obtain ⟨K₁, K₂, K, hK⟩ := h.exists_isFramedBandSum
  exact ⟨K₁, K₂, K, fun t => ((hK.isNormalFraming_left 0).2.2.1 t).symm,
    fun t => ((hK.isNormalFraming_right 0).2.2.1 t).symm,
    fun t => ((hK.isNormalFraming 0).2.2.1 t).symm, hK.isBandSum⟩

/-- **Property.** No circle is slid over itself. -/
theorem ne_of_isSlideAlong (h : IsSlideAlong I Y i j b T T') : i ≠ j := by
  rintro rfl
  obtain ⟨K₁, K₂, K, h₁, -, -, hb⟩ := exists_isBandSum h
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨t, ht⟩ := (carrier_knot K₁).subset ((hb.1.2.2.2.1 0 h0).2 rfl)
  exact h.ne_of_norm_lt_one 0 h0 t 0 (by simp) (ht.symm.trans (h₁ t))

/-- **Property.** The new circle runs along the old one and along the parallel of the other one. -/
theorem exists_apply_eq (h : IsSlideAlong I Y i j b T T') :
    (∃ s t, T' i (s, 0) = T i (t, 0)) ∧ ∃ s t, T' i (s, 0) = T j (t, 1) := by
  obtain ⟨K₁, K₂, K, h₁, h₂, h₀, hb⟩ := exists_isBandSum h
  have hc : ∀ s : ℝ, s = 0 ∨ s = 1 → ∃ t, K 0 t = b (s, 0) := fun s hs =>
    (carrier_knot K).subset (hb.corner_mem hs (Or.inl rfl))
  obtain ⟨s, hs⟩ := hc 0 (Or.inl rfl)
  obtain ⟨s', hs'⟩ := hc 1 (Or.inr rfl)
  obtain ⟨t, ht⟩ := (carrier_knot K₁).subset
    ((hb.1.2.2.2.1 (0, 0) ⟨le_rfl, zero_le_one⟩).2 rfl)
  obtain ⟨t', ht'⟩ := (carrier_knot K₂).subset
    ((hb.1.2.2.2.2 (1, 0) ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩).2 rfl)
  exact ⟨⟨s, t, by rw [← h₀, ← h₁, hs, ht]⟩, ⟨s', t', by rw [← h₀, ← h₂, hs', ht']⟩⟩

/-- **Non-example.** A slide changes the link: the new circle leaves the old one. -/
theorem not_isSlideAlong_self : ¬ IsSlideAlong I Y i j b T T := fun h => by
  obtain ⟨-, s, t, e⟩ := exists_apply_eq h
  exact ne_of_isSlideAlong h (h.isFramedLink_left.injective i j s t 0 1 e).1

/-- **Property.** A slide keeps the number of circles, and there are at least two of them. -/
theorem two_le_of_isSlide {T : Fin m → ℝ × ℂ → M} (h : IsSlide I Y T T') : m = n ∧ 2 ≤ n := by
  obtain ⟨e, i, j, b, h⟩ := h
  have hmn : m = n := by simpa using Fintype.card_congr e
  refine ⟨hmn, hmn ▸ ?_⟩
  simpa using Nat.succ_le_of_lt (Fintype.one_lt_card_iff.2 ⟨i, j, ne_of_isSlideAlong h⟩)

/-- **Property.** The circles of the new link may be renumbered. -/
theorem isSlide_comp {T : Fin m → ℝ × ℂ → M} {T' : Fin n → ℝ × ℂ → M} (h : IsSlide I Y T T')
    (e : Fin n ≃ Fin n) : IsSlide I Y T fun k => T' (e k) := by
  obtain ⟨e', i, j, b, h⟩ := h
  exact ⟨e'.trans e.symm, i, j, b, by simpa using h⟩

/-! ### The framing -/

omit [IsManifold I ∞ M] in
/-- The framing of the circle in a solid torus that is turned once along the circle. -/
theorem parallelFraming_twistMap {T : ℝ × ℂ → M}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I ∞ T) (t : ℝ) :
    parallelFraming I (fun p => T (Knot.Tube.twistMap 1 p)) 0 t =
      tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I T ⟨(t, 0), (0, Complex.exp (t * Complex.I))⟩ := by
  have h0 : Knot.Tube.twistMap 1 (t, 0) = (t, 0) := by simp [Knot.Tube.twistMap]
  have hd : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (Knot.Tube.twistMap 1) (t, 0)
      (0, 1) = (0, Complex.exp (t * Complex.I)) := by
    have h1 : HasDerivAt (fun u : ℝ => (t, (u : ℂ))) (0, 1) (0 : ℝ) :=
      (hasDerivAt_const _ _).prodMk Complex.ofRealCLM.hasDerivAt
    have h2 := (((Knot.Tube.contDiff_twistMap 1).differentiable (by simp))
      (t, ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 : HasDerivAt (Knot.Tube.twistMap 1 ∘ fun u : ℝ => (t, (u : ℂ)))
        (0, Complex.exp (t * Complex.I)) (0 : ℝ) := by
      refine (hasDerivAt_const _ _).prodMk ?_
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
        (Complex.exp (((1 : ℤ) : ℂ) * t * Complex.I))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact h2.unique h3
  have h := tangentMap_comp_at (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (I'' := I)
    (g := T) (f := Knot.Tube.twistMap 1) ⟨(t, 0), (0, 1)⟩ (hT.mdifferentiable (by simp) _)
    ((Knot.Tube.contMDiff_twistMap 1).mdifferentiable (by simp) _)
  refine h.trans (congrArg (tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I T) ?_)
  exact Bundle.TotalSpace.ext h0 (heq_of_eq hd)

/-- **Non-example.** The framing counts: the solid torus around the new circle may not be turned. -/
theorem not_isSlideAlong_twist (h : IsSlideAlong I Y i j b T T') :
    ¬ IsSlideAlong I Y i j b T
      (Function.update T' i fun p => T' i (Knot.Tube.twistMap 1 p)) := fun h' => by
  obtain ⟨K₁, K₂, K, hK⟩ := h.exists_isFramedBandSum
  obtain ⟨K₁', K₂', K', hK'⟩ := h'.exists_isFramedBandSum
  have e₁ : ∀ t, K₁ 0 t = K₁' 0 t := fun t =>
    ((hK.isNormalFraming_left 0).2.2.1 t).symm.trans ((hK'.isNormalFraming_left 0).2.2.1 t)
  have e₀ : ∀ t, K' 0 t = K 0 t := fun t => by
    refine ((hK'.isNormalFraming 0).2.2.1 t).symm.trans
      (Eq.trans ?_ ((hK.isNormalFraming 0).2.2.1 t))
    rw [Function.update_self]
    exact congrArg (T' i) (by simp [Knot.Tube.twistMap])
  -- the framings agree along the first circle, which the new circle meets at two times
  have key : ∀ s t, K 0 s = K₁ 0 t → ∃ k : ℤ, s = k * (2 * π) := fun s t hst => by
    have h1 := hK.eq_left s t hst
    have h2 := hK'.eq_left s t ((e₀ s).trans (hst.trans (e₁ t)))
    rw [Function.update_self, parallelFraming_twistMap (h.isFramedLink_right.contMDiff i)] at h2
    have h3 : (0, Complex.exp (s * Complex.I)) = ((0, 1) : ℝ × ℂ) :=
      h.isFramedLink_right.mfderiv_injective i (s, 0)
        (eq_of_heq (Bundle.TotalSpace.mk.inj (h2.trans h1.symm)).2)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (congrArg Prod.snd h3)
    refine ⟨k, ?_⟩
    have h4 : (s : ℂ) = ((k * (2 * π) : ℝ) : ℂ) := mul_right_cancel₀ Complex.I_ne_zero (by
      rw [hk]
      push_cast
      ring)
    exact_mod_cast h4
  have hc : ∀ y : ℝ, y = 0 ∨ y = 1 → b (0, y) = K 0 0 := fun y hy => by
    obtain ⟨s, hs⟩ := (carrier_knot K).subset (hK.isBandSum.corner_mem (Or.inl rfl) hy)
    have hy' : ((0, y) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := by
      rcases hy with rfl | rfl
      exacts [⟨le_rfl, zero_le_one⟩, ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩]
    obtain ⟨t, ht⟩ := (carrier_knot K₁).subset ((hK.isBandSum.1.2.2.2.1 (0, y) hy').2 rfl)
    obtain ⟨k, rfl⟩ := key s t (hs.trans ht.symm)
    rw [← hs]
    simpa using ((K.periodic 0).int_mul k 0)
  have h01 := hK.isBandSum.1.2.1
    (show ((0, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show ((0, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 from
      ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩)
    ((hc 0 (Or.inl rfl)).trans (hc 1 (Or.inr rfl)).symm)
  exact zero_ne_one (congrArg Prod.snd h01)

/-! ### A slide of round circles -/

/-- **Example.** Of three unit circles side by side in a plane of `ℝ³`, the second one a little
below the others, the first is slid over the second: it becomes the stadium around both. -/
theorem exists_isSlideAlong_circles : ∃ T T' : Fin 3 → ℝ × ℂ → Space,
    (∀ t, T 0 (t, 0) = !₂[cos t, sin t, 0]) ∧ (∀ t, T 1 (t, 1) = !₂[3 + cos t, sin t, 0]) ∧
      (∀ t, T 2 (t, 0) = !₂[6 + cos t, sin t, 0]) ∧ (∀ t, T' 0 (t, 0) = CircleBand.curve t) ∧
      IsSlideAlong (𝓡 3) univ 0 1 (CircleBand.band (π / 3)) T T' := by
  have hx : ∀ {y : Space}, y 2 = 0 → y ≠ !₂[0, 0, 1] := fun h e => by simp [e] at h
  obtain ⟨T, T', hT, hT', h₀, h₁, h₂, h₀', hk, hb, hb', -⟩ :=
    exists_slideTubes_row (x := !₂[0, 0, 1])
      (fun _ => hx rfl) (fun _ => hx rfl) (fun _ => hx rfl) (fun _ => hx rfl)
  refine ⟨T, T', fun t => ?_, fun t => congrArg Bundle.TotalSpace.proj (h₁ t),
    fun t => congrArg Bundle.TotalSpace.proj (h₂ t),
    fun t => congrArg Bundle.TotalSpace.proj (h₀' t),
    { hT with mem := fun _ _ => mem_univ _ }, { hT' with mem := fun _ _ => mem_univ _ },
    fun k h => funext (hk k h), fun _ _ => mem_univ _, hb, fun p _ => hb' p,
    leftKnot, rightKnot, CircleBand.knot, ?_⟩
  · exact (congrArg Bundle.TotalSpace.proj (h₀ t)).trans (by simp [constField, Knot.xyCircle])
  · rw [show parallelFraming (𝓡 3) (T 0) 0 = _ from funext h₀,
      show parallelFraming (𝓡 3) (T 1) 1 = _ from funext h₁,
      show parallelFraming (𝓡 3) (T' 0) 0 = _ from funext h₀']
    exact isFramedBandSum_curve

/-- The points of the band on the axis between the two circles. -/
theorem band_half (s : ℝ) : CircleBand.band (π / 3) (s, 1 / 2) = !₂[1 + s, 0, 0] := by
  rw [CircleBand.band_eq]
  ext i
  fin_cases i <;> simp
  ring

/-- **Non-example.** The band lies in the three-manifold: in `ℝ³` without its midpoint no circle is
slid along it. -/
theorem not_isSlideAlong_punctured {T T' : Fin 3 → ℝ × ℂ → Space} :
    ¬ IsSlideAlong (𝓡 3) {!₂[3 / 2, 0, 0]}ᶜ 0 1 (CircleBand.band (π / 3)) T T' := fun h =>
  h.mem (1 / 2, 1 / 2) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ (by
    rw [band_half, mem_singleton_iff]
    norm_num)

/-- **Non-example.** The band misses the other circles: it does not cross a vertical circle that
passes between the first two. -/
theorem not_isSlideAlong_crossing {T T' : Fin 3 → ℝ × ℂ → Space}
    (hT : ∀ t, T 2 (t, 0) = !₂[3 / 2, 1 + cos t, sin t]) :
    ¬ IsSlideAlong (𝓡 3) univ 0 1 (CircleBand.band (π / 3)) T T' := fun h =>
  h.ne (1 / 2, 1 / 2) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ 2 (by decide) π (by
    rw [band_half, hT]
    norm_num)

/-- **Non-example.** The band does not pass between the second circle and its parallel: it does not
enter the solid torus inside the parallels. -/
theorem not_isSlideAlong_between {T T' : Fin 3 → ℝ × ℂ → Space} {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {w : ℂ} (hw : ‖w‖ < 1) (hT : T 1 (t, w) = !₂[2 - r, 0, 0]) :
    ¬ IsSlideAlong (𝓡 3) univ 0 1 (CircleBand.band (π / 3)) T T' := fun h =>
  h.ne_of_norm_lt_one (1 - r, 1 / 2)
    ⟨⟨sub_nonneg.2 hr.2.le, by norm_num⟩, ⟨sub_le_self 1 hr.1.le, by norm_num⟩⟩ t w hw (by
      rw [band_half, hT]
      norm_num [add_sub_assoc'])

/-! ### Slides in levels -/

/-- **Property.** An injective immersion carries slides to slides. -/
theorem isSlideAlong_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M'] {Y' : Set M'} {f : M → M'}
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) (hY : MapsTo f Y Y')
    (h : IsSlideAlong I Y i j b T T') :
    IsSlideAlong I' Y' i j (fun p => f (b p)) (fun k p => f (T k p)) fun k p => f (T' k p) := by
  have key : ∀ {S : Fin n → ℝ × ℂ → M} (_ : IsFramedLink I Y S) k w,
      parallelFraming I' (fun p => f (S k p)) w =
        fun t => tangentMap I I' f (parallelFraming I (S k) w t) := fun hS k w => funext fun t =>
    tangentMap_comp_at _ (hf.mdifferentiable (by simp) _)
      ((hS.contMDiff k).mdifferentiable (by simp) _)
  have h₁ := h.isFramedLink_left
  have h₂ := h.isFramedLink_right
  obtain ⟨K₁, K₂, K, hK⟩ := h.exists_isFramedBandSum
  refine ⟨FramedLinkSanity.isFramedLink_comp hf hinj hd hY h₁,
    FramedLinkSanity.isFramedLink_comp hf hinj hd hY h₂, fun k hk => ?_,
    fun p hp => hY (h.mem p hp), fun p hp k hk t => hinj.ne (h.ne p hp k hk t),
    fun p hp t w hw => hinj.ne (h.ne_of_norm_lt_one p hp t w hw), K₁.map f hf hinj hd,
    K₂.map f hf hinj hd, K.map f hf hinj hd, ?_⟩
  · rw [key h₂, key h₁, h.parallelFraming_eq k hk]
  · rw [key h₁, key h₁, key h₂]
    exact isFramedBandSum_map hf hinj hd hK

/-- Three-space as the level `x₃ = 0` of `ℝ⁴`. -/
def level : Space →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, x 2, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }

/-- **Example.** The slide of the round circles in a level of `ℝ⁴`. -/
theorem exists_isSlide_level : ∃ T T' : Fin 3 → ℝ × ℂ → EuclideanSpace ℝ (Fin 4),
    IsSlide (𝓡 4) {x | x 3 = 0} T T' := by
  obtain ⟨T, T', -, -, -, -, h⟩ := exists_isSlideAlong_circles
  have hinj : Function.Injective level := fun x y e => by
    ext i
    fin_cases i
    exacts [congrFun (congrArg WithLp.ofLp e) 0, congrFun (congrArg WithLp.ofLp e) 1,
      congrFun (congrArg WithLp.ofLp e) 2]
  exact ⟨fun k p => level (T k p), fun k p => level (T' k p), Equiv.refl _, 0, 1, _,
    isSlideAlong_map level.contDiff.contMDiff hinj
      (fun x => by rwa [mfderiv_eq_fderiv, level.fderiv]) (fun _ _ => rfl) h⟩

end

end Published2.LevelDiagram.SlideSanity
