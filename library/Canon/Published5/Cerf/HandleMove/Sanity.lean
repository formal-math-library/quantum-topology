/-
Tests for handle slides and births of cancelling pairs of handles.
-/
import Canon.Lemmas.Kirby.BandSumChart
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Published5.Cerf.BirthFraming
import Canon.Lemmas.Published5.Cerf.BirthHandle
import Canon.Lemmas.Published5.Cerf.GreatDisc
import Canon.Lemmas.Published5.Cerf.Turn
import Canon.Manifold.GenericMorsePath
import Canon.Models.Published5.Cerf.BallMoves
import Canon.Models.Published5.Cerf.HandleMoves
import Canon.Models.Published5.Cerf.RingFraming
import Canon.Published5.Cerf.HandleMove
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Handle slides and births: tests

Every component of every attaching link can be slid over, and in every level the smaller of two
unknotted rings about one axis slides over the larger one.  If the level is the three-sphere, then
slides and births are the moves of Kirby diagrams with these names.  Cancelling pairs can be born
near every point of the level outside the solid tori.  At the birth of a 1-handle and a 2-handle two
critical points appear, on both sides of the level, the new component crosses a sphere once, and in
four-space its framing is determined modulo two.
-/

namespace Published5.HandleMoveSanity

open Manifold Metric Set Cerf Cerf.Rings
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-! ### Slides -/

/-- In every patch of the level, the smaller of two unknotted rings about the same axis slides over
the larger one. -/
theorem rings_isSlideAlong (L : AttachingLink M) {φ : ℂ × ℝ → M} (hφ : IsPatch L.cut φ) :
    (rings L hφ).IsSlideAlong (slidRings L hφ) (Equiv.refl (Fin 2)) 0 1 fun q =>
      φ (polar (halfAnnuli q)) :=
  (rings_isRingSlide L hφ).isSlideAlong

/-- In every level that is not empty there are slides. -/
theorem exists_isSlide (L : AttachingLink M) {x : M} (hx : L.cut x = 0) :
    ∃ L₁ L₂ : AttachingLink M, L₁.cut = L.cut ∧ L₁.IsSlide L₂ := by
  obtain ⟨φ, hφ⟩ := L.exists_patch hx
  exact ⟨rings L hφ, slidRings L hφ, rfl, _, _, _, _, rings_isSlideAlong L hφ⟩

/-- Every component `k` of every attaching link can be slid over: if the solid tori are made
thinner, then there is room for one more component, and that can slide over `k`. -/
theorem exists_isSlideAlong (L : AttachingLink M) (k : Fin L.numTubes) :
    ∃ (L₁ L₂ : AttachingLink M) (ι : Fin L.numTubes ↪ Fin L₁.numTubes)
      (e : Fin L₁.numTubes ≃ Fin L₂.numTubes) (i : Fin L₁.numTubes) (b : ℝ × ℝ × ℝ → M),
      L₁.cut = L.cut ∧ L₁.numTubes = L.numTubes + 1 ∧
      (∀ l (t : ℝ) (w : ℂ), L₁.tube (ι l) (t, w) = L.tube l (t, (1 / 16 : ℝ) * w)) ∧
      L₁.IsSlideAlong L₂ e i (ι k) b :=
  ⟨withParallel L k, withSlidParallel L k, Fin.succEmb _, _, _, _, rfl, rfl, fun _ _ _ => rfl,
    (withParallel_isRingSlide L k).isSlideAlong⟩

/-- If the level is the three-sphere, then slides are handle slides of framed links. -/
theorem isHandleSlideAt {L L' : AttachingLink (EuclideanSpace ℝ (Fin 4))}
    (hL : ∀ x, L.cut x = 0 → ‖x‖ = 1) (hL' : ∀ x, L'.cut x = 0 → ‖x‖ = 1)
    {e : Fin L.numTubes ≃ Fin L'.numTubes} {i j : Fin L.numTubes}
    {b : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (h : L.IsSlideAlong L' e i j b) :
    Kirby.IsHandleSlideAt e i j (Ball.framedLink hL) (Ball.framedLink hL') :=
  Ball.isHandleSlideAt hL hL' h

/-- If the level is the three-sphere, then the new framing number is the sum of the two old ones and
of plus or minus twice the linking number of the two components. -/
theorem framing_eq_add {L L' : AttachingLink (EuclideanSpace ℝ (Fin 4))}
    (hL : ∀ x, L.cut x = 0 → ‖x‖ = 1) (hL' : ∀ x, L'.cut x = 0 → ‖x‖ = 1)
    {e : Fin L.numTubes ≃ Fin L'.numTubes} {i j : Fin L.numTubes}
    {b : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (h : L.IsSlideAlong L' e i j b) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (Ball.framedLink hL').framing (e i) =
      (Ball.framedLink hL).framing i + (Ball.framedLink hL).framing j +
        s * (2 * (Ball.link hL).sphereLinkingNumber i j) := by
  obtain ⟨-, -, ε, -, -, -, -, -, -, -, -, h⟩ := Ball.isHandleSlideAt hL hL' h
  rw [Knot.Link.sphereLinkingNumber_reorient] at h
  refine ⟨(bif ε i then -1 else 1) * (bif ε j then -1 else 1), ?_, h.trans ?_⟩
  · cases ε i <;> cases ε j <;> simp
  · rw [mul_left_comm]
    rfl

/-- Of two parallel unknots in the three-sphere, both with the framing number `n`, one slides over
the other, and afterwards its framing number is zero. -/
theorem exists_isSlideAlong_framing (n : ℤ) :
    ∃ (L L' : AttachingLink (EuclideanSpace ℝ (Fin 4))) (hL : ∀ x, L.cut x = 0 → ‖x‖ = 1)
      (hL' : ∀ x, L'.cut x = 0 → ‖x‖ = 1) (e : Fin L.numTubes ≃ Fin L'.numTubes)
      (i j : Fin L.numTubes) (b : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4)),
      L.IsSlideAlong L' e i j b ∧ (Ball.framedLink hL).framing i = n ∧
      (Ball.framedLink hL).framing j = n ∧ (Ball.framedLink hL').framing (e i) = 0 :=
  have h : ∀ x, (Ball.ofTube (Knot.SphereTube.tube n)).cut x = 0 → ‖x‖ = 1 := fun _ =>
    Ball.norm_eq_one_of_ofTube _
  ⟨withParallel (Ball.ofTube (Knot.SphereTube.tube n)) (0 : Fin 1),
    withSlidParallel (Ball.ofTube (Knot.SphereTube.tube n)) (0 : Fin 1), h, h, _, _, _, _,
    (withParallel_isRingSlide _ _).isSlideAlong, framing_withParallel_unknot n 0,
    framing_withParallel_unknot n 1, framing_withSlidParallel_zero h (0 : Fin 1)⟩

/-- A slide determines the new framing: if the new solid torus is turned once about its core, then
the attaching link no longer arises by this slide. -/
theorem not_isSlideAlong_turn {L L' : AttachingLink M} {e : Fin L.numTubes ≃ Fin L'.numTubes}
    {i j : Fin L.numTubes} {b : ℝ × ℝ × ℝ → M} (h : L.IsSlideAlong L' e i j b)
    {k : Fin L'.numTubes → ℤ} (hk : k (e i) = 1) :
    ¬ L.IsSlideAlong (L'.withTubes (L'.isTubeFamily.turn k)) e i j b := by
  intro h'
  have key : ∀ y : ℝ, y = 0 ∨ y = 1 → b (1, 0, y) = L'.tube (e i) (0, 1) := by
    intro y hy
    have hy' : ((0, y) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := by
      rcases hy with rfl | rfl <;> simp [Prod.le_def]
    have hmem {K : Knot.Link (𝓡 4) M 1} {w w' : closedBall (0 : ℂ) 1}
        (hb : Kirby.IsBandSum (fun p => b (1, p)) (L.parallel i w) (L.parallel j w') K) :
        b (1, 0, y) ∈ K.carrier := by
      refine hb.2.2.2.1 ⟨(hb.1.2.2.2.1 _ hy').2 rfl, ?_⟩
      rintro ⟨q, hq, hqy⟩
      have hq' : q ∈ Icc (0 : ℝ × ℝ) 1 :=
        ⟨⟨hq.1.ge, hq.2.1.le⟩, ⟨hq.1.trans_le zero_le_one, hq.2.2.le⟩⟩
      have := hb.1.2.1 hq' hy' hqy
      rcases hy with rfl | rfl <;> simp [this] at hq
    have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    obtain ⟨t, ht⟩ := AttachingLink.mem_carrier_parallel.1 (hmem
      (h.isBandSum 1 ⟨1, h1⟩ ⟨1, h1⟩ zero_le_one (by simp) (by norm_num)))
    obtain ⟨s, hs⟩ := AttachingLink.mem_carrier_parallel.1 (hmem
      (h'.isBandSum 1 ⟨1, h1⟩ ⟨1, h1⟩ zero_le_one (by simp) (by norm_num)))
    have hs' : L'.tube (e i) (s, Complex.exp ((k (e i) * s : ℝ) * Complex.I) * 1) = _ := hs
    obtain ⟨-, h2, m, hm⟩ := L'.isTubeFamily.injective _ _ s t _ _
      (by rw [mul_one, Complex.norm_exp_ofReal_mul_I]) norm_one.le (hs'.trans ht.symm)
    rw [hk, mul_one, Complex.exp_eq_one_iff] at h2
    obtain ⟨n, hn⟩ := h2
    have h3 : s = n * (2 * Real.pi) := by
      have h4 := congrArg Complex.im hn
      simpa using h4
    have h5 : Function.Periodic (fun t => L'.tube (e i) (t, 1)) (2 * Real.pi) := fun t =>
      L'.isTubeFamily.periodic _ t 1
    rw [← ht, show t = (n - m : ℤ) * (2 * Real.pi) by push_cast; linarith]
    exact (h5.int_mul _).eq
  have h2 := h.injOn (x₁ := (1, 0, 0)) (x₂ := (1, 0, 1)) (by simp [Prod.le_def])
    (by simp [Prod.le_def]) ((key 0 (.inl rfl)).trans (key 1 (.inr rfl)).symm)
  simp at h2

/-- Slides do not depend on the values of the parametrisations outside the solid tori. -/
theorem isSlideAlong_tamed {L L' : AttachingLink M} {e : Fin L.numTubes ≃ Fin L'.numTubes}
    {i j : Fin L.numTubes} {b : ℝ × ℝ × ℝ → M} (h : L.IsSlideAlong L' e i j b) :
    L.IsSlideAlong L'.tamed e i j b :=
  { h with
    tube_eq := fun k hk => by
      obtain ⟨r, hr, hr', h1⟩ := h.tube_eq k hk
      exact ⟨r, hr, hr', fun t w hw => (L'.tamed_tube (e k) t hw).trans (h1 t w hw)⟩
    isBandSum := fun u w w' hu hw hw' => by
      have h1 : L'.tamed.parallel (e i) w = L'.parallel (e i) w := Knot.Link.ext fun _ t =>
        L'.tamed_tube (e i) t (mem_closedBall_zero_iff.1 w.2)
      exact h1 ▸ h.isBandSum u w w' hu hw hw' }

/-- A slide needs two 2-handles. -/
theorem two_le_numTubes {L L' : AttachingLink M} (h : L.IsSlide L') : 2 ≤ L.numTubes := by
  obtain ⟨e, i, j, b, h⟩ := h
  have := i.2
  have := j.2
  have := h.ne
  rw [Ne, Fin.ext_iff] at this
  omega

/-- A slide keeps the level and the number of the 2-handles. -/
theorem cut_eq_and_numTubes_eq {L L' : AttachingLink M} (h : L.IsSlide L') :
    L'.cut = L.cut ∧ L'.numTubes = L.numTubes := by
  obtain ⟨e, i, j, b, h⟩ := h
  exact ⟨h.cut_eq, (Fin.equiv_iff_eq.1 ⟨e⟩).symm⟩

/-- A slide changes the attaching link. -/
theorem not_isSlide_self (L : AttachingLink M) : ¬ L.IsSlide L := by
  rintro ⟨e, i, j, b, h⟩
  have h1 : ∀ k, k ≠ i → e k = k := fun k hk => by
    obtain ⟨r, -, -, hr⟩ := h.tube_eq k hk
    have h2 := hr 0 0 (by simp)
    rw [mul_zero] at h2
    exact (L.isTubeFamily.injective _ _ _ _ _ _ (by simp) (by simp) h2).1
  have h2 : e i = i := by
    by_contra hne
    exact hne (e.injective (h1 _ hne))
  have h3 := h.isBandSum 0 ⟨0, by simp⟩ ⟨2 / 3, by simp; norm_num⟩ le_rfl (by simp) (by simp)
  have h4 := h3.corner_right_mem
  rw [h2] at h4
  exact Set.disjoint_left.1 h3.2.1 h4 h3.1.corner_right_mem

/-! ### Births of a 2-handle and a 3-handle -/

/-- A 2-handle and a 3-handle can be born near every point of the level outside the solid tori. -/
theorem exists_isBirthTwoThree (L : AttachingLink M) {x : M} (hx : L.cut x = 0)
    (hx' : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L.tube i (t, w) ≠ x) : ∃ L', L.IsBirthTwoThree L' :=
  L.exists_isBirthTwoThree hx hx'

/-- If the level is the three-sphere, then the birth of a 2-handle and a 3-handle adds a distant
unknot with the framing zero to the Kirby diagram. -/
theorem isUnknotAddition {L L' : AttachingLink (EuclideanSpace ℝ (Fin 4))}
    (hL : ∀ x, L.cut x = 0 → ‖x‖ = 1) (hL' : ∀ x, L'.cut x = 0 → ‖x‖ = 1)
    (h : L.IsBirthTwoThree L') : (Ball.diagram hL).IsUnknotAddition (Ball.diagram hL') :=
  Ball.isUnknotAddition hL hL' h

/-- In the level of a 0-handle, the unknot with the framing `k` is born together with a 3-handle if
and only if `k = 0`. -/
theorem unknot_isBirthTwoThree_iff (k : ℤ) :
    Ball.emptyLink.IsBirthTwoThree (Ball.ofTube (Knot.SphereTube.tube k)) ↔ k = 0 := by
  constructor
  · intro h
    obtain ⟨a, ι, -, -, -, -, -, h0, -⟩ := Ball.isUnknotAddition (fun _ => Ball.norm_eq_one)
      (fun _ => Ball.norm_eq_one_of_ofTube (Knot.SphereTube.tube k)) h
    change (Ball.framedLink fun _ =>
      Ball.norm_eq_one_of_ofTube (Knot.SphereTube.tube k)).framing a = 0 at h0
    rw [Ball.framedLink_ofTube] at h0
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (Knot.SphereTube.sphereLinkingNumber_corePair_tube k).symm.trans h0
  · rintro rfl
    refine ⟨rfl, (finSuccEquiv 0).symm, Ball.greatDisc, fun k => k.elim0,
      contMDiff_iff_contDiff.2 Ball.contDiff_greatDisc, Ball.greatDisc_injective.injOn,
      fun z _ => ?_, fun z _ => ⟨?_, fun k => k.elim0⟩, Ball.greatDisc_exp 0,
      fun t u hu => Ball.exists_greatDisc_eq t hu.1⟩
    · rw [mfderiv_eq_fderiv]
      exact Ball.fderiv_greatDisc_injective z
    · show ‖Ball.greatDisc z‖ ^ 2 - 1 = 0
      rw [Ball.norm_greatDisc]
      norm_num

/-- The Hopf link does not arise by the birth of a 2-handle and a 3-handle. -/
theorem not_isBirthTwoThree_hopf (L : AttachingLink (EuclideanSpace ℝ (Fin 4))) :
    ¬ L.IsBirthTwoThree (Ball.ofTube (Kirby.hopfTube 0)) := by
  intro h
  have hL : ∀ x, L.cut x = 0 → ‖x‖ = 1 := fun x hx =>
    Ball.norm_eq_one (h.1 ▸ hx : Ball.emptyLink.cut x = 0)
  obtain ⟨a, ι, -, -, -, -, -, -, d, hd, -, -, hb, hj⟩ := Ball.isUnknotAddition hL
      (fun _ => Ball.norm_eq_one_of_ofTube (Kirby.hopfTube 0)) h
  change Fin 2 at a
  obtain ⟨c, hc⟩ : ∃ c : Fin 2, c ≠ a :=
    ⟨if a = 0 then 1 else 0, by fin_cases a <;> simp⟩
  have h := Kirby.complexHopf.sphereLinkingNumber_eq_zero_of_disc c a hd hb
    fun w hw ⟨t, ht⟩ => hj c hc t ⟨w, hw, ht.symm⟩
  rw [Kirby.sphereLinkingNumber_complexHopf_of_ne _ _ hc] at h
  exact one_ne_zero h

/-- Births of a 2-handle and a 3-handle do not depend on the values of the parametrisations outside
the solid tori. -/
theorem isBirthTwoThree_tamed {L L' : AttachingLink M} (h : L.IsBirthTwoThree L') :
    L.IsBirthTwoThree L'.tamed := by
  obtain ⟨h0, e, d, h1, hd, hd', hd'', hd0, h2, h3⟩ := h
  refine ⟨h0, e, d, fun k t w hw => (L'.tamed_tube _ t hw).trans (h1 k t w hw), hd, hd', hd'', hd0,
    fun t => (L'.tamed_tube _ t (by simp)).trans (h2 t), fun t u hu => ?_⟩
  have h4 := L'.tamed_tube (e none) t (w := u) (by simpa [abs_of_nonneg hu.1] using hu.2)
  exact h4 ▸ h3 t u hu

/-- The birth of a 2-handle and a 3-handle adds one 2-handle. -/
theorem numTubes_eq_of_isBirthTwoThree {L L' : AttachingLink M} (h : L.IsBirthTwoThree L') :
    L'.numTubes = L.numTubes + 1 := by
  obtain ⟨-, e, -⟩ := h
  simpa using (Fintype.card_congr e).symm

/-! ### Births of a 1-handle and a 2-handle -/

/-- The model has a birth at the parameter zero, in the sense of generic paths of functions. -/
theorem isBirthDeathTime_birthModel : IsBirthDeathTime (𝓡 4) birthModel 0 := by
  have hcrit {y : EuclideanSpace ℝ (Fin 4)} : IsCriticalPoint (𝓡 4) (birthModel 0) y ↔ y = 0 := by
    rw [isCriticalPoint_iff_fderiv, fderiv_birthModel_eq_zero_iff]
    constructor
    · rintro ⟨-, h0, h1, h2, h3⟩
      ext j
      fin_cases j
      · simpa using h0
      · exact h1
      · exact h2
      · exact h3
    · rintro rfl
      exact ⟨(contDiff_birthModel 0).differentiable (by simp) 0, by simp⟩
  refine ⟨0, EuclideanSpace.single 0 1, hcrit.2 rfl, by simp, ?_, ?_, ?_,
    fun y hy hne => (hne (hcrit.1 hy)).elim,
    fun y hy z hz _ => (hcrit.1 hy).trans (hcrit.1 hz).symm⟩
  · ext u
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton, chartHessian_eq_fderiv_fderiv]
    constructor
    · intro h
      have h' (j : Fin 4) := congrArg (fun φ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ =>
        φ (EuclideanSpace.single j 1)) h
      refine ⟨u 0, PiLp.ext fun j => ?_⟩
      have h1 : fderiv ℝ (fderiv ℝ (birthModel 0)) 0 u (EuclideanSpace.single j 1) = 0 := h' j
      rw [fderiv_fderiv_birthModel] at h1
      fin_cases j <;> simp at h1 ⊢ <;> exact h1.symm
    · rintro ⟨a, rfl⟩
      refine ContinuousLinearMap.ext fun v => ?_
      show fderiv ℝ (fderiv ℝ (birthModel 0)) 0 _ v = 0
      rw [fderiv_fderiv_birthModel]
      simp
  · have h : (fun r : ℝ => birthModel 0 ((extChartAt (𝓡 4) (0 : EuclideanSpace ℝ (Fin 4))).symm
        (extChartAt (𝓡 4) (0 : EuclideanSpace ℝ (Fin 4)) 0 + r • EuclideanSpace.single 0 1))) =
        fun r => r ^ 3 := by
      funext r
      simp [birthModel, chartAt_self_eq]
    rw [h, iteratedDeriv_fun_pow_zero]
    simp [Nat.factorial]
  · have h : (fun t : ℝ =>
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (birthModel t) 0 (EuclideanSpace.single 0 1) : ℝ)) = id := by
      funext t
      rw [mfderiv_eq_fderiv]
      refine (congrArg (fun φ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => φ (EuclideanSpace.single 0 1))
        (hasFDerivAt_birthModel t 0).fderiv).trans ?_
      simp
    rw [h]
    simp

/-- A 1-handle and a 2-handle can be born near every point of the level outside the solid tori. -/
theorem exists_isBirthOneTwo (L : AttachingLink M) {x : M} (hx : L.cut x = 0)
    (hx' : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L.tube i (t, w) ≠ x) : ∃ L', L.IsBirthOneTwo L' :=
  L.exists_isBirthOneTwo hx hx'

/-- At the birth of a 1-handle and a 2-handle exactly two critical points appear, one of index one
below the level and one of index two above it, and near the other critical points the function does
not change. -/
theorem exists_critical_of_isBirthOneTwo {L L' : AttachingLink M} (h : L.IsBirthOneTwo L') :
    ∃ p q, (L'.cut p < 0 ∧ IsNondegenerateCriticalPointB (𝓡 4) L'.cut p ∧
        morseIndexB (𝓡 4) L'.cut p = 1) ∧
      (0 < L'.cut q ∧ IsNondegenerateCriticalPointB (𝓡 4) L'.cut q ∧
        morseIndexB (𝓡 4) L'.cut q = 2) ∧
      ¬ IsCriticalPoint (𝓡 4) L.cut p ∧ ¬ IsCriticalPoint (𝓡 4) L.cut q ∧
      (∀ x, IsCriticalPoint (𝓡 4) L'.cut x ↔ x = p ∨ x = q ∨ IsCriticalPoint (𝓡 4) L.cut x) ∧
      ∀ x, IsCriticalPoint (𝓡 4) L.cut x → L'.cut =ᶠ[𝓝 x] L.cut :=
  h.exists_critical

/-- After the birth of a 1-handle and a 2-handle one of the components of the attaching link meets a
sphere `S` in the level in one point and crosses it there: a function that vanishes on the sphere
has a derivative along the component that is not zero. -/
theorem exists_sphere_of_isBirthOneTwo {L L' : AttachingLink M} (h : L.IsBirthOneTwo L') :
    ∃ (i : Fin L'.numTubes) (t₀ : ℝ) (S : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M) (g : M → ℝ),
      Continuous S ∧ Function.Injective S ∧
      (∀ y, L'.cut (S y) = 0 ∧ g (S y) = 0 ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ g (S y)) ∧
      (∀ t, L'.tube i (t, 0) ∈ range S ↔ ∃ k : ℤ, t - t₀ = k * (2 * Real.pi)) ∧
      deriv (fun t => g (L'.tube i (t, 0))) t₀ ≠ 0 := by
  obtain ⟨e, c, r, η, δ, -, -, h, -⟩ := h.exists_birthCore
  exact ⟨_, h.exists_sphere⟩

/-- After the birth of a 1-handle and a 2-handle, a 2-handle above the level is attached along the
new solid torus: its parametrisation extends to an embedding of the product of two discs. -/
theorem exists_handle_of_isBirthOneTwo {L L' : AttachingLink M} (h : L.IsBirthOneTwo L') :
    ∃ (i : Fin L'.numTubes) (D : ℂ × ℂ → M), ContinuousOn D (closedBall 0 1 ×ˢ closedBall 0 1) ∧
      InjOn D (closedBall 0 1 ×ˢ closedBall 0 1) ∧
      (∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ ≤ 1 → 0 < L'.cut (D (z, w))) ∧
      ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → D (Complex.exp (t * Complex.I), w) = L'.tube i (t, w) := by
  obtain ⟨e, c, r, η, δ, -, hδ, h, -⟩ := h.exists_birthCore
  obtain ⟨α, hα, rfl⟩ : ∃ α : ℝ, 0 < α ∧ 3 * α ^ 2 = η :=
    ⟨√(η / 3), Real.sqrt_pos.2 (div_pos h.pos three_pos), by
      rw [Real.sq_sqrt (div_pos h.pos three_pos).le]
      ring⟩
  exact ⟨_, h.exists_handle hα hδ⟩

/-- A birth of a 1-handle and a 2-handle in four-space determines the framings: if one of the solid
tori is turned once about its core, then the attaching link no longer arises by such a birth. -/
theorem not_isBirthOneTwo_turn {L L' : AttachingLink (EuclideanSpace ℝ (Fin 4))}
    (h : L.IsBirthOneTwo L') {k : Fin L'.numTubes → ℤ} {i : Fin L'.numTubes} (hk : k i = 1) :
    ¬ L.IsBirthOneTwo (L'.withTubes (L'.isTubeFamily.turn k)) := by
  intro h'
  obtain ⟨e, c, r, η, δ, he, hδ, h, -⟩ := h.exists_birthCore
  obtain ⟨e', c', r', η', δ', he', hδ', h', -⟩ := h'.exists_birthCore
  have h1 (j : Fin L.numTubes) (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
      L'.tube (e' (some j)) (Cerf.turn (k (e' (some j))) (t, w)) = L'.tube (e (some j)) (t, w) :=
    (he' j t w hw).trans (he j t w hw).symm
  have h2 (j : Fin L.numTubes) : e' (some j) = e (some j) :=
    (L'.isTubeFamily.injective _ _ _ _ _ _ (by simp [Cerf.turn]) (by simp)
      (h1 j 0 0 (by simp))).1
  obtain ⟨o, rfl⟩ := e.surjective i
  cases o with
  | none =>
    have h3 : e' none = e none := by
      obtain ⟨o, ho⟩ := e.surjective (e' none)
      cases o with
      | none => exact ho.symm
      | some j => exact absurd (e'.injective ((h2 j).trans ho)) (by simp)
    obtain ⟨A, hA⟩ := exists_isFraming L' (e none)
    exact (h3 ▸ h').not_nullhomotopic hδ' (hA.turn hk) (h.nullhomotopic_mul_loop hδ hA)
  | some j =>
    have h3 := h1 j Real.pi 1 (by simp)
    rw [h2, hk] at h3
    have h4 := (L'.isTubeFamily.injective _ _ _ _ _ _ (by simp) (by simp) h3).2.1
    norm_num at h4

/-- The birth of a 1-handle and a 2-handle adds one 2-handle. -/
theorem numTubes_eq_of_isBirthOneTwo {L L' : AttachingLink M} (h : L.IsBirthOneTwo L') :
    L'.numTubes = L.numTubes + 1 := by
  obtain ⟨e, -⟩ := h
  simpa using (Fintype.card_congr e).symm

end Published5.HandleMoveSanity
