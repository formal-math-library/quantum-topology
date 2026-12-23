/-
Tests for framed links given by embedded solid tori.
-/
import Canon.Published2.LevelDiagram.FramedLink
import Canon.Knot.PairLinkingNumber.Sanity
import Canon.Knot.Tube.Sanity
import Canon.Lemmas.Knot.ExpTubeRough
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Links2.LevelDiagram.Curve
import Canon.Lemmas.Links2.LevelDiagram.TwistedTube

/-!
# Tests for framed links given by embedded solid tori

* In a three-manifold the framed links are the tubular neighbourhoods `Knot.Tube` of links. Examples
  are the tubes around the round circle that are turned `k` times along it; a torus that covers itself
  and two tori that meet are no framed links.
* Isotopy is an equivalence relation on framed links, and it is enough to have a family over the unit
  interval. It preserves the linking numbers of the circles with their parallels, so that tubes of the
  round circle that are turned a different number of times are not isotopic.
* A framed link in a three-manifold is a trivialised link, and the derivatives in the directions of
  `ℂ` frame the normal bundles of the circles. A torus that covers itself is a trivialised link as
  well. In `ℝ³` each trivialised link contains a framed link, given by small discs.
-/

namespace Published2.LevelDiagram.FramedLinkSanity

open scoped Manifold ContDiff
open Knot Set Published2.Links.LevelDiagram

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {Y : Set M} {T T' T'' : Fin n → ℝ × ℂ → M}

/-! ### Framed links -/

/-- The circles of a framed link. -/
def coreLink [IsManifold I ∞ M] [T2Space M] (h : IsFramedLink I Y T) : Link I M n where
  toFun i t := T i (t, 0)
  contMDiff' i := contMDiff_comp_curve (h.contMDiff i) contDiff_id contDiff_const
  periodic' i t := h.periodic i t 0
  mfderiv_ne_zero' i t := mfderiv_comp_curve_ne_zero (h.contMDiff i) (hasDerivAt_id t)
    (hasDerivAt_const t 0) (by simp) (h.mfderiv_injective i _)
  injective' i j s t e := ⟨(h.injective i j s t 0 0 e).1, (h.injective i j s t 0 0 e).2.2⟩

/-- **Link with the library.** In a three-manifold the framed links are the tubular neighbourhoods
of links. -/
theorem isFramedLink_univ_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (T : Fin n → ℝ × ℂ → M) :
    IsFramedLink (𝓡 3) univ T ↔ ∃ (L : Link (𝓡 3) M n) (U : Tube L), ∀ i p, U i p = T i p := by
  constructor
  · intro h
    exact ⟨coreLink h, ⟨T, h.contMDiff, h.periodic, h.mfderiv_injective, h.injective,
      fun _ _ => rfl⟩, fun _ _ => rfl⟩
  · rintro ⟨L, U, hU⟩
    obtain rfl : U.toFun = T := funext fun i => funext fun p => hU i p
    exact ⟨U.contMDiff, U.periodic, U.mfderiv_injective, U.injective', fun _ _ => mem_univ _⟩

/-- **Property.** An injective immersion carries framed links to framed links. -/
theorem isFramedLink_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] {Y' : Set M'} {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I I' f x))
    (hY : MapsTo f Y Y') (h : IsFramedLink I Y T) : IsFramedLink I' Y' fun i p => f (T i p) where
  contMDiff i := hf.comp (h.contMDiff i)
  periodic i t w := congrArg f (h.periodic i t w)
  mfderiv_injective i p := by
    have e := mfderiv_comp p ((hf.mdifferentiable (by simp)) (T i p))
      ((h.contMDiff i).mdifferentiable (by simp) p)
    change Function.Injective (mfderiv _ _ (f ∘ T i) p)
    rw [e]
    exact (hd _).comp (h.mfderiv_injective i p)
  injective i j s t w w' e := h.injective i j s t w w' (hinj e)
  mem i p := hY (h.mem i p)

/-- **Example.** The solid torus `(t, w) ↦ (e^{Re w} cos t, e^{Re w} sin t, Im w)` in `ℝ³`, turned
`k` times along the circle, is a framed link with one component. -/
theorem isFramedLink_twisted (k : ℤ) :
    IsFramedLink (𝓡 3) univ (fun _ : Fin 1 => twistedFun k) :=
  (isFramedLink_univ_iff _).2 ⟨unknot, TubeSanity.expTube.twist fun _ => k, fun _ _ => rfl⟩

/-- **Non-example.** A solid torus that covers itself is not embedded: the map
`w ↦ (e^{2πiw} - 1) / (2πi)` of the disc is a local diffeomorphism with period `1`. -/
theorem not_isFramedLink_folded :
    ¬ IsFramedLink (𝓡 3) univ (fun _ : Fin 1 => ExpTube.foldedFun) := fun h =>
  one_ne_zero (h.injective 0 0 0 0 1 0
    ((ExpTube.foldedFun_one 0).trans (ExpTube.foldedFun_zero 0).symm)).2.1

/-- **Non-example.** The solid tori of a framed link are disjoint: those around the unit circles with
centres `(0, 0, 0)` and `(3, 0, 0)` meet. -/
theorem not_isFramedLink_overlap :
    ¬ IsFramedLink (𝓡 3) univ (fun i : Fin 2 => ExpTube.shiftFun (3 * (i : ℕ))) := fun h => by
  refine absurd (h.injective 0 1 (Real.arccos (3 / (2 * Real.exp 1)))
    (Real.pi - Real.arccos (3 / (2 * Real.exp 1))) 1 1 ?_).1 (by decide)
  simpa using ExpTube.shiftFun_zero_eq_shiftFun_three

/-- **Non-example.** The solid tori are smooth: the tube around the round circle that has the disc
coordinate `x + x |x| + iy` is only once continuously differentiable. -/
theorem not_isFramedLink_rough :
    ¬ IsFramedLink (𝓡 3) univ (fun _ : Fin 1 => ExpTube.roughFun) := fun h =>
  ExpTube.not_contMDiff_roughFun (h.contMDiff 0)

/-- **Non-example.** The circles are closed: a straight line of discs, which fills `ℝ³`, is no framed
link. -/
theorem not_isFramedLink_line :
    ¬ IsFramedLink (𝓡 3) univ (fun (_ : Fin 1) (p : ℝ × ℂ) => !₂[p.1, p.2.re, p.2.im]) := fun h => by
  have e := congrFun (congrArg WithLp.ofLp (h.periodic 0 0 0)) 0
  simp [Real.pi_ne_zero] at e

/-- **Degenerate case.** There is one framed link without components. -/
theorem isFramedLink_zero (T : Fin 0 → ℝ × ℂ → M) : IsFramedLink I Y T :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-! ### Isotopy -/

/-- A smooth change of the parameter of an isotopy. -/
theorem contMDiff_reparam {F : ℝ → Fin n → ℝ × ℂ → M} (i : Fin n)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) I ∞ fun p : ℝ × ℝ × ℂ => F p.1 i p.2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) I ∞
      fun p : ℝ × ℝ × ℂ => F (φ p.1) i p.2 :=
  hF.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- **Property.** Every framed link is isotopic to itself. -/
theorem areIsotopic_refl (h : IsFramedLink I Y T) : AreIsotopic I Y T T :=
  ⟨fun _ => T, fun _ => h, fun i => (h.contMDiff i).comp contMDiff_snd, rfl, rfl⟩

/-- **Property.** Isotopy of framed links is symmetric. -/
theorem areIsotopic_symm (h : AreIsotopic I Y T T') : AreIsotopic I Y T' T := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  exact ⟨fun u => F (1 - u), fun u => hF _,
    fun i => contMDiff_reparam i (hs i) (contDiff_const.sub contDiff_id), by simp, by simp⟩

/-- **Property.** Isotopy of framed links is transitive. -/
theorem areIsotopic_trans (h : AreIsotopic I Y T T') (h' : AreIsotopic I Y T' T'') :
    AreIsotopic I Y T T'' := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  obtain ⟨G, hG, hs', h0, rfl⟩ := h'
  set K : ℝ → Fin n → ℝ × ℂ → M := fun u => if u < 1 / 2 then F (Real.smoothTransition (3 * u))
    else G (Real.smoothTransition (3 * u - 2)) with hK
  have e₁ : ∀ u < 2 / 3, K u = F (Real.smoothTransition (3 * u)) := fun u hu => by
    by_cases h : u < 1 / 2
    · exact if_pos h
    · have h1 : Real.smoothTransition (3 * u) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [not_lt.1 h])
      have h2 : Real.smoothTransition (3 * u - 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      exact (if_neg h).trans (by rw [h1, h2, h0])
  have e₂ : ∀ u > 1 / 3, K u = G (Real.smoothTransition (3 * u - 2)) := fun u hu => by
    by_cases h : u < 1 / 2
    · have h1 : Real.smoothTransition (3 * u) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have h2 : Real.smoothTransition (3 * u - 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      exact (if_pos h).trans (by rw [h1, h2, h0])
    · exact if_neg h
  refine ⟨K, fun u => ?_, fun i p => ?_, ?_, ?_⟩
  · by_cases h : u < 1 / 2
    · simpa only [hK, if_pos h] using hF _
    · simpa only [hK, if_neg h] using hG _
  · have c : Continuous fun p : ℝ × ℝ × ℂ => p.1 := continuous_fst
    rcases lt_or_ge p.1 (2 / 3) with hp | hp
    · refine (contMDiff_reparam i (hs i) (φ := fun u => Real.smoothTransition (3 * u))
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)) p).congr_of_eventuallyEq
          ?_
      filter_upwards [c.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      rw [e₁ q.1 hq]
    · refine (contMDiff_reparam i (hs' i) (φ := fun u => Real.smoothTransition (3 * u - 2))
        (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
          p).congr_of_eventuallyEq ?_
      filter_upwards [c.continuousAt.eventually (lt_mem_nhds (show (1 / 3 : ℝ) < p.1 by linarith))]
        with q hq
      rw [e₂ q.1 hq]
  · rw [e₁ 0 (by norm_num)]
    simp
  · rw [e₂ 1 (by norm_num)]
    norm_num

/-- **Link with the source.** It is enough that the family is defined and smooth over the unit
interval. -/
theorem areIsotopic_iff_unitInterval : AreIsotopic I Y T T' ↔
    ∃ F : ℝ → Fin n → ℝ × ℂ → M, (∀ u ∈ Icc (0 : ℝ) 1, IsFramedLink I Y (F u)) ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) I ∞
        (fun p : ℝ × ℝ × ℂ => F p.1 i p.2) (Icc 0 1 ×ˢ univ)) ∧ F 0 = T ∧ F 1 = T' := by
  constructor
  · rintro ⟨F, hF, hs, h0, h1⟩
    exact ⟨F, fun u _ => hF u, fun i => (hs i).contMDiffOn, h0, h1⟩
  · rintro ⟨F, hF, hs, h0, h1⟩
    have hm : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    refine ⟨fun u => F (Real.smoothTransition u), fun u => hF _ (hm u), fun i => ?_, ?_, ?_⟩
    · have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      exact (hs i).comp_contMDiff ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
        fun p => ⟨hm p.1, mem_univ _⟩
    · simpa using h0
    · simpa using h1

/-- **Property.** In `ℝ³` the linking number of a circle and of its parallel does not change under an
isotopy of framed links. -/
theorem lk_eq_of_areIsotopic {Y : Set (EuclideanSpace ℝ (Fin 3))}
    {T T' : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : AreIsotopic (𝓡 3) Y T T') (i : Fin n)
    {w : ℂ} (hw : w ≠ 0) :
    lk (fun t => T i (t, 0)) (fun t => T i (t, w)) =
      lk (fun t => T' i (t, 0)) fun t => T' i (t, w) := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  have hc : ∀ z : ℂ, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i (p.2, z) := fun z =>
    ((hs i).comp ((contDiff_fst (E := ℝ) (F := ℝ)).contMDiff.prodMk
      (contDiff_snd.contMDiff.prodMk contMDiff_const))).contDiff.of_le ENat.LEInfty.out
  exact LkSanity.lk_eq_of_family (hc 0) (hc w) (fun u t => (hF u).periodic i t 0)
    (fun u t => (hF u).periodic i t w)
    (fun u s t e => hw ((hF u).injective i i s t 0 w e).2.1.symm) 0 1

/-- **Non-example.** The framing counts: the tubes around the round circle that are turned `k` and `l`
times along the circle are not isotopic for `k ≠ l`. -/
theorem eq_of_areIsotopic_twisted {k l : ℤ}
    (h : AreIsotopic (𝓡 3) univ (fun _ : Fin 1 => twistedFun k) fun _ => twistedFun l) : k = l := by
  have e : ∀ k : ℤ, lk (fun t => twistedFun k (t, 0)) (fun t => twistedFun k (t, 1)) = -k :=
    fun k => by
      have e0 : (fun t => twistedFun k (t, 0)) = unknotCurve := funext fun t => by
        rw [twistedFun, Tube.twistMap, mul_zero]
        exact ExpTube.tubeFun_zero t
      rw [e0, LkSanity.lk_eq_curveLinkingNumber]
      exact Link.curveLinkingNumber_eq_of_linkingIntegral_eq (linkingIntegral_twistedFun k)
  have := lk_eq_of_areIsotopic h 0 one_ne_zero
  rw [e, e] at this
  exact neg_injective this

/-! ### Trivialised links -/

/-- **Property.** A framed link in a three-manifold is a trivialised link. -/
theorem isTrivialisedLink_of_isFramedLink {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {Y : Set M}
    {T : Fin n → ℝ × ℂ → M} (h : IsFramedLink (𝓡 3) Y T) : IsTrivialisedLink T where
  contMDiff := h.contMDiff
  periodic := h.periodic
  isLocalDiffeomorphAt i _ :=
    isLocalDiffeomorphAt_of_injective (h.contMDiff i) (h.mfderiv_injective i _)
  injective_core i j s t e := ⟨(h.injective i j s t 0 0 e).1, (h.injective i j s t 0 0 e).2.2⟩

/-- **Example.** The solid torus that covers itself is a trivialised link: only its points near the
circle count. -/
theorem isTrivialisedLink_folded : IsTrivialisedLink (fun _ : Fin 1 => ExpTube.foldedFun) where
  contMDiff _ := ExpTube.contMDiff_foldedFun
  periodic _ := ExpTube.foldedFun_add_two_pi
  isLocalDiffeomorphAt _ _ := isLocalDiffeomorphAt_of_injective ExpTube.contMDiff_foldedFun
    (ExpTube.mfderiv_foldedFun_injective _)
  injective_core _ _ _ _ e := ⟨Subsingleton.elim _ _, by
    rw [ExpTube.foldedFun_zero, ExpTube.foldedFun_zero] at e
    exact (unknot.injective (i := 0) (j := 0) e).2⟩

/-- The differential of a trivialised link along a circle is a linear isomorphism. -/
def frameEquiv {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {T : Fin n → ℝ × ℂ → M} (h : IsTrivialisedLink T) (i : Fin n) (t : ℝ) :
    (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (h.isLocalDiffeomorphAt i t).mfderivToContinuousLinearEquiv (by simp)

/-- **Non-example.** A map that does not depend on the normal directions is no trivialisation. -/
theorem not_isTrivialisedLink_fst :
    ¬ IsTrivialisedLink (fun (_ : Fin 1) (p : ℝ × ℂ) => unknotCurve p.1) := fun h => by
  have e := mfderiv_comp_curve (h.contMDiff 0) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
  have e0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun _ : ℝ => unknotCurve 0) 0 = 0 := mfderiv_const
  have e' : frameEquiv h 0 0 (0, 1) = frameEquiv h 0 0 0 := by
    rw [map_zero]
    exact e.symm.trans (congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ 1) e0)
  simpa using (frameEquiv h 0 0).injective e'

/-- **Non-example.** The maps are smooth everywhere, not only near the circles. -/
theorem not_isTrivialisedLink_cut :
    ¬ IsTrivialisedLink (fun (_ : Fin 1) (p : ℝ × ℂ) => if ‖p.2‖ < 1 then ExpTube.tubeFun p else 0) :=
  fun h => by
  have hc : Continuous fun r : ℝ =>
      (if ‖((0, (r : ℂ)) : ℝ × ℂ).2‖ < 1 then ExpTube.tubeFun (0, (r : ℂ)) else 0 :
        EuclideanSpace ℝ (Fin 3)) 0 :=
    (PiLp.continuous_apply 2 _ 0).comp ((h.contMDiff 0).continuous.comp
      (continuous_const.prodMk Complex.continuous_ofReal))
  have hs : Ico (0 : ℝ) 1 ⊆ {r : ℝ | 1 ≤ (if ‖((0, (r : ℂ)) : ℝ × ℂ).2‖ < 1 then
      ExpTube.tubeFun (0, (r : ℂ)) else 0 : EuclideanSpace ℝ (Fin 3)) 0} := fun r hr => by
    have hr' : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact hr.2
    simp only [mem_ofPred_eq, if_pos hr', ExpTube.tubeFun_apply_zero]
    simpa using hr.1
  have h1 := closure_minimal hs (isClosed_le continuous_const hc)
  rw [closure_Ico zero_ne_one] at h1
  have h2 := h1 (right_mem_Icc.2 zero_le_one)
  norm_num at h2

/-- **Property.** The derivatives in the directions of `ℂ` frame the normal bundles of the circles. -/
theorem linearIndependent_of_isTrivialisedLink {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {T : Fin n → ℝ × ℂ → M} (h : IsTrivialisedLink T)
    (i : Fin n) (t : ℝ) :
    LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => T i (t, 0)) t (1 : ℝ),
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, 0) (0, 1),
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, 0) (0, Complex.I)] := by
  have e1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => T i (t, 0)) t (1 : ℝ) = frameEquiv h i t (1, 0) :=
    mfderiv_comp_curve (h.contMDiff i) (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ))
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have e2 : frameEquiv h i t (g 0 • (1, 0) + g 1 • (0, 1) + g 2 • (0, Complex.I)) =
      frameEquiv h i t 0 := by
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, ← e1]
    rw [Fin.sum_univ_three] at hg
    exact hg
  have e3 := (frameEquiv h i t).injective e2
  have e4 := congrArg Prod.fst e3
  have e5 := congrArg (fun p : ℝ × ℂ => p.2.re) e3
  have e6 := congrArg (fun p : ℝ × ℂ => p.2.im) e3
  simp at e4 e5 e6
  intro j
  fin_cases j
  exacts [e4, e5, e6]

/-- **Property.** Every trivialised link of `ℝ³` becomes a framed link when the discs are made
small. -/
theorem exists_isFramedLink_of_isTrivialisedLink {T : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : IsTrivialisedLink T) :
    ∃ ε > 0, IsFramedLink (𝓡 3) univ
      fun i p => T i (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) := by
  let L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
    { toFun i t := T i (t, 0)
      contMDiff' i := contMDiff_comp_curve (h.contMDiff i) contDiff_id contDiff_const
      periodic' i t := h.periodic i t 0
      mfderiv_ne_zero' i t := mfderiv_comp_curve_ne_zero (h.contMDiff i) (hasDerivAt_id t)
        (hasDerivAt_const t 0) (by simp) (frameEquiv h i t).injective
      injective' := h.injective_core }
  have hs : ∀ i, ContDiff ℝ ∞ (T i) := fun i => by
    have := h.contMDiff i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  obtain ⟨ε, hε, -, U, hU⟩ := Tube.exists_eq_comp_univBall L T hs h.periodic (fun _ _ => rfl)
    (fun i t => ⟨frameEquiv h i t, Tube.mfderiv_eq_fderiv_of_euclidean _ _⟩) one_pos
  exact ⟨ε, hε, (isFramedLink_univ_iff _).2 ⟨L, U, hU⟩⟩

end

end Published2.LevelDiagram.FramedLinkSanity
