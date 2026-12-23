/-
Values of nodes with one tube slid over another.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelMap
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Transport
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Banded
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Coordinates
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Pair

/-!
# Sliding a tube keeps the value of a node

When a tube of a node is slid over another along a chart, the loops read in space beside a
surgery link of the level differ by a detour round the circle of the tube slid over.  So when the
weight on the circles absorbs each of its colours and is the same on dual classes the value is
kept.

## Main results

* `HandleCalculus.HasNodeValue.of_isSlide`: a slide keeps the value.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Set Filter Function Real
open scoped Manifold ContDiff Topology
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree qdim)

namespace HandleCalculus

open Cerf Detour

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The framed core of a tube which runs over the graph of a profile in a chart of a slide, in
the coordinates of the chart. -/
theorem nodeBand_eq_of_graph {N : Cerf.Node M} {a : Fin N.count} {Φ : ℂ × ℝ → M} {f : ℝ → ℝ}
    (hf : Profile f) (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ slideDomain)
    (hper : ∀ s w, N.tube a (s + 2 * π, w) = N.tube a (s, w))
    (h : ∀ (x : ℝ) (w : ℂ), |x| < 8 → ‖w‖ ≤ 1 →
      N.tube a (x / 16, w) = Φ (⟨x, f x + w.re / 8⟩, w.im / 8))
    {t : ℝ} (ht : |windowX t| < 8) :
    nodeBand N a t = tangentMap 𝓘(ℝ, Model) (𝓡 4) (Φ ∘ planeModel)
      (⟨((windowX t, f (windowX t)), 0), ((0, 1 / 8), 0)⟩ : TangentBundle 𝓘(ℝ, Model) Model) := by
  set m : ℝ := ((round t : ℤ) : ℝ)
  let P : ℝ × ℂ → Model := fun x =>
    ((16 * (x.1 - m * (2 * π)), f (16 * (x.1 - m * (2 * π))) + Complex.reCLM x.2 / 8),
      Complex.imCLM x.2 / 8)
  have hX : 16 * (2 * π * t - m * (2 * π)) = windowX t := by
    rw [windowX]
    ring
  have hP0 : P (2 * π * t, 0) = ((windowX t, f (windowX t)), 0) := by simp [P, hX]
  have hPd : DifferentiableAt ℝ P (2 * π * t, 0) := by
    have := hf.contDiff.differentiable (by simp)
    fun_prop
  have hmem : planeModel (P (2 * π * t, 0)) ∈ slideDomain := by
    rw [hP0, planeModel_mem_slideDomain]
    refine ⟨?_, ht, (hf.abs_lt _).trans_le (by norm_num), by norm_num⟩
    show 1 / 4 < windowX t ^ 2 + f (windowX t) ^ 2
    linarith [hf.one_lt (windowX t)]
  have hΦd : MDifferentiableAt 𝓘(ℝ, Model) (𝓡 4) (Φ ∘ planeModel) (P (2 * π * t, 0)) :=
    ((hΦ.contMDiffAt (isOpen_slideDomain.mem_nhds hmem)).mdifferentiableAt (by simp)).comp _
      planeModel.differentiableAt.mdifferentiableAt
  have hev : ∀ᶠ x in 𝓝 (2 * π * t, (0 : ℂ)), N.tube a x = (Φ ∘ planeModel) (P x) := by
    have hc : Continuous fun x : ℝ × ℂ => 16 * (x.1 - m * (2 * π)) := by fun_prop
    filter_upwards [hc.abs.continuousAt.eventually_lt continuousAt_const
      (show |16 * (2 * π * t - m * (2 * π))| < 8 by rwa [hX]),
      (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        (show ‖(0 : ℂ)‖ < 1 by simp)] with x hx hw
    have hp : N.tube a (16 * (x.1 - m * (2 * π)) / 16 + m * (2 * π), x.2) =
        N.tube a (16 * (x.1 - m * (2 * π)) / 16, x.2) :=
      (show Periodic (fun s => N.tube a (s, x.2)) (2 * π) from fun s => hper s x.2).int_mul
        (round t) _
    rw [show 16 * (x.1 - m * (2 * π)) / 16 + m * (2 * π) = x.1 by ring, h _ _ hx hw.le] at hp
    exact hp
  have hv : HasDerivAt (fun r : ℝ => P (2 * π * t, (r : ℂ))) ((0, 1 / 8), 0) 0 := by
    simp only [P, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_re,
      Complex.ofReal_im, zero_div]
    exact ((hasDerivAt_const (0 : ℝ) _).prodMk (((hasDerivAt_id' (0 : ℝ)).div_const 8).const_add
      _)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [slideBand_eq hPd hΦd hev hv, hP0]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The framed core of a planar tube in a chart of a slide, in the coordinates of the chart. -/
theorem nodeBand_eq_of_planarTube {N : Cerf.Node M} {a : Fin N.count} {Φ : ℂ × ℝ → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ slideDomain)
    (h : ∀ s w, ‖w‖ ≤ 1 → N.tube a (s, w) = Φ (planarTube s w)) (t : ℝ) :
    nodeBand N a t = tangentMap 𝓘(ℝ, Model) (𝓡 4) (Φ ∘ planeModel)
      (⟨((cos (2 * π * t), sin (2 * π * t)), 0),
        ((cos (2 * π * t) / 8, sin (2 * π * t) / 8), 0)⟩ : TangentBundle 𝓘(ℝ, Model) Model) := by
  let P : ℝ × ℂ → Model := fun x => (((1 + Complex.reCLM x.2 / 8) * cos x.1,
    (1 + Complex.reCLM x.2 / 8) * sin x.1), Complex.imCLM x.2 / 8)
  have hP0 : P (2 * π * t, 0) = ((cos (2 * π * t), sin (2 * π * t)), 0) := by simp [P]
  have hPd : DifferentiableAt ℝ P (2 * π * t, 0) := by fun_prop
  have hmem : planeModel (P (2 * π * t, 0)) ∈ slideDomain := by
    rw [hP0, planeModel_mem_slideDomain]
    refine ⟨?_, (abs_cos_le_one _).trans_lt (by norm_num),
      (abs_sin_le_one _).trans_lt (by norm_num), by norm_num⟩
    show 1 / 4 < cos (2 * π * t) ^ 2 + sin (2 * π * t) ^ 2
    rw [cos_sq_add_sin_sq]
    norm_num
  have hΦd : MDifferentiableAt 𝓘(ℝ, Model) (𝓡 4) (Φ ∘ planeModel) (P (2 * π * t, 0)) :=
    ((hΦ.contMDiffAt (isOpen_slideDomain.mem_nhds hmem)).mdifferentiableAt (by simp)).comp _
      planeModel.differentiableAt.mdifferentiableAt
  have hev : ∀ᶠ x in 𝓝 (2 * π * t, (0 : ℂ)), N.tube a x = (Φ ∘ planeModel) (P x) := by
    filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (show ‖(0 : ℂ)‖ < 1 by simp)] with x hw
    rw [show P x = planeModel.symm (planarTube x.1 x.2) by
      rw [planeModel_symm_planarTube]; rfl, comp_apply, planeModel.apply_symm_apply]
    exact h _ _ hw.le
  have hv : HasDerivAt (fun r : ℝ => P (2 * π * t, (r : ℂ)))
      ((cos (2 * π * t) / 8, sin (2 * π * t) / 8), 0) 0 := by
    simp only [P, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_re,
      Complex.ofReal_im, zero_div]
    have h1 := ((hasDerivAt_id' (0 : ℝ)).div_const 8).const_add 1
    refine (HasDerivAt.prodMk ?_ ?_).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · simpa [div_eq_inv_mul] using h1.mul_const (cos (2 * π * t))
    · simpa [div_eq_inv_mul] using h1.mul_const (sin (2 * π * t))
  rw [slideBand_eq hPd hΦd hev hv, hP0]

/-- Vectors at points off a surgery link with one image in a copy of a level are equal. -/
theorem IsLevelCopy.eq_of_gluing_eq {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
    {Y : ClosedOrientedManifold 3} {j : Y.carrier → M} (hj : IsLevelCopy N o Y j)
    {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
    {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) {x y v w : E3} (hx : x ∉ F.toLink.image)
    (hy : y ∉ F.toLink.image)
    (h : tangentMap (𝓡 3) (𝓡 4) j (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨x, v⟩ : TangentBundle (𝓡 3) E3)) =
      tangentMap (𝓡 3) (𝓡 4) j (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨y, w⟩ : TangentBundle (𝓡 3) E3))) : x = y ∧ v = w := by
  have h' := hj.tangentMap_injective h
  obtain rfl : x = y := Canon.toSphereThree_injective (g.exterior_injective
    (fun hm => hx (Canon.toSphereThree_injective.mem_set_image.1 hm))
    (fun hm => hy (Canon.toSphereThree_injective.mem_set_image.1 hm))
    (congrArg Bundle.TotalSpace.proj h'))
  exact ⟨rfl, ((isLocalDiffeomorphAt_gluing g hx).mfderivToContinuousLinearEquiv
    (by simp)).injective (eq_of_heq (Bundle.TotalSpace.mk.inj h').2)⟩

/-- A time whose window parameter has size at least `32 π a` lies in `[a, 1 - a]` modulo one. -/
theorem Detour.mem_middle_of_le_abs_windowX {t a : ℝ} (ha : 32 * π * a ≤ |windowX t|) :
    ∃ m : ℤ, t - m ∈ Icc a (1 - a) := by
  have h32 : (0 : ℝ) < 32 * π := by positivity
  rw [windowX, abs_mul, abs_of_pos h32, mul_le_mul_iff_of_pos_left h32] at ha
  have hr := abs_sub_round t
  rcases le_total 0 (t - (round t : ℤ)) with h | h
  · rw [abs_of_nonneg h] at ha hr
    exact ⟨round t, ha, by linarith⟩
  · rw [abs_of_nonpos h] at ha hr
    refine ⟨round t - 1, ?_, ?_⟩ <;> push_cast <;> linarith

omit [IsManifold (𝓡 4) ∞ M] in
/-- Away from the window of a slide the slid tube has the old framed core. -/
theorem nodeBand_eq_of_far {N N' : Cerf.Node M} {e : Fin N.count ≃ Fin N'.count} {i : Fin N.count}
    (h : ∀ (s : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (∀ k : ℤ, 4 / 16 ≤ |s - k * (2 * π)|) →
      N'.tube (e i) (s, w) = N.tube i (s, w)) {t : ℝ} (ht : 4 < |windowX t|) :
    nodeBand N' (e i) t = nodeBand N i t := by
  have hev : N'.tube (e i) =ᶠ[𝓝 (2 * π * t, (0 : ℂ))] N.tube i := by
    have hc : ContinuousAt (fun x : ℝ × ℂ => x.1 / (2 * π)) (2 * π * t, 0) := by fun_prop
    have ht' : ∀ᶠ s in 𝓝 ((2 * π * t) / (2 * π)), 4 < |windowX s| :=
      eventually_lt_abs_windowX (by rwa [mul_div_cancel_left₀ _ two_pi_pos.ne'])
    filter_upwards [hc.eventually ht', (continuous_norm.comp
      continuous_snd).continuousAt.eventually_lt continuousAt_const
        (show ‖(0 : ℂ)‖ < 1 by simp)] with x hx hw
    refine h x.1 x.2 hw.le fun k => ?_
    have h2 := round_le (x.1 / (2 * π)) k
    rw [windowX, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 32 * π)] at hx
    have e1 : x.1 - k * (2 * π) = 2 * π * (x.1 / (2 * π) - k) := by field_simp
    rw [e1, abs_mul, abs_of_pos two_pi_pos]
    nlinarith [pi_pos]
  exact Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq (DFunLike.congr_fun hev.mfderiv_eq _))

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [Fintype (SimpleClass C)] [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]
  [Canon.IsFusionCategory k C] [Canon.IsFiniteSemisimpleSpherical k C]

variable [T2Space M]

/-- **A slide keeps the value of a node** when the weight on the circles absorbs each of its
colours and is the same on dual classes. -/
theorem HasNodeValue.of_isSlide {u : SimpleClass C → k} {c r : k} {N N' : Cerf.Node M}
    (hN : N.IsRegular) (hN' : N'.IsRegular) {o : Manifold.Orientation (𝓡 4) M} {z : k}
    (t : SimpleClass C ≃ SimpleClass C) (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
    (hu : ∀ s, u (t s) = u s)
    (hU : ∀ a, u a ≠ 0 → Absorbs (fun t : SimpleClass C => t.rep) u a.rep)
    (h : HasNodeValue u c r N o z) (hS : N.IsSlide N') : HasNodeValue u c r N' o z := by
  classical
  obtain ⟨Y, j, T, F, K, e₀, hj, hT, ⟨hKF, τ, ψ, σ, hτ, g, hK⟩, rfl⟩ := h
  obtain ⟨hlow, hlevel, e, i, i₂, Φ, hΦ⟩ := hS
  obtain ⟨ψ', σ', η, O, q₀, g', hread, hη, hη', hO, hOs, hq, hqi, hqd, hplate, hq₀⟩ :=
    exists_slide_coordinates hN hj hKF g e₀ (fun a s => by rw [hK, hT]) hΦ
  obtain ⟨hne, hΦs, hΦi, -, -, hdis, hkeep, htubej, hin, hline, hfar⟩ := hΦ
  have hap : K.IsApart F := isApart_of_disjoint hKF
  set U := K.join F hap
  set i' : Fin U.numComponents := Fin.castAdd F.numComponents (e₀ i)
  set j' : Fin U.numComponents := Fin.castAdd F.numComponents (e₀ i₂)
  have hUl : ∀ b s, U.curve (Fin.castAdd F.numComponents b) s = K.curve b s ∧
      U.framing (Fin.castAdd F.numComponents b) s = K.framing b s := fun b s =>
    ⟨congrFun (SpatialFramedLink.join_curve_left hap b) s,
      congrFun (SpatialFramedLink.join_framing_left hap b) s⟩
  have hKoff : ∀ b s, K.curve b s ∉ F.toLink.image := fun b s hm =>
    disjoint_left.1 hKF (K.toFramedLink.proj_band_mem_image b s)
      ((image_toFramedLink F).symm ▸ hm)
  set χ := ψ' ∘ toSphereThree
  have hread' : ∀ a s, tangentMap (𝓡 3) (𝓡 4) j (tangentMap (𝓡 3) (𝓡 3) χ
      (⟨K.curve (e₀ a) s, K.framing (e₀ a) s⟩ : TangentBundle (𝓡 3) E3)) = nodeBand N a s :=
    hread
  have hident : ∀ a s, ∀ p ∈ O, ∀ v : Model, nodeBand N a s =
      tangentMap 𝓘(ℝ, Model) (𝓡 4) (Φ ∘ planeModel) (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Model) Model) →
      U.curve (Fin.castAdd _ (e₀ a)) s = q₀ p ∧
        U.framing (Fin.castAdd _ (e₀ a)) s = fderiv ℝ q₀ p v := fun a s p hp v e' => by
    rw [(hUl _ s).1, (hUl _ s).2]
    refine hj.eq_of_gluing_eq g' (hKoff _ s) (hq₀ p hp).1 ?_
    rw [hread', e']
    exact ((hq₀ p hp).2 v).symm
  have hlineU : ∀ s, |windowX s| < 8 → (((windowX s, -3), 0) : Model) ∈ O →
      U.curve i' s = q₀ ((windowX s, -3), 0) ∧
        U.framing i' s = fderiv ℝ q₀ ((windowX s, -3), 0) ((0, 1 / 8), 0) := fun s hs hp =>
    hident i s _ hp _ (nodeBand_eq_of_graph (f := fun _ => -3) profile_line hΦs
      (fun s w => hN.isTubeSystem.periodic i s w) (fun x w hx hw => (hline x w hx hw).1) hs)
  have hcircU : ∀ s, (((cos (2 * π * s), sin (2 * π * s)), 0) : Model) ∈ O →
      U.curve j' s = q₀ ((cos (2 * π * s), sin (2 * π * s)), 0) ∧
        U.framing j' s = fderiv ℝ q₀ ((cos (2 * π * s), sin (2 * π * s)), 0)
          ((cos (2 * π * s) / 8, sin (2 * π * s) / 8), 0) := fun s hp =>
    hident i₂ s _ hp _ (nodeBand_eq_of_planarTube hΦs htubej s)
  -- the closed sets the box is to avoid
  let W₀ : ℝ → ℝ := fun ε => (5 + min ε 1) / (32 * π)
  let A : ℝ → Set E3 := fun ε => (⋃ l ∈ ({i', j'}ᶜ : Set (Fin U.numComponents)),
    range (U.curve l)) ∪ U.curve i' '' Icc (W₀ ε) (1 - W₀ ε)
  have hA : ∀ ε, 0 < ε → IsClosed (A ε) := fun ε _ =>
    ((toFinite _).isClosed_biUnion fun l _ =>
      ((U.periodic l).compact_of_continuous one_ne_zero (U.smooth l).continuous).isClosed).union
        (isCompact_Icc.image (U.smooth i').continuous).isClosed
  have hAq : ∀ ε, 0 < ε → ∀ P ∈ plate η, q₀ (P, 0) ∉ A ε := by
    intro ε hε P hP hm
    obtain ⟨hoff, hval⟩ := hq₀ _ (hplate P hP)
    have hpr := hOs (hplate P hP)
    -- a point of a tube at the image of the plate
    have hmeet : ∀ a s, U.curve (Fin.castAdd _ (e₀ a)) s = q₀ (P, 0) →
        N.tube a (2 * π * s, 0) = Φ (planeModel (P, 0)) := fun a s e' => by
      have h1 := congrArg Bundle.TotalSpace.proj (hread' a s)
      rw [← (hUl _ s).1] at h1
      change j (χ (U.curve _ s)) = _ at h1
      rw [e'] at h1
      exact h1.symm.trans (congrArg Bundle.TotalSpace.proj (hval 0))
    have himg : ∀ a s, U.curve (Fin.castAdd _ (e₀ a)) s = q₀ (P, 0) →
        N.tube a (2 * π * s, 0) ∈ Φ '' slideDomain := fun a s e' =>
      ⟨_, planeModel_mem_slideDomain.2 hpr, (hmeet a s e').symm⟩
    rcases hm with hm | ⟨s, hs, e'⟩
    · obtain ⟨l, hl, s, e'⟩ := mem_iUnion₂.1 hm
      induction l using Fin.addCases with
      | left b =>
        obtain ⟨a, rfl⟩ := e₀.surjective b
        refine disjoint_left.1 (hdis a (fun e1 => hl (.inl (by rw [e1]))) fun e1 =>
          hl (.inr (congrArg (fun a => Fin.castAdd F.numComponents (e₀ a)) e1))) (himg a s e') ?_
        exact ⟨_, ⟨mem_univ _, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩
      | right b =>
        rw [SpatialFramedLink.join_curve_right hap b] at e'
        exact hoff (mem_iUnion.2 ⟨b, s, e'⟩)
    · obtain ⟨x, m, hx, hsx⟩ := hin _ _ (by simp) (himg i s e')
      have h1 := hmeet i s e'
      have hper : N.tube i (x / 16 + m * (2 * π), 0) = N.tube i (x / 16, 0) :=
        (show Periodic (fun y => N.tube i (y, (0 : ℂ))) (2 * π) from
          fun y => hN.isTubeSystem.periodic i y 0).int_mul m (x / 16)
      rw [hsx, hper, (hline x 0 hx (by simp)).1] at h1
      have hd : ((⟨x, -3 + (0 : ℂ).re / 8⟩ : ℂ), (0 : ℂ).im / 8) = planeModel ((x, -3), 0) := by
        simp [planeModel_apply]
      rw [hd] at h1
      have hxP := planeModel.injective (hΦi (planeModel_mem_slideDomain.2
        ⟨by show 1 / 4 < x ^ 2 + (-3) ^ 2; nlinarith, hx, by norm_num, by norm_num⟩)
        (planeModel_mem_slideDomain.2 hpr) h1)
      have hx5 : |x| ≤ 5 := by
        rw [show x = P.1 from congrArg (fun p : Model => p.1.1) hxP]
        exact hP.2.1
      have hs' : s = x / (32 * π) + m := by
        field_simp at hsx ⊢
        linarith
      have hW : |x / (32 * π)| < W₀ ε := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 32 * π)]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        have : 0 < min ε 1 := lt_min hε one_pos
        linarith
      obtain ⟨hx1, hx2⟩ := abs_lt.1 hW
      rcases le_or_gt m 0 with hm' | hm'
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm'
        linarith [hs.1]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        linarith [hs.2]
  obtain ⟨q, δ, ε, hch, hε, hjets, hbox, hext⟩ :=
    exists_isModelChart hO hq hqi hqd hη hplate hA hAq
  -- the site
  have hmemA : ∀ l, l ≠ i' → l ≠ j' → ∀ s, U.curve l s ∈ A ε := fun l h1 h2 s =>
    .inl (mem_iUnion₂.2 ⟨l, fun hm => hm.elim h1 fun hm => h2 hm, s, rfl⟩)
  have hplate3 : ∀ X, |X| ≤ 5 → ((X, -3) : ℝ × ℝ) ∈ plate η := fun X hX =>
    ⟨by show 1 - η ≤ X ^ 2 + (-3) ^ 2; nlinarith, hX, by norm_num⟩
  have hs : IsSite U i' j' η δ q :=
    { chart := hch
      ne := fun e' => hne (e₀.injective (Fin.castAdd_injective _ _ e'))
      line := fun X hX => by
        have hw : windowX (X / (32 * π)) = X := by simpa using windowX_add_int hX 0
        obtain ⟨h1, h2⟩ := hjets _ (hplate3 X hX.le)
        have h3 := hlineU (X / (32 * π)) (by rw [hw]; linarith)
          (by rw [hw]; exact hplate _ (hplate3 X hX.le))
        rw [hw] at h3
        rw [h1, h2]
        exact h3
      window := fun s hm => by
        by_contra h5
        rw [not_lt] at h5
        rcases lt_or_ge |windowX s| (5 + min ε 1) with h6 | h6
        · obtain ⟨hp, hnot⟩ := hext _ h5 (h6.trans_le (by gcongr; exact min_le_left _ _))
          refine hnot ?_
          rw [← (hlineU s (h6.trans_le (by linarith [min_le_right ε 1])) hp).1]
          exact hm
        · obtain ⟨m, hsm⟩ := mem_middle_of_le_abs_windowX (t := s) (a := W₀ ε)
            (by rwa [mul_div_cancel₀ _ (by positivity)])
          refine disjoint_left.1 hbox hm (.inr ⟨_, hsm, ?_⟩)
          simpa using (U.periodic i').sub_int_mul_eq m
      circle := fun s => by
        have hP : ((cos (2 * π * s), sin (2 * π * s)) : ℝ × ℝ) ∈ plate η :=
          ⟨by show 1 - η ≤ cos _ ^ 2 + sin _ ^ 2; rw [cos_sq_add_sin_sq]; linarith,
            (abs_cos_le_one _).trans (by norm_num), (abs_sin_le_one _).trans (by norm_num)⟩
        obtain ⟨h1, h2⟩ := hjets _ hP
        rw [h1, h2]
        exact hcircU s (hplate _ hP)
      others := fun l h1 h2 s hm => disjoint_left.1 hbox hm (hmemA l h1 h2 s) }
  -- the stage and its loops
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let S := hs.stage profile_slideGraph 0 h0
  let K' : SpatialFramedLink :=
    { numComponents := K.numComponents
      curve := fun b => S.curve (Fin.castAdd F.numComponents b)
      smooth := fun b => S.smooth _
      periodic := fun b => S.periodic _
      deriv_ne_zero := fun b => S.deriv_ne_zero _
      eq_imp := fun a b s s' e' =>
        ⟨Fin.castAdd_injective _ _ (S.eq_imp _ _ s s' e').1, (S.eq_imp _ _ s s' e').2⟩
      framing := fun b => S.framing (Fin.castAdd F.numComponents b)
      isFraming := fun b => S.isFraming _ }
  have hcn : ∀ (b : Fin K.numComponents) (l : Fin F.numComponents),
      Fin.castAdd F.numComponents b ≠ Fin.natAdd K.numComponents l := fun b l e' => by
    have := congrArg Fin.val e'
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hSr : ∀ l, hs.stageCurve slideGraph 0 (Fin.natAdd K.numComponents l) = F.curve l ∧
      hs.stageField slideGraph 0 0 (Fin.natAdd K.numComponents l) = F.framing l := fun l => by
    have h1 : Fin.natAdd K.numComponents l ≠ i' := (hcn _ _).symm
    have h2 : Fin.natAdd K.numComponents l ≠ j' := (hcn _ _).symm
    exact ⟨(hs.stageCurve_of_ne _ _ h1 h2).trans (SpatialFramedLink.join_curve_right hap l),
      (hs.stageField_of_ne _ _ _ h1 h2).trans (SpatialFramedLink.join_framing_right hap l)⟩
  have hKF' : Disjoint K'.toFramedLink.image F.toFramedLink.image := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨b, s, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    obtain ⟨l, s', e'⟩ := Canon.FramedLink.mem_image.1 hx'
    exact hcn b l (S.eq_imp _ _ s s'
      (e'.symm.trans (congrFun (hSr l).1 s').symm)).1
  have hband : ∀ a s, tangentMap (𝓡 3) (𝓡 4) j (tangentMap (𝓡 3) (𝓡 3) χ
      (⟨K'.curve (e₀ a) s, K'.framing (e₀ a) s⟩ : TangentBundle (𝓡 3) E3)) =
        nodeBand N' (e a) s := by
    intro a s
    by_cases ha : a = i
    · subst ha
      show tangentMap _ _ j (tangentMap _ _ χ
        ⟨hs.stageCurve slideGraph 0 i' s, hs.stageField slideGraph 0 0 i' s⟩) = _
      rw [hs.stageCurve_line, hs.stageField_line]
      rcases lt_or_ge |windowX s| 5 with h5 | h5
      · have hP : ((windowX s, slideGraph (windowX s)) : ℝ × ℝ) ∈ plate η :=
          ⟨by
            show 1 - η ≤ windowX s ^ 2 + slideGraph (windowX s) ^ 2
            linarith [profile_slideGraph.one_lt (windowX s)],
            h5.le, (profile_slideGraph.abs_lt _).le⟩
        obtain ⟨h1, h2⟩ := hjets _ hP
        rw [lineCurve, if_pos h5, lineField, if_pos h5, h1, h2, (hq₀ _ (hplate _ hP)).2]
        rw [show lineVector 0 (windowX s) = ((0, 1 / 8), 0) by simp [lineVector]]
        exact (nodeBand_eq_of_graph profile_slideGraph hΦs
          (fun s w => hN'.isTubeSystem.periodic (e a) s w)
          (fun x w hx hw => (hline x w hx hw).2) (h5.trans (by norm_num))).symm
      · rw [hs.lineCurve_eq profile_slideGraph (by linarith),
          hs.lineField_eq profile_slideGraph 0 (by linarith), (hUl _ s).1, (hUl _ s).2, hread',
          nodeBand_eq_of_far hfar (by linarith)]
    · have hk : hs.stageCurve slideGraph 0 (Fin.castAdd _ (e₀ a)) =
            U.curve (Fin.castAdd _ (e₀ a)) ∧
          hs.stageField slideGraph 0 0 (Fin.castAdd _ (e₀ a)) =
            U.framing (Fin.castAdd _ (e₀ a)) := by
        by_cases ha₂ : a = i₂
        · subst ha₂
          exact ⟨(hs.stageCurve_circle _ _).trans hs.circleCurve_zero.1,
            (hs.stageField_circle _ _ _).trans hs.circleCurve_zero.2⟩
        · have h1 : Fin.castAdd F.numComponents (e₀ a) ≠ i' := fun e' =>
            ha (e₀.injective (Fin.castAdd_injective _ _ e'))
          have h2 : Fin.castAdd F.numComponents (e₀ a) ≠ j' := fun e' =>
            ha₂ (e₀.injective (Fin.castAdd_injective _ _ e'))
          exact ⟨hs.stageCurve_of_ne _ _ h1 h2, hs.stageField_of_ne _ _ _ h1 h2⟩
      show tangentMap _ _ j (tangentMap _ _ χ
        ⟨hs.stageCurve slideGraph 0 (Fin.castAdd _ (e₀ a)) s,
          hs.stageField slideGraph 0 0 (Fin.castAdd _ (e₀ a)) s⟩) = _
      rw [hk.1, hk.2, (hUl _ s).1, (hUl _ s).2, hread']
      unfold nodeBand
      rw [hkeep a ha]
  have hcount : N'.count = N.count := by simpa using (Fintype.card_congr e).symm
  refine ⟨Y, j, fun b s => tangentMap (𝓡 3) (𝓡 3) χ (K'.toFramedLink.band (e₀ (e.symm b)) s), F,
    K', e.symm.trans e₀, hj.of_low_eq hN hN' hlow hlevel, fun b s => ?_,
    ⟨hKF', τ, ψ', σ', hτ, g', fun _ _ => rfl⟩, ?_⟩
  · exact (hband (e.symm b) s).trans (by rw [e.apply_symm_apply])
  -- the value
  rw [hcount]
  refine congrArg (· / _) (congrArg (· / _) ?_)
  let W : Fin (K.numComponents + F.numComponents) → SimpleClass C → k :=
    Fin.append (fun _ => u) fun _ s => qdim k s.rep
  have hap' : K'.IsApart F := isApart_of_disjoint hKF'
  have hqdual : ∀ s : SimpleClass C, qdim k (t s).rep = qdim k s.rep := fun s =>
    (Canon.qdim_congr (ht s).some).trans (Canon.qdim_rightDual _)
  have hdual : ∀ l s, W l (t s) = W l s := fun l => by
    induction l using Fin.addCases with
    | left l => simpa [W] using hu
    | right l => simpa [W] using hqdual
  have hiso : S.IsIsotopicVia (K'.join F hap') (Equiv.refl _) := by
    have hJ : ∀ l, (K'.join F hap').curve l = S.curve l ∧
        (K'.join F hap').framing l = S.framing l := fun l => by
      induction l using Fin.addCases with
      | left l =>
        exact ⟨SpatialFramedLink.join_curve_left hap' l,
          SpatialFramedLink.join_framing_left hap' l⟩
      | right l =>
        exact ⟨(SpatialFramedLink.join_curve_right hap' l).trans (hSr l).1.symm,
          (SpatialFramedLink.join_framing_right hap' l).trans (hSr l).2.symm⟩
    exact SpatialFramedLink.isIsotopicVia_of_family (F := S) (G := K'.join F hap') (Equiv.refl _)
      (H := fun l _ => S.curve l) (W := fun l _ => S.framing l)
      (fun l => (S.smooth l).comp contDiff_snd)
      (fun l => (S.isFraming l).smooth.comp contDiff_snd) (fun l _ => S.periodic l)
      (fun l _ => S.deriv_ne_zero l) (fun _ => S.eq_imp) (fun l _ => S.isFraming l) (fun _ => rfl)
      (fun _ => rfl) (fun l => (hJ l).1.symm) fun l => (hJ l).2.symm
  obtain ⟨dU, hdU⟩ := U.exists_isNumberedDiagram
  obtain ⟨dS, hdS⟩ := S.exists_isNumberedDiagram
  obtain ⟨dK, hdK⟩ := (K'.join F hap').exists_isNumberedDiagram
  rw [pairSum_eq_weightedSum (fun _ => u) hap hdU, pairSum_eq_weightedSum (fun _ => u) hap' hdK]
  exact (hs.weightedSum_eq h0 t ht W hdual (fun a ha => by
      simp only [W, i', j', Fin.append_left] at ha ⊢
      exact hU a ha) hdU hdS).trans (weightedSum_eq_of_isIsotopicVia hiso W hdS hdK)

end HandleCalculus

end
