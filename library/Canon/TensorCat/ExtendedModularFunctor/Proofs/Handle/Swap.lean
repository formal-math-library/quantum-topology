/-
Handle cobordisms read with the two glued circles in the other order.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.ArcFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.SwapGluing

/-!
# Handles with the circles in the other order

A handle space of a gluing of `a` and `b` is one of the gluing read from `b` to `a`, and the
column of the arc is turned round.  If a diffeomorphism of space, supported in the open cube,
carries an expression turned round onto another one, a handle cobordism with the first expression
is one of the gluing in the other order with the second.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.comp_bordismEquiv`.
* `BordismPresentation.ModularFunctor.IsHandleMap.swap`.
* `BordismPresentation.ModularFunctor.IsHandle.swap`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B B' : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ}

/-- **A handle space carried by an equivalence of cobordisms is a handle space.** -/
theorem IsHandleMap.comp_bordismEquiv (hq : IsHandleMap G X Y B q r)
    (ψ : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B'.carrier)
    (hψ : CGP.IsBordismEquiv B B' ψ) : IsHandleMap G X Y B' (ψ ∘ q) r := by
  obtain ⟨-, ⟨ε, hε, hi⟩, ε', hε', ho⟩ := hψ
  have hi0 : ∀ x, ψ (B.inEnd x) = B'.inEnd x := fun x =>
    hi (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε)
  have ho0 : ∀ x, ψ (B.outEnd x) = B'.outEnd x := fun x =>
    ho (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε')
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  obtain ⟨δ', hδ', hout⟩ := hq.eq_outCollar
  exact {
    radius_pos := hq.radius_pos
    radius_le := hq.radius_le
    continuousOn := ψ.continuous.comp_continuousOn hq.continuousOn
    surjOn := fun y _ => by
      obtain ⟨p, hp, he⟩ := hq.surjOn (mem_univ (ψ.symm y))
      exact ⟨p, hp, by rw [comp_apply, he, ψ.apply_symm_apply]⟩
    eq_iff := fun p hp p' hp' => ψ.injective.eq_iff.trans (hq.eq_iff p hp p' hp')
    bottom := fun x => (congrArg ψ (hq.bottom x)).trans (hi0 x)
    top_body := fun x hx => (congrArg ψ (hq.top_body x hx)).trans (ho0 _)
    top_disc := fun j z hz => (congrArg ψ (hq.top_disc j z hz)).trans (ho0 _)
    eq_inCollar := ⟨min δ ε, lt_min hδ hε, fun i z hz t ht => by
      rw [comp_apply, hin i z hz t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩]
      exact hi _ (by simpa [Manifold.halfLineMk, max_eq_left ht.1] using
        ht.2.trans_le (min_le_right _ _))⟩
    eq_outCollar := ⟨min δ' ε', lt_min hδ' hε', fun j z hz t ht => by
      rw [comp_apply, hout j z hz t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩]
      exact ho _ (by simpa [Manifold.halfLineMk, max_eq_left ht.1] using
        ht.2.trans_le (min_le_right _ _))⟩
    regular_keep := fun j p hp => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B'.carrier
      (hq.regular_keep j p hp) (ψ.isLocalDiffeomorph _)
    regular_arc := fun p hp => by
      have h : arcMap X a b (ψ ∘ q) = ψ ∘ arcMap X a b q := by
        funext w
        simp only [arcMap, comp_apply]
        split_ifs <;> rfl
      rw [h]
      exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B'.carrier (hq.regular_arc p hp)
        (ψ.isLocalDiffeomorph _) }

/-- The coordinates about the arc read from the other circle. -/
theorem IsHandleMap.arcMap_swap (hq : IsHandleMap G X Y B q r) {p : ℂ × ℝ}
    (hz : p.1 ∈ closedBall (0 : ℂ) 1) :
    arcMap X b a q p = arcMap X a b q (seamReflection p.1, 2 - p.2) := by
  have hz' : seamReflection p.1 ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 ((norm_seamReflection _).trans_le (mem_closedBall_zero_iff.1 hz))
  simp only [arcMap]
  rcases lt_trichotomy p.2 1 with h | h | h
  · rw [if_pos h.le, if_neg (by linarith), sub_sub_cancel]
    simp [seamReflection]
  · rw [if_pos h.le, if_pos (by linarith), h, show (2 : ℝ) - 1 = 1 by norm_num]
    refine (hq.eq_iff _ ⟨mem_univ _, zero_le_one, le_rfl⟩ _ ⟨mem_univ _, zero_le_one, le_rfl⟩).2
      (Or.inr ⟨rfl, rfl, Or.inr ⟨_, hz', rfl, ?_⟩⟩)
    simp [seamReflection]
  · rw [if_neg (not_le.2 h), if_pos (by linarith)]

/-- **A handle space is one of the gluing in the other order.** -/
theorem IsHandleMap.swap (hq : IsHandleMap G X Y B q r) :
    IsHandleMap (swapGluing G) X Y B q r where
  radius_pos := hq.radius_pos
  radius_le := hq.radius_le
  continuousOn := hq.continuousOn
  surjOn := hq.surjOn
  eq_iff p hp p' hp' := by
    have hsym : ∀ x y, CapPair X b a x y ↔ CapPair X a b y x := fun x y => by
      constructor <;> rintro ⟨z, hz, rfl, rfl⟩ <;>
        exact ⟨seamReflection z, mem_closedBall_zero_iff.2
          ((norm_seamReflection z).trans_le (mem_closedBall_zero_iff.1 hz)), rfl,
          by simp [seamReflection]⟩
    rw [hq.eq_iff p hp p' hp', hsym, hsym]
    tauto
  bottom := hq.bottom
  top_body := hq.top_body
  top_disc := hq.top_disc
  eq_inCollar := hq.eq_inCollar
  eq_outCollar := hq.eq_outCollar
  regular_keep := hq.regular_keep
  regular_arc p hp := by
    have hp' : arcTurn p ∈ ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 2 := by
      refine ⟨mem_ball_zero_iff.2 ((norm_seamReflection _).trans_lt (mem_ball_zero_iff.1 hp.1)),
        ?_, ?_⟩
      · show 0 < 2 - p.2
        linarith [hp.2.2]
      · show 2 - p.2 < 2
        linarith [hp.2.1]
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B.carrier (arcTurn.isLocalDiffeomorph p)
        (hq.regular_arc _ hp')) ?_
    filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp] with w hw
    exact (hq.arcMap_swap (ball_subset_closedBall (ball_subset_ball
      (hq.radius_le.trans (by norm_num)) hw.1))).symm

/-- The places in the column turned round. -/
theorem arcPlace_turned (r : ℝ) (p : ℝ × ℝ × ℝ) :
    arcPlace r (p.1, 1 - p.2.1, 1 - p.2.2) =
      (seamReflection (arcPlace r p).1, 2 - (arcPlace r p).2) := by
  simp only [arcPlace, seamReflection]
  generalize r / 4 = s
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im] <;> ring

variable {C : Type u} [Category.{v} C]

/-- The image of a figure under a map of space followed by a map into a manifold. -/
theorem image_map_of_eventuallyEq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] {χ χ' : ℝ × ℝ × ℝ → M}
    {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hτ : Differentiable ℝ τ) (F : Figure C)
    (he : ∀ z ∈ F.1, χ =ᶠ[𝓝 z.1] χ' ∘ τ)
    (hχ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ' (τ z.1))
    (hs : ∀ w ∈ F.2, ∀ s, χ (w.1 s) = χ' (τ (w.1 s))) :
    Figure.image (𝓡∂ (2 + 1)) χ F = Figure.image (𝓡∂ (2 + 1)) χ' (F.map τ) := by
  refine Prod.ext ?_ ?_
  · show _ '' F.1 = _ '' (_ '' F.1)
    rw [image_image]
    refine image_congr fun z hz => ?_
    refine figurePoint_ext ((he z hz).self_of_nhds) ?_ ?_ _ <;>
      rw [(he z hz).mfderiv_eq, mfderiv_comp z.1 (hχ z hz)
        (hτ z.1).mdifferentiableAt, mfderiv_eq_fderiv] <;> rfl
  · ext w
    constructor
    · rintro ⟨w₀, hw₀, hc, hsame⟩
      refine ⟨_, ⟨w₀, hw₀, rfl⟩, hc, ?_⟩
      rwa [show χ' ∘ (τ ∘ w₀.1) = χ ∘ w₀.1 from funext fun s => (hs w₀ hw₀ s).symm]
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, hc, hsame⟩
      refine ⟨w₀, hw₀, hc, ?_⟩
      rwa [show χ ∘ w₀.1 = χ' ∘ (τ ∘ w₀.1) from funext fun s => hs w₀ hw₀ s]

variable [MonoidalCategory C] [RightRigidCategory C] {lS : S.index → C} {l : T.index → C}
  {V V' : C} {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
  {E' : RibbonDiagramB C (.of (V', true)) (.of (V, false))}

/-- **A handle cobordism is one of the gluing in the other order**, with an expression onto
which the given one turned round is carried by a diffeomorphism supported in the open cube. -/
theorem IsHandle.swap (Φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKc : K ⊆ openCube) (hfix : ∀ x ∉ K, Φ x = x)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
      (fderiv ℝ Φ x (0, 0, 1)))
    (hE : ((columnFigure E).map fun p => (p.1, 1 - p.2.1, 1 - p.2.2)).map Φ = columnFigure E')
    {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)} (hW : IsHandle G X Y E W) :
    IsHandle (swapGluing G) X Y E' W := by
  obtain ⟨hV, hV', hl, hw, q, hq, hfig⟩ := hW
  have hs := hq.swap
  have hcube : K ⊆ columnSlab := fun p hp =>
    ⟨⟨Ioo_subset_Icc_self (hKc hp).1.1, Ioo_subset_Icc_self (hKc hp).1.2⟩,
      ⟨by linarith [(hKc hp).2.1], by linarith [(hKc hp).2.2]⟩⟩
  have hdom : column ⊆ arcDomain (1 / 4) := fun p hp => arcPlace_mem (by norm_num) hp
  have hKU : K ⊆ arcDomain (1 / 4) := (hcube.trans columnSlab_subset_column).trans hdom
  set χ := arcChart X b a q (1 / 4)
  have hχd : ∀ p ∈ arcDomain (1 / 4), ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ p := fun p hp =>
    ContMDiffAt.comp p ((hs.regular_arc _ hp).contMDiffAt.of_le le_rfl)
      (contDiff_arcPlace _).contDiffAt.contMDiffAt
  have hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (arcDomain (1 / 4)) := fun p hp =>
    (hχd p hp).contMDiffWithinAt
  obtain ⟨H, hH, hHχ, hmem, hout⟩ := exists_chartDiffeo (isOpen_arcDomain _) hχ hs.injOn_arcChart
    (fun p hp => hs.preservesAt_arcChart hp) Φ hdet hK hKU hfix
  set τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, 1 - p.2.1, 1 - p.2.2) with hτ
  have hτd : Differentiable ℝ τ := by fun_prop
  have hτc : ∀ p ∈ column, τ p ∈ column := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    exact ⟨⟨h1, by simp only [hτ, mem_Icc] at *; constructor <;> linarith⟩,
      by simp only [hτ, mem_Icc] at *; constructor <;> linarith⟩
  have hturn : ∀ p ∈ arcDomain (1 / 4), arcChart X a b q (1 / 4) p = χ (τ p) := fun p hp => by
    have hp' : arcPlace (1 / 4) (τ p) =
        (seamReflection (arcPlace (1 / 4) p).1, 2 - (arcPlace (1 / 4) p).2) := by
      exact arcPlace_turned (1 / 4) p
    have hz : seamReflection (arcPlace (1 / 4) p).1 ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 ((norm_seamReflection _).trans_le
        ((mem_ball_zero_iff.1 hp.1).le.trans (by norm_num)))
    show _ = arcMap X b a q (arcPlace (1 / 4) (τ p))
    rw [hp', hq.arcMap_swap hz]
    simp [arcChart, seamReflection]
  have hvert : ({X.mark a V, X.mark b V'} : Set _) = {X.mark b V', X.mark a V} := pair_comm _ _
  set rest : BordismFigure C W.toBordismB.carrier :=
    verticalPart ((fun i => X.mark i (lS i)) '' range G.keep) (Ioo 0 1) (fun t x => q (x, t)) ⊔
      verticalPart {X.mark b V', X.mark a V} (Ioc 0 (1 / 4)) (fun t x => q (x, t)) with hrest
  have hold : W.graph.figure =
      rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ ((columnFigure E).map τ) := by
    rw [hfig, handleFigure, hvert]
    refine congrArg (rest ⊔ ·) (image_map_of_eventuallyEq hτd _ (fun z hz => ?_) (fun z hz => ?_)
      fun w hw s => hturn _ (hdom (mem_column_of_mem_coupon hw s)))
    · filter_upwards [(isOpen_arcDomain (1 / 4)).mem_nhds
        (hdom (columnSlab_subset_column hz.2))] with p hp
      exact hturn p hp
    · exact (hχd _ (hdom (hτc _ (columnSlab_subset_column hz.2)))).mdifferentiableAt (by simp)
  have hnew : W.graph.figure.map H =
      rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E') := by
    rw [hold, ← hE]
    refine map_sup_figureImage (isOpen_arcDomain _) hχ
      (Φ.contMDiff.contDiff.differentiable (by simp)) hmem hK hKU H hHχ hout rest
      (fun z hz ⟨p, hp, he⟩ => hs.notMem_column_of_mem_verticals hz ⟨p, hcube hp, he⟩)
      (fun w hw => by rcases hw with hw | hw <;> exact absurd hw (notMem_empty w)) _ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hdom (hτc _ (columnSlab_subset_column hz.2))
    · rintro _ ⟨w, hw, rfl⟩ s
      exact hdom (hτc _ (mem_column_of_mem_coupon hw s))
  have hs' : IsHandleMap (swapGluing G) X Y W.toBordismB (H.symm ∘ q) (1 / 4) :=
    hs.comp_bordismEquiv H.symm hH.symm
  refine ⟨hV', hV, hl, hw, _, hs', ?_⟩
  have hback : (W.graph.figure.map H).map H.symm = W.graph.figure := by
    rw [BordismFigure.map_map_of_mem _ _ _ (fun _ _ => H.mdifferentiable (by simp) _)
      (fun _ _ => H.symm.mdifferentiable (by simp) _),
      show (H.symm : _ → _) ∘ H = id from funext H.symm_apply_apply, BordismFigure.map_id_eq]
  rw [← hback, hnew]
  exact hs.map_handleFigure (σ := _root_.Equiv.refl S.index)
    (h := ⟨Homeomorph.refl _, isDiscHomeo_refl⟩)
    (fun x t _ => congrArg (fun y => H.symm (q (y, t))) (X.homeo.apply_symm_apply x).symm)
    hs' rfl rfl (image_id _) (fun _ => rfl) hV' hV E'

end BordismPresentation.ModularFunctor

end
