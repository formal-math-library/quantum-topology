/-
The space of the handle of a glueing as that of a handle of parametrised surfaces.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.Gluing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.DiscModel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Regular

/-!
# The handle of a glueing read in the models of its discs

A map which shows a bordism as the space of the handle of a glueing shows it, between the models
of discs which fit the glueing, as the space of a handle of the gluing of these discs.

## Main results

* `FarTopology.ConformalBlocks.Skein.IsGlueingFamily.isHandleMap_model`.
* `FarTopology.ConformalBlocks.Skein.IsGlueingFamily.regular_arcMap`, `injOn_arcMap`: about the
  arc the map is regular and injective up to the radius `1`.
-/

open BordismB BordismB.MarkedSurface BordismPresentation.ModularFunctor
open Function Set Filter Metric
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks.Skein.IsGlueingFamily

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {D : DiscFamily S} {D' : DiscFamily S'}
  {W : BordismB S.surface S'.surface} {j : ℝ → S.surface.carrier → W.carrier}

/-- The turned reflection of the seam is conjugation. -/
theorem I_mul_seamReflection (z : ℂ) :
    Complex.I * seamReflection z = conj (Complex.I * z) := by
  simp [seamReflection]

/-- The coordinates about the arc in the models are those of the glueing, turned. -/
theorem arcMap_model (D : DiscFamily S) (j : ℝ → S.surface.carrier → W.carrier) (v : ℂ × ℝ) :
    BordismPresentation.ModularFunctor.arcMap D.model p q (fun x => j x.2 x.1) v =
      ConformalBlocks.arcMap j (D.disc p) (D.disc q) (v.2, Complex.I * v.1) := by
  unfold BordismPresentation.ModularFunctor.arcMap ConformalBlocks.arcMap
  split_ifs with h
  · rfl
  · show j (2 - v.2) (D.disc q (Complex.I * seamReflection v.1)) = _
    rw [I_mul_seamReflection]

/-- The turn of the coordinates about the arc. -/
def turnArc : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) where
  toFun v := (v.2, Complex.I * v.1)
  invFun v := (-Complex.I * v.2, v.1)
  left_inv v := Prod.ext (by linear_combination (-v.1) * Complex.I_sq) rfl
  right_inv v := Prod.ext rfl (by linear_combination (-v.2) * Complex.I_sq)
  contMDiff_toFun := (contDiff_snd.prodMk (contDiff_const.mul contDiff_fst)).contMDiff
  contMDiff_invFun := ((contDiff_const.mul contDiff_snd).prodMk contDiff_fst).contMDiff

variable (hD : IsGlueingFamily G D D') (hj : IsHandleMap G W (D.disc p) (D.disc q) j)

include hj

/-- **About the arc the map is regular up to the radius `1`.** -/
theorem regular_arcMap {v : ℂ × ℝ} (hv : v ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (BordismPresentation.ModularFunctor.arcMap D.model p q fun x => j x.2 x.1) v := by
  rw [show (BordismPresentation.ModularFunctor.arcMap D.model p q fun x => j x.2 x.1) =
    ConformalBlocks.arcMap j (D.disc p) (D.disc q) ∘ turnArc from funext (arcMap_model D j)]
  refine IsLocalDiffeomorphAt.comp _ _ (turnArc.isLocalDiffeomorph v) (hj.2.2.2.2.2.1 _ ?_)
  exact ⟨hv.2, show Complex.I * v.1 ∈ ball (0 : ℂ) 1 by simpa using hv.1⟩

/-- **About the arc the map is injective up to the radius `1`.** -/
theorem injOn_arcMap : InjOn
    (BordismPresentation.ModularFunctor.arcMap D.model p q fun x => j x.2 x.1)
    (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 2) := by
  obtain ⟨⟨hP, hQ, hd, -⟩, -, -, hiff, -⟩ := hj
  have hne : ∀ {z w : ℂ}, D.disc p z ≠ D.disc q w := fun e =>
    disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, e.symm⟩
  rintro ⟨z, u⟩ ⟨hz, hu⟩ ⟨z', u'⟩ ⟨hz', hu'⟩ h
  rw [arcMap_model, arcMap_model] at h
  have hI : ∀ {a b : ℂ}, Complex.I * a = Complex.I * b → a = b :=
    fun h => mul_left_cancel₀ Complex.I_ne_zero h
  simp only [ConformalBlocks.arcMap] at h
  split_ifs at h with h1 h2 h2
  · rcases (hiff _ ⟨hu.1.le, h1⟩ _ ⟨hu'.1.le, h2⟩ _ _).1 h with ⟨e, e'⟩ | ⟨-, -, w, -, e | e⟩
    · exact Prod.ext (hI (hP.2.2.1 e')) e
    · exact absurd e.2 hne
    · exact absurd e.2 hne
  · rcases (hiff _ ⟨hu.1.le, h1⟩ _ ⟨by linarith [hu'.2], by linarith [not_le.1 h2]⟩ _ _).1 h with
      ⟨-, e'⟩ | ⟨-, e, -⟩
    · exact absurd e' hne
    · exact absurd e (by linarith [not_le.1 h2])
  · rcases (hiff _ ⟨by linarith [hu.2], by linarith [not_le.1 h1]⟩ _ ⟨hu'.1.le, h2⟩ _ _).1 h with
      ⟨-, e'⟩ | ⟨e, -⟩
    · exact absurd e'.symm hne
    · exact absurd e (by linarith [not_le.1 h1])
  · rcases (hiff _ ⟨by linarith [hu.2], by linarith [not_le.1 h1]⟩ _
        ⟨by linarith [hu'.2], by linarith [not_le.1 h2]⟩ _ _).1 h with ⟨e, e'⟩ | ⟨e, -⟩
    · exact Prod.ext (hI ((starRingEnd ℂ).injective (hQ.2.2.1 e'))) (by linarith [e])
    · exact absurd e (by linarith [not_le.1 h1])

include hD

/-- The top off the closed discs is the outgoing end through the gluing map. -/
theorem top_eq {x : S.surface.carrier}
    (hx : x ∉ D.disc p '' closedBall 0 1 ∪ D.disc q '' closedBall 0 1) :
    j 1 x = W.outEnd (G.gluingMap (D.disc p) (D.disc q) x) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨ε, hε, hout⟩, hopen⟩ := hj
  have hP := hD.discs.1.2.2.1
  have hQ := hD.discs.2.1.2.2.1
  have hd := hD.discs.2.2.1
  obtain ⟨hy, he⟩ := Glueing.gluingMap_spec (G := G) hD.discs hx
  have hfar : shrinkMap (D.disc p) (D.disc q) x = x →
      x ∉ D.disc p '' ball 0 2 ∪ D.disc q '' ball 0 2 →
      j 1 x = W.outEnd (G.gluingMap (D.disc p) (D.disc q) x) := fun e hx2 => by
    have := hout 0 ⟨le_rfl, hε⟩ _ hy (by rw [he, e]; exact hx2)
    rw [he, e, sub_zero] at this
    exact this.symm
  -- in one of the planes
  have hplane : ∀ {R : ℂ → S.surface.carrier} {w : ℂ}, 1 < ‖w‖ → ‖w‖ < 2 →
      shrinkFactor w • w ∈ ball (0 : ℂ) 2 ∧ shrinkFactor w • w ≠ 0 ∧
        openDisc (shrinkFactor w • w) = w := fun {R w} h1 h2 => by
    have hne : shrinkFactor w • w ≠ 0 := fun e =>
      (not_le.2 h1) (shrinkFactor_smul_eq_zero_iff.1 e)
    have hb : shrinkFactor w • w ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball_zero_iff, norm_shrinkFactor_smul h1.le]
      exact (min_le_left _ _).trans_lt h2
    refine ⟨hb, hne, injOn_shrinkFactor_smul ?_ h1 (shrinkFactor_smul_openDisc hb hne)⟩
    show 1 < ‖openDisc (shrinkFactor w • w)‖
    rw [openDisc, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)]
    linarith [norm_pos_iff.2 hne]
  have hbig : ∀ {R : ℂ → S.surface.carrier}, Injective R → ∀ {w : ℂ}, 2 ≤ ‖w‖ →
      R w ∉ R '' ball 0 2 := fun hR w hw ⟨v, hv, e⟩ => by
    rw [hR e] at hv
    exact absurd (mem_ball_zero_iff.1 hv) (not_lt.2 hw)
  rcases shrinkMap_cases hP hQ hd x with ⟨w, rfl, e⟩ | ⟨w, rfl, e⟩ | ⟨h1, h2, e⟩
  · have hw : 1 < ‖w‖ := not_le.1 fun h => hx (Or.inl ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩)
    rcases lt_or_ge ‖w‖ 2 with hw2 | hw2
    · obtain ⟨hb, hne, ho⟩ := hplane (R := D.disc p) hw hw2
      rw [(hopen _ hy _ hb hne).1 (he.trans e), ho]
    · refine hfar (by rw [e, shrinkFactor_of_two_le hw2, one_smul]) fun hm => hm.elim (hbig hP hw2)
        fun ⟨v, _, e'⟩ => disjoint_left.1 hd ⟨w, rfl⟩ ⟨v, e'⟩
  · have hw : 1 < ‖w‖ := not_le.1 fun h => hx (Or.inr ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩)
    rcases lt_or_ge ‖w‖ 2 with hw2 | hw2
    · obtain ⟨hb, hne, ho⟩ := hplane (R := D.disc q) hw hw2
      rw [(hopen _ hy _ hb hne).2 (he.trans e), ho]
    · refine hfar (by rw [e, shrinkFactor_of_two_le hw2, one_smul]) fun hm => hm.elim
        (fun ⟨v, _, e'⟩ => disjoint_left.1 hd ⟨v, e'⟩ ⟨w, rfl⟩) (hbig hQ hw2)
  · exact hfar e fun hm => hm.elim (fun h => h1 (image_subset_range _ _ h))
      fun h => h2 (image_subset_range _ _ h)

/-- **The top off the open discs** is the outgoing end through the gluing map. -/
theorem top_eq_of_body {x : S.surface.carrier} (hx : x ∈ D.parametrized.body) :
    j 1 x = W.outEnd (G.gluingMap (D.disc p) (D.disc q) x) := by
  have hjc : Continuous (j 1) :=
    continuousOn_univ.1 (hj.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y _ => ⟨right_mem_Icc.2 zero_le_one, mem_univ y⟩)
  have circle : ∀ {R : ℂ → S.surface.carrier}, Continuous R →
      (∀ w : ℂ, 1 < ‖w‖ → R w ∉ D.disc p '' closedBall 0 1 ∪ D.disc q '' closedBall 0 1) →
      ∀ {y : S'.surface.carrier} {w₀ : ℂ}, w₀ ∈ Metric.sphere (0 : ℂ) 1 →
        Tendsto (fun w => G.gluingMap (D.disc p) (D.disc q) (R w)) (𝓝[{w | 1 ≤ ‖w‖}] w₀) (𝓝 y) →
          j 1 (R w₀) = W.outEnd y := by
    intro R hR hout y w₀ hw₀ ht
    have hw1 := mem_sphere_zero_iff_norm.1 hw₀
    have : (𝓝[{w : ℂ | 1 < ‖w‖}] w₀).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto
        (f := fun t : ℝ => t • w₀) (b := 𝓝[>] (1 : ℝ)) ?_ ?_)
      · simpa using ((continuous_id.smul continuous_const).tendsto (1 : ℝ)).mono_left
          nhdsWithin_le_nhds (f := fun t : ℝ => t • w₀)
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
        show 1 < ‖t • w₀‖
        rw [norm_smul, hw1, mul_one, Real.norm_of_nonneg (by linarith)]
        exact ht
    refine tendsto_nhds_unique (l := 𝓝[{w : ℂ | 1 < ‖w‖}] w₀)
      (((hjc.comp hR).tendsto w₀).mono_left nhdsWithin_le_nhds)
      (((W.outEnd.continuous.tendsto y).comp
        (ht.mono_left (nhdsWithin_mono _ fun w (hw : 1 < ‖w‖) => hw.le))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hD.top_eq hj (hout w hw)).symm
  have hcl : ∀ {R : ℂ → S.surface.carrier}, Injective R → ∀ {w : ℂ}, 1 < ‖w‖ →
      R w ∉ R '' closedBall 0 1 := fun hR w hw ⟨v, hv, e⟩ => by
    rw [hR e] at hv
    exact absurd (mem_closedBall_zero_iff.1 hv) (not_le.2 hw)
  obtain ⟨hP, hQ, hd, -⟩ := hD.discs
  rcases Glueing.gluingMap_cases (G := G) hD.discs (notMem_of_body hx) with
    ⟨w, hw, rfl, e⟩ | ⟨w, hw, rfl, e⟩ | hx'
  · rw [e]
    exact circle hP.continuous (fun v hv h => h.elim (hcl hP.2.2.1 hv)
      fun ⟨u, _, e'⟩ => disjoint_left.1 hd ⟨v, rfl⟩ ⟨u, e'⟩) hw
      (Glueing.tendsto_gluingMap_circle hD.discs hw).1
  · rw [e]
    exact circle hQ.continuous (fun v hv h => h.elim
      (fun ⟨u, _, e'⟩ => disjoint_left.1 hd ⟨u, e'⟩ ⟨v, rfl⟩) (hcl hQ.2.2.1 hv)) hw
      (Glueing.tendsto_gluingMap_circle hD.discs hw).2
  · exact hD.top_eq hj hx'

/-- **The space of the handle in the models of the discs.** -/
theorem isHandleMap_model :
    BordismPresentation.ModularFunctor.IsHandleMap hD.gluing D.model D'.model W
      (fun x => j x.2 x.1) (1 / 4) := by
  have htop := @top_eq _ _ _ _ _ _ _ _ _ _ hD hj
  have htopBody := @top_eq_of_body _ _ _ _ _ _ _ _ _ _ hD hj
  obtain ⟨-, hjc, hjs, hiff, hreg, -, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩, -⟩ := id hj
  have hI : ∀ {z : ℂ} {r : ℝ}, z ∈ ball (0 : ℂ) r → Complex.I * z ∈ ball (0 : ℂ) r := fun h => by
    simpa using h
  have hI' : ∀ {z : ℂ} {r : ℝ}, z ∈ closedBall (0 : ℂ) r → Complex.I * z ∈ closedBall (0 : ℂ) r :=
    fun h => by simpa using h
  refine
    { radius_pos := by norm_num
      radius_le := by norm_num
      continuousOn := hjc.comp continuous_swap.continuousOn fun v hv => ⟨hv.2, mem_univ _⟩
      surjOn := fun w _ => ?_
      eq_iff := fun v hv v' hv' => ?_
      bottom := fun x => hin 0 ⟨le_rfl, hε⟩ x
      top_body := fun x hx => htopBody hx
      top_disc := fun y z hz => ?_
      eq_inCollar := ⟨ε, hε, fun i z _ t ht => hin t ht _⟩
      eq_outCollar := ⟨ε', hε', fun y z hz t ht => ?_⟩
      regular_keep := fun y v hv => ?_
      regular_arc := fun v hv => regular_arcMap hj ⟨ball_subset_ball (by norm_num) hv.1, hv.2⟩ }
  · obtain ⟨⟨t, x⟩, ht, e⟩ := hjs (mem_univ w)
    exact ⟨(x, t), ⟨mem_univ _, ht.1⟩, e⟩
  · obtain ⟨x, t⟩ := v
    obtain ⟨x', t'⟩ := v'
    refine (hiff t hv.2 t' hv'.2 x x').trans ?_
    have key : ∀ a b : S.surface.carrier, CapPair D.model p q a b ↔
        ∃ z ∈ closedBall (0 : ℂ) 1, a = D.disc p z ∧ b = D.disc q (conj z) := fun a b => by
      constructor
      · rintro ⟨z, hz, rfl, rfl⟩
        exact ⟨_, hI' hz, rfl, congrArg (D.disc q) (I_mul_seamReflection z)⟩
      · rintro ⟨z, hz, rfl, rfl⟩
        have e : Complex.I * (-Complex.I * z) = z := by linear_combination (-z) * Complex.I_sq
        refine ⟨-Complex.I * z, by simpa using hz, congrArg (D.disc p) e.symm,
          congrArg (D.disc q) ?_⟩
        rw [I_mul_seamReflection, e]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, z, hz, h | h⟩)
      exacts [Or.inl rfl, Or.inr ⟨h1, h2, Or.inl ((key _ _).2 ⟨z, hz, h⟩)⟩,
        Or.inr ⟨h1, h2, Or.inr ((key _ _).2 ⟨z, hz, h⟩)⟩]
    · rintro (h | ⟨h1, h2, h | h⟩)
      · exact Or.inl ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
      · obtain ⟨z, hz, h⟩ := (key _ _).1 h
        exact Or.inr ⟨h1, h2, z, hz, Or.inl h⟩
      · obtain ⟨z, hz, h⟩ := (key _ _).1 h
        exact Or.inr ⟨h1, h2, z, hz, Or.inr h⟩
  · show j 1 (D.disc (G.keep y) (Complex.I * z)) = W.outEnd (D'.disc y (Complex.I * z))
    rw [htop (keep_notMem (G := G) (D := D) y (hI' hz)), hD.gluingMap_keep y (hI' hz)]
  · show j (1 - t) (D.disc (G.keep y) (Complex.I * z)) = W.outCollar (_, D'.disc y (Complex.I * z))
    obtain ⟨hl, hl'⟩ := hD.lift y (Complex.I * z)
    rw [hout t ht _ hl' ?_, hl]
    rw [hl]
    exact disjoint_left.1 (hD.far _ (keep_ne (G := G) y).1 (keep_ne (G := G) y).2)
      (mem_image_of_mem _ (ball_subset_closedBall (ball_subset_ball (by norm_num) (hI hz))))
  · let F : ℂ × ℝ → ℝ × S.surface.carrier := Prod.map id
      (fun w => D.disc (G.keep y) (Complex.I * w)) ∘ Prod.swap
    let σ : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ) :=
      { toFun := Prod.swap
        invFun := Prod.swap
        left_inv := fun v => rfl
        right_inv := fun v => rfl
        contMDiff_toFun := contMDiff_iff_contDiff.2 contDiff_snd |>.prodMk
          (contMDiff_iff_contDiff.2 contDiff_fst)
        contMDiff_invFun := ContMDiff.prodMk_space contMDiff_snd contMDiff_fst }
    exact IsLocalDiffeomorphAt.comp _ _
      ((σ.isLocalDiffeomorph v).comp _ _
        ((((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph v.2).prodMap
          (D.isLocalDiffeomorphAt_turn (G.keep y) v.1))))
      (hreg v.2 hv.2 _)

end FarTopology.ConformalBlocks.Skein.IsGlueingFamily

end
