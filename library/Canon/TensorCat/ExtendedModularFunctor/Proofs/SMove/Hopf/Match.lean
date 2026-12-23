/-
The closed manifold of an S-move is the three-sphere.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Gluing
import Canon.Bordism.Relabel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SmoothModel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Halves
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Turned
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Torus.Coordinates

/-!
# Matching the two halves

Two manifolds bounded by the glued surface are read in the two solid tori of the three-sphere,
the first by the straightened band, the second by the straightened band turned back.  When the
first is corrected at its end by the quarter turn, the two readings agree along the common torus,
so the glued manifold is homeomorphic to the sphere.

## Main results

* `BordismPresentation.ModularFunctor.exists_coord_eq`: coordinates of a point of the surface
  in which a map given on the band and on the hole is read.
* `BordismPresentation.ModularFunctor.exists_matchHomeo`: the homeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open BordismB BordismB.ParametrizedSurface

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 1) (P.order 2) T} {ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2}

/-- The coordinates of the band over a finite point tend to the origin at infinity. -/
theorem tendsto_bandCoord :
    Tendsto (fun z : ℂ => (⟨Real.log ‖bandMap z‖ / bandWidth,
      Complex.arg (bandMap z) / (2 * Real.pi)⟩ : ℂ)) (cocompact ℂ) (𝓝 0) := by
  have hb : Tendsto bandMap (cocompact ℂ) (𝓝 1) := by
    have h0 : Tendsto (fun z : ℂ => (z - ((3 + limitOffset : ℝ) : ℂ))⁻¹) (cocompact ℂ) (𝓝 0) := by
      have h :=
        (Homeomorph.subRight ((3 + limitOffset : ℝ) : ℂ)).isClosedEmbedding.tendsto_cocompact
      rw [← Metric.cobounded_eq_cocompact] at h ⊢
      exact tendsto_inv₀_cobounded.comp h
    have h1 := (h0.const_mul ((2 * limitOffset : ℝ) : ℂ)).const_add 1
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [(isCompact_singleton (x := ((3 + limitOffset : ℝ) : ℂ))).compl_mem_cocompact]
      with z hz
    rw [bandMap, eq_div_iff (sub_ne_zero.2 hz), add_mul, mul_assoc,
      inv_mul_cancel₀ (sub_ne_zero.2 hz)]
    push_cast
    ring
  have hl : Tendsto (fun z => Real.log ‖bandMap z‖ / bandWidth) (cocompact ℂ) (𝓝 0) := by
    have := (hb.norm.log (by simp)).div_const bandWidth
    simpa using this
  have ha : Tendsto (fun z => Complex.arg (bandMap z) / (2 * Real.pi)) (cocompact ℂ) (𝓝 0) := by
    have := ((Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff] :
      (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp hb).div_const (2 * Real.pi)
    simpa using this
  have h := (Complex.equivRealProdCLM.symm.continuous.tendsto (0, 0)).comp (hl.prodMk_nhds ha)
  rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at h
  exact h.congr fun z => Complex.ext (by simp) (by simp)

/-- A map of the surface given on the band and on the hole by a map of the coordinates is
everywhere this map in some coordinates over the point of the chart. -/
theorem exists_coord_eq (hc : IsTorusChart P G ι) {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {F : T.surface.carrier → Z} (hF : Continuous F) {f : ℂ → Z} (hf : Continuous f)
    (hbody : ∀ z : ℂ, P.model z ∈ S.body → F (G.toFun (P.model z)) =
      f ⟨Real.log ‖bandMap z‖ / bandWidth, Complex.arg (bandMap z) / (2 * Real.pi)⟩)
    (hdisc : ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1, F (T.disc j w) = f (holeCoord w))
    (x : T.surface.carrier) :
    ∃ y : ℂ, (|y.re| ≤ 1 / 2 ∧ |y.im| ≤ 1 / 2) ∧ ι x = torusPoint (holeMotion 1 y) ∧
      F x = f y := by
  have harg : ∀ w : ℂ, |Complex.arg w / (2 * Real.pi)| ≤ 1 / 2 := fun w => by
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
    linarith [Complex.abs_arg_le_pi w]
  have hchart : ∀ w ∈ closedBand, straightenTorus (bandPoint w) = torusPoint (holeMotion 1
      ⟨Real.log ‖w‖ / bandWidth, Complex.arg w / (2 * Real.pi)⟩) := fun w hw => by
    have hb : bandPoint w =
        torusPoint ⟨Real.log ‖w‖ / bandWidth, Complex.arg w / (2 * Real.pi)⟩ := rfl
    rw [hb]
    exact straightenTorus_torusPoint (f := holeMotion 1)
      (fun z hz => isSupportedFamily_holeMotion.eq_of_notMem 1 hz)
      (y := ⟨Real.log ‖w‖ / bandWidth, Complex.arg w / (2 * Real.pi)⟩) (abs_log_norm_le hw) (harg w)
  obtain ⟨j, hj, huniq⟩ := exists_keep_eq P G
  obtain ⟨u, hu, rfl⟩ := surjOn_sphereGlued hj huniq (mem_univ x)
  rcases body_or_mem_ball (P := P) hu with hb | ⟨z, hz, rfl⟩
  · rw [sphereGlued_body hj hb]
    induction u using OnePoint.rec with
    | coe z =>
      have hband := mapsTo_sphereBand hu
      rw [sphereBand_coe] at hband
      refine ⟨⟨Real.log ‖bandMap z‖ / bandWidth, Complex.arg (bandMap z) / (2 * Real.pi)⟩,
        ⟨abs_log_norm_le hband, harg _⟩, ?_, hbody z hb⟩
      exact (hc.apply_toFun z hb).trans (hchart _ hband)
    | infty =>
      have hev : ∀ᶠ z : ℂ in cocompact ℂ, P.model z ∈ S.body := by
        filter_upwards [(isCompact_closedBall (0 : ℂ) 5).compl_mem_cocompact] with z hz
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
        refine (model_mem_body_iff P _).2 ⟨coe_mem_twoHoled.2 ⟨?_, ?_⟩, ?_⟩
        · have := norm_sub_norm_le z 2
          rw [Complex.norm_ofNat] at this
          linarith
        · have := norm_sub_norm_le z 4
          rw [Complex.norm_ofNat] at this
          linarith
        · rintro ⟨v, hv, e⟩
          rw [OnePoint.coe_injective e, mem_ball_zero_iff] at hv
          linarith
      have hG : Tendsto (fun z : ℂ => G.toFun (P.model z)) (cocompact ℂ)
          (𝓝 (G.toFun (P.model OnePoint.infty))) :=
        (G.continuousOn_toFun _ hb).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(P.model.continuous.tendsto _).comp
            (OnePoint.tendsto_coe_infty.mono_left cocompact_le_coclosedCompact), hev⟩)
      refine ⟨0, by simp, ?_, ?_⟩
      · refine tendsto_nhds_unique (((ι.continuous.tendsto _).comp hG).congr' ?_)
          (((continuous_torusPoint.comp (isSupportedFamily_holeMotion.contDiff 1).continuous
            ).tendsto 0).comp tendsto_bandCoord)
        filter_upwards [hev] with z hz
        have hband := mapsTo_sphereBand ((model_mem_body_iff P _).1 hz).1
        rw [sphereBand_coe] at hband
        exact (hc.apply_toFun z hz).trans (hchart _ hband)
      · refine tendsto_nhds_unique (((hF.tendsto _).comp hG).congr' ?_)
          ((hf.tendsto 0).comp tendsto_bandCoord)
        filter_upwards [hev] with z hz using hbody z hz
  · have hw : 2 * z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith
    have hh := mapsTo_sphereBand hu
    rw [sphereBand_coe] at hh
    have e : holeCoord (2 * z) =
        ⟨Real.log ‖bandMap z‖ / bandWidth, Complex.arg (bandMap z) / (2 * Real.pi)⟩ := by
      rw [holeCoord, mul_div_cancel_left₀ z two_ne_zero]
    refine ⟨holeCoord (2 * z), by rw [e]; exact ⟨abs_log_norm_le hh, harg _⟩, ?_, ?_⟩
    · rw [sphereGlued_disc hz.le, hc.apply_disc j _ hw,
        ← sphereTorus_half (mem_closedBall_zero_iff.1 hw), mul_div_cancel_left₀ z two_ne_zero,
        sphereTorus, sphereBand_coe, e]
      exact hchart _ hh
    · rw [sphereGlued_disc hz.le, hdisc j _ hw]

variable {Y Y' : SmoothModel T} {M R : ClosedOrientedManifold 2}
  {N₁ : BordismB M Y.surface} {N₂ : BordismB Y'.surface R}

/-- **The glued manifold is the sphere**: the first half after the correction at its end and the
exchange of the second half agree along the common torus. -/
theorem exists_matchHomeo (hc : IsTorusChart P G ι) {k : T.surface.carrier ≃ₜ T.surface.carrier}
    (hk : ∀ x, ι (k x) = quarterTorus (ι x))
    {d : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier}
    {hd : Y.surface.orientation.Preserves Y'.surface.orientation d}
    {K : BordismB M R} {j₁ : N₁.carrier → K.carrier} {j₂ : N₂.carrier → K.carrier}
    (hg : BordismB.IsGluing (N₁.relabelOut d hd) N₂ K j₁ j₂)
    {Ψ : N₁.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΨ : Continuous Ψ) (hΨi : Injective Ψ) (hΨr : range Ψ = solidPoint '' solidCylinder)
    (hΨb : ∀ z : ℂ, P.model z ∈ S.body → Ψ (N₁.outEnd (Y.homeo (G.toFun (P.model z)))) =
      hopfTorus (torusPoint (holeMotion 1
        ⟨Real.log ‖bandMap z‖ / bandWidth, Complex.arg (bandMap z) / (2 * Real.pi)⟩)))
    (hΨd : ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1, Ψ (N₁.outEnd (Y.disc j w)) =
      hopfTorus (torusPoint (holeMotion 1 (holeCoord w))))
    {Ψ' : N₂.carrier → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΨ' : Continuous Ψ') (hΨi' : Injective Ψ') (hΨr' : range Ψ' = solidPoint '' solidCylinder)
    (hΨb' : ∀ z : ℂ, P.model z ∈ S.body → Ψ' (N₂.inEnd (Y'.homeo (G.toFun (P.model z)))) =
      hopfTorus (torusPoint (turnedMotion 1
        ⟨Real.log ‖bandMap z‖ / bandWidth, Complex.arg (bandMap z) / (2 * Real.pi)⟩)))
    (hΨd' : ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1, Ψ' (N₂.inEnd (Y'.disc j w)) =
      hopfTorus (torusPoint (turnedMotion 1 (holeCoord w))))
    {φ : N₁.carrier ≃ₜ N₁.carrier}
    (hφ : ∀ y, φ (N₁.outEnd y) = N₁.outEnd (Y.homeo (k.symm (Y'.homeo.symm (d y))))) :
    ∃ e : K.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ w, e (j₁ w) = Ψ (φ w)) ∧
        ∀ w, e (j₂ w) = Manifold.sphereEquiv swapTori (Ψ' w) := by
  set σ := Manifold.sphereEquiv swapTori with hσ
  have hcont : ∀ {Θ : ℂ → ℂ}, Continuous Θ →
      Continuous fun y => hopfTorus (torusPoint (Θ y)) := fun h =>
    continuous_hopfTorus.comp (continuous_torusPoint.comp h)
  have hout : ∀ x, Ψ (N₁.outEnd (Y.homeo x)) = hopfTorus (ι x) := fun x => by
    obtain ⟨y, -, hy, e⟩ := exists_coord_eq hc
      (F := fun x => Ψ (N₁.outEnd (Y.homeo x)))
      (hΨ.comp (N₁.outEnd.continuous.comp Y.homeo.continuous))
      (hcont (isSupportedFamily_holeMotion.contDiff 1).continuous) hΨb hΨd x
    exact e.trans (congrArg hopfTorus hy.symm)
  have hin : ∀ x, σ (Ψ' (N₂.inEnd (Y'.homeo (k x)))) = hopfTorus (ι x) := fun x => by
    obtain ⟨y', hy', hι', e⟩ := exists_coord_eq hc
      (F := fun x => Ψ' (N₂.inEnd (Y'.homeo x)))
      (hΨ'.comp (N₂.inEnd.continuous.comp Y'.homeo.continuous))
      (hcont (isSupportedFamily_turnedMotion.contDiff 1).continuous) hΨb' hΨd' (k x)
    obtain ⟨y, hy, hι, -⟩ := exists_coord_eq hc
      (F := fun x => Ψ (N₁.outEnd (Y.homeo x)))
      (hΨ.comp (N₁.outEnd.continuous.comp Y.homeo.continuous))
      (hcont (isSupportedFamily_holeMotion.contDiff 1).continuous) hΨb hΨd x
    refine (congrArg σ e).trans ?_
    rw [torusPoint_turnedMotion hy hy' (by rw [← hι, ← hk, hι']), hσ, swap_hopfTorus, hι]
  have hagree : ∀ w₁ w₂, j₁ w₁ = j₂ w₂ → Ψ (φ w₁) = σ (Ψ' w₂) := fun w₁ w₂ h => by
    obtain ⟨y, rfl, rfl⟩ := (hg.eq_iff w₁ w₂).1 h
    show Ψ (φ (N₁.outEnd (d.symm y))) = σ (Ψ' (N₂.inEnd y))
    have e := hin (k.symm (Y'.homeo.symm y))
    rw [k.apply_symm_apply, Y'.homeo.apply_symm_apply] at e
    rw [hφ, d.apply_symm_apply, hout, e]
  have hmeet : ∀ w₁ w₂, Ψ (φ w₁) = σ (Ψ' w₂) → j₁ w₁ = j₂ w₂ := fun w₁ w₂ h => by
    obtain ⟨p, hp, hp'⟩ := hΨr ▸ mem_range_self (f := Ψ) (φ w₁)
    obtain ⟨q, hq, hq'⟩ := hΨr' ▸ mem_range_self (f := Ψ') w₂
    obtain ⟨v, hv, -⟩ := (solidPoint_eq_swap_iff hp hq).1 (by rw [hp', hq', ← hσ]; exact h)
    obtain ⟨x, hx⟩ := ι.surjective (torusPoint v)
    have h₁ : Ψ (φ w₁) = hopfTorus (ι x) := by rw [hx, hopfTorus_torusPoint, ← hv, hp']
    refine (hg.eq_iff w₁ w₂).2 ⟨Y'.homeo (k x), ?_, ?_⟩
    · refine φ.injective ?_
      show φ w₁ = φ (N₁.outEnd (d.symm (Y'.homeo (k x))))
      rw [hφ, d.apply_symm_apply, Y'.homeo.symm_apply_apply, k.symm_apply_apply]
      exact hΨi (h₁.trans (hout x).symm)
    · exact hΨi' (σ.injective ((h.symm.trans h₁).trans (hin x).symm))
  let J : N₁.carrier ⊕ N₂.carrier → K.carrier := Sum.elim j₁ j₂
  have hJ : Topology.IsQuotientMap J := by
    have hc' : Continuous J := hg.continuous_left.sumElim hg.continuous_right
    refine hc'.isClosedMap.isQuotientMap hc' (range_eq_univ.1 ?_)
    rw [show J = Sum.elim j₁ j₂ from rfl, Sum.elim_range]
    exact hg.range_union
  let E : C(N₁.carrier ⊕ N₂.carrier, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨Sum.elim (fun w => Ψ (φ w)) fun w => σ (Ψ' w),
      (hΨ.comp φ.continuous).sumElim
        (((swapTori.continuous.comp continuous_subtype_val).subtype_mk _).comp hΨ')⟩
  have hfac : ∀ a b, J a = J b → E a = E b := by
    rintro (a | a) (b | b) h
    · exact congrArg (fun w => Ψ (φ w)) (hg.injective_left h)
    · exact hagree a b h
    · exact (hagree b a h.symm).symm
    · exact congrArg (fun w => σ (Ψ' w)) (hg.injective_right h)
  have hinj : ∀ a b, E a = E b → J a = J b := by
    rintro (a | a) (b | b) h
    · exact congrArg j₁ (φ.injective (hΨi h))
    · exact hmeet a b h
    · exact (hmeet b a h.symm).symm
    · exact congrArg j₂ (hΨi' (σ.injective h))
  have hsurj : ∀ x, ∃ a, E a = x := fun x => by
    rcases (solidCylinder_union_swap.symm ▸ mem_univ x :
      x ∈ solidPoint '' solidCylinder ∪ σ '' (solidPoint '' solidCylinder)) with hx | ⟨x', hx', rfl⟩
    · obtain ⟨w, rfl⟩ := (hΨr.symm ▸ hx : x ∈ range Ψ)
      exact ⟨Sum.inl (φ.symm w), congrArg Ψ (φ.apply_symm_apply w)⟩
    · obtain ⟨w, rfl⟩ := (hΨr'.symm ▸ hx' : x' ∈ range Ψ')
      exact ⟨Sum.inr w, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : C(K.carrier, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      F.comp ⟨J, hJ.continuous⟩ = E :=
    ⟨Topology.IsQuotientMap.lift (f := ⟨J, hJ.continuous⟩) hJ E fun a b => hfac a b,
      Topology.IsQuotientMap.lift_comp _ _ _⟩
  have hF' : ∀ a, F (J a) = E a := fun a => congrFun (congrArg DFunLike.coe hF) a
  have hbij : Bijective F := by
    refine ⟨fun a b h => ?_, fun x => ?_⟩
    · obtain ⟨a, rfl⟩ := hJ.surjective a
      obtain ⟨b, rfl⟩ := hJ.surjective b
      rw [hF', hF'] at h
      exact hinj a b h
    · obtain ⟨a, rfl⟩ := hsurj x
      exact ⟨J a, hF' a⟩
  exact ⟨F.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij),
    fun w => hF' (Sum.inl w), fun w => hF' (Sum.inr w)⟩

end BordismPresentation.ModularFunctor

end
