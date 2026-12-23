/-
A standard sphere as the fusion of two standard spheres.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.FurtherNotions.SurfaceUnion.Morphism
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.BlockMaps
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.OrientationSigns
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.SumSurface

/-!
# Fusions exist

A standard sphere with `n + m` holes, `m ≤ 2`, is obtained from standard spheres with `n + 1` and
with `m + 1` holes by gluing the last hole of the first to the first hole of the second, the lower
halves going into the lower half and the upper ones into the upper half.  The two spheres are put
into the Riemann sphere on the two sides of a circle about the last `m` holes.

## Main definitions

* `BordismPresentation.ModularFunctor.rowSphere Q N`: the standard sphere with `N` holes in the
  model of the standard sphere `Q`.

## Main results

* `BordismPresentation.ModularFunctor.exists_fusion_of_le`, and `exists_fusion` for `m = 2`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Metric Set Function Filter AlgebraicTopology
open BordismPresentation.GenusZero (isOrientationPreservingAt_affine)
open FurtherNotions (surfaceSum surfaceSumUnion)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S : ParametrizedSurface} {M : ℕ} (Q : StandardSphere S M)

/-- The standard discs in the model of a standard sphere. -/
def rowDisc {N : ℕ} (k : Fin N) (w : ℂ) : S.surface.carrier :=
  Q.model ((2 * (k : ℕ) + w / 2 : ℂ) : OnePoint ℂ)

theorem rowDisc_eq_iff {N : ℕ} {k l : Fin N} {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    rowDisc Q k w = rowDisc Q l v ↔ k = l ∧ w = v := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have e : (2 * (k : ℕ) + w / 2 : ℂ) = 2 * (l : ℕ) + v / 2 :=
    OnePoint.coe_injective (Q.model.injective h)
  have hr := congrArg Complex.re e
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.natCast_re, Complex.natCast_im, Complex.div_ofNat_re] at hr
  have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have h2 := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
  have hkl : k = l := by
    refine Fin.ext (Nat.le_antisymm ?_ ?_) <;>
      refine Nat.lt_succ_iff.1 ((Nat.cast_lt (α := ℝ)).1 ?_) <;> push_cast <;> linarith
  subst hkl
  exact ⟨rfl, by linear_combination 2 * e⟩

/-- The standard sphere with `N` holes in the model of the standard sphere `Q`. -/
abbrev rowSphere (N : ℕ) : ParametrizedSurface where
  toExtendedSurface := S.toExtendedSurface
  index := Fin N
  disc := rowDisc Q
  continuousOn_disc k := (Q.model.continuous.comp
    (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun w : ℂ =>
      (2 * (k : ℕ) + w / 2 : ℂ)))).continuousOn
  injOn_disc k w hw v hv h := ((rowDisc_eq_iff Q (mem_closedBall_zero_iff.1 hw)
    (mem_closedBall_zero_iff.1 hv)).1 h).2
  disjoint_disc k l hkl := disjoint_left.2 <| by
    rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, h⟩
    exact hkl ((rowDisc_eq_iff Q (mem_closedBall_zero_iff.1 hv)
      (mem_closedBall_zero_iff.1 hw)).1 h).1.symm
  preserves_disc k z _ := (Q.preserves _).comp_right
    (g := fun w : ℂ => 2 * (k : ℕ) + w / 2)
    ((isOrientationPreservingAt_affine (c := (1 / 2 : ℂ)) (by norm_num) (2 * (k : ℕ)) z).congr
      (Eventually.of_forall fun w => by simp only []; ring))

/-- It is standard. -/
def rowSphereStandard (N : ℕ) : StandardSphere (rowSphere Q N) N where
  order := _root_.Equiv.refl _
  model := Q.model
  preserves := Q.preserves
  disc_eq _ _ _ := rfl

/-- A point of the model lies on the surface unless it is in one of the standard open discs. -/
theorem model_mem_body (ξ : OnePoint ℂ) : Q.model ξ ∈ S.body ↔
    ∀ (k : Fin M) (z : ℂ), ξ = z → 1 / 2 ≤ ‖z - 2 * (k : ℕ)‖ := by
  constructor
  · rintro h k z rfl
    by_contra hlt
    rw [not_le] at hlt
    refine h (mem_iUnion.2 ⟨Q.order k, 2 * (z - 2 * (k : ℕ)), ?_, ?_⟩)
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith
    · rw [Q.disc_eq k _ ?_]
      · congr 2
        ring
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
        linarith
  · intro h hmem
    obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hmem
    obtain ⟨k, rfl⟩ := Q.order.surjective i
    rw [Q.disc_eq k w (ball_subset_closedBall hw)] at e
    have := h k _ (Q.model.injective e).symm
    rw [add_sub_cancel_left, norm_div, Complex.norm_ofNat] at this
    linarith [mem_ball_zero_iff.1 hw]

/-- A homeomorphism of the Riemann sphere read in the model. -/
def sphereConj (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) : S.surface.carrier ≃ₜ S.surface.carrier :=
  Q.model.symm.trans (Φ.trans Q.model)

theorem sphereConj_model (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (ξ : OnePoint ℂ) :
    sphereConj Q Φ (Q.model ξ) = Q.model (Φ ξ) := by
  simp [sphereConj]

/-- It preserves orientation if it does so near one finite point. -/
theorem homeomorphPreserves_sphereConj (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) {z₀ : ℂ} {g : ℂ → ℂ}
    (hg : IsOrientationPreservingAt g z₀) (he : ∀ᶠ z : ℂ in 𝓝 z₀, Φ z = (g z : OnePoint ℂ)) :
    S.surface.orientation.HomeomorphPreserves S.surface.orientation (sphereConj Q Φ) := by
  have : PreconnectedSpace S.surface.carrier :=
    Q.model.surjective.denseRange.preconnectedSpace Q.model.continuous
  refine homeomorphPreserves_of_forall_component fun x => ⟨fun z : ℂ => Q.model (z : OnePoint ℂ),
    univ, z₀, isOpen_univ, trivial, (Q.model.continuous.comp OnePoint.continuous_coe).continuousOn,
    (Q.model.injective.comp OnePoint.coe_injective).injOn, ?_, Q.preserves z₀, ?_⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  · refine ((Q.preserves (g z₀)).comp_right hg).congr (he.mono fun z hz => ?_)
    show Q.model (g z : OnePoint ℂ) = sphereConj Q Φ (Q.model (z : OnePoint ℂ))
    rw [sphereConj_model, hz]

include Q in
/-- The model of a standard sphere has no first cohomology. -/
theorem subsingleton_cohomology_of_model :
    Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1) := by
  have : Subsingleton
      (singularCohomologyB ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  let e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) ≃ₜ S.surface.carrier :=
    StereoSphere.model.symm.trans Q.model
  exact (singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ 1 e.toHomotopyEquiv).toEquiv.subsingleton

/-- **A standard sphere with `n + m` holes, `m ≤ 2`, is the fusion of standard spheres with `n + 1`
and with `m + 1` holes.** -/
theorem exists_fusion_of_le {S : ParametrizedSurface} {n m : ℕ} (hm : m ≤ 2)
    (Q : StandardSphere S (n + m)) :
    ∃ (rest last both : ParametrizedSurface) (P : StandardSphere rest (n + 1))
      (P' : StandardSphere last (m + 1)) (U : Union rest last both)
      (G : Gluing both (U.indexEquiv.symm (.inr (P'.order 0)))
        (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) S),
      G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ both.body) ⊆ Q.lower ∧
      G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ both.body) ⊆ Q.upper ∧
      (∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc)) ∧
      ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ) := by
  classical
  obtain ⟨T, hT, hTid, hTlast⟩ := exists_outerBlock n
  obtain ⟨Φ, hΦ0, hΦzero, hΦhole, hΦim, ⟨x₀, hΦinf⟩, z₀, g, hg, hgev⟩ := exists_innerBlock n
  set c : ℂ := 2 * (n : ℂ) + 1 with hc
  set R₁ := rowSphere Q (n + 1)
  set R₃ := rowSphere Q (m + 1)
  let P₁ : StandardSphere R₁ (n + 1) := rowSphereStandard Q (n + 1)
  let P₃ : StandardSphere R₃ (m + 1) := rowSphereStandard Q (m + 1)
  set W := surfaceSum R₁ R₃
  let f₁ : S.surface.carrier ≃ₜ S.surface.carrier := sphereConj Q T.onePointCongr
  let f₃ : S.surface.carrier ≃ₜ S.surface.carrier := sphereConj Q Φ
  have hf₁o : S.surface.orientation.HomeomorphPreserves S.surface.orientation f₁ :=
    homeomorphPreserves_sphereConj Q _ (hT.orientation 0) (Eventually.of_forall fun _ => rfl)
  have hf₃o : S.surface.orientation.HomeomorphPreserves S.surface.orientation f₃ :=
    homeomorphPreserves_sphereConj Q _ hg hgev
  have hf₁ : ∀ z : ℂ, f₁ (Q.model (z : OnePoint ℂ)) = Q.model (T z : OnePoint ℂ) := fun z => by
    rw [show f₁ = sphereConj Q T.onePointCongr from rfl, sphereConj_model]
    rfl
  have hf₁i : f₁ (Q.model OnePoint.infty) = Q.model OnePoint.infty := by
    rw [show f₁ = sphereConj Q T.onePointCongr from rfl, sphereConj_model]
    rfl
  have hf₃ : ∀ ξ, f₃ (Q.model ξ) = Q.model (Φ ξ) := fun ξ => sphereConj_model Q Φ ξ
  -- the geometry of the circle about the last holes
  have hfar : ∀ k < n, ∀ w : ℂ, ‖w - 2 * k‖ ≤ 1 / 2 → 5 / 2 ≤ ‖w - c‖ := fun k hk w hw => by
    have h := norm_sub_le_norm_sub_add_norm_sub c w (2 * (k : ℂ))
    rw [norm_sub_rev c w, hc,
      show (2 * n + 1 : ℂ) - 2 * k = ((2 * n + 1 - 2 * k : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at h
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith)] at h
    rw [← hc] at h
    linarith
  have hnear : ∀ k, k = n ∨ k = n + 1 → ∀ w : ℂ, ‖w - 2 * (k : ℕ)‖ ≤ 1 / 2 → ‖w - c‖ ≤ 3 / 2 := by
    intro k hk w hw
    have h := norm_sub_le_norm_sub_add_norm_sub w (2 * (k : ℂ)) c
    have h1 : ‖(2 * (k : ℂ)) - c‖ = 1 := by
      rcases hk with rfl | rfl <;> (rw [hc]; push_cast; ring_nf; simp)
    linarith
  have houter : ∀ w : ℂ, ‖w - c‖ ≤ 2 → ∀ z : ℂ, T z = w → z = 2 * n + (w - c) / 4 := by
    intro w hw z hz
    refine T.injective (hz.trans ?_)
    rw [hTlast _ (by rw [add_sub_cancel_left, norm_div, Complex.norm_ofNat]; linarith)]
    ring
  have hinner : ∀ w : ℂ, 2 ≤ ‖w - c‖ → ∀ ξ : OnePoint ℂ, Φ ξ = w → ξ = (1 / (c - w) : ℂ) := by
    intro w hw ξ hξ
    have hne : c - w ≠ 0 := fun e => by
      rw [norm_sub_rev, e, norm_zero] at hw
      linarith
    refine Φ.injective (hξ.trans ?_)
    rw [hΦ0 _ (one_div_ne_zero hne) ?_]
    · rw [one_div_one_div, sub_sub_cancel]
    · rw [norm_div, norm_one, norm_sub_rev, div_le_iff₀ (by linarith)]
      linarith
  have hhole : ∀ k : Fin (n + m), n ≤ (k : ℕ) → ∀ w : ℂ, ‖w - 2 * (k : ℕ)‖ ≤ 1 / 2 →
      ∀ ξ : OnePoint ℂ, Φ ξ = w → ∃ (j : Fin (m + 1)) (z : ℂ), ξ = z ∧ j ≠ 0 ∧
        (j : ℕ) + n = k + 1 ∧ z - 2 * (j : ℕ) = w - 2 * (k : ℕ) := by
    intro k hk w hw ξ hξ
    have hj : (k : ℕ) + 1 - n < m + 1 := by omega
    refine ⟨⟨(k : ℕ) + 1 - n, hj⟩, w - (2 * n - 2), Φ.injective (hξ.trans ?_), ?_, ?_, ?_⟩
    · rw [hΦhole _ ?_, sub_add_cancel]
      rcases (show (k : ℕ) = n ∨ (k : ℕ) = n + 1 by omega) with e | e <;> rw [e] at hw
      · exact Or.inl (by rwa [show w - (2 * n - 2 : ℂ) - 2 = w - 2 * (n : ℕ) by ring])
      · refine Or.inr ?_
        rwa [show w - (2 * n - 2 : ℂ) - 4 = w - 2 * ((n + 1 : ℕ) : ℂ) by push_cast; ring]
    · simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
      omega
    · show (k : ℕ) + 1 - n + n = _
      omega
    · show w - (2 * n - 2 : ℂ) - 2 * (((k : ℕ) + 1 - n : ℕ) : ℂ) = _
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
  -- on which side of the circle the parts lie
  have hK₁ : ∀ x ∈ R₁.body, ∀ w : ℂ, f₁ x = Q.model (w : OnePoint ℂ) → 2 ≤ ‖w - c‖ := by
    intro x hx w h
    obtain ⟨ξ, rfl⟩ := Q.model.surjective x
    by_contra hlt
    rw [not_le] at hlt
    induction ξ using OnePoint.rec with
    | infty => exact OnePoint.infty_ne_coe w (Q.model.injective (hf₁i.symm.trans h))
    | coe z =>
      rw [hf₁] at h
      have hz := houter w hlt.le z (OnePoint.coe_injective (Q.model.injective h))
      have := (model_mem_body P₁ _).1 hx (Fin.last n) z rfl
      rw [hz, Fin.val_last, add_sub_cancel_left, norm_div, Complex.norm_ofNat] at this
      linarith
  have hK₃ : ∀ x ∈ R₃.body, ∃ w : ℂ, f₃ x = Q.model (w : OnePoint ℂ) ∧ ‖w - c‖ ≤ 2 := by
    intro x hx
    obtain ⟨ξ, rfl⟩ := Q.model.surjective x
    rw [hf₃]
    cases hη : Φ ξ with
    | infty =>
      have e : ξ = ((0 : ℂ) : OnePoint ℂ) := Φ.injective (hη.trans hΦzero.symm)
      have := (model_mem_body P₃ _).1 hx 0 0 e
      simp at this
      linarith
    | coe w =>
      refine ⟨w, rfl, not_lt.1 fun hlt => ?_⟩
      have := (model_mem_body P₃ _).1 hx 0 _ (hinner w hlt.le ξ hη)
      rw [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, norm_div, norm_one, norm_sub_rev,
        le_div_iff₀ (by linarith)] at this
      linarith
  -- the circle in the two parts
  have hcircle : ∀ w : ℂ, ‖w - c‖ = 2 → ∀ x y, f₁ x = Q.model (w : OnePoint ℂ) →
      f₃ y = Q.model (w : OnePoint ℂ) → ∃ u ∈ sphere (0 : ℂ) 1,
        y = R₃.disc 0 u ∧ x = R₁.disc (Fin.last n) (-starRingEnd ℂ u) := by
    intro w hw x y h₁ h₃
    obtain ⟨ξ, rfl⟩ := Q.model.surjective x
    obtain ⟨ζ, rfl⟩ := Q.model.surjective y
    have hne : c - w ≠ 0 := fun e => by
      rw [norm_sub_rev, e, norm_zero] at hw
      norm_num at hw
    have hu : ‖2 / (c - w)‖ = 1 := by
      rw [norm_div, Complex.norm_ofNat, norm_sub_rev, hw]
      norm_num
    refine ⟨2 / (c - w), mem_sphere_zero_iff_norm.2 hu, ?_, ?_⟩
    · rw [hinner w hw.ge ζ (Q.model.injective ((hf₃ ζ).symm.trans h₃))]
      show Q.model _ = Q.model _
      congr 2
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add]
      ring
    · induction ξ using OnePoint.rec with
      | infty => exact absurd (Q.model.injective (hf₁i.symm.trans h₁)) (OnePoint.infty_ne_coe w)
      | coe z =>
        rw [hf₁] at h₁
        rw [houter w hw.le z (OnePoint.coe_injective (Q.model.injective h₁))]
        show Q.model _ = Q.model _
        congr 2
        have hn : (c - w) * starRingEnd ℂ (c - w) = 4 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_sub_rev, hw]
          norm_num
        simp only [Fin.val_last]
        rw [map_div₀, map_ofNat]
        have hne' : starRingEnd ℂ (c - w) ≠ 0 := (map_ne_zero _).2 hne
        field_simp
        linear_combination -hn
  -- the map and its collapse
  have hGc : Continuous (Sum.elim f₁ f₃ : W.surface.carrier → S.surface.carrier) :=
    f₁.continuous.sumElim f₃.continuous
  let a : W.index := .inr 0
  let b : W.index := .inl (Fin.last n)
  let inK : Set S.surface.carrier :=
    (fun w : ℂ => Q.model (w : OnePoint ℂ)) '' closedBall c 2
  let openK : Set S.surface.carrier := (fun w : ℂ => Q.model (w : OnePoint ℂ)) '' ball c 2
  have hinj : Injective fun w : ℂ => Q.model (w : OnePoint ℂ) :=
    Q.model.injective.comp OnePoint.coe_injective
  have hKclosed : IsClosed inK := ((isCompact_closedBall c 2).image
    (Q.model.continuous.comp OnePoint.continuous_coe)).isClosed
  have hKopen : IsOpen openK :=
    (Q.model.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).isOpenMap _ isOpen_ball
  have hcap : ∀ x ∈ inK \ openK,
      W.pinch a b (Sum.inr (f₃.symm x)) = W.pinch a b (Sum.inl (f₁.symm x)) := by
    rintro _ ⟨⟨w, hw, rfl⟩, hno⟩
    have hw' : ‖w - c‖ = 2 := le_antisymm (mem_closedBall_iff_norm.1 hw)
      (not_lt.1 fun h => hno ⟨w, mem_ball_iff_norm.2 h, rfl⟩)
    obtain ⟨u, hu, hy, hx⟩ := hcircle w hw' _ _ (f₁.apply_symm_apply _) (f₃.apply_symm_apply _)
    exact pinch_eq_of_mem (.inl ⟨u, sphere_subset_closedBall hu, congrArg Sum.inr hy.symm⟩)
      (.inr ⟨_, by simpa using sphere_subset_closedBall hu, congrArg Sum.inl hx.symm⟩)
  let col : C(S.surface.carrier, W.Pinched a b) :=
    ⟨fun x => if x ∈ inK then W.pinch a b (Sum.inr (f₃.symm x))
      else W.pinch a b (Sum.inl (f₁.symm x)), by
      refine Continuous.if (fun x hx => ?_)
        ((W.pinch a b).continuous.comp (continuous_inr.comp f₃.symm.continuous))
        ((W.pinch a b).continuous.comp (continuous_inl.comp f₁.symm.continuous))
      rw [show {x | x ∈ inK} = inK from rfl, hKclosed.frontier_eq] at hx
      exact hcap x ⟨hx.1, fun h => hx.2 (interior_maximal (image_mono ball_subset_closedBall)
        hKopen h)⟩⟩
  have hcol₁ : ∀ x, f₁ x ∉ openK → col (f₁ x) = W.pinch a b (Sum.inl x) := fun x h => by
    show (if f₁ x ∈ inK then _ else _) = _
    split_ifs with hK
    · rw [hcap _ ⟨hK, h⟩, f₁.symm_apply_apply]
    · rw [f₁.symm_apply_apply]
  have hcol₃ : ∀ x, f₃ x ∈ inK → col (f₃ x) = W.pinch a b (Sum.inr x) := fun x h => by
    show (if f₃ x ∈ inK then _ else _) = _
    rw [if_pos h, f₃.symm_apply_apply]
  -- the discs which stay
  let keep : S.index → W.index := fun i =>
    Fin.addCases (fun k : Fin n => Sum.inl k.castSucc) (fun j : Fin m => Sum.inr j.succ)
      (Q.order.symm i)
  have hkl : ∀ k : Fin n, keep (Q.order (Fin.castAdd m k)) = .inl k.castSucc := fun k => by
    simp [keep]
  have hkr : ∀ j : Fin m, keep (Q.order (Fin.natAdd n j)) = .inr j.succ := fun j => by
    simp [keep]
  have hTdisc : ∀ (k : Fin n) {u : ℂ}, ‖u‖ ≤ 1 →
      f₁ (R₁.disc k.castSucc u) = S.disc (Q.order (Fin.castAdd m k)) u := fun k u hu => by
    rw [Q.disc_eq _ u (mem_closedBall_zero_iff.2 hu)]
    refine (hf₁ _).trans ?_
    rw [hTid k k.2 _ (by
      rw [Fin.val_castSucc, add_sub_cancel_left, norm_div, Complex.norm_ofNat]; linarith)]
    rfl
  have hΦdisc : ∀ (j : Fin m) {u : ℂ}, ‖u‖ ≤ 1 →
      f₃ (R₃.disc j.succ u) = S.disc (Q.order (Fin.natAdd n j)) u := fun j u hu => by
    rw [Q.disc_eq _ u (mem_closedBall_zero_iff.2 hu)]
    refine (hf₃ _).trans (congrArg Q.model ((hΦhole _ ?_).trans (congrArg _ ?_)))
    · have h2 : ‖u / 2‖ ≤ 1 / 2 := by rw [norm_div, Complex.norm_ofNat]; linarith
      rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega) with e | e
      · exact Or.inl (by rw [Fin.val_succ, e]; simpa using h2)
      · exact Or.inr (by rw [Fin.val_succ, e]; norm_num; simpa using h2)
    · simp only [Fin.val_succ, Fin.val_natAdd]
      push_cast
      ring
  have hseam : ∀ u ∈ sphere (0 : ℂ) 1,
      f₁ (R₁.disc (Fin.last n) (-starRingEnd ℂ u)) = f₃ (R₃.disc 0 u) := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hu0 : u ≠ 0 := norm_pos_iff.1 (hu1 ▸ one_pos)
    refine (hf₁ _).trans (((hf₃ _).trans (congrArg Q.model ?_)).symm)
    simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add]
    rw [hΦ0 _ (div_ne_zero hu0 (by norm_num)) (by rw [norm_div, hu1, Complex.norm_ofNat]),
      hTlast _ (by rw [add_sub_cancel_left, norm_div, norm_neg, Complex.norm_conj, hu1,
        Complex.norm_ofNat]), ← Complex.inv_eq_conj hu1]
    congr 1
    field_simp
    ring
  -- the parts fill the sphere
  have himage : Sum.elim f₁ f₃ '' W.body = S.body := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases x with x | x
      · replace hx := inl_mem_body_surfaceSum.1 hx
        obtain ⟨η, hη⟩ := Q.model.surjective (f₁ x)
        rw [Sum.elim_inl, ← hη, model_mem_body Q]
        rintro k w rfl
        by_contra hlt
        rw [not_le] at hlt
        by_cases hk : (k : ℕ) < n
        · have hxw : x = Q.model (w : OnePoint ℂ) := f₁.injective <| by
            rw [← hη, hf₁, hTid k hk w hlt.le]
          have := (model_mem_body P₁ _).1 (hxw ▸ hx) ⟨k, by omega⟩ w rfl
          linarith
        · have := hK₁ x hx w hη.symm
          linarith [hnear k (by omega) w hlt.le]
      · replace hx := inr_mem_body_surfaceSum.1 hx
        obtain ⟨w', hw', hle⟩ := hK₃ x hx
        rw [Sum.elim_inr, hw', model_mem_body Q]
        intro k w e
        obtain rfl := OnePoint.coe_injective e
        by_contra hlt
        rw [not_le] at hlt
        by_cases hk : (k : ℕ) < n
        · linarith [hfar k hk w' hlt.le]
        · obtain ⟨ξ, rfl⟩ := Q.model.surjective x
          obtain ⟨j, z, rfl, -, -, hz⟩ :=
            hhole k (by omega) w' hlt.le ξ (Q.model.injective ((hf₃ ξ).symm.trans hw'))
          have := (model_mem_body P₃ _).1 hx j z rfl
          rw [hz] at this
          linarith
    · obtain ⟨η, rfl⟩ := Q.model.surjective y
      rw [model_mem_body Q] at hy
      by_cases hK : ∃ w : ℂ, η = w ∧ ‖w - c‖ ≤ 2
      · obtain ⟨w, rfl, hw⟩ := hK
        refine ⟨Sum.inr (f₃.symm (Q.model (w : OnePoint ℂ))), ?_, f₃.apply_symm_apply _⟩
        refine inr_mem_body_surfaceSum.2 ?_
        obtain ⟨ξ, hξ⟩ := Q.model.surjective (f₃.symm (Q.model (w : OnePoint ℂ)))
        have hΦξ : Φ ξ = w := Q.model.injective <| by
          rw [← hf₃, hξ, f₃.apply_symm_apply]
        rw [← hξ]
        refine (model_mem_body P₃ _).2 fun j z e => not_lt.1 fun hlt => ?_
        subst e
        rcases eq_or_ne j 0 with rfl | hj
        · rw [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at hlt
          have hz0 : z ≠ 0 := fun e => by
            rw [e, hΦzero] at hΦξ
            exact OnePoint.infty_ne_coe w hΦξ
          rw [hΦ0 z hz0 hlt.le, OnePoint.coe_eq_coe] at hΦξ
          rw [← hΦξ, sub_sub_cancel_left, norm_neg, norm_div, norm_one,
            div_le_iff₀ (norm_pos_iff.2 hz0)] at hw
          linarith
        · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
          have hu : ‖2 * (z - 2 * (j'.succ : ℕ))‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_ofNat]; linarith
          have e : R₃.disc j'.succ (2 * (z - 2 * (j'.succ : ℕ))) = Q.model (z : OnePoint ℂ) := by
            show Q.model _ = _
            congr 2
            ring
          have := (hΦdisc j' hu).symm.trans ((congrArg f₃ e).trans ((hf₃ _).trans
            (congrArg Q.model hΦξ)))
          rw [Q.disc_eq _ _ (mem_closedBall_zero_iff.2 hu)] at this
          have hlt' := hy (Fin.natAdd n j') w rfl
          rw [← OnePoint.coe_injective (Q.model.injective this), add_sub_cancel_left,
            norm_div, norm_mul, Complex.norm_ofNat] at hlt'
          linarith
      · refine ⟨Sum.inl (f₁.symm (Q.model η)), ?_, f₁.apply_symm_apply _⟩
        refine inl_mem_body_surfaceSum.2 ?_
        obtain ⟨ξ, hξ⟩ := Q.model.surjective (f₁.symm (Q.model η))
        rw [← hξ]
        refine (model_mem_body P₁ _).2 fun k z e => not_lt.1 fun hlt => ?_
        subst e
        have hη : η = (T z : OnePoint ℂ) := Q.model.injective <| by
          rw [← hf₁, hξ, f₁.apply_symm_apply]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 k.2) with hk | hk
        · rw [hTid k hk z hlt.le] at hη
          linarith [hy ⟨k, by omega⟩ z hη]
        · rw [hk] at hlt
          refine hK ⟨_, hη, ?_⟩
          rw [hTlast z hlt.le, add_sub_cancel_left, norm_mul, Complex.norm_ofNat]
          linarith
  have hsub : Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    subsingleton_cohomology_of_model Q
  let G : Gluing W a b S :=
    { ne := Sum.inr_ne_inl
      keep := keep
      injective_keep := fun i i' h => by
        obtain ⟨i, rfl⟩ := Q.order.surjective i
        obtain ⟨i', rfl⟩ := Q.order.surjective i'
        refine congrArg Q.order ?_
        induction i using Fin.addCases with
        | left k =>
          induction i' using Fin.addCases with
          | left k' =>
            rw [hkl, hkl] at h
            rw [Fin.castSucc_injective _ (Sum.inl_injective h)]
          | right k' => rw [hkl, hkr] at h; exact absurd h Sum.inl_ne_inr
        | right k =>
          induction i' using Fin.addCases with
          | left k' => rw [hkr, hkl] at h; exact absurd h Sum.inr_ne_inl
          | right k' =>
            rw [hkr, hkr] at h
            rw [Fin.succ_injective _ (Sum.inr_injective h)]
      range_keep := by
        ext i
        constructor
        · rintro ⟨i, rfl⟩
          obtain ⟨i, rfl⟩ := Q.order.surjective i
          induction i using Fin.addCases with
          | left k =>
            rw [hkl]
            rintro (h | h)
            exacts [Sum.inl_ne_inr h, k.castSucc_lt_last.ne (Sum.inl_injective h)]
          | right k =>
            rw [hkr]
            rintro (h | h)
            exacts [Fin.succ_ne_zero k (Sum.inr_injective h), Sum.inr_ne_inl h]
        · intro hi
          simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, a, b] at hi
          rcases i with i | i
          · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 fun e => hi.2 (congrArg Sum.inl e)
            exact ⟨_, hkl k⟩
          · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun e => hi.1 (congrArg Sum.inr e)
            exact ⟨_, hkr j⟩
      toFun := Sum.elim f₁ f₃
      continuousOn_toFun := hGc.continuousOn
      image_body := himage
      toFun_eq_iff := fun x hx y hy => by
        constructor
        · intro h
          rcases x with x | x <;> rcases y with y | y
          · exact Or.inl (congrArg Sum.inl (f₁.injective h))
          · replace hx := inl_mem_body_surfaceSum.1 hx
            replace hy := inr_mem_body_surfaceSum.1 hy
            obtain ⟨w, hw, hle⟩ := hK₃ y hy
            have hw₁ : f₁ x = Q.model (w : OnePoint ℂ) := h.trans hw
            obtain ⟨u, hu, hy', hx'⟩ :=
              hcircle w (le_antisymm hle (hK₁ x hx w hw₁)) x y hw₁ hw
            exact Or.inr (Or.inr ⟨u, hu, congrArg Sum.inr hy', congrArg Sum.inl hx'⟩)
          · replace hx := inr_mem_body_surfaceSum.1 hx
            replace hy := inl_mem_body_surfaceSum.1 hy
            obtain ⟨w, hw, hle⟩ := hK₃ x hx
            have hw₁ : f₁ y = Q.model (w : OnePoint ℂ) := h.symm.trans hw
            obtain ⟨u, hu, hx', hy'⟩ :=
              hcircle w (le_antisymm hle (hK₁ y hy w hw₁)) y x hw₁ hw
            exact Or.inr (Or.inl ⟨u, hu, congrArg Sum.inr hx', congrArg Sum.inl hy'⟩)
          · exact Or.inl (congrArg Sum.inr (f₃.injective h))
        · rintro (rfl | ⟨u, hu, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
          · rfl
          · exact (hseam u hu).symm
          · exact hseam u hu
      toFun_disc := fun i u hu => by
        have hu' := (mem_sphere_zero_iff_norm.1 hu).le
        obtain ⟨i, rfl⟩ := Q.order.surjective i
        induction i using Fin.addCases with
        | left k => rw [hkl]; exact hTdisc k hu'
        | right j => rw [hkr]; exact hΦdisc j hu'
      preserves := fun φ z _ hc hφ => by
        rcases hz : φ z with x | x
        · obtain ⟨ψ, hψ, hψc, hψo⟩ := preservesOrientationAt_of_inl hc hφ hz
          exact (hψo.comp_homeomorph hψc hf₁o).congr
            (hψ.mono fun v hv => (congrArg (Sum.elim f₁ f₃) hv).symm)
        · obtain ⟨ψ, hψ, hψc, hψo⟩ := preservesOrientationAt_of_inr hc hφ hz
          exact (hψo.comp_homeomorph hψc hf₃o).congr
            (hψ.mono fun v hv => (congrArg (Sum.elim f₁ f₃) hv).symm)
      collapse := col
      collapse_toFun := fun x hx => by
        rcases x with x | x
        · replace hx := inl_mem_body_surfaceSum.1 hx
          exact hcol₁ x fun ⟨w, hw, e⟩ =>
            absurd (mem_ball_iff_norm.1 hw) (not_lt.2 (hK₁ x hx w e.symm))
        · replace hx := inr_mem_body_surfaceSum.1 hx
          obtain ⟨w, hw, hle⟩ := hK₃ x hx
          exact hcol₃ x ⟨w, mem_closedBall_iff_norm.2 hle, hw.symm⟩
      collapse_disc := fun i u hu => by
        have hu' := mem_closedBall_zero_iff.1 hu
        have h2 : ‖u / 2‖ ≤ 1 / 2 := by rw [norm_div, Complex.norm_ofNat]; linarith
        obtain ⟨i, rfl⟩ := Q.order.surjective i
        induction i using Fin.addCases with
        | left k =>
          rw [hkl, ← hTdisc k hu']
          refine hcol₁ _ ?_
          rw [hTdisc k hu', Q.disc_eq _ u hu]
          rintro ⟨w, hw, e⟩
          obtain rfl := hinj e
          rw [Fin.val_castAdd] at hw
          linarith [mem_ball_iff_norm.1 hw, hfar k k.2 (2 * (k : ℕ) + u / 2)
            (by rw [add_sub_cancel_left]; exact h2)]
        | right j =>
          rw [hkr, ← hΦdisc j hu']
          refine hcol₃ _ ?_
          rw [hΦdisc j hu', Q.disc_eq _ u hu]
          refine ⟨_, mem_closedBall_iff_norm.2 ((hnear (n + j) (by omega) _ ?_).trans
            (by norm_num)), rfl⟩
          rw [Fin.val_natAdd, add_sub_cancel_left]
          exact h2
      lagrangian_eq := Submodule.ext fun x => by
        rw [Subsingleton.elim x 0]
        simp }
  refine ⟨R₁, R₃, W, P₁, P₃, surfaceSumUnion R₁ R₃, G, ?_, ?_, hkl, hkr⟩
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    rcases hx with ⟨y, ⟨ξ, hξ, rfl⟩, e⟩ | ⟨y, ⟨ξ, hξ, rfl⟩, e⟩ <;>
      (obtain rfl : _ = x := e)
    · refine ⟨T.onePointCongr ξ, ?_, (sphereConj_model Q _ ξ).symm⟩
      rcases hξ with rfl | ⟨z, hz, rfl⟩
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨T z, ?_, rfl⟩
        have h := hT.sign_im z
        rcases (show z.im ≤ 0 from hz).lt_or_eq with h' | h'
        · exact (sign_eq_neg_one_iff.1 (h.trans (sign_neg h'))).le
        · rw [h', sign_zero] at h
          exact (sign_eq_zero_iff.1 h).le
    · refine ⟨Φ ξ, ?_, (hf₃ ξ).symm⟩
      rcases hξ with rfl | ⟨z, hz, rfl⟩
      · exact mem_insert_of_mem _ ⟨x₀, le_of_eq (Complex.ofReal_im x₀), hΦinf.symm⟩
      · cases hw : Φ z with
        | infty => exact mem_insert _ _
        | coe w =>
          refine mem_insert_of_mem _ ⟨w, ?_, rfl⟩
          have h := hΦim z w hw
          rcases (show z.im ≤ 0 from hz).lt_or_eq with h' | h'
          · exact (sign_eq_neg_one_iff.1 (h.trans (sign_neg h'))).le
          · rw [h', sign_zero] at h
            exact (sign_eq_zero_iff.1 h).le
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    rcases hx with ⟨y, ⟨ξ, hξ, rfl⟩, e⟩ | ⟨y, ⟨ξ, hξ, rfl⟩, e⟩ <;>
      (obtain rfl : _ = x := e)
    · refine ⟨T.onePointCongr ξ, ?_, (sphereConj_model Q _ ξ).symm⟩
      rcases hξ with rfl | ⟨z, hz, rfl⟩
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨T z, ?_, rfl⟩
        have h := hT.sign_im z
        rcases (show 0 ≤ z.im from hz).lt_or_eq with h' | h'
        · exact (sign_eq_one_iff.1 (h.trans (sign_pos h'))).le
        · rw [← h', sign_zero] at h
          exact (sign_eq_zero_iff.1 h).ge
    · refine ⟨Φ ξ, ?_, (hf₃ ξ).symm⟩
      rcases hξ with rfl | ⟨z, hz, rfl⟩
      · exact mem_insert_of_mem _ ⟨x₀, ge_of_eq (Complex.ofReal_im x₀), hΦinf.symm⟩
      · cases hw : Φ z with
        | infty => exact mem_insert _ _
        | coe w =>
          refine mem_insert_of_mem _ ⟨w, ?_, rfl⟩
          have h := hΦim z w hw
          rcases (show 0 ≤ z.im from hz).lt_or_eq with h' | h'
          · exact (sign_eq_one_iff.1 (h.trans (sign_pos h'))).le
          · rw [← h', sign_zero] at h
            exact (sign_eq_zero_iff.1 h).ge

/-- **A standard sphere with `n + 2` holes is the fusion of standard spheres with `n + 1` and with
three holes.** -/
theorem exists_fusion {S : ParametrizedSurface} {n : ℕ} (Q : StandardSphere S (n + 2)) :
    ∃ (rest three both : ParametrizedSurface) (P : StandardSphere rest (n + 1))
      (P' : StandardSphere three (2 + 1)) (U : Union rest three both)
      (G : Gluing both (U.indexEquiv.symm (.inr (P'.order 0)))
        (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) S),
      G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ both.body) ⊆ Q.lower ∧
      G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ both.body) ⊆ Q.upper ∧
      (∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd 2 k))) = .inl (P.order k.castSucc)) ∧
      ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ) :=
  exists_fusion_of_le le_rfl Q

end BordismPresentation.ModularFunctor

end
