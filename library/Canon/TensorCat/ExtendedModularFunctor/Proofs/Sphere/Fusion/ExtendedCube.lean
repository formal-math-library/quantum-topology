/-
The cube of a ball continued through a handle on top of it.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Absorption
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Tubes
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.TopPoints
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.AxisCoord
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.BallPairing

/-!
# The cube of a ball continued through a handle

A ball which is a part of the first piece of a gluing with a handle space has a cube, which goes
on through the handle up to the height `2`.  The continued cube is regular below the seam and
along the lines over the rows, and the stretched map of the absorption is the continued cube in
the cube of the ball.

## Main definitions

* `BordismPresentation.ModularFunctor.rowCoord`: coordinates about a line over a place of a row.
* `BordismPresentation.ModularFunctor.extCube`: the cube of a ball continued through a cylinder.
* `BordismPresentation.ModularFunctor.IsBallPart`: a ball as a part of a bordism.

## Main results

* `BordismPresentation.ModularFunctor.IsBallPart.absorb_faceChart`.
* `BordismPresentation.ModularFunctor.IsBallPart.image_line`, `map_drawing`: figures in the
  continued cube.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold BordismB BordismB.ParametrizedSurface
open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The coordinates about the line over the place `c` of the row, stretched by `s` along it, one
higher. -/
def rowCoord (c : ℝ) {s : ℝ} (hs : 0 < s) :
    (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun w := (1 / 2 - w.1.im, c + s * w.1.re, w.2 + 1)
  invFun p := (Complex.equivRealProdCLM.symm ((p.2.1 - c) / s, 1 / 2 - p.1), p.2.2 - 1)
  left_inv w := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [hs.ne']
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    field_simp
    ring
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact (contDiff_const.sub (Complex.imCLM.contDiff.comp contDiff_fst)).prodMk
      ((contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst))).prodMk
        (contDiff_snd.add contDiff_const))
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact (Complex.equivRealProdCLM.symm.contDiff.comp
      (((contDiff_snd.fst.sub contDiff_const).div_const _).prodMk
        (contDiff_const.sub contDiff_fst))).prodMk (contDiff_snd.snd.sub contDiff_const)

@[simp]
theorem rowCoord_apply (c : ℝ) {s : ℝ} (hs : 0 < s) (w : ℂ × ℝ) :
    rowCoord c hs w = (1 / 2 - w.1.im, c + s * w.1.re, w.2 + 1) :=
  rfl

/-- These coordinates run upwards and take `-i` across the plane of the row. -/
theorem axisCoord_rowCoord (c : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    AxisCoord (rowCoord c hs) t (0, 0, 1) := by
  set L : ℂ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (-Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
      ((s • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℝ))
  have h : HasFDerivAt (rowCoord c hs) L ((0 : ℂ), t) := by
    have e : ⇑(rowCoord c hs) = fun w => L w + (1 / 2, c, 1) := funext fun w =>
      Prod.ext (by simp [L]; ring) (Prod.ext (by simp [L]; ring) (by simp [L]))
    rw [e]
    exact L.hasFDerivAt.add_const _
  refine ⟨Eventually.of_forall fun p => (rowCoord c hs).contMDiff.contDiff.contDiffAt, ?_,
    ⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩⟩ <;> rw [h.fderiv]
  · intro v w hvw
    simp only [L, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hvw
    simp [hs.ne'] at hvw
    exact Prod.ext (Complex.ext hvw.2.1 hvw.1) hvw.2.2
  · simp [L]
  · simp [L]

variable (M : CGP.UnitBall.Model)

/-- Near the top the cube is the collar. -/
theorem faceChart_eq_outCollar (x y : ℝ) {t : ℝ} (ht : t ∈ Ioc (7 / 8 : ℝ) 1) :
    faceChart M (x, y, t) = M.W.outCollar (halfLineMk (1 - t), facePoint (x, y)) :=
  M.isSpaceModel.2.1 <| by
    rw [ι_faceChart M ⟨by linarith [ht.1], ht.2⟩,
      ι_outCollar_halfLineMk M (by linarith [ht.2]) (by linarith [ht.1]), sub_sub_cancel]

/-! ### The cube of one ball -/

section Continued

variable {L : ClosedOrientedManifold 2} {S₀ T₀ : ParametrizedSurface} {a b : S₀.index}
  {G₀ : Gluing S₀ a b T₀} {X₀ : SmoothModel S₀} {Y₀ : SmoothModel T₀}
  {B₀ : BordismB L X₀.surface} {B : BordismB X₀.surface Y₀.surface}
  {Z₀ : BordismB L Y₀.surface}

/-- The cube of a ball in `B₀`, continued through the cylinder of `q` up to the height `2`. -/
def extCube (j₁ : B₀.carrier → Z₀.carrier) (j₂ : B.carrier → Z₀.carrier)
    (q : X₀.surface.carrier × ℝ → B.carrier) (e : M.W.carrier → B₀.carrier)
    (κ : (ClosedOrientedManifold.sphere 2).carrier → X₀.surface.carrier) (p : ℝ × ℝ × ℝ) :
    Z₀.carrier :=
  if p.2.2 < 1 then j₁ (e (faceChart M p))
  else j₂ (q (κ (facePoint (p.1, p.2.1)), p.2.2 - 1))

/-- The map `e` shows the ball as a part of `B₀` over the part `κ` of its outgoing surface. -/
structure IsBallPart (e : M.W.carrier → B₀.carrier)
    (κ : (ClosedOrientedManifold.sphere 2).carrier → X₀.surface.carrier) : Prop where
  regular : ∀ w, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e w
  injective : Injective e
  outCollar : ∀ t y, B₀.outCollar (t, κ y) = e (M.W.outCollar (t, y))
  mem_range : ∀ t y, B₀.outCollar (t, y) ∈ range e → y ∈ range κ

variable {M} {j₁ : B₀.carrier → Z₀.carrier} {j₂ : B.carrier → Z₀.carrier}
  {q : X₀.surface.carrier × ℝ → B.carrier} {e : M.W.carrier → B₀.carrier}
  {κ : (ClosedOrientedManifold.sphere 2).carrier → X₀.surface.carrier}

/-- Below the height `1` the cube is that of the ball. -/
theorem extCube_of_lt {p : ℝ × ℝ × ℝ} (hp : p.2.2 < 1) :
    extCube M j₁ j₂ q e κ p = j₁ (e (faceChart M p)) :=
  if_pos hp

/-- From the height `1` on it is in the cylinder. -/
theorem extCube_of_ge {p : ℝ × ℝ × ℝ} (hp : 1 ≤ p.2.2) :
    extCube M j₁ j₂ q e κ p = j₂ (q (κ (facePoint (p.1, p.2.1)), p.2.2 - 1)) :=
  if_neg (not_lt.2 hp)

variable (hg : BordismB.IsGluing B₀ B Z₀ j₁ j₂) (hq : IsHandleMap G₀ X₀ Y₀ B q (1 / 4))
  (he : IsBallPart M e κ)

include he in
/-- The cube below the height `1` avoids the thin collar where it is that thin. -/
theorem IsBallPart.faceChart_notMem {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Ioc (0 : ℝ) 1) {d : ℝ}
    (hd : d ≤ 1 - p.2.2) (hd' : d ≤ 1 / 8) :
    e (faceChart M p) ∉ B₀.outCollar '' {u | halfLineCoord u.1 < d} := by
  rintro ⟨⟨u, y⟩, hu, h⟩
  obtain ⟨y, rfl⟩ := he.mem_range u y ⟨_, h.symm⟩
  rw [he.outCollar] at h
  have h' := congrArg sqRadius (congrArg M.ι (he.injective h))
  rw [ι_faceChart M (Ioc_subset_Icc_self hp), ← halfLineMk_coord u,
    ι_outCollar_halfLineMk M (halfLineCoord_nonneg u) (lt_of_lt_of_le hu hd'),
    sqRadius_smul_spacePoint, sqRadius_smul_spacePoint] at h'
  have hu' : halfLineCoord u < d := hu
  have := (pow_left_inj₀ (by linarith) hp.1.le two_ne_zero).1 h'
  linarith

include hg hq he in
/-- **The stretched map in the cube.** -/
theorem IsBallPart.absorb_faceChart {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 64) (x y : ℝ) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    absorb B₀ j₁ (j₂ ∘ q) δ (e (faceChart M (x, y, t))) =
      extCube M j₁ j₂ q e κ (x, y, topShift δ t) := by
  rcases le_or_gt t (1 - 3 * δ / 4) with h | h
  · rw [absorb_of_notMem hδ (he.faceChart_notMem (p := (x, y, t)) ht (d := 3 * δ / 4)
      (show 3 * δ / 4 ≤ 1 - t by linarith) (by linarith)), topShift_of_le hδ h,
      extCube_of_lt (show t < 1 by linarith)]
  · have hle : t ≤ topShift δ t := (le_shiftUp t).1
    rw [faceChart_eq_outCollar M x y (t := t) ⟨by linarith, ht.2⟩, ← he.outCollar,
      absorb_outCollar, halfLineCoord_mk_of_nonneg (sub_nonneg.2 ht.2), sub_sub_cancel]
    rcases lt_trichotomy (topShift δ t) 1 with hH | hH | hH
    · rw [concatLine_of_le hH.le, extCube_of_lt hH, he.outCollar,
        faceChart_eq_outCollar M x y (t := topShift δ t) ⟨by linarith, hH.le⟩]
    · rw [concatLine_of_le hH.le, extCube_of_ge hH.ge, hH, sub_self, hq.bottom]
      exact (hg.eq_iff _ _).2 ⟨_, rfl, rfl⟩
    · rw [concatLine_of_gt hH, extCube_of_ge hH.le]
      rfl

include hg he in
/-- The continued cube is regular below the seam. -/
theorem IsBallPart.regular_extCube {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (extCube M j₁ j₂ q e κ) p := by
  have hn : e (faceChart M p) ∉ B₀.outCollar '' {u | u.1.1 0 = 0} := by
    rintro ⟨⟨u, y⟩, hu, h⟩
    obtain ⟨y, rfl⟩ := he.mem_range u y ⟨_, h.symm⟩
    rw [he.outCollar] at h
    exact ModularFunctor.faceChart_notMem M hp ⟨(u, y), hu, he.injective h⟩
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z₀.carrier (isLocalDiffeomorphAt_faceChart (M := M) hp)
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z₀.carrier (he.regular _)
        (hg.isLocalDiffeomorphAt_left _ hn))) ?_
  filter_upwards [isOpen_coneSlab.mem_nhds hp] with w hw
  exact (extCube_of_lt hw.2).symm

/-! ### One line -/

variable {i : S₀.index} {c s : ℝ} (hs : 0 < s)
  (hdisc : ∀ z ∈ ball (0 : ℂ) (1 / 4),
    X₀.disc i z = κ (facePoint (1 / 2 - z.im, c + s * z.re)))

include hdisc in
/-- Above the seam the coordinates about the line are the cylinder. -/
theorem eventually_extCube_above {t : ℝ} (ht : 0 < t) :
    ∀ᶠ w in 𝓝 ((0 : ℂ), t),
      j₂ (discCoord X₀ i q w) = extCube M j₁ j₂ q e κ (rowCoord c hs w) := by
  filter_upwards [(isOpen_ball.prod isOpen_Ioi).mem_nhds
    (show ((0 : ℂ), t) ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioi 0 from
      ⟨mem_ball_self (by norm_num), ht⟩)] with w hw
  rw [rowCoord_apply, extCube_of_ge (show (1 : ℝ) ≤ w.2 + 1 by
    linarith [show (0 : ℝ) < w.2 from hw.2]), add_sub_cancel_right, ← hdisc _ hw.1]
  rfl

include hg hq he hdisc in
/-- At the seam they are the two-sided collar. -/
theorem IsBallPart.eventually_extCube_seam :
    ∀ᶠ w in 𝓝 ((0 : ℂ), (0 : ℝ)),
      bicollar B₀ B j₁ j₂ (w.2, X₀.disc i w.1) = extCube M j₁ j₂ q e κ (rowCoord c hs w) := by
  obtain ⟨ε, hε, hin⟩ := hq.eq_inCollar
  filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds
    (show ((0 : ℂ), (0 : ℝ)) ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-(1 / 8)) ε from
      ⟨mem_ball_self (by norm_num), by norm_num, hε⟩)] with w hw
  obtain ⟨hz, hl, hr⟩ := hw
  rw [rowCoord_apply, hdisc _ hz]
  rcases lt_trichotomy w.2 0 with h | h | h
  · rw [IsGluing.bicollar_of_nonpos h.le, extCube_of_lt (show w.2 + 1 < 1 by linarith),
      faceChart_eq_outCollar M _ _ (t := w.2 + 1) ⟨by linarith, by linarith⟩, ← he.outCollar]
    congr 4
    ring
  · rw [h, zero_add, extCube_of_ge le_rfl, sub_self, hq.bottom,
      IsGluing.bicollar_of_nonpos le_rfl, neg_zero]
    exact (hg.eq_iff _ _).2 ⟨_, rfl, rfl⟩
  · rw [hg.bicollar_of_nonneg h.le, extCube_of_ge (show 1 ≤ w.2 + 1 by linarith),
      add_sub_cancel_right, ← hdisc _ hz, hin i _ hz _ ⟨h.le, hr⟩]

include hg in
/-- The coordinates on the seam are regular. -/
theorem regular_seamCoord (i : S₀.index) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun w : ℂ × ℝ => bicollar B₀ B j₁ j₂ (w.2, X₀.disc i w.1)) ((0 : ℂ), (0 : ℝ)) := by
  have h0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun w : ℂ × ℝ => (w.2, w.1)) ((0 : ℂ), (0 : ℝ)) :=
    ({ toFun := fun w => (w.2, w.1)
       invFun := fun w => (w.2, w.1)
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       contMDiff_toFun := contDiff_snd.contMDiff.prodMk contDiff_fst.contMDiff
       contMDiff_invFun := contMDiff_snd.prodMk_space contMDiff_fst } :
      (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ)).isLocalDiffeomorph _
  exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z₀.carrier
    (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × X₀.surface.carrier)
      (g := Prod.map id (X₀.disc i)) h0
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
        (X₀.isLocalDiffeomorphAt_disc i (mem_ball_self (by norm_num)))))
    (hg.isLocalDiffeomorphAt_bicollar (X₀.disc i 0))

include hg hq in
/-- The coordinates of the cylinder about a line are regular in the composite. -/
theorem regular_discCoord_right (i : S₀.index) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun w => j₂ (discCoord X₀ i q w)) ((0 : ℂ), t) :=
  IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z₀.carrier
    (hq.regular_disc i (p := ((0 : ℂ), t)) ⟨mem_ball_self (by norm_num), ht⟩)
    (hg.isLocalDiffeomorphAt_right _ fun h => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
      exact hq.notMem_range_inEnd (p := (X₀.disc i 0, t)) ⟨ht.1, ht.2.le⟩ ⟨y, hy.symm⟩)

include hg hq he hs hdisc in
/-- The continued cube is regular along the line. -/
theorem IsBallPart.regular_extCube_line {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (extCube M j₁ j₂ q e κ)
      (1 / 2, c, H) := by
  rcases lt_or_ge H 1 with h | h
  · exact he.regular_extCube hg ⟨hH.1, h⟩
  set g := rowCoord c hs
  have hp : g.symm (1 / 2, c, H) = ((0 : ℂ), H - 1) :=
    g.injective ((g.apply_symm_apply _).trans (by simp [g]))
  have key : ∀ Γ : ℂ × ℝ → Z₀.carrier,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ Γ ((0 : ℂ), H - 1) →
      (∀ᶠ w in 𝓝 ((0 : ℂ), H - 1), Γ w = extCube M j₁ j₂ q e κ (g w)) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (extCube M j₁ j₂ q e κ)
        (1 / 2, c, H) := fun Γ hΓ hev => by
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1))
      Z₀.carrier (g.symm.isLocalDiffeomorph (1 / 2, c, H)) (by rw [hp]; exact hΓ)) ?_
    filter_upwards [(g.symm.continuous.tendsto' _ _ hp).eventually hev] with w hw
    exact hw.trans (congrArg _ (g.apply_symm_apply w))
  rcases h.eq_or_lt with h | h
  · subst h
    refine key (fun w => bicollar B₀ B j₁ j₂ (w.2, X₀.disc i w.1)) ?_ ?_ <;> rw [sub_self]
    exacts [regular_seamCoord hg i, he.eventually_extCube_seam hg hq hs hdisc]
  · exact key _ (regular_discCoord_right hg hq i ⟨sub_pos.2 h, by linarith [hH.2]⟩)
      (eventually_extCube_above hs hdisc (sub_pos.2 h))

variable {C : Type u}

include hg hq he hs hdisc in
/-- **The ribbon of a line**: on the seam and through the cylinder it is straight in the continued
cube. -/
theorem IsBallPart.image_line {I : Set ℝ} (hI : I ⊆ Ioo 0 1) (V : C) :
    rod (fun w => bicollar B₀ B j₁ j₂ (w.2, X₀.disc i w.1)) {0} V ∪
      (fun z => (⟨j₂ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z₀.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X₀ i q) I V =
      pushPoint (extCube M j₁ j₂ q e κ) ''
        ⋃ H ∈ insert (1 : ℝ) ((fun t => t + 1) '' I), ribbonFibre (1 / 2, c, H) (0, 0, 1) V := by
  have hline : ∀ t ∈ Ico (0 : ℝ) 1,
      rowCoord c hs ((0 : ℂ), t) = (1 / 2, c, t + 1) := fun t _ => by simp
  have hreg : ∀ t ∈ Ico (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (extCube M j₁ j₂ q e κ) (rowCoord c hs ((0 : ℂ), t)) := fun t ht => by
    rw [hline t ht]
    exact he.regular_extCube_line hg hq hs hdisc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0 : rod (fun w => bicollar B₀ B j₁ j₂ (w.2, X₀.disc i w.1)) {0} V =
      pushPoint (extCube M j₁ j₂ q e κ) '' ribbonFibre (1 / 2, c, 1) (0, 0, 1) V := by
    have h := (axisCoord_rowCoord c hs 0).image_rod (j := id) (hreg 0 ⟨le_rfl, one_pos⟩)
      (regular_seamCoord hg i) (he.eventually_extCube_seam hg hq hs hdisc) V
    rw [hline 0 ⟨le_rfl, one_pos⟩, zero_add] at h
    refine (((image_congr fun z _ => ?_).trans (image_id _)).symm).trans h
    refine figurePoint_ext (x' := z.1) rfl ?_ ?_ z.2.2.2 <;> rw [mfderiv_id] <;> rfl
  have h1 : ∀ t ∈ I, (fun z => (⟨j₂ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z₀.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X₀ i q) {t} V =
      pushPoint (extCube M j₁ j₂ q e κ) '' ribbonFibre (1 / 2, c, t + 1) (0, 0, 1) V :=
    fun t ht => by
    rw [← hline t (Ioo_subset_Ico_self (hI ht))]
    exact (axisCoord_rowCoord c hs t).image_rod (hreg t (Ioo_subset_Ico_self (hI ht)))
      (hq.regular_disc i (p := ((0 : ℂ), t)) ⟨mem_ball_self (by norm_num), hI ht⟩)
      (eventually_extCube_above hs hdisc (hI ht).1) V
  have hsplit : rod (discCoord X₀ i q) I V = ⋃ t ∈ I, rod (discCoord X₀ i q) {t} V := by
    ext z
    simp only [rod, mem_iUnion, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, t, rfl, h⟩, fun ⟨t, ht, _, rfl, h⟩ => ⟨_, ht, h⟩⟩
  rw [h0, hsplit, biUnion_insert, biUnion_image, image_union, image_iUnion₂, image_iUnion₂]
  exact congrArg _ (iUnion₂_congr h1)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

include hg he in
omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **A drawing in the ball** is the drawing in the continued cube. -/
theorem IsBallPart.map_drawing {F : Figure C} (h₁ : ∀ z ∈ F.1, z.1 ∈ coneSlab)
    (h₂ : ∀ w ∈ F.2, ∀ s, w.1 s ∈ coneSlab) :
    BordismFigure.map j₁ (BordismFigure.map e (Figure.image (𝓡∂ (2 + 1)) (faceChart M) F)) =
      Figure.image (𝓡∂ (2 + 1)) (extCube M j₁ j₂ q e κ) F := by
  rw [map_figureImage _ _ F (fun z hz => (isLocalDiffeomorphAt_faceChart (M := M) (h₁ z hz))
      |>.mdifferentiableAt (by simp)) fun z hz => (he.regular _).mdifferentiableAt (by simp),
    map_figureImage _ _ F (fun z hz => ((isLocalDiffeomorphAt_faceChart (M := M) (h₁ z hz)).comp _ _
      (he.regular _)).mdifferentiableAt (n := ∞) (by simp))
      fun z hz => (hg.contMDiff_left _).mdifferentiableAt (by simp)]
  have hev : ∀ p ∈ coneSlab,
      j₁ ∘ (e ∘ faceChart M) =ᶠ[𝓝 p] extCube M j₁ j₂ q e κ := fun p hp => by
    filter_upwards [isOpen_coneSlab.mem_nhds hp] with x hx
    exact (extCube_of_lt hx.2).symm
  refine Prod.ext (image_congr fun z hz => ?_) ?_
  · have h := hev z.1 (h₁ z hz)
    refine figurePoint_ext h.self_of_nhds ?_ ?_ _ <;> rw [h.mfderiv_eq] <;> rfl
  · refine Set.ext fun w => exists_congr fun w₀ => and_congr_right fun hw₀ => ?_
    rw [show (j₁ ∘ (e ∘ faceChart M)) ∘ w₀.1 = extCube M j₁ j₂ q e κ ∘ w₀.1 from
      funext fun x => (hev _ (h₂ w₀ hw₀ x)).self_of_nhds]

open Classical in
include hq in
omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The verticals of a handle figure are lines: short at the two feet, full at the other circles. -/
theorem IsHandleMap.verticals_eq (l : S₀.index → C) :
    (verticalPart ((fun i => X₀.mark i (l i)) '' range G₀.keep) (Ioo 0 1)
        fun t x => q (x, t)).1 ∪
      (verticalPart {X₀.mark a (l a), X₀.mark b (l b)} (Ioc 0 (1 / 4)) fun t x => q (x, t)).1 =
      ⋃ i, rod (discCoord X₀ i q) (if i = a ∨ i = b then Ioc 0 (1 / 4) else Ioo 0 1) (l i) := by
  have hd : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (discCoord X₀ i q) (0, t) := fun i t ht => (hq.regular_disc i (p := ((0 : ℂ), t))
        ⟨mem_ball_self (by norm_num), ht⟩).mdifferentiableAt (by simp)
  rw [← image_pair (fun i => X₀.mark i (l i)),
    verticalPart_marks X₀ q _ l _ (fun i _ t ht => hd i t ht),
    verticalPart_marks X₀ q _ l _ (fun i _ t ht => hd i t ⟨ht.1, by linarith [ht.2]⟩),
    ← biUnion_univ (fun i =>
      rod (discCoord X₀ i q) (if i = a ∨ i = b then Ioc 0 (1 / 4) else Ioo 0 1) (l i)),
    show (univ : Set S₀.index) = range G₀.keep ∪ {a, b} by rw [G₀.range_keep, compl_union_self],
    biUnion_union]
  refine congrArg₂ (· ∪ ·) (iUnion₂_congr fun i hi => ?_) (iUnion₂_congr fun i hi => ?_)
  · rw [G₀.range_keep] at hi
    rw [if_neg (by simpa using hi)]
  · rw [if_pos (by simpa using hi)]

end Continued

end BordismPresentation.ModularFunctor

end
