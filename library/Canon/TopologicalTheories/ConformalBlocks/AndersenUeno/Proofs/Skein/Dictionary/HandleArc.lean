/-
The figure of the handle of a glueing moved onto that of a handle of parametrised surfaces.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Rays
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.ArcShift
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.HandleModel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Arc

/-!
# The two figures of a handle

In the space of the handle of a glueing a diffeomorphism supported about the arc carries the
figure of the glueing onto that of the gluing of parametrised surfaces: the verticals at the other
points are kept, and the arc is moved along itself so that the wide coupon over the first foot
becomes the narrow one in the middle.

## Main results

* `FarTopology.ConformalBlocks.Skein.IsGlueingFamily.exists_arcMotion`.
-/

open BordismB BordismB.MarkedSurface BordismPresentation.ModularFunctor CategoryTheory DGGPR
open DGGPR.Spanning MonoidalCategory RibbonGraphB
open Function Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FarTopology.ConformalBlocks.Skein

/-- The domain of the column read up to the radius `1`. -/
def wideDomain : Set (ℝ × ℝ × ℝ) :=
  arcPlace (1 / 4) ⁻¹' (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 2)

/-- The wide domain is open. -/
theorem isOpen_wideDomain : IsOpen wideDomain :=
  (isOpen_ball.prod isOpen_Ioo).preimage (contDiff_arcPlace _).continuous

/-- The wide domain is connected. -/
theorem isPreconnected_wideDomain : _root_.IsPreconnected wideDomain := by
  show _root_.IsPreconnected (arcPlace (1 / 4) ⁻¹' _)
  rw [arcPlace_eq_tubePlace]
  exact (tubeDiffeo (1 / 2, 1 / 2) (3 / 4) (by norm_num : (1 / 4 / 4 : ℝ) ≠ 0)
    (by norm_num : (1 / 2 : ℝ) ≠ 0)).toHomeomorph.isPreconnected_preimage.2
      ((convex_ball (0 : ℂ) 1).isPreconnected.prod isPreconnected_Ioo)

/-- The squared length of the placed point. -/
theorem normSq_arcPlace (p : ℝ × ℝ × ℝ) :
    Complex.normSq (arcPlace (1 / 4) p).1 =
      ((p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2) / 256 := by
  simp [arcPlace, Complex.normSq_apply]
  ring

/-- A point near the column with height in the column is in the wide domain. -/
theorem mem_wideDomain {p : ℝ × ℝ × ℝ} (h : (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2 < 256)
    (h' : p.2.2 ∈ Ioo (-(3 / 2) : ℝ) (5 / 2)) : p ∈ wideDomain := by
  refine ⟨mem_ball_zero_iff.2 ?_, ?_, ?_⟩
  · rw [← abs_norm, ← sq_lt_one_iff_abs_lt_one, ← Complex.normSq_eq_norm_sq, normSq_arcPlace]
    linarith
  · show 0 < 1 + (p.2.2 - 1 / 2) / 2
    linarith [h'.1]
  · show 1 + (p.2.2 - 1 / 2) / 2 < 2
    linarith [h'.2]

/-- The box of the shift is in the wide domain. -/
theorem shiftBox_subset : shiftBox ⊆ wideDomain := fun p ⟨h1, h2, h3⟩ =>
  mem_wideDomain (by nlinarith [h1.1, h1.2, h2.1, h2.2])
    ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- The coupon of a handle of parametrised surfaces. -/
theorem snd_handleFigure {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
    {T : ParametrizedSurface} (X : SmoothModel T) (a b : T.index) {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] (k : X.surface.carrier × ℝ → Z)
    (K : Set T.index) (l : T.index → C) (r : ℝ) {V V' : C} (f : V ⟶ V'ᘁ) :
    (BordismPresentation.ModularFunctor.handleFigure X a b k K l r
        (RibbonDiagramB.coupon (.of (V, true)) (.of (V', false)) f)).2 =
      {w | w.2 = Arrow.mk f ∧
        IsSameCoupon (arcChart X a b k r ∘ unitSquare.domRestrict RibbonDiagramB.square) w.1} := by
  have hf : Arrow.mk ((RibbonDiagramB.rowIso (.of (V, true))).hom ≫ f ≫
      (RibbonDiagramB.rowIso (.of (V', false))).inv) = Arrow.mk f :=
    congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id _))
  show (∅ ∪ ∅) ∪ (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b k r) (columnFigure _)).2 = _
  rw [union_empty, empty_union, columnFigure_coupon_arc (V, true) (V', false) f]
  ext w
  simp only [Figure.image, mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
  exact Eq.congr_right hf |>.and Iff.rfl

namespace IsGlueingFamily

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {D : DiscFamily S} {D' : DiscFamily S'}
  {W : BordismB S.surface S'.surface} {j : ℝ → S.surface.carrier → W.carrier}

/-- The chart of the column of the handle in the models. -/
def column (D : DiscFamily S) (p q : S.points) (j : ℝ → S.surface.carrier → W.carrier) :
    ℝ × ℝ × ℝ → W.carrier :=
  arcChart D.model p q (fun x => j x.2 x.1) (1 / 4)

/-- The column read in the coordinates of the glueing. -/
theorem column_apply (D : DiscFamily S) (j : ℝ → S.surface.carrier → W.carrier)
    (v : ℝ × ℝ × ℝ) :
    column D p q j v = ConformalBlocks.arcMap j (D.disc p) (D.disc q)
      (3 / 4 + v.2.2 / 2,
        (((v.1 - 1 / 2) / 16 : ℝ) : ℂ) + (((v.2.1 - 1 / 2) / 16 : ℝ) : ℂ) * Complex.I) := by
  show BordismPresentation.ModularFunctor.arcMap D.model p q (fun x => j x.2 x.1)
    (arcPlace (1 / 4) v) = _
  rw [arcMap_model]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [arcPlace]
    ring
  · simp only [arcPlace]
    push_cast
    linear_combination (-(((v.1 : ℂ) - 1 / 2) + ((v.2.1 : ℂ) - 1 / 2) * Complex.I) / 16) *
      Complex.I_sq

variable (hD : IsGlueingFamily G D D') (hj : IsHandleMap G W (D.disc p) (D.disc q) j)

include hj

/-- The column is regular on the wide domain. -/
theorem regular_column {v : ℝ × ℝ × ℝ} (hv : v ∈ wideDomain) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (column D p q j) v := by
  show IsLocalDiffeomorphAt _ _ _
    (BordismPresentation.ModularFunctor.arcMap D.model p q (fun x => j x.2 x.1) ∘
      arcPlace (1 / 4)) v
  rw [arcPlace_eq_tubePlace]
  refine IsLocalDiffeomorphAt.comp _ _
    ((tubeDiffeo (1 / 2, 1 / 2) (3 / 4) (by norm_num : (1 / 4 / 4 : ℝ) ≠ 0)
      (by norm_num : (1 / 2 : ℝ) ≠ 0)).isLocalDiffeomorph v) (regular_arcMap hj ?_)
  rwa [wideDomain, arcPlace_eq_tubePlace] at hv

/-- The column is injective on the wide domain. -/
theorem injOn_column : InjOn (column D p q j) wideDomain := by
  show InjOn
    (BordismPresentation.ModularFunctor.arcMap D.model p q (fun x => j x.2 x.1) ∘
      arcPlace (1 / 4)) _
  refine (injOn_arcMap hj).comp (fun v _ v' _ h => ?_) fun v hv => hv
  rw [arcPlace_eq_tubePlace] at h
  exact (tubeDiffeo (1 / 2, 1 / 2) (3 / 4) (by norm_num : (1 / 4 / 4 : ℝ) ≠ 0)
    (by norm_num : (1 / 2 : ℝ) ≠ 0)).injective h

/-- A ribbon of the arc of the glueing read in the column. -/
theorem pushPoint_column {C : Type u} {t : ℝ} (ht : t ∈ Ioo (-(3 / 2) : ℝ) (5 / 2)) (α β γ : ℝ)
    (V : C) :
    pushPoint (column D p q j) (axisPoint t, (0, 0, α), (β, 0, γ), V) =
      ⟨ConformalBlocks.arcMap j (D.disc p) (D.disc q) (3 / 4 + t / 2, 0),
        (α / 2) • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
          (ConformalBlocks.arcMap j (D.disc p) (D.disc q)) (3 / 4 + t / 2, 0) (1, 0),
        (β / 16) • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
            (ConformalBlocks.arcMap j (D.disc p) (D.disc q)) (3 / 4 + t / 2, 0) (0, 1) +
          (γ / 2) • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
            (ConformalBlocks.arcMap j (D.disc p) (D.disc q)) (3 / 4 + t / 2, 0) (1, 0), V⟩ := by
  set χ := ConformalBlocks.arcMap j (D.disc p) (D.disc q)
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun v => (v.2.2 / 2, (((v.1 / 16 : ℝ) : ℂ)) + ((v.2.1 / 16 : ℝ) : ℂ) * Complex.I)
      map_add' := fun v w => Prod.ext (by simp; ring) (by simp; ring)
      map_smul' := fun r v => Prod.ext (by simp; ring) (by simp; ring) }
  let L : ℝ × ℝ × ℝ → ℝ × ℂ := fun v => A v + (3 / 4, -(1 / 32) - (1 / 32 : ℂ) * Complex.I)
  have hL : HasFDerivAt L A (axisPoint t) := A.hasFDerivAt.add_const _
  have heq : column D p q j = χ ∘ L := funext fun v => by
    rw [column_apply, comp_apply]
    refine congrArg χ (Prod.ext ?_ ?_) <;> simp [L, A] <;> ring
  have hLt : L (axisPoint t) = (3 / 4 + t / 2, 0) := by
    refine Prod.ext ?_ ?_ <;> simp [L, A, axisPoint] <;> ring
  have hχ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (3 / 4 + t / 2, 0) :=
    (hj.2.2.2.2.2.1 _ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      mem_ball_self one_pos⟩).mdifferentiableAt (by simp)
  have hd : ∀ v : ℝ × ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (column D p q j) (axisPoint t) v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (3 / 4 + t / 2, 0) (A v) := fun v => by
    rw [heq, mfderiv_comp (axisPoint t) (hLt.symm ▸ hχ) hL.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hL.fderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (L (axisPoint t)) (A v) = _
    rw [hLt]
  refine figurePoint_ext ((congrFun heq _).trans (congrArg χ hLt)) ((hd _).trans ?_)
    ((hd _).trans ?_) V
  · exact (congrArg _ (show A ((0, 0, α) : ℝ × ℝ × ℝ) = (α / 2) • ((1 : ℝ), (0 : ℂ)) by
      simp [A])).trans ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ _).map_smul _ _)
  · exact (congrArg _ (show A ((β, 0, γ) : ℝ × ℝ × ℝ) =
      (β / 16) • ((0 : ℝ), (1 : ℂ)) + (γ / 2) • ((1 : ℝ), (0 : ℂ)) by simp [A])).trans
      (((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ _).map_add _ _).trans (congrArg₂ (· + ·)
        ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ _).map_smul _ _)
        ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ _).map_smul _ _)))

include hD

/-- The column preserves orientation on the wide domain. -/
theorem preservesAt_column {v : ℝ × ℝ × ℝ} (hv : v ∈ wideDomain) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt W.orientation
      (column D p q j) v := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) isPreconnected_wideDomain (fun w hw => regular_column hj hw)
    (x₀ := axisPoint (1 / 2)) (mem_wideDomain (by norm_num [axisPoint])
      (by norm_num [axisPoint])) ?_ hv
  refine (hD.isHandleMap_model hj).preservesAt_arcChart ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · simp [arcPlace, axisPoint]
  · simp [arcPlace, axisPoint]

omit hj hD in
/-- The marks of the other points in the models are those of the marked surface up to lengths. -/
theorem sameRays_keep {C : Type u} (δ : SurfaceDecoration S) (col : S.points → C) :
    DefectTQFT.MappingCylinder.SameRays (δ.decorate col {p, q}ᶜ).marks
      ((fun i => D.model.mark i (col i)) '' ({p, q}ᶜ : Set S.points)) := by
  obtain ⟨h₁, h₂⟩ := D.sameRays_model δ col
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, ⟨y, rfl⟩, hpt, h⟩ := h₂ _ ⟨x, mem_univ x, rfl⟩
    obtain rfl : y = x := Subtype.ext ((D.isMarkedDisc y).1.symm.trans
      ((congrArg (D.disc y) (mul_zero Complex.I).symm).trans hpt))
    exact ⟨_, mem_image_of_mem _ hx, hpt, h⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, ⟨y, -, rfl⟩, hpt, h⟩ := h₁ _ ⟨x, rfl⟩
    obtain rfl : y = x := Subtype.ext (hpt.trans
      ((congrArg (D.disc x) (mul_zero Complex.I)).trans (D.isMarkedDisc x).1))
    exact ⟨_, mem_image_of_mem _ hx, hpt, h⟩

omit hj in
/-- The verticals of the glueing are those in the models. -/
theorem verticals_eq {C : Type u} [Category.{0} C] (δ : SurfaceDecoration S) (col : S.points → C) :
    verticalFigure (δ.decorate col {p, q}ᶜ) j =
      verticalPart ((fun i => D.model.mark i (col i)) '' range hD.gluing.keep) (Ioo 0 1)
        j := by
  rw [show range hD.gluing.keep = ({p, q}ᶜ : Set S.points) from G.range_keep]
  refine (DefectTQFT.MappingCylinder.verticalFigure_withMarks (T := δ.decorate col {p, q}ᶜ)
    ((toFinite _).image _) ?_ (sameRays_keep δ col) j).symm.trans rfl
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
  rw [D.model.injective_center h]

/-- **The two figures of a handle differ by a motion supported about the arc.** -/
theorem exists_arcMotion :
    ∃ H : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier, CGP.IsBordismEquiv W W H ∧
      ∀ {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
        (δ : SurfaceDecoration S) (col : S.points → C) (f : col p ⟶ (col q)ᘁ),
        BordismFigure.map H
            (ConformalBlocks.handleFigure (δ.decorate col {p, q}ᶜ) j (D.disc p) (D.disc q) f) =
          BordismPresentation.ModularFunctor.handleFigure D.model p q (fun x => j x.2 x.1)
            (range hD.gluing.keep) col (1 / 4)
            (RibbonDiagramB.coupon (.of (col p, true)) (.of (col q, false)) f) := by
  obtain ⟨Sh, g, hS, hSb, hSdet, hSid, hgm, hgc, hgs, hg₀, hg₁, hg₂, hg₃, hax, hsq⟩ :=
    exists_arcShift
  have hbox : IsCompact shiftBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨H, hH, hHχ, hHid⟩ := exists_implant_bordismEquiv W (χ := column D p q j)
    isOpen_wideDomain
    (fun v hv => (regular_column hj hv).contMDiffAt.contMDiffWithinAt) (injOn_column hj)
    (fun v hv => preservesAt_column hD hj hv) hS hSb hSdet hbox shiftBox_subset hSid
  refine ⟨H, hH, fun {C} _ _ _ δ col f => ?_⟩
  set χ := ConformalBlocks.arcMap j (D.disc p) (D.disc q)
  have hwide : ∀ {t : ℝ}, t ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) → axisPoint t ∈ wideDomain :=
    fun ht => mem_wideDomain (by norm_num [axisPoint]) ht
  -- the motion along the axis
  have hpush : ∀ {t : ℝ}, t ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) → ∀ d > (0 : ℝ),
      (∀ β γ : ℝ, fderiv ℝ Sh (axisPoint t) (β, 0, γ) = (β, 0, d * γ)) → ∀ (α β γ : ℝ) (V : C),
      (⟨H (pushPoint (column D p q j) (axisPoint t, (0, 0, α), (β, 0, γ), V)).1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (column D p q j (axisPoint t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (column D p q j) (axisPoint t) (0, 0, α)),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (column D p q j (axisPoint t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (column D p q j) (axisPoint t) (β, 0, γ)), V⟩ :
        Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      pushPoint (column D p q j) (axisPoint (g t), (0, 0, d * α), (β, 0, d * γ), V) := by
    intro t ht d _ hd α β γ V
    have hv := hwide ht
    have hev : H ∘ column D p q j =ᶠ[𝓝 (axisPoint t)] column D p q j ∘ Sh :=
      eventually_of_mem (isOpen_wideDomain.mem_nhds hv) hHχ
    refine (map_pushPoint (axisPoint t, (0, 0, α), (β, 0, γ), V)
      (H.mdifferentiable (by simp) _) ((regular_column hj hv).mdifferentiableAt (by simp))).trans
        ((pushPoint_congr _ hev).trans ?_)
    have hg : g t ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) := ⟨hg₀ ▸ hgm ht.1, hg₁ ▸ hgm ht.2⟩
    refine figurePoint_ext (congrArg _ (hax t).1) ?_ ?_ V <;>
      rw [mfderiv_comp (axisPoint t)
        (by rw [(hax t).1]; exact (regular_column hj (hwide hg)).mdifferentiableAt (by simp))
        (hS.differentiable (by simp) _).mdifferentiableAt, mfderiv_eq_fderiv]
    · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (column D p q j) (Sh (axisPoint t))
        (fderiv ℝ Sh (axisPoint t) (0, 0, α)) = _
      rw [hd, (hax t).1]
    · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (column D p q j) (Sh (axisPoint t))
        (fderiv ℝ Sh (axisPoint t) (β, 0, γ)) = _
      rw [hd, (hax t).1]
  have haxis : ∀ (a : C × Bool) {I : Set ℝ}, I ⊆ Ioo (-(3 / 2) : ℝ) (5 / 2) →
      (fun z => (⟨H z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        (pushPoint (column D p q j) '' axisPoints a I) =
      pushPoint (column D p q j) '' axisPoints a (g '' I) := by
    intro a I hI
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨-, d, hd, hd'⟩ := hax t
      exact ⟨_, ⟨g t, mem_image_of_mem g ht, d * x, mul_pos hd hx, y, hy, d * w, rfl⟩,
        ((hpush (hI ht) d hd hd' _ y w a.1).trans (by rw [← mul_assoc]; rfl)).symm⟩
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, x, hx, y, hy, w, rfl⟩, rfl⟩
      obtain ⟨-, d, hd, hd'⟩ := hax t
      refine ⟨_, mem_image_of_mem _ ⟨t, ht, x / d, div_pos hx hd, y, hy, w / d, rfl⟩,
        (hpush (hI ht) d hd hd' _ y (w / d) a.1).trans ?_⟩
      rw [← mul_assoc, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
      rfl
  -- the arc of the glueing in the column
  have hleg : ∀ (V : C) (up : Bool) (I : Set ℝ), I ⊆ Ioo (0 : ℝ) 2 →
      {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C |
        ∃ t ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
          z = ⟨χ (t, 0), (a * outward up) • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (t, 0) (1, 0),
            b • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (t, 0) (0, 1) +
              e • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) χ (t, 0) (1, 0), V⟩} =
      pushPoint (column D p q j) ''
        axisPoints (V, up) ((fun t => 2 * t - 3 / 2) '' I) := by
    intro V up I hI
    ext z
    constructor
    · rintro ⟨t, ht, a, ha, b, hb, e, rfl⟩
      refine ⟨_, ⟨_, mem_image_of_mem _ ht, 2 * a, by positivity, 16 * b, by positivity, 2 * e,
        rfl⟩, (pushPoint_column hj ⟨by linarith [(hI ht).1], by linarith [(hI ht).2]⟩
          _ _ _ V).trans ?_⟩
      rw [show 3 / 4 + (2 * t - 3 / 2) / 2 = t by ring,
        show 2 * a * outward up / 2 = a * outward up by ring,
        show 16 * b / 16 = b by ring, show 2 * e / 2 = e by ring]
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, x, hx, y, hy, w, rfl⟩, rfl⟩
      refine ⟨t, ht, x / 2, by positivity, y / 16, by positivity, w / 2,
        (pushPoint_column hj ⟨by linarith [(hI ht).1], by linarith [(hI ht).2]⟩ _ _ _ V).trans ?_⟩
      rw [show 3 / 4 + (2 * t - 3 / 2) / 2 = t by ring,
        show x * outward up / 2 = x / 2 * outward up by ring]
  let e := StrictMono.orderIsoOfSurjective g hgm hgs
  have hIlow : g '' ((fun t => 2 * t - 3 / 2) '' Ioc (0 : ℝ) (1 / 3)) = legRange false := by
    rw [show (fun t : ℝ => 2 * t - 3 / 2) '' Ioc (0 : ℝ) (1 / 3) = Ioc (-(3 / 2)) (-(5 / 6)) by
      simpa [sub_eq_add_neg] using image_affine_Ioc (by norm_num : (0 : ℝ) < 2) (-(3 / 2))
        (0 : ℝ) (1 / 3) |>.trans (by norm_num)]
    rw [show g '' Ioc (-(3 / 2)) (-(5 / 6)) = Ioc (g (-(3 / 2))) (g (-(5 / 6))) from
      e.image_Ioc _ _, hg₀, hg₂]
    rfl
  have hIup : g '' ((fun t => 2 * t - 3 / 2) '' Ico (2 / 3 : ℝ) 2) = legRange true := by
    rw [show (fun t : ℝ => 2 * t - 3 / 2) '' Ico (2 / 3 : ℝ) 2 = Ico (-(1 / 6)) (5 / 2) by
      simpa [sub_eq_add_neg] using image_affine_Ico (by norm_num : (0 : ℝ) < 2) (-(3 / 2))
        (2 / 3 : ℝ) 2 |>.trans (by norm_num)]
    rw [show g '' Ico (-(1 / 6)) (5 / 2) = Ico (g (-(1 / 6))) (g (5 / 2)) from
      e.image_Ico _ _, hg₁, hg₃]
    rfl
  have hsubI : ∀ {I : Set ℝ}, I ⊆ Ioo 0 2 →
      (fun t : ℝ => 2 * t - 3 / 2) '' I ⊆ Ioo (-(3 / 2)) (5 / 2) := by
    rintro I hI _ ⟨t, ht, rfl⟩
    exact ⟨by linarith [(hI ht).1], by linarith [(hI ht).2]⟩
  have hlow : Ioc (0 : ℝ) (1 / 3) ⊆ Ioo 0 2 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hup : Ico (2 / 3 : ℝ) 2 ⊆ Ioo 0 2 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  -- the verticals stay
  have hclosed : IsClosed (column D p q j '' shiftBox) :=
    (hbox.image_of_continuousOn fun v hv =>
      (regular_column hj (shiftBox_subset hv)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hstay : ∀ (y : S'.points), ∀ t ∈ Ioo (0 : ℝ) 1,
      H =ᶠ[𝓝 (j t (D.disc (G.keep y) 0))] id := by
    intro y t ht
    have hnot : j t (D.disc (G.keep y) 0) ∈ (column D p q j '' shiftBox)ᶜ := by
      rintro ⟨v, hv, e⟩
      obtain ⟨i, hi, z, hz, s, hs, e'⟩ :=
        exists_arcMap_eq (X := D.model) (Y := D'.model) (B := W) (a := p) (b := q)
          (fun x => j x.2 x.1)
          (w := arcPlace (1 / 4) v) (shiftBox_subset hv)
      rcases (hj.2.2.2.1 t (Ioo_subset_Icc_self ht) s hs _ _).1 (e.symm.trans e') with
        ⟨-, hx⟩ | ⟨ht1, -⟩
      · have hne : G.keep y ≠ i := by
          rcases hi with rfl | rfl
          exacts [(keep_ne (G := G) y).1, (keep_ne (G := G) y).2]
        exact disjoint_left.1 (D.disjoint hne)
          (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
          ⟨Complex.I * z, by simpa using hz, hx.symm⟩
      · exact ht.2.ne ht1
    filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with z hz
    exact hHid z hz
  have hvert : BordismFigure.map H (verticalFigure (δ.decorate col {p, q}ᶜ) j) =
      verticalFigure (δ.decorate col {p, q}ᶜ) j := by
    refine Prod.ext ((image_congr ?_).trans (image_id _)) (image_empty _)
    rintro _ ⟨m, ⟨x, hx, rfl⟩, t, ht, a, -, b, -, e, rfl⟩
    obtain ⟨y, rfl⟩ : x ∈ range G.keep := G.range_keep.ge hx
    have h := hstay y t ht
    rw [(D.isMarkedDisc (G.keep y)).1] at h
    have hd : ∀ v, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (j t (G.keep y : S.surface.carrier)) v =
        v := fun v => by
      rw [h.mfderiv_eq, mfderiv_id]
      rfl
    exact figurePoint_ext h.self_of_nhds (hd _) (hd _) _
  -- the figure
  have hline := (hD.isHandleMap_model hj).image_pushPoint_longLine col f
  refine Prod.ext ?_ ?_
  · show _ '' ((verticalFigure (δ.decorate col {p, q}ᶜ) j).1 ∪ _ ∪ _) = _
    have hv₁ := congrArg Prod.fst hvert
    simp only [BordismFigure.map] at hv₁
    rw [image_union, image_union, hv₁, verticals_eq hD]
    simp only [BordismPresentation.ModularFunctor.handleFigure, Prod.fst_sup, sup_eq_union,
      union_assoc]
    refine congrArg _ (Eq.trans ?_ hline)
    rw [longLine, image_iUnion,
      show ∀ F : Bool → Set _, ⋃ b, F b = F false ∪ F true from fun F => by ext; simp]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · refine ((congrArg (_ '' ·) ?_).trans (haxis (col p, true) (hsubI hlow))).trans ?_
      · rw [← hleg (col p) true _ hlow]
        simp [outward, χ]
        rfl
      · rw [hIlow]; rfl
    · refine ((congrArg (_ '' ·) ?_).trans (haxis (col q, false) (hsubI hup))).trans ?_
      · rw [← hleg (col q) false _ hup]
        simp [outward, χ]
        rfl
      · rw [hIup]; rfl
  · set w₁ : unitSquare → W.carrier := fun u =>
      χ ((1 + (u : ℝ × ℝ).2) / 3, ((u : ℝ × ℝ).1 - 1 / 2 : ℝ) • Complex.I)
    have hk : StrictMono fun s => 3 * g (-(5 / 6) + 2 * s / 3) - 1 := fun a b h =>
      sub_lt_sub_right (mul_lt_mul_of_pos_left (hgm (by linarith)) three_pos) 1
    have hks : Surjective fun s => 3 * g (-(5 / 6) + 2 * s / 3) - 1 := fun y => by
      obtain ⟨t, ht⟩ := hgs ((y + 1) / 3)
      exact ⟨(t + 5 / 6) * (3 / 2), by
        show 3 * g _ - 1 = y
        rw [show -(5 / 6) + 2 * ((t + 5 / 6) * (3 / 2)) / 3 = t by ring, ht]; ring⟩
    set k := (StrictMono.orderIsoOfSurjective _ hk hks).toHomeomorph
    have hk0 : k 0 = 0 := by
      show 3 * g _ - 1 = 0
      rw [show -(5 / 6 : ℝ) + 2 * 0 / 3 = -(5 / 6) by ring, hg₂]; norm_num
    have hk1 : k 1 = 1 := by
      show 3 * g _ - 1 = 1
      rw [show -(5 / 6 : ℝ) + 2 * 1 / 3 = -(1 / 6) by ring, hg₃]; norm_num
    let ρ : unitSquare ≃ₜ unitSquare := ((Homeomorph.refl ℝ).prodCongr k).subtype fun u => by
      show u ∈ unitSquare ↔ (u.1, k u.2) ∈ unitSquare
      refine and_congr Iff.rfl (and_congr ?_ ?_)
      · conv_rhs => rw [← hk0]
        exact hk.le_iff_le.symm
      · conv_rhs => rw [← hk1]
        exact hk.le_iff_le.symm
    have hρ : IsSameCoupon (column D p q j ∘ unitSquare.domRestrict RibbonDiagramB.square)
        (H ∘ w₁) := by
      refine ⟨ρ, fun u => ?_, fun u => ⟨?_, ?_⟩, fun u u' _ _ h => h⟩
      · have hw : wideSquare (u : ℝ × ℝ) ∈ wideDomain := mem_wideDomain
          (by simp only [wideSquare]; nlinarith [u.2.1.1, u.2.1.2])
          ⟨by simp only [wideSquare]; linarith [u.2.2.1],
            by simp only [wideSquare]; linarith [u.2.2.2]⟩
        have e₁ : w₁ u = column D p q j (wideSquare u) := by
          rw [column_apply]
          refine congrArg χ (Prod.ext ?_ ?_)
          · simp [wideSquare]
            ring
          · simp [wideSquare, Complex.real_smul]
        show H (w₁ u) = _
        rw [e₁, hHχ _ hw, hsq _ u.2]
        refine congrArg (column D p q j) (Prod.ext rfl (Prod.ext rfl ?_))
        show g _ = 1 / 3 + (3 * g _ - 1) / 3
        ring
      · show k _ = 0 ↔ _
        rw [← hk0, k.injective.eq_iff, hk0]
      · show k _ = 1 ↔ _
        rw [← hk1, k.injective.eq_iff, hk1]
    refine Eq.trans ?_ (snd_handleFigure D.model p q (Z := W.carrier) (fun x => j x.2 x.1)
      (range hD.gluing.keep) col (1 / 4) f).symm
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      exact ⟨hw, hρ.trans (hw'.comp_left H)⟩
    · rintro ⟨hw, hw'⟩
      refine ⟨(H.symm ∘ z.1, z.2), ⟨hw, ?_⟩, Prod.ext ?_ rfl⟩
      · have h := (hρ.symm.trans hw').comp_left H.symm
        rwa [← comp_assoc, show ⇑H.symm ∘ ⇑H = id from funext H.symm_apply_apply,
          id_comp] at h
      · exact funext fun u => H.apply_symm_apply _

end IsGlueingFamily

end FarTopology.ConformalBlocks.Skein

end
