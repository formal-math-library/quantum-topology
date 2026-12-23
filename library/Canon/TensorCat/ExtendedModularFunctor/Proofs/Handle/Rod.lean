/-
Straight ribbons and columns in disc coordinates about the lines over the marked points.
-/
import Canon.DGGPR.Proofs.LawsHold.Ribbons
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Regular

/-!
# Ribbons in disc coordinates

The discs of a smooth model give coordinates `(z, t)` about the line over each marked point.  In
them the ribbons over the point are the vectors along `t` framed by `-i`.  A map which commutes
with two such coordinates up to an increasing change of `t` carries these ribbons onto each other,
and one which commutes with two coordinates about an arc carries columns onto each other.

## Main definitions

* `BordismPresentation.ModularFunctor.rod Γ I V`: the ribbon along the axis of `Γ` over `I`.
* `BordismPresentation.ModularFunctor.discCoord X i q`: the coordinates about the line over the
  circle `i`.

## Main results

* `BordismPresentation.ModularFunctor.image_rod`: images of ribbons.
* `BordismPresentation.ModularFunctor.coreFigure_mark`, `verticalPart_marks`,
  `ribbonsOver_marks`: straight ribbons over marked points are rods.
* `BordismPresentation.ModularFunctor.map_arcColumn`: images of columns.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} {W W' : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [TopologicalSpace W']
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W']

/-- The ribbon along the axis of the coordinates `Γ` at the parameters in `I`, coloured by `V`:
it runs upwards and is framed by the direction `-i`. -/
def rod (Γ : ℂ × ℝ → W) (I : Set ℝ) (V : C) :
    Set (Σ x : W, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ t ∈ I, ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∃ e : ℝ,
    z = ⟨Γ (0, t), mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ (0, t) ((0 : ℂ), c),
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ (0, t) (d • (-Complex.I : ℂ), e), V⟩}

variable {Γ : ℂ × ℝ → W} {Γ' : ℂ × ℝ → W'} {I J : Set ℝ} {V : C}

/-- A point of a ribbon is on its axis. -/
theorem exists_fst_of_mem_rod
    {z : Σ x : W, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ rod Γ I V) : ∃ t ∈ I, z.1 = Γ (0, t) := by
  obtain ⟨t, ht, c, -, d, -, e, rfl⟩ := hz
  exact ⟨t, ht, rfl⟩

/-- Ribbons over a union of parameters. -/
theorem rod_union : rod Γ (I ∪ J) V = rod Γ I V ∪ rod Γ J V := by
  ext z
  simp only [rod, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht | ht, h⟩
    exacts [Or.inl ⟨t, ht, h⟩, Or.inr ⟨t, ht, h⟩]
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    exacts [⟨t, Or.inl ht, h⟩, ⟨t, Or.inr ht, h⟩]

/-- The derivative of a change of the parameter along the axis. -/
theorem hasFDerivAt_prodMk_snd {φ : ℝ → ℝ} {k t : ℝ} (z : ℂ) (hφ : HasDerivAt φ k t) :
    HasFDerivAt (fun p : ℂ × ℝ => (p.1, φ p.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ k).comp (ContinuousLinearMap.snd ℝ ℂ ℝ))) (z, t) :=
  hasFDerivAt_fst.prodMk (hφ.hasFDerivAt.comp (z, t) hasFDerivAt_snd)

/-- **A map which commutes with the coordinates carries ribbons onto ribbons.** -/
theorem image_rod {j : W → W'} {φ : ℝ → ℝ}
    (hj : ∀ t ∈ I, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Γ (0, t)))
    (hΓ : ∀ t ∈ I, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ (0, t))
    (hΓ' : ∀ t ∈ I, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ' (0, φ t))
    (hφ : ∀ t ∈ I, ∃ k > (0 : ℝ), HasDerivAt φ k t)
    (he : ∀ t ∈ I, ∀ᶠ p in 𝓝 ((0 : ℂ), t), j (Γ p) = Γ' (p.1, φ p.2)) :
    (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : W', TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      rod Γ I V = rod Γ' (φ '' I) V := by
  have key : ∀ t ∈ I, ∃ k > (0 : ℝ), ∀ (a : ℂ) (b : ℝ),
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Γ (0, t))
          (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ (0, t) (a, b)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ' (0, φ t) (a, b * k) := by
    intro t ht
    obtain ⟨k, hk, hd⟩ := hφ t ht
    refine ⟨k, hk, fun a b => ?_⟩
    have hm : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (fun p : ℂ × ℝ => (p.1, φ p.2)) ((0 : ℂ), t) _ :=
      (hasFDerivAt_prodMk_snd 0 hd).hasMFDerivAt
    have h1 := ((hj t ht).hasMFDerivAt.comp ((0 : ℂ), t) (hΓ t ht).hasMFDerivAt)
    have h2 := ((hΓ' t ht).hasMFDerivAt.comp ((0 : ℂ), t) hm).congr_of_eventuallyEq (he t ht)
    have h3 := congrArg (fun L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L (a, b))
      (hasMFDerivAt_unique h1 h2)
    refine h3.trans ?_
    show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ' (0, φ t) (a, b • k) = _
    rw [smul_eq_mul]
  have hpt : ∀ t ∈ I, j (Γ (0, t)) = Γ' (0, φ t) := fun t ht => (he t ht).self_of_nhds
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, c, hc, d, hd, e, rfl⟩, rfl⟩
    obtain ⟨k, hk, hk'⟩ := key t ht
    exact ⟨φ t, ⟨t, ht, rfl⟩, c * k, mul_pos hc hk, d, hd, e * k,
      figurePoint_ext (hpt t ht) (hk' 0 c) (hk' _ e) _⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, c, hc, d, hd, e, rfl⟩
    obtain ⟨k, hk, hk'⟩ := key t ht
    refine ⟨_, ⟨t, ht, c / k, div_pos hc hk, d, hd, e / k, rfl⟩,
      figurePoint_ext (hpt t ht) ?_ ?_ _⟩
    · exact (hk' 0 (c / k)).trans (by rw [div_mul_cancel₀ _ hk.ne'])
    · exact (hk' _ (e / k)).trans (by rw [div_mul_cancel₀ _ hk.ne'])

/-- Coordinates which agree up to an increasing change of the parameter have the same ribbons. -/
theorem rod_comp [IsManifold (𝓡∂ (2 + 1)) ∞ W] {Γ' : ℂ × ℝ → W} {φ : ℝ → ℝ}
    (hΓ : ∀ t ∈ I, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ (0, t))
    (hΓ' : ∀ t ∈ I, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ' (0, φ t))
    (hφ : ∀ t ∈ I, ∃ k > (0 : ℝ), HasDerivAt φ k t)
    (he : ∀ t ∈ I, ∀ᶠ p in 𝓝 ((0 : ℂ), t), Γ p = Γ' (p.1, φ p.2)) :
    rod Γ I V = rod Γ' (φ '' I) V := by
  rw [← image_rod (j := id) (fun _ _ => mdifferentiableAt_id) hΓ hΓ' hφ he]
  refine Eq.symm ((image_congr fun z _ => ?_).trans (image_id _))
  refine figurePoint_ext (x' := z.1) rfl ?_ ?_ z.2.2.2 <;> rw [mfderiv_id] <;> rfl

variable {S : ParametrizedSurface} (X : SmoothModel S)

/-- The coordinates about the line over the circle `i`, read by `q`. -/
def discCoord {Z : Type*} (i : S.index) (q : X.surface.carrier × ℝ → Z) (p : ℂ × ℝ) : Z :=
  q (X.disc i p.1, p.2)

/-- The discs of a model are regular near their centres. -/
theorem SmoothModel.isLocalDiffeomorphAt_disc (i : S.index) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / 2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (X.disc i) z :=
  X.smooth i z hz

/-- The straight ribbon over a marked point at one parameter is the ribbon in disc
coordinates. -/
theorem coreFigure_mark (Ψ : ℝ × X.surface.carrier → W) (i : S.index) (V : C) (s : ℝ)
    (h : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (fun p => Ψ (p.2, X.disc i p.1)) (0, s)) :
    coreFigure Ψ (X.mark i V) s = rod (fun p => Ψ (p.2, X.disc i p.1)) {s} V := by
  set Γ : ℂ × ℝ → W := fun p => Ψ (p.2, X.disc i p.1)
  set L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ (0, s)
  have hd := X.isLocalDiffeomorphAt_disc i (mem_ball_self (by norm_num) : (0 : ℂ) ∈ _)
  -- along the line
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (fun t : ℝ => ((0 : ℂ), t)) s
      (ContinuousLinearMap.inr ℝ ℂ ℝ) :=
    ((hasFDerivAt_const (0 : ℂ) s).prodMk (hasFDerivAt_id s)).congr_fderiv
      (by ext <;> simp) |>.hasMFDerivAt
  have hline : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, X.disc i 0)) s 1 :
      EuclideanSpace ℝ (Fin (2 + 1))) = L (0, 1) :=
    congrArg (fun M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => M 1)
      (h.hasMFDerivAt.comp s h1).mfderiv
  -- across it
  have hσ : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (s, y)) (X.disc i 0) := by
    have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ × ℝ) (fun y => (hd.localInverse y, s))
        (X.disc i 0) :=
      (hd.localInverse_mdifferentiableAt (by simp)).prodMk_space mdifferentiableAt_const
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ
        (hd.localInverse (X.disc i 0), s) := by
      rwa [hd.localInverse_left_inv hd.localInverse_mem_target]
    refine (h3.comp (X.disc i 0) h2).congr_of_eventuallyEq ?_
    filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
    simp only [Function.comp_apply, id] at hy
    simp [Γ, hy]
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) (fun z : ℂ => (z, s)) 0
      (ContinuousLinearMap.inl ℝ ℂ ℝ) :=
    ((hasFDerivAt_id (0 : ℂ)).prodMk (hasFDerivAt_const s (0 : ℂ))).congr_fderiv
      (by ext <;> simp) |>.hasMFDerivAt
  have hacross : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (s, y)) (X.disc i 0) (X.framing i) :
      EuclideanSpace ℝ (Fin (2 + 1))) = L (-Complex.I, 0) := by
    have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) ((fun y => Ψ (s, y)) ∘ X.disc i) 0 _ :=
      hσ.hasMFDerivAt.comp (0 : ℂ) (hd.mdifferentiableAt (by simp)).hasMFDerivAt
    exact congrArg (fun M : ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => M (-Complex.I))
      (hasMFDerivAt_unique h5 (show HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1))
        ((fun y => Ψ (s, y)) ∘ X.disc i) 0 (L.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) from
          HasMFDerivAt.comp (g := Γ) (f := fun z : ℂ => (z, s)) (0 : ℂ) h.hasMFDerivAt h4))
  have hv : ∀ c : ℝ, L (0, c) = c • L (0, 1) := fun c => by
    rw [← map_smul]
    simp
  have hw : ∀ d e : ℝ, L (d • (-Complex.I), e) = d • L (-Complex.I, 0) + e • L (0, 1) :=
    fun d e => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
  ext z
  constructor
  · rintro ⟨c, hc, d, hd, e, rfl⟩
    refine ⟨s, rfl, c, hc, d, hd, e, figurePoint_ext rfl ?_ ?_ _⟩
    · show (c * 1) • _ = L (0, c)
      rw [mul_one, hv]
      exact congrArg (c • ·) hline
    · show _ = L (d • (-Complex.I), e)
      rw [hw]
      exact congrArg₂ (fun x y => d • x + e • y) hacross hline
  · rintro ⟨t, rfl, c, hc, d, hd, e, rfl⟩
    refine ⟨c, hc, d, hd, e, figurePoint_ext rfl ?_ ?_ _⟩
    · show L (0, c) = (c * 1) • _
      rw [mul_one, hv]
      exact congrArg (c • ·) hline.symm
    · show L (d • (-Complex.I), e) = _
      rw [hw]
      exact congrArg₂ (fun x y => d • x + e • y) hacross.symm hline.symm

/-- The vertical ribbons over the marked points of some circles are ribbons in disc
coordinates. -/
theorem verticalPart_marks [Category.{v} C] (q : X.surface.carrier × ℝ → W) (K : Set S.index)
    (l : S.index → C)
    (H : Set ℝ)
    (h : ∀ i ∈ K, ∀ t ∈ H, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X i q) (0, t)) :
    (verticalPart ((fun i => X.mark i (l i)) '' K) H fun t x => q (x, t)).1 =
      ⋃ i ∈ K, rod (discCoord X i q) H (l i) := by
  have e : (verticalPart ((fun i => X.mark i (l i)) '' K) H fun t x => q (x, t)).1 =
      ribbonsOver (fun p => q (p.2, p.1)) ((fun i => X.mark i (l i)) '' K) H := by
    ext z
    simp only [verticalPart, mem_ribbonsOver_iff, coreFigure, mem_ofPred_eq]
    rfl
  rw [e]
  ext z
  simp only [mem_ribbonsOver_iff, mem_iUnion, exists_prop, mem_image]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, t, ht, hz⟩
    rw [coreFigure_mark X _ i _ t (h i hi t ht)] at hz
    obtain ⟨_, rfl, hz⟩ := hz
    exact ⟨i, hi, _, ht, hz⟩
  · rintro ⟨i, hi, t, ht, hz⟩
    refine ⟨_, ⟨i, hi, rfl⟩, t, ht, ?_⟩
    rw [coreFigure_mark X _ i _ t (h i hi t ht)]
    exact ⟨t, rfl, hz⟩

/-- The straight ribbons at one parameter over the marked points of the circles are ribbons in
disc coordinates. -/
theorem ribbonsOver_marks (Ψ : ℝ × X.surface.carrier → W) (l : S.index → C) (s : ℝ)
    (h : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (fun p => Ψ (p.2, X.disc i p.1)) (0, s)) :
    ribbonsOver Ψ (range fun i => X.mark i (l i)) {s} =
      ⋃ i, rod (fun p => Ψ (p.2, X.disc i p.1)) {s} (l i) := by
  ext z
  rw [mem_ribbonsOver_iff, mem_iUnion]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, rfl, hz⟩
    exact ⟨i, (coreFigure_mark X Ψ i _ _ (h i)).subset hz⟩
  · rintro ⟨i, hz⟩
    exact ⟨_, ⟨i, rfl⟩, s, rfl, (coreFigure_mark X Ψ i _ s (h i)).ge hz⟩

section Column

/-- The heights in arc coordinates of the points of the column lie between `1/4` and `7/4`. -/
theorem arcPlace_height_mem (r : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    (arcPlace r p).2 ∈ Icc (1 / 4 : ℝ) (7 / 4) := by
  obtain ⟨-, h0, h1⟩ := hp
  constructor <;> simp only [arcPlace] <;> linarith

/-- The domain about an arc which contains its column. -/
def arcNhd : Set (ℂ × ℝ) :=
  ball (0 : ℂ) (1 / 4) ×ˢ Ioo (3 / 16 : ℝ) (29 / 16)

/-- The domain about an arc is open. -/
theorem isOpen_arcNhd : IsOpen arcNhd :=
  isOpen_ball.prod isOpen_Ioo

/-- The places of the points of the column are in the domain. -/
theorem arcPlace_mem_arcNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    arcPlace (1 / 4) p ∈ arcNhd :=
  ⟨(arcPlace_mem (by norm_num) hp).1,
    Icc_subset_Ioo (by norm_num) (by norm_num) (arcPlace_height_mem _ hp)⟩

variable {a b : S.index} {q : X.surface.carrier × ℝ → W}

/-- The chart of the column is differentiable where the coordinates about the arc are
regular. -/
theorem mdifferentiableAt_arcChart
    (hreg : ∀ p ∈ arcNhd, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (arcMap X a b q) p)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (arcChart X a b q (1 / 4)) p :=
  (hreg _ (arcPlace_mem_arcNhd hp)).comp p
    ((contDiff_arcPlace _).contMDiff.mdifferentiable (by simp) p)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V' : C}
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] [IsManifold (𝓡∂ (2 + 1)) ∞ W']

/-- **A map which commutes with the coordinates about two arcs carries the column of one onto
that of the other.** -/
theorem map_arcColumn {j : W → W'} {T : ParametrizedSurface} {Y : SmoothModel T}
    {c d : T.index} {q' : Y.surface.carrier × ℝ → W'}
    (E : RibbonDiagramB C (.of (V, true)) (.of (V', false)))
    (hreg : ∀ p ∈ arcNhd, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (arcMap X a b q) p)
    (hj : ∀ p ∈ arcNhd, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (arcMap X a b q p))
    (he : ∀ p ∈ arcNhd, j (arcMap X a b q p) = arcMap Y c d q' p) :
    BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q (1 / 4)) (columnFigure E)) =
      Figure.image (𝓡∂ (2 + 1)) (arcChart Y c d q' (1 / 4)) (columnFigure E) := by
  rw [map_figureImage _ _ (columnFigure E)
    (fun z hz => mdifferentiableAt_arcChart X hreg (columnSlab_subset_column hz.2))
    fun z hz => hj _ (arcPlace_mem_arcNhd (columnSlab_subset_column hz.2))]
  have hev : ∀ p ∈ column,
      j ∘ arcChart X a b q (1 / 4) =ᶠ[𝓝 p] arcChart Y c d q' (1 / 4) := fun p hp => by
    filter_upwards [(contDiff_arcPlace (1 / 4)).continuous.continuousAt
      (isOpen_arcNhd.mem_nhds (arcPlace_mem_arcNhd hp))] with x hx
    exact he _ hx
  refine Prod.ext (image_congr fun z hz => ?_) ?_
  · have e := hev z.1 (columnSlab_subset_column hz.2)
    refine figurePoint_ext e.self_of_nhds ?_ ?_ _ <;> rw [e.mfderiv_eq] <;> rfl
  · refine Set.ext fun w => exists_congr fun w₀ => and_congr_right fun hw₀ => ?_
    rw [show (j ∘ arcChart X a b q (1 / 4)) ∘ w₀.1 = arcChart Y c d q' (1 / 4) ∘ w₀.1 from
      funext fun s => (hev _ (mem_column_of_mem_coupon hw₀ s)).self_of_nhds]

end Column

end BordismPresentation.ModularFunctor

end
