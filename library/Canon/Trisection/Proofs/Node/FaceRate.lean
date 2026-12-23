/-
The field of the face continued into the manifold.
-/
import Canon.Trisection.Proofs.Node.Band
import Canon.Trisection.Proofs.Node.NormalLine

/-!
# The field of the face in the manifold

In coordinates along the face the field of the face with a normal rate continues to a field along
which, inside each of the two pieces, the depth rises.

## Main results

* `HandleCalculus.exists_side_rate`: the rate on one side.
* `HandleCalculus.IsFaceMap.exists_faceChartField`: the continued field.
-/

open Set Filter Metric Topology Function
open Canon (differential)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Three coordinates and a normal one. -/
abbrev LineSpace : Type :=
  EuclideanSpace ℝ (Fin 3) × ℝ

section Side

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A regular equation of one side of the hyperplane falls along a tangent field with a large
normal rate on that side. -/
theorem exists_side_rate {θ : LineSpace → M}
    (hθ : IsLocalDiffeomorphAt 𝓘(ℝ, LineSpace) (𝓡 4) ∞ θ 0) {O : Set M}
    (hO : IsOpen O) (h0O : θ 0 ∈ O) {σ : M → ℝ} (hσ : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ σ O)
    (hreg : differential (𝓡 4) 𝓘(ℝ, ℝ) σ (θ 0) ≠ 0) {r : ℝ} (hr : r = 1 ∨ r = -1)
    (hzero : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), σ (θ (v, 0)) = 0)
    (hsign : ∀ᶠ z in 𝓝 (0 : LineSpace), 0 < r * z.2 → σ (θ z) ≤ 0)
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hw : ContinuousAt w 0) :
    ∃ κ₀ : ℝ, (w 0 = 0 → κ₀ ≤ 1) ∧ ∀ κ, κ₀ ≤ κ → 0 < κ →
      ∀ᶠ z in 𝓝 (0 : LineSpace), 0 < r * z.2 →
        differential (𝓡 4) 𝓘(ℝ, ℝ) σ (θ z)
          (mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) θ z (w z.1, κ * z.2)) < 0 := by
  have hrr : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
  set R : LineSpace →L[ℝ] LineSpace :=
    (ContinuousLinearMap.id ℝ _).prodMap (r • ContinuousLinearMap.id ℝ ℝ)
  have hR : ∀ z : LineSpace, R z = (z.1, r * z.2) := fun z => rfl
  set g : LineSpace → ℝ := fun z => -σ (θ (R z))
  obtain ⟨Ψ, hΨ, heq⟩ := hθ
  have hΨd : ∀ᶠ z in 𝓝 (0 : LineSpace), z ∈ Ψ.source ∧ θ z ∈ O :=
    (Ψ.open_source.eventually_mem hΨ).and
      ((IsLocalDiffeomorphAt.contMDiffAt ⟨Ψ, hΨ, heq⟩).continuousAt.eventually_mem
        (hO.mem_nhds h0O))
  have hσθ : ∀ z, z ∈ Ψ.source → θ z ∈ O → ContDiffAt ℝ ∞ (σ ∘ θ) z := fun z hz hzO =>
    contMDiffAt_iff_contDiffAt.1 ((hσ.contMDiffAt (hO.mem_nhds hzO)).comp z
      (IsLocalDiffeomorphAt.contMDiffAt ⟨Ψ, hz, heq⟩))
  have hg : ContDiffAt ℝ ∞ g 0 := by
    have h1 : ContDiffAt ℝ ∞ (σ ∘ θ) (R 0) := by rw [map_zero]; exact hσθ 0 hΨ h0O
    exact (h1.comp (0 : LineSpace) R.contDiff.contDiffAt).neg
  have hchain : ∀ z, z ∈ Ψ.source → θ z ∈ O → ∀ v, fderiv ℝ (σ ∘ θ) z v =
      differential (𝓡 4) 𝓘(ℝ, ℝ) σ (θ z) (mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) θ z v) :=
    fun z hz hzO v => by
    have := mfderiv_comp z ((hσ.contMDiffAt (hO.mem_nhds hzO)).mdifferentiableAt (by simp))
      (IsLocalDiffeomorphAt.mdifferentiableAt ⟨Ψ, hz, heq⟩ (by simp))
    rw [mfderiv_eq_fderiv] at this
    exact DFunLike.congr_fun this v
  have hgd : ∀ z, R z ∈ Ψ.source → θ (R z) ∈ O → ∀ v, fderiv ℝ g z v =
      -differential (𝓡 4) 𝓘(ℝ, ℝ) σ (θ (R z)) (mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) θ (R z) (R v)) :=
    fun z hz hzO v => by
      have h1 : HasFDerivAt g (-((fderiv ℝ (σ ∘ θ) (R z)).comp R)) z :=
        (((hσθ _ hz hzO).differentiableAt (by simp)).hasFDerivAt.comp z R.hasFDerivAt).neg
      rw [h1.fderiv, neg_apply, ContinuousLinearMap.comp_apply, hchain _ hz hzO]
  have hz0 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), g (v, 0) = 0 := by
    filter_upwards [hzero] with v hv
    simp [g, hR, hv]
  have hflat : ∀ a, fderiv ℝ g 0 (a, 0) = 0 := fun a => by
    have hd0 : HasFDerivAt g (fderiv ℝ g 0) ((0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) :=
      (hg.differentiableAt (by simp)).hasFDerivAt
    have hin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => (v, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod 0) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) _).prodMk (hasFDerivAt_const _ _)
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => g (v, 0))
        ((fderiv ℝ g 0).comp ((ContinuousLinearMap.id ℝ _).prod 0)) 0 :=
      HasFDerivAt.comp (f := fun v : EuclideanSpace ℝ (Fin 3) => (v, (0 : ℝ))) (g := g)
        (0 : EuclideanSpace ℝ (Fin 3)) hd0 hin
    exact DFunLike.congr_fun
      (h1.unique ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hz0)) a
  have hpos : 0 < fderiv ℝ g ((0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) (0, 1) := by
    refine lt_of_le_of_ne ?_ fun h0 => hreg (ContinuousLinearMap.ext fun v => ?_)
    · have hcur : HasDerivAt (fun t : ℝ => g ((0 : EuclideanSpace ℝ (Fin 3)), t))
          (fderiv ℝ g (0 : LineSpace) (0, 1)) 0 :=
        (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))).prodMk (hasDerivAt_id 0)) rfl
      refine ge_of_tendsto (hcur.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))) ?_
      have hline : Tendsto (fun t : ℝ => R ((0 : EuclideanSpace ℝ (Fin 3)), t)) (𝓝 0) (𝓝 0) :=
        (R.continuous.comp (continuous_const.prodMk continuous_id)).tendsto' 0 0 (by simp [hR])
      filter_upwards [nhdsWithin_le_nhds (hline.eventually hsign), eventually_mem_nhdsWithin]
        with t ht (ht0 : 0 < t)
      rw [slope_def_field, sub_zero, show g ((0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) = 0 from
        hz0.self_of_nhds, sub_zero]
      refine div_nonneg (neg_nonneg.2 (ht ?_)) ht0.le
      simpa [hR, ← mul_assoc, hrr] using ht0
    · obtain ⟨a, ha⟩ : ∃ a : LineSpace,
          mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) θ 0 a = v :=
        (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
          (⟨Ψ, hΨ, heq⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, LineSpace) (𝓡 4) ∞ θ 0)
            (by simp)).surjective v
      have hall : fderiv ℝ g 0 (R a) = 0 := by
        rw [show R a = (a.1, (0 : ℝ)) + (r * a.2) • ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) by
          simp [hR], map_add, map_smul, hflat,
          show fderiv ℝ g (0 : LineSpace) (0, 1) = 0 from h0.symm]
        simp
      rw [hgd 0 (by rw [map_zero]; exact hΨ) (by rw [map_zero]; exact h0O), map_zero, hR, hR,
        ← mul_assoc, hrr, one_mul, neg_eq_zero] at hall
      subst ha
      exact hall
  obtain ⟨κ₀, hκ1, hκ⟩ := exists_normal_rate (hg.of_le (by norm_cast)) hz0 hpos hw
  refine ⟨κ₀, hκ1, fun κ h1 h2 => ?_⟩
  have hRt : Tendsto R (𝓝 0) (𝓝 0) := R.continuous.tendsto' 0 0 (map_zero R)
  filter_upwards [hRt.eventually (hκ κ h1 h2), hΨd] with z hz ⟨hzs, hzO⟩ hside
  have hRR : R (R z) = z := by simp [hR, ← mul_assoc, hrr]
  have := hz (by simpa [hR] using hside)
  rw [hgd (R z) (by rw [hRR]; exact hzs) (by rw [hRR]; exact hzO), hRR, neg_pos] at this
  refine lt_of_eq_of_lt (congrArg (fun a => differential (𝓡 4) 𝓘(ℝ, ℝ) σ (θ z)
    (mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) θ z a)) ?_) this
  rw [hR, hR]
  simp only [mul_left_comm κ r]
  rw [← mul_assoc, hrr, one_mul]

end Side

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier}
  {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
  {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}
  {V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3)}
  {u : Fin 3 → X.carrier → ℝ}

/-- **The field of the face continued**: in coordinates along the face at a point, `w` being the
field in the chart, it is a smooth field which is that of the face on it, inside the side rises
the depths of the two pieces, and at a zero is the field of the chart with the normal rate one. -/
theorem IsFaceMap.exists_faceChartField (hJ : IsFaceMap T Φ piece c A U J)
    (h : IsDiagramTube T X Φ piece)
    (hdepth : ∀ d, ∃ f e, IsPieceData T Φ piece d f e ∧
      ∀ q ∈ interior (Trisection.model (T.k d)),
        u d (openedMap Φ f q) = -Model.height (T.k d) q)
    {y : (PieceSplitting.boundary (T.k 1)).carrier} (hy : y ∈ A)
    {χ : OpenPartialHomeomorph (PieceSplitting.boundary (T.k 1)).carrier
      (EuclideanSpace ℝ (Fin 3))}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (PieceSplitting.boundary (T.k 1)).carrier)
    (hyχ : y ∈ χ.source) (hχ0 : χ y = 0)
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun z =>
      (⟨z, V z⟩ : TangentBundle (𝓡 3) (PieceSplitting.boundary (T.k 1)).carrier)) :
    ∃ (θ : LineSpace → X.carrier) (W : Set X.carrier)
      (L : X.carrier → EuclideanSpace ℝ (Fin 4)),
      IsLocalDiffeomorphAt 𝓘(ℝ, LineSpace) (𝓡 4) ∞ θ 0 ∧ θ 0 = J y ∧
        (∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), θ (v, 0) = J (χ.symm v)) ∧
        (∀ᶠ z in 𝓝 (0 : LineSpace),
          θ z ∈ J '' A ↔ z.2 = 0 ∧ χ.symm z.1 ∈ A) ∧
        IsOpen W ∧ J y ∈ W ∧
        ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun z => (⟨z, L z⟩ : TangentBundle (𝓡 4) X.carrier)) W ∧
        (∀ y' ∈ A, J y' ∈ W → L (J y') = mfderiv (𝓡 3) (𝓡 4) J y' (V y')) ∧
        (y ∈ interior A → ∀ z ∈ W, ∀ d, d ≠ 0 → z ∈ interior (openedPart Φ piece d) →
          0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) z (L z)) ∧
        (V y = 0 → ∀ᶠ z in 𝓝 (0 : LineSpace),
          L (θ z) = mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) θ z
            (mfderiv (𝓡 3) (𝓡 3) χ (χ.symm z.1) (V (χ.symm z.1)), z.2)) := by
  obtain ⟨θ, hθ, hθ0, hθJ, hslice, hsides⟩ := hJ.exists_chart_center h hy hχ hyχ hχ0
  have hθ' : IsLocalDiffeomorphAt 𝓘(ℝ, LineSpace) (𝓡 4) ∞ θ 0 := hθ
  obtain ⟨Ψ, hΨ, heq⟩ := hθ
  set w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    mfderiv (𝓡 3) (𝓡 3) χ (χ.symm v) (V (χ.symm v))
  have hsy : χ.symm 0 = y := hχ0 ▸ χ.left_inv hyχ
  have h0t : (0 : EuclideanSpace ℝ (Fin 3)) ∈ χ.target := hχ0 ▸ χ.map_source hyχ
  have hw : ContDiffOn ℝ ∞ w χ.target := by
    have h1 := (contMDiffOn_of_mem_maximalAtlas hχ).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      χ.open_source.uniqueMDiffOn
    have h2 := (h1.comp hV.contMDiffOn fun z hz => hz).comp
      (contMDiffOn_symm_of_mem_maximalAtlas hχ) fun v hv => χ.map_target hv
    refine contMDiffOn_iff_contDiffOn.1 (((contMDiff_snd_tangentBundle_modelSpace
      (EuclideanSpace ℝ (Fin 3)) (𝓡 3) (n := ∞)).comp_contMDiffOn h2).congr fun v hv => ?_)
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      L (V (χ.symm v))) (mfderivWithin_of_isOpen χ.open_source (χ.map_target hv))).symm
  have hwc : ContinuousAt w 0 := hw.continuousOn.continuousAt (χ.open_target.mem_nhds h0t)
  have hw0 : V y = 0 → w 0 = 0 := fun hy0 => by
    show mfderiv (𝓡 3) (𝓡 3) χ (χ.symm 0) (V (χ.symm 0)) = 0
    rw [hsy, hy0]
    exact map_zero _
  -- the normal rates
  have hrates : ∀ d : Fin 3, ∃ κ₀ : ℝ, (V y = 0 → κ₀ ≤ 1) ∧ (y ∈ interior A → d ≠ 0 →
      ∀ κ, κ₀ ≤ κ → 0 < κ → ∀ᶠ z in 𝓝 (0 : LineSpace), θ z ∈ interior (openedPart Φ piece d) →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) (θ z)
          (mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) θ z (w z.1, κ * z.2))) := by
    intro d
    by_cases hcase : y ∈ interior A ∧ d ≠ 0
    swap
    · exact ⟨1, fun _ => le_rfl, fun hi hd0 => absurd ⟨hi, hd0⟩ hcase⟩
    obtain ⟨hi, hd0⟩ := hcase
    have hy12 : J y ∈ openedPart Φ piece 1 ∩ openedPart Φ piece 2 :=
      hJ.image_eq ▸ mem_image_of_mem J hy
    have hy0 : J y ∉ openedPart Φ piece 0 := hθ0 ▸ (hsides hi).self_of_nhds.2.2
    have hyd : J y ∈ openedPart Φ piece d := by
      fin_cases d
      exacts [absurd rfl hd0, hy12.1, hy12.2]
    have hyS : J y ∉ Φ '' (univ ×ˢ {0}) := fun h' =>
      hy0 (h.iInter_openedPart.ge h').1.1
    obtain ⟨f, e, hd, hval⟩ := hdepth d
    obtain ⟨O, σ, hO, hxO, hσ, hmem, hint, hne, heqσ⟩ :=
      hd.exists_depth_extension h hval hyd (Or.inr hyS)
    set r : ℝ := if d = 1 then -1 else 1 with hr
    have hr' : r = 1 ∨ r = -1 := by rw [hr]; split_ifs <;> simp
    have hrd : ∀ᶠ z in 𝓝 (0 : LineSpace), (0 < r * z.2 → θ z ∈ openedPart Φ piece d) ∧
        (θ z ∈ interior (openedPart Φ piece d) → 0 < r * z.2) := by
      filter_upwards [hsides hi] with z ⟨h1, h2, _⟩
      fin_cases d
      · exact absurd rfl hd0
      · refine ⟨fun hz => h1.2 (by simp [hr] at hz; linarith), fun hz => ?_⟩
        have := fun hz2 => disjoint_left.1
          (h.disjoint_interior_openedPart (show (1 : Fin 3) ≠ 2 by decide)) hz (h2.2 hz2)
        simp [hr] at this ⊢
        linarith
      · refine ⟨fun hz => h2.2 (by simp [hr] at hz; linarith), fun hz => ?_⟩
        have := fun hz2 => disjoint_left.1
          (h.disjoint_interior_openedPart (show (2 : Fin 3) ≠ 1 by decide)) hz (h1.2 hz2)
        simp [hr] at this ⊢
        linarith
    have htO : ∀ᶠ z in 𝓝 (0 : LineSpace), θ z ∈ O :=
      hθ'.contMDiffAt.continuousAt.eventually_mem (hθ0 ▸ hO.mem_nhds hxO)
    have hzero : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), σ (θ (v, 0)) = 0 := by
      filter_upwards [((continuous_id.prodMk continuous_const).tendsto'
        (0 : EuclideanSpace ℝ (Fin 3)) (0 : LineSpace) rfl).eventually ((hsides hi).and htO)]
        with v ⟨⟨h1, h2, _⟩, hvO⟩
      have hin : θ (v, 0) ∈ openedPart Φ piece d := by
        fin_cases d
        exacts [absurd rfl hd0, h1.2 le_rfl, h2.2 le_rfl]
      refine le_antisymm ((hmem _ hvO).1 hin) (not_lt.1 fun hneg => ?_)
      have hii := (hint _ hvO).2 hneg
      fin_cases d
      · exact absurd rfl hd0
      · exact disjoint_left.1 (h.disjoint_interior_openedPart (show (1 : Fin 3) ≠ 2 by decide))
          hii (h2.2 le_rfl)
      · exact disjoint_left.1 (h.disjoint_interior_openedPart (show (2 : Fin 3) ≠ 1 by decide))
          hii (h1.2 le_rfl)
    have hσ0 : σ (θ 0) = 0 := hzero.self_of_nhds
    obtain ⟨κ₀, hκ1, hκ⟩ := exists_side_rate hθ' hO (hθ0.symm ▸ hxO) hσ
      (hne _ (hθ0.symm ▸ hxO) hσ0) hr' hzero
      ((hrd.and htO).mono fun z hz hz2 => (hmem _ hz.2).1 (hz.1.1 hz2)) hwc
    refine ⟨κ₀, fun hy0 => hκ1 (hw0 hy0), fun _ _ κ h1 h2 => ?_⟩
    filter_upwards [hκ κ h1 h2, hrd, htO] with z hz hzd hzO hzi
    have hud : differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) (θ z) =
        -differential (𝓡 4) 𝓘(ℝ, ℝ) σ (θ z) := by
      have hE : u d =ᶠ[𝓝 (θ z)] fun a => -σ a :=
        (heqσ _ hzO hzi).mono fun a ha => by simp [ha]
      exact hE.mfderiv_eq.trans mfderiv_neg
    rw [hud]
    exact neg_pos.2 (hz (hzd.2 hzi))
  choose κ₀ hκ1 hκ using hrates
  set κ : ℝ := max (max (κ₀ 1) (κ₀ 2)) 1
  have hκz : V y = 0 → κ = 1 := fun hy0 => max_eq_right (max_le (hκ1 1 hy0) (hκ1 2 hy0))
  -- shrink to where everything holds
  set P : LineSpace → Prop := fun z => z ∈ Ψ.source ∧ z.1 ∈ χ.target ∧
    θ (z.1, 0) = J (χ.symm z.1) ∧ (θ z ∈ J '' A ↔ z.2 = 0 ∧ χ.symm z.1 ∈ A) ∧
    (y ∈ interior A → ∀ d : Fin 3, d ≠ 0 → θ z ∈ interior (openedPart Φ piece d) →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) (θ z)
        (mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) θ z (w z.1, κ * z.2)))
  have hP : ∀ᶠ z in 𝓝 (0 : LineSpace), P z ∧ ∀ᶠ v in 𝓝 z.1, θ (v, 0) = J (χ.symm v) := by
    have hfst : Tendsto (Prod.fst : LineSpace → EuclideanSpace ℝ (Fin 3)) (𝓝 0) (𝓝 0) :=
      continuous_fst.tendsto' 0 0 rfl
    refine (((Ψ.open_source.eventually_mem hΨ).and
      ((hfst.eventually (χ.open_target.eventually_mem h0t)).and
        ((hfst.eventually hθJ).and (hslice.and ?_))))).and (hfst.eventually hθJ.eventually_nhds)
    by_cases hi : y ∈ interior A
    · refine (eventually_all.2 fun d => ?_).mono fun z hz _ => hz
      rcases eq_or_ne d 0 with hd0 | hd0
      · exact Eventually.of_forall fun z h' => absurd hd0 h'
      · refine (hκ d hi hd0 κ ?_ (zero_lt_one.trans_le (le_max_right _ _))).mono fun z hz _ => hz
        fin_cases d
        exacts [absurd rfl hd0, (le_max_left _ _).trans (le_max_left _ _),
          (le_max_right _ _).trans (le_max_left _ _)]
    · exact Eventually.of_forall fun z h' => absurd h' hi
  obtain ⟨Q, hQ, hQo, h0Q⟩ := _root_.eventually_nhds_iff.1 hP
  set L : X.carrier → EuclideanSpace ℝ (Fin 4) := fun a =>
    mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) Ψ (Ψ.symm a) (w (Ψ.symm a).1, κ * (Ψ.symm a).2)
  set W : Set X.carrier := Ψ.toPartialEquiv '' Q
  have hQs : Q ⊆ Ψ.source := fun z hz => (hQ z hz).1.1
  have hWo : IsOpen W := Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hQo hQs
  have hW : ∀ a ∈ W, ∃ z ∈ Q, θ z = a ∧ Ψ.symm a = z := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, heq (hQs hz), Ψ.left_inv (hQs hz)⟩
  have hdθ : ∀ z ∈ Q, mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) Ψ z = mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) θ z :=
    fun z hz => (Filter.eventuallyEq_of_mem (Ψ.open_source.mem_nhds (hQs hz))
      fun b hb => (heq hb).symm).mfderiv_eq
  have hL : ∀ z ∈ Q, L (θ z) = mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) θ z (w z.1, κ * z.2) := fun z hz => by
    have : Ψ.symm (θ z) = z := by rw [heq (hQs hz)]; exact Ψ.left_inv (hQs hz)
    show mfderiv 𝓘(ℝ, LineSpace) (𝓡 4) Ψ (Ψ.symm (θ z))
      (w (Ψ.symm (θ z)).1, κ * (Ψ.symm (θ z)).2) = _
    rw [this, hdθ z hz]
    rfl
  refine ⟨θ, W, L, hθ', hθ0, hθJ, hslice, hWo, ⟨0, h0Q, (heq hΨ).symm.trans hθ0⟩, ?_, ?_, ?_, ?_⟩
  · exact contMDiffOn_pushforward Ψ hQo hQs (w := fun z => (w z.1, κ * z.2))
      ((hw.comp contDiff_fst.contDiffOn fun z hz => (hQ z hz).1.2.1).prodMk
        (contDiff_const.mul contDiff_snd).contDiffOn)
  · intro y' hy' hy'W
    obtain ⟨z, hz, hzy, -⟩ := hW _ hy'W
    obtain ⟨⟨-, hzt, hzJ, hzA, -⟩, hev⟩ := hQ z hz
    obtain ⟨h20, hzA'⟩ := hzA.1 ⟨y', hy', hzy.symm⟩
    have hzz : z = (z.1, 0) := Prod.ext rfl h20
    rw [hzz, hzJ] at hzy
    obtain rfl : χ.symm z.1 = y' := hJ.injOn (hJ.subset hzA') (hJ.subset hy') hzy
    rw [← hzJ, ← hzz, hL z hz, h20, mul_zero]
    have hf : MDifferentiableAt 𝓘(ℝ, LineSpace) (𝓡 4) θ (z.1, 0) := by
      rw [← hzz]
      exact IsLocalDiffeomorphAt.mdifferentiableAt ⟨Ψ, hQs hz, heq⟩ (by simp)
    have hin : HasMFDerivAt (𝓡 3) 𝓘(ℝ, LineSpace) (fun v => (v, (0 : ℝ))) z.1
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod 0) :=
      ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const (0 : ℝ) z.1)).hasMFDerivAt
    have hJd : MDifferentiableAt (𝓡 3) (𝓡 4) J (χ.symm z.1) :=
      (hJ.contMDiffOn.contMDiffAt (hJ.isOpen.mem_nhds (hJ.subset hy'))).mdifferentiableAt (by simp)
    have hχd : χ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hχ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hχ).mdifferentiableOn (by simp)⟩
    have h1 := hasMFDerivAt_unique ((hf.hasMFDerivAt.comp z.1 hin).congr_of_eventuallyEq
      (hev.mono fun v hv => hv.symm))
        (hJd.hasMFDerivAt.comp z.1 (hχd.mdifferentiableAt_symm hzt).hasMFDerivAt)
    rw [← hzz] at h1
    refine (DFunLike.congr_fun h1 (w z.1)).trans
      (congrArg (mfderiv (𝓡 3) (𝓡 4) J (χ.symm z.1)) ?_)
    refine Eq.trans ?_
      (DFunLike.congr_fun (hχd.symm_comp_deriv (χ.map_target hzt)) (V (χ.symm z.1)))
    rw [χ.right_inv hzt]
    rfl
  · intro hi a ha d hd0 hda
    obtain ⟨z, hz, rfl, -⟩ := hW a ha
    rw [hL z hz]
    exact (hQ z hz).1.2.2.2.2 hi d hd0 hda
  · intro hy0
    filter_upwards [hQo.mem_nhds h0Q] with z hz
    rw [hL z hz, hκz hy0, one_mul]

end HandleCalculus

end
