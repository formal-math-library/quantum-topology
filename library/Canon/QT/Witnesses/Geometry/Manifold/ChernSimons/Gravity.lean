import Canon.Geometry.Manifold.ChernSimons.Gravity
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.ChernSimons.Gravity

variable {A B G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The chart `A × B → G` given by a linear equivalence. -/
def linChart (L : (A × B) ≃L[ℝ] G) : OpenPartialHomeomorph (ModelProd A B) G :=
  (L.toHomeomorph : ModelProd A B ≃ₜ G).toOpenPartialHomeomorph

/-- A manifold modelled on `A × B`, re-charted on `G` through `L`. -/
def Recharted (_L : (A × B) ≃L[ℝ] G) (N : Type*) : Type _ := N

variable (L : (A × B) ≃L[ℝ] G) {N : Type*} [TopologicalSpace N] [ChartedSpace (ModelProd A B) N]

instance : TopologicalSpace (Recharted L N) := ‹TopologicalSpace N›

/-- The one-chart structure on `A × B` over `G`. -/
abbrev linCharted : ChartedSpace G (ModelProd A B) :=
  (linChart L).singletonChartedSpace (by simp [linChart])

instance : ChartedSpace G (Recharted L N) :=
  letI := linCharted L
  ChartedSpace.comp G (ModelProd A B) N

/-- The identity, from the re-charted manifold to the original one. -/
def toBase : Recharted L N → N := id

/-- The identity, from the original manifold to the re-charted one. -/
def ofBase : N → Recharted L N := id

theorem chartAt_recharted (x : Recharted L N) :
    chartAt G x = chartAt (ModelProd A B) (toBase L x) ≫ₕ linChart L := rfl

omit [TopologicalSpace N] [ChartedSpace (ModelProd A B) N] in
theorem toBase_ofBase (x : N) : toBase L (ofBase L x) = x := rfl

omit [ChartedSpace (ModelProd A B) N] in
theorem continuous_toBase : Continuous (toBase L (N := N)) := continuous_id

variable [IsManifold (𝓘(ℝ, A).prod 𝓘(ℝ, B)) ∞ N]

instance : IsManifold 𝓘(ℝ, G) ∞ (Recharted L N) := by
  apply isManifold_of_contDiffOn
  let := linCharted L
  rintro _ _ ⟨f, hf, l, hl, rfl⟩ ⟨f', hf', l', hl', rfl⟩
  rw [(linChart L).singletonChartedSpace_mem_atlas_eq _ l hl,
    (linChart L).singletonChartedSpace_mem_atlas_eq _ l' hl']
  have hc := (contDiffGroupoid ∞ (𝓘(ℝ, A).prod 𝓘(ℝ, B))).compatible hf hf'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
  have key := L.contDiff.comp_contDiffOn
    (hc.1.comp L.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  refine (key.mono ?_).congr ?_
  · intro x hx
    simp only [mfld_simps]
    exact ⟨⟨hx.1.1.2, hx.1.2.1⟩, by simp⟩
  · intro x hx
    rfl

theorem contMDiff_toBase : ContMDiff 𝓘(ℝ, G) (𝓘(ℝ, A).prod 𝓘(ℝ, B)) ∞ (toBase L (N := N)) := by
  rw [contMDiff_iff]
  refine ⟨continuous_id, fun x y ↦ ?_⟩
  have H := (contDiffOn_ext_coord_change (n := ∞) (I := 𝓘(ℝ, A).prod 𝓘(ℝ, B)) y
    (toBase L x)).comp
    L.symm.contDiff.contDiffOn (mapsTo_preimage _ _)
  refine (H.mono ?_).congr ?_
  · intro v hv
    simp [mfld_simps, chartAt_recharted, linChart] at hv ⊢
    exact ⟨hv.1.2.2, hv.2⟩
  · intro v hv
    rfl

theorem contMDiff_ofBase : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, B)) 𝓘(ℝ, G) ∞ (ofBase L (N := N)) := by
  rw [contMDiff_iff]
  refine ⟨continuous_id, fun x y ↦ ?_⟩
  have H := L.contDiff.comp_contDiffOn
    (contDiffOn_ext_coord_change (n := ∞) (I := 𝓘(ℝ, A).prod 𝓘(ℝ, B)) (toBase L y) x)
  refine (H.mono ?_).congr ?_
  · intro v hv
    simp [mfld_simps, chartAt_recharted, linChart] at hv ⊢
    exact ⟨hv.1, hv.2.1.1⟩
  · intro v hv
    rfl

section Torus

attribute [local instance] finrank_real_complex_fact'

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- `ℝ¹ × ℝ¹ ≃ ℝ²`. -/
def equiv2 : (E1 × E1) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := !₂[p.1 0, p.2 0]
      invFun v := (!₂[v 0], !₂[v 1])
      map_add' p q := by ext i; fin_cases i <;> simp
      map_smul' c p := by ext i; fin_cases i <;> simp
      left_inv p := by ext i <;> fin_cases i <;> simp
      right_inv v := by ext i; fin_cases i <;> simp }

/-- `ℝ¹ × ℂ ≃ ℝ³`. -/
def equiv3 : (E1 × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := !₂[p.1 0, p.2.re, p.2.im]
      invFun v := (!₂[v 0], ⟨v 1, v 2⟩)
      map_add' p q := by ext i; fin_cases i <;> simp
      map_smul' c p := by ext i; fin_cases i <;> simp
      left_inv p := by
        refine Prod.ext ?_ (Complex.ext ?_ ?_)
        · ext i; fin_cases i; simp
        · simp
        · simp
      right_inv v := by ext i; fin_cases i <;> simp }

/-- The torus `T² = S¹ × S¹`, charted on `ℝ²`. -/
abbrev Torus := Recharted equiv2 (Circle × Circle)

/-- The open solid torus `S¹ × ℝ²` (here `S¹ × ℂ`), charted on `ℝ³`: the interior of the
exterior `S³ \ N(K)` of the unknot `K`, a solid torus with boundary `T²`. -/
abbrev SolidTorus := Recharted equiv3 (Circle × ℂ)

/-- The punctured plane `ℂ \ {0}`. -/
def punctured : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- `w ↦ w / |w|` on the punctured plane. -/
def normalizeU (w : punctured) : Circle :=
  (⟨(‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ), by
    have : (w : ℂ) ≠ 0 := w.2
    simp [inv_mul_cancel₀ (norm_ne_zero_iff.2 this)]⟩ : Metric.sphere (0 : ℂ) 1)

theorem contDiffAt_normalize {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ ↦ (‖w‖⁻¹ : ℝ) • w) w :=
  ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw)).smul contDiffAt_id

theorem contMDiff_normalizeU : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ normalizeU := by
  have h : ContDiffOn ℝ ∞ (fun w : ℂ ↦ (‖w‖⁻¹ : ℝ) • w) (punctured : Set ℂ) :=
    fun w hw ↦ (contDiffAt_normalize hw).contDiffWithinAt
  exact ContMDiff.codRestrict_sphere (h.contMDiffOn.comp_contMDiff contMDiff_subtype_val
    fun w ↦ w.2) _

open Classical in
/-- `w ↦ w / |w|`, junk value `1` at `0`. -/
def normalize (w : ℂ) : Circle := if h : w ∈ punctured then normalizeU ⟨w, h⟩ else 1

theorem contMDiffAt_normalize {w : ℂ} (hw : w ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ normalize w := by
  refine (contMDiffAt_subtype_iff (U := punctured) (x := ⟨w, hw⟩)).1 ?_
  have : (fun x : punctured ↦ normalize x) = normalizeU := funext fun x ↦ dif_pos x.2
  rw [this]
  exact contMDiff_normalizeU.contMDiffAt

theorem coe_normalize {w : ℂ} (hw : w ≠ 0) : (normalize w : ℂ) = (‖w‖⁻¹ : ℝ) • w := by
  rw [normalize, dif_pos (show w ∈ punctured from hw)]
  rfl

/-- The collar `(x, ε) ↦ (x₁, ε⁻¹ x₂)` of the end of `S¹ × ℂ`: the boundary torus `|w| = ∞`. -/
def collar (p : Torus × ℝ) : SolidTorus :=
  ofBase equiv3 ((toBase equiv2 p.1).1, (p.2⁻¹ : ℝ) • ((toBase equiv2 p.1).2 : ℂ))

/-- A left inverse of the collar away from the core `w = 0`. -/
def retract (q : SolidTorus) : Torus × ℝ :=
  (ofBase equiv2 ((toBase equiv3 q).1, normalize (toBase equiv3 q).2), ‖(toBase equiv3 q).2‖⁻¹)

theorem norm_collar (p : Torus × ℝ) (hp : 0 < p.2) :
    ‖(toBase equiv3 (collar p)).2‖ = p.2⁻¹ := by
  rw [collar, toBase_ofBase, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hp)]

theorem retract_collar (p : Torus × ℝ) (hp : 0 < p.2) : retract (collar p) = p := by
  have hn := norm_collar p hp
  have h0 : (toBase equiv3 (collar p)).2 ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]; exact (inv_pos.2 hp).ne'
  refine Prod.ext ?_ ?_
  · show ofBase equiv2 ((toBase equiv3 (collar p)).1, normalize (toBase equiv3 (collar p)).2) = p.1
    have : normalize (toBase equiv3 (collar p)).2 = (toBase equiv2 p.1).2 := by
      apply Circle.ext
      rw [coe_normalize h0, hn, inv_inv]
      show p.2 • ((p.2⁻¹ : ℝ) • ((toBase equiv2 p.1).2 : ℂ)) = _
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    rw [this]
    rfl
  · show ‖(toBase equiv3 (collar p)).2‖⁻¹ = p.2
    rw [hn, inv_inv]

theorem collar_retract (q : SolidTorus) (hq : (toBase equiv3 q).2 ≠ 0) :
    collar (retract q) = q := by
  show ofBase equiv3 ((toBase equiv3 q).1, (‖(toBase equiv3 q).2‖⁻¹⁻¹ : ℝ) •
    (normalize (toBase equiv3 q).2 : ℂ)) = q
  rw [coe_normalize hq, inv_inv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]
  rfl

theorem collar_image (s : Set ℝ) (hs : s ⊆ Ioi 0) :
    collar '' (univ ×ˢ s) = {q | (toBase equiv3 q).2 ≠ 0 ∧ ‖(toBase equiv3 q).2‖⁻¹ ∈ s} := by
  ext q
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    have hn := norm_collar p (hs hp)
    refine ⟨?_, ?_⟩
    · rw [← norm_ne_zero_iff, hn]; exact (inv_pos.2 (hs hp)).ne'
    · rw [hn, inv_inv]; exact hp
  · rintro ⟨h0, hs'⟩
    exact ⟨retract q, ⟨trivial, hs'⟩, collar_retract q h0⟩

theorem contMDiffOn_collar :
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar (univ ×ˢ Ioo 0 1) := by
  have hb : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
      (fun p : Torus × ℝ ↦ toBase equiv2 p.1) := (contMDiff_toBase equiv2).comp contMDiff_fst
  have hinv : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : Torus × ℝ ↦ p.2⁻¹)
      (univ ×ˢ Ioo 0 1) :=
    (contDiffOn_inv ℝ).contMDiffOn.comp contMDiff_snd.contMDiffOn
      fun p hp ↦ (hp.2.1 : (0 : ℝ) < p.2).ne'
  have hcoe : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Torus × ℝ ↦ ((toBase equiv2 p.1).2 : ℂ)) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp hb)
  exact (contMDiff_ofBase equiv3).comp_contMDiffOn
    ((contMDiff_fst.comp hb).contMDiffOn.prodMk (hinv.smul hcoe.contMDiffOn))

theorem contMDiffAt_retract (q : SolidTorus) (hq : (toBase equiv3 q).2 ≠ 0) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ retract q := by
  have h : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : Circle × ℂ ↦ (ofBase equiv2 (x.1, normalize x.2), ‖x.2‖⁻¹)) (toBase equiv3 q) :=
    ((contMDiff_ofBase equiv2).contMDiffAt.comp _
      (contMDiffAt_fst.prodMk ((contMDiffAt_normalize hq).comp _ contMDiffAt_snd))).prodMk
      (((contDiffAt_norm ℝ hq).inv (norm_ne_zero_iff.2 hq)).contMDiffAt.comp _ contMDiffAt_snd)
  exact h.comp q (contMDiff_toBase equiv3).contMDiffAt

theorem collar_image_Ioc :
    collar '' (univ ×ˢ Ioc 0 (1 / 2)) = toBase equiv3 ⁻¹' {x | 2 ≤ ‖x.2‖} := by
  rw [collar_image _ fun _ h ↦ h.1]
  ext q
  simp only [mem_ofPred_eq, mem_preimage, mem_Ioc, inv_pos, norm_pos_iff]
  constructor
  · rintro ⟨h0, -, h⟩
    rwa [inv_le_comm₀ (norm_pos_iff.2 h0) (by norm_num), one_div, inv_inv] at h
  · intro h
    have h0 : (toBase equiv3 q).2 ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨h0, h0, ?_⟩
    rwa [inv_le_comm₀ (norm_pos_iff.2 h0) (by norm_num), one_div, inv_inv]

theorem collar_image_Ioo :
    collar '' (univ ×ˢ Ioo 0 (1 / 2)) = toBase equiv3 ⁻¹' {x | 2 < ‖x.2‖} := by
  rw [collar_image _ fun _ h ↦ h.1]
  ext q
  simp only [mem_ofPred_eq, mem_preimage, mem_Ioo, inv_pos, norm_pos_iff]
  constructor
  · rintro ⟨h0, -, h⟩
    rwa [inv_lt_comm₀ (norm_pos_iff.2 h0) (by norm_num), one_div, inv_inv] at h
  · intro h
    have h0 : (toBase equiv3 q).2 ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨h0, h0, ?_⟩
    rwa [inv_lt_comm₀ (norm_pos_iff.2 h0) (by norm_num), one_div, inv_inv]

end Torus

open Topology in
/-- The exterior `S³ \ N(K)` of the unknot `K` fills the torus `Σ = T²`: its interior `S¹ × ℂ`
(an open solid torus, charted on `ℝ³`) with the collar `((u, v), ε) ↦ (u, ε⁻¹ v)` of its end
`|w| → ∞`, which is the boundary torus `∂(S³ \ N(K)) = T²`. -/
def unknotFill : ChernSimons.Filling Torus SolidTorus where
  collar := collar
  contMDiffOn := contMDiffOn_collar
  injOn p hp q hq h := by rw [← retract_collar p hp.2.1, h, retract_collar q hq.2.1]
  mfderiv_injective p hp := by
    have hε : 0 < p.2 := hp.2.1
    have hc : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar p :=
      contMDiffOn_collar.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)
    have h0 : (toBase equiv3 (collar p)).2 ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_collar p hε]; exact (inv_pos.2 hε).ne'
    have hr := contMDiffAt_retract _ h0
    have heq : retract ∘ collar =ᶠ[𝓝 p] id := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
        (show p ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨trivial, hε⟩)] with x hx using retract_collar x hx.2
    have hd := mfderiv_comp p (hr.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
    rw [heq.mfderiv_eq, mfderiv_id] at hd
    refine Function.LeftInverse.injective
      (g := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) retract (collar p)) fun v ↦ ?_
    exact (congrArg (fun f ↦ f v) hd).symm
  isClosed_image := by
    rw [collar_image_Ioc]
    exact (isClosed_le continuous_const (continuous_norm.comp continuous_snd)).preimage
      (continuous_toBase _)
  isCompact_compl := by
    rw [collar_image_Ioo]
    have hK : IsCompact ((univ : Set Circle) ×ˢ Metric.closedBall (0 : ℂ) 2) :=
      isCompact_univ.prod (isCompact_closedBall 0 2)
    have : (toBase equiv3 ⁻¹' {x | 2 < ‖x.2‖})ᶜ =
        ofBase equiv3 '' ((univ : Set Circle) ×ˢ Metric.closedBall (0 : ℂ) 2) := by
      ext q
      simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, not_lt, mem_image, mem_prod,
        mem_univ, Metric.mem_closedBall, dist_zero_right, true_and]
      exact ⟨fun h ↦ ⟨toBase equiv3 q, h, rfl⟩, fun ⟨x, hx, hq⟩ ↦ hq ▸ hx⟩
    rw [this]
    exact hK.image continuous_id

end QT.Witnesses.Geometry.Manifold.ChernSimons.Gravity
