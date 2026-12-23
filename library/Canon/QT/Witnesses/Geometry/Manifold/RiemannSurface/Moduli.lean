import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Geometry.Manifold.RiemannSurface.Moduli.Sanity
import Mathlib.Topology.Compactification.OnePoint.Basic


open Set Topology Filter TopologicalSpace OnePoint
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.RiemannSurface.Moduli


def sphereInv (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ((0 : ℂ) : OnePoint ℂ) fun z =>
    if z = 0 then (∞ : OnePoint ℂ) else ((z⁻¹ : ℂ) : OnePoint ℂ)

@[simp] theorem sphereInv_infty : sphereInv (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := rfl

theorem sphereInv_coe (z : ℂ) :
    sphereInv z = if z = 0 then (∞ : OnePoint ℂ) else ((z⁻¹ : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem sphereInv_zero : sphereInv ((0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  simp [sphereInv_coe]

theorem sphereInv_coe_of_ne {z : ℂ} (hz : z ≠ 0) :
    sphereInv z = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [sphereInv_coe, hz]

theorem sphereInv_sphereInv (x : OnePoint ℂ) : sphereInv (sphereInv x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [sphereInv_coe_of_ne hz, sphereInv_coe_of_ne (inv_ne_zero hz), inv_inv]

theorem continuous_sphereInv : Continuous sphereInv := by
  rw [OnePoint.continuous_iff]
  have hcc : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [Filter.coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  refine ⟨?_, ?_⟩
  · rw [sphereInv_infty, hcc]
    have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
      rw [← hcc, Filter.coclosedCompact_eq_cocompact]
      exact (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    refine Tendsto.congr' (f₁ := fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) ?_ ?_
    · filter_upwards [hev] with z hz
      exact (sphereInv_coe_of_ne hz).symm
    · exact (continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      simp only [sphereInv_zero]
      refine Tendsto.congr' (f₁ := fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact (sphereInv_coe_of_ne hw).symm
      · refine tendsto_coe_infty.comp ?_
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
    · refine ContinuousAt.congr (f := fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) ?_ ?_
      · exact continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      · filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        exact (sphereInv_coe_of_ne hw).symm

def sphereInvHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := sphereInv
  invFun := sphereInv
  left_inv := sphereInv_sphereInv
  right_inv := sphereInv_sphereInv
  continuous_toFun := continuous_sphereInv
  continuous_invFun := continuous_sphereInv


def chartZero : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm

def chartInfty : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  sphereInvHomeomorph.toOpenPartialHomeomorph ≫ₕ chartZero

@[simp] theorem chartZero_symm_apply (w : ℂ) : chartZero.symm w = (w : OnePoint ℂ) := rfl

@[simp] theorem chartZero_coe (z : ℂ) : chartZero (z : OnePoint ℂ) = z :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv _

theorem chartZero_source : chartZero.source = range ((↑) : ℂ → OnePoint ℂ) := by
  rw [chartZero, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem chartZero_target : chartZero.target = univ := by
  rw [chartZero, OpenPartialHomeomorph.symm_target, IsOpenEmbedding.toOpenPartialHomeomorph_source]

theorem chartInfty_apply (x : OnePoint ℂ) : chartInfty x = chartZero (sphereInv x) := rfl

theorem chartInfty_symm_apply (w : ℂ) : chartInfty.symm w = sphereInv (w : OnePoint ℂ) := rfl

theorem chartInfty_source : chartInfty.source = sphereInv ⁻¹' range ((↑) : ℂ → OnePoint ℂ) := by
  simp [chartInfty, chartZero_source, sphereInvHomeomorph]

theorem chartInfty_target : chartInfty.target = univ := by
  simp [chartInfty, chartZero_target]

theorem chartZero_sphereInv {w : ℂ} (hw : sphereInv (w : OnePoint ℂ) ∈ range ((↑) : ℂ → _)) :
    w ≠ 0 ∧ chartZero (sphereInv (w : OnePoint ℂ)) = w⁻¹ := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := hw
    simp at hz
  exact ⟨hw0, by rw [sphereInv_coe_of_ne hw0, chartZero_coe]⟩

instance : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {chartZero, chartInfty}
  chartAt x := x.elim chartInfty fun _ => chartZero
  mem_chart_source x := by
    induction x using OnePoint.rec with
    | infty => simp [chartInfty_source]
    | coe z => simp [chartZero_source]
  chart_mem_atlas x := by
    induction x using OnePoint.rec with
    | infty => simp
    | coe z => simp

theorem contDiffOn_transition (e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (he' : e' ∈ atlas ℂ (OnePoint ℂ)) :
    ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  have hid : ∀ w : ℂ, chartZero (sphereInv (sphereInv (w : OnePoint ℂ))) = w := fun w => by
    rw [sphereInv_sphereInv, chartZero_coe]
  have hinv : ContDiffOn ℂ ω (fun w : ℂ => chartZero (sphereInv (w : OnePoint ℂ)))
      {w | sphereInv (w : OnePoint ℂ) ∈ range ((↑) : ℂ → _)} :=
    (contDiffOn_inv ℂ).congr_mono (fun w hw => (chartZero_sphereInv hw).2)
      (fun w hw => (chartZero_sphereInv hw).1)
  simp only [atlas] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id.congr fun w _ => by simp
  · refine hinv.mono fun w hw => ?_
    simpa [chartInfty_source] using hw.2
  · refine hinv.congr_mono (fun w _ => ?_) fun w hw => ?_
    · simp [chartInfty_symm_apply]
    · simpa [chartInfty_symm_apply, chartZero_source] using hw.2
  · exact contDiffOn_id.congr fun w _ => by simp [chartInfty_apply, chartInfty_symm_apply, hid]

instance : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) :=
  isManifold_of_contDiffOn 𝓘(ℂ) ω (OnePoint ℂ) fun e e' he he' => by
    simpa using contDiffOn_transition e e' he he'

instance : _root_.RiemannSurface (OnePoint ℂ) where


def discToSphere (z : ℂ) : OnePoint ℂ :=
  if ‖z‖ < 1 then ((OpenPartialHomeomorph.univUnitBall.symm z : ℂ) : OnePoint ℂ)
  else (∞ : OnePoint ℂ)

theorem univUnitBall_target :
    (OpenPartialHomeomorph.univUnitBall (E := ℂ)).target = Metric.ball 0 1 := rfl

theorem continuous_discToSphere : Continuous discToSphere := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy ‖z‖ 1 with hz | hz | hz
  · have hz' : z ∈ (OpenPartialHomeomorph.univUnitBall (E := ℂ)).target := by
      rw [univUnitBall_target, mem_ball_zero_iff]; exact hz
    refine ContinuousAt.congr (f := fun w => ((OpenPartialHomeomorph.univUnitBall.symm w : ℂ) :
      OnePoint ℂ)) (continuous_coe.continuousAt.comp
        (OpenPartialHomeomorph.univUnitBall.continuousAt_symm hz')) ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    simp [discToSphere, show ‖w‖ < 1 from hw]
  · show Tendsto discToSphere (𝓝 z) (𝓝 (discToSphere z))
    rw [show discToSphere z = (∞ : OnePoint ℂ) by simp [discToSphere, hz],
      OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    have hT : IsCompact (OpenPartialHomeomorph.univUnitBall '' s) :=
      hs.image_of_continuousOn (OpenPartialHomeomorph.univUnitBall.continuousOn.mono
        (subset_univ _))
    have hzT : z ∉ OpenPartialHomeomorph.univUnitBall '' s := by
      rintro ⟨w, -, rfl⟩
      have := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w)
      rw [univUnitBall_target, mem_ball_zero_iff] at this
      exact absurd hz this.ne
    filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hzT] with w hw
    by_cases hw1 : ‖w‖ < 1
    · left
      refine ⟨OpenPartialHomeomorph.univUnitBall.symm w, fun hws => hw ⟨_, hws, ?_⟩, ?_⟩
      · exact OpenPartialHomeomorph.univUnitBall.right_inv (by
          rw [univUnitBall_target, mem_ball_zero_iff]; exact hw1)
      · simp [discToSphere, hw1]
    · right
      simp [discToSphere, hw1]
  · refine (continuousAt_const : ContinuousAt (fun _ : ℂ => (∞ : OnePoint ℂ)) z).congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    simp [discToSphere, not_lt.2 hw.le]

def surfaceZeroToSphere : Canon.Skein.ClosedSurface 0 → OnePoint ℂ :=
  Quotient.lift (fun x : Canon.Skein.Disc => discToSphere x) fun a b (h : _ = _) => by
    simp only [Canon.Skein.polygonCode] at h
    by_cases ha : ‖(a : ℂ)‖ < 1 <;> by_cases hb : ‖(b : ℂ)‖ < 1 <;>
      simp only [ha, hb, if_true, if_false, Sum.inl.injEq, reduceCtorEq] at h
    · simp [discToSphere, hb, h]
    · simp [discToSphere, ha, hb]

theorem continuous_surfaceZeroToSphere : Continuous surfaceZeroToSphere :=
  (isQuotientMap_quotient_mk' (s := Setoid.ker (Canon.Skein.polygonCode 0))).continuous_iff.2
    (continuous_discToSphere.comp continuous_subtype_val)

theorem polygonEdgeCode_zero (z : ℂ) : Canon.Skein.polygonEdgeCode 0 z = none := by
  simp [Canon.Skein.polygonEdgeCode]

theorem bijective_surfaceZeroToSphere : Function.Bijective surfaceZeroToSphere := by
  constructor
  · intro p q
    induction p using Quotient.inductionOn with | _ a => ?_
    induction q using Quotient.inductionOn with | _ b => ?_
    intro h
    apply Quotient.sound
    change discToSphere a = discToSphere b at h
    change Canon.Skein.polygonCode 0 a = Canon.Skein.polygonCode 0 b
    simp only [Canon.Skein.polygonCode, polygonEdgeCode_zero]
    by_cases ha : ‖(a : ℂ)‖ < 1 <;> by_cases hb : ‖(b : ℂ)‖ < 1 <;>
      simp only [discToSphere, ha, hb, if_true, if_false] at h ⊢
    · have h' := OnePoint.coe_injective h
      have := OpenPartialHomeomorph.univUnitBall.symm.injOn (by
        rw [OpenPartialHomeomorph.symm_source, univUnitBall_target, mem_ball_zero_iff]
        exact ha) (by
        rw [OpenPartialHomeomorph.symm_source, univUnitBall_target, mem_ball_zero_iff]
        exact hb) h'
      rw [this]
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
  · intro y
    induction y using OnePoint.rec with
    | infty =>
      refine ⟨Quotient.mk _ ⟨1, by simp⟩, ?_⟩
      show discToSphere 1 = _
      simp [discToSphere]
    | coe w =>
      have hw := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w)
      rw [univUnitBall_target, mem_ball_zero_iff] at hw
      refine ⟨Quotient.mk _ ⟨OpenPartialHomeomorph.univUnitBall w, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hw.le⟩, ?_⟩
      show discToSphere _ = _
      simp [discToSphere, hw, OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ w)]

instance : CompactSpace Canon.Skein.Disc :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

instance : CompactSpace (Canon.Skein.ClosedSurface 0) :=
  inferInstanceAs (CompactSpace (Quotient (Setoid.ker (Canon.Skein.polygonCode 0))))

def surfaceZeroHomeomorph : Canon.Skein.ClosedSurface 0 ≃ₜ OnePoint ℂ :=
  continuous_surfaceZeroToSphere.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ bijective_surfaceZeroToSphere)

def sphereBordered : Canon.Skein.BorderedSurface where
  genus := 0
  holes := 0
  hole i := i.elim0
  isEmbedding_hole i := i.elim0
  pairwise_disjoint_hole i := i.elim0

def sphereBorderedHomeomorph : sphereBordered.Carrier ≃ₜ Canon.Skein.ClosedSurface 0 where
  toFun x := x.1
  invFun x := ⟨x, fun i => i.elim0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

theorem hasGenus_zero_of_homeomorph {S : Type*} [TopologicalSpace S] (e : S ≃ₜ OnePoint ℂ) :
    Surface.HasGenus S 0 :=
  ⟨sphereBordered, rfl,
    ⟨e.trans (surfaceZeroHomeomorph.symm.trans sphereBorderedHomeomorph.symm)⟩⟩

theorem genus_eq_zero_of_homeomorph {S : Type*} [TopologicalSpace S] (e : S ≃ₜ OnePoint ℂ) :
    Surface.genus S = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl (hasGenus_zero_of_homeomorph e))

theorem hasGenus_sphere : Surface.HasGenus (OnePoint ℂ) 0 :=
  hasGenus_zero_of_homeomorph (Homeomorph.refl _)

def subtypeHomeomorphOfForall {X : Type*} [TopologicalSpace X] {p : X → Prop} (h : ∀ x, p x) :
    {x // p x} ≃ₜ X where
  toFun x := x.1
  invFun x := ⟨x, h x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

theorem connectedComponent_sphere (x : OnePoint ℂ) : connectedComponent x = univ :=
  PreconnectedSpace.connectedComponent_eq_univ x


def riemannSphereGenusZero : GenusRiemannSurface 0 where
  carrier := OnePoint ℂ
  hasGenus := hasGenus_sphere

theorem mem_atlas_chartZero : chartZero ∈ atlas ℂ (OnePoint ℂ) :=
  Set.mem_insert _ _

def sphereOneHole : BoundaryCoordinates (OnePoint ℂ) 1 where
  point _ := ((0 : ℂ) : OnePoint ℂ)
  coord _ := chartZero
  coord_mem _ := IsManifold.subset_maximalAtlas mem_atlas_chartZero
  point_mem _ := by simp [chartZero_source]
  coord_point _ := chartZero_coe 0
  closedBall_subset _ := by simp [chartZero_target]
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h

def nodalRationalCurve : StableNodalCurve 1 1 where
  carrier := OnePoint ℂ
  nodes := 1
  node _ := (((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ))
  mark _ := ((1 : ℂ) : OnePoint ℂ)
  injective_branch := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hij : i = j := Subsingleton.elim i j
    subst hij
    cases b <;> cases c <;> simp_all
  injective_mark a b _ := Subsingleton.elim a b
  mark_ne_branch i p := by
    rcases p with ⟨k, b⟩
    cases b <;> simp
  connected := Quot.mk_surjective.connectedSpace continuous_quot_mk
  genus_eq := by
    have h0 : ∀ K : ConnectedComponents (OnePoint ℂ),
        Surface.genus {x // ConnectedComponents.mk x = K} = 0 := fun K =>
      genus_eq_zero_of_homeomorph (subtypeHomeomorphOfForall fun _ => Subsingleton.elim _ _)
    have h1 : Nat.card (ConnectedComponents (OnePoint ℂ)) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨ConnectedComponents.mk (∞ : OnePoint ℂ)⟩⟩
    simp only [h0, finsum_zero, h1]
  stable x _ := by
    simp only [connectedComponent_sphere, mem_univ]
    have hm : Nat.card {i : Fin 1 // True} = 1 := by simp
    have hb : Nat.card {p : Fin 1 × Bool // True} = 2 := by simp
    omega

theorem nodalRationalCurve_mem_compactificationDivisor :
    nodalRationalCurve.nodes = 1 ∧ Surface.HasGenus nodalRationalCurve.carrier 0 ∧
      StableNodalCurve.Moduli.mk nodalRationalCurve ∈
        StableNodalCurve.compactificationDivisor 1 1 :=
  ⟨rfl, hasGenus_sphere, ⟨nodalRationalCurve, rfl, Nat.one_pos⟩⟩


abbrev stripBoundary : OpenClosedBoundary (Fin 2) where
  numClosed := 0
  numOpen := 1
  src _ := 0
  tgt _ := 1

theorem circleExp_im (t : ℝ) : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem one_ne_circleExp_pi : (1 : Circle) ≠ Circle.exp Real.pi := by
  rw [← Circle.exp_zero]
  intro h
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  simp only [Circle.coe_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.one_re,
    Complex.exp_pi_mul_I, Complex.neg_re] at this
  norm_num at this

theorem eq_exp_zero_or_pi_of_im_eq_zero (ζ : Circle) (h : (ζ : ℂ).im = 0) :
    ζ = Circle.exp 0 ∨ ζ = Circle.exp Real.pi := by
  have hζ : (ζ : ℂ) = (((ζ : ℂ).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
  have hn := Circle.norm_coe ζ
  rw [hζ, Complex.norm_real, Real.norm_eq_abs] at hn
  rcases abs_eq (zero_le_one' ℝ) |>.1 hn with hr | hr
  · left; ext1; rw [hζ, hr, Circle.coe_exp]; simp
  · right; ext1; rw [hζ, hr, Circle.coe_exp, Complex.exp_pi_mul_I]; simp

def stripLabel (p : Fin 1 × Circle) : Fin 2 := if 0 < (p.2 : ℂ).im then 1 else 0

theorem stripLabel_eq_of_sin_pos {t : ℝ} (ht : 0 < Real.sin t) :
    stripLabel (0, Circle.exp t) = 1 := by
  simp [stripLabel, ht]

theorem stripLabel_eq_of_sin_neg {t : ℝ} (ht : Real.sin t < 0) :
    stripLabel (0, Circle.exp t) = 0 := by
  simp [stripLabel, not_lt.2 ht.le]

theorem eventually_sin_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Real.sin t := by
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2

open BorderedNodalSurface (specialPoints) in
def costelloStrip : BorderedNodalSurface stripBoundary stripBoundary where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 1
  coords := sphereOneHole
  nodes := 0
  node k := k.elim0
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn _ := (0, Circle.exp 0)
  openOut _ := (0, Circle.exp Real.pi)
  label := stripLabel
  injective_special := by
    rintro (a | a | ⟨k, b⟩) (a' | a' | ⟨k', b'⟩) h
    · exact congrArg Sum.inl (Subsingleton.elim a a')
    · simp [specialPoints, one_ne_circleExp_pi] at h
    · exact k'.elim0
    · simp [specialPoints, one_ne_circleExp_pi.symm] at h
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim a a')
    · exact k'.elim0
    · exact k.elim0
    · exact k.elim0
    · exact k.elim0
  special_not_closed _ := by
    rintro ⟨c, -⟩
    exact c.elim0
  label_locallyConstant i ζ _ hζ := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have him : (ζ : ℂ).im ≠ 0 := by
      intro h
      rcases eq_exp_zero_or_pi_of_im_eq_zero ζ h with rfl | rfl
      · exact hζ ⟨.inl 0, rfl⟩
      · exact hζ ⟨.inr (.inl 0), rfl⟩
    have hc : Continuous fun η : Circle => (η : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    rcases him.lt_or_gt with h | h
    · filter_upwards [(hc.tendsto ζ).eventually (gt_mem_nhds h)] with η hη
      simp [stripLabel, not_lt.2 hη.le, not_lt.2 h.le]
    · filter_upwards [(hc.tendsto ζ).eventually (lt_mem_nhds h)] with η hη
      simp [stripLabel, hη, h]
  label_openIn _ := by
    filter_upwards [eventually_sin_pos] with t ht
    refine ⟨?_, ?_⟩
    · rw [← Circle.exp_add, zero_add]
      exact stripLabel_eq_of_sin_neg (by rw [Real.sin_neg]; linarith)
    · rw [← Circle.exp_add, zero_add]
      exact stripLabel_eq_of_sin_pos ht
  label_openOut _ := by
    filter_upwards [eventually_sin_pos] with t ht
    refine ⟨?_, ?_⟩
    · rw [← Circle.exp_add]
      exact stripLabel_eq_of_sin_pos (by rw [← sub_eq_add_neg, Real.sin_pi_sub]; exact ht)
    · rw [← Circle.exp_add]
      exact stripLabel_eq_of_sin_neg (by rw [add_comm, Real.sin_add_pi]; linarith)
  label_node k := k.elim0
  free_boundary x := by
    refine ⟨0, Circle.exp (Real.pi / 2), fun ⟨c, _⟩ => c.elim0, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      have hs' := congrArg (fun p : Fin 1 × Circle => (p.2 : ℂ).im) hs
      rcases s with a | a | ⟨k, b⟩
      · simp [specialPoints] at hs'
      · simp [specialPoints] at hs'
      · exact k.elim0
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable _ _ _ := by
    rintro ⟨s, ⟨p, rfl⟩, -⟩
    exact p.1.elim0

end QT.Witnesses.Geometry.Manifold.RiemannSurface.Moduli
