import Canon.AlgebraicTopology.TQFT.TCFT.ModuliSpace
import Canon.AlgebraicTopology.TQFT.TCFT.ModuliSpace.Sanity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected


open Set Topology Filter TopologicalSpace RiemannSphere
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.TCFT.ModuliSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)


lemma compat_of_eqOn {X : Type*} [TopologicalSpace X] (e e' : OpenPartialHomeomorph X ℂ)
    (f : ℂ → ℂ) (hf : ∀ w ∈ (e'.symm.trans e).source, e (e'.symm w) = f w)
    (hd : ∀ w ∈ (e'.symm.trans e).source, DifferentiableAt ℂ f w ∧ deriv f w ≠ 0) :
    e.IsHolomorphicCompatible e' := by
  unfold OpenPartialHomeomorph.IsHolomorphicCompatible
  have hev : ∀ w ∈ (e'.symm.trans e).source,
      (↑(e'.symm.trans e) : ℂ → ℂ) =ᶠ[nhds w] f :=
    fun w hw => Filter.eventually_of_mem ((e'.symm.trans e).open_source.mem_nhds hw)
      (fun v hv => hf v hv)
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · exact ((hd w hw).1.congr_of_eventuallyEq (hev w hw)).differentiableWithinAt
  · rw [(hev w hw).deriv_eq]
    exact (hd w hw).2

lemma compat_self {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ) :
    e.IsHolomorphicCompatible e := by
  refine compat_of_eqOn e e id (fun w hw => ?_) (fun w _ => ?_)
  · exact e.right_inv hw.1
  · simp

lemma compat_of_mul_eq_one {X : Type*} [TopologicalSpace X] (e e' : OpenPartialHomeomorph X ℂ)
    (h : ∀ x ∈ e.source, x ∈ e'.source → e x * e' x = 1) :
    e.IsHolomorphicCompatible e' := by
  have key : ∀ w ∈ (e'.symm.trans e).source, e (e'.symm w) * w = 1 := by
    intro w hw
    have h1 : w ∈ e'.target := hw.1
    have h2 : e'.symm w ∈ e.source := hw.2
    have := h (e'.symm w) h2 (e'.map_target h1)
    rwa [e'.right_inv h1] at this
  refine compat_of_eqOn e e' (fun w => w⁻¹) (fun w hw => ?_) (fun w hw => ?_)
  · exact eq_inv_of_mul_eq_one_left (key w hw)
  · have hw0 : w ≠ 0 := right_ne_zero_of_mul_eq_one (key w hw)
    refine ⟨differentiableAt_inv hw0, ?_⟩
    rw [deriv_inv]
    simpa using hw0

lemma isManifold_of_atlas {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (h : IsHolomorphicAtlas (atlas ℂ X)) :
    IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ X := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have hc := (h.2 e' he' e he)
  unfold OpenPartialHomeomorph.IsHolomorphicCompatible at hc
  simpa using hc.1.contDiffOn (e.symm.trans e').open_source

def pt (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : RiemannSphere :=
  (⟨!₂[a, b, c], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, h]⟩ :
    Metric.sphere (0 : E3) 1)

lemma pt_val (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (Subtype.val (pt a b c h) : E3) = !₂[a, b, c] := rfl

lemma sq_sum (x : RiemannSphere) :
    (Subtype.val x : E3).ofLp 0 ^ 2 +
      (Subtype.val x : E3).ofLp 1 ^ 2 +
      (Subtype.val x : E3).ofLp 2 ^ 2 = 1 := by
  have h := Subtype.property x
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
    Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

theorem northChart_mul_southChart_eq_one (x : RiemannSphere) (hn : x ∈ northChart.source)
    (hs : x ∈ southChart.source) : northChart x * southChart x = 1 := by
  have h := sq_sum x
  simp [northChart, southChart, stereographicChart] at hn hs ⊢
  have h1 : (1 : ℝ) - (Subtype.val x : E3).ofLp 2 ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hn)
  have h2 : (1 : ℝ) + (Subtype.val x : E3).ofLp 2 ≠ 0 := by
    intro h0; exact hs (by linarith)
  apply Complex.ext <;> simp <;> field_simp <;> first | ring1 | linarith

theorem isHolomorphicAtlas_north_south :
    IsHolomorphicAtlas
      ({northChart, southChart} : Set (OpenPartialHomeomorph RiemannSphere ℂ)) := by
  unfold IsHolomorphicAtlas
  refine ⟨fun x => ?_, fun e he e' he' => ?_⟩
  · by_cases h : x ∈ northChart.source
    · exact ⟨northChart, by simp, h⟩
    · refine ⟨southChart, by simp, ?_⟩
      simp [northChart, southChart, stereographicChart] at h ⊢
      rw [h]
      norm_num
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact compat_self _
    · exact compat_of_mul_eq_one _ _ northChart_mul_southChart_eq_one
    · exact compat_of_mul_eq_one _ _ fun x hs hn => by
        rw [mul_comm]; exact northChart_mul_southChart_eq_one x hn hs
    · exact compat_self _

theorem atlas_eq : atlas ℂ RiemannSphere = {northChart, southChart} := by
  unfold atlas RiemannSphere.instChartedSpaceComplex
  rfl

instance riemannSphere_riemannSurface : RiemannSurface RiemannSphere := by
  have : T2Space RiemannSphere := inferInstanceAs (T2Space (Metric.sphere (0 : E3) 1))
  have : IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ RiemannSphere :=
    isManifold_of_atlas (atlas_eq ▸ isHolomorphicAtlas_north_south)
  exact ⟨⟩

instance riemannSphere_compactSpace : CompactSpace RiemannSphere :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : E3) 1))

instance riemannSphere_connectedSpace : ConnectedSpace RiemannSphere := by
  have hr : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isConnected_iff_connectedSpace.mp (isConnected_sphere hr (0 : E3) zero_le_one)


def sphereMarks : Fin 2 ⊕ Fin 1 → RiemannSphere :=
  Sum.elim ![pt 1 0 0 (by norm_num), pt 0 1 0 (by norm_num)] fun _ => pt 0 0 1 (by norm_num)

def sphereMarksInv (x : RiemannSphere) : Fin 2 ⊕ Fin 1 :=
  if (Subtype.val x : E3).ofLp 0 = 1 then Sum.inl 0
  else if (Subtype.val x : E3).ofLp 1 = 1 then Sum.inl 1 else Sum.inr 0

theorem sphereMarksInv_sphereMarks : Function.LeftInverse sphereMarksInv sphereMarks := by
  rintro (i | i) <;> fin_cases i <;>
    simp [sphereMarksInv, sphereMarks, pt_val, WithLp.ofLp_toLp]

theorem sphereMarks_injective : Function.Injective sphereMarks :=
  sphereMarksInv_sphereMarks.injective

theorem card_subtype_mem_univ {α β : Type*} [Fintype α] (f : α → β) :
    Nat.card {p // f p ∈ (univ : Set β)} = Fintype.card α := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => mem_univ _), Nat.card_eq_fintype_card]

def sphereThreeMarks : StableCurve 2 1 where
  carrier := RiemannSphere
  nodes := 0
  node := Fin.elim0
  mark := sphereMarks
  injective_special := by
    rintro (p | ⟨k, _⟩) (q | ⟨k', _⟩) h
    · exact congrArg Sum.inl (sphereMarks_injective h)
    · exact k'.elim0
    · exact k.elim0
    · exact k.elim0
  stable := by
    intro x
    have hc : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
    have h3 : Nat.card {p // nodalSpecialPoints sphereMarks Fin.elim0 p ∈ connectedComponent x}
        = 3 := by
      rw [hc, card_subtype_mem_univ]
      simp
    omega

theorem sphereThreeMarks_nodes : sphereThreeMarks.nodes = 0 := rfl

theorem moduli_two_one_nonempty : Nonempty (StableCurve.Moduli 2 1) :=
  ⟨Quot.mk _ sphereThreeMarks⟩


def sphereThreeMarksDecorated : DecoratedStableCurve 2 1 :=
  { sphereThreeMarks with
    markDirection := fun _ => 1
    nodeTwist := Fin.elim0 }

theorem forget_mk_sphereThreeMarksDecorated :
    DecoratedStableCurve.forget (Quot.mk _ sphereThreeMarksDecorated) =
      (Quot.mk _ sphereThreeMarks : StableCurve.Moduli 2 1) := rfl

theorem sphereThreeMarksDecorated_markDirection (i : Fin 2 ⊕ Fin 1) :
    sphereThreeMarksDecorated.markDirection i = 1 := rfl


def crd (i : Fin 3) (x : RiemannSphere) : ℝ := (Subtype.val x : E3).ofLp i

lemma continuous_crd (i : Fin 3) : Continuous (crd i) :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

lemma crd_pt (i : Fin 3) (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    crd i (pt a b c h) = ![a, b, c] i := rfl

lemma sphere_ext {x y : RiemannSphere} (h : ∀ i, crd i x = crd i y) : x = y :=
  Subtype.ext (PiLp.ext h)

lemma mem_disc_iff (w : ℂ) : w ∈ Metric.closedBall (0 : ℂ) 1 ↔ Complex.normSq w ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, Complex.normSq_eq_norm_sq,
    sq_le_one_iff₀ (norm_nonneg w)]

lemma norm_lt_one_iff (w : ℂ) : ‖w‖ < 1 ↔ Complex.normSq w < 1 := by
  rw [Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg w)]

instance disc_compactSpace : CompactSpace Canon.Skein.Disc :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)

def discToSphere (u : Canon.Skein.Disc) : RiemannSphere :=
  pt (2 * √(1 - Complex.normSq (u : ℂ)) * (u : ℂ).re)
    (2 * √(1 - Complex.normSq (u : ℂ)) * (u : ℂ).im) (1 - 2 * Complex.normSq (u : ℂ)) (by
      have hs := Real.sq_sqrt (sub_nonneg.mpr ((mem_disc_iff _).mp u.2))
      rw [Complex.normSq_apply] at hs ⊢
      linear_combination 4 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) * hs)

lemma continuous_discToSphere : Continuous discToSphere :=
  Continuous.subtype_mk (by fun_prop) _

lemma crd_discToSphere (u : Canon.Skein.Disc) :
    crd 0 (discToSphere u) = 2 * √(1 - Complex.normSq (u : ℂ)) * (u : ℂ).re ∧
    crd 1 (discToSphere u) = 2 * √(1 - Complex.normSq (u : ℂ)) * (u : ℂ).im ∧
    crd 2 (discToSphere u) = 1 - 2 * Complex.normSq (u : ℂ) := ⟨rfl, rfl, rfl⟩

lemma polygonCode_zero (x : Canon.Skein.Disc) :
    Canon.Skein.polygonCode 0 x = if ‖(x : ℂ)‖ < 1 then .inl x else .inr none := by
  simp [Canon.Skein.polygonCode, Canon.Skein.polygonEdgeCode]

lemma discToSphere_eq_iff (u v : Canon.Skein.Disc) :
    discToSphere u = discToSphere v ↔
      Canon.Skein.polygonCode 0 u = Canon.Skein.polygonCode 0 v := by
  obtain ⟨hu0, hu1, hu2⟩ := crd_discToSphere u
  obtain ⟨hv0, hv1, hv2⟩ := crd_discToSphere v
  have hu := (mem_disc_iff _).mp u.2
  have hv := (mem_disc_iff _).mp v.2
  rw [polygonCode_zero, polygonCode_zero]
  simp only [norm_lt_one_iff]
  constructor
  · intro h
    have h0 := congrArg (crd 0) h
    have h1 := congrArg (crd 1) h
    have h2 := congrArg (crd 2) h
    rw [hu0, hv0] at h0
    rw [hu1, hv1] at h1
    rw [hu2, hv2] at h2
    have hN : Complex.normSq (u : ℂ) = Complex.normSq (v : ℂ) := by linarith
    by_cases hlt : Complex.normSq (u : ℂ) < 1
    · have hpos : 0 < √(1 - Complex.normSq (u : ℂ)) := Real.sqrt_pos.mpr (by linarith)
      rw [← hN] at h0 h1
      have hre : (u : ℂ).re = (v : ℂ).re := by
        have := mul_left_cancel₀ (mul_ne_zero two_ne_zero hpos.ne') h0
        exact this
      have him : (u : ℂ).im = (v : ℂ).im := mul_left_cancel₀ (mul_ne_zero two_ne_zero hpos.ne') h1
      have huv : u = v := Subtype.ext (Complex.ext hre him)
      rw [huv]
    · rw [if_neg hlt, if_neg (by rwa [← hN])]
  · intro h
    by_cases hlt : Complex.normSq (u : ℂ) < 1
    · by_cases hlt' : Complex.normSq (v : ℂ) < 1
      · rw [if_pos hlt, if_pos hlt'] at h
        rw [Subtype.ext (Sum.inl_injective h)]
      · rw [if_pos hlt, if_neg hlt'] at h
        exact (Sum.inl_ne_inr h).elim
    · by_cases hlt' : Complex.normSq (v : ℂ) < 1
      · rw [if_neg hlt, if_pos hlt'] at h
        exact (Sum.inr_ne_inl h).elim
      · have hu' : Complex.normSq (u : ℂ) = 1 := le_antisymm hu (not_lt.mp hlt)
        have hv' : Complex.normSq (v : ℂ) = 1 := le_antisymm hv (not_lt.mp hlt')
        refine sphere_ext fun i => ?_
        fin_cases i
        · change crd 0 _ = crd 0 _
          rw [hu0, hv0, hu', hv']
          simp
        · change crd 1 _ = crd 1 _
          rw [hu1, hv1, hu', hv']
          simp
        · change crd 2 _ = crd 2 _
          rw [hu2, hv2, hu', hv']

lemma discToSphere_surjective : Function.Surjective discToSphere := by
  intro p
  have hs := sq_sum p
  change crd 0 p ^ 2 + crd 1 p ^ 2 + crd 2 p ^ 2 = 1 at hs
  have hc : -1 ≤ crd 2 p := by nlinarith [sq_nonneg (crd 0 p), sq_nonneg (crd 1 p)]
  rcases hc.eq_or_lt with hc | hc
  · have ha : crd 0 p = 0 := by nlinarith [sq_nonneg (crd 0 p), sq_nonneg (crd 1 p)]
    have hb : crd 1 p = 0 := by nlinarith [sq_nonneg (crd 0 p), sq_nonneg (crd 1 p)]
    refine ⟨⟨1, by simp⟩, sphere_ext fun i => ?_⟩
    obtain ⟨h0, h1, h2⟩ := crd_discToSphere ⟨1, by simp⟩
    fin_cases i
    · change crd 0 _ = crd 0 _
      rw [h0, ha]
      simp
    · change crd 1 _ = crd 1 _
      rw [h1, hb]
      simp
    · change crd 2 _ = crd 2 _
      rw [h2, ← hc]
      simp
      norm_num
  · set s := √((1 + crd 2 p) / 2) with hs_def
    have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs2 : s ^ 2 = (1 + crd 2 p) / 2 := Real.sq_sqrt (by linarith)
    set w : ℂ := ⟨crd 0 p / (2 * s), crd 1 p / (2 * s)⟩ with hw
    have hN : Complex.normSq w = (1 - crd 2 p) / 2 := by
      rw [Complex.normSq_apply]
      simp only [hw]
      field_simp
      nlinarith [hs2, hs]
    have hmem : w ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_disc_iff, hN]
      linarith
    have hsq : √(1 - Complex.normSq w) = s := by
      rw [hN, hs_def]
      congr 1
      ring
    refine ⟨⟨w, hmem⟩, sphere_ext fun i => ?_⟩
    obtain ⟨h0, h1, h2⟩ := crd_discToSphere ⟨w, hmem⟩
    fin_cases i
    · change crd 0 _ = crd 0 _
      rw [h0]
      change 2 * √(1 - Complex.normSq w) * w.re = crd 0 p
      rw [hsq, hw]
      field_simp
    · change crd 1 _ = crd 1 _
      rw [h1]
      change 2 * √(1 - Complex.normSq w) * w.im = crd 1 p
      rw [hsq, hw]
      field_simp
    · change crd 2 _ = crd 2 _
      rw [h2]
      simp only [hN]
      ring

def sphereMap : Canon.Skein.ClosedSurface 0 → RiemannSphere :=
  Quotient.lift discToSphere fun u v h => (discToSphere_eq_iff u v).mpr h

lemma continuous_sphereMap : Continuous sphereMap :=
  continuous_discToSphere.quotient_lift _

lemma sphereMap_injective : Function.Injective sphereMap := by
  intro x y
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  intro h
  exact Quotient.sound ((discToSphere_eq_iff _ _).mp h)

lemma sphereMap_mk (u : Canon.Skein.Disc) : sphereMap (Quotient.mk _ u) = discToSphere u := rfl

instance closedSurfaceZero_compactSpace : CompactSpace (Canon.Skein.ClosedSurface 0) :=
  inferInstanceAs (CompactSpace (Quotient (Setoid.ker (Canon.Skein.polygonCode 0))))

def shrink (z : Canon.Skein.Disc) : Canon.Skein.Disc :=
  ⟨(z : ℂ) * ((√2)⁻¹ : ℝ), by
    rw [mem_disc_iff, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_inv,
      Real.mul_self_sqrt zero_le_two]
    have := (mem_disc_iff _).mp z.2
    linarith⟩

lemma normSq_shrink (z : Canon.Skein.Disc) :
    Complex.normSq (shrink z : ℂ) = Complex.normSq (z : ℂ) / 2 := by
  change Complex.normSq ((z : ℂ) * ((√2)⁻¹ : ℝ)) = _
  rw [Complex.normSq_mul, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt zero_le_two,
    div_eq_mul_inv]

lemma continuous_shrink : Continuous shrink :=
  Continuous.subtype_mk (by fun_prop) _

def capHole (z : Canon.Skein.Disc) : Canon.Skein.ClosedSurface 0 := Quotient.mk _ (shrink z)

lemma sphereMap_capHole_injective : Function.Injective (sphereMap ∘ capHole) := by
  intro z z' h
  have h' := (discToSphere_eq_iff _ _).mp h
  have hz : ‖(shrink z : ℂ)‖ < 1 := by
    rw [norm_lt_one_iff, normSq_shrink]
    linarith [(mem_disc_iff _).mp z.2]
  have hz' : ‖(shrink z' : ℂ)‖ < 1 := by
    rw [norm_lt_one_iff, normSq_shrink]
    linarith [(mem_disc_iff _).mp z'.2]
  rw [polygonCode_zero, polygonCode_zero, if_pos hz, if_pos hz'] at h'
  have h'' : ((z : ℂ) * ((√2)⁻¹ : ℝ)) = (z' : ℂ) * ((√2)⁻¹ : ℝ) := Sum.inl_injective h'
  have hne : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  exact Subtype.ext (mul_right_cancel₀ hne h'')

lemma isEmbedding_capHole : IsEmbedding capHole := by
  have hc : Continuous capHole := continuous_quotient_mk'.comp continuous_shrink
  have hcomp : Continuous (sphereMap ∘ capHole) := continuous_sphereMap.comp hc
  exact ⟨IsInducing.of_comp hc continuous_sphereMap
    (hcomp.isClosedEmbedding sphereMap_capHole_injective).isInducing,
    sphereMap_capHole_injective.of_comp⟩

def polygonDisc : Canon.Skein.BorderedSurface where
  genus := 0
  holes := 1
  hole _ := capHole
  isEmbedding_hole _ := isEmbedding_capHole
  pairwise_disjoint_hole i j hij := (hij (Subsingleton.elim i j)).elim

lemma mem_polygonDisc_iff (x : Canon.Skein.ClosedSurface 0) :
    (∀ i (z : Canon.Skein.Disc), ‖(z : ℂ)‖ < 1 → polygonDisc.hole i z ≠ x) ↔
      crd 2 (sphereMap x) ≤ 0 := by
  induction x using Quotient.inductionOn with
  | h v =>
  rw [sphereMap_mk, (crd_discToSphere v).2.2]
  constructor
  · intro h
    by_contra hpos
    have hv : Complex.normSq (v : ℂ) < 1 / 2 := by linarith
    have hmem : (v : ℂ) * (√2 : ℝ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_disc_iff, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt zero_le_two]
      linarith
    refine h ⟨0, Nat.one_pos⟩ ⟨_, hmem⟩ ?_ ?_
    · rw [norm_lt_one_iff, Complex.normSq_mul, Complex.normSq_ofReal,
        Real.mul_self_sqrt zero_le_two]
      linarith
    · change Quotient.mk _ (shrink ⟨_, hmem⟩) = Quotient.mk _ v
      congr 1
      apply Subtype.ext
      change (v : ℂ) * (√2 : ℝ) * ((√2)⁻¹ : ℝ) = v
      rw [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one,
        mul_one]
  · intro h i z hz hzx
    change Quotient.mk _ (shrink z) = Quotient.mk _ v at hzx
    have := congrArg sphereMap hzx
    rw [sphereMap_mk, sphereMap_mk] at this
    have h2 := congrArg (crd 2) this
    rw [(crd_discToSphere _).2.2, (crd_discToSphere _).2.2, normSq_shrink] at h2
    rw [norm_lt_one_iff] at hz
    linarith

lemma crd_southChart_symm (w : ℂ) :
    crd 2 (southChart.symm w) = (1 - (w.re ^ 2 + w.im ^ 2)) / (w.re ^ 2 + w.im ^ 2 + 1) := by
  change -1 * (w.re ^ 2 + w.im ^ 2 - 1) * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹ = _
  rw [div_eq_mul_inv]
  ring

lemma mem_southChart_symm_image_iff (x : RiemannSphere) :
    x ∈ southChart.symm '' Metric.ball 0 1 ↔ 0 < crd 2 x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff, norm_lt_one_iff, Complex.normSq_apply] at hw
    rw [crd_southChart_symm]
    apply div_pos <;> nlinarith
  · intro h
    have hsrc : x ∈ southChart.source := by
      change crd 2 x ≠ -1
      linarith
    refine ⟨southChart x, ?_, southChart.left_inv hsrc⟩
    have h' := h
    rw [← southChart.left_inv hsrc, crd_southChart_symm] at h'
    have hpos : 0 < (southChart x).re ^ 2 + (southChart x).im ^ 2 + 1 := by positivity
    rw [mem_ball_zero_iff, norm_lt_one_iff, Complex.normSq_apply]
    have := (div_pos_iff_of_pos_right hpos).mp h'
    nlinarith

def northPole : RiemannSphere := pt 0 0 1 (by norm_num)

def hemisphereCoords : BoundaryCoordinates RiemannSphere 1 where
  point _ := northPole
  coord _ := southChart
  coord_mem _ := IsManifold.subset_maximalAtlas (by rw [atlas_eq]; simp)
  point_mem _ := by
    change crd 2 northPole ≠ -1
    rw [northPole, crd_pt]
    change (1 : ℝ) ≠ -1
    norm_num
  coord_point _ := by
    apply Complex.ext <;>
      simp [southChart, stereographicChart, northPole, pt_val]
  closedBall_subset _ _ _ := Set.mem_univ _
  pairwise_disjoint i j hij := (hij (Subsingleton.elim i j)).elim

lemma mem_hemisphereCoords_surface_iff (x : RiemannSphere) :
    x ∈ hemisphereCoords.surface ↔ crd 2 x ≤ 0 := by
  change (∀ _ : Fin 1, x ∉ southChart.symm '' Metric.ball 0 1) ↔ _
  simp only [mem_southChart_symm_image_iff, not_lt]
  exact ⟨fun h => h 0, fun h _ => h⟩

def polygonDiscToSurface (x : polygonDisc.Carrier) : hemisphereCoords.surface :=
  ⟨sphereMap x.1, (mem_hemisphereCoords_surface_iff _).mpr ((mem_polygonDisc_iff _).mp x.2)⟩

lemma polygonDiscToSurface_bijective : Function.Bijective polygonDiscToSurface := by
  refine ⟨fun x y h => Subtype.ext (sphereMap_injective (congrArg Subtype.val h)), ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨u, rfl⟩ := discToSphere_surjective p
  refine ⟨⟨Quotient.mk _ u, (mem_polygonDisc_iff _).mpr ?_⟩, rfl⟩
  exact (mem_hemisphereCoords_surface_iff _).mp hp

instance polygonDisc_compactSpace : CompactSpace polygonDisc.Carrier := by
  have hset : {x : Canon.Skein.ClosedSurface 0 |
      ∀ i (z : Canon.Skein.Disc), ‖(z : ℂ)‖ < 1 → polygonDisc.hole i z ≠ x} =
      sphereMap ⁻¹' {p | crd 2 p ≤ 0} := by
    ext x
    exact mem_polygonDisc_iff x
  have hcl : IsClosed {x : Canon.Skein.ClosedSurface 0 |
      ∀ i (z : Canon.Skein.Disc), ‖(z : ℂ)‖ < 1 → polygonDisc.hole i z ≠ x} := by
    rw [hset]
    exact isClosed_le ((continuous_crd 2).comp continuous_sphereMap) continuous_const
  exact isCompact_iff_compactSpace.mp hcl.isCompact

def polygonDiscHomeomorph : polygonDisc.Carrier ≃ₜ hemisphereCoords.surface :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ polygonDiscToSurface_bijective)
    (Continuous.subtype_mk (continuous_sphereMap.comp continuous_subtype_val) _)

def quotHomeomorphOfEmpty {α : Type*} [TopologicalSpace α] (r : α → α → Prop)
    (h : ∀ a b, ¬ r a b) : Quot r ≃ₜ α where
  toFun := Quot.lift id fun a b hab => (h a b hab).elim
  invFun := Quot.mk r
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

def discBoundaryMarks (k : Fin 3) : Fin 1 × Circle := (0, Circle.exp ((k : ℕ) : ℝ))

lemma discBoundaryMarks_injective : Function.Injective discBoundaryMarks := by
  intro a b h
  have h' := congrArg (fun p : Fin 1 × Circle => ((p.2 : ℂ)).re) h
  simp only [discBoundaryMarks, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h'
  have hpi := Real.two_le_pi
  have ha : ((a : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  have hb : ((b : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ b.isLt
  have := Real.injOn_cos ⟨Nat.cast_nonneg _, by linarith⟩ ⟨Nat.cast_nonneg _, by linarith⟩ h'
  exact Fin.ext (by exact_mod_cast this)

def discThreeBoundaryMarks : MarkedBorderedSurface 0 1 3 0 where
  carrier := RiemannSphere
  holes := 1
  coords := hemisphereCoords
  nodes := 0
  node := Fin.elim0
  boundaryMark := discBoundaryMarks
  interiorMark := Fin.elim0
  injective_special := by
    rintro (p | ⟨k, _⟩) (q | ⟨k', _⟩) h
    · exact congrArg Sum.inl (discBoundaryMarks_injective h)
    · exact k'.elim0
    · exact k.elim0
    · exact k.elim0
  injective_interiorMark i := i.elim0
  interiorMark_not_mem i := i.elim0
  smoothing := Filter.Eventually.of_forall fun _ => ⟨polygonDisc, rfl, rfl,
    ⟨(quotHomeomorphOfEmpty _ fun _ _ ⟨j, _⟩ => j.elim0).trans polygonDiscHomeomorph.symm⟩⟩

theorem discThreeBoundaryMarks_nodes : discThreeBoundaryMarks.nodes = 0 := rfl


def southPole : RiemannSphere := pt 0 0 (-1) (by norm_num)

lemma mem_symm_image_iff (e : OpenPartialHomeomorph RiemannSphere ℂ) (he : e.target = univ)
    (s : Set ℂ) (x : RiemannSphere) : x ∈ e.symm '' s ↔ x ∈ e.source ∧ e x ∈ s := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hwt : w ∈ e.target := he ▸ mem_univ w
    exact ⟨e.map_target hwt, by rw [e.right_inv hwt]; exact hw⟩
  · rintro ⟨hx, hs⟩
    exact ⟨e x, hs, e.left_inv hx⟩

lemma northChart_target : northChart.target = univ := rfl

lemma continuous_northChart_symm : Continuous northChart.symm :=
  continuousOn_univ.mp northChart.continuousOn_symm

lemma mem_northChart_source_iff (x : RiemannSphere) : x ∈ northChart.source ↔ crd 2 x ≠ 1 :=
  Iff.rfl

lemma mem_southChart_source_iff (x : RiemannSphere) : x ∈ southChart.source ↔ crd 2 x ≠ -1 :=
  Iff.rfl

lemma southChart_eq_zero (x : RiemannSphere) (hx : x ∉ northChart.source) :
    x ∈ southChart.source ∧ southChart x = 0 := by
  rw [mem_northChart_source_iff, not_not] at hx
  have hs := sq_sum x
  change crd 0 x ^ 2 + crd 1 x ^ 2 + crd 2 x ^ 2 = 1 at hs
  have h0 : crd 0 x = 0 := by nlinarith [sq_nonneg (crd 0 x), sq_nonneg (crd 1 x)]
  have h1 : crd 1 x = 0 := by nlinarith [sq_nonneg (crd 0 x), sq_nonneg (crd 1 x)]
  refine ⟨by rw [mem_southChart_source_iff, hx]; norm_num, ?_⟩
  apply Complex.ext
  · change crd 0 x * (1 - -1 * crd 2 x)⁻¹ = 0
    rw [h0, zero_mul]
  · change -1 * crd 1 x * (1 - -1 * crd 2 x)⁻¹ = 0
    rw [h1]
    ring

lemma northChart_eq_zero (x : RiemannSphere) (hx : x ∉ southChart.source) :
    x ∈ northChart.source ∧ northChart x = 0 := by
  rw [mem_southChart_source_iff, not_not] at hx
  have hs := sq_sum x
  change crd 0 x ^ 2 + crd 1 x ^ 2 + crd 2 x ^ 2 = 1 at hs
  have h0 : crd 0 x = 0 := by nlinarith [sq_nonneg (crd 0 x), sq_nonneg (crd 1 x)]
  have h1 : crd 1 x = 0 := by nlinarith [sq_nonneg (crd 0 x), sq_nonneg (crd 1 x)]
  refine ⟨by rw [mem_northChart_source_iff, hx]; norm_num, ?_⟩
  apply Complex.ext
  · change crd 0 x * (1 - 1 * crd 2 x)⁻¹ = 0
    rw [h0, zero_mul]
  · change 1 * crd 1 x * (1 - 1 * crd 2 x)⁻¹ = 0
    rw [h1]
    ring

def scaleTwo : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph

lemma scaleTwo_mem : scaleTwo ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  refine ⟨?_, ?_⟩
  · change ContDiffOn ℂ ω (fun z : ℂ => 2 * z) _
    exact (contDiff_const.mul contDiff_id).contDiffOn
  · change ContDiffOn ℂ ω (fun z : ℂ => 2⁻¹ * z) _
    exact (contDiff_const.mul contDiff_id).contDiffOn

def farChart : OpenPartialHomeomorph RiemannSphere ℂ := southChart.trans scaleTwo

lemma farChart_apply (x : RiemannSphere) : farChart x = 2 * southChart x := rfl

lemma farChart_source : farChart.source = southChart.source := by
  simp [farChart, scaleTwo]

lemma farChart_target : farChart.target = univ := by
  simp [farChart, scaleTwo, southChart, stereographicChart]

lemma southChart_mem : southChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω RiemannSphere :=
  IsManifold.subset_maximalAtlas (by rw [atlas_eq]; simp)

lemma northChart_mem : northChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω RiemannSphere :=
  IsManifold.subset_maximalAtlas (by rw [atlas_eq]; simp)

lemma farChart_mem : farChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω RiemannSphere := by
  intro e' he'
  have he'm : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω RiemannSphere :=
    IsManifold.subset_maximalAtlas he'
  constructor
  · rw [farChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans ((contDiffGroupoid ω 𝓘(ℂ)).symm scaleTwo_mem)
      (StructureGroupoid.compatible_of_mem_maximalAtlas southChart_mem he'm)
  · rw [farChart, ← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans
      (StructureGroupoid.compatible_of_mem_maximalAtlas he'm southChart_mem) scaleTwo_mem

lemma mem_far_iff (x : RiemannSphere) :
    x ∈ farChart.symm '' Metric.ball 0 1 ↔ x ∈ southChart.source ∧ ‖southChart x‖ < 1 / 2 := by
  rw [mem_symm_image_iff _ farChart_target, farChart_source, mem_ball_zero_iff, farChart_apply,
    norm_mul, Complex.norm_two]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma norm_mul_norm (x : RiemannSphere) (hn : x ∈ northChart.source)
    (hs : x ∈ southChart.source) : ‖northChart x‖ * ‖southChart x‖ = 1 := by
  rw [← norm_mul, northChart_mul_southChart_eq_one x hn hs, norm_one]

def annulusCoords : BoundaryCoordinates RiemannSphere 2 where
  point := ![southPole, northPole]
  coord := ![northChart, farChart]
  coord_mem i := by
    fin_cases i
    exacts [northChart_mem, farChart_mem]
  point_mem i := by
    fin_cases i
    · change crd 2 southPole ≠ 1
      rw [southPole, crd_pt]
      change (-1 : ℝ) ≠ 1
      norm_num
    · change northPole ∈ farChart.source
      rw [farChart_source, mem_southChart_source_iff, northPole, crd_pt]
      change (1 : ℝ) ≠ -1
      norm_num
  coord_point i := by
    fin_cases i
    · apply Complex.ext <;> simp [northChart, stereographicChart, southPole, pt_val]
    · change 2 * southChart northPole = 0
      rw [(southChart_eq_zero northPole (by
        rw [mem_northChart_source_iff, not_not, northPole, crd_pt]; rfl)).2, mul_zero]
  closedBall_subset i := by
    fin_cases i
    · exact fun _ _ => mem_univ _
    · change _ ⊆ farChart.target
      rw [farChart_target]
      exact subset_univ _
  pairwise_disjoint := by
    have key : Disjoint (northChart.symm '' Metric.closedBall 0 1)
        (farChart.symm '' Metric.closedBall 0 1) := by
      rw [Set.disjoint_left]
      intro x hA hB
      rw [mem_symm_image_iff _ northChart_target, mem_closedBall_zero_iff] at hA
      rw [mem_symm_image_iff _ farChart_target, farChart_source, mem_closedBall_zero_iff,
        farChart_apply, norm_mul, Complex.norm_two] at hB
      have := norm_mul_norm x hA.1 hB.1
      nlinarith [norm_nonneg (northChart x), norm_nonneg (southChart x)]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact key
    · exact key.symm
    · exact (hij rfl).elim

lemma mem_annulusCoords_surface_iff (x : RiemannSphere) :
    x ∈ annulusCoords.surface ↔
      x ∈ northChart.source ∧ 1 ≤ ‖northChart x‖ ∧ ‖northChart x‖ ≤ 2 := by
  change (∀ i : Fin 2, x ∉ (![northChart, farChart] i).symm '' Metric.ball 0 1) ↔ _
  rw [Fin.forall_fin_two]
  change x ∉ northChart.symm '' Metric.ball 0 1 ∧ x ∉ farChart.symm '' Metric.ball 0 1 ↔ _
  rw [mem_symm_image_iff _ northChart_target, mem_far_iff, mem_ball_zero_iff]
  constructor
  · rintro ⟨hA, hB⟩
    have hn : x ∈ northChart.source := by
      by_contra hn
      obtain ⟨hs, h0⟩ := southChart_eq_zero x hn
      exact hB ⟨hs, by rw [h0, norm_zero]; norm_num⟩
    have h1 : 1 ≤ ‖northChart x‖ := by
      by_contra h
      exact hA ⟨hn, lt_of_not_ge h⟩
    have hs : x ∈ southChart.source := by
      by_contra hs
      have := (northChart_eq_zero x hs).2
      rw [this, norm_zero] at h1
      norm_num at h1
    have hm := norm_mul_norm x hn hs
    have h2 : 1 / 2 ≤ ‖southChart x‖ := by
      by_contra h
      exact hB ⟨hs, lt_of_not_ge h⟩
    refine ⟨hn, h1, ?_⟩
    nlinarith [norm_nonneg (northChart x), norm_nonneg (southChart x)]
  · rintro ⟨hn, h1, h2⟩
    refine ⟨fun h => by linarith [h.2], fun ⟨hs, h⟩ => ?_⟩
    have hm := norm_mul_norm x hn hs
    nlinarith [norm_nonneg (northChart x), norm_nonneg (southChart x)]

lemma mem_standardAnnulus_one (w : ℂ) : w ∈ standardAnnulus 1 ↔ 1 < ‖w‖ ∧ ‖w‖ < 2 := by
  change ‖w‖ ∈ Set.Ioo 1 (1 + 1) ↔ _
  rw [Set.mem_Ioo]
  norm_num

lemma interior_annulusCoords_surface :
    interior annulusCoords.surface =
      {x | x ∈ northChart.source ∧ northChart x ∈ standardAnnulus 1} := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨hn, h1, h2⟩ := (mem_annulusCoords_surface_iff y).mp (interior_subset hy)
    refine ⟨hn, (mem_standardAnnulus_one _).mpr ⟨?_, ?_⟩⟩
    · by_contra h
      have hr : ‖northChart y‖ = 1 := le_antisymm (not_lt.mp h) h1
      have ht : Tendsto (fun t : ℝ => northChart.symm ((t : ℂ) * northChart y)) (𝓝[<] 1)
          (𝓝 y) := by
        have hc : Continuous fun t : ℝ => northChart.symm ((t : ℂ) * northChart y) :=
          continuous_northChart_symm.comp (by fun_prop)
        have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
        simpa [northChart.left_inv hn] using this
      obtain ⟨t, hts, htI⟩ :=
        ((ht.eventually (mem_interior_iff_mem_nhds.mp hy)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
      have := ((mem_annulusCoords_surface_iff _).mp hts).2.1
      rw [northChart.right_inv (mem_univ _), norm_mul, hr, Complex.norm_real,
        Real.norm_of_nonneg htI.1.le] at this
      linarith [htI.2]
    · by_contra h
      have hr : ‖northChart y‖ = 2 := le_antisymm h2 (not_lt.mp h)
      have ht : Tendsto (fun t : ℝ => northChart.symm (((2 - t : ℝ) : ℂ) * northChart y))
          (𝓝[<] 1) (𝓝 y) := by
        have hc : Continuous fun t : ℝ => northChart.symm (((2 - t : ℝ) : ℂ) * northChart y) :=
          continuous_northChart_symm.comp (by fun_prop)
        have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
        norm_num at this
        simpa [northChart.left_inv hn] using this
      obtain ⟨t, hts, htI⟩ :=
        ((ht.eventually (mem_interior_iff_mem_nhds.mp hy)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
      have := ((mem_annulusCoords_surface_iff _).mp hts).2.2
      rw [northChart.right_inv (mem_univ _), norm_mul, hr, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [htI.2])] at this
      linarith [htI.2]
  · apply interior_maximal
    · rintro y ⟨hn, hy⟩
      rw [mem_standardAnnulus_one] at hy
      exact (mem_annulusCoords_surface_iff y).mpr ⟨hn, hy.1.le, hy.2.le⟩
    · exact northChart.isOpen_inter_preimage (standardAnnulus 1).isOpen

def emptyBoundary : OpenClosedBoundary Unit := ⟨0, 0, Fin.elim0, Fin.elim0⟩

def oneClosedBoundary : OpenClosedBoundary Unit := ⟨1, 0, Fin.elim0, Fin.elim0⟩

def annulusSurface : BorderedNodalSurface emptyBoundary oneClosedBoundary where
  numClosed_in_eq_zero := rfl
  carrier := RiemannSphere
  holes := 2
  coords := annulusCoords
  nodes := 0
  node := Fin.elim0
  closedOut := ⟨fun _ => 0, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩
  closedMark _ := 1
  openIn := Fin.elim0
  openOut := Fin.elim0
  label _ := ()
  injective_special := by
    rintro (o | o | ⟨k, -⟩) <;> first | exact o.elim0 | exact k.elim0
  special_not_closed := by
    rintro (o | o | ⟨k, -⟩) <;> first | exact o.elim0 | exact k.elim0
  label_locallyConstant _ _ _ _ := Filter.Eventually.of_forall fun _ => rfl
  label_openIn o := o.elim0
  label_openOut o := o.elim0
  label_node k := k.elim0
  free_boundary x := ⟨1, 1, by rintro ⟨c, hc⟩; exact (by decide : (0 : Fin 2) ≠ 1) hc, by
    rintro ⟨(o | o | ⟨k, -⟩), -⟩ <;> first | exact o.elim0 | exact k.elim0,
    Relation.EqvGen.rel _ _
      (Or.inl (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial))⟩
  stable i _ hj _ := by
    exfalso
    have h0 := hj 0 (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
    have h1 := hj 1 (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
    exact absurd (h0.trans h1.symm) (by decide)

lemma mem_annulusComponent_iff (c : Fin 1) (x : RiemannSphere) :
    x ∈ annulusSurface.annulusComponent c ↔
      x ∈ northChart.source ∧ northChart x ∈ standardAnnulus 1 := by
  change x ∈ interior (connectedComponent (annulusCoords.point 0) ∩ annulusCoords.surface) ↔ _
  rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter, interior_annulusCoords_surface]
  rfl

def annulusFwd (c : Fin 1) (y : annulusSurface.annulusComponent c) : standardAnnulus 1 :=
  ⟨northChart y.1, ((mem_annulusComponent_iff c y.1).mp y.2).2⟩

def annulusBwd (c : Fin 1) (z : standardAnnulus 1) : annulusSurface.annulusComponent c :=
  ⟨northChart.symm z.1, (mem_annulusComponent_iff c _).mpr
    ⟨northChart.map_target (mem_univ _), by rw [northChart.right_inv (mem_univ _)]; exact z.2⟩⟩

lemma contMDiff_annulusFwd (c : Fin 1) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (annulusFwd c) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  intro y
  have hy := ((mem_annulusComponent_iff c y.1).mp y.2).1
  exact contMDiffAt_subtype_iff.mpr (((contMDiffOn_of_mem_maximalAtlas northChart_mem).contMDiffAt
    (northChart.open_source.mem_nhds hy)).of_le le_top)

lemma contMDiff_annulusBwd (c : Fin 1) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (annulusBwd c) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  intro z
  exact contMDiffAt_subtype_iff.mpr
    (((contMDiffOn_symm_of_mem_maximalAtlas northChart_mem).contMDiffAt
      (by rw [northChart_target]; exact univ_mem)).of_le le_top)

def annulusChart (c : Fin 1) :
    RiemannSurface.Biholomorph (annulusSurface.annulusComponent c) (standardAnnulus 1) where
  toFun := annulusFwd c
  invFun := annulusBwd c
  left_inv y := Subtype.ext (northChart.left_inv ((mem_annulusComponent_iff c y.1).mp y.2).1)
  right_inv z := Subtype.ext (northChart.right_inv (mem_univ _))
  mdifferentiable_toFun := (contMDiff_annulusFwd c).mdifferentiable (by simp)
  mdifferentiable_invFun := (contMDiff_annulusBwd c).mdifferentiable (by simp)

def annulusCuts : annulusSurface.AnnulusCuts where
  chart := annulusChart
  tendsto_symm c := by
    have h : annulusSurface.coords.boundaryParam (annulusSurface.closedOut c)
        (annulusSurface.closedMark c) = northChart.symm 1 := by
      change northChart.symm ((1 : Circle) : ℂ)⁻¹ = _
      simp
    rw [h]
    exact (continuous_northChart_symm.tendsto 1).comp tendsto_comap

end QT.Witnesses.AlgebraicTopology.TQFT.TCFT.ModuliSpace
