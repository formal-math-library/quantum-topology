import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.PositiveNormal
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Bands
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.Thickening

/-!
# Bands along disjoint simple closed curves of an oriented surface

Disjoint simple closed curves on an oriented surface have disjoint embedded bands with the curves
in the middle. The longitudes of a band are isotopic to its curve, and a homeomorphism of the
surface carries each onto the curve, so they bound discs only if the curve does.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Module

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- A simple closed curve on an oriented surface has a periodic smooth field transverse to it. -/
theorem SimpleClosedCurve.exists_transverseField (hE : finrank ℝ E = 2)
    (o : ManifoldOrientation I F) (γ : SimpleClosedCurve I F) :
    ∃ ν : ℝ → TangentBundle I F, ContMDiff 𝓘(ℝ) I.tangent ∞ ν ∧ Periodic ν 1 ∧
      (∀ t, (ν t).proj = γ t) ∧
      ∀ t, LinearIndependent ℝ ![curveVelocity I (fun u => (ν u).proj) t, (ν t).2] := by
  have hE3 : finrank ℝ (E × ℝ) = 3 := by rw [finrank_prod, hE, finrank_self]
  have hb := γ.flatLift.isFramedLinkBand
  obtain ⟨q, hq, hqper, hqp, hpos⟩ := Skein.exists_positive_normal hE3 (Skein.thickeningOrientation o)
    (b := γ.flatBand) (hb.smooth (0 : Fin 1)) (hb.periodic (0 : Fin 1))
    (hb.independent (0 : Fin 1))
  let ν : ℝ → TangentBundle I F := fun t =>
    (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval (q t)).1
  have hν : ContMDiff 𝓘(ℝ) I.tangent ∞ ν :=
    contMDiff_fst.comp (contMDiff_equivTangentBundleProd.comp hq)
  have hproj : ∀ t, (ν t).proj = γ t := fun t => congrArg Prod.fst (hqp t)
  refine ⟨ν, hν, fun t => congrArg (fun p => (equivTangentBundleProd I F 𝓘(ℝ)
    openUnitInterval p).1) (hqper t), hproj, fun t => ?_⟩
  obtain ⟨f, -, -, hf⟩ := hpos t
  set v : E × ℝ := curveVelocity (I.prod 𝓘(ℝ)) (fun u => (γ.flatBand u).proj) t with hv
  have hv1 : v = ((γ.velocity t : E), (0 : ℝ)) := by
    show mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) (fun u => (γ u, middleHeight)) t (1 : ℝ) = _
    rw [mfderiv_prodMk (γ.contMDiff_toFun.mdifferentiableAt (by simp))
      mdifferentiableAt_const, mfderiv_const]
    rfl
  have hvel : (curveVelocity I (fun u => (ν u).proj) t : E) = γ.velocity t := by
    rw [show (fun u => (ν u).proj) = γ.toFun from funext hproj]
    rfl
  set w : E × ℝ := (q t).2
  have hind : LinearIndependent ℝ (M := E × ℝ) ![v, ((0 : E), (1 : ℝ)), w] :=
    (Skein.linearIndependent_triple_iff (E := E × ℝ) hE3).1
      (by_contra fun hn => hf.ne' (AlternatingMap.map_linearDependent f _ hn))
  show LinearIndependent ℝ (M := E) ![(curveVelocity I (fun u => (ν u).proj) t : E), w.1]
  rw [hvel, LinearIndependent.pair_iff]
  intro a c hac
  have h := Fintype.linearIndependent_iff.1 hind ![a, -(c * w.2), c] (by
    rw [Fin.sum_univ_three, hv1]
    refine Prod.ext ?_ ?_
    · simpa using hac
    · simp)
  exact ⟨h 0, h 2⟩

variable [I.Boundaryless] [T2Space F]

/-- Disjoint simple closed curves on an oriented surface have disjoint embedded bands. -/
theorem exists_curveBands (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F) {n : ℕ}
    (c : Fin n → SimpleClosedCurve I F)
    (hd : Pairwise fun i j => Disjoint (c i).range (c j).range) :
    ∃ (e : Fin n → ℝ × ℝ → F) (δ : ℝ), 0 < δ ∧ (∀ i, IsSmoothBand I (e i) δ) ∧
      (∀ i j t t' s s', |s| ≤ δ → |s'| ≤ δ → e i (t, s) = e j (t', s') → i = j) ∧
      ∀ i t, e i (t, 0) = c i t := by
  choose ν hν hνper hνp hνind using fun i => (c i).exists_transverseField hE o
  let K : FramedLink I F :=
    { numComponents := n
      band := ν
      isFramedLinkBand :=
        ⟨hν, hνper, fun i j s t h => by
          rw [hνp, hνp] at h
          obtain rfl : i = j := by
            by_contra hij
            exact Set.disjoint_left.1 (hd hij) ⟨s, rfl⟩ ⟨t, h.symm⟩
          exact ⟨rfl, (c i).injective_mod s t h⟩, hνind⟩ }
  obtain ⟨e, δ, hδ, he, hdis, hK⟩ := K.exists_bands
  exact ⟨e, δ, hδ, he, hdis,
    fun i t => (congrArg Bundle.TotalSpace.proj (hK i t)).symm.trans (hνp i t)⟩

namespace IsSmoothBand

variable {e : ℝ × ℝ → F} {δ : ℝ} (h : IsSmoothBand I e δ)

/-- A longitude of a band as a simple closed curve. -/
def longitudeCurve {s : ℝ} (hs : |s| ≤ δ) : SimpleClosedCurve I F where
  toFun t := e (t, s)
  contMDiff_toFun := h.smooth.comp (contDiff_id.prodMk contDiff_const).contMDiff
  periodic := h.periodic s
  injective_mod _ _ hst := (h.injective _ _ s s hs hs hst).2
  immersion t h0 := by
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u => e (u, s)) t
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t, s)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod 0)) :=
      ((h.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).comp t
        (((hasFDerivAt_id t).prodMk (hasFDerivAt_const s t)).hasMFDerivAt)
    rw [hc.mfderiv] at h0
    have := h.immersion t s hs (h0.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst this)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [I.Boundaryless] [T2Space F] in
@[simp] lemma longitudeCurve_apply {s : ℝ} (hs : |s| ≤ δ) (t : ℝ) :
    h.longitudeCurve hs t = e (t, s) := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [I.Boundaryless] [T2Space F] in
/-- Any two longitudes of a band are isotopic. -/
theorem isIsotopic_longitudeCurve {s s' : ℝ} (hs : |s| ≤ δ) (hs' : |s'| ≤ δ) :
    (h.longitudeCurve hs).IsIsotopic (h.longitudeCurve hs') := by
  set σ : ℝ → ℝ := fun u => s + Real.smoothTransition u * (s' - s) with hσ
  have hmem : ∀ u, |σ u| ≤ δ := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rw [abs_le] at hs hs' ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hs'.1 h0,
      mul_le_mul_of_nonneg_left hs'.2 h0, mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 h1)]
  refine ⟨fun u => h.longitudeCurve (hmem u), ?_, ?_, ?_⟩
  · exact h.smooth.comp (contMDiff_snd.prodMk_space (contMDiff_const.add
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul contMDiff_const)))
  · funext t
    simp [hσ, longitudeCurve]
  · simp [hσ, longitudeCurve, SimpleClosedCurve.range]

/-- The piecewise linear bijection of `[-δ, δ]` fixing the ends that sends `a` to `b`. -/
private def bend (δ a b x : ℝ) : ℝ :=
  if x ≤ a then -δ + (x + δ) * ((b + δ) / (a + δ)) else δ - (δ - x) * ((δ - b) / (δ - a))

private lemma continuous_bend {δ a b : ℝ} (ha : |a| < δ) : Continuous (bend δ a b) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx => ?_
  have hx' : x = a := hx
  subst hx'
  field_simp [(by linarith : x + δ ≠ 0), (by linarith : δ - x ≠ 0)]
  ring

private lemma bend_mem {δ a b x : ℝ} (ha : |a| < δ) (hb : |b| < δ) (hx : |x| ≤ δ) :
    |bend δ a b x| ≤ δ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  obtain ⟨h3, h4⟩ := abs_lt.1 hb
  obtain ⟨h5, h6⟩ := abs_le.1 hx
  rw [abs_le]
  unfold bend
  split_ifs with hxa
  · have hr : (x + δ) * ((b + δ) / (a + δ)) ≤ b + δ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    have hr0 : 0 ≤ (x + δ) * ((b + δ) / (a + δ)) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
    constructor <;> linarith
  · have hr : (δ - x) * ((δ - b) / (δ - a)) ≤ δ - b := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    have hr0 : 0 ≤ (δ - x) * ((δ - b) / (δ - a)) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
    constructor <;> linarith

private lemma bend_ends {δ a b : ℝ} (ha : |a| < δ) :
    bend δ a b (-δ) = -δ ∧ bend δ a b δ = δ ∧ bend δ a b a = b := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  refine ⟨?_, ?_, ?_⟩ <;> unfold bend
  · rw [if_pos h1.le]; ring
  · rw [if_neg h2.not_ge]; ring
  · rw [if_pos le_rfl, mul_div_cancel₀ _ (by linarith)]; ring

private lemma bend_bend {δ a b x : ℝ} (ha : |a| < δ) (hb : |b| < δ) (hx : |x| ≤ δ) :
    bend δ b a (bend δ a b x) = x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  obtain ⟨h3, h4⟩ := abs_lt.1 hb
  obtain ⟨h5, h6⟩ := abs_le.1 hx
  unfold bend
  by_cases hxa : x ≤ a
  · rw [if_pos hxa]
    have hle : -δ + (x + δ) * ((b + δ) / (a + δ)) ≤ b := by
      have : (x + δ) * ((b + δ) / (a + δ)) ≤ b + δ := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      linarith
    rw [if_pos hle]
    field_simp [(by linarith : a + δ ≠ 0), (by linarith : b + δ ≠ 0)]
    ring
  · rw [if_neg hxa]
    have hgt : ¬δ - (δ - x) * ((δ - b) / (δ - a)) ≤ b := by
      have : (δ - x) * ((δ - b) / (δ - a)) < δ - b := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [lt_of_not_ge hxa]
      linarith
    rw [if_neg hgt]
    field_simp [(by linarith : δ - a ≠ 0), (by linarith : δ - b ≠ 0)]
    ring

include h in
omit [IsManifold I ∞ F] [I.Boundaryless] in
/-- Two mutually inverse maps of the strip that commute with the deck translation and fix the
edges give a homeomorphism of the surface that fixes everything outside the band. -/
theorem exists_homeomorph_band (hE : finrank ℝ E = 2) {L L' : ℝ × ℝ → ℝ × ℝ}
    (hL : Continuous L) (hL' : Continuous L')
    (hstrip : ∀ p, |p.2| ≤ δ → |(L p).2| ≤ δ ∧ |(L' p).2| ≤ δ)
    (hinv : ∀ p, |p.2| ≤ δ → L' (L p) = p ∧ L (L' p) = p)
    (hdeck : ∀ p (k : ℤ), L (p + ((k : ℝ), 0)) = L p + ((k : ℝ), 0) ∧
      L' (p + ((k : ℝ), 0)) = L' p + ((k : ℝ), 0))
    (hedge : ∀ p, |p.2| = δ → L p = p ∧ L' p = p) :
    ∃ f : F ≃ₜ F, (∀ p, |p.2| ≤ δ → f (e p) = e (L p)) ∧
      ∀ y, (∀ p, |p.2| ≤ δ → e p ≠ y) → f y = y := by
  classical
  have hec : Continuous e := h.smooth.continuous
  let K : Set F := e '' (Icc 0 1 ×ˢ Icc (-δ) δ)
  have hK : IsClosed K := ((isCompact_Icc.prod isCompact_Icc).image hec).isClosed
  have hKmem : ∀ t s, |s| ≤ δ → e (t, s) ∈ K := fun t s hs => by
    refine ⟨(Int.fract t, s), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, abs_le.1 hs⟩, ?_⟩
    rw [show Int.fract t = t - (⌊t⌋ : ℤ) * (1 : ℝ) by rw [mul_one]; rfl]
    exact (h.periodic s).sub_int_mul_eq ⌊t⌋
  -- the open band
  let W : Set F := e '' (univ ×ˢ Ioo (-δ) δ)
  have hW : IsOpen W := by
    let V : TopologicalSpace.Opens (ℝ × ℝ) :=
      ⟨univ ×ˢ Ioo (-δ) δ, isOpen_univ.prod isOpen_Ioo⟩
    have hv : ∀ p ∈ (V : Set (ℝ × ℝ)), Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I e p) := fun p hp => by
      have hinj := h.immersion p.1 p.2 (abs_lt.2 hp.2).le
      refine ⟨hinj, ?_⟩
      have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :=
        inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ))
      have : FiniteDimensional ℝ (TangentSpace I (e p)) := inferInstanceAs (FiniteDimensional ℝ E)
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv 𝓘(ℝ, ℝ × ℝ) I e p).toLinearMap)
        (by rw [show finrank ℝ (TangentSpace I (e p)) = 2 from hE,
              show finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p) = 2 from by
                show finrank ℝ (ℝ × ℝ) = 2; rw [finrank_prod, finrank_self]])).1 hinj
    -- reparametrise the open strip by the plane
    let g : ℝ × ℝ → F := fun q => e (q.1, δ * (2 / Real.pi) * Real.arctan q.2)
    have hδ := h.width_pos
    have hπ := Real.pi_pos
    have hgd : ∀ q : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => (p.1, δ * (2 / Real.pi) * Real.arctan p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((δ * (2 / Real.pi) * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q => by
      refine hasFDerivAt_fst.prodMk ?_
      have := ((Real.hasDerivAt_arctan q.2).const_mul (δ * (2 / Real.pi))).comp_hasFDerivAt q
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
      simp [Function.comp_def] at this ⊢
      exact this
    have himg : ∀ q : ℝ × ℝ, (q.1, δ * (2 / Real.pi) * Real.arctan q.2) ∈ (V : Set (ℝ × ℝ)) :=
      fun q => by
        refine ⟨trivial, ?_, ?_⟩
        · have := Real.neg_pi_div_two_lt_arctan q.2
          calc -δ = δ * (2 / Real.pi) * (-(Real.pi / 2)) := by field_simp
            _ < _ := (mul_lt_mul_iff_of_pos_left (by positivity)).2 this
        · have := Real.arctan_lt_pi_div_two q.2
          calc δ * (2 / Real.pi) * Real.arctan q.2 < δ * (2 / Real.pi) * (Real.pi / 2) :=
                (mul_lt_mul_iff_of_pos_left (by positivity)).2 this
            _ = δ := by field_simp
    have hgopen : IsOpenMap g := by
      refine isOpenMap_of_bijective_mfderiv (I := I) ((h.smooth.of_le (by simp)).comp
        (contDiff_fst.prodMk (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))).contMDiff)
        fun q => ?_
      rw [show g = e ∘ fun p : ℝ × ℝ => (p.1, δ * (2 / Real.pi) * Real.arctan p.2) from rfl,
        mfderiv_comp q (h.smooth.mdifferentiableAt (by simp))
          (hgd q).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (hgd q).fderiv]
      refine (hv _ (himg q)).comp ⟨fun v w hvw => ?_, fun w => ?_⟩
      · have hvw' : ((v.1, δ * (2 / Real.pi) * (1 / (1 + q.2 ^ 2)) * v.2) : ℝ × ℝ)
            = (w.1, δ * (2 / Real.pi) * (1 / (1 + q.2 ^ 2)) * w.2) := hvw
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw'
        exact Prod.ext h1 (mul_left_cancel₀ (by positivity) h2)
      · exact ⟨(w.1, w.2 / (δ * (2 / Real.pi) * (1 / (1 + q.2 ^ 2)))), Prod.ext rfl (by
          show δ * (2 / Real.pi) * (1 / (1 + q.2 ^ 2))
            * (w.2 / (δ * (2 / Real.pi) * (1 / (1 + q.2 ^ 2)))) = w.2
          field_simp)⟩
    have hWg : W = range g := by
      refine Subset.antisymm ?_ (range_subset_iff.2 fun q => ⟨_, himg q, rfl⟩)
      rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
      refine ⟨(t, Real.tan (s / δ * (Real.pi / 2))), congrArg (fun z => e (t, z)) ?_⟩
      rw [Real.arctan_tan]
      · field_simp
      · have : -1 < s / δ := by rw [lt_div_iff₀ hδ]; linarith [hs.1]
        nlinarith
      · have : s / δ < 1 := by rw [div_lt_one hδ]; exact hs.2
        nlinarith
    exact hWg ▸ hgopen.isOpen_range
  let φ : (ℝ × ℝ → ℝ × ℝ) → F → F := fun M y =>
    if hy : ∃ p : ℝ × ℝ, |p.2| ≤ δ ∧ e p = y then e (M hy.choose) else y
  have hval : ∀ M : ℝ × ℝ → ℝ × ℝ, (∀ p (k : ℤ), M (p + ((k : ℝ), 0)) = M p + ((k : ℝ), 0)) →
      ∀ p, |p.2| ≤ δ → φ M (e p) = e (M p) := by
    intro M hM p hp
    have hy : ∃ q : ℝ × ℝ, |q.2| ≤ δ ∧ e q = e p := ⟨p, hp, rfl⟩
    show (if hy : _ then _ else _) = _
    rw [dif_pos hy]
    obtain ⟨hss, k, hk⟩ := h.injective p.1 hy.choose.1 p.2 hy.choose.2 hp hy.choose_spec.1
      hy.choose_spec.2.symm
    rw [show hy.choose = p + ((k : ℝ), 0) from
      Prod.ext (by rw [Prod.fst_add, hk]) (by rw [Prod.snd_add, add_zero, hss]), hM]
    rw [show M p + ((k : ℝ), 0) = ((M p).1 + (k : ℝ) * 1, (M p).2) from
      Prod.ext (by simp) (by simp)]
    exact (h.periodic (M p).2).int_mul k (M p).1
  have hout : ∀ M y, (∀ p, |p.2| ≤ δ → e p ≠ y) → φ M y = y := fun M y hy =>
    dif_neg fun ⟨p, hp, hpy⟩ => hy p hp hpy
  have hcont : ∀ M : ℝ × ℝ → ℝ × ℝ, Continuous M →
      (∀ p (k : ℤ), M (p + ((k : ℝ), 0)) = M p + ((k : ℝ), 0)) →
      (∀ p, |p.2| = δ → M p = p) → Continuous (φ M) := by
    intro M hM hMdeck hMedge
    have hC : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-δ) δ) := isCompact_Icc.prod isCompact_Icc
    have h1 : ContinuousOn (φ M) K := by
      refine continuousOn_iff_isClosed.2 fun t ht =>
        ⟨e '' (Icc 0 1 ×ˢ Icc (-δ) δ ∩ (φ M ∘ e) ⁻¹' t), ?_, ?_⟩
      · have hc : ContinuousOn (φ M ∘ e) (Icc 0 1 ×ˢ Icc (-δ) δ) :=
          (hec.comp hM).continuousOn.congr fun q hq => hval M hMdeck q (abs_le.2 hq.2)
        exact ((hC.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hC.isClosed ht)
          inter_subset_left).image hec).isClosed
      · refine Subset.antisymm ?_ ?_
        · rintro y ⟨hy, z, hz, rfl⟩
          exact ⟨⟨z, ⟨hz, hy⟩, rfl⟩, z, hz, rfl⟩
        · rintro y ⟨⟨z, ⟨-, hz⟩, rfl⟩, hy⟩
          exact ⟨hz, hy⟩
    have h2 : ContinuousOn (φ M) Wᶜ := by
      refine continuousOn_id.congr fun y hy => ?_
      by_cases hex : ∃ p : ℝ × ℝ, |p.2| ≤ δ ∧ e p = y
      · obtain ⟨p, hp, rfl⟩ := hex
        have hs' : |p.2| = δ := hp.antisymm (not_lt.1 fun hlt =>
          hy ⟨p, ⟨trivial, abs_lt.1 hlt⟩, rfl⟩)
        rw [hval M hMdeck p hp, hMedge p hs']
        rfl
      · exact hout M y fun p hp e' => hex ⟨p, hp, e'⟩
    have huniv : K ∪ Wᶜ = univ := eq_univ_of_forall fun y => by
      by_cases hy : y ∈ W
      · obtain ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩ := hy
        exact .inl (hKmem t s (abs_lt.2 hs).le)
      · exact .inr hy
    exact continuousOn_univ.1 (huniv ▸ h1.union_of_isClosed h2 hK hW.isClosed_compl)
  have key : ∀ M M' : ℝ × ℝ → ℝ × ℝ,
      (∀ p (k : ℤ), M (p + ((k : ℝ), 0)) = M p + ((k : ℝ), 0)) →
      (∀ p (k : ℤ), M' (p + ((k : ℝ), 0)) = M' p + ((k : ℝ), 0)) →
      (∀ p, |p.2| ≤ δ → |(M p).2| ≤ δ) → (∀ p, |p.2| ≤ δ → M' (M p) = p) →
      ∀ y, φ M' (φ M y) = y := by
    intro M M' hM hM' hMs hMM' y
    by_cases hy : ∃ p : ℝ × ℝ, |p.2| ≤ δ ∧ e p = y
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hval M hM p hp, hval M' hM' (M p) (hMs p hp), hMM' p hp]
    · have h' : ∀ p, |p.2| ≤ δ → e p ≠ y := fun p hp e' => hy ⟨p, hp, e'⟩
      rw [hout M y h', hout M' y h']
  exact ⟨⟨⟨φ L, φ L', key L L' (fun p k => (hdeck p k).1) (fun p k => (hdeck p k).2)
      (fun p hp => (hstrip p hp).1) (fun p hp => (hinv p hp).1),
    key L' L (fun p k => (hdeck p k).2) (fun p k => (hdeck p k).1)
      (fun p hp => (hstrip p hp).2) fun p hp => (hinv p hp).2⟩,
    hcont L hL (fun p k => (hdeck p k).1) (fun p hp => (hedge p hp).1),
    hcont L' hL' (fun p k => (hdeck p k).2) fun p hp => (hedge p hp).2⟩,
    hval L fun p k => (hdeck p k).1, hout L⟩

include h in
omit [IsManifold I ∞ F] [I.Boundaryless] in
/-- A homeomorphism of the surface carries one longitude of a band onto any other. -/
theorem exists_homeomorph_image_longitude (hE : finrank ℝ E = 2) {a b : ℝ} (ha : |a| < δ)
    (hb : |b| < δ) :
    ∃ f : F ≃ₜ F, f '' range (fun t => e (t, a)) = range fun t => e (t, b) := by
  have hc : ∀ {a b : ℝ}, |a| < δ → Continuous fun p : ℝ × ℝ => (p.1, bend δ a b p.2) :=
    fun ha => continuous_fst.prodMk ((continuous_bend ha).comp continuous_snd)
  have hedge : ∀ {a b : ℝ}, |a| < δ → ∀ p : ℝ × ℝ, |p.2| = δ → (p.1, bend δ a b p.2) = p := by
    intro a b ha p hp
    refine Prod.ext rfl ?_
    rcases eq_or_eq_neg_of_abs_eq hp with e' | e' <;> show bend δ a b p.2 = p.2 <;> rw [e']
    · exact (bend_ends ha).2.1
    · exact (bend_ends ha).1
  obtain ⟨f, hf, -⟩ := h.exists_homeomorph_band hE (hc (b := b) ha) (hc (b := a) hb)
    (fun p hp => ⟨bend_mem ha hb hp, bend_mem hb ha hp⟩)
    (fun p hp => ⟨Prod.ext rfl (bend_bend ha hb hp), Prod.ext rfl (bend_bend hb ha hp)⟩)
    (fun p k => ⟨by simp, by simp⟩) fun p hp => ⟨hedge ha p hp, hedge hb p hp⟩
  refine ⟨f, (range_comp f _).symm.trans (congrArg range (funext fun t => ?_))⟩
  show f (e (t, a)) = e (t, b)
  rw [hf (t, a) ha.le]
  show e (t, bend δ a b a) = e (t, b)
  rw [(bend_ends ha).2.2]

end IsSmoothBand

omit [IsManifold I ∞ F] [I.Boundaryless] in
/-- A longitude of a band bounds a disc only if the middle of the band does. -/
theorem IsSmoothBand.boundsDisc_of_boundsDisc_longitudeCurve {e : ℝ × ℝ → F} {δ : ℝ}
    (h : IsSmoothBand I e δ) (hE : finrank ℝ E = 2) {γ : SimpleClosedCurve I F}
    (hγ : ∀ t, e (t, 0) = γ t) {s : ℝ} (hs : |s| < δ)
    (hd : (h.longitudeCurve hs.le).BoundsDisc) : γ.BoundsDisc := by
  obtain ⟨f, hf, hfb⟩ := hd
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_image_longitude hE hs
    (show |(0 : ℝ)| < δ by rw [abs_zero]; exact h.width_pos)
  refine ⟨φ ∘ f, φ.isEmbedding.comp hf, ?_⟩
  rw [image_comp, hfb]
  exact hφ.trans (congrArg range (funext hγ))

end Canon

end
