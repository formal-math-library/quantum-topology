import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Canon.Other.Proofs.Lemmas.Topology.LoopSign
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The mod two grading of the skein module by a map to the circle

For a map `π` from the manifold to the circle, the parity of the total winding of a link under `π`
is unchanged by isotopy and by both skein relations. So at a parameter with `A + A⁻¹ = 1` the
sign of this parity is a linear form on the skein module.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Skein

variable {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

theorem IsPositiveEmbedding.bijective_mfderiv (hφ : IsPositiveEmbedding o φ)
    (p : EuclideanSpace ℝ (Fin 3)) : Function.Bijective (mfderiv (𝓡 3) I φ p) := by
  obtain ⟨-, -, h, hpos⟩ := hφ
  obtain ⟨f, -, -, hfv⟩ := hpos p
  have hli : LinearIndependent ℝ fun i =>
      differential (𝓡 3) I φ p (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) := by
    by_contra hdep
    exact hfv.ne' (f.map_linearDependent _ hdep)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := differential (𝓡 3) I φ p
  have hsurj : Function.Surjective D := by
    have htop := hli.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
    intro y
    have hy : y ∈ LinearMap.range D.toLinearMap := by
      have : (⊤ : Submodule ℝ E) ≤ LinearMap.range D.toLinearMap := by
        rw [← htop, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      exact this Submodule.mem_top
    exact hy
  exact ⟨(D.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [h])).2 hsurj,
    hsurj⟩

/-- A curve through the image of a positive embedding has a differentiable preimage. -/
theorem IsPositiveEmbedding.differentiableAt_comp_left_inverse (hφ : IsPositiveEmbedding o φ)
    {c : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) I c t) (hu : ContinuousAt u t)
    (hcu : ∀ᶠ s in 𝓝 t, φ (u s) = c s) : DifferentiableAt ℝ u t := by
  set p := u t
  have hp : φ p = c t := hcu.self_of_nhds
  set e := extChartAt I (φ p)
  have hh : ContDiffAt ℝ 1 (e ∘ φ) p :=
    ((contMDiffAt_extChartAt (x := φ p)).comp p ((hφ.2.1 p).of_le (by simp))).contDiffAt
  have hd : mfderiv (𝓡 3) I φ p = fderiv ℝ (e ∘ φ) p := by
    rw [((hφ.2.1 p).mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, e]
    rfl
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ φ) p).toLinearMap
      (by have h := hφ.bijective_mfderiv p; rw [hd] at h; exact h)).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt (e ∘ φ) (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) p :=
    hh.hasStrictFDerivAt' (hh.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hce : ContMDiffAt I 𝓘(ℝ, E) 1 e (c t) := hp ▸ contMDiffAt_extChartAt
  have hec : DifferentiableAt ℝ (e ∘ c) t :=
    mdifferentiableAt_iff_differentiableAt.1 ((hce.mdifferentiableAt one_ne_zero).comp t hc)
  have hin : DifferentiableAt ℝ (hs.localInverse (e ∘ φ) L p) ((e ∘ c) t) := by
    rw [Function.comp_apply, ← hp]
    exact hs.to_localInverse.hasFDerivAt.differentiableAt
  refine (hin.comp t hec).congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually hs.eventually_left_inverse, hcu] with s h1 h2
  rw [Function.comp_apply, Function.comp_apply, ← h2]
  exact h1.symm

end Skein

namespace FramedLink

/-- The sign of the total winding of a link under a map to the circle. -/
def windingSign (π : M → Circle) (L : FramedLink I M) : ℤˣ :=
  ∏ i, loopSign fun t => π (L.curve i t)

variable {π : M → Circle}

omit [FiniteDimensional ℝ E] in
theorem windingSign_of_isotopyStep (hπ : Continuous π) {L L' : FramedLink I M}
    (h : IsotopyStep L L') : windingSign π L = windingSign π L' := by
  obtain ⟨e, r, Φ, hΦ, hfam, h0, h1⟩ := h
  refine Fintype.prod_equiv e _ _ fun i => ?_
  have hG : Continuous fun p : ℝ × ℝ => π (Φ i p).proj :=
    hπ.comp ((FiberBundle.continuous_proj E _).comp (hΦ i).continuous)
  have hh := loopSign_eq_of_homotopy hG
    (fun s t => congrArg (fun v : TangentBundle I M => π v.proj) ((hfam s).periodic i t)) 0 1
  simp only [h0, h1] at hh
  refine hh.trans ?_
  cases r i
  · rfl
  · exact loopSign_comp_neg (hπ.comp (L'.isFramedLinkBand.contMDiff_proj (e i)).continuous)
      fun t => congrArg (fun v : TangentBundle I M => π v.proj)
          (L'.isFramedLinkBand.periodic (e i) t)

omit [FiniteDimensional ℝ E] in
/-- The winding sign is an invariant of isotopy. -/
theorem windingSign_eq_of_isIsotopic (hπ : Continuous π) {L L' : FramedLink I M}
    (h : L.IsIsotopic L') : L.windingSign π = L'.windingSign π := by
  induction h with
  | rel _ _ h => exact windingSign_of_isotopyStep hπ h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit [FiniteDimensional ℝ E] in
/-- The winding sign of a union is the product of the winding signs. -/
theorem windingSign_union (π : M → Circle) (L L' : FramedLink I M)
    (h : Disjoint L.image L'.image) :
    (L.union L' h).windingSign π = L.windingSign π * L'.windingSign π := by
  show ∏ i : Fin (L.numComponents + L'.numComponents),
    loopSign (fun t => π ((Fin.append L.band L'.band i t).proj)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The winding sign is `(-1)` to the number of points of the link over a regular value. -/
theorem windingSign_eq_neg_one_pow_ncard (L : FramedLink I M) {π : M → Circle}
    (hd : ∀ i, Differentiable ℝ fun t => (π (L.curve i t) : ℂ)) {c : Circle}
    (hreg : ∀ i t, π (L.curve i t) = c → deriv (fun s => (π (L.curve i s) : ℂ)) t ≠ 0) :
    windingSign π L = (-1) ^ (L.image ∩ π ⁻¹' {c}).ncard := by
  have hper : ∀ i, Function.Periodic (L.curve i) 1 := fun i t =>
    congrArg Bundle.TotalSpace.proj (L.isFramedLinkBand.periodic i t)
  have hex : ∀ i, ∃ a, π (L.curve i a) ≠ c := fun i => by
    by_contra hall
    push Not at hall
    exact hreg i 0 (hall 0) (by simp [show (fun s => (π (L.curve i s) : ℂ)) = fun _ => (c : ℂ) from
      funext fun s => by rw [hall s]])
  choose a ha using hex
  let Z : Fin L.numComponents → Set ℝ := fun i =>
    {t ∈ Ioo (a i) (a i + 1) | π (L.curve i t) = c}
  have hZ := fun i => loopSign_eq_neg_one_pow_ncard (g := fun t => π (L.curve i t)) (hd i)
    (fun t => congrArg π (hper i t)) (ha i) (hreg i)
  have hset : L.image ∩ π ⁻¹' {c} = ⋃ i, L.curve i '' Z i := by
    ext x
    simp only [image_eq_iUnion, mem_inter_iff, mem_iUnion, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, t, rfl⟩, hx⟩
      obtain ⟨y, hy, he⟩ := (hper i).exists_mem_Ico one_pos t (a i)
      refine ⟨i, y, ⟨⟨hy.1.lt_of_ne fun hay => ha i ?_, hy.2⟩, by rw [← he, hx]⟩, he.symm⟩
      rw [hay, ← he, hx]
    · rintro ⟨i, t, ⟨-, ht⟩, rfl⟩
      exact ⟨⟨i, t, rfl⟩, ht⟩
  have hinj : ∀ i, InjOn (L.curve i) (Z i) := fun i s hs t ht hst => by
    obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i s t hst
    have h1 : (-1 : ℝ) < k := by linarith [hs.1.2, ht.1.1]
    have h2 : (k : ℝ) < 1 := by linarith [hs.1.1, ht.1.2]
    have h1' : -1 < k := mod_cast h1
    have h2' : k < 1 := mod_cast h2
    obtain rfl : k = 0 := by omega
    simpa using hk.symm
  rw [hset, ncard_iUnion_of_finite (fun i => (hZ i).1.image _) fun i j hij =>
    (L.disjoint_range_curve hij).mono (image_subset_range _ _) (image_subset_range _ _),
    finsum_eq_sum_of_fintype, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [(hinj i).ncard_image]; exact (hZ i).2

variable [T2Space M] {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {K : Set (TangentBundle I M)} {S S' : Set (EuclideanSpace ℝ (Fin 3))}

/-- A map to the circle can be deformed to be one on the cube of a local model, keeping it
differentiable along differentiable curves. -/
theorem exists_deformation (hφ : Skein.IsPositiveEmbedding o φ)
    (hπ : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (π x : ℂ)) :
    ∃ ψ : M → ℝ, Continuous ψ ∧ (∀ p ∈ Skein.modelBox, Circle.exp (ψ (φ p)) = π (φ p)) ∧
      ∀ (c : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ) I c t →
        DifferentiableAt ℝ (fun s => ψ (c s)) t := by
  classical
  have hπc : Continuous π := Topology.IsInducing.subtypeVal.continuous_iff.2 hπ.continuous
  obtain ⟨θ, hθ, hl⟩ := exists_continuous_circleExp_lift (hπc.comp hφ.1.continuous)
  have hf : Differentiable ℝ fun x => (π (φ x) : ℂ) :=
    mdifferentiable_iff_differentiable.1 (hπ.comp (hφ.2.1.mdifferentiable (by simp)))
  have hθd : Differentiable ℝ θ := fun x => by
    have hnear : ∀ᶠ y in 𝓝 x, θ y - θ x ∈ Ioo (-Real.pi) Real.pi :=
      (hθ.sub continuous_const).continuousAt.eventually_mem
        (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
    have hlog : DifferentiableAt ℝ Complex.log ((π (φ x) : ℂ) * ((π (φ x) : ℂ))⁻¹) :=
      (Complex.differentiableAt_log (by simp)).restrictScalars ℝ
    have hdiv : DifferentiableAt ℝ (fun y => Complex.log ((π (φ y) : ℂ) / π (φ x))) x := by
      simp only [div_eq_mul_inv]
      exact hlog.comp (f := fun y => (π (φ y) : ℂ) * ((π (φ x) : ℂ))⁻¹) x ((hf x).mul_const _)
    refine (((Complex.imCLM.differentiableAt).comp x hdiv).const_add (θ x)).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with y hy
    have hd : (π (φ y) : ℂ) / π (φ x) = Complex.exp (((θ y - θ x : ℝ) : ℂ) * Complex.I) := by
      have hy' : π (φ y) = Circle.exp (θ y) := (hl y).symm
      have hx' : π (φ x) = Circle.exp (θ x) := (hl x).symm
      rw [hy', hx', Circle.coe_exp, Circle.coe_exp, ← Complex.exp_sub]
      push_cast
      rw [sub_mul]
    simp only [Function.comp_apply, Complex.imCLM_apply]
    rw [hd, Complex.log_exp (by simpa using hy.1) (by simpa using hy.2.le)]
    simp
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨2, 3, by norm_num, by norm_num⟩
  let ψ : M → ℝ := Function.extend φ (fun p => χ p * θ p) 0
  have happ : ∀ p, ψ (φ p) = χ p * θ p := hφ.1.injective.extend_apply _ _
  let C : Set M := φ '' Metric.closedBall 0 3
  have hC : IsClosed C := ((isCompact_closedBall _ _).image hφ.1.continuous).isClosed
  have hzero : ∀ x ∉ C, ψ x = 0 := fun x hx => by
    by_cases h : ∃ p, φ p = x
    · obtain ⟨p, rfl⟩ := h
      rw [happ, χ.zero_of_le_dist (le_of_lt ?_), zero_mul]
      exact not_le.1 fun hle => hx ⟨p, Metric.mem_closedBall.2 hle, rfl⟩
    · simp only [ψ, Function.extend_apply' _ _ _ h, Pi.zero_apply]
  refine ⟨ψ, continuous_iff_continuousAt.2 fun x => ?_, fun p hp => ?_, fun c t hc => ?_⟩
  · by_cases hx : x ∈ C
    · obtain ⟨p, -, rfl⟩ := hx
      refine (hφ.1.continuousAt_iff (g := ψ)).1 ?_
      simp only [Function.comp_def, happ]
      exact (χ.continuous.mul hθ).continuousAt
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (eventually_of_mem (hC.isOpen_compl.mem_nhds hx) fun y hy => (hzero y hy).symm)
  · have hball : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
        Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2), Fin.sum_univ_three]
      have := fun i => (sq_abs (p i)).symm.trans_le
        (pow_le_one₀ (abs_nonneg (p i)) (hp i).le (n := 2))
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [this 0, this 1, this 2]
    rw [happ, χ.one_of_mem_closedBall hball, one_mul, hl]
    rfl
  · by_cases hx : c t ∈ C
    · obtain ⟨p, -, hp⟩ := hx
      have hev : ∀ᶠ s in 𝓝 t, c s ∈ range φ :=
        hc.continuousAt.eventually_mem (hφ.1.isOpen_range.mem_nhds ⟨p, hp⟩)
      let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => Function.invFun φ (c s)
      have hcu : ∀ᶠ s in 𝓝 t, φ (u s) = c s := hev.mono fun s hs => Function.invFun_eq hs
      have hu : ContinuousAt u t :=
        hφ.1.isInducing.continuousAt_iff.2 (hc.continuousAt.congr (hcu.mono fun s hs => hs.symm))
      have hud := hφ.differentiableAt_comp_left_inverse hc hu hcu
      exact (((χ.contDiff (n := 1)).differentiable one_ne_zero).mul hθd (u t) |>.comp t
        hud).congr_of_eventuallyEq (hcu.mono fun s hs => by
          show ψ (c s) = _
          rw [← hs, happ]; rfl)
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (hc.continuousAt.eventually_mem (hC.isOpen_compl.mem_nhds hx) |>.mono fun s hs =>
          hzero _ hs)

/-- Links with the same points outside the cube of positive coordinates have the same winding
sign. -/
theorem windingSign_eq_of_sdiff_eq (hφ : Skein.IsPositiveEmbedding o φ)
    (hπ : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (π x : ℂ)) {L L' : FramedLink I M}
    (hout : L.image \ φ '' Skein.modelBox = L'.image \ φ '' Skein.modelBox) :
    windingSign π L = windingSign π L' := by
  obtain ⟨ψ, hψ, hbox, hψd⟩ := exists_deformation hφ hπ
  have hπc : Continuous π := Topology.IsInducing.subtypeVal.continuous_iff.2 hπ.continuous
  let π' : M → Circle := fun x => π x * Circle.exp (-ψ x)
  have hone : ∀ p ∈ Skein.modelBox, π' (φ p) = 1 := fun p hp => by
    simp only [π']
    rw [← hbox p hp, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
  have hcurve : ∀ (N : FramedLink I M) i, MDifferentiable 𝓘(ℝ) I (N.curve i) := fun N i =>
    (N.isFramedLinkBand.contMDiff_proj i).mdifferentiable (by simp)
  have hd : ∀ (N : FramedLink I M) i, Differentiable ℝ fun t => (π' (N.curve i t) : ℂ) := by
    intro N i t
    simp only [π', Circle.coe_mul, Circle.coe_exp]
    exact (mdifferentiableAt_iff_differentiableAt.1 ((hπ _).comp t (hcurve N i t))).mul
      ((((hψd _ t (hcurve N i t)).neg).hasDerivAt.ofReal_comp.mul_const
        Complex.I).cexp.differentiableAt)
  have hsame : ∀ N : FramedLink I M, windingSign π N = windingSign π' N := fun N => by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc := (hcurve N i).continuous
    have h := loopSign_eq_of_homotopy
      (G := fun p : ℝ × ℝ => π (N.curve i p.2) * Circle.exp (-(p.1 * ψ (N.curve i p.2))))
      (by fun_prop) (fun s t => by
        have := congrArg Bundle.TotalSpace.proj (N.isFramedLinkBand.periodic i t)
        simp only [curve, this]) 0 1
    simpa [π'] using h
  obtain ⟨c, hc1, hc⟩ := exists_common_regular_value
    (ι := Fin L.numComponents ⊕ Fin L'.numComponents)
    (Sum.elim (fun i t => π' (L.curve i t)) fun i t => π' (L'.curve i t))
    (by rintro (i | i); exacts [hd L i, hd L' i])
    (by
      rintro (i | i) t
      · exact congrArg (fun v : TangentBundle I M => π' v.proj) (L.isFramedLinkBand.periodic i t)
      · exact congrArg (fun v : TangentBundle I M => π' v.proj) (L'.isFramedLinkBand.periodic i t))
  have hbox : ∀ N : FramedLink I M,
      N.image ∩ π' ⁻¹' {c} = (N.image \ φ '' Skein.modelBox) ∩ π' ⁻¹' {c} := fun N => by
    refine subset_antisymm (fun x hx => ⟨⟨hx.1, ?_⟩, hx.2⟩) fun x hx => ⟨hx.1.1, hx.2⟩
    rintro ⟨p, hp, rfl⟩
    exact hc1 (Eq.trans (mem_singleton_iff.1 hx.2).symm (hone p hp))
  rw [hsame L, hsame L',
    windingSign_eq_neg_one_pow_ncard L (hd L) (fun i => hc (Sum.inl i)),
    windingSign_eq_neg_one_pow_ncard L' (hd L') (fun i => hc (Sum.inr i)), hbox L, hbox L', hout]

/-- Links that differ only inside the cube of a local model have the same winding sign. -/
theorem windingSign_eq_of_agreesWith (hφ : Skein.IsPositiveEmbedding o φ)
    (hπ : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (π x : ℂ)) {L L' : FramedLink I M}
    (hL : Skein.AgreesWith φ K S L) (hL' : Skein.AgreesWith φ K S' L') :
    windingSign π L = windingSign π L' := by
  have key : ∀ {T : Set (EuclideanSpace ℝ (Fin 3))} {N : FramedLink I M},
      Skein.AgreesWith φ K T N →
        N.image \ φ '' Skein.modelBox = Bundle.TotalSpace.proj '' K := by
    intro T N hN
    rw [FramedLink.image, hN.2, Set.image_union, union_sdiff_distrib, union_eq_left.2,
      hN.1.sdiff_eq_left]
    rintro _ ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hx⟩
    exact absurd (mem_image_of_mem φ hp.2) hx
  exact windingSign_eq_of_sdiff_eq hφ hπ ((key hL).trans (key hL').symm)

end FramedLink

variable [T2Space M]

/-- At a parameter with `A + A⁻¹ = 1`, the linear form on the skein module that takes the sign of
the winding of each link under a map to the circle. -/
def SkeinModule.windingForm (o : ManifoldOrientation I M) {R : Type*} [CommRing R] {A : Rˣ}
    (hA : (A : R) + ↑A⁻¹ = 1) {π : M → Circle}
    (hπ : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (π x : ℂ)) : SkeinModule o R A →ₗ[R] R :=
  lift (fun L => ((L.windingSign π : ℤ) : R))
    (fun L L' h => by
      rw [FramedLink.windingSign_of_isotopyStep
        (Topology.IsInducing.subtypeVal.continuous_iff.2 hπ.continuous) h])
    (fun L LA LB ⟨φ, K, hφ, hL, hLA, hLB⟩ => by
      rw [← FramedLink.windingSign_eq_of_agreesWith hφ hπ hL hLA,
        ← FramedLink.windingSign_eq_of_agreesWith hφ hπ hL hLB, smul_eq_mul, smul_eq_mul,
        ← add_mul, hA, one_mul])
    fun L L' ⟨φ, hφ, hU⟩ => by
      have h0 : Skein.AgreesWith φ L.support ∅ L := ⟨hU.1, by simp [Skein.localPiece]⟩
      rw [FramedLink.windingSign_eq_of_agreesWith hφ hπ h0 hU, smul_eq_mul]
      linear_combination (↑(L'.windingSign π : ℤ) : R) *
        (((A : R) + ↑A⁻¹ + 1) * hA - 2 * A.mul_inv)

theorem SkeinModule.windingForm_mk (o : ManifoldOrientation I M) {R : Type*} [CommRing R] {A : Rˣ}
    (hA : (A : R) + ↑A⁻¹ = 1) {π : M → Circle}
    (hπ : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (π x : ℂ)) (L : FramedLink I M) :
    windingForm o hA hπ (mk o R A L) = ((L.windingSign π : ℤ) : R) :=
  lift_mk ..

end Canon

end
