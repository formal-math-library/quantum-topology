import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BandGluing
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CylinderInversion
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.HalfTurns
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.RimCut
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.TransferredIsotopy

/-!
# The part of a link over a disc as paths in space

A link has spokes at a disc when near the cylinder over the circle it consists of radial segments
at height zero with the vertical vector. Its part over the closed disc is then, in the
coordinates of the window, a finite family of paths of framed points that leave their ends along
the spokes, and of loops.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon

open Skein

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

/-- The shell around the unit cylinder between the radii `exp (-c)` and `exp c`. -/
def shell (c : ℝ) : Set E3 :=
  {q | Real.exp (-(2 * c)) < axisDistSq q ∧ axisDistSq q < Real.exp (2 * c)}

/-- The framed points of a link over the closed unit disc, in the coordinates of the window. -/
def discPart (W : FibreWindow I o p) (T : FramedLink J M) : Set (TangentBundle (𝓡 3) E3) :=
  {z | tangentMap (𝓡 3) J W.space z ∈ T.support ∧ axisDistSq z.proj ≤ 1}

/-- Near the unit cylinder the link consists of the spokes through the points of `Θ`. -/
structure HasSpokes (W : FibreWindow I o p) (c : ℝ) (Θ : Set (ℝ × ℝ)) (T : FramedLink J M) :
    Prop where
  pos : 0 < c
  unit : ∀ θ ∈ Θ, θ.1 ^ 2 + θ.2 ^ 2 = 1
  mem_iff : ∀ z : TangentBundle (𝓡 3) E3, z.proj ∈ shell c →
    (tangentMap (𝓡 3) J W.space z ∈ T.support ↔ ∃ θ ∈ Θ, ∃ τ, z = spokePoint θ τ)

/-- Paths and loops in space that make up a set of framed points of the closed cylinder, the
paths leaving their ends along spokes, one end at each point of `Θ`. -/
structure IsSpokedFamily (S : Set (TangentBundle (𝓡 3) E3)) (Θ : Set (ℝ × ℝ)) {α β : Type}
    (P : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3) (len : α ⊕ β → ℝ) (θ : α × Bool → ℝ × ℝ) : Prop where
  isBandPath : ∀ k, IsBandPath (P k) (len k)
  shadow : ∀ k, ∀ t ∈ Icc 0 (len k), IsShadowBandAt 𝓘(ℝ, ℝ × ℝ) planeProj (P k) t
  lt_one : ∀ k, ∀ t ∈ Ioo 0 (len k), axisDistSq (P k t).proj < 1
  germ : ∀ e, leavingPath P len (.inl e.1, e.2) =ᶠ[𝓝 0] fun τ => spokePoint (θ e) (-τ)
  ends : range θ = Θ
  ends_injective : Injective θ
  loop : ∀ b : β, (fun τ => P (.inr b) (len (.inr b) + τ)) =ᶠ[𝓝 0] P (.inr b)
  loop_lt : ∀ b : β, axisDistSq (P (.inr b) 0).proj < 1
  cover : S = ⋃ k, P k '' Icc 0 (len k)
  inner : ∀ k k', ∀ s ∈ Ioo 0 (len k), ∀ t ∈ Icc 0 (len k'),
    (P k s).proj = (P k' t).proj → k = k' ∧ s = t
  loop_ends : ∀ b k, ∀ t ∈ Icc 0 (len k), (P (.inr b) 0).proj = (P k t).proj →
    k = .inr b ∧ (t = 0 ∨ t = len k)

variable {W : FibreWindow I o p} {c : ℝ} {Θ : Set (ℝ × ℝ)} {T : FramedLink J M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The map of a window has bijective differentials. -/
lemma bijective_mfderiv_space (W : FibreWindow I o p) :
    ∀ q, Bijective (mfderiv (𝓡 3) J W.space q) :=
  W.isPositiveEmbedding.bijective_mfderiv

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A parameter of the component through a point of the rim follows the spoke. -/
theorem HasSpokes.exists_param (h : W.HasSpokes c Θ T) {θ : ℝ × ℝ} (hθ : θ ∈ Θ)
    {i : Fin T.numComponents} {t : ℝ} (ht : T.curve i t = W.space (spokePoint θ 0).proj) :
    ∃ v : ℝ → ℝ, v 0 = t ∧ (∀ᶠ τ in 𝓝 0, ContDiffAt ℝ ∞ v τ) ∧
      (∀ᶠ τ in 𝓝 0, T.band i (v τ) = tangentMap (𝓡 3) J W.space (spokePoint θ τ)) ∧
      deriv (fun u => axisDistSq (W.coord T i u)) t * deriv v 0 = 2 := by
  set γ : ℝ → E3 := fun τ => (spokePoint θ τ).proj
  have hγ : ContDiff ℝ ∞ γ := by
    refine (contDiff_piLp 2).2 fun k => ?_
    fin_cases k <;> simp [γ, spokePoint] <;> fun_prop
  have hγd : ∀ τ, axisDistSq (γ τ) = Real.exp (2 * τ) := fun τ =>
    axisDistSq_spokePoint (h.unit θ hθ)
  have hγ0 : ∀ τ, deriv γ τ ≠ 0 := fun τ h0 => by
    have h1 : HasDerivAt (fun τ => axisDistSq (γ τ)) (fderiv ℝ axisDistSq (γ τ) (deriv γ τ)) τ :=
      ((contDiff_axisDistSq.differentiable (by simp)) (γ τ)).hasFDerivAt.comp_hasDerivAt τ
        ((hγ.differentiable (by simp)) τ).hasDerivAt
    simp only [hγd, h0, map_zero] at h1
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp (2 * τ)) (Real.exp (2 * τ) * (2 * 1)) τ :=
      ((hasDerivAt_id τ).const_mul 2).exp
    have := h1.unique h2
    simp at this
  have hφ := W.isPositiveEmbedding
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), γ τ ∈ shell c := by
    have hc : ContinuousAt (fun τ : ℝ => Real.exp (2 * τ)) 0 := by fun_prop
    filter_upwards [hc.eventually_const_lt (show Real.exp (-(2 * c)) < Real.exp (2 * 0) from
        Real.exp_lt_exp.2 (by linarith [h.pos])),
      hc.eventually_lt_const (show Real.exp (2 * 0) < Real.exp (2 * c) from
        Real.exp_lt_exp.2 (by linarith [h.pos]))] with τ h1 h2
    exact ⟨(hγd τ).symm ▸ h1, (hγd τ).symm ▸ h2⟩
  have hmem : ∀ᶠ τ in 𝓝 (0 : ℝ),
      tangentMap (𝓡 3) J W.space (spokePoint θ τ) ∈ T.support :=
    hev.mono fun τ hτ => (h.mem_iff _ hτ).2 ⟨θ, hθ, τ, rfl⟩
  have hne : ∀ τ, curveVelocity J (W.space ∘ γ) τ ≠ 0 := by
    intro τ
    have := mfderiv_comp τ (hφ.2.1.mdifferentiable (by simp) (γ τ))
      (hγ.contMDiff.mdifferentiable (by simp) τ)
    rw [curveVelocity, this]
    intro h0
    refine hγ0 τ ?_
    have h1 := (W.bijective_mfderiv_space (γ τ)).1 (h0.trans (map_zero _).symm)
    rw [mfderiv_eq_fderiv] at h1
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := γ) (x := τ)).symm.trans h1
  have himage : ∀ᶠ τ in 𝓝 (0 : ℝ), W.space (γ τ) ∈ T.image :=
    hmem.mono fun τ hτ => FramedLink.mem_image_iff.2 (by
      obtain ⟨l, u, e⟩ := mem_iUnion.1 hτ
      exact ⟨l, u, congrArg TotalSpace.proj e⟩)
  obtain ⟨j, v, hv, -, he⟩ := T.exists_local_reparam
    (c := W.space ∘ γ) ((hφ.2.1.comp hγ.contMDiff) 0) (hne 0) himage
  have hvs : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ v τ := by
    filter_upwards [himage.eventually_nhds, (hv.of_le (m := 1) (by simp)).eventually (by simp),
      he.eventually_nhds] with τ hi hvc hee
    obtain ⟨l, u, hu, -, hue⟩ := T.exists_local_reparam
      (c := W.space ∘ γ) ((hφ.2.1.comp hγ.contMDiff) τ) (hne τ) hi
    have hint : ∀ᶠ x in 𝓝 τ, ∃ k : ℤ, v x = u x + k := (hue.and hee).mono fun x hx => by
      obtain ⟨-, k, hk⟩ := T.isFramedLinkBand.injective l j (u x) (v x) (hx.1.trans hx.2.symm)
      exact ⟨k, hk⟩
    refine (hu.add (contDiffAt_const (c := v τ - u τ))).congr_of_eventuallyEq ?_
    filter_upwards [hint, (hvc.continuousAt.sub hu.continuousAt).eventually
      (Metric.ball_mem_nhds _ one_pos)] with x hx hd
    obtain ⟨k, hk⟩ := hx
    obtain ⟨k₀, hk₀⟩ := hint.self_of_nhds
    simp only [Real.dist_eq, Pi.sub_apply] at hd
    have h1 : |((k - k₀ : ℤ) : ℝ)| < 1 := by
      push_cast
      convert hd using 2
      linarith
    have h2 : |k - k₀| < 1 := by exact_mod_cast h1
    have h3 : k = k₀ := by rw [Int.abs_lt_one_iff] at h2; omega
    subst h3
    simp only [hk, hk₀]
    ring
  obtain ⟨rfl, n, hn⟩ := T.isFramedLinkBand.injective i j t (v 0)
    (ht.trans he.self_of_nhds.symm)
  have hper : ∀ x, T.curve i (x + (-n : ℤ)) = T.curve i x := fun x => by
    simpa using (T.periodic_curve i).int_mul (-n) x
  refine ⟨fun τ => v τ + (-n : ℤ), by push_cast; linarith, ?_, ?_, ?_⟩
  · exact hvs.mono fun τ hτ => hτ.add contDiffAt_const
  · filter_upwards [he, hmem] with τ hτ hm
    exact (T.eq_band_of_mem_support hm (j := i) ((hper _).trans hτ).symm).symm
  · have heq : (fun τ => axisDistSq (W.coord T i (v τ + (-n : ℤ)))) =ᶠ[𝓝 0]
        fun τ => Real.exp (2 * τ) := he.mono fun τ hτ => by
      simp only [coord, hper, hτ, comp_apply, leftInverse_invFun hφ.1.injective (γ τ), hγd]
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp (2 * τ)) (Real.exp (2 * 0) * (2 * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).exp
    have hd := h2.congr_of_eventuallyEq heq
    have hv0 : v 0 + (-n : ℤ) = t := by push_cast; linarith
    have hD : DifferentiableAt ℝ (fun u => axisDistSq (W.coord T i u)) t := by
      refine (contDiff_axisDistSq.contDiffAt.comp t (W.contDiffAt_coord T ?_)).differentiableAt
        (by simp)
      rw [ht, W.proj_space]
      exact mem_range_self _
    have hcomp := hD.hasDerivAt.comp_of_eq (0 : ℝ)
      (((hv.differentiableAt (by simp)).add_const ((-n : ℤ) : ℝ)).hasDerivAt) hv0.symm
    have := hcomp.unique hd
    simpa using this

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The points of the rim are the feet of the spokes. -/
theorem HasSpokes.rim_eq (h : W.HasSpokes c Θ T) :
    W.rim T = (fun θ => W.space (spokePoint θ 0).proj) '' Θ := by
  have h1 : Real.exp (-(2 * c)) < 1 := Real.exp_lt_one_iff.2 (by linarith [h.pos])
  have h2 : 1 < Real.exp (2 * c) := Real.one_lt_exp_iff.2 (by linarith [h.pos])
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, q, hq, e⟩
    set z' := tangentMap J (𝓡 3) (invFun W.space) z with hz'
    have hback : tangentMap (𝓡 3) J W.space z' = z :=
      tangentMap_invFun_right W.isPositiveEmbedding.2.1 W.isPositiveEmbedding.1
        W.bijective_mfderiv_space ⟨q, e⟩
    have hq' : z'.proj = q := by
      show invFun W.space z.proj = q
      rw [← e, leftInverse_invFun W.isPositiveEmbedding.1.injective q]
    have hq1 : axisDistSq q = 1 := hq
    obtain ⟨θ, hθ, τ, hτ⟩ :=
      (h.mem_iff z' (by rw [hq']; exact ⟨hq1 ▸ h1, hq1 ▸ h2⟩)).1 (hback ▸ hz)
    have hτ0 : τ = 0 := by
      have hd := axisDistSq_spokePoint (τ := τ) (h.unit θ hθ)
      rw [← hτ, hq', hq1] at hd
      linarith [Real.exp_eq_one_iff _ |>.1 hd.symm]
    refine ⟨θ, hθ, ?_⟩
    show W.space (spokePoint θ 0).proj = z.proj
    rw [← hτ0, ← hτ, hq', e]
  · rintro ⟨θ, hθ, rfl⟩
    have hd := axisDistSq_spokePoint (τ := 0) (h.unit θ hθ)
    rw [mul_zero, Real.exp_zero] at hd
    exact ⟨⟨_, (h.mem_iff (spokePoint θ 0) ⟨hd.symm ▸ h1, hd.symm ▸ h2⟩).2 ⟨θ, hθ, 0, rfl⟩, rfl⟩,
      _, hd, rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- Different spokes have different feet. -/
lemma space_spokePoint_injective : Injective fun θ => W.space (spokePoint θ 0).proj :=
  fun θ θ' e => by
    have := congrArg planeProj (W.isPositiveEmbedding.1.injective e)
    simpa [spokePoint, planeProj, Prod.ext_iff] using this

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A link with spokes crosses the rim transversally. -/
theorem HasSpokes.isTransverseToRim (h : W.HasSpokes c Θ T) : W.IsTransverseToRim T := by
  intro i t ht h0
  obtain ⟨θ, hθ, e⟩ := h.rim_eq.subset ht
  obtain ⟨v, -, -, -, hd⟩ := h.exists_param hθ (e.symm : T.curve i t = _)
  rw [h0, zero_mul] at hd
  norm_num at hd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The band of a link with immersed shadow, in the coordinates of the window. -/
lemma isShadowBandAt_pulled
    (him : ∀ i t, T.shadowVelocity I p i t ≠ 0) {i : Fin T.numComponents} {h : ℝ → ℝ} {t : ℝ}
    (hmem : p (T.curve i (h t)) ∈ range W.base) (hh : ContDiffAt ℝ ∞ h t) (hd : deriv h t ≠ 0) :
    IsShadowBandAt 𝓘(ℝ, ℝ × ℝ) planeProj
      (fun τ => tangentMap J (𝓡 3) (invFun W.space) (T.band i (h τ))) t := by
  have hφ := W.isPositiveEmbedding
  have hbij := W.bijective_mfderiv_space
  have hev : ∀ᶠ u in 𝓝 (h t), p (T.curve i u) ∈ range W.base :=
    ((T.continuous_curve i).continuousAt.eventually_mem
      (hφ.1.isOpen_range.mem_nhds (W.range_space.symm.subset hmem))).mono
      fun u hu => W.range_space.subset hu
  have hr : (T.band i (h t)).proj ∈ range W.space := W.range_space.symm.subset hmem
  have hsm : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞
      (fun τ => tangentMap J (𝓡 3) (invFun W.space) (T.band i (h τ))) t :=
    (contMDiffAt_tangentMap_invFun hφ.2.1 hφ.1 hbij hr).comp t
      ((T.isFramedLinkBand.smooth i (h t)).comp t hh.contMDiffAt)
  refine ⟨IsBandAt.of_tangentMap hφ.2.1 hsm
    (((T.isFramedLinkBand.isBandAt i (h t)).comp hh hd).congr
      ((hh.continuousAt.eventually hev).mono fun τ hτ =>
        tangentMap_invFun_right hφ.2.1 hφ.1 hbij (W.range_space.symm.subset hτ))), ?_⟩
  intro h0
  refine him i (h t) ?_
  set a := W.coord T i
  have ha : ContDiffAt ℝ ∞ a (h t) := W.contDiffAt_coord T hmem
  have hvel : (curveVelocity (𝓡 3) (fun τ => a (h τ)) t : E3) = deriv h t • deriv a (h t) := by
    rw [curveVelocity, mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun τ => a (h τ)) (x := t)).trans
      (((ha.differentiableAt (by simp)).hasDerivAt.scomp t
        (hh.differentiableAt (by simp)).hasDerivAt).deriv)
  replace h0 : planeProj (deriv h t • deriv a (h t)) = 0 := hvel ▸
    (differential_planeProj _ _).symm.trans h0
  have hz : planeProj (deriv a (h t)) = 0 := by
    simp only [planeProj, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, PiLp.smul_apply,
      smul_eq_mul, mul_eq_zero, or_iff_right hd] at h0
    simp only [planeProj, h0.1, h0.2, Prod.mk_zero_zero]
  rw [W.shadowVelocity_eq T hev]
  have hd' : deriv (fun u => planeProj (a u)) (h t) = 0 := by
    rw [← fderiv_apply_one_eq_deriv, show (fun u => planeProj (a u)) = planeProj ∘ a from rfl,
      fderiv_comp (h t) (contDiff_planeProj.differentiable (by simp) _)
        (ha.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
      fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact (differential_planeProj (a (h t)) (deriv a (h t))).trans hz
  erw [hd']
  exact map_zero _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The part over the disc of a link with immersed shadow and spokes is a spoked family, with one
loop for each component over the open disc. -/
theorem HasSpokes.exists_isSpokedFamily (hp : ContMDiff J I ∞ p)
    (him : ∀ i t, T.shadowVelocity I p i t ≠ 0) (h : W.HasSpokes c Θ T) :
    ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (P : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3)
      (len : α ⊕ β → ℝ) (θ : α × Bool → ℝ × ℝ),
      IsSpokedFamily (W.discPart T) Θ P len θ ∧ Fintype.card β = W.discCircles T := by
  classical
  obtain ⟨κ, _, e, he⟩ := W.exists_isRimCut hp.continuous h.isTransverseToRim
  have hrimΘ := h.rim_eq
  let α := {k : κ // (e k).Inside ∧ T.curve (e k).comp (e k).start ∈ W.rim T}
  let β := {k : κ // (e k).Inside ∧ T.curve (e k).comp (e k).start ∉ W.rim T}
  let idx : α ⊕ β → κ := Sum.elim Subtype.val Subtype.val
  have hstop : ∀ a : α, T.curve (e a.1).comp (e a.1).stop ∈ W.rim T := fun a =>
    ((e a.1).ends.resolve_right fun hn => hn.1 _ a.2.2).2
  have hβ : ∀ b : β, (∀ u, T.curve (e b.1).comp u ∉ W.rim T) ∧
      (e b.1).start = 0 ∧ (e b.1).stop = 1 := fun b =>
    (e b.1).ends.resolve_left fun hn => b.2.2 hn.1
  have hinj : Injective idx := by
    rintro (a | a) (b | b) hab <;> simp only [idx, Sum.elim_inl, Sum.elim_inr] at hab
    · exact congrArg _ (Subtype.ext hab)
    · exact absurd (hab ▸ a.2.2) b.2.2
    · exact absurd (hab ▸ b.2.2) a.2.2
    · exact congrArg _ (Subtype.ext hab)
  -- the feet of an interval
  have hfoot : ∀ u i, T.curve i u ∈ W.rim T →
      ∃ θ ∈ Θ, T.curve i u = W.space (spokePoint θ 0).proj := fun u i hu => by
    obtain ⟨θ, hθ, e⟩ := hrimΘ.subset hu
    exact ⟨θ, hθ, e.symm⟩
  choose θs hθs hθse using fun a : α => hfoot _ _ a.2.2
  choose θt hθt hθte using fun a : α => hfoot _ _ (hstop a)
  choose v₀ hv₀ hv₀s hv₀b hv₀d using fun a : α => h.exists_param (hθs a) (hθse a)
  choose v₁ hv₁ hv₁s hv₁b hv₁d using fun a : α => h.exists_param (hθt a) (hθte a)
  have hneg : Tendsto (fun τ : ℝ => -τ) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hblend : ∀ a : α, ∃ L > 0, ∃ g : ℝ → ℝ,
      (∀ τ ∈ Icc 0 L, ContDiffAt ℝ ∞ g τ ∧ 0 < deriv g τ) ∧
      g =ᶠ[𝓝 0] (fun τ => v₀ a (-τ)) ∧ (fun τ => g (L + τ)) =ᶠ[𝓝 0] v₁ a := by
    intro a
    obtain ⟨hD₀, hD₁⟩ :=
      RimInterval.inside_iff hp.continuous h.isTransverseToRim a.2.2 (hstop a)
    have hD₀' := hD₀.1 a.2.1
    have hD₁' := hD₁.1 a.2.1
    refine exists_increasing_blend
      ((hneg.eventually (hv₀s a)).mono fun τ hτ => hτ.comp τ contDiff_neg.contDiffAt)
      (hv₁s a) ?_ ?_ ?_
    · rw [deriv_comp_neg, neg_zero, neg_pos]
      nlinarith [hv₀d a]
    · nlinarith [hv₁d a]
    · simpa [hv₀ a, hv₁ a] using (e a.1).lt
  choose L hL g hg hg₀ hg₁ using hblend
  have hgL : ∀ a, g a 0 = (e a.1).start ∧ g a (L a) = (e a.1).stop := fun a => by
    refine ⟨?_, ?_⟩
    · simpa [hv₀ a] using (hg₀ a).self_of_nhds
    · simpa [hv₁ a] using (hg₁ a).self_of_nhds
  let par : α ⊕ β → ℝ → ℝ := Sum.elim g fun _ => id
  let len : α ⊕ β → ℝ := Sum.elim L fun _ => 1
  have hlen : ∀ k, 0 < len k := Sum.rec hL fun _ => one_pos
  have hpar : ∀ k, ∀ τ ∈ Icc 0 (len k), ContDiffAt ℝ ∞ (par k) τ ∧ 0 < deriv (par k) τ := by
    rintro (a | b) τ hτ
    exacts [hg a τ hτ, ⟨contDiffAt_id, by simp [par]⟩]
  have hpare : ∀ k, par k 0 = (e (idx k)).start ∧ par k (len k) = (e (idx k)).stop := by
    rintro (a | b)
    exacts [hgL a, ⟨(hβ b).2.1.symm, (hβ b).2.2.symm⟩]
  have hmono : ∀ k, StrictMonoOn (par k) (Icc 0 (len k)) := fun k =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun τ hτ => (hpar k τ hτ).1.continuousAt.continuousWithinAt)
      fun τ hτ => (hpar k τ (interior_subset hτ)).2
  have himg : ∀ k, par k '' Icc 0 (len k) = Icc (e (idx k)).start (e (idx k)).stop := fun k => by
    rw [← (hpare k).1, ← (hpare k).2]
    exact ContinuousOn.image_Icc_of_monotoneOn (hlen k).le
      (fun τ hτ => (hpar k τ hτ).1.continuousAt.continuousWithinAt) (hmono k).monotoneOn
  have hmaps : ∀ k, ∀ τ ∈ Ioo 0 (len k), par k τ ∈ Ioo (e (idx k)).start (e (idx k)).stop :=
    fun k τ hτ => by
      rw [← (hpare k).1, ← (hpare k).2]
      exact ⟨hmono k (left_mem_Icc.2 (hlen k).le) (Ioo_subset_Icc_self hτ) hτ.1,
        hmono k (Ioo_subset_Icc_self hτ) (right_mem_Icc.2 (hlen k).le) hτ.2⟩
  have hins : ∀ k, (e (idx k)).Inside := Sum.rec (fun a => a.2.1) fun b => b.2.1
  have hclosed : ∀ k, ∀ u ∈ Icc (e (idx k)).start (e (idx k)).stop,
      T.curve (e (idx k)).comp u ∈ W.tube 1 := fun k u hu => by
    have hcl := (W.isClosed_tube hp.continuous 1).preimage (T.continuous_curve (e (idx k)).comp)
    refine hcl.closure_subset_iff.2
      (fun x hx => W.openTube_subset_tube 1 (hins k (mem_image_of_mem _ hx))) ?_
    rw [closure_Ioo (e (idx k)).lt.ne]
    exact hu
  have hrange : ∀ k, ∀ τ ∈ Icc 0 (len k), p (T.curve (e (idx k)).comp (par k τ)) ∈ range W.base :=
    fun k τ hτ => W.proj_mem_range_of_mem_tube
      (hclosed k _ ((himg k).subset (mem_image_of_mem _ hτ)))
  let P : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3 := fun k τ =>
    tangentMap J (𝓡 3) (invFun W.space) (T.band (e (idx k)).comp (par k τ))
  have hφ := W.isPositiveEmbedding
  have hright : ∀ k, ∀ τ ∈ Icc 0 (len k),
      tangentMap (𝓡 3) J W.space (P k τ) = T.band (e (idx k)).comp (par k τ) := fun k τ hτ =>
    tangentMap_invFun_right hφ.2.1 hφ.1 W.bijective_mfderiv_space
      (W.range_space.symm.subset (hrange k τ hτ))
  have hprojP : ∀ k, ∀ τ ∈ Icc 0 (len k),
      W.space (P k τ).proj = T.curve (e (idx k)).comp (par k τ) := fun k τ hτ =>
    congrArg TotalSpace.proj (hright k τ hτ)
  have hinv := leftInverse_invFun hφ.1.injective
  have hlt1 : ∀ k, ∀ u, T.curve (e (idx k)).comp (par k u) ∈ W.openTube 1 →
      axisDistSq (P k u).proj < 1 := fun k u hu => by
    obtain ⟨q, hq, hqu⟩ := hu
    show axisDistSq (invFun W.space (T.curve (e (idx k)).comp (par k u))) < 1
    rw [← hqu, hinv]
    simpa using hq
  have hinner : ∀ k k', ∀ s ∈ Ioo 0 (len k), ∀ t ∈ Icc 0 (len k'),
      (P k s).proj = (P k' t).proj → k = k' ∧ s = t := fun k k' s hs t ht hst => by
    obtain ⟨hk, hu⟩ := he.inner (idx k) (idx k') (par k s) (hmaps k s hs) (par k' t)
      ((himg k').subset (mem_image_of_mem _ ht))
      (by rw [← hprojP k s (Ioo_subset_Icc_self hs), ← hprojP k' t ht, hst])
    obtain rfl := hinj hk
    exact ⟨rfl, (hmono k).injOn (Ioo_subset_Icc_self hs) ht hu⟩
  have hband : ∀ k, ∀ τ ∈ Icc 0 (len k), IsShadowBandAt 𝓘(ℝ, ℝ × ℝ) planeProj (P k) τ :=
    fun k τ hτ => isShadowBandAt_pulled him (hrange k τ hτ) (hpar k τ hτ).1 (hpar k τ hτ).2.ne'
  have hcard : Fintype.card β = W.discCircles T := by
    rw [discCircles, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    have hrange : ∀ b : β, range (T.curve (e b.1).comp) ⊆ W.openTube 1 := fun b => by
      rintro _ ⟨u, rfl⟩
      obtain ⟨hne, h0, h1⟩ := hβ b
      have hu : T.curve (e b.1).comp u = T.curve (e b.1).comp (Int.fract u) := by
        rw [Int.fract]
        simpa using ((T.periodic_curve (e b.1).comp).sub_int_mul_eq (x := u) ⌊u⌋).symm
      rw [hu]
      by_contra ho
      exact hne _ ((W.rim_eq T).symm.subset ⟨⟨T.proj_band_mem_image _ _,
        b.2.1.mem_tube hp.continuous _ (by
          rw [h0, h1]; exact ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩)⟩, ho⟩)
    refine Nat.card_eq_of_bijective (fun b => ⟨(e b.1).comp, hrange b⟩) ⟨fun b b' hbb => ?_, ?_⟩
    · refine Subtype.ext (he.start_inj ?_)
      rw [(hβ b).2.1, (hβ b').2.1, show (e b.1).comp = (e b'.1).comp from congrArg Subtype.val hbb]
    · rintro ⟨i, hi⟩
      obtain ⟨k, u, hu, hk⟩ := mem_iUnion.1 (he.cover.subset (mem_iUnion.2 ⟨i, 0, rfl⟩))
      obtain ⟨rfl, -⟩ := T.isFramedLinkBand.injective (e k).comp i u 0
        (congrArg TotalSpace.proj hk)
      have hin : (e k).Inside := by
        rintro _ ⟨v, -, rfl⟩
        exact hi ⟨v, rfl⟩
      exact ⟨⟨k, hin, fun hr => ((W.rim_eq T).subset hr).2 (hi ⟨_, rfl⟩)⟩, rfl⟩
  refine ⟨α, β, inferInstance, inferInstance, P, len,
    fun x => if x.2 then θt x.1 else θs x.1, ⟨fun k => ⟨hlen k, fun τ hτ => (hband k τ hτ).band,
      ?_⟩, hband, fun k τ hτ => hlt1 k τ (hins k (mem_image_of_mem _ (hmaps k τ hτ))), ?_, ?_, ?_,
      ?_, ?_, ?_, hinner, ?_⟩, hcard⟩
  · intro s hs t ht hst
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rfl
      · exact (hinner k k t ⟨ht0, ht.2⟩ 0 ⟨le_rfl, (hlen k).le⟩ hst.symm).2.symm
    · exact (hinner k k s ⟨hs0, hs.2⟩ t (Ico_subset_Icc_self ht) hst).2
  · rintro ⟨a, b⟩
    cases b
    · filter_upwards [hneg.eventually (hv₀b a), hg₀ a] with τ h₁ h₂
      show tangentMap J (𝓡 3) (invFun W.space) (T.band _ (g a τ)) = spokePoint (θs a) (-τ)
      rw [h₂]
      erw [h₁]
      exact tangentMap_invFun_left hφ.2.1 hφ.1 W.bijective_mfderiv_space _
    · filter_upwards [hneg.eventually (hv₁b a), hneg.eventually (hg₁ a)] with τ h₁ h₂
      show tangentMap J (𝓡 3) (invFun W.space) (T.band _ (g a (L a - τ))) = spokePoint (θt a) (-τ)
      rw [sub_eq_add_neg, h₂]
      erw [h₁]
      exact tangentMap_invFun_left hφ.2.1 hφ.1 W.bijective_mfderiv_space _
  · ext x
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      cases b
      exacts [hθs a, hθt a]
    · intro hx
      have hy : W.space (spokePoint x 0).proj ∈ W.rim T := hrimΘ.symm.subset ⟨x, hx, rfl⟩
      obtain ⟨k, hk, hks | hks⟩ := (he.exists_inside_at hp.continuous h.isTransverseToRim hy).1
      · exact ⟨(⟨k, hk, hks ▸ hy⟩, false),
          W.space_spokePoint_injective ((hθse _).symm.trans hks)⟩
      · exact ⟨(⟨k, hk, ((e k).ends.resolve_right fun hn => hn.1 _ (hks ▸ hy)).1⟩, true),
          W.space_spokePoint_injective ((hθte _).symm.trans hks)⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hθ
    have hno := fun y hy => (he.exists_inside_at hp.continuous h.isTransverseToRim (y := y) hy).2
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at hθ
    · have hc : T.curve (e a.1).comp (e a.1).start = T.curve (e a'.1).comp (e a'.1).start := by
        rw [hθse, hθse, hθ]
      rw [Subtype.ext (he.start_inj hc)]
    · have hc : T.curve (e a.1).comp (e a.1).start = T.curve (e a'.1).comp (e a'.1).stop := by
        rw [hθse, hθte, hθ]
      exact absurd rfl (hc ▸ hno _ a.2.2 _ _ a.2.1 a'.2.1 rfl :
        T.curve (e a'.1).comp (e a'.1).stop ≠ T.curve (e a'.1).comp (e a'.1).stop)
    · have hc : T.curve (e a'.1).comp (e a'.1).start = T.curve (e a.1).comp (e a.1).stop := by
        rw [hθse, hθte, hθ]
      exact absurd rfl (hc ▸ hno _ a'.2.2 _ _ a'.2.1 a.2.1 rfl :
        T.curve (e a.1).comp (e a.1).stop ≠ T.curve (e a.1).comp (e a.1).stop)
    · have hc : T.curve (e a.1).comp (e a.1).stop = T.curve (e a'.1).comp (e a'.1).stop := by
        rw [hθte, hθte, hθ]
      rw [Subtype.ext (he.stop_inj hc)]
  · intro b
    refine Eventually.of_forall fun τ => ?_
    show tangentMap J (𝓡 3) (invFun W.space) (T.band _ (1 + τ)) = _
    rw [add_comm, T.isFramedLinkBand.periodic]
    rfl
  · intro b
    obtain ⟨hne, hs0, -⟩ := hβ b
    have hu := hclosed (.inr b) (e b.1).start (left_mem_Icc.2 (e b.1).lt.le)
    by_contra hge
    refine hne (e b.1).start ((W.rim_eq T).symm.subset
      ⟨⟨T.proj_band_mem_image _ _, hu⟩, fun ho => hge (hlt1 (.inr b) 0 ?_)⟩)
    show T.curve (e b.1).comp 0 ∈ W.openTube 1
    rwa [← hs0]
  · ext z
    constructor
    · rintro ⟨hz, hz1⟩
      obtain ⟨k', hk', u', hu', hzu'⟩ :=
        he.exists_mem_inside hp.continuous h.isTransverseToRim hz ⟨z.proj, by simpa using hz1, rfl⟩
      obtain ⟨kk, rfl⟩ : ∃ kk, idx kk = k' := by
        by_cases hs : T.curve (e k').comp (e k').start ∈ W.rim T
        exacts [⟨.inl ⟨k', hk', hs⟩, rfl⟩, ⟨.inr ⟨k', hk', hs⟩, rfl⟩]
      obtain ⟨τ, hτ, rfl⟩ := (himg kk).symm.subset hu'
      refine mem_iUnion.2 ⟨kk, τ, hτ, ?_⟩
      show tangentMap J (𝓡 3) (invFun W.space) _ = z
      rw [hzu']
      exact tangentMap_invFun_left hφ.2.1 hφ.1 W.bijective_mfderiv_space z
    · intro hz
      obtain ⟨k, τ, hτ, rfl⟩ := mem_iUnion.1 hz
      refine ⟨(hright k τ hτ).symm ▸ mem_iUnion.2 ⟨_, _, rfl⟩, ?_⟩
      obtain ⟨q, hq, hqu⟩ := hclosed k _ ((himg k).subset (mem_image_of_mem _ hτ))
      show axisDistSq (invFun W.space (T.curve (e (idx k)).comp (par k τ))) ≤ 1
      rw [← hqu, hinv]
      simpa using hq
  · intro b k t ht hbt
    obtain ⟨hne, hs0, hs1⟩ := hβ b
    have heq : T.curve (e b.1).comp (e b.1).start = T.curve (e (idx k)).comp (par k t) := by
      rw [← hprojP k t ht, ← hbt, hs0]
      exact (hprojP (.inr b) 0 ⟨le_rfl, zero_le_one⟩).symm
    have hloop : ∀ b' : β, T.curve (e b'.1).comp (e b'.1).stop =
        T.curve (e b'.1).comp (e b'.1).start := fun b' => by
      rw [(hβ b').2.1, (hβ b').2.2]
      simpa using T.periodic_curve (e b'.1).comp 0
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · rw [(hpare k).1] at heq
      rcases k with a | b'
      · exact absurd (show _ ∈ W.rim T from heq ▸ a.2.2) (hne _)
      · exact ⟨by rw [Subtype.ext (he.start_inj heq)], .inl rfl⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · rw [(hpare k).2] at heq
      rcases k with a | b'
      · exact absurd (show _ ∈ W.rim T from heq ▸ hstop a) (hne _)
      · exact ⟨by rw [Subtype.ext (he.start_inj (heq.trans (hloop b')))], .inr rfl⟩
    obtain ⟨rfl, h⟩ := hinner k (.inr b) t ⟨h0, h1⟩ 0 ⟨le_rfl, zero_le_one⟩ hbt.symm
    exact absurd h h0.ne'

end FibreWindow

end Canon

end
