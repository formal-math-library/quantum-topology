import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport.Sanity
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FlatTransport
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Pullback
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatLines
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatModel
import Canon.Lemmas.SymplecticKhovanov.Potential.GradedTransport
import Canon.Lemmas.SymplecticKhovanov.Potential.MoserMap
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Transport

/-!
# Tests of rescaled transport for a Kähler potential

The main example is that of the source: the fibres of the slice over any path of configurations have
rescaled transports for the potentials of Seidel and Smith.  They carry compact exact Lagrangian
submanifolds to such submanifolds, which do not depend on the level and the rescaling, up to
Hamiltonian isotopy.  For a constant path they are the identity.  For the flat potential they are
those of the Hermitian metric.  Moving points have a transport exactly if they stay below the level.
Biholomorphic maps carry transport to transport, so that a sheared metric has a sheared transport.
-/

namespace KahlerPotential.TransportSanity

open Set Filter EmbeddedKahler EmbeddedKahler.TransportSanity
open scoped ContDiff InnerProductSpace Topology

section Flat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Set E} {Y : Set E} {c σ : ℝ} {u : ℝ → E} {I : Set ℝ} {U : E → ℝ → E}

theorem isTransportLine_flat_iff (h : ∀ s ∈ I, ∀ y ∈ F s, ∃ J, s ∈ J ∧ IsSmoothFamilyAt F J s y) :
    KahlerPotential.IsTransportLine (fun y => ‖y‖ ^ 2 / 4) F σ u I ↔
      EmbeddedKahler.IsTransportLine F σ u I :=
  KahlerPotential.isTransportLine_flat_iff h

omit [CompleteSpace E] in
theorem isLiouvilleLine_flat_iff (h : ∀ y ∈ Y, ∀ v ∈ tangent Y y, Complex.I • v ∈ tangent Y y) :
    KahlerPotential.IsLiouvilleLine (fun y => ‖y‖ ^ 2 / 4) Y u I ↔
      EmbeddedKahler.IsLiouvilleLine Y u I :=
  KahlerPotential.isLiouvilleLine_flat_iff h

theorem isInwardAtLevel_flat_iff
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s, IsSmoothFamilyAt F (Icc 0 1) s y) :
    KahlerPotential.IsInwardAtLevel (fun y => ‖y‖ ^ 2 / 4) F c σ ↔
      EmbeddedKahler.IsInwardAtLevel F c σ :=
  KahlerPotential.isInwardAtLevel_flat_iff h

/-- **For the flat potential** rescaled transport is that of the Hermitian metric. -/
theorem isRescaledTransport_flat_iff :
    KahlerPotential.IsRescaledTransport (fun y => ‖y‖ ^ 2 / 4) F c σ U ↔
      EmbeddedKahler.IsRescaledTransport F c σ U :=
  KahlerPotential.isRescaledTransport_flat_iff

end Flat

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ} {F : ℝ → Set E}
  {Y : Set E} {c σ : ℝ} {u : ℝ → E} {I : Set ℝ}

/-- Complex subspaces are tested by the multiples of their vectors by `i`. -/
theorem forall_smul_I_iff {T : Submodule ℝ E} (hT : ∀ v ∈ T, Complex.I • v ∈ T) {p : E → Prop} :
    (∀ w ∈ T, p (Complex.I • w)) ↔ ∀ w ∈ T, p w := by
  refine ⟨fun h w hw => ?_, fun h w hw => h _ (hT w hw)⟩
  have h1 := h _ (neg_mem (hT w hw))
  rwa [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h1

/-- **The transport field.**  On complex submanifolds its vectors, plus `σ` times the gradient of
`Φ`, are orthogonal to the fibres for the metric `ω(v, i w)`. -/
theorem isTransportLine_iff_orthogonal
    (hF : ∀ s ∈ I, ∀ y ∈ F s, ∀ v ∈ tangent (F s) y, Complex.I • v ∈ tangent (F s) y) :
    KahlerPotential.IsTransportLine Φ F σ u I ↔ ∀ s ∈ I, u s ∈ F s ∧ ∃ V, HasDerivWithinAt u V I s ∧
      ∀ w ∈ tangent (F s) (u s),
        kahlerForm Φ (u s) V (Complex.I • w) + σ * fderiv ℝ Φ (u s) w = 0 := by
  refine forall₂_congr fun s hs => and_congr_right fun hu => exists_congr fun V =>
    and_congr_right fun _ => ?_
  simp_rw [← liouvilleForm_smul_I]
  exact (forall_smul_I_iff (hF s hs _ hu)).symm

/-- **The Liouville field** of a complex submanifold is the gradient of `Φ` for this metric. -/
theorem isLiouvilleLine_iff_gradient
    (hY : ∀ y ∈ Y, ∀ v ∈ tangent Y y, Complex.I • v ∈ tangent Y y) :
    KahlerPotential.IsLiouvilleLine Φ Y u I ↔
      ∀ s ∈ I, u s ∈ Y ∧ ∃ V ∈ tangent Y (u s), HasDerivWithinAt u V I s ∧
        ∀ w ∈ tangent Y (u s), kahlerForm Φ (u s) V (Complex.I • w) = fderiv ℝ Φ (u s) w := by
  refine forall₂_congr fun s _ => and_congr_right fun hu => exists_congr fun V =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  simp_rw [← liouvilleForm_smul_I]
  exact (forall_smul_I_iff (hY _ hu)).symm

/-- The potential grows along Liouville lines, at the rate of the square of the length of the
gradient. -/
theorem exists_hasDerivWithinAt_apply (hΦ : IsKahlerPotential Φ)
    (hY : ∀ y ∈ Y, ∀ v ∈ tangent Y y, Complex.I • v ∈ tangent Y y)
    (h : KahlerPotential.IsLiouvilleLine Φ Y u I) {s : ℝ} (hs : s ∈ I) : ∃ V,
      HasDerivWithinAt u V I s ∧
      HasDerivWithinAt (fun t => Φ (u t)) (kahlerForm Φ (u s) V (Complex.I • V)) I s := by
  obtain ⟨-, V, hVt, hV, ho⟩ := (isLiouvilleLine_iff_gradient hY).1 h s hs
  refine ⟨V, hV, ?_⟩
  rw [ho V hVt]
  exact (hΦ.contDiff.differentiable (by simp) (u s)).hasFDerivAt.comp_hasDerivWithinAt s hV

variable {U : E → ℝ → E}

/-- Transport does not leave the sublevel set. -/
theorem apply_le (h : KahlerPotential.IsRescaledTransport Φ F c σ U) {y : E} (hy : y ∈ F 0)
    (hyc : Φ y ≤ c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Φ (U y s) ≤ c := by
  have hu := h.isTransportLine y hy hyc
  choose! V hV ho using fun s hs => (hu s hs).2
  exact h.isInwardAtLevel.apply_le (h.isKahlerPotential.contDiff.differentiable (by simp))
    (fun s hs => (hu s hs).1) hV (fun s hs _ => ho s hs) (by rwa [h.start y hy hyc]) hs

/-- The fibres are complex submanifolds. -/
theorem smul_mem_tangent [CompleteSpace E] (h : KahlerPotential.IsRescaledTransport Φ F c σ U)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y v : E} (hy : y ∈ F s) (hv : v ∈ tangent (F s) y) :
    Complex.I • v ∈ tangent (F s) y :=
  (h.isSmoothFamilyAt s hs y hy).smul_mem_tangent hs hy hv _

/-- The potential has a least value on each fibre. -/
theorem exists_isMinOn (h : KahlerPotential.IsRescaledTransport Φ F c σ U) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hF : (F s).Nonempty) : ∃ y ∈ F s, IsMinOn Φ (F s) y := by
  obtain ⟨x, hx⟩ := hF
  obtain ⟨m, ⟨hm, rfl⟩, hmin⟩ := ((h.isCompact_sublevel (Φ x)).inter_right
    (isClosed_singleton (x := s).preimage continuous_fst)).exists_isMinOn ⟨(s, x), ⟨hs, hx, le_rfl⟩,
      rfl⟩ (h.isKahlerPotential.contDiff.continuous.comp continuous_snd).continuousOn
  refine ⟨m.2, hm.2.1, fun z hz => ?_⟩
  rcases le_total (Φ z) (Φ x) with h1 | h1
  · exact hmin (show (m.1, z) ∈ _ from ⟨⟨hs, hz, h1⟩, rfl⟩)
  · exact hm.2.2.trans h1

end Metric

section Points

variable {Φ : ℂ → ℝ} {γ : ℝ → ℂ} {c σ : ℝ} {U : ℂ → ℝ → ℂ}

/-- **A moving point** is carried along its path, which must stay below the level, and then it
rests. -/
theorem isRescaledTransport_point_iff (hγ : ContDiff ℝ ∞ γ) :
    KahlerPotential.IsRescaledTransport Φ (fun s => {γ s}) c σ U ↔
      IsKahlerPotential Φ ∧ 0 < c ∧ 0 < σ ∧ (∀ s ∈ Icc (0 : ℝ) 1, Φ (γ s) < c) ∧
        ∀ s ∈ Icc 0 (1 + σ), U (γ 0) s = γ (min s 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ht (z : ℂ) {w : ℂ} (hw : w ∈ tangent {z} z) : w = 0 := by
    rwa [EmbeddedKahler.Sanity.tangent_singleton, Submodule.mem_bot] at hw
  constructor
  · intro h
    have hc : ∀ s ∈ Icc (0 : ℝ) 1, Φ (γ s) < c := fun s hs =>
      h.critical_lt s hs _ rfl fun w hw => by rw [ht _ hw, map_zero]
    refine ⟨h.isKahlerPotential, h.level_pos, h.rescaling_pos, hc, fun s hs => ?_⟩
    rcases le_total s 1 with h1 | h1
    · rw [min_eq_left h1]
      exact (h.isTransportLine _ rfl (hc 0 h0).le s ⟨hs.1, h1⟩).1
    · rw [min_eq_right h1]
      exact (h.isLiouvilleLine _ rfl (hc 0 h0).le s ⟨h1, hs.2⟩).1
  · rintro ⟨hΦ, hc, hσ, hlt, hU⟩
    have hU1 : EqOn (U (γ 0)) γ (Icc 0 1) := fun s hs => by
      rw [hU s ⟨hs.1, hs.2.trans (by linarith)⟩, min_eq_left hs.2]
    have hU2 : EqOn (U (γ 0)) (fun _ => γ 1) (Icc 1 (1 + σ)) := fun s hs => by
      rw [hU s ⟨zero_le_one.trans hs.1, hs.2⟩, min_eq_right hs.1]
    refine ⟨hΦ, fun s _ y hy => ?_, fun a => ?_, hc, fun s hs y hy _ => ?_, hσ,
      fun u hu s hs he => ?_, ?_, ?_, ?_⟩
    · exact isSmoothFamilyAt_of_equation (f := fun p => p.2 - γ p.1)
        (contDiff_snd.sub (hγ.comp contDiff_fst)) (fun r => differentiable_id.sub_const (γ r))
        (fun h => by simpa [fderiv_sub_const] using DFunLike.congr_fun h 1)
        fun r _ x => sub_eq_zero.symm
    · refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
        (continuous_id.prodMk hγ.continuous)).of_isClosed_subset ?_ ?_
      · exact (isClosed_Icc.preimage continuous_fst).inter ((isClosed_eq continuous_snd
          (hγ.continuous.comp continuous_fst)).inter (isClosed_le
            (hΦ.contDiff.continuous.comp continuous_snd) continuous_const))
      · exact fun p hp => ⟨p.1, hp.1, Prod.ext rfl hp.2.1.symm⟩
    · rw [show y = γ s from hy]
      exact hlt s hs
    · rw [show u s = γ s from hu s hs] at he
      exact ((hlt s hs).ne he).elim
    · rintro _ rfl -
      exact hU1 h0
    · rintro _ rfl - s hs
      refine ⟨hU1 hs, _, (hγ.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.congr hU1
        (hU1 hs), fun w hw => ?_⟩
      rw [hU1 hs] at hw
      simp [ht _ hw, kahlerForm, liouvilleForm]
    · rintro _ rfl - s hs
      refine ⟨hU2 hs, 0, zero_mem _, (hasDerivWithinAt_const _ _ _).congr hU2 (hU2 hs),
        fun w hw => ?_⟩
      rw [hU2 hs] at hw
      simp [ht _ hw, kahlerForm, liouvilleForm]

end Points

section Biholomorphic

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] {Φ : E' → ℝ} {g : E ≃ E'} {F : ℝ → Set E'} {c σ : ℝ} {U : E' → ℝ → E'}

theorem isLiouvilleLine_comp (hg : ContDiff ℂ ∞ g) (hg' : ContDiff ℂ ∞ g.symm)
    (hΦ : ContDiff ℝ ∞ Φ) {Y : Set E'} {u : ℝ → E'} {I : Set ℝ}
    (h : KahlerPotential.IsLiouvilleLine Φ Y u I) :
    KahlerPotential.IsLiouvilleLine (fun y => Φ (g y)) (g ⁻¹' Y) (fun s => g.symm (u s)) I := by
  intro s hs
  obtain ⟨hu, V, hVt, hV, ho⟩ := h s hs
  have h1 := fderiv_fderiv_symm hg hg' (g.symm (u s)) V
  rw [g.apply_symm_apply] at h1
  have ht {v : E} : fderiv ℂ g (g.symm (u s)) v ∈ tangent Y (u s) ↔
      v ∈ tangent (g ⁻¹' Y) (g.symm (u s)) := by
    rw [← fderiv_mem_tangent_iff hg hg', g.apply_symm_apply]
  refine ⟨by rwa [mem_preimage, g.apply_symm_apply], fderiv ℂ g.symm (u s) V, ht.1 (by rwa [h1]),
    ((hg'.differentiable (by simp) (u s)).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivWithinAt s hV, fun w hw => ?_⟩
  rw [kahlerForm_comp (contDiff_infty.1 hΦ 2) (contDiff_infty.1 (hg.restrict_scalars ℝ) 2)
    (hg.differentiable (by simp)), liouvilleForm_comp (hΦ.differentiable (by simp)) hg, h1,
    g.apply_symm_apply]
  exact ho _ (ht.2 hw)

theorem isInwardAtLevel_comp (hg : ContDiff ℂ ∞ g) (hg' : ContDiff ℂ ∞ g.symm)
    (hΦ : ContDiff ℝ ∞ Φ) (h : KahlerPotential.IsInwardAtLevel Φ F c σ) :
    KahlerPotential.IsInwardAtLevel (fun y => Φ (g y)) (fun s => g ⁻¹' F s) c σ := by
  intro u hu s hs hc V hV ho
  have hd := (hg.differentiable (by simp) (u s)).hasFDerivAt.restrictScalars ℝ
  have h1 := h (fun s => g (u s)) hu s hs hc _ (hd.comp_hasDerivWithinAt s hV) fun w hw => ?_
  · have h2 := ((hΦ.differentiable (by simp) (g (u s))).hasFDerivAt.comp (u s) hd).fderiv
    exact (DFunLike.congr_fun h2 V).trans_lt h1
  · have h2 := fderiv_fderiv_symm hg hg' (u s) w
    have h3 := ho _ ((fderiv_mem_tangent_iff hg hg').1 (h2.symm ▸ hw))
    rwa [kahlerForm_comp (contDiff_infty.1 hΦ 2) (contDiff_infty.1 (hg.restrict_scalars ℝ) 2)
      (hg.differentiable (by simp)), liouvilleForm_comp (hΦ.differentiable (by simp)) hg, h2] at h3

/-- **Rescaled transport does not depend on the coordinates**: biholomorphic maps carry it, with the
potential and the family. -/
theorem isRescaledTransport_comp (hg : ContDiff ℂ ∞ g) (hg' : ContDiff ℂ ∞ g.symm)
    (h : KahlerPotential.IsRescaledTransport Φ F c σ U) :
    KahlerPotential.IsRescaledTransport (fun y => Φ (g y)) (fun s => g ⁻¹' F s) c σ
      fun y s => g.symm (U (g y) s) where
  isKahlerPotential := h.isKahlerPotential.comp hg hg'
  isSmoothFamilyAt s hs y hy := isSmoothFamilyAt_comp hg hg' (h.isSmoothFamilyAt s hs _ hy)
  isCompact_sublevel a := by
    convert (h.isCompact_sublevel a).image (f := fun p => (p.1, g.symm p.2))
      (continuous_fst.prodMk (hg'.continuous.comp continuous_snd)) using 1
    exact Set.ext fun p => ⟨fun hp => ⟨(p.1, g p.2), hp, by simp⟩, by rintro ⟨q, hq, rfl⟩; simpa⟩
  level_pos := h.level_pos
  critical_lt s hs y hy hw := h.critical_lt s hs _ hy fun w hw' => by
    have h2 := fderiv_fderiv_symm hg hg' y w
    have h3 := hw _ ((fderiv_mem_tangent_iff hg hg').1 (h2.symm ▸ hw'))
    have h4 := ((h.isKahlerPotential.contDiff.differentiable (by simp) (g y)).hasFDerivAt.comp y
      ((hg.differentiable (by simp) y).hasFDerivAt.restrictScalars ℝ)).fderiv
    exact (congrArg _ h2.symm).trans ((DFunLike.congr_fun h4 _).symm.trans h3)
  rescaling_pos := h.rescaling_pos
  isInwardAtLevel := isInwardAtLevel_comp hg hg' h.isKahlerPotential.contDiff h.isInwardAtLevel
  start y hy hyc := by rw [h.start _ hy hyc, g.symm_apply_apply]
  isTransportLine y hy hyc := (isTransportLine_comp_iff hg hg' h.isKahlerPotential.contDiff).2 <| by
    simpa [Function.comp_def] using h.isTransportLine _ hy hyc
  isLiouvilleLine y hy hyc := isLiouvilleLine_comp hg hg' h.isKahlerPotential.contDiff
    (h.isLiouvilleLine _ hy hyc)

end Biholomorphic

section Sheared

/-- The shear of `ℂ²` that adds the first coordinate to the second one. -/
noncomputable def shear : EuclideanSpace ℂ (Fin 2) ≃ EuclideanSpace ℂ (Fin 2) where
  toFun p := p + p 0 • e₁
  invFun p := p - p 0 • e₁
  left_inv p := by simp [e₁]
  right_inv p := by simp [e₁]

theorem contDiff_shear : ContDiff ℂ ∞ shear ∧ ContDiff ℂ ∞ shear.symm :=
  ⟨show ContDiff ℂ ∞ fun p : EuclideanSpace ℂ (Fin 2) => p + p 0 • e₁ by fun_prop,
    show ContDiff ℂ ∞ fun p : EuclideanSpace ℂ (Fin 2) => p - p 0 • e₁ by fun_prop⟩

theorem preimage_plane (s : ℝ) : shear ⁻¹' plane s = {p | p 0 = (s : ℂ)} := by
  simp [plane, shear, e₁, preimage]

theorem norm_shear_sq (p : EuclideanSpace ℂ (Fin 2)) :
    ‖shear p‖ ^ 2 / 4 = (‖p 0‖ ^ 2 + ‖p 0 + p 1‖ ^ 2) / 4 := by
  simp [EuclideanSpace.norm_sq_eq, shear, e₁, add_comm (p 1)]

/-- **The metric matters.**  For the flat metric of `ℂ²` the horizontal lines of the planes
`p 0 = s` keep the coordinate `p 1`, but for a sheared metric they are slanted. -/
theorem isTransportLine_shear (a : ℂ) :
    KahlerPotential.IsTransportLine
      (fun p : EuclideanSpace ℂ (Fin 2) => (‖p 0‖ ^ 2 + ‖p 0 + p 1‖ ^ 2) / 4)
      (fun s => {p | p 0 = (s : ℂ)}) 0 (fun s => !₂[(s : ℂ), a - s]) (Icc 0 1) := by
  have h := (isTransportLine_comp_iff (Φ := fun p => ‖p‖ ^ 2 / 4) (F := plane) (σ := 0)
    (I := Icc 0 1) contDiff_shear.1 contDiff_shear.2 isKahlerPotential_flat.contDiff
    (u := fun s => !₂[(s : ℂ), a - s])).2 <| by
      refine (isTransportLine_flat_iff fun s _ p _ =>
        ⟨univ, mem_univ s, isSmoothFamilyAt_planes univ s p⟩).2 ?_
      convert isTransportLine_planes a using 2 with s
      ext i
      fin_cases i <;> simp [shear, e₀, e₁]
  simpa only [preimage_plane, norm_shear_sq] using h

/-- Rescaled transport translates the planes in the slanted direction. -/
theorem exists_isRescaledTransport_shear : ∃ U, KahlerPotential.IsRescaledTransport
      (fun p : EuclideanSpace ℂ (Fin 2) => (‖p 0‖ ^ 2 + ‖p 0 + p 1‖ ^ 2) / 4)
      (fun s => {p | p 0 = (s : ℂ)}) 2 1 U ∧
    ∀ a : ℂ, U !₂[0, a] 2 = !₂[1, a - 1] := by
  have h := isRescaledTransport_planes 1 le_rfl
  have h1 := isRescaledTransport_comp contDiff_shear.1 contDiff_shear.2
    (isRescaledTransport_flat_iff.2 h.1)
  simp only [preimage_plane, norm_shear_sq] at h1
  refine ⟨_, h1, fun a => ?_⟩
  have h2 := h.2 !₂[0, a] (by simp [plane])
  rw [one_add_one_eq_two] at h2
  rw [show shear !₂[0, a] = !₂[0, a] by simp [shear], h2]
  ext i
  fin_cases i <;> simp [shear, e₀, e₁]

end Sheared

section Slices

open FurtherTheory.SymplecticKhovanov Function FurtherProofs.SeidelSmith SeidelSmith.Transport
open SymplecticKhovanov

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} (hφ : IsSlicePotential n α φ) (hn : 1 ≤ n)
  {β : ℝ → Fin (2 * n) → ℂ} (hβ : ContDiff ℝ ∞ β) (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (β s))
include hφ hn hβ hi

/-- **The example of the source.**  Along every path of configurations the fibres of the slice, with
the potentials of Seidel and Smith, have rescaled transports that are defined on any compact set. -/
theorem exists_isRescaledTransport_fibre {A : Set (Slice n)} (hA : IsCompact A) :
    ∃ c σ U, (∀ y ∈ A, slicePotential n φ y ≤ c) ∧
      KahlerPotential.IsRescaledTransport (slicePotential n φ) (fun s => fibre n (β s)) c σ U := by
  obtain ⟨C, hC⟩ := hφ.exists_sq_fderiv_le
  obtain ⟨R, hR⟩ := hφ.exists_norm_le_fibreEquation hn
    (isCompact_Icc.image hβ.continuous (s := Icc (0 : ℝ) 1))
  have h := exists_isRescaledTransport (isTameFamily_fibreEquation hn) hφ.isKahlerPotential
    hφ.isCompact_sublevel hC hβ hi ⟨R, fun s hs => hR _ (mem_image_of_mem β hs)⟩ hA
  simpa only [level_fibreEquation hn, and_comm] using h

/-- **Transported Lagrangians**: rescaled transport carries the compact exact Lagrangian
submanifolds of the first fibre that are below the level to such submanifolds of the last one. -/
theorem isCompactExactLagrangian_transport {c σ : ℝ} {U : Slice n → ℝ → Slice n}
    (hU : KahlerPotential.IsRescaledTransport (slicePotential n φ) (fun s => fibre n (β s)) c σ U)
    {L : Set (Slice n)} (hLc : ∀ y ∈ L, slicePotential n φ y ≤ c)
    (hL : KahlerPotential.IsCompactExactLagrangian (slicePotential n φ) (fibre n (β 0)) L) :
    KahlerPotential.IsCompactExactLagrangian (slicePotential n φ) (fibre n (β 1))
      ((fun y => U y (1 + σ)) '' L) := by
  have h0 := hi 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨C, hC⟩ := hφ.exists_sq_fderiv_le
  obtain ⟨k, hk, hkL⟩ := hL.exists_primitive
  obtain ⟨d, hd, hdY⟩ := hL.exists_isSubmanifold
  have h1 : SeidelSmith.IsPotentialPath (2 * n) (fun _ => fibre n (β 0))
      (fun _ => slicePotential n φ) L fun _ => id :=
    ⟨hL.isCompact, fun y hy => by
        have h2 := (isRegularFibre_fibre hn h0).finrank_tangent (SeidelSmith.finrank_slice_eq_add n)
          (hL.subset hy)
        obtain rfl : d = 2 * n := by
          rw [hdY y hy] at h2
          omega
        exact hd y hy,
      contDiff_snd, fun _ _ => rfl, fun _ _ => hL.subset, fun _ _ => injOn_id L,
      fun _ _ y _ v _ hv => by simpa using hv, fun _ => k, hk.comp contDiff_snd,
      fun _ _ y hy v hv => by
        rw [fderiv_id]
        exact (hkL y hy v hv).symm⟩
  refine isCompactExactLagrangian_of_isPotentialPath hφ hn (hi 1 (right_mem_Icc.2 zero_le_one)) ?_
  simp only [← level_fibreEquation hn] at h1 hU ⊢
  exact isPotentialPath_rescaled (isTameFamily_fibreEquation hn) hβ hi hφ.isCompact_sublevel hC hU
    hLc h1

/-- **The choices do not matter**: rescaled transports at different levels and with different
rescalings carry a subset of the first fibre to Hamiltonian isotopic subsets of the last one. -/
theorem areHamiltonianIsotopic_transport {c c' σ σ' : ℝ} {U U' : Slice n → ℝ → Slice n}
    (hU : KahlerPotential.IsRescaledTransport (slicePotential n φ) (fun s => fibre n (β s)) c σ U)
    (hU' : KahlerPotential.IsRescaledTransport (slicePotential n φ) (fun s => fibre n (β s)) c' σ'
      U') {A : Set (Slice n)} (hA : ∀ y ∈ A, y ∈ fibre n (β 0) ∧ slicePotential n φ y ≤ min c c') :
    KahlerPotential.AreHamiltonianIsotopic (slicePotential n φ) (fibre n (β 1))
      ((fun y => U y (1 + σ)) '' A) ((fun y => U' y (1 + σ')) '' A) := by
  have h := isTameFamily_fibreEquation hn
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨C, hC⟩ := hφ.exists_sq_fderiv_le
  obtain ⟨g, g', hg, -⟩ := hφ.exists_isMoserFamily hn h hβ isClosed_Icc hi
  have hg : SeidelSmith.IsMoserFamily (fibreEquation n) β (Icc 0 1) 1 (fun _ => slicePotential n φ)
      (fun s => g (1, s)) fun s => g' (1, s) := by
    rw [← slicePotential_summandPath_one α φ]
    exact hg.comp (contDiff_prodMk_right (1 : ℝ)) fun s hs => ⟨trivial, hs⟩
  obtain ⟨T, -, hT, hTm⟩ := exists_isTransportLine_fibre hn hβ hi 0
  have hm := hg.isFlatModel h h1 (hi 1 h1)
  simp only [← level_fibreEquation hn] at hU hU' hA hT hTm ⊢
  let B : Set (Slice n) := (fun y => T 1 (g' (1, 0) y)) '' A
  have hAY : MapsTo (g' (1, 0)) A (level (fibreEquation n) (β 0)) := fun y hy =>
    hg.mapsTo_inverse 0 (left_mem_Icc.2 zero_le_one) (hA y hy).1
  have key {c σ : ℝ} {U : Slice n → ℝ → Slice n}
      (hU : KahlerPotential.IsRescaledTransport (slicePotential n φ)
        (fun s => level (fibreEquation n) (β s)) c σ U) (hc : ∀ y ∈ A, slicePotential n φ y ≤ c) :
      KahlerPotential.AreHamiltonianIsotopic (slicePotential n φ) (level (fibreEquation n) (β 1))
        (g (1, 1) '' B) ((fun y => U y (1 + σ)) '' A) := by
    obtain ⟨H, Θ, hΘ, hΘU⟩ := exists_flow_of_isRescaledTransport h hβ hi hφ.isCompact_sublevel hC hg
      (T := T 1) (fun y hy => ⟨fun s => T s y, (hT y hy).2, (hT y hy).1, rfl⟩) hU
    refine (hm.areHamiltonianIsotopic_iff hφ.isKahlerPotential.contDiff).2 ⟨?_, H, Θ, hΘ, ?_⟩
    · rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      rw [hg.left_inverse 1]
      exact (hTm 1 h1).1.mapsTo (hAY hy)
    · simp only [image_image, B]
      refine image_congr fun y hy => ?_
      rw [hg.left_inverse 1, hΘU _ (hAY hy) (by rw [hg.right_inverse 0]; exact hc y hy),
        hg.right_inverse 0]
  exact (key hU fun y hy => (hA y hy).2.trans (min_le_left _ _)).symm.trans
    (key hU' fun y hy => (hA y hy).2.trans (min_le_right _ _))

omit hβ hi in
/-- **A constant path moves nothing**: the gradient flow of the last fibre undoes the rescaling. -/
theorem apply_end_of_constant {μ : Fin (2 * n) → ℂ} (hμ : Injective μ) {c σ : ℝ}
    {U : Slice n → ℝ → Slice n}
    (hU : KahlerPotential.IsRescaledTransport (slicePotential n φ) (fun _ => fibre n μ) c σ U)
    {y : Slice n} (hy : y ∈ fibre n μ) (hyc : slicePotential n φ y ≤ c) : U y (1 + σ) = y := by
  have h := isTameFamily_fibreEquation hn
  obtain ⟨C, hC⟩ := hφ.exists_sq_fderiv_le
  have hΦ := hφ.isKahlerPotential
  have hΦd := hΦ.contDiff.differentiable (by simp)
  have hσ := hU.rescaling_pos
  have h1σ : (1 : ℝ) ≤ 1 + σ := by linarith
  rw [← level_fibreEquation hn] at hy hU
  have hu := hU.isTransportLine y hy hyc
  have hv := hU.isLiouvilleLine y hy hyc
  choose! V hV ho using fun s hs => (hu s hs).2
  choose! V' hVt' hV' ho' using fun s hs => (hv s hs).2
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, slicePotential n φ (U y s) ≤ c := fun s hs =>
    hU.isInwardAtLevel.apply_le hΦd (fun s hs => (hu s hs).1) hV (fun s hs _ => ho s hs)
      (by rwa [hU.start y hy hyc]) hs
  -- the transport run backwards follows the gradient
  let w : ℝ → Slice n := fun t => U y (1 - (t - 1) / σ)
  have hmem : ∀ t ∈ Icc 1 (1 + σ), 1 - (t - 1) / σ ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 ((div_le_one hσ).2 (by linarith [ht.2])),
      sub_le_self _ (div_nonneg (by linarith [ht.1]) hσ.le)⟩
  have hw : KahlerPotential.IsTransportLine (slicePotential n φ)
      (fun _ => level (fibreEquation n) μ) (-1) w (Icc 1 (1 + σ)) := fun t ht => by
    have h2 : HasDerivWithinAt (fun t => 1 - (t - 1) / σ) (-σ⁻¹) (Icc 1 (1 + σ)) t := by
      simpa using ((((hasDerivWithinAt_id t _).sub_const 1).div_const σ).const_sub 1)
    refine ⟨(hu _ (hmem t ht)).1, _, (hV _ (hmem t ht)).scomp t h2 hmem, fun v hv => ?_⟩
    have h3 := ho _ (hmem t ht) v hv
    rw [kahlerForm_smul_left (contDiff_infty.1 hΦ.contDiff 2)]
    linear_combination (-σ⁻¹) * h3 +
      liouvilleForm (slicePotential n φ) (w t) v * inv_mul_cancel₀ hσ.ne'
  obtain ⟨l, hl⟩ := exists_isEvolution h (b := fun _ : ℝ × ℝ => μ) contDiff_const
    (σ := fun _ => -1) contDiff_const (Φ := fun _ : ℝ => slicePotential n φ)
    (hΦ.contDiff.comp contDiff_snd) (S := {0}) (fun _ _ => hΦ) isCompact_singleton
    (J := Icc 1 (1 + σ)) isCompact_Icc ordConnected_Icc (fun _ _ _ _ => hμ)
    (isCompact_singleton.prod (hφ.isCompact_sublevel ((c + C + 1) * Real.exp (2 * σ) - C)))
  have hcC : 0 ≤ c + C := (hC y 0).1.trans (by linarith)
  have he : 1 ≤ Real.exp (2 * σ) := Real.one_le_exp (by linarith)
  have e1 := hl.unique 0 rfl 1 (1 + σ) Subset.rfl w hw (fun t ht => (hle _ (hmem t ht)).trans (by
    nlinarith)) (1 + σ) ⟨h1σ, le_rfl⟩
  have e2 := hl.unique 0 rfl 1 (1 + σ) Subset.rfl (U y)
    ((isLiouvilleLine_iff h hμ (uniqueDiffOn_Icc (by linarith))).1 hv) (fun t ht =>
      apply_le_of_liouville hΦ hC (c := c) (fun z hz v hv => by
        rw [h.mem_tangent_iff hμ hz] at hv ⊢
        rw [map_smul, hv, smul_zero]) (fun s hs => (hv s hs).1) hV'
        (fun s hs _ => ⟨hVt' s hs, ho' s hs⟩) (hle 1 (right_mem_Icc.2 zero_le_one))
        (by rw [add_sub_cancel_left, sub_add_cancel]) ht) (1 + σ) ⟨h1σ, le_rfl⟩
  rw [e2]
  simpa [w, hσ.ne', hU.start y hy hyc] using e1.symm

end Slices

end KahlerPotential.TransportSanity
