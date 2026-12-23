import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Skein.Slide.BandClearance
import Canon.Other.Proofs.Lemmas.Skein.Slide.PlumbedTorus
import Canon.Other.Proofs.Lemmas.Skein.Slide.PlumbedValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.SlideTubes

/-!
# Two sides of a band in a plumbing

For two components at the sides of a band the second is pushed below along its annulus, the first
is bent into the finger above the band and raised along its framing. The moves keep clear of each
other and of the other components and end at the meridian above the longitude of the thickened
punctured torus of the plumbed tubes.

## Main results

* `Canon.Skein.Slide.SlideData.exists_plumbedSides`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Slide

open Torus

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A periodic curve with an independent field stays independent of it when pushed along it a
little. -/
lemma exists_independent_push {γ v : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hv : ContDiff ℝ ∞ v)
    (hγ' : Periodic γ 1) (hv' : Periodic v 1)
    (h : ∀ t, LinearIndependent ℝ ![deriv γ t, v t]) :
    ∃ ε > (0 : ℝ), ∀ r : ℝ, |r| ≤ ε → ∀ t,
      LinearIndependent ℝ ![deriv (fun x => γ x + r • v x) t, v t] := by
  have hd : ∀ {f : ℝ → E}, ContDiff ℝ ∞ f → Continuous (deriv f) := fun hf =>
    (contDiff_infty_iff_deriv.1 hf).2.continuous
  have hper : ∀ {f : ℝ → E}, Periodic f 1 → ∀ t, deriv f (Int.fract t) = deriv f t ∧
      f (Int.fract t) = f t := fun {f} hf t => by
    have e : ∀ {g : ℝ → E}, Periodic g 1 → g (Int.fract t) = g t := fun {g} hg => by
      rw [← Int.self_sub_floor, show t - (⌊t⌋ : ℤ) = t - (⌊t⌋ : ℤ) * 1 by rw [mul_one],
        hg.sub_int_mul_eq]
    refine ⟨e fun x => ?_, e hf⟩
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g x) (funext hf)
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv γ t + r • deriv v t, v t] := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun q : ℝ × ℝ => ![deriv γ q.2 + q.1 • deriv v q.2, v q.2] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact ((hd hγ).comp continuous_snd).add
          (continuous_fst.smul ((hd hv).comp continuous_snd))
      · exact hv.continuous.comp continuous_snd
    exact hc.continuousAt.eventually
      (isOpen_setOfPred_linearIndependent.mem_nhds (by simpa using h t))
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, fun r hr t => ?_⟩
  have := hε' (y := r) (by rw [Real.dist_eq, sub_zero]; linarith) (Int.fract t)
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rw [(hper hγ' t).1, (hper hv' t).1, (hper hv' t).2] at this
  have hdd : HasDerivAt (fun x => γ x + r • v x) (deriv γ t + r • deriv v t) t :=
    (hγ.differentiable (by simp) t).hasDerivAt.add
      ((hv.differentiable (by simp) t).hasDerivAt.const_smul r)
  rwa [hdd.deriv]

/-- An independent field along a curve, scaled, frames the curve run through in other time. -/
lemma isFraming_comp {γ v : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hv : ContDiff ℝ ∞ v)
    (hv' : Periodic v 1) (h : ∀ t, LinearIndependent ℝ ![deriv γ t, v t]) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, θ (t + 1) = θ t + 1) (hpos : ∀ t, 0 < deriv θ t) {c : ℝ}
    (hc : c ≠ 0) :
    IsFraming (fun t => γ (θ t)) (fun t => c • v (θ t)) ∧
      ∀ t, deriv (fun t => γ (θ t)) t ≠ 0 := by
  have hf : IsFraming γ (fun t => c • v t) := ⟨hv.const_smul c, fun t => by simp only [hv' t],
    fun t a e => hc (LinearIndependent.pair_iff.1 (h t) (-a) c (by simp [← e])).2⟩
  refine ⟨hf.comp hθ (fun t => ⟨1, by simp [hθ']⟩) hγ, fun t => ?_⟩
  rw [show deriv (fun t => γ (θ t)) t = deriv θ t • deriv γ (θ t) from
    ((hγ.differentiable (by simp) (θ t)).hasDerivAt.scomp t
      (hθ.differentiable (by simp) t).hasDerivAt).deriv]
  exact smul_ne_zero (hpos t).ne' ((h (θ t)).ne_zero 0)

/-- Two components moved, clear of each other and of the others, give an isotopic link. -/
theorem exists_isotopic_of_two (L : SpatialFramedLink) {i j : Fin L.numComponents} (hij : i ≠ j)
    {P Pv Q Qv : ℝ → ℝ → E} (hP : ContDiff ℝ ∞ (uncurry P)) (hPv : ContDiff ℝ ∞ (uncurry Pv))
    (hQ : ContDiff ℝ ∞ (uncurry Q)) (hQv : ContDiff ℝ ∞ (uncurry Qv))
    (hPp : ∀ u, Periodic (P u) 1) (hQp : ∀ u, Periodic (Q u) 1)
    (hPf : ∀ u, IsFraming (P u) (Pv u) ∧ ∀ t, deriv (P u) t ≠ 0)
    (hQf : ∀ u, IsFraming (Q u) (Qv u) ∧ ∀ t, deriv (Q u) t ≠ 0)
    (hPinj : ∀ u x y, P u x = P u y → ∃ n : ℤ, y = x + n)
    (hQinj : ∀ u x y, Q u x = Q u y → ∃ n : ℤ, y = x + n)
    (hPQ : ∀ u x y, P u x ≠ Q u y)
    (hPL : ∀ u x k, k ≠ i → k ≠ j → ∀ y, P u x ≠ L.curve k y)
    (hQL : ∀ u x k, k ≠ i → k ≠ j → ∀ y, Q u x ≠ L.curve k y)
    (hP₀ : P 0 = L.curve i) (hPv₀ : Pv 0 = L.framing i) (hQ₀ : Q 0 = L.curve j)
    (hQv₀ : Qv 0 = L.framing j) :
    ∃ (L₂ : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L₂.numComponents),
      L.IsIsotopicVia L₂ e ∧
      (∀ k, k ≠ i → k ≠ j → L₂.curve (e k) = L.curve k ∧ L₂.framing (e k) = L.framing k) ∧
      (L₂.curve (e i) = P 1 ∧ L₂.framing (e i) = Pv 1) ∧
      L₂.curve (e j) = Q 1 ∧ L₂.framing (e j) = Qv 1 := by
  set H : Fin L.numComponents → ℝ → ℝ → E := fun k u t =>
    if k = i then P u t else if k = j then Q u t else L.curve k t with hH
  set W : Fin L.numComponents → ℝ → ℝ → E := fun k u t =>
    if k = i then Pv u t else if k = j then Qv u t else L.framing k t with hW
  have hi : H i = P ∧ W i = Pv :=
    ⟨funext₂ fun u t => by simp [hH], funext₂ fun u t => by simp [hW]⟩
  have hj : H j = Q ∧ W j = Qv :=
    ⟨funext₂ fun u t => by simp [hH, hij.symm], funext₂ fun u t => by simp [hW, hij.symm]⟩
  have hk : ∀ k, k ≠ i → k ≠ j → ∀ u, H k u = L.curve k ∧ W k u = L.framing k :=
    fun k hki hkj u => ⟨funext fun t => by simp [hH, hki, hkj],
      funext fun t => by simp [hW, hki, hkj]⟩
  have hsm : ∀ k, ContDiff ℝ ∞ (uncurry (H k)) ∧ ContDiff ℝ ∞ (uncurry (W k)) := fun k => by
    rcases eq_or_ne k i with hki | hki
    · rw [hki, hi.1, hi.2]; exact ⟨hP, hPv⟩
    rcases eq_or_ne k j with hkj | hkj
    · rw [hkj, hj.1, hj.2]; exact ⟨hQ, hQv⟩
    rw [funext fun u => (hk k hki hkj u).1, funext fun u => (hk k hki hkj u).2]
    exact ⟨(L.smooth k).comp contDiff_snd, (L.isFraming k).smooth.comp contDiff_snd⟩
  have hfr : ∀ k u, Periodic (H k u) 1 ∧ IsFraming (H k u) (W k u) ∧ ∀ t, deriv (H k u) t ≠ 0 :=
    fun k u => by
    rcases eq_or_ne k i with hki | hki
    · rw [hki, hi.1, hi.2]; exact ⟨hPp u, hPf u⟩
    rcases eq_or_ne k j with hkj | hkj
    · rw [hkj, hj.1, hj.2]; exact ⟨hQp u, hQf u⟩
    rw [(hk k hki hkj u).1, (hk k hki hkj u).2]
    exact ⟨L.periodic k, L.isFraming k, L.deriv_ne_zero k⟩
  have heq : ∀ u k l x y, H k u x = H l u y → k = l ∧ ∃ n : ℤ, y = x + n := by
    intro u k l x y e
    rcases eq_or_ne k i with hki | hki <;> rcases eq_or_ne l i with hli | hli
    · rw [hki, hli, hi.1] at e; exact ⟨hki.trans hli.symm, hPinj u x y e⟩
    · rw [hki] at e
      rcases eq_or_ne l j with hlj | hlj
      · rw [hlj, hi.1, hj.1] at e; exact absurd e (hPQ u x y)
      · rw [hi.1, (hk l hli hlj u).1] at e; exact absurd e (hPL u x l hli hlj y)
    · rw [hli] at e
      rcases eq_or_ne k j with hkj | hkj
      · rw [hkj, hi.1, hj.1] at e; exact absurd e.symm (hPQ u y x)
      · rw [hi.1, (hk k hki hkj u).1] at e; exact absurd e.symm (hPL u y k hki hkj x)
    rcases eq_or_ne k j with hkj | hkj <;> rcases eq_or_ne l j with hlj | hlj
    · rw [hkj, hlj, hj.1] at e; exact ⟨hkj.trans hlj.symm, hQinj u x y e⟩
    · rw [hkj, hj.1, (hk l hli hlj u).1] at e; exact absurd e (hQL u x l hli hlj y)
    · rw [hlj, hj.1, (hk k hki hkj u).1] at e; exact absurd e.symm (hQL u y k hki hkj x)
    · rw [(hk k hki hkj u).1, (hk l hli hlj u).1] at e; exact L.eq_imp k l x y e
  let L₂ : SpatialFramedLink :=
    { numComponents := L.numComponents
      curve := fun k => H k 1
      smooth := fun k => (hsm k).1.comp (contDiff_const.prodMk contDiff_id)
      periodic := fun k => (hfr k 1).1
      deriv_ne_zero := fun k => (hfr k 1).2.2
      eq_imp := heq 1
      framing := fun k => W k 1
      isFraming := fun k => (hfr k 1).2.1 }
  have h₀ : ∀ k, H k 0 = L.curve k ∧ W k 0 = L.framing k := fun k => by
    rcases eq_or_ne k i with hki | hki
    · rw [hki, hi.1, hi.2]; exact ⟨hP₀, hPv₀⟩
    rcases eq_or_ne k j with hkj | hkj
    · rw [hkj, hj.1, hj.2]; exact ⟨hQ₀, hQv₀⟩
    exact hk k hki hkj 0
  exact ⟨L₂, Equiv.refl _, SpatialFramedLink.isIsotopicVia_of_family _ (fun k => (hsm k).1)
    (fun k => (hsm k).2) (fun k u => (hfr k u).1) (fun k u => (hfr k u).2.2)
    (fun u k l x y => heq u k l x y) (fun k u => (hfr k u).2.1) (fun k => (h₀ k).1)
    (fun k => (h₀ k).2) (fun _ => rfl) (fun _ => rfl), fun k hki hkj => hk k hki hkj 1,
    ⟨congrFun hi.1 1, congrFun hi.2 1⟩, congrFun hj.1 1, congrFun hj.2 1⟩

/-- The time of the squashed axis, turned by `s`, reached by the share `k` from the time itself. -/
def squashTime (ρ s k t : ℝ) : ℝ := t + k * (squeeze ρ (2 * π * t) / (2 * π) - t + s)

lemma contDiff_squashTime (ρ s : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => squashTime ρ s q.1 q.2 :=
  contDiff_snd.add (contDiff_fst.mul
    (((((contDiff_squeeze ρ).comp (contDiff_const.mul contDiff_snd)).div_const _).sub
      contDiff_snd).add contDiff_const))

lemma squashTime_add_one (ρ s k t : ℝ) : squashTime ρ s k (t + 1) = squashTime ρ s k t + 1 := by
  rw [squashTime, squashTime,
    show 2 * π * (t + 1) = 2 * π * t + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring, squeeze_add_int]
  push_cast
  field_simp
  ring

lemma deriv_squashTime_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (s : ℝ) {k : ℝ}
    (hk : k ∈ Icc (0 : ℝ) 1) (t : ℝ) : 0 < deriv (squashTime ρ s k) t := by
  have h2 : (0 : ℝ) < 2 * π := two_pi_pos
  have hs : HasDerivAt (fun t => squeeze ρ (2 * π * t) / (2 * π))
      (deriv (squeeze ρ) (2 * π * t)) t := by
    refine (((((contDiff_squeeze ρ).differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul (2 * π))).div_const (2 * π))).congr_deriv ?_
    simp only [id]
    field_simp
  have := ((hasDerivAt_id t).add
    (((hs.sub (hasDerivAt_id t)).add_const s).const_mul k)).deriv
  rw [show squashTime ρ s k = fun t => id t + k * (squeeze ρ (2 * π * t) / (2 * π) - id t + s)
    from rfl]
  refine lt_of_lt_of_eq ?_ this.symm
  have hp := deriv_squeeze_pos hρ hρ' (2 * π * t)
  rcases hk.2.lt_or_eq with hlt | heq
  · nlinarith [hk.1, mul_nonneg hk.1 hp.le]
  · rw [heq]; linarith

lemma squashTime_eq {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (s : ℝ) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    {t u : ℝ} {n : ℤ} (h : squashTime ρ s k u = squashTime ρ s k t + n) : u = t + n := by
  refine (strictMono_of_deriv_pos (deriv_squashTime_pos hρ hρ' s hk)).injective (h.trans ?_)
  have hadd : Periodic (fun x => squashTime ρ s k x - x) 1 := fun x => by
    simp only [squashTime_add_one]; ring
  have := (hadd.int_mul n) t
  rw [mul_one] at this
  linarith

/-- The vertical differential of a map of a thickening that is affine in the height. -/
lemma tangentMap_puncturedPoint_of_affine {Ψ : punctured × openUnitInterval → E}
    (hΨ : ContMDiff torusModel (𝓡 3) ∞ Ψ) {v : ℝ × ℝ} {P Q : E}
    (h : ∀ z : openUnitInterval, Ψ (toPunctured v, z) = P + (z : ℝ) • Q) (c : ℝ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    tangentMap torusModel (𝓡 3) Ψ (puncturedPoint c v z) = ⟨P + z • Q, c • Q⟩ := by
  simp only [tangentMap, puncturedPoint, equivTangentBundleProd]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · exact (h _).trans (by rw [coe_toHeight hz])
  have hd : HasFDerivAt (fun x : ℝ => P + x • Q) ((ContinuousLinearMap.id ℝ ℝ).smulRight Q)
      ((toHeight z : ℝ)) :=
    ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.smul_const Q).const_add P
  refine (mfderiv_prod_eq_add_apply (hΨ.mdifferentiableAt (by simp))).trans ?_
  refine (congrArg₂ (· + ·) (map_zero _) ?_).trans (zero_add _)
  show mfderiv 𝓘(ℝ) (𝓡 3) (fun y : openUnitInterval => Ψ (toPunctured v, y)) (toHeight z) c = c • Q
  rw [show (fun y : openUnitInterval => Ψ (toPunctured v, y)) =
      (fun x : ℝ => P + x • Q) ∘ Subtype.val from funext h]
  refine (mfderiv_comp_apply (toHeight z) hd.hasMFDerivAt.mdifferentiableAt
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) c).trans ?_
  rw [hd.hasMFDerivAt.mfderiv, mfderiv_opens_val]
  rfl

/-- The longitude and the meridian in the embedding of the thickened punctured torus. -/
lemma plumbEmbedding_axes {ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → E} {δ : ℝ} (hp : IsPlumbed ψ₁ ψ₂)
    (hδ : 0 < δ) (hval : ∀ p : (ℝ × ℝ) × ℝ, |p.2| < δ →
      (|nearInt p.1.2| < δ → plumb ψ₁ ψ₂ δ p = ψ₁ (p.1.1, ![p.2, -nearInt p.1.2])) ∧
      (|nearInt p.1.1| < δ → plumb ψ₁ ψ₂ δ p = ψ₂ (p.1.2, ![p.2, nearInt p.1.1])))
    (t : ℝ) (z : openUnitInterval) :
    plumbEmbedding ψ₁ ψ₂ δ (toPunctured (2 * π * t, 0), z) =
        ψ₁ (squeeze (4 * π * δ / 3) (2 * π * t) / (2 * π), ![δ * (2 * (z : ℝ) - 1), 0]) ∧
      plumbEmbedding ψ₁ ψ₂ δ (toPunctured (0, 2 * π * t), z) =
        ψ₂ (squeeze (4 * π * δ / 3) (2 * π * t) / (2 * π), ![δ * (2 * (z : ℝ) - 1), 0]) := by
  have hz : |δ * (2 * (z : ℝ) - 1)| < δ := by
    rw [abs_mul, abs_of_pos hδ]
    have : |2 * (z : ℝ) - 1| < 1 := abs_lt.2 ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
    nlinarith
  have e₁ : toPunctured (2 * π * t, 0) = x₁ t := Subtype.ext (by
    rw [coe_toPunctured (coe_x₁ t ▸ (x₁ t).2), coe_x₁])
  have e₂ : toPunctured (0, 2 * π * t) = x₂ t := Subtype.ext (by
    rw [coe_toPunctured (coe_x₂ t ▸ (x₂ t).2), coe_x₂])
  constructor
  · simp only [plumbEmbedding, e₁, crossSquash_x₁]
    refine (hp.plumbTorus_angleCover (_, z)).trans ?_
    rw [plumbAngles, (hval _ hz).1 (by simp [nearInt, hδ])]
    simp [nearInt]
  · simp only [plumbEmbedding, e₂, crossSquash_x₂]
    refine (hp.plumbTorus_angleCover (_, z)).trans ?_
    rw [plumbAngles, (hval _ hz).2 (by simp [nearInt, hδ])]
    simp [nearInt]

/-- The share of the stage `k` of three consecutive moves done at time `u`. -/
def moveStage (k : ℕ) (u : ℝ) : ℝ := smoothTransition (3 * u - k)

lemma contDiff_moveStage (k : ℕ) : ContDiff ℝ ∞ (moveStage k) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma moveStage_mem (k : ℕ) (u : ℝ) : moveStage k u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma moveStage_zero (k : ℕ) : moveStage k 0 = 0 :=
  smoothTransition.zero_of_nonpos (by simp)

lemma moveStage_one {k : ℕ} (h : k ≤ 2) : moveStage k 1 = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have : (k : ℝ) ≤ 2 := by exact_mod_cast h
  linarith

/-- The moves follow one another. -/
lemma moveStage_cases (u : ℝ) :
    (moveStage 2 u = 0 ∧ (moveStage 1 u = 0 ∨ moveStage 0 u = 1)) ∨
      (moveStage 1 u = 1 ∧ moveStage 0 u = 1) := by
  rcases le_or_gt u (2 / 3) with hu | hu
  · refine .inl ⟨smoothTransition.zero_of_nonpos (by push_cast; linarith), ?_⟩
    rcases le_or_gt u (1 / 3) with hu' | hu'
    · exact .inl (smoothTransition.zero_of_nonpos (by push_cast; linarith))
    · exact .inr (smoothTransition.one_of_one_le (by push_cast; linarith))
  · exact .inr ⟨smoothTransition.one_of_one_le (by push_cast; linarith),
      smoothTransition.one_of_one_le (by push_cast; linarith)⟩

namespace SlideData

variable {S : Set E} (D : SlideData S)

/-- The bent finger keeps away from the pushed second curve. -/
lemma fingerPath_ne_annulus {η s : ℝ} (hη : η ∈ Ioc (0 : ℝ) 2) (hs : s ∈ Ioc 0 D.width)
    (hclear : ∀ t, ∀ q ∈ bandCube, |q 1| ≤ 19 / 10 → q 2 ∈ Icc 0 η →
      D.φ q ≠ D.b t - s • D.vb t)
    {η' d : ℝ} (hη' : η' ∈ Icc 0 η) (hd : d ∈ Icc (0 : ℝ) 1) (t u : ℝ) :
    D.fingerPath η' d t ≠ D.b u - s • D.vb u := by
  intro h
  rcases D.fingerPath_cases η' d t with ⟨ht, e⟩ | ⟨-, e⟩
  · rw [e] at h
    have h₀ := Int.fract_nonneg t
    obtain ⟨hm, hz₀, hz⟩ := fingerCurve_mem ⟨hη'.1, hη'.2.trans hη.2⟩ hd
      (y := 16 * Int.fract t - 2) (abs_le.2 ⟨by linarith, by linarith⟩)
    rcases le_or_gt |16 * Int.fract t - 2| (19 / 10) with hy | hy
    · exact hclear u _ hm (by simpa [fingerCurve] using hy) ⟨hz₀, hz.trans hη'.2⟩ h
    · rw [fingerCurve, fingerBump_eq_zero hy.le, fingerHeight_eq_zero hy.le, mul_zero, add_zero,
        ← (D.side_a _ ⟨h₀, ht.le⟩).1] at h
      exact D.annulus_ne_a s ⟨hs.1.le, hs.2⟩ u _ h.symm
  · exact D.annulus_ne_a s ⟨hs.1.le, hs.2⟩ u t (e.symm.trans h).symm

/-- The bent finger keeps away from the spectators. -/
lemma fingerPath_notMem {η d : ℝ} (hη : η ∈ Icc (0 : ℝ) 2) (hd : d ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    D.fingerPath η d t ∉ S := by
  rcases D.fingerPath_cases η d t with ⟨ht, e⟩ | ⟨-, e⟩ <;> rw [e]
  · have h₀ := Int.fract_nonneg t
    exact disjoint_left.1 D.spectators_cube (mem_image_of_mem _
      (fingerCurve_mem hη hd (abs_le.2 ⟨by linarith, by linarith⟩)).1)
  · exact D.spectators_a t

/-- The plumbing of the two tubes is thin, away from the spectators, and its longitude and
meridian are the two curves pushed along their framings. -/
theorem exists_thinPlumbing {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) 2) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ (δ : ℝ)
      (_ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞
        (plumbEmbedding D.sideTube (D.fingerTube η) δ))
      (_ : Injective (plumbEmbedding D.sideTube (D.fingerTube η) δ))
      (_ : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
        (standardOrientation 3) (plumbEmbedding D.sideTube (D.fingerTube η) δ))
      (V : TopologicalSpace.Opens E),
      δ ∈ Ioc (0 : ℝ) (1 / 8) ∧ δ ≤ δ' ∧ S ⊆ V ∧
      Disjoint (range (plumbEmbedding D.sideTube (D.fingerTube η) δ)) (V : Set E) ∧
      (∀ r, |r| ≤ δ / 2 → ∀ x,
        D.fingerPath η 1 x + r • D.fingerFraming η 1 x ∉ S ∧
        (∀ y, D.fingerPath η 1 x + r • D.fingerFraming η 1 x =
          D.fingerPath η 1 y + r • D.fingerFraming η 1 y → ∃ n : ℤ, y = x + n) ∧
        (0 ≤ r → ∀ y,
          D.fingerPath η 1 x + r • D.fingerFraming η 1 x ≠ D.b y - (δ / 2) • D.vb y)) ∧
      ∀ t, ∀ z : openUnitInterval,
        plumbEmbedding D.sideTube (D.fingerTube η) δ (toPunctured (2 * π * t, 0), z) =
            D.b (squeeze (4 * π * δ / 3) (2 * π * t) / (2 * π) + 3 / 16) + (δ * (2 * (z : ℝ) - 1)) •
              D.vb (squeeze (4 * π * δ / 3) (2 * π * t) / (2 * π) + 3 / 16) ∧
          plumbEmbedding D.sideTube (D.fingerTube η) δ (toPunctured (0, 2 * π * t), z) =
            D.fingerPath η 1 (squeeze (4 * π * δ / 3) (2 * π * t) / (2 * π) + 1 / 16) +
              (δ * (2 * (z : ℝ) - 1)) •
              D.fingerFraming η 1 (squeeze (4 * π * δ / 3) (2 * π * t) / (2 * π) + 1 / 16) := by
  have hp := D.isPlumbed hη
  have hff : ContDiff ℝ ∞ (D.fingerPath η 1) :=
    D.contDiff_fingerPath.comp ((contDiff_const (c := (η, (1 : ℝ)))).prodMk contDiff_id)
  have hcpt : ∀ {f : ℝ → E}, Periodic f 1 → Continuous f → IsCompact (range f) :=
    fun hf hc => hf.image_uIcc one_ne_zero 0 ▸ isCompact_uIcc.image hc
  have hKS : Disjoint (range D.b ∪ range (D.fingerPath η 1)) S := by
    rw [disjoint_union_left]
    refine ⟨?_, ?_⟩ <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨t, rfl⟩
    · simpa using D.spectators_annulus 0 (left_mem_Icc.2 D.width_pos.le) t
    · exact D.fingerPath_notMem ⟨hη.1.le, hη.2⟩ ⟨zero_le_one, le_rfl⟩ t
  obtain ⟨U, V, hU, hV, hKU, hSV, hUV⟩ := normal_separation
    ((hcpt D.periodic_b D.smooth_b.continuous).union
      (hcpt (D.periodic_fingerPath η 1) hff.continuous)).isClosed
    D.isClosed_spectators hKS
  have hU₁ : ∀ t, D.sideTube (t, 0) ∈ U := fun t => hKU (.inl ⟨t + 3 / 16, by
    rw [SlideData.sideTube, D.isBlendable_side.middle]⟩)
  have hU₂ : ∀ t, D.fingerTube η (t, 0) ∈ U := fun t => hKU (.inr ⟨t + 1 / 16, by
    rw [SlideData.fingerTube, (D.isBlendable_finger η).middle]⟩)
  obtain ⟨δ₀, hδ₀, h8, hemb⟩ := hp.exists_plumbEmbedding hU hU₁ hU₂
  obtain ⟨δ₁, hδ₁, -, hplumb⟩ := hp.exists_plumb hU hU₁ hU₂
  set δ := min (min δ₀ δ₁) δ' with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) hδ'
  obtain ⟨hΨ, hinj, ho, hrange, hval⟩ :=
    hemb δ ⟨hδ, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨-, -, hmem, hsep, -⟩ := hplumb δ ⟨hδ, (min_le_left _ _).trans (min_le_right _ _)⟩
  have hdom₁ : ∀ x r, |r| ≤ δ / 2 →
      (((x - 3 / 16, 0), r) : (ℝ × ℝ) × ℝ) ∈ plumbDomain δ ∧
      plumb D.sideTube (D.fingerTube η) δ ((x - 3 / 16, 0), r) = D.b x + r • D.vb x := by
    intro x r hr
    have h : |r| < δ := by linarith
    refine ⟨⟨.inr (by simp [nearInt, hδ]), h⟩, ?_⟩
    rw [(hval ((x - 3 / 16, 0), r) h).1 (by simp [nearInt, hδ])]
    simp [nearInt, D.sideTube_line]
  have hdom₂ : ∀ x r, |r| ≤ δ / 2 →
      (((0, x - 1 / 16), r) : (ℝ × ℝ) × ℝ) ∈ plumbDomain δ ∧
      plumb D.sideTube (D.fingerTube η) δ ((0, x - 1 / 16), r) =
        D.fingerPath η 1 x + r • D.fingerFraming η 1 x := by
    intro x r hr
    have h : |r| < δ := by linarith
    refine ⟨⟨.inl (by simp [nearInt, hδ]), h⟩, ?_⟩
    rw [(hval ((0, x - 1 / 16), r) h).2 (by simp [nearInt, hδ])]
    simp [nearInt, D.fingerTube_line]
  refine ⟨δ, hΨ, hinj, ho, ⟨V, hV⟩,
    ⟨hδ, (((min_le_left _ _).trans (min_le_left _ _)).trans h8)⟩, min_le_right _ _, hSV,
    hUV.mono_left hrange, fun r hr x => ?_, fun t z => ?_⟩
  · obtain ⟨hm, he⟩ := hdom₂ x r hr
    refine ⟨fun h => disjoint_left.1 hUV (hmem _ hm) (hSV (he.symm ▸ h)), fun y h => ?_,
      fun hr0 y h => ?_⟩
    · obtain ⟨hm', he'⟩ := hdom₂ y r hr
      rw [← he, ← he'] at h
      obtain ⟨-, -, h⟩ := hsep _ hm _ hm' h
      rw [nearInt, sub_eq_zero] at h
      exact ⟨round ((y - 1 / 16) - (x - 1 / 16)), by linarith⟩
    · obtain ⟨hm', he'⟩ := hdom₁ y (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)])
      rw [sub_eq_add_neg (D.b y), ← neg_smul, ← he, ← he'] at h
      have := (hsep _ hm _ hm' h).1
      simp only at this
      linarith
  · obtain ⟨e₁, e₂⟩ := plumbEmbedding_axes hp hδ hval t z
    exact ⟨e₁.trans (D.sideTube_line _ _), e₂.trans (D.fingerTube_line _ _ _)⟩

/-- The finger bent and raised at time `u`. -/
def raisedFinger (η s u : ℝ) (x : ℝ) : E :=
  D.fingerPath (η * moveStage 1 u) (moveStage 1 u) x +
    (s * moveStage 2 u) • D.fingerFraming (η * moveStage 1 u) (moveStage 1 u) x

/-- Two components at the sides of a band move, clear of the others, to the meridian above the
longitude in a thickened punctured torus that is away from the others. -/
theorem exists_plumbedSides (L : SpatialFramedLink) {i j : Fin L.numComponents} (hij : i ≠ j)
    {S : Set E} (D : SlideData S) (hS : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ S)
    (ha : D.a = L.curve i) (hva : D.va = L.framing i) (hb : D.b = L.curve j)
    (hvb : D.vb = L.framing j) :
    ∃ (η δ : ℝ)
      (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞
        (plumbEmbedding D.sideTube (D.fingerTube η) δ))
      (hinj : Injective (plumbEmbedding D.sideTube (D.fingerTube η) δ))
      (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
        (standardOrientation 3) (plumbEmbedding D.sideTube (D.fingerTube η) δ))
      (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (L₂ : SpatialFramedLink)
      (e : Fin L.numComponents ≃ Fin L₂.numComponents),
      η ∈ Ioc (0 : ℝ) 2 ∧ δ ∈ Ioc (0 : ℝ) (1 / 256) ∧ δ / 2 ≤ D.width ∧
      (∃ h : CircleReparam, ∀ t,
        L₂.curve (e j) t = D.b (h.toFun t) - (δ / 2) • D.vb (h.toFun t)) ∧
      (∀ t, ∀ q ∈ bandCube, |q 1| ≤ 19 / 10 → q 2 ∈ Icc 0 η →
        D.φ q ≠ D.b t - (δ / 2) • D.vb t) ∧
      Disjoint (range (plumbEmbedding D.sideTube (D.fingerTube η) δ))
        (V : Set (EuclideanSpace ℝ (Fin 3))) ∧
      L.IsIsotopicVia L₂ e ∧
      (∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ V ∧
        L₂.curve (e k) = L.curve k ∧ L₂.framing (e k) = L.framing k) ∧
      L₂.toFramedLink.band (e i) =
        (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).band (Fin.castAdd 1 (0 : Fin 1)) ∧
      L₂.toFramedLink.band (e j) =
        (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).band (Fin.natAdd 1 (0 : Fin 1)) := by
  obtain ⟨σ, hσ, η, hη, hclear⟩ := D.exists_clearance
  obtain ⟨ε, hε, hpush⟩ := exists_independent_push
    (D.contDiff_fingerPath.comp ((contDiff_const (c := (η, (1 : ℝ)))).prodMk contDiff_id))
    (D.contDiff_fingerFraming.comp ((contDiff_const (c := (η, (1 : ℝ)))).prodMk contDiff_id))
    (D.periodic_fingerPath η 1) (D.periodic_fingerFraming η 1) (D.independent_fingerPath η 1)
  obtain ⟨δ, hΨ, hinj, ho, V, hδ, hδm, hSV, hdisj, hraise, haxes⟩ :=
    D.exists_thinPlumbing hη (lt_min (lt_min hσ.1 hε) (show (0 : ℝ) < 1 / 256 by norm_num))
  have hδ' : δ ≤ min σ ε := hδm.trans (min_le_left _ _)
  set ρ := 4 * π * δ / 3 with hρdef
  have hρ : 0 < ρ := by have := hδ.1; positivity
  have hρ' : ρ ≤ 1 := by rw [hρdef]; nlinarith [pi_lt_four, pi_pos, hδ.2, hδ.1]
  obtain ⟨s, hsdef⟩ : ∃ s, s = δ / 2 := ⟨_, rfl⟩
  have hs : 0 < s := hsdef ▸ half_pos hδ.1
  have hsσ : s ≤ σ := by linarith [hδ'.trans (min_le_left σ ε), hδ.1]
  have hsε : s ≤ ε := by linarith [hδ'.trans (min_le_right σ ε), hδ.1]
  have hsw : s ∈ Ioc 0 D.width := ⟨hs, hsσ.trans hσ.2⟩
  have hdown : ∀ u, s * moveStage 0 u ∈ Icc 0 D.width := fun u =>
    ⟨mul_nonneg hs.le (moveStage_mem 0 u).1,
      (mul_le_of_le_one_right hs.le (moveStage_mem 0 u).2).trans hsw.2⟩
  have hheight : ∀ u, η * moveStage 1 u ∈ Icc 0 η := fun u =>
    ⟨mul_nonneg hη.1.le (moveStage_mem 1 u).1,
      mul_le_of_le_one_right hη.1.le (moveStage_mem 1 u).2⟩
  have hheight2 : ∀ u, η * moveStage 1 u ∈ Icc (0 : ℝ) 2 := fun u =>
    ⟨(hheight u).1, (hheight u).2.trans hη.2⟩
  have hup : ∀ u, 0 ≤ s * moveStage 2 u ∧ |s * moveStage 2 u| ≤ s := fun u =>
    ⟨mul_nonneg hs.le (moveStage_mem 2 u).1, by
      rw [abs_of_nonneg (mul_nonneg hs.le (moveStage_mem 2 u).1)]
      exact mul_le_of_le_one_right hs.le (moveStage_mem 2 u).2⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ → E, A = D.raisedFinger η s := ⟨_, rfl⟩
  obtain ⟨Av, hAv⟩ : ∃ Av : ℝ → ℝ → E,
      Av = fun u => D.fingerFraming (η * moveStage 1 u) (moveStage 1 u) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ → E,
      B = fun u x => D.b x - (s * moveStage 0 u) • D.vb x := ⟨_, rfl⟩
  have hA₀ : ∀ u, moveStage 2 u = 0 →
      A u = D.fingerPath (η * moveStage 1 u) (moveStage 1 u) := fun u e =>
    funext fun x => by simp [hA, raisedFinger, e]
  have hA₁ : ∀ u, moveStage 1 u = 1 → A u = (fun x =>
      D.fingerPath η 1 x + (s * moveStage 2 u) • D.fingerFraming η 1 x) ∧
      Av u = D.fingerFraming η 1 := fun u e =>
    ⟨funext fun x => by simp [hA, raisedFinger, e], by simp [hAv, e]⟩
  have hup' : ∀ u, |s * moveStage 2 u| ≤ δ / 2 := fun u => (hup u).2.trans hsdef.le
  have hAinj : ∀ u x y, A u x = A u y → ∃ n : ℤ, y = x + n := fun u x y e => by
    rcases moveStage_cases u with ⟨h0, -⟩ | ⟨h1, -⟩
    · rw [hA₀ u h0] at e
      exact D.fingerPath_injective (hheight2 u) (moveStage_mem 1 u) e
    · rw [(hA₁ u h1).1] at e
      exact (hraise _ (hup' u) x).2.1 y e
  have hAS : ∀ u x, A u x ∉ S := fun u x => by
    rcases moveStage_cases u with ⟨h0, -⟩ | ⟨h1, -⟩
    · rw [hA₀ u h0]
      exact D.fingerPath_notMem (hheight2 u) (moveStage_mem 1 u) x
    · rw [(hA₁ u h1).1]
      exact (hraise _ (hup' u) x).1
  have hAB : ∀ u x y, A u x ≠ B u y := fun u x y e => by
    simp only [hB] at e
    rcases moveStage_cases u with ⟨h0, h | h⟩ | ⟨h1, h⟩
    · rw [hA₀ u h0, h, mul_zero, D.fingerPath_zero.1] at e
      exact D.annulus_ne_a _ (hdown u) y x e.symm
    · rw [hA₀ u h0, h, mul_one] at e
      exact D.fingerPath_ne_annulus hη hsw (fun t q => hclear s ⟨hs, hsσ⟩ t q)
        (hheight u) (moveStage_mem 1 u) x y e
    · rw [(hA₁ u h1).1, h, mul_one] at e
      exact (hraise _ (hup' u) x).2.2 (hup u).1 y (hsdef ▸ e)
  have hAind : ∀ u x, LinearIndependent ℝ ![deriv (A u) x, Av u x] := fun u x => by
    rcases moveStage_cases u with ⟨h0, -⟩ | ⟨h1, -⟩
    · rw [hA₀ u h0, hAv]
      exact D.independent_fingerPath _ _ x
    · rw [(hA₁ u h1).1, (hA₁ u h1).2]
      exact hpush _ ((hup u).2.trans hsε) x
  have hst : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => moveStage k q.1 := fun k =>
    (contDiff_moveStage k).comp contDiff_fst
  have hpar : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((η * moveStage 1 q.1, moveStage 1 q.1), q.2) :=
    ((contDiff_const.mul (hst 1)).prodMk (hst 1)).prodMk contDiff_snd
  have hAvc : ContDiff ℝ ∞ (uncurry Av) := by
    rw [hAv]
    exact D.contDiff_fingerFraming.comp hpar
  have hAc : ContDiff ℝ ∞ (uncurry A) := by
    rw [hA]
    exact (D.contDiff_fingerPath.comp hpar).add
      ((contDiff_const.mul (hst 2)).smul (D.contDiff_fingerFraming.comp hpar))
  have hBc : ContDiff ℝ ∞ (uncurry B) := by
    rw [hB]
    exact (D.smooth_b.comp contDiff_snd).sub
      ((contDiff_const.mul (hst 0)).smul (D.smooth_vb.comp contDiff_snd))
  have hshare : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  set scale : ℝ → ℝ := fun u => 1 - smoothTransition u + smoothTransition u * δ with hscale
  have hscale0 : ∀ u, scale u ≠ 0 := fun u => by
    have h : 0 < scale u := by
      simp only [hscale]
      rcases (hshare u).2.lt_or_eq with hlt | heq
      · linarith [mul_nonneg (hshare u).1 hδ.1.le]
      · rw [heq]; linarith [hδ.1]
    exact h.ne'
  have hscalec : ContDiff ℝ ∞ fun q : ℝ × ℝ => scale q.1 :=
    ((contDiff_const.sub smoothTransition.contDiff).add
      (smoothTransition.contDiff.mul contDiff_const)).comp contDiff_fst
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ → ℝ → ℝ,
      θ = fun c u => squashTime ρ c (smoothTransition u) := ⟨_, rfl⟩
  have hθu : ∀ c u, ContDiff ℝ ∞ (θ c u) ∧ (∀ t, θ c u (t + 1) = θ c u t + 1) ∧
      ∀ t, 0 < deriv (θ c u) t := fun c u => by
    subst hθ
    exact ⟨(contDiff_squashTime ρ c).comp (contDiff_const.prodMk contDiff_id),
      squashTime_add_one ρ c _, deriv_squashTime_pos hρ hρ' c (hshare u)⟩
  have hθc : ∀ c, ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, θ c q.1 q.2) := fun c => by
    subst hθ
    exact contDiff_fst.prodMk ((contDiff_squashTime ρ c).comp
      ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
  have hθinj : ∀ c u x y (n : ℤ), θ c u y = θ c u x + n → y = x + n := fun c u x y n h => by
    subst hθ
    exact squashTime_eq hρ hρ' c (hshare u) h
  have hAp : ∀ u, Periodic (A u) 1 := fun u x => by
    simp only [hA, raisedFinger, D.periodic_fingerPath _ _ x, D.periodic_fingerFraming _ _ x]
  have hBp : ∀ u, Periodic (B u) 1 := fun u x => by
    simp only [hB, D.periodic_b x, D.periodic_vb x]
  have hAf : ∀ u, IsFraming (fun t => A u (θ (1 / 16) u t))
      (fun t => scale u • Av u (θ (1 / 16) u t)) ∧
      ∀ t, deriv (fun t => A u (θ (1 / 16) u t)) t ≠ 0 := fun u =>
    isFraming_comp (γ := A u) (v := Av u) (hAc.comp ((contDiff_const (c := u)).prodMk contDiff_id))
      (hAvc.comp ((contDiff_const (c := u)).prodMk contDiff_id))
      (by rw [hAv]; exact D.periodic_fingerFraming _ _) (hAind u)
      (hθu _ u).1 (hθu _ u).2.1 (hθu _ u).2.2 (hscale0 u)
  have hBf : ∀ u, IsFraming (fun t => B u (θ (3 / 16) u t))
      (fun t => scale u • D.vb (θ (3 / 16) u t)) ∧
      ∀ t, deriv (fun t => B u (θ (3 / 16) u t)) t ≠ 0 := fun u =>
    isFraming_comp (γ := B u) (v := D.vb) (hBc.comp ((contDiff_const (c := u)).prodMk contDiff_id))
      D.smooth_vb D.periodic_vb (by rw [hB]; exact D.independent_b _ (hdown u))
      (hθu _ u).1 (hθu _ u).2.1 (hθu _ u).2.2 (hscale0 u)
  have hθ0 : ∀ c t, θ c 0 t = t := fun c t => by
    simp [hθ, squashTime, smoothTransition.zero]
  obtain ⟨L₂, e, hiso, hothers, ⟨hci, hvi⟩, hcj, hvj⟩ := exists_isotopic_of_two L hij
    (P := fun u t => A u (θ (1 / 16) u t)) (Pv := fun u t => scale u • Av u (θ (1 / 16) u t))
    (Q := fun u t => B u (θ (3 / 16) u t)) (Qv := fun u t => scale u • D.vb (θ (3 / 16) u t))
    (hAc.comp (hθc _)) (hscalec.smul (hAvc.comp (hθc _))) (hBc.comp (hθc _))
    (hscalec.smul (D.smooth_vb.comp (contDiff_snd.comp (hθc _))))
    (fun u t => by simp only [(hθu _ u).2.1 t, hAp u _])
    (fun u t => by simp only [(hθu _ u).2.1 t, hBp u _]) hAf hBf
    (fun u x y h => (hAinj u _ _ h).imp fun n hn => hθinj _ u x y n hn)
    (fun u x y h => by
      rw [hB] at h
      exact ((D.injective_annulus _ (hdown u) _ (hdown u) _ _ h).2).imp
        fun n hn => hθinj _ u x y n hn)
    (fun u x y => hAB u _ _)
    (fun u x k hki hkj y h => hAS u _ (hS k hki hkj ⟨y, h.symm⟩))
    (fun u x k hki hkj y h => by
      rw [hB] at h
      refine D.spectators_annulus _ (hdown u) (θ (3 / 16) u x) ?_
      exact hS k hki hkj ⟨y, h.symm⟩)
    (funext fun t => by simp [hA, raisedFinger, hθ0, moveStage_zero, D.fingerPath_zero.1, ha])
    (funext fun t => by
      simp [hAv, hscale, hθ0, moveStage_zero, smoothTransition.zero, D.fingerPath_zero.2, hva])
    (funext fun t => by simp [hB, hθ0, moveStage_zero, hb])
    (funext fun t => by simp [hscale, hθ0, smoothTransition.zero, hvb])
  have hθ1 : ∀ c t, θ c 1 t = squeeze ρ (2 * π * t) / (2 * π) + c := fun c t => by
    simp only [hθ, squashTime, smoothTransition.one, one_mul]
    ring
  refine ⟨η, δ, hΨ, hinj, ho, V, L₂, e, hη, ⟨hδ.1, hδm.trans (min_le_right _ _)⟩,
    hsdef ▸ hsσ.trans hσ.2,
    ⟨⟨θ (3 / 16) 1, (hθu _ 1).1, (hθu _ 1).2.2, (hθu _ 1).2.1⟩, fun t => by
      rw [hcj, hB]
      simp only [moveStage_one (Nat.zero_le 2), mul_one, hsdef]⟩,
    fun t q hq hy hz => hclear (δ / 2) ⟨half_pos hδ.1, hsdef ▸ hsσ⟩ t q hq hy hz, hdisj, hiso,
    ?_, ?_, ?_⟩
  · intro k hki hkj
    exact ⟨(hS k hki hkj).trans hSV, hothers k hki hkj⟩
  · funext t
    rw [(plumbedPair_band hΨ hinj ho.injective_mfderiv x₂ x₁ t (coe_x₂ t) (coe_x₁ t)).1,
      tangentMap_puncturedPoint_of_affine hΨ
        (P := D.fingerPath η 1 (θ (1 / 16) 1 t) + (-δ) • D.fingerFraming η 1 (θ (1 / 16) 1 t))
        (Q := (2 * δ) • D.fingerFraming η 1 (θ (1 / 16) 1 t))
        (fun z => by rw [(haxes t z).2, hθ1]; module) _ (by norm_num)]
    change (⟨L₂.curve (e i) t, L₂.framing (e i) t⟩ : TangentBundle (𝓡 3) E) = _
    rw [hci, hvi]
    simp only [hAv, moveStage_one one_le_two, mul_one, hscale, smoothTransition.one]
    congr 1
    · rw [hA]
      simp only [raisedFinger, moveStage_one le_rfl, moveStage_one one_le_two, mul_one, hsdef]
      module
    · rw [sub_self, zero_add, one_mul]
      exact (congrArg (fun a : ℝ => a • D.fingerFraming η 1 (θ (1 / 16) 1 t))
        (by ring : δ = 1 / 2 * (2 * δ))).trans (mul_smul _ _ _)
  · funext t
    rw [(plumbedPair_band hΨ hinj ho.injective_mfderiv x₂ x₁ t (coe_x₂ t) (coe_x₁ t)).2,
      tangentMap_puncturedPoint_of_affine hΨ
        (P := D.b (θ (3 / 16) 1 t) + (-δ) • D.vb (θ (3 / 16) 1 t))
        (Q := (2 * δ) • D.vb (θ (3 / 16) 1 t))
        (fun z => by rw [(haxes t z).1, hθ1]; module) _ (by norm_num)]
    change (⟨L₂.curve (e j) t, L₂.framing (e j) t⟩ : TangentBundle (𝓡 3) E) = _
    rw [hcj, hvj]
    simp only [hscale, smoothTransition.one]
    congr 1
    · rw [hB]
      simp only [moveStage_one (Nat.zero_le 2), mul_one, hsdef]
      module
    · rw [sub_self, zero_add, one_mul]
      exact (congrArg (fun a : ℝ => a • D.vb (θ (3 / 16) 1 t))
        (by ring : δ = 1 / 2 * (2 * δ))).trans (mul_smul _ _ _)

end SlideData

end Canon.Skein.Slide

end
