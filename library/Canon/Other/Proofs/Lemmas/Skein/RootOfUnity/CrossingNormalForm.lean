import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreArcs
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreSimilarity
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CrossingStraightening
import Canon.Other.Proofs.Skein.ModelBox
import Mathlib.Topology.Compactness.Compact

/-!
# The normal form of a crossing with the core

A link off the core that crosses the core in a ball, over it or under it, is isotopic off the core
to a link that runs in the unit tube along a standard tip on one of the two sides. The part of the
link outside the tube does not depend on the side.

## Main results

* `Canon.SolidTorus.exists_crossing_normalForm`
-/

noncomputable section

open Set Function Metric Filter Bundle Real
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

open Skein (modelBox bend vertical)
open Skein.LineKink (framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {τ : Circle × ℂ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}

lemma levelPoint_eq (q : ℝ × ℝ) :
    levelPoint q = q.1 • EuclideanSpace.single 0 1 + q.2 • vertical := by
  ext k
  fin_cases k <;> simp [levelPoint, vertical]

lemma levelPoint_mem_modelBox {q : ℝ × ℝ} :
    levelPoint q ∈ modelBox ↔ |q.1| < 1 ∧ |q.2| < 1 := by
  simp [levelPoint, modelBox, Fin.forall_fin_succ]

lemma levelPoint_injective : Injective levelPoint := fun p q e =>
  Prod.ext (by simpa [levelPoint] using congrArg (fun v => v 0) e)
    (by simpa [levelPoint] using congrArg (fun v => v 2) e)

lemma levelPoint_zero : levelPoint 0 = 0 := by simp [levelPoint_eq]

/-- A graph over the first axis with vertical framing is a band in the ball. -/
lemma isBandAt_levelPoint (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) I φ p)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    IsBandAt (fun y => framed I φ (levelPoint (y, f y), vertical)) x := by
  refine ⟨(Skein.LineKink.contMDiff_framed hφ).comp (((contDiff_levelPoint.comp
    (contDiff_id.prodMk hf)).prodMk contDiff_const).contMDiff) x, ?_⟩
  have hd : HasDerivAt (fun y => levelPoint (y, f y))
      (EuclideanSpace.single 0 1 + deriv f x • vertical) x := by
    simp only [levelPoint_eq]
    simpa using ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
      ((hf.differentiable (by simp) x).hasDerivAt.smul_const vertical)
  refine Skein.LineKink.linearIndependent_framed hφ hφd hd ?_
  rw [LinearIndependent.pair_iff]
  intro a b e
  have ha : a = 0 := by simpa [vertical] using congrArg (fun v => v 0) e
  exact ⟨ha, by simpa [vertical, ha] using congrArg (fun v => v 2) e⟩

omit [IsManifold I ∞ M] in
/-- A closed set off the core misses a thin tube. -/
lemma exists_tube_disjoint [T2Space M] (hτ : Continuous τ) {S : Set M} (hS : IsClosed S)
    (hoff : S ⊆ coreComplement τ) :
    ∃ ρ > 0, ∀ p : Circle × ℂ, ‖p.2‖ < ρ → τ p ∉ S := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℂ))) (hS.isOpen_compl.preimage hτ) (by
      rintro ⟨z, w⟩ ⟨-, rfl⟩ hz
      exact (mem_coreComplement hτ).1 (hoff hz) ⟨z, rfl⟩)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  exact ⟨ρ, hρ, fun p hp => huv ⟨hu trivial, hball (mem_ball_zero_iff.2 hp)⟩⟩

variable [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E]
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (hb : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ p))
  (hφ : ContMDiff (𝓡 3) I ∞ φ) (hφd : ∀ p, Bijective (mfderiv (𝓡 3) I φ p))
  (hφe : Topology.IsOpenEmbedding φ)
  (hoff : ∀ q : ℝ × ℝ, |q.1| < 1 → |q.2| < 1 → q ≠ 0 → φ (levelPoint q) ∈ coreComplement τ)
  {C : Set (TangentBundle I M)}

include hφ hφd hφe hoff in
/-- A strand over or under the centre is lowered to a small tip, off the core. -/
lemma exists_isIsotopic_tipProfile [Nonempty (coreComplement τ)] (o : ManifoldOrientation I M)
    {σ ρ : ℝ} (hσ : |σ| = 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {L : FramedLink I (coreComplement τ)}
    (hL : HoldsArc (φ '' modelBox) C 1
      (fun x => tangentMap (𝓡 3) I φ ⟨levelPoint (x, σ * bend (x ^ 2)), vertical⟩)
      (L.map contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv)) :
    ∃ L' : FramedLink I (coreComplement τ), L.IsIsotopic L' ∧
      HoldsArc (φ '' modelBox) C 1
        (fun x => framed I φ (levelPoint (x, tipProfile σ ρ x), vertical))
        (L'.map contMDiff_subtype_val Subtype.val_injective
          (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv) := by
  set h : ℝ × ℝ → ℝ := fun p => (1 - smoothTransition p.1) * (σ * bend (p.2 ^ 2)) +
    smoothTransition p.1 * tipProfile σ ρ p.2 with hh
  have hs : ContDiff ℝ ∞ h :=
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      (contDiff_const.mul (Skein.contDiff_bend.comp (contDiff_snd.pow 2)))).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul
        ((contDiff_tipProfile σ ρ).comp contDiff_snd))
  have hlt : ∀ p, |h p| < 1 := fun p => by
    have hT := smoothTransition.nonneg p.1
    have hT' := smoothTransition.le_one p.1
    have h1 : |σ * bend (p.2 ^ 2)| ≤ 1 / 2 := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (Skein.bend_nonneg _)]
      linarith [Skein.bend_le (p.2 ^ 2)]
    have h2 : |tipProfile σ ρ p.2| ≤ 1 / 2 := (abs_tipProfile_le hσ hρ _).trans (by linarith)
    refine lt_of_le_of_lt (b := (1 / 2 : ℝ)) ?_ (by norm_num)
    rw [abs_le] at h1 h2 ⊢
    simp only [hh]
    constructor <;> nlinarith
  set P : ℝ × ℝ → TangentBundle I M := fun p => framed I φ (levelPoint (p.2, h p), vertical)
  have harc : ∀ p : ℝ × ℝ, |p.2| < 1 → (P p).proj ∈ φ '' modelBox := fun p hp =>
    ⟨_, levelPoint_mem_modelBox.2 ⟨hp, hlt p⟩, rfl⟩
  have hfam : IsArcFamily (φ '' modelBox) 1 P := by
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ P := (Skein.LineKink.contMDiff_framed hφ).comp
      ((contDiff_levelPoint.comp (contDiff_snd.prodMk hs)).prodMk contDiff_const).contMDiff
    refine ⟨hsm, fun s => ⟨fun x _ => isBandAt_levelPoint hφ (fun p => (hφd p).injective)
      (hs.comp (contDiff_const.prodMk contDiff_id)) x,
      (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I : M → Type _)).continuous.comp
        (hsm.continuous.comp (Continuous.prodMk_right s)),
      fun x hx => harc (s, x) (abs_lt.2 hx), fun x hx => ?_, fun x _ y _ e => ?_⟩, fun s x hx => ?_⟩
    · rintro ⟨p, hp, e⟩
      rw [hφe.injective e, levelPoint_mem_modelBox] at hp
      exact hp.1.ne hx
    · exact congrArg Prod.fst (levelPoint_injective (hφe.injective e))
    · simp only [P, hh, Skein.bend_eq_zero (show 1 / 4 ≤ x ^ 2 by nlinarith [sq_abs x]),
        tipProfile_eq_zero hρ (show ρ / 2 ≤ |x| by linarith), mul_zero, add_zero]
  have hne : ∀ s, ∀ x ∈ Ioo (-1 : ℝ) 1, (P (s, x)).proj ∈ coreComplement τ := fun s x hx => by
    refine hoff _ (abs_lt.2 hx) (hlt (s, x)) fun e => ?_
    obtain rfl : x = 0 := congrArg Prod.fst e
    have h0 : h (s, 0) = 0 := congrArg Prod.snd e
    have hpos : 0 < (1 - smoothTransition s) * bend 0 + smoothTransition s * (ρ / 2) := by
      rcases (smoothTransition.nonneg s).eq_or_lt with e' | e'
      · rw [← e']; simpa using Skein.bend_pos (by norm_num : (0 : ℝ) < 1 / 4)
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (by linarith [smoothTransition.le_one s]) (Skein.bend_nonneg _))
          (mul_pos e' (by linarith))
    have : σ * ((1 - smoothTransition s) * bend 0 + smoothTransition s * (ρ / 2)) = h (s, 0) := by
      simp [hh, tipProfile, tipHeight_zero]
      ring
    rw [h0] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · simp [h1] at hσ
    · linarith
  have e₀ : (fun x => P (0, x)) =
      fun x => tangentMap (𝓡 3) I φ ⟨levelPoint (x, σ * bend (x ^ 2)), vertical⟩ :=
    funext fun x => congrArg (fun y => framed I φ (levelPoint (x, y), vertical)) <| by simp [h]
  have e₁ : (fun x => P (1, x)) =
      fun x => framed I φ (levelPoint (x, tipProfile σ ρ x), vertical) :=
    funext fun x => congrArg (fun y => framed I φ (levelPoint (x, y), vertical)) <| by simp [h]
  obtain ⟨L', hi', hL'⟩ := exists_isIsotopic_of_arcFamily (o := o) (τ := τ) hfam hne (L := L)
      (e₀ ▸ hL)
  exact ⟨L', hi', e₁ ▸ hL'⟩

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
include hτ hi hb hφ hφd hφe hoff in
/-- A small tip is turned, off the core, into a standard one in a thin tube. -/
lemma exists_straight_arcFamily {ψ : ℝ × ℝ → ℝ × ℂ} {w a : ℂ} {δ₀ : ℝ}
    (h : IsCrossingChart I τ φ ψ w a δ₀) {κ : ℝ} (hκ : |κ| = 1) (hκa : 0 < κ * a.im)
    (hC : closure (TotalSpace.proj '' C) ⊆ coreComplement τ)
    (hends : ∀ x : ℝ, |x| = 1 → φ (levelPoint (x, 0)) ∈ coreComplement τ) :
    ∃ ρ > 0, ρ ≤ 1 ∧ Disjoint (TotalSpace.proj '' C) (τ '' (univ ×ˢ ball 0 (‖w‖ * ρ))) ∧
      ∃ P : ℝ → ℝ × ℝ → TangentBundle I M, ∀ σ : ℝ, |σ| = 1 →
        IsArcFamily (φ '' modelBox) 1 (P σ) ∧
        (∀ s, ∀ x ∈ Ioo (-1 : ℝ) 1, (P σ (s, x)).proj ∈ coreComplement τ) ∧
        (∀ x ∈ Ioo (-1 : ℝ) 1,
          P σ (0, x) = framed I φ (levelPoint (x, tipProfile σ ρ x), vertical)) ∧
        (∀ x : ℝ, |x| ≤ ρ → P σ (1, x) = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ
          (coverPoint ((ψ 0).1, w * planeMap (κ * Complex.I) (x, tipProfile σ ρ x))
            (2 * π, 0))) ∧
        ∀ x : ℝ, ρ ≤ |x| → |x| < 1 →
          P σ (1, x) = P 1 (1, x) ∧ (P σ (1, x)).proj ∉ τ '' (univ ×ˢ ball 0 (‖w‖ * ρ)) := by
  have hw := norm_pos_iff.2 h.scale_ne_zero
  obtain ⟨r, hr, hrδ, K, hK, hstr⟩ := h.exists_straightening
  set r₁ := min r (1 / 2)
  have hr₁ : 0 < r₁ := lt_min hr one_half_pos
  -- the part of the axis far from the centre
  set O : Set M := (fun x : ℝ => φ (levelPoint (x, 0))) '' (Icc (-1) 1 ∩ {x | r₁ ≤ |x|})
  have hO : IsCompact O := (isCompact_Icc.inter_right (isClosed_le continuous_const
    continuous_abs)).image (hφ.continuous.comp (contDiff_levelPoint.continuous.comp
      (Continuous.prodMk_left 0)))
  have hOoff : O ⊆ coreComplement τ := by
    rintro - ⟨x, ⟨⟨hx, hx'⟩, hx1⟩, rfl⟩
    rcases (abs_le.2 ⟨hx, hx'⟩).eq_or_lt with e | e
    · exact hends x e
    · exact hoff _ e (by norm_num) fun e' => by
        have hx0 : x = 0 := congrArg Prod.fst e'
        rw [mem_ofPred_eq, hx0, abs_zero] at hx1
        linarith
  obtain ⟨ρ₂, hρ₂, hS⟩ := exists_tube_disjoint hτ.continuous
    (isClosed_closure.union hO.isClosed) (union_subset hC hOoff)
  -- near the centre everything stays in the ball and away from that part
  set W : Set M := φ '' modelBox \ O
  have hW : IsOpen W := by
    refine (hφe.isOpenMap _ ?_).sdiff hO.isClosed
    simp only [modelBox, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have h0W : τ (cover (ψ 0)) ∈ W := by
    rw [h.point 0 (by simpa using h.pos), levelPoint_zero]
    refine ⟨mem_image_of_mem φ fun i => by simp, ?_⟩
    rintro ⟨x, ⟨-, hx⟩, e⟩
    have : (x, (0 : ℝ)) = 0 := levelPoint_injective ((hφe.injective e).trans levelPoint_zero.symm)
    have hx0 : x = 0 := congrArg Prod.fst this
    rw [mem_ofPred_eq, hx0, abs_zero] at hx
    linarith
  obtain ⟨η, hη, hηW⟩ := Metric.isOpen_iff.1
    (hW.preimage (hτ.continuous.comp contMDiff_cover.continuous)) _ h0W
  obtain ⟨δ₁, hδ₁, hψ0⟩ := Metric.continuousAt_iff.1
    (h.smooth 0 (by simpa using h.pos)).continuousAt η hη
  set δ := min (r₁ / 3) (min (δ₁ / 3) (η / (8 * ‖w‖)))
  have hδ : 0 < δ := by positivity
  have hδr : 3 * δ ≤ r₁ := by linarith [min_le_left (r₁ / 3) (min (δ₁ / 3) (η / (8 * ‖w‖)))]
  have hδδ₁ : 3 * δ ≤ δ₁ := by
    linarith [(min_le_right (r₁ / 3) (min (δ₁ / 3) (η / (8 * ‖w‖)))).trans (min_le_left _ _)]
  have hδη : 8 * ‖w‖ * δ ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1
      ((min_le_right _ _).trans (min_le_right (δ₁ / 3) _))
  set ρ := min (δ / 2) (min (δ / (2 * K)) (ρ₂ / ‖w‖))
  have hρ : 0 < ρ := by positivity
  have hρδ : ρ ≤ δ / 2 := min_le_left _ _
  have hρK : ρ * (2 * K) ≤ δ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hρw : ‖w‖ * ρ ≤ ρ₂ := by
    rw [mul_comm]
    exact (le_div_iff₀ hw).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hρ1 : ρ ≤ 1 := by linarith [min_le_right r (1 / 2)]
  have htube : ∀ x ∈ τ '' (univ ×ˢ ball 0 (‖w‖ * ρ)), x ∉ closure (TotalSpace.proj '' C) ∪ O := by
    rintro - ⟨p, ⟨-, hp⟩, rfl⟩
    exact hS p ((mem_ball_zero_iff.1 hp).trans_le hρw)
  refine ⟨ρ, hρ, hρ1, disjoint_left.2 fun x hx hx' => htube x hx' (Or.inl (subset_closure hx)), ?_⟩
  set X : ℝ → ℝ × ℝ → ℝ × ℂ := fun σ => straightPoint ψ w κ σ δ ρ
  set Y : ℝ → ℝ × ℝ → ℝ × ℂ := fun σ => straightFrame ψ w κ σ δ ρ
  set Q : ℝ → ℝ × ℝ → TangentBundle I M := fun σ p =>
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (X σ p) (Y σ p))
  set line : ℝ → TangentBundle I M := fun x => framed I φ (levelPoint (x, 0), vertical)
  let P : ℝ → ℝ × ℝ → TangentBundle I M := fun σ p => if |p.2| < r₁ then Q σ p else line p.2
  refine ⟨P, fun σ hσ => ?_⟩
  have hin : ∀ x, |x| < r₁ → |x| < r := fun x hx => hx.trans_le (min_le_left _ _)
  have hstr' := fun s => hstr κ σ δ ρ s hκ hκa hσ hρ (by linarith)
    (hδr.trans (min_le_left _ _))
  have hline : ∀ s x, 2 * δ ≤ |x| → |x| < r₁ → Q σ (s, x) = line x := fun s x hx hx' => by
    obtain ⟨e1, e2⟩ := straight_of_two_mul_le (ψ := ψ) (w := w) (κ := κ) (σ := σ) hδ hρ
      (by linarith) s hx
    simp only [Q, X, Y, e1, e2]
    exact (h.frame (x, 0) (by simpa [Prod.norm_def] using (hin x hx').trans_le hrδ)).symm
  have hPline : ∀ s x, 2 * δ ≤ |x| → P σ (s, x) = line x := fun s x hx => by
    simp only [P]
    split_ifs with hx'
    · exact hline s x hx hx'
    · rfl
  have hfar : ∀ s x, r₁ ≤ |x| → P σ (s, x) = line x := fun s x hx => hPline s x (by linarith)
  have hnear : ∀ s x, |x| < r₁ → P σ (s, x) = Q σ (s, x) := fun s x hx => if_pos hx
  have hnormq : ∀ x, |x| ≤ 2 * δ → ‖((x, tipProfile σ ρ x) : ℝ × ℝ)‖ ≤ 2 * δ := fun x hx => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hx ((abs_tipProfile_le hσ hρ x).trans (by linarith))
  have hcentre : ∀ s x, |x| ≤ 2 * δ → (P σ (s, x)).proj ∈ W := fun s x hx => by
    rw [hnear s x (by linarith)]
    refine hηW ((convex_ball (ψ 0) η) ?_ ?_ (sub_nonneg.2 (straightWeight_mem δ s x).2)
      (straightWeight_mem δ s x).1 (sub_add_cancel 1 _))
    · exact hψ0 (by rw [dist_zero_right]; linarith [hnormq x hx])
    · rw [mem_ball, dist_eq_norm, Prod.norm_def]
      simp only [Prod.fst_sub, sub_self, Prod.snd_sub, h.zero, sub_zero, norm_zero, norm_mul,
        max_lt_iff]
      refine ⟨hη, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (b := ‖planeMap _ _‖)
        (c := 4 * δ) ?_ hw.le) (by nlinarith)⟩
      rw [planeMap_apply]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, hκ, mul_one]
      linarith [abs_tipProfile_le hσ hρ x]
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (P σ) := by
    intro p
    by_cases hp : |p.2| < r₁
    · obtain ⟨h1, h2⟩ := contDiffAt_straight (ψ := ψ) (w := w) (κ := κ) (σ := σ) (δ := δ) (ρ := ρ)
        (fun q hq => h.smooth q (hq.trans_le hrδ)) (p := p) ((hstr' 0).2 p.2 (hin _ hp)).1
      refine (contMDiffAt_tubePoint hτ h1 h2).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        hp] with q hq
      exact hnear q.1 q.2 hq
    · refine ContMDiffAt.congr_of_eventuallyEq ((Skein.LineKink.contMDiff_framed hφ).comp
        ((contDiff_levelPoint.comp (contDiff_snd.prodMk (contDiff_const (c := (0 : ℝ))))).prodMk
          (contDiff_const (c := vertical))).contMDiff p) ?_
      filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous
        fun q : ℝ × ℝ => |q.2|)).mem_nhds (show 2 * δ < |p.2| by linarith [not_lt.1 hp])] with q hq
      exact hPline q.1 q.2 hq.le
  have hband : ∀ s x, IsBandAt (fun y => P σ (s, y)) x := fun s x => by
    by_cases hx : |x| < r₁
    · obtain ⟨h1, -, h3⟩ := (hstr' s).2 x (hin x hx)
      obtain ⟨c1, c2⟩ := contDiffAt_straight (ψ := ψ) (w := w) (κ := κ) (δ := δ)
        (fun q hq => h.smooth q (hq.trans_le hrδ)) (p := (s, x)) h1
      refine (isBandAt_tubePoint hτ (fun p => (hb p).injective)
        (c1.comp x (contDiff_const.prodMk contDiff_id).contDiffAt)
        (c2.comp x (contDiff_const.prodMk contDiff_id).contDiffAt) h3).congr ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
      exact hnear s y hy
    · refine (isBandAt_levelPoint hφ (fun p => (hφd p).injective)
        (contDiff_const (c := (0 : ℝ))) x).congr
        (Q := fun y => P σ (s, y)) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (show 2 * δ < |x| by linarith [not_lt.1 hx])] with y hy
      exact hPline s y hy.le
  have hmem : ∀ s x, |x| < 1 → (P σ (s, x)).proj ∈ φ '' modelBox := fun s x hx => by
    rcases le_total |x| (2 * δ) with h1 | h1
    · exact (hcentre s x h1).1
    · rw [hPline s x h1]
      exact ⟨_, levelPoint_mem_modelBox.2 ⟨hx, by norm_num⟩, rfl⟩
  have hmixed : ∀ s x y, |x| < r₁ → r₁ ≤ |y| → |y| < 1 →
      (P σ (s, x)).proj = (P σ (s, y)).proj → x = y := fun s x y hx hy hy1 e => by
    rw [hfar s y hy] at e
    rcases le_total |x| (2 * δ) with h1 | h1
    · exact absurd (e ▸ (⟨y, ⟨abs_le.1 hy1.le, hy⟩, rfl⟩ : _ ∈ O)) (hcentre s x h1).2
    · rw [hPline s x h1] at e
      exact congrArg Prod.fst (levelPoint_injective (hφe.injective e))
  refine ⟨⟨hsmooth, fun s => ⟨fun x _ => hband s x,
      (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I : M → Type _)).continuous.comp
        (hsmooth.continuous.comp (Continuous.prodMk_right s)),
      fun x hx => hmem s x (abs_lt.2 hx), fun x hx => ?_, fun x hx y hy e => ?_⟩, fun s x hx => ?_⟩,
    fun s x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hx1 => ?_⟩
  · rw [hfar s x (by rw [hx]; linarith [min_le_right r (1 / 2)])]
    rintro ⟨p, hp, e⟩
    rw [hφe.injective e, levelPoint_mem_modelBox] at hp
    exact hp.1.ne hx
  · rcases lt_or_ge |x| r₁ with h1 | h1 <;> rcases lt_or_ge |y| r₁ with h2 | h2
    · simp only [hnear s x h1, hnear s y h2] at e
      have e2 : (X σ (s, x)).2 = (X σ (s, y)).2 := congrArg (fun z : Circle × ℂ => z.2)
        (hi (a₁ := cover (X σ (s, x))) (a₂ := cover (X σ (s, y))) e)
      exact (hstr' s).1 (abs_lt.1 (hin x h1)) (abs_lt.1 (hin y h2))
        (congrArg (fun z => z / w) e2)
    · exact hmixed s x y h1 h2 (abs_lt.2 hy) e
    · exact (hmixed s y x h2 h1 (abs_lt.2 hx) e.symm).symm
    · simp only [hfar s x h1, hfar s y h2] at e
      exact congrArg Prod.fst (levelPoint_injective (hφe.injective e))
  · have := min_le_right r (1 / 2)
    rw [hfar s x (by linarith), hfar 0 x (by linarith)]
  · rcases lt_or_ge |x| r₁ with h1 | h1
    · rw [hnear s x h1]
      refine apply_mem_coreComplement hτ.continuous hi fun e => ?_
      obtain ⟨-, h3, -⟩ := (hstr' s).2 x (hin x h1)
      rw [show (straightPoint ψ w κ σ δ ρ (s, x)).2 = 0 from e, zero_div, norm_zero, mul_zero,
        norm_le_zero_iff, Prod.mk_eq_zero] at h3
      have h4 := h3.2
      rw [h3.1, tipProfile, zero_div, tipHeight_zero] at h4
      rcases mul_eq_zero.1 h4 with h5 | h5
      · simp [h5] at hσ
      · linarith
    · rw [hfar s x h1]
      exact hoff _ (abs_lt.2 hx) (by norm_num) fun e => by
        have hx0 : x = 0 := congrArg Prod.fst e
        rw [hx0, abs_zero] at h1
        linarith
  · rcases lt_or_ge |x| r₁ with h1 | h1
    · obtain ⟨e1, e2⟩ := straight_zero (ψ := ψ) (w := w) (κ := κ) (σ := σ) (δ := δ) (ρ := ρ) x
      rw [hnear 0 x h1]
      simp only [Q, X, Y, e1, e2]
      exact (h.frame _ (((hstr' 0).2 x (hin x h1)).1.trans_le hrδ)).symm
    · rw [hfar 0 x h1, tipProfile_eq_zero hρ (by linarith)]
  · obtain ⟨e1, e2⟩ := straight_one (ψ := ψ) (w := w) (κ := κ) (σ := σ) (ρ := ρ) hδ
      (x := x) (by linarith)
    rw [hnear 1 x (by linarith)]
    simp only [Q, X, Y, e1, e2]
  · have hg : ∀ σ' : ℝ, tipProfile σ' ρ x = 0 := fun σ' => tipProfile_eq_zero hρ (by linarith)
    refine ⟨?_, ?_⟩
    · simp only [P, Q, X, Y, straightPoint, straightFrame, hg]
    rcases lt_or_ge |x| r₁ with h1 | h1
    · rw [hnear 1 x h1]
      rintro ⟨p, ⟨-, hp⟩, e⟩
      have hle : ‖w‖ * ρ ≤ ‖(X σ (1, x)).2‖ := by
        rcases le_or_gt |x| (δ / 2) with h2 | h2
        · rw [show X σ (1, x) = _ from (straight_one hδ h2).1]
          simp [hg, mul_le_mul_iff_of_pos_left hw, hx]
        · obtain ⟨-, h3, -⟩ := (hstr' 1).2 x (hin x h1)
          rw [norm_div, ← mul_div_assoc, le_div_iff₀ hw] at h3
          have h4 : |x| ≤ ‖((x, tipProfile σ ρ x) : ℝ × ℝ)‖ :=
            norm_fst_le ((x, tipProfile σ ρ x) : ℝ × ℝ)
          refine le_of_mul_le_mul_left (a := K) ?_ hK
          nlinarith
      rw [hi e, mem_ball_zero_iff] at hp
      exact not_lt.2 hle hp
    · rw [hfar 1 x h1]
      exact fun hx' => htube _ hx' (Or.inr ⟨x, ⟨abs_le.1 hx1.le, h1⟩, rfl⟩)

include hτ hi hb hφ hφd hφe hoff in
/-- A crossing with the core has a normal form, with one outer part for both sides. -/
theorem exists_crossing_normalForm (o : ManifoldOrientation I M)
    (hcore : ∀ y : ℝ, |y| < 1 → φ (EuclideanSpace.single 1 y) ∈ range fun u : Circle => τ (u, 0))
    (hC : closure (TotalSpace.proj '' C) ⊆ coreComplement τ)
    (hends : ∀ x : ℝ, |x| = 1 → φ (levelPoint (x, 0)) ∈ coreComplement τ) :
    ∃ κ : ℝ, |κ| = 1 ∧ ∃ C' : Set (TangentBundle I M), ∀ σ : ℝ, |σ| = 1 →
      ∀ L : FramedLink I (coreComplement τ),
        HoldsArc (φ '' modelBox) C 1
          (fun x => tangentMap (𝓡 3) I φ ⟨levelPoint (x, σ * bend (x ^ 2)), vertical⟩)
          (L.map contMDiff_subtype_val Subtype.val_injective
            (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv) →
        ∃ L' : FramedLink I (coreComplement τ), L.IsIsotopic L' ∧
          HoldsArc (τ '' (univ ×ˢ ball 0 1)) C' 1
            (fun ξ => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (tipBand (κ * σ) ξ))
            (L'.map contMDiff_subtype_val Subtype.val_injective
              (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv) := by
  have : Nonempty (coreComplement τ) :=
    ⟨⟨τ (1, 1), apply_mem_coreComplement hτ.continuous hi one_ne_zero⟩⟩
  obtain ⟨ψ, w, a, δ₀, h⟩ := exists_isCrossingChart hτ hi hb hφ hφd hcore
  set κ : ℝ := if 0 < a.im then 1 else -1
  have hκ : |κ| = 1 := by simp only [κ]; split_ifs <;> simp
  have hκa : 0 < κ * a.im := by
    simp only [κ]
    split_ifs with ha
    · simpa using ha
    · simpa using lt_of_le_of_ne (not_lt.1 ha) h.im_ne_zero
  obtain ⟨ρ, hρ, hρ1, hdisj, P, hP⟩ :=
    exists_straight_arcFamily hτ hi hb hφ hφd hφe hoff h hκ hκa hC hends
  have hw := h.scale_ne_zero
  have hρc : ((w : ℂ) * (ρ : ℂ)) ≠ 0 := mul_ne_zero hw (Complex.ofReal_ne_zero.2 hρ.ne')
  set c : ℂ := (w * (ρ : ℂ))⁻¹
  obtain ⟨g, hg, hgtube, hgiso⟩ := exists_core_similarity hτ hi hb o (-(ψ 0).1)
    (inv_ne_zero hρc) (R₀ := ‖w‖ * ρ) (mul_pos (norm_pos_iff.2 hw) hρ)
  have hcR : ‖c‖ * (‖w‖ * ρ) = 1 := by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, inv_mul_cancel₀]
    exact (mul_pos (norm_pos_iff.2 hw) hρ).ne'
  rw [hcR] at hgtube
  refine ⟨κ, hκ, tangentMap I I g '' (C ∪ (fun x => P 1 (1, x)) '' {x | |x| < 1 ∧ ρ ≤ |x|}),
    fun σ hσ L hL => ?_⟩
  obtain ⟨hfam, hne, h0, hinner, houter⟩ := hP σ hσ
  obtain ⟨L₁, hi₁, hL₁⟩ := exists_isIsotopic_tipProfile hφ hφd hφe hoff o hσ hρ hρ1 hL
  obtain ⟨L₂, hi₂, hL₂⟩ := exists_isIsotopic_of_arcFamily (o := o) (τ := τ) hfam hne
    (L := L₁) ⟨hL₁.1, by rw [hL₁.2, image_congr h0]⟩
  obtain ⟨L₃, hi₃, hL₃⟩ := hgiso L₂
  have hmap : ∀ ξ : ℝ, |ξ| ≤ 1 → tangentMap I I g (P σ (1, ρ * ξ)) =
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (tipBand (κ * σ) ξ) := fun ξ hξ => by
    have hx : |ρ * ξ| ≤ ρ := by
      rw [abs_mul, abs_of_pos hρ]; exact mul_le_of_le_one_right hρ.le hξ
    have hz : planeMap (κ * Complex.I) (ρ * ξ, tipProfile σ ρ (ρ * ξ)) =
        (ρ : ℂ) * (ξ + (κ * σ * tipHeight ξ : ℝ) * Complex.I) := by
      simp [tipProfile, mul_div_cancel_left₀ _ hρ.ne']
      ring
    have hn : ‖w * planeMap (κ * Complex.I) (ρ * ξ, tipProfile σ ρ (ρ * ξ))‖ ≤ ‖w‖ * ρ := by
      rw [hz, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hρ.le ?_) (norm_nonneg _)
      by_cases hξ' : 1 / 2 ≤ |ξ|
      · simpa [tipHeight_eq_zero hξ'] using hξ
      · refine (norm_add_le _ _).trans ?_
        obtain ⟨u1, u2⟩ := tipHeight_mem_Icc ξ
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, hκ, hσ,
          one_mul, mul_one, abs_of_nonneg u1]
        linarith
    rw [hinner _ hx, hg _ _ hn, tipBand, hz, mul_zero, add_neg_cancel]
    congr 2
    · refine Prod.ext rfl ?_
      field_simp [Complex.ofReal_ne_zero.2 hρ.ne']
  refine ⟨L₃, .trans _ _ _ hi₁ (.trans _ _ _ hi₂ hi₃), ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro x ⟨-, ⟨z, hz, rfl⟩, rfl⟩ hx
    have hz' := hgtube z.proj hx
    rcases hz with hz | ⟨y, hy, rfl⟩
    · exact hdisj.notMem_of_mem_left (mem_image_of_mem _ hz) hz'
    · exact (houter y hy.2 hy.1).2 ((houter y hy.2 hy.1).1 ▸ hz')
  · rw [FramedLink.support_map, hL₃,
      ← FramedLink.support_map L₂ contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv, hL₂.2]
    rw [image_union, image_union, union_assoc]
    refine congrArg (fun A : Set (TangentBundle I M) => tangentMap I I g '' C ∪ A) ?_
    rw [← image_comp, ← image_comp]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases lt_or_ge |x| ρ with h1 | h1
      · have hξ : |x / ρ| < 1 := by rwa [abs_div, abs_of_pos hρ, div_lt_one hρ]
        refine Or.inr ⟨x / ρ, abs_lt.1 hξ, ?_⟩
        show tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ _ = tangentMap I I g (P σ (1, x))
        rw [← hmap _ hξ.le, mul_div_cancel₀ _ hρ.ne']
      · refine Or.inl ⟨x, ⟨abs_lt.2 hx, h1⟩, ?_⟩
        show tangentMap I I g (P 1 (1, x)) = tangentMap I I g (P σ (1, x))
        rw [(houter x h1 (abs_lt.2 hx)).1]
    · rintro (⟨x, hx, rfl⟩ | ⟨ξ, hξ, rfl⟩)
      · refine ⟨x, abs_lt.1 hx.1, ?_⟩
        show tangentMap I I g (P σ (1, x)) = tangentMap I I g (P 1 (1, x))
        rw [(houter x hx.2 hx.1).1]
      · have hξ' : |ξ| < 1 := abs_lt.2 hξ
        refine ⟨ρ * ξ, abs_lt.1 ?_, hmap ξ hξ'.le⟩
        rw [abs_mul, abs_of_pos hρ]
        calc ρ * |ξ| < ρ * 1 := mul_lt_mul_of_pos_left hξ' hρ
          _ ≤ 1 := by linarith

end Canon.SolidTorus

end
