import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Skein.Slide.AffineBands
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Faithful
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Form

/-!
# The bracket at `A = I` of parallel copies

The sum over directions of the writhes is the bracket of space at `A = I`. The shifts of a framed
link along its framings link each other as the linking matrix says, so the bracket at `A = I` of
`m` parallel copies of its components is `2 ^ (∑ m)` times `I` to the value at `m` of the
quadratic form of the linking matrix.

## Main results

* `Canon.Skein.WritheForm.spaceBracket_eq_writheSum`
* `Canon.SpatialFramedLink.spaceBracket_parallel_unitI`
-/

noncomputable section

open Set Filter Function Complex
open scoped Topology ContDiff Manifold

namespace Canon

namespace Skein.WritheForm

open FrameParity SpaceBracket

/-- The imaginary unit as a unit. -/
abbrev unitI : ℂˣ := Units.mk0 I I_ne_zero

/-- At a square root of `-1` the bracket of space is the sum over directions of the writhes. -/
theorem spaceBracket_eq_writheSum {R : Type*} [CommRing R] {ι : Rˣ} (hι : (ι : R) ^ 2 = -1)
    (L : FramedLink (𝓡 3) E3) :
    spaceBracket ι (SkeinModule.mk (standardOrientation 3) R ι L) = writheSum L ι := by
  set x := SkeinModule.mk (standardOrientation 3) R ι L
  set e₀ : FramedLink (𝓡 3) E3 := FramedLink.emptyLink _ _
  have hx : x = spaceBracket ι x • SkeinModule.mk (standardOrientation 3) R ι e₀ :=
    sub_eq_zero.1 (eq_zero_of_spaceBracket_eq_zero (by
      rw [map_sub, map_smul, spaceBracket_empty, smul_eq_mul, mul_one, sub_self]))
  have : IsEmpty (Fin e₀.numComponents) := Fin.isEmpty'
  have h0 : writheSum e₀ ι = 1 := by
    simp only [writheSum, orientedWrithe, Finset.univ_eq_empty, Finset.sum_empty, zpow_zero,
      Units.val_one]
    simp
  have h := congrArg (writheLinearForm hι) hx
  rw [map_smul, writheLinearForm_mk, writheLinearForm_mk, h0, smul_eq_mul, mul_one] at h
  exact h.symm

/-- At `I` the sum over directions is `2 ^ n` times the power of one of them. -/
theorem writheSum_unitI (L : FramedLink (𝓡 3) E3) :
    writheSum L unitI = 2 ^ L.numComponents * I ^ orientedWrithe L 1 := by
  have h : ∀ σ, I ^ orientedWrithe L σ = I ^ orientedWrithe L 1 := fun σ => by
    obtain ⟨k, hk⟩ := four_dvd_orientedWrithe_sub L σ
    rw [show orientedWrithe L σ = orientedWrithe L 1 + 4 * k by linarith, zpow_add₀ I_ne_zero,
      zpow_mul, show I ^ (4 : ℤ) = 1 by norm_num [zpow_ofNat], one_zpow, mul_one]
  simp only [writheSum, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, nsmul_eq_mul]
  simp

end Skein.WritheForm

namespace SpatialFramedLink

open Skein.FrameParity Skein.WritheForm

variable (F : SpatialFramedLink)

/-- Small shifts along the framings have the linking numbers of the linking matrix. -/
theorem exists_gaussLinkingIntegral_pushOff :
    ∃ δ > 0, ∀ (i k : Fin F.numComponents) (x y : ℝ), |x| ≤ δ → |y| ≤ δ → (i ≠ k ∨ x ≠ y) →
      gaussLinkingIntegral (F.pushOff i x) (F.pushOff k y) = F.linkingMatrix i k := by
  obtain ⟨δ, hδ, hb, hd⟩ := F.exists_isSmoothBand_straightBand
  refine ⟨δ, hδ, ?_⟩
  have hcd : ∀ i x, ContDiff ℝ ∞ (F.pushOff i x) := fun i x =>
    (F.smooth i).add (((contDiff_const (c := x)).smul (F.isFraming i).smooth :))
  have hper : ∀ i x, Periodic (F.pushOff i x) 1 := fun i x t => by
    simp [pushOff, F.periodic i t, (F.isFraming i).periodic t]
  have hdl : ∀ {i k : Fin F.numComponents} {x y : ℝ}, |x| ≤ δ → |y| ≤ δ → (i ≠ k ∨ x ≠ y) →
      AreDisjointLoops (F.pushOff i x) (F.pushOff k y) := fun {i k x y} hx hy h =>
    ⟨(hcd i x).of_le (by simp), (hcd k y).of_le (by simp), hper i x, hper k y, fun s t e => by
      obtain rfl := hd i k s t x y hx hy e
      exact h.resolve_left (not_not.2 rfl) ((hb i).injective s t x y hx hy e).1⟩
  have hcont : ∀ i, Continuous (fun q : ℝ × ℝ => deriv (F.pushOff i q.1) q.2) := fun i =>
    continuous_deriv_family (H := F.pushOff i)
      (((F.smooth i).comp contDiff_snd).add (contDiff_fst.smul
        ((F.isFraming i).smooth.comp contDiff_snd)))
  have hcont' : ∀ i, Continuous (fun q : ℝ × ℝ => F.pushOff i q.1 q.2) := fun i =>
    ((F.smooth i).continuous.comp continuous_snd).add
      (continuous_fst.smul ((F.isFraming i).smooth.continuous.comp continuous_snd))
  -- the value does not change along a convex set of shifts
  have key : ∀ (i k : Fin F.numComponents) (s : Set (ℝ × ℝ)), Convex ℝ s →
      (∀ q ∈ s, |q.1| ≤ δ ∧ |q.2| ≤ δ ∧ (i ≠ k ∨ q.1 ≠ q.2)) → ∀ q ∈ s, ∀ q' ∈ s,
      gaussLinkingIntegral (F.pushOff i q.1) (F.pushOff k q.2) =
        gaussLinkingIntegral (F.pushOff i q'.1) (F.pushOff k q'.2) := by
    intro i k s hs hmem q hq q' hq'
    have := isPreconnected_iff_preconnectedSpace.1 hs.isPreconnected
    exact gaussLinkingIntegral_eq_of_homotopy
      (Γ := fun z : s => F.pushOff i z.1.1) (Δ := fun z : s => F.pushOff k z.1.2)
      ((hcont' i).comp
        (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd))
      ((hcont i).comp
        (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd))
      ((hcont' k).comp
        (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd))
      ((hcont k).comp
        (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd))
      (fun z => hdl (hmem _ z.2).1 (hmem _ z.2).2.1 (hmem _ z.2).2.2) ⟨q, hq⟩ ⟨q', hq'⟩
  have hzero : ∀ i, F.pushOff i 0 = F.curve i := fun i => funext fun t => by simp [pushOff]
  -- the upper half of the square
  have hsame : ∀ i x y, |x| ≤ δ → |y| ≤ δ → x < y →
      gaussLinkingIntegral (F.pushOff i x) (F.pushOff i y) = F.framingNumber i := by
    intro i x y hx hy hxy
    obtain ⟨ε, hε, hε0, hεδ⟩ :=
      ((F.hasPushOffLinking_framingNumber i).and (Ioc_mem_nhdsGT hδ)).exists
    rw [key i i ((Icc (-δ) δ ×ˢ Icc (-δ) δ) ∩ {q | q.1 < q.2})
      (((convex_Icc _ _).prod (convex_Icc _ _)).inter (fun a ha b hb u v hu hv huv => by
        simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul] at ha hb ⊢
        rcases hu.eq_or_lt with rfl | hu'
        · nlinarith
        · nlinarith [mul_lt_mul_of_pos_left ha hu', mul_le_mul_of_nonneg_left hb.le hv]))
      (fun q hq => ⟨abs_le.2 hq.1.1, abs_le.2 hq.1.2, .inr (ne_of_lt hq.2)⟩) (x, y)
      ⟨⟨abs_le.1 hx, abs_le.1 hy⟩, hxy⟩ (0, ε)
      ⟨⟨⟨by linarith, hδ.le⟩, by linarith, hεδ⟩, hε0⟩]
    show gaussLinkingIntegral (F.pushOff i 0) (F.pushOff i ε) = _
    rw [hzero]
    exact hε
  intro i k x y hx hy h
  rcases eq_or_ne i k with rfl | hik
  · rw [linkingMatrix, dif_pos rfl]
    rcases lt_or_gt_of_ne (h.resolve_left (not_not.2 rfl)) with hxy | hxy
    · exact hsame i x y hx hy hxy
    · rw [gaussLinkingIntegral_comm (hdl hy hx (.inr (ne_of_lt hxy)))]
      exact hsame i y x hy hx hxy
  · rw [key i k (Icc (-δ) δ ×ˢ Icc (-δ) δ) ((convex_Icc _ _).prod (convex_Icc _ _))
      (fun q hq => ⟨abs_le.2 hq.1, abs_le.2 hq.2, .inl hik⟩) (x, y)
      ⟨abs_le.1 hx, abs_le.1 hy⟩ (0, 0) ⟨⟨by linarith, hδ.le⟩, by linarith, hδ.le⟩, hzero, hzero,
      linkingMatrix, dif_neg hik]
    exact (linkingNumber_cast (F.toLink.areDisjointLoops hik)).symm

/-- The bracket at `A = I` of parallel copies is given by the quadratic form of the linking
matrix. -/
theorem spaceBracket_parallel_unitI (m : Fin F.numComponents → ℕ)
    {N : FramedLink (𝓡 3) E3} (hN : F.toFramedLink.IsParallelCopies m N) :
    Skein.SpaceBracket.spaceBracket unitI (SkeinModule.mk (standardOrientation 3) ℂ unitI N) =
      2 ^ (∑ i, m i) * I ^ ∑ i, ∑ k, (m i : ℤ) * m k * F.linkingMatrix i k := by
  classical
  obtain ⟨δ, hδ, hlk⟩ := F.exists_gaussLinkingIntegral_pushOff
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, (m i : ℝ) * ε < δ :=
    eventually_all.2 fun i => ((continuous_const_mul (m i : ℝ)).tendsto' 0 0 (mul_zero _)
      |>.mono_left nhdsWithin_le_nhds).eventually_lt_const hδ
  obtain ⟨ε, hε, hsm, ⟨P, e, hP, hc, hf⟩, hn⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (hsmall.and
    ((F.eventually_exists_parallel_copies m).and (F.eventually_framingNumber_parallel m)))).exists
  have hε0 : 0 < ε := hε
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (hN.isIsotopic hP),
    spaceBracket_eq_writheSum sq_unit_I, writheSum_unitI]
  have hx : ∀ p : Σ i, Fin (m i), |-((p.2 : ℕ) : ℝ) * ε| ≤ δ := fun p => by
    rw [abs_mul, abs_neg, Nat.abs_cast, abs_of_pos hε0]
    refine (mul_le_mul_of_nonneg_right ?_ hε0.le).trans (hsm p.1).le
    exact_mod_cast p.2.isLt.le
  have hentry : ∀ p q, (toSpatial P).linkingMatrix (e p) (e q) = F.linkingMatrix p.1 q.1 := by
    intro p q
    rcases eq_or_ne p q with rfl | hpq
    · rw [linkingMatrix, dif_pos rfl, linkingMatrix, dif_pos rfl, hn _ e hc hf p]
    · rw [linkingMatrix, dif_neg (e.injective.ne hpq)]
      refine linkingNumber_eq_of_eq_intCast _ ?_
      show gaussLinkingIntegral ((toSpatial P).curve (e p)) ((toSpatial P).curve (e q)) = _
      rw [hc, hc]
      refine hlk p.1 q.1 _ _ (hx p) (hx q) (Classical.or_iff_not_imp_left.2 fun h he => hpq ?_)
      obtain ⟨i, a⟩ := p
      obtain ⟨i', b⟩ := q
      obtain rfl : i = i' := not_not.1 h
      have : ((a : ℕ) : ℝ) = (b : ℕ) := neg_injective (mul_right_cancel₀ hε0.ne' he)
      rw [Fin.ext (show (a : ℕ) = b by exact_mod_cast this)]
  congr 1
  · congr 1
    rw [show P.numComponents = Fintype.card (Fin (toSpatial P).numComponents) from
      (Fintype.card_fin _).symm, ← Fintype.card_congr e, Fintype.card_sigma]
    simp
  · congr 1
    simp only [orientedWrithe, Pi.one_apply, Units.val_one, one_mul]
    refine (Fintype.sum_equiv e.symm _ (fun p => ∑ q : Σ i, Fin (m i),
      F.linkingMatrix p.1 q.1) fun a => Fintype.sum_equiv e.symm _ _ fun b => ?_).trans ?_
    · rw [← hentry (e.symm a) (e.symm b), e.apply_symm_apply, e.apply_symm_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_sigma, nsmul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end SpatialFramedLink

end Canon

end
