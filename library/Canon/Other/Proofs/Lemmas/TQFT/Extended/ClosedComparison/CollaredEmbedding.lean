import Canon.Other.Proofs.Lemmas.Manifold.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Spread
import Canon.Other.Proofs.Lemmas.TQFT.Surface.MorseExistence
import Canon.Other.Proofs.TQFT.Extended.TwoBordism
import Canon.Other.Proofs.TQFT.UnorientedBordism
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Bordisms embedded between two hyperplanes

A bordism whose two boundary manifolds are embedded in `ℝ × ℓ²` at positive times embeds in
`ℝ × (ℝ × ℓ²)` between the heights `0` and `12`, straight below height `1` and above height `11`:
the height is the collar coordinate there and the boundary manifolds keep their places. In between
the positions pass into fresh copies of `ℓ²`, one of which carries an embedding of the bordism.

## Main results

* `UnorientedBordism.exists_collaredEmbedding`.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Canon

theorem inner_freshLeft_freshRight (v w : BordismAmbient) :
    ⟪freshLeft v, freshRight w⟫_ℝ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun j ↦ ?_).trans tsum_zero
  rw [freshLeft_apply, freshRight_apply]
  split_ifs <;> first | omega | simp

/-- The reading of the first copy of `ℓ²`. -/
def readLeft : BordismAmbient →L[ℝ] BordismAmbient := freshLeft.toContinuousLinearMap.adjoint

/-- The reading of the second copy of `ℓ²`. -/
def readRight : BordismAmbient →L[ℝ] BordismAmbient := freshRight.toContinuousLinearMap.adjoint

@[simp]
theorem readLeft_freshLeft (v : BordismAmbient) : readLeft (freshLeft v) = v :=
  ext_inner_right ℝ fun z ↦ by
    rw [readLeft, ContinuousLinearMap.adjoint_inner_left]
    exact freshLeft.inner_map_map v z

@[simp]
theorem readRight_freshRight (v : BordismAmbient) : readRight (freshRight v) = v :=
  ext_inner_right ℝ fun z ↦ by
    rw [readRight, ContinuousLinearMap.adjoint_inner_left]
    exact freshRight.inner_map_map v z

@[simp]
theorem readLeft_freshRight (v : BordismAmbient) : readLeft (freshRight v) = 0 :=
  ext_inner_right ℝ fun z ↦ by
    rw [readLeft, ContinuousLinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
    exact inner_freshLeft_freshRight z v

@[simp]
theorem readRight_freshLeft (v : BordismAmbient) : readRight (freshLeft v) = 0 :=
  ext_inner_right ℝ fun z ↦ by
    rw [readRight, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact inner_freshLeft_freshRight v z

namespace CollarProfile

/-- The weight of the straight height and time in a collar: `1` up to `4`, `0` from `5`. -/
def keep (r : ℝ) : ℝ := 1 - Real.smoothTransition (r - 4)

/-- The passage of the position into the first copy: `0` up to `1`, `1` from `2`. -/
def spread (r : ℝ) : ℝ := Real.smoothTransition (r - 1)

/-- The weight of the embedding of the bordism: `0` up to `3`, `1` from `7 / 2`. -/
def fill (r : ℝ) : ℝ := Real.smoothTransition (2 * r - 6)

theorem keep_eq_one {r : ℝ} (h : r ≤ 4) : keep r = 1 := by
  rw [keep, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem keep_eq_zero {r : ℝ} (h : 5 ≤ r) : keep r = 0 := by
  rw [keep, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem keep_mem_Icc (r : ℝ) : keep r ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem spread_eq_zero {r : ℝ} (h : r ≤ 1) : spread r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem spread_eq_one {r : ℝ} (h : 2 ≤ r) : spread r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem fill_eq_zero {r : ℝ} (h : r ≤ 3) : fill r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem fill_eq_one {r : ℝ} (h : 7 / 2 ≤ r) : fill r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The position of a point at distance `r` from the boundary, before the bordism fills in. -/
def spreadPos (r : ℝ) (u : BordismAmbient) : BordismAmbient :=
  (1 - spread r) • u + spread r • freshLeft u

/-- The displacement in a collar, with height `H`, from the middle `(6, (1, 0))`, together with
the lack of the embedding of the bordism. -/
def endData (H : ℝ → ℝ) (q : ℝ × BordismAmbient) (r : ℝ) : SurfaceAmbient × ℝ :=
  (keep r • (H r - 6, (q.1 - 1, spreadPos r q.2)), 1 - fill r)

theorem endData_eq_zero (H : ℝ → ℝ) (q : ℝ × BordismAmbient) {r : ℝ} (h : 5 ≤ r) :
    endData H q r = 0 := by
  simp [endData, keep_eq_zero h, fill_eq_one (by linarith : 7 / 2 ≤ r)]

theorem contDiff_endData {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ fun p : (ℝ × BordismAmbient) × ℝ ↦ endData H p.1 p.2 := by
  have hT : ∀ a c : ℝ, ContDiff ℝ ∞ fun p : (ℝ × BordismAmbient) × ℝ ↦
      Real.smoothTransition (a * p.2 - c) := fun a c ↦
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have hk : ContDiff ℝ ∞ fun p : (ℝ × BordismAmbient) × ℝ ↦ keep p.2 := by
    simpa [keep] using (contDiff_const (c := (1 : ℝ))).sub (hT 1 4)
  have hs : ContDiff ℝ ∞ fun p : (ℝ × BordismAmbient) × ℝ ↦ spread p.2 := by
    simpa [spread] using hT 1 1
  have hu : ContDiff ℝ ∞ fun p : (ℝ × BordismAmbient) × ℝ ↦ p.1.2 :=
    contDiff_snd.comp contDiff_fst
  exact (hk.smul (((hH.comp contDiff_snd).sub contDiff_const).prodMk
    (((contDiff_fst.comp contDiff_fst).sub contDiff_const).prodMk
      (((contDiff_const.sub hs).smul hu).add
        (hs.smul (freshLeft.toContinuousLinearMap.contDiff.comp hu)))))).prodMk
    (contDiff_const.sub (hT 2 6))

end CollarProfile

open CollarProfile Canon.Manifold

variable {d : ℕ}

/-- The straight collar data of a boundary manifold placed by `ι`. -/
def ClosedManifold.collarData (X : ClosedManifold d) (H : ℝ → ℝ)
    (ι : X.carrier → ℝ × BordismAmbient) (p : X.Collar) : SurfaceAmbient × ℝ :=
  endData H (ι p.1) (halfLineCoord p.2)

namespace UnorientedBordism

variable {X Y : ClosedManifold d} (W : UnorientedBordism X Y)

/-- The map of the bordism, from the placements of its ends and an embedding of it. -/
def fillingMap (ι : X.carrier → ℝ × BordismAmbient) (κ : Y.carrier → ℝ × BordismAmbient)
    (e : W.carrier → BordismAmbient) (w : W.carrier) : SurfaceAmbient :=
  (6, (1, 0)) + (extend W.inCollar (X.collarData id ι) 0 w +
      extend W.outCollar (Y.collarData (12 - ·) κ) 0 w).1 +
    (0, (0, (1 - (extend W.inCollar (X.collarData id ι) 0 w +
      extend W.outCollar (Y.collarData (12 - ·) κ) 0 w).2) • freshRight (e w)))

variable {ι : X.carrier → ℝ × BordismAmbient} {κ : Y.carrier → ℝ × BordismAmbient}
  {e : W.carrier → BordismAmbient}

theorem contMDiff_collarData {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hι : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) ∞ ι) :
    ContMDiff (collarModel d) 𝓘(ℝ, SurfaceAmbient × ℝ) ∞ (X.collarData H ι) :=
  (contDiff_endData hH).contMDiff.comp
    ((hι.comp contMDiff_fst).prodMk_space (contMDiff_halfLineCoord.comp contMDiff_snd))

theorem contMDiff_fillingMap (hι : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) ∞ ι)
    (hκ : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) ∞ κ)
    (he : ContMDiff (collarModel d) 𝓘(ℝ, BordismAmbient) ∞ e) :
    ContMDiff (collarModel d) 𝓘(ℝ, SurfaceAmbient) ∞ (W.fillingMap ι κ e) := by
  have hK : ∀ Z : ClosedManifold d,
      IsCompact {p : Z.Collar | halfLineCoord p.2 ≤ 5} := fun Z ↦ by
    have hi : IsCompact (halfLineMk '' Icc (0 : ℝ) 5) :=
      isCompact_Icc.image continuous_halfLineMk
    refine (isCompact_univ.prod hi).of_isClosed_subset
      (isClosed_Iic.preimage (continuous_halfLineCoord.comp continuous_snd)) fun p hp ↦
      ⟨trivial, halfLineCoord p.2, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩
  have h1 := contMDiff_extend_zero W.isOpenEmbedding_inCollar W.isLocalDiffeomorph_inCollar
    (contMDiff_collarData (H := id) contDiff_id hι) (hK X)
    fun p hp ↦ endData_eq_zero _ _ (le_of_not_ge hp)
  have h2 := contMDiff_extend_zero W.isOpenEmbedding_outCollar W.isLocalDiffeomorph_outCollar
    (contMDiff_collarData (H := (12 - ·)) (contDiff_const.sub contDiff_id) hκ) (hK Y)
    fun p hp ↦ endData_eq_zero _ _ (le_of_not_ge hp)
  have h := h1.add h2
  exact (contMDiff_const.add ((ContinuousLinearMap.fst ℝ SurfaceAmbient ℝ).contMDiff.comp h)).add
    (contMDiff_const.prodMk_space (contMDiff_const.prodMk_space
      ((contMDiff_const.sub ((ContinuousLinearMap.snd ℝ SurfaceAmbient ℝ).contMDiff.comp h)).smul
        (freshRight.toContinuousLinearMap.contMDiff.comp he))))

theorem fillingMap_inCollar {p : X.Collar} (hp : halfLineCoord p.2 ≤ 4) :
    W.fillingMap ι κ e (W.inCollar p) = (halfLineCoord p.2, ((ι p.1).1,
      spreadPos (halfLineCoord p.2) (ι p.1).2 +
        fill (halfLineCoord p.2) • freshRight (e (W.inCollar p)))) := by
  rw [fillingMap, W.isOpenEmbedding_inCollar.injective.extend_apply,
    extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨p, rfl⟩ ⟨q, hq⟩,
    ClosedManifold.collarData, endData, keep_eq_one hp]
  simp

theorem fillingMap_outCollar {p : Y.Collar} (hp : halfLineCoord p.2 ≤ 4) :
    W.fillingMap ι κ e (W.outCollar p) = (12 - halfLineCoord p.2, ((κ p.1).1,
      spreadPos (halfLineCoord p.2) (κ p.1).2 +
        fill (halfLineCoord p.2) • freshRight (e (W.outCollar p)))) := by
  rw [fillingMap, W.isOpenEmbedding_outCollar.injective.extend_apply,
    extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨q, hq⟩ ⟨p, rfl⟩,
    ClosedManifold.collarData, endData, keep_eq_one hp]
  simp

/-- The height at a point is low exactly in the incoming collar up to `4`, high exactly in the
outgoing one. -/
theorem fillingMap_trichotomy (w : W.carrier) :
    (∃ p, halfLineCoord p.2 < 4 ∧ W.inCollar p = w) ∨
    (∃ p, halfLineCoord p.2 < 4 ∧ W.outCollar p = w) ∨
    ((W.fillingMap ι κ e w).1 ∈ Icc (4 : ℝ) 8 ∧
      readRight (W.fillingMap ι κ e w).2.2 = e w) := by
  by_cases h1 : ∃ p, W.inCollar p = w
  · obtain ⟨p, rfl⟩ := h1
    rcases lt_or_ge (halfLineCoord p.2) 4 with hp | hp
    · exact .inl ⟨p, hp, rfl⟩
    refine .inr (.inr ?_)
    rw [fillingMap, W.isOpenEmbedding_inCollar.injective.extend_apply,
      extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨p, rfl⟩ ⟨q, hq⟩,
      ClosedManifold.collarData, endData, spreadPos, spread_eq_one (by linarith),
      fill_eq_one (by linarith : (7 / 2 : ℝ) ≤ halfLineCoord p.2)]
    refine ⟨?_, by simp⟩
    obtain ⟨hk0, hk1⟩ := keep_mem_Icc (halfLineCoord p.2)
    rcases le_or_gt 5 (halfLineCoord p.2) with h5 | h5
    · simp [keep_eq_zero h5]
      norm_num
    · simp only [Pi.zero_apply, add_zero, id, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_Icc]
      constructor <;> nlinarith
  by_cases h2 : ∃ p, W.outCollar p = w
  · obtain ⟨p, rfl⟩ := h2
    rcases lt_or_ge (halfLineCoord p.2) 4 with hp | hp
    · exact .inr (.inl ⟨p, hp, rfl⟩)
    refine .inr (.inr ?_)
    rw [fillingMap, extend_apply' _ _ _ h1, W.isOpenEmbedding_outCollar.injective.extend_apply,
      ClosedManifold.collarData, endData, spreadPos, spread_eq_one (by linarith),
      fill_eq_one (by linarith : (7 / 2 : ℝ) ≤ halfLineCoord p.2)]
    refine ⟨?_, by simp⟩
    obtain ⟨hk0, hk1⟩ := keep_mem_Icc (halfLineCoord p.2)
    rcases le_or_gt 5 (halfLineCoord p.2) with h5 | h5
    · simp [keep_eq_zero h5]
      norm_num
    · simp only [Pi.zero_apply, zero_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_Icc]
      constructor <;> nlinarith
  refine .inr (.inr ?_)
  rw [fillingMap, extend_apply' _ _ _ h1, extend_apply' _ _ _ h2]
  simp
  norm_num

theorem time_pos_fillingMap (hι : ∀ x, 0 < (ι x).1) (hκ : ∀ y, 0 < (κ y).1) (w : W.carrier) :
    0 < (W.fillingMap ι κ e w).2.1 := by
  have key : ∀ r t : ℝ, 0 < t → 0 < 1 + keep r * (t - 1) := fun r t ht ↦ by
    obtain ⟨h0, h1⟩ := keep_mem_Icc r
    rcases le_or_gt 1 t with h | h <;> nlinarith
  by_cases h1 : ∃ p, W.inCollar p = w
  · obtain ⟨p, rfl⟩ := h1
    rw [fillingMap, W.isOpenEmbedding_inCollar.injective.extend_apply,
      extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨p, rfl⟩ ⟨q, hq⟩]
    simpa [ClosedManifold.collarData, endData] using key _ _ (hι p.1)
  by_cases h2 : ∃ p, W.outCollar p = w
  · obtain ⟨p, rfl⟩ := h2
    rw [fillingMap, extend_apply' _ _ _ h1, W.isOpenEmbedding_outCollar.injective.extend_apply]
    simpa [ClosedManifold.collarData, endData] using key _ _ (hκ p.1)
  rw [fillingMap, extend_apply' _ _ _ h1, extend_apply' _ _ _ h2]
  simp

/-- At a fixed distance from the boundary the position determines the point of the boundary. -/
theorem eq_of_spreadPos_eq {r : ℝ} {u u' v v' : BordismAmbient}
    (h : spreadPos r u + fill r • freshRight v = spreadPos r u' + fill r • freshRight v') :
    u = u' := by
  rcases le_or_gt r 3 with hr | hr
  · rw [fill_eq_zero hr, zero_smul, zero_smul, add_zero, add_zero] at h
    refine sub_eq_zero.1 (eq_zero_of_spread (α := spread r) (a := 0) ?_)
    simp only [spreadPos] at h
    simp only [sub_zero, one_smul, zero_smul, add_zero, map_sub]
    rw [← sub_eq_zero] at h
    rw [← h]
    module
  · have h' := congrArg readLeft h
    simpa [spreadPos, spread_eq_one (by linarith : (2 : ℝ) ≤ r)] using h'

variable (he : Injective e) (hιi : Injective ι) (hκi : Injective κ)

include he hιi hκi in
theorem injective_fillingMap : Injective (W.fillingMap ι κ e) := by
  intro w w' h
  have hh := congrArg Prod.fst h
  rcases W.fillingMap_trichotomy (ι := ι) (κ := κ) (e := e) w with
    ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨hm, hr⟩ <;>
  rcases W.fillingMap_trichotomy (ι := ι) (κ := κ) (e := e) w' with
    ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩ | ⟨hm', hr'⟩
  · rw [W.fillingMap_inCollar hp.le, W.fillingMap_inCollar hp'.le, Prod.mk.injEq,
      Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1] at h3
    obtain ⟨x, t⟩ := p
    obtain ⟨x', t'⟩ := p'
    rw [show x = x' from hιi (Prod.ext h2 (eq_of_spreadPos_eq h3)),
      show t = t' from halfLineCoord_injective h1]
  · rw [W.fillingMap_inCollar hp.le, W.fillingMap_outCollar hp'.le] at hh
    linarith
  · rw [W.fillingMap_inCollar hp.le] at hh
    linarith [hm'.1]
  · rw [W.fillingMap_outCollar hp.le, W.fillingMap_inCollar hp'.le] at hh
    linarith
  · rw [W.fillingMap_outCollar hp.le, W.fillingMap_outCollar hp'.le, Prod.mk.injEq,
      Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [sub_right_inj] at h1
    rw [h1] at h3
    obtain ⟨x, t⟩ := p
    obtain ⟨x', t'⟩ := p'
    rw [show x = x' from hκi (Prod.ext h2 (eq_of_spreadPos_eq h3)),
      show t = t' from halfLineCoord_injective h1]
  · rw [W.fillingMap_outCollar hp.le] at hh
    linarith [hm'.2]
  · rw [W.fillingMap_inCollar hp'.le] at hh
    linarith [hm.1]
  · rw [W.fillingMap_outCollar hp'.le] at hh
    linarith [hm.2]
  · refine he ?_
    rw [← hr, ← hr', h]

/-- A straight collar with a spreading position has injective differential. -/
theorem injective_differential_collar {Z : ClosedManifold d} {c : Z.Collar → W.carrier}
    {F : W.carrier → SurfaceAmbient} {μ : Z.carrier → ℝ × BordismAmbient} {c₀ σ : ℝ} (hσ : σ ≠ 0)
    (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c)
    (hF : ContMDiff (collarModel d) 𝓘(ℝ, SurfaceAmbient) ∞ F)
    (hμ : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) ∞ μ)
    (hμd : ∀ x, Injective (differential (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) μ x))
    (hform : ∀ p : Z.Collar, halfLineCoord p.2 ≤ 4 → F (c p) =
      (c₀ + σ * halfLineCoord p.2, ((μ p.1).1, spreadPos (halfLineCoord p.2) (μ p.1).2 +
        fill (halfLineCoord p.2) • freshRight (e (c p)))))
    {p : Z.Collar} (hp : halfLineCoord p.2 < 4) :
    Injective (differential (collarModel d) 𝓘(ℝ, SurfaceAmbient) F (c p)) := by
  have hG : ContMDiff (collarModel d) 𝓘(ℝ, SurfaceAmbient) ∞ (F ∘ c) := hF.comp hc.contMDiff
  suffices h : Injective (differential (collarModel d) 𝓘(ℝ, SurfaceAmbient) (F ∘ c) p) by
    rw [differential_comp ((hF _).mdifferentiableAt (by simp))
      ((hc p).mdifferentiableAt (by simp))] at h
    intro a b hab
    obtain ⟨a, rfl⟩ := (bijective_differential (hc p) (by simp)).2 a
    obtain ⟨b, rfl⟩ := (bijective_differential (hc p) (by simp)).2 b
    rw [h (show _ = _ from hab)]
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  obtain ⟨v, w⟩ := v
  -- the height sees the collar coordinate
  have hw : w = 0 := by
    have hev : ContinuousLinearMap.fst ℝ ℝ (ℝ × BordismAmbient) ∘ (F ∘ c) =ᶠ[𝓝 p]
        fun q ↦ c₀ + σ * halfLineCoord q.2 := by
      filter_upwards [(isOpen_Iio.preimage
        (continuous_halfLineCoord.comp continuous_snd)).mem_nhds hp] with q hq
      simp [hform q (le_of_lt hq)]
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × BordismAmbient)).hasFDerivAt.hasMFDerivAt.comp p
      ((hG p).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq hev.symm
    have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ c₀ + σ * s) (halfLineCoord p.2)
        (σ • ContinuousLinearMap.id ℝ ℝ) :=
      (((hasFDerivAt_id (halfLineCoord p.2)).const_mul σ).const_add c₀).hasMFDerivAt
    have h2 := hl.comp p (((contMDiff_halfLineCoord (n := ∞)).mdifferentiable (by simp) p.2
      ).hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓡 d) (I' := 𝓡∂ 1) p))
    have h3 := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) (v, w)
    have h4 : σ * differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2 w = 0 := by
      refine Eq.trans ?_ ((congrArg Prod.fst hv :) : _ = (0 : SurfaceAmbient).1)
      exact h3.symm
    exact (PreservesOrientation.bijective (isOrientationPreserving_halfLineCoord p.2)).1
      (((mul_eq_zero.1 h4).resolve_left hσ).trans (map_zero _).symm)
  subst hw
  refine Prod.ext ?_ rfl
  -- along the boundary the time and the position see the placement
  have hcomp : differential (𝓡 d) 𝓘(ℝ, SurfaceAmbient) (fun x ↦ F (c (x, p.2))) p.1 v = 0 := by
    have h1 := mfderiv_comp (I := 𝓡 d) (I' := collarModel d) (I'' := 𝓘(ℝ, SurfaceAmbient))
      (g := F ∘ c) (f := fun x ↦ (x, p.2)) p.1 ((hG _).mdifferentiableAt (by simp))
      ((mdifferentiableAt_id (I := 𝓡 d)).prodMk mdifferentiableAt_const)
    rw [show (F ∘ c) ∘ (fun x ↦ (x, p.2)) = fun x ↦ F (c (x, p.2)) from rfl,
      mfderiv_prod_left] at h1
    exact (DFunLike.congr_fun h1 v).trans hv
  refine hμd p.1 (Eq.trans ?_ (map_zero _).symm)
  have hd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, SurfaceAmbient) (fun x ↦ F (c (x, p.2))) p.1 :=
    ((hG _).mdifferentiableAt (by simp)).comp p.1
      ((mdifferentiableAt_id (I := 𝓡 d)).prodMk mdifferentiableAt_const)
  rcases le_or_gt (halfLineCoord p.2) 3 with h3 | h3
  · set A : ℝ × BordismAmbient →L[ℝ] ℝ × BordismAmbient :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap ((1 - spread (halfLineCoord p.2)) •
        ContinuousLinearMap.id ℝ BordismAmbient +
        spread (halfLineCoord p.2) • freshLeft.toContinuousLinearMap)
    have hev : A ∘ μ =ᶠ[𝓝 p.1] (ContinuousLinearMap.snd ℝ ℝ (ℝ × BordismAmbient)) ∘
        fun x ↦ F (c (x, p.2)) := .of_forall fun x ↦ by
      simp [A, hform (x, p.2) hp.le, fill_eq_zero h3, spreadPos, Prod.map]
    have h1 := (((ContinuousLinearMap.snd ℝ ℝ (ℝ × BordismAmbient)).hasFDerivAt.hasMFDerivAt.comp
      p.1 hd.hasMFDerivAt).congr_of_eventuallyEq hev).mfderiv
    rw [(A.hasFDerivAt.hasMFDerivAt.comp p.1
      ((hμ p.1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at h1
    have h2 : A (differential (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) μ p.1 v) = 0 :=
      (DFunLike.congr_fun h1 v).trans ((congrArg Prod.snd hcomp).trans rfl)
    set z := differential (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) μ p.1 v
    refine Prod.ext (congrArg Prod.fst h2 :) (eq_zero_of_spread
      (α := spread (halfLineCoord p.2)) (a := 0) ?_)
    have h2' : (1 - spread (halfLineCoord p.2)) • z.2 +
        spread (halfLineCoord p.2) • freshLeft z.2 = 0 := congrArg Prod.snd h2
    simpa using h2'
  · set B : SurfaceAmbient →L[ℝ] ℝ × BordismAmbient :=
      ((ContinuousLinearMap.id ℝ ℝ).prodMap readLeft).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × BordismAmbient))
    have hev : μ =ᶠ[𝓝 p.1] B ∘ fun x ↦ F (c (x, p.2)) := .of_forall fun x ↦ by
      simp [B, hform (x, p.2) hp.le, spreadPos,
        spread_eq_one (by linarith : (2 : ℝ) ≤ halfLineCoord p.2)]
    have h1 := ((B.hasFDerivAt.hasMFDerivAt.comp p.1 hd.hasMFDerivAt).congr_of_eventuallyEq
      hev).mfderiv
    exact (DFunLike.congr_fun h1 v).trans ((congrArg B hcomp).trans (map_zero B))

/-- A bordism whose boundary manifolds are placed at positive times embeds between the heights
`0` and `12`, straight below `1` and above `11`. -/
theorem exists_collaredEmbedding
    (hι : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) ∞ ι) (hιi : Injective ι)
    (hιd : ∀ x, Injective (differential (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) ι x))
    (hιt : ∀ x, 0 < (ι x).1)
    (hκ : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) ∞ κ) (hκi : Injective κ)
    (hκd : ∀ y, Injective (differential (𝓡 d) 𝓘(ℝ, ℝ × BordismAmbient) κ y))
    (hκt : ∀ y, 0 < (κ y).1) :
    ∃ F : W.carrier → SurfaceAmbient, ContMDiff (collarModel d) 𝓘(ℝ, SurfaceAmbient) ∞ F ∧
      IsEmbedding F ∧
      (∀ w, Injective (differential (collarModel d) 𝓘(ℝ, SurfaceAmbient) F w)) ∧
      (∀ w, (F w).1 ∈ Icc (0 : ℝ) 12 ∧ 0 < (F w).2.1) ∧
      (∀ p, halfLineCoord p.2 ≤ 1 → F (W.inCollar p) = (halfLineCoord p.2, ι p.1)) ∧
      (∀ p, halfLineCoord p.2 ≤ 1 → F (W.outCollar p) = (12 - halfLineCoord p.2, κ p.1)) ∧
      (∀ w, (F w).1 < 1 → ∃ p, halfLineCoord p.2 < 1 ∧ W.inCollar p = w) ∧
      ∀ w, 11 < (F w).1 → ∃ p, halfLineCoord p.2 < 1 ∧ W.outCollar p = w := by
  obtain ⟨n, e₀, he₀, he₀c, he₀d⟩ :=
    exists_embedding_euclidean_of_compact (I := collarModel d) (M := W.carrier)
  obtain ⟨J⟩ : Nonempty (EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] BordismAmbient) :=
    ⟨((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.constr ℝ
      fun i : Fin n ↦ (lp.single 2 (i : ℕ) 1 : BordismAmbient)).isometryOfOrthonormal
        (v := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
        (by simp)
        (by
          convert orthonormal_single_comp (σ := id) injective_id |>.comp (Fin.val : Fin n → ℕ)
            Fin.val_injective using 1
          exact funext fun i ↦ Basis.constr_basis _ _ _ _)⟩
  set e := J ∘ e₀
  have he : ContMDiff (collarModel d) 𝓘(ℝ, BordismAmbient) ∞ e :=
    J.toContinuousLinearMap.contMDiff.comp he₀
  have hF := W.contMDiff_fillingMap hι hκ he
  refine ⟨W.fillingMap ι κ e, hF, (hF.continuous.isClosedEmbedding
    (W.injective_fillingMap (J.injective.comp he₀c.injective) hιi hκi)).isEmbedding,
    fun w ↦ ?_, fun w ↦ ⟨?_, W.time_pos_fillingMap hιt hκt w⟩, fun p hp ↦ ?_, fun p hp ↦ ?_,
    fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rcases W.fillingMap_trichotomy (ι := ι) (κ := κ) (e := e) w with
      ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨hm, -⟩
    · exact W.injective_differential_collar (e := e) (c₀ := 0) one_ne_zero
        W.isLocalDiffeomorph_inCollar hF hι hιd
        (fun q hq ↦ by rw [W.fillingMap_inCollar hq]; simp) hp
    · exact W.injective_differential_collar (e := e) (c₀ := 12) (σ := -1) (by norm_num)
        W.isLocalDiffeomorph_outCollar hF hκ hκd
        (fun q hq ↦ by rw [W.fillingMap_outCollar hq]; simp [sub_eq_add_neg]) hp
    -- away from the collars the second copy reads the embedding
    have hev : e =ᶠ[𝓝 w] (readRight.comp ((ContinuousLinearMap.snd ℝ ℝ BordismAmbient).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × BordismAmbient)))) ∘ W.fillingMap ι κ e := by
      filter_upwards [(isOpen_Ioo.preimage (continuous_fst.comp hF.continuous)).mem_nhds
        (show (W.fillingMap ι κ e w).1 ∈ Ioo (7 / 2 : ℝ) (17 / 2) from
          ⟨by linarith [hm.1], by linarith [hm.2]⟩)] with z hz
      have hz1 : (7 / 2 : ℝ) < (W.fillingMap ι κ e z).1 := hz.1
      have hz2 : (W.fillingMap ι κ e z).1 < 17 / 2 := hz.2
      rcases W.fillingMap_trichotomy (ι := ι) (κ := κ) (e := e) z with
        ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨-, hr⟩
      · rw [W.fillingMap_inCollar hq.le] at hz1
        simp [W.fillingMap_inCollar hq.le, spreadPos,
          spread_eq_one (by linarith : (2 : ℝ) ≤ halfLineCoord q.2),
          fill_eq_one (by linarith : (7 / 2 : ℝ) ≤ halfLineCoord q.2)]
      · rw [W.fillingMap_outCollar hq.le] at hz2
        simp [W.fillingMap_outCollar hq.le, spreadPos,
          spread_eq_one (by linarith : (2 : ℝ) ≤ halfLineCoord q.2),
          fill_eq_one (by linarith : (7 / 2 : ℝ) ≤ halfLineCoord q.2)]
      · exact hr.symm
    intro a b hab
    refine he₀d w (J.injective ?_)
    have h1 := ((ContinuousLinearMap.hasFDerivAt _).hasMFDerivAt.comp w
      ((hF w).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq hev
    have h2 := h1.mfderiv.symm.trans (J.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp w
      ((he₀ w).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact ((DFunLike.congr_fun h2 a).symm.trans (congrArg (readRight.comp
      ((ContinuousLinearMap.snd ℝ ℝ BordismAmbient).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × BordismAmbient)))) hab)).trans (DFunLike.congr_fun h2 b)
  · rcases W.fillingMap_trichotomy (ι := ι) (κ := κ) (e := e) w with
      ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨hm, -⟩
    · rw [W.fillingMap_inCollar hp.le]
      exact ⟨halfLineCoord_nonneg _, by linarith⟩
    · rw [W.fillingMap_outCollar hp.le]
      exact ⟨by linarith, by linarith [halfLineCoord_nonneg p.2]⟩
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · rw [W.fillingMap_inCollar (by linarith)]
    simp [spreadPos, spread_eq_zero hp, fill_eq_zero (by linarith : halfLineCoord p.2 ≤ 3)]
  · rw [W.fillingMap_outCollar (by linarith)]
    simp [spreadPos, spread_eq_zero hp, fill_eq_zero (by linarith : halfLineCoord p.2 ≤ 3)]
  · rcases W.fillingMap_trichotomy (ι := ι) (κ := κ) (e := e) w with
      ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨hm, -⟩
    · rw [W.fillingMap_inCollar hp.le] at hw
      exact ⟨p, hw, rfl⟩
    · rw [W.fillingMap_outCollar hp.le] at hw
      linarith
    · linarith [hm.1]
  · rcases W.fillingMap_trichotomy (ι := ι) (κ := κ) (e := e) w with
      ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨hm, -⟩
    · rw [W.fillingMap_inCollar hp.le] at hw
      linarith
    · rw [W.fillingMap_outCollar hp.le] at hw
      exact ⟨p, by linarith, rfl⟩
    · linarith [hm.2]

end UnorientedBordism

end Canon
