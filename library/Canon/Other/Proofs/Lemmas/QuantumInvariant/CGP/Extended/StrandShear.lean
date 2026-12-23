import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.StrandEnd
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Examples
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Straight rows below and above the box

A horizontal shear of space that keeps the heights, rests on the slab of the box and is joined to
the identity takes a picture that is straightenable at both faces to one that shows straight rows
below and above the cube.

## Main results

* `Canon.Skein.exists_shear_isStraightRow`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Skein

open SlicedTangle RibbonExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The shear of strength `s` by the functions `A`, `B`, `C` of the height. -/
private def shear (A B C : ℝ → ℝ) (s : ℝ) (p : Space) : Space :=
  !₂[p 0 - s * A (p 2), p 1 - s * (B (p 2) + C (p 2) * (p 0 - 1 - A (p 2))), p 2]

private lemma contDiff_shear {A B C : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ fun q : ℝ × Space => shear A B C q.1 q.2 := by
  have hi : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [(hi 0).sub (contDiff_fst.mul (hA.comp (hi 2))),
    (hi 1).sub (contDiff_fst.mul ((hB.comp (hi 2)).add
      ((hC.comp (hi 2)).mul (((hi 0).sub contDiff_const).sub (hA.comp (hi 2)))))), hi 2]

private lemma fderiv_shear {A B C : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hC : ContDiff ℝ ∞ C) (s : ℝ) (p w : Space) :
    fderiv ℝ (shear A B C s) p w =
      !₂[w 0 - s * (deriv A (p 2) * w 2),
        w 1 - s * (deriv B (p 2) * w 2 + deriv C (p 2) * w 2 * (p 0 - 1 - A (p 2)) +
          C (p 2) * (w 0 - deriv A (p 2) * w 2)), w 2] := by
  have hline : HasDerivAt (fun u : ℝ => p + u • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hd : DifferentiableAt ℝ (shear A B C s) p :=
    ((contDiff_shear hA hB hC).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) p
  have h1 : HasDerivAt (fun u : ℝ => shear A B C s (p + u • w))
      (fderiv ℝ (shear A B C s) p w) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hi : ∀ i : Fin 3, HasDerivAt (fun u : ℝ => (p + u • w) i) (w i) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hline
  have hf : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
      HasDerivAt (fun u : ℝ => g ((p + u • w) 2)) (deriv g (p 2) * w 2) 0 := fun {g} hg =>
    (hg.differentiable (by simp) (p 2)).hasDerivAt.comp_of_eq 0 (hi 2) (by simp)
  rw [← h1.deriv]
  refine (RibbonGraphExamples.deriv_vec ((hi 0).sub ((hf hA).const_mul s))
    ((hi 1).sub (((hf hB).add ((hf hC).mul (((hi 0).sub_const 1).sub (hf hA)))).const_mul s))
    (hi 2)).trans ?_
  ext i
  fin_cases i <;> simp
  exact Or.inl (by ring)

private lemma tangentMap_shear {A B C : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hC : ContDiff ℝ ∞ C) (b : TangentBundle (𝓡 3) Space) (i : Fin 3) :
    coord i (tangentMap (𝓡 3) (𝓡 3) (shear A B C 1) b) =
      ![coord 0 b - deriv A (b.proj 2) * coord 2 b,
        coord 1 b - (deriv B (b.proj 2) * coord 2 b +
          deriv C (b.proj 2) * coord 2 b * (b.proj 0 - 1 - A (b.proj 2)) +
          C (b.proj 2) * (coord 0 b - deriv A (b.proj 2) * coord 2 b)), coord 2 b] i := by
  show EuclideanSpace.proj (𝕜 := ℝ) i
    (mfderiv (𝓡 3) (𝓡 3) (shear A B C 1) b.proj b.2 : Space) = _
  rw [mfderiv_eq_fderiv]
  refine (congrArg (fun v : Space => v i) (fderiv_shear hA hB hC 1 b.proj b.2)).trans ?_
  fin_cases i <;> simp [coord]

/-- A function smooth near `z₀` is cut off to one smooth everywhere, equal to it near `z₀`, zero
away from `z₀` and where it vanishes. -/
private lemma exists_cut {g : ℝ → ℝ} {z₀ ε : ℝ} (hε : 0 < ε)
    (hg : ContDiffOn ℝ ∞ g (Ioo (z₀ - ε) (z₀ + ε))) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ z ∈ Ioo (z₀ - ε / 2) (z₀ + ε / 2), G z = g z) ∧
      (∀ z ∉ Ioo (z₀ - ε) (z₀ + ε), G z = 0) ∧ ∀ z, g z = 0 → G z = 0 := by
  let χ : ContDiffBump z₀ := ⟨ε / 2, 3 * ε / 4, by linarith, by linarith⟩
  have hout : ∀ z, z ∉ Ioo (z₀ - ε) (z₀ + ε) → χ z = 0 := fun z hz => by
    refine χ.zero_of_le_dist (le_of_not_gt fun h => hz ?_)
    rw [Real.dist_eq, abs_lt] at h
    constructor <;> dsimp [χ] at h <;> linarith [h.1, h.2]
  refine ⟨fun z => χ z * g z, contDiff_iff_contDiffAt.2 fun z => ?_, fun z hz => ?_,
    fun z hz => by simp [hout z hz], fun z hz => by simp [hz]⟩
  · by_cases hz : z ∈ Ioo (z₀ - ε) (z₀ + ε)
    · exact χ.contDiff.contDiffAt.mul (hg.contDiffAt (isOpen_Ioo.mem_nhds hz))
    · have hd : 3 * ε / 4 < dist z z₀ := by
        rw [Real.dist_eq, lt_abs]
        rcases not_and_or.1 hz with h | h
        · right; linarith [not_lt.1 h]
        · left; linarith [not_lt.1 h]
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_id'.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds hd)] with w hw
      rw [χ.zero_of_le_dist hw.le, zero_mul]
  · show χ z * g z = g z
    rw [χ.one_of_mem_closedBall (x := z) (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> dsimp [χ] <;> linarith [hz.1, hz.2]), one_mul]

private lemma row_of_straightenable {P : SpacePicture κ Coupon} {k : κ} {z₀ ε : ℝ}
    {a b c A B C : ℝ → ℝ} (hs : IsStraightenable P k z₀ ε a b c)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) {lo hi : ℝ}
    (heq : ∀ z ∈ Icc lo hi, z ∈ Ioo (z₀ - ε) (z₀ + ε) ∧ A =ᶠ[𝓝 z] a ∧ B =ᶠ[𝓝 z] b ∧ C z = c z ∧
      |A z| ≤ ε ∧ |B z| + 2 * |C z| ≤ ε) :
    IsStraightRow ((P.map (shear A B C 1) : SpacePicture κ Coupon).map (flatten 3 2)) [(k, true)]
      (fun _ => -(1 / 3)) (lo - 1) (hi - 1) := by
  have hwin : ∀ p : Space, flatten 3 2 (shear A B C 1 p) ∈ columnBox (lo - 1) (hi - 1) →
      p 2 ∈ Icc lo hi ∧ p 0 ∈ Icc (-ε) (3 + ε) ∧ p 1 ∈ Icc (-2 - ε) (2 + ε) := by
    rintro p ⟨h0, h2, h1⟩
    simp only [flatten_zero, flatten_one, flatten_two, shear] at h0 h1 h2
    simp at h0 h1 h2
    rw [abs_le] at h0 h2
    have hz : p 2 ∈ Icc lo hi := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    obtain ⟨-, -, -, -, hA', hBC⟩ := heq _ hz
    have hA'' := abs_le.1 hA'
    refine ⟨hz, ⟨by linarith [h0.1], by linarith [h0.2]⟩, ?_⟩
    have hb : |C (p 2) * (p 0 - 1 - A (p 2))| ≤ 2 * |C (p 2)| := by
      rw [abs_mul, mul_comm 2]
      exact mul_le_mul_of_nonneg_left
        (abs_le.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩) (abs_nonneg _)
    have h3 := abs_le.1 hb
    have h4 := abs_le.1 (le_refl |B (p 2)|)
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hid : ∀ z ∈ Icc lo hi,
      flatten 3 2 (shear A B C 1 !₂[1 + a z, b z, z]) = !₂[-(1 / 3), z - 1, 0] := fun z hz => by
    obtain ⟨-, hAa, hBb, -⟩ := heq z hz
    ext i
    fin_cases i <;> simp [flatten_zero, flatten_one, flatten_two, shear, hAa.eq_of_nhds,
      hBb.eq_of_nhds]
    norm_num
  refine ⟨fun i j h => absurd h (by fin_cases i; fin_cases j; simp), fun _ => by norm_num,
    eq_empty_of_forall_notMem ?_, fun j y hy => ?_, ?_⟩
  · rintro _ ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, p, hp⟩
    obtain ⟨hz, h0, h1⟩ := hwin _ hp
    exact hs.coupons q hq p h0 h1 (heq _ hz).1
  · have hz : y + 1 ∈ Icc lo hi := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨d, hd, he⟩ := hs.covered (y + 1) (heq _ hz).1
    refine ⟨_, ⟨_, ⟨d, hd, rfl⟩, rfl⟩, ?_⟩
    show flatten 3 2 (shear A B C 1 d.framed.proj) = _
    rw [show d.framed.proj = _ from he, hid _ hz, add_sub_cancel_right]
  · rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩ hU
    have hU' : flatten 3 2 (shear A B C 1 d.framed.proj) ∈ columnBox (lo - 1) (hi - 1) := hU
    obtain ⟨hz, h0, h1⟩ := hwin _ hU'
    obtain ⟨hI, hAa, hBb, hCc, -⟩ := heq _ hz
    obtain ⟨x0, x1, hk, hdz, hd0, hd1, hneg, hf1⟩ := hs.strand d hd h0 h1 hI
    have hA0 : A (d.framed.proj 2) = a (d.framed.proj 2) := hAa.eq_of_nhds
    have hda := hAa.deriv_eq
    have hdb := hBb.deriv_eq
    have hF : ∀ i, coord i (tangentMap (𝓡 3) (𝓡 3) (shear A B C 1) d.framed) =
        ![coord 0 d.framed - deriv a (d.framed.proj 2) * coord 2 d.framed, 0,
          coord 2 d.framed] i := fun i => by
      rw [tangentMap_shear hA hB hC, hda, hdb, hCc, hA0]
      fin_cases i <;> simp [x0]
      linarith [hf1]
    refine ⟨⟨0, Nat.one_pos⟩, ?_⟩
    show flatten 3 2 (shear A B C 1 d.framed.proj) 0 = _ ∧
      flatten 3 2 (shear A B C 1 d.framed.proj) 2 = 0 ∧ _
    have hpos : shear A B C 1 d.framed.proj = !₂[1, 0, d.framed.proj 2] := by
      ext i
      fin_cases i <;> simp [shear, hAa.eq_of_nhds, hBb.eq_of_nhds, x0, x1]
    refine ⟨by simp [hpos, flatten_zero]; norm_num, by simp [hpos, flatten_two], ?_⟩
    have hflat : ∀ (w : TangentBundle (𝓡 3) Space) (i : Fin 3),
        coord i (tangentMap (𝓡 3) (𝓡 3) (flatten 3 2) w) =
          ![2 / 3 * coord 0 w, coord 2 w, -(coord 1 w) / 2] i := fun w i => by
      rw [tangentMap_flatten, coord_framedPoint]
      refine (congrArg (fun v : Space => v i) (flattenLinear_apply 3 2 w.2)).trans ?_
      fin_cases i <;> simp [coord]
    have hsame : d.direction.proj 2 = d.framed.proj 2 → ∀ i,
        coord i (tangentMap (𝓡 3) (𝓡 3) (shear A B C 1) d.direction) =
        ![coord 0 d.direction - deriv a (d.framed.proj 2) * coord 2 d.direction,
          coord 1 d.direction - (deriv b (d.framed.proj 2) * coord 2 d.direction +
            deriv C (d.framed.proj 2) * coord 2 d.direction *
              (d.direction.proj 0 - 1 - a (d.framed.proj 2)) +
            c (d.framed.proj 2) * (coord 0 d.direction -
              deriv a (d.framed.proj 2) * coord 2 d.direction)), coord 2 d.direction] i :=
      fun e i => by rw [tangentMap_shear hA hB hC, e, hda, hdb, hCc, hA0]
    have hp := hs.proj_eq d hd
    have hV := hsame (by rw [hp])
    refine ⟨⟨?_, ?_⟩, ⟨hk, ?_⟩, ?_, ?_⟩ <;>
      simp [RibbonPoint.framed, RibbonPoint.direction, hflat, hF, hV, hp, x0, hd0, hd1]
    · exact mul_neg_of_pos_of_neg hdz (by linarith [hneg]) 
    · exact hdz

/-- **Straight rows.** Some shear of space joined to the identity, resting on the slab of the box,
takes a picture that is straightenable at both faces to one with straight rows below and above the
cube. -/
theorem exists_shear_isStraightRow {P : SpacePicture κ Coupon} {k : κ} {ε₀ ε₂ : ℝ}
    {a₀ b₀ c₀ a₂ b₂ c₂ : ℝ → ℝ} (h₀ : IsStraightenable P k 0 ε₀ a₀ b₀ c₀)
    (h₂ : IsStraightenable P k 2 ε₂ a₂ b₂ c₂) :
    ∃ (g : ℝ → Space → Space) (δ : ℝ), 0 < δ ∧
      ContDiff ℝ ∞ (fun q : ℝ × Space => g q.1 q.2) ∧ (∀ s, Function.Injective (g s)) ∧
      (∀ s p, Function.Injective (fderiv ℝ (g s) p)) ∧ (∀ p, g 0 p = p) ∧
      (∀ s p, g s p 2 = p 2) ∧
      (∀ p, p 2 ∈ Icc (0 : ℝ) 2 → g 1 p = p ∧ ∀ w, fderiv ℝ (g 1) p w = w) ∧
      IsStraightRow ((P.map (g 1) : SpacePicture κ Coupon).map (flatten 3 2)) [(k, true)]
        (fun _ => -(1 / 3)) (-(1 + δ)) (-1) ∧
      IsStraightRow ((P.map (g 1) : SpacePicture κ Coupon).map (flatten 3 2)) [(k, true)]
        (fun _ => -(1 / 3)) 1 (1 + δ) := by
  let ε := min (min ε₀ ε₂) (1 / 2)
  have hε : 0 < ε := lt_min (lt_min h₀.pos h₂.pos) (by norm_num)
  have hε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hh : ε ≤ 1 / 2 := min_le_right _ _
  have s₀ : ∀ g ∈ ({a₀, b₀, c₀} : Set (ℝ → ℝ)), ContDiffOn ℝ ∞ g (Ioo (0 - ε) (0 + ε)) :=
    fun g hg => (h₀.smooth g hg).mono (Ioo_subset_Ioo (by linarith) (by linarith))
  have s₂ : ∀ g ∈ ({a₂, b₂, c₂} : Set (ℝ → ℝ)), ContDiffOn ℝ ∞ g (Ioo (2 - ε) (2 + ε)) :=
    fun g hg => (h₂.smooth g hg).mono (Ioo_subset_Ioo (by linarith) (by linarith))
  have hz : ∀ {z₀ ε' : ℝ} {a b c : ℝ → ℝ}, IsStraightenable P k z₀ ε' a b c → ε ≤ ε' →
      ∀ g ∈ ({a, b, c} : Set (ℝ → ℝ)), ∀ z ∈ Ioo (z₀ - ε) (z₀ + ε), z ∈ Icc (0 : ℝ) 2 →
        g z = 0 := fun {z₀ ε' a b c} h he g hg z hz h02 => by
    obtain ⟨x, y, w⟩ := h.zero z (Ioo_subset_Ioo (by linarith) (by linarith) hz) h02
    rcases hg with rfl | rfl | rfl <;> assumption
  -- the global functions
  have hglue : ∀ g₀ g₂ : ℝ → ℝ, ContDiffOn ℝ ∞ g₀ (Ioo (0 - ε) (0 + ε)) →
      ContDiffOn ℝ ∞ g₂ (Ioo (2 - ε) (2 + ε)) →
      (∀ z ∈ Ioo (0 - ε) (0 + ε), z ∈ Icc (0 : ℝ) 2 → g₀ z = 0) →
      (∀ z ∈ Ioo (2 - ε) (2 + ε), z ∈ Icc (0 : ℝ) 2 → g₂ z = 0) →
      ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ z ∈ Ioo (0 - ε / 2) (0 + ε / 2), G =ᶠ[𝓝 z] g₀) ∧
        (∀ z ∈ Ioo (2 - ε / 2) (2 + ε / 2), G =ᶠ[𝓝 z] g₂) ∧ ∀ z ∈ Icc (0 : ℝ) 2, G z = 0 := by
    intro g₀ g₂ h h' z₀ z₂
    obtain ⟨G₀, hs₀, he₀, ho₀, hn₀⟩ := exists_cut hε h
    obtain ⟨G₂, hs₂, he₂, ho₂, hn₂⟩ := exists_cut hε h'
    refine ⟨fun z => G₀ z + G₂ z, hs₀.add hs₂, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      rw [he₀ w hw, ho₂ w fun hh' => by linarith [hh'.1, hw.2], add_zero]
    · filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
      rw [he₂ w hw, ho₀ w fun hh' => by linarith [hh'.2, hw.1], zero_add]
    · have e₀ : G₀ z = 0 := by
        by_cases h : z ∈ Ioo (0 - ε) (0 + ε)
        exacts [hn₀ z (z₀ z h hz), ho₀ z h]
      have e₂ : G₂ z = 0 := by
        by_cases h : z ∈ Ioo (2 - ε) (2 + ε)
        exacts [hn₂ z (z₂ z h hz), ho₂ z h]
      simp [e₀, e₂]
  obtain ⟨A, hA, hA₀, hA₂, hAz⟩ := hglue a₀ a₂ (s₀ _ (by simp)) (s₂ _ (by simp))
    (hz h₀ hε₀ _ (by simp)) (hz h₂ hε₂ _ (by simp))
  obtain ⟨B, hB, hB₀, hB₂, hBz⟩ := hglue b₀ b₂ (s₀ _ (by simp)) (s₂ _ (by simp))
    (hz h₀ hε₀ _ (by simp)) (hz h₂ hε₂ _ (by simp))
  obtain ⟨C, hC, hC₀, hC₂, hCz⟩ := hglue c₀ c₂ (s₀ _ (by simp)) (s₂ _ (by simp))
    (hz h₀ hε₀ _ (by simp)) (hz h₂ hε₂ _ (by simp))
  have hsmall : ∀ z₀ ∈ Icc (0 : ℝ) 2,
      ∀ᶠ z in 𝓝 z₀, |A z| ≤ ε ∧ |B z| + 2 * |C z| ≤ ε := fun z₀ hz => by
    have hc1 : Continuous fun z => |A z| := hA.continuous.abs
    have hc2 : Continuous fun z => |B z| + 2 * |C z| :=
      hB.continuous.abs.add (continuous_const.mul hC.continuous.abs)
    exact (hc1.continuousAt.eventually (ge_mem_nhds (by simp [hAz z₀ hz, hε]))).and
      (hc2.continuousAt.eventually (ge_mem_nhds (by simp [hBz z₀ hz, hCz z₀ hz, hε])))
  obtain ⟨η₀, hη₀, hb₀⟩ := Metric.eventually_nhds_iff.1 (hsmall 0 (by norm_num))
  obtain ⟨η₂, hη₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (hsmall 2 (by norm_num))
  let δ := min (ε / 4) (min (η₀ / 2) (η₂ / 2))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδ₀ : δ ≤ η₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ η₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hzero : ∀ {G : ℝ → ℝ}, ContDiff ℝ ∞ G → (∀ z ∈ Icc (0 : ℝ) 2, G z = 0) →
      ∀ z ∈ Icc (0 : ℝ) 2, deriv G z = 0 := fun {G} hG h z hz => by
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 2) z := uniqueDiffOn_Icc two_pos z hz
    rw [← (hG.differentiable (by simp) z).derivWithin hu,
      derivWithin_congr (f₁ := G) (f := fun _ => (0 : ℝ)) h (h z hz), derivWithin_fun_const]
    rfl
  refine ⟨shear A B C, δ, hδ, contDiff_shear hA hB hC, fun s p q h => ?_, fun s p v w h => ?_,
    fun p => ?_, fun s p => by simp [shear], fun p hp => ⟨?_, fun w => ?_⟩, ?_, ?_⟩
  · have e2 := congrArg (fun x : Space => x 2) h
    simp [shear] at e2
    have e0 := congrArg (fun x : Space => x 0) h
    have e1 := congrArg (fun x : Space => x 1) h
    simp [shear, e2] at e0 e1
    ext i
    fin_cases i
    exacts [e0, by simpa [e0] using e1, e2]
  · rw [fderiv_shear hA hB hC, fderiv_shear hA hB hC] at h
    have e2 := congrArg (fun x : Space => x 2) h
    simp at e2
    have e0 := congrArg (fun x : Space => x 0) h
    have e1 := congrArg (fun x : Space => x 1) h
    simp [e2] at e0 e1
    ext i
    fin_cases i
    exacts [e0, by simpa [e0] using e1, e2]
  · ext i
    fin_cases i <;> simp [shear]
  · ext i
    fin_cases i <;> simp [shear, hAz _ hp, hBz _ hp, hCz _ hp]
  · rw [fderiv_shear hA hB hC]
    ext i
    fin_cases i <;> simp [hzero hA hAz _ hp, hzero hB hBz _ hp, hzero hC hCz _ hp, hCz _ hp]
  · have := row_of_straightenable h₀ hA hB hC (lo := -δ) (hi := 0) fun z hz => by
      have hzI : z ∈ Ioo (0 - ε / 2) (0 + ε / 2) :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      obtain ⟨u, v⟩ := hb₀ (y := z) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
      exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, hA₀ z hzI, hB₀ z hzI,
        (hC₀ z hzI).eq_of_nhds, u.trans hε₀, v.trans hε₀⟩
    rwa [show -δ - 1 = -(1 + δ) by ring, zero_sub] at this
  · have := row_of_straightenable h₂ hA hB hC (lo := 2) (hi := 2 + δ) fun z hz => by
      have hzI : z ∈ Ioo (2 - ε / 2) (2 + ε / 2) :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      obtain ⟨u, v⟩ := hb₂ (y := z) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
      exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, hA₂ z hzI, hB₂ z hzI,
        (hC₂ z hzI).eq_of_nhds, u.trans hε₂, v.trans hε₂⟩
    rwa [show (2 : ℝ) - 1 = 1 by norm_num, show 2 + δ - 1 = 1 + δ by ring] at this

end Canon.Skein

end
