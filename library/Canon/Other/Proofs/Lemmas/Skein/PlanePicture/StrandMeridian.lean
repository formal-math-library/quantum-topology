import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.HorizontalLoop
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Meridian

/-!
# Horizontal circles round one of four vertical strands

A link of space whose part in a horizontal slab consists of the four vertical strands of the picture
over the abscissae `-1`, `0`, `1`, `2`, together with a horizontal circle of radius less than one
round one of them in the slab, is `-(A⁴ + A⁻⁴)` times the link. The circle may be framed by any
non-zero vertical vector.

## Main definitions

* `Canon.Skein.PlanePicture.tiltLoop`: ellipses whose plane contains the normal of the picture;
* `Canon.Skein.PlanePicture.HasFourStrands`: the four strands in a slab.

## Main results

* `Canon.Skein.PlanePicture.mk_strand_meridian`: the circle round one strand.
-/

noncomputable section

open Set Function Real Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

open FrameParity Encircling
open Closure (sn cn contDiff_sn contDiff_cn sn_add_one cn_add_one hasDerivAt_sn hasDerivAt_cn
  sn_sq_add_cn_sq)
open LineKink (framed)

/-- The ellipse about `(cx, 0, cz)` with the half axes `(a, 0, e)` and `(0, b, 0)`. -/
def tiltLoop (cx cz a e b t : ℝ) : E3 := !₂[cx + a * cn t, b * sn t, cz + e * cn t]

/-- A constant vector of the picture, bent radially by `l`. -/
def tiltFrame (fx fz l t : ℝ) : E3 := !₂[fx + l * cn t, l * sn t, fz]

lemma contDiff_tiltLoop {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {cx cz a e b t : X → ℝ} (hcx : ContDiff ℝ ∞ cx) (hcz : ContDiff ℝ ∞ cz) (ha : ContDiff ℝ ∞ a)
    (he : ContDiff ℝ ∞ e) (hb : ContDiff ℝ ∞ b) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun q => tiltLoop (cx q) (cz q) (a q) (e q) (b q) (t q) := by
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [tiltLoop]
  · exact hcx.add (ha.mul (contDiff_cn.comp ht))
  · exact hb.mul (contDiff_sn.comp ht)
  · exact hcz.add (he.mul (contDiff_cn.comp ht))

lemma contDiff_tiltFrame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {fx fz l t : X → ℝ} (hfx : ContDiff ℝ ∞ fx) (hfz : ContDiff ℝ ∞ fz) (hl : ContDiff ℝ ∞ l)
    (ht : ContDiff ℝ ∞ t) : ContDiff ℝ ∞ fun q => tiltFrame (fx q) (fz q) (l q) (t q) := by
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [tiltFrame]
  · exact hfx.add (hl.mul (contDiff_cn.comp ht))
  · exact hl.mul (contDiff_sn.comp ht)
  · exact hfz

/-- **Ellipses are framed loops**, by a constant vector of the picture out of their plane, and
horizontal ones also by vertical vectors bent radially. -/
theorem isFramedLoop_tilt (cx cz : ℝ) {a e b fx fz l : ℝ} (hb : b ≠ 0)
    (h : (l = 0 ∧ a * fz - e * fx ≠ 0) ∨
      (e = 0 ∧ fx = 0 ∧ 0 < a ∧ 0 < b ∧ (l ≠ 0 ∨ fz ≠ 0))) :
    IsFramedLoop (tiltLoop cx cz a e b) (tiltFrame fx fz l) := by
  have hae : a ≠ 0 ∨ e ≠ 0 := by
    rcases h with ⟨-, h⟩ | ⟨-, -, ha, -⟩
    · by_contra hne
      push Not at hne
      exact h (by rw [hne.1, hne.2]; ring)
    · exact .inl ha.ne'
  refine ⟨contDiff_tiltLoop contDiff_const contDiff_const contDiff_const contDiff_const
      contDiff_const contDiff_id,
    contDiff_tiltFrame contDiff_const contDiff_const contDiff_const contDiff_id,
    fun t => by simp [tiltLoop, sn_add_one, cn_add_one],
    fun t => by simp [tiltFrame, sn_add_one, cn_add_one], fun s t e' => ?_, fun t => ?_⟩
  · have h0 := congrArg (fun p : E3 => p 0) e'
    have h1 := congrArg (fun p : E3 => p 1) e'
    have h2 := congrArg (fun p : E3 => p 2) e'
    simp [tiltLoop, hb] at h0 h1 h2
    refine Closure.exists_eq_add_int h1 ?_
    rcases hae with ha | he
    · exact h0.resolve_right ha
    · exact h2.resolve_right he
  · have hd : HasDerivAt (tiltLoop cx cz a e b)
        !₂[a * -(2 * π * sn t), b * (2 * π * cn t), e * -(2 * π * sn t)] t := by
      refine LineKink.hasDerivAt_of_coords fun k => ?_
      fin_cases k <;> simp [tiltLoop]
      · simpa using ((hasDerivAt_cn t).const_mul a).const_add cx
      · exact (hasDerivAt_sn t).const_mul b
      · simpa using ((hasDerivAt_cn t).const_mul e).const_add cz
    rw [hd.deriv]
    refine LinearIndependent.pair_iff.2 fun α β hab => ?_
    have h0 := congrArg (fun p : E3 => p 0) hab
    have h1 := congrArg (fun p : E3 => p 1) hab
    have h2 := congrArg (fun p : E3 => p 2) hab
    simp [tiltFrame] at h0 h1 h2
    have hsc := sn_sq_add_cn_sq t
    obtain rfl : β = 0 := by
      rcases h with ⟨rfl, hdet⟩ | ⟨rfl, rfl, ha, hb', hlf⟩
      · refine (mul_eq_zero.1 ?_).resolve_right hdet
        linear_combination a * h2 - e * h0
      · rcases hlf with hl | hf
        · have hpos : 0 < a * sn t ^ 2 + b * cn t ^ 2 := by
            rcases eq_or_ne (sn t) 0 with hs | hs
            · have : cn t ^ 2 = 1 := by rw [hs] at hsc; linarith
              rw [hs, this]
              simpa using hb'
            · positivity
          have h3 : β * (l * (a * sn t ^ 2 + b * cn t ^ 2)) = 0 := by
            linear_combination (a * sn t) * h1 + (b * cn t) * h0
          exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero hl hpos.ne')
        · simpa [hf] using h2
    refine ⟨?_, rfl⟩
    by_contra hα
    simp [hα, hb, pi_ne_zero] at h0 h1 h2
    rw [h1] at hsc
    have hs : sn t ≠ 0 := fun hs => by rw [hs] at hsc; norm_num at hsc
    rcases hae with ha | he
    · exact hs (h0.resolve_left ha)
    · exact hs (h2.resolve_left he)

/-- The strands of the picture over the abscissae of the four strands. -/
def strandAbscissae : Set ℝ := {-1, 0, 1, 2}

/-- In the slab `|z - h| < μ` the link consists of the four vertical strands, framed by the normal
of the picture. -/
def HasFourStrands (L : FramedLink (𝓡 3) E3) (h μ : ℝ) : Prop :=
  {z ∈ L.support | |z.proj 2 - h| < μ} =
    framedPoint '' {w | w.re ∈ strandAbscissae ∧ |w.im - h| < μ}

variable {L₀ : FramedLink (𝓡 3) E3} {h μ : ℝ}

/-- A point of the link in the slab is on a strand. -/
lemma HasFourStrands.of_mem_image (hL : HasFourStrands L₀ h μ) {p : E3} (hp : p ∈ L₀.image)
    (hh : |p 2 - h| < μ) : p 1 = 0 ∧ p 0 ∈ strandAbscissae := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨w, ⟨hw, -⟩, rfl⟩ := (Set.ext_iff.1 hL z).1 ⟨hz, hh⟩
  exact ⟨by simp [spacePoint], by simpa [spacePoint] using hw⟩

/-- Two different abscissae of strands are at least one apart. -/
lemma strandAbscissae_spacing {x y : ℝ} (hx : x ∈ strandAbscissae) (hy : y ∈ strandAbscissae)
    (h : |x - y| < 1) : x = y := by
  rw [abs_lt] at h
  simp only [strandAbscissae, mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> linarith

/-- The box about a piece of a strand, of height `μ`. -/
def slabBox {μ : ℝ} (hμ : 0 < μ) : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[-p 0, p 2, μ * p 1]
      invFun := fun p => !₂[-p 0, p 2 / μ, p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp; ring
      left_inv := fun p => by ext i; fin_cases i <;> simp [hμ.ne']
      right_inv := fun p => by ext i; fin_cases i <;> simp; field_simp }

lemma isPositiveEmbedding_slabBox (b : E3) (hμ : 0 < μ) :
    IsPositiveEmbedding (standardOrientation 3) (affineChart b (slabBox hμ)) :=
  isPositiveEmbedding_affineChart b _ (by rw [Matrix.det_fin_three]; simp [slabBox, hμ])

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- **A circle round one strand** in a slab where there are only the strands is a meridian. -/
theorem mk_strand_meridian (hμ : 0 < μ) (hL₀ : HasFourStrands L₀ h μ) {q : ℝ}
    (hq : q ∈ strandAbscissae) {ρ c : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hc : c ≠ 0)
    {L : FramedLink (𝓡 3) E3}
    (hL : L.support = L₀.support ∪ loopPoints (tiltLoop q h ρ 0 ρ) (tiltFrame 0 c 0)) :
    SkeinModule.mk (standardOrientation 3) R A L =
      -((A : R) ^ 4 + (↑A⁻¹ : R) ^ 4) • SkeinModule.mk (standardOrientation 3) R A L₀ := by
  let r : ℝ → ℝ := fun s => ρ + s * (3 / 4 - ρ)
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, r s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    obtain ⟨h1, h2⟩ := hs
    obtain ⟨h3, h4⟩ := hρ
    exact ⟨by simp only [r]; nlinarith, by simp only [r]; nlinarith⟩
  obtain ⟨L', hL', e⟩ := exists_mk_eq_moving_loop
    (x := fun s => tiltLoop q h (r s) 0 (r s)) (v := fun s => tiltFrame 0 ((1 - s) * c) s)
    (contDiff_tiltLoop contDiff_const contDiff_const
      (contDiff_const.add (contDiff_fst.mul contDiff_const)) contDiff_const
      (contDiff_const.add (contDiff_fst.mul contDiff_const)) contDiff_snd)
    (contDiff_tiltFrame contDiff_const ((contDiff_const.sub contDiff_fst).mul contDiff_const)
      contDiff_fst contDiff_snd)
    (fun s hs => isFramedLoop_tilt _ _ (hr s hs).1.ne' (.inr ⟨rfl, rfl, (hr s hs).1, (hr s hs).1,
      by
        rcases eq_or_ne s 0 with rfl | h0
        · exact .inr (by simpa using hc)
        · exact .inl h0⟩))
    (L₀ := L₀) (fun s hs t hmem => by
      obtain ⟨h1, h2⟩ := hL₀.of_mem_image hmem (by simpa [tiltLoop] using hμ)
      simp [tiltLoop, (hr s hs).1.ne'] at h1 h2
      have h3 := sn_sq_add_cn_sq t
      rw [h1] at h3
      have hcn : cn t = 1 ∨ cn t = -1 := sq_eq_one_iff.1 (by linarith)
      have key := strandAbscissae_spacing h2 hq (by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hr s hs).1]
        rcases hcn with e | e <;> rw [e] <;> simpa using (hr s hs).2)
      rcases hcn with e | e <;> rw [e] at key <;> linarith [(hr s hs).1])
    (L := L) (by rw [hL]; simp [r]) A
  rw [e]
  refine mk_meridian A (isPositiveEmbedding_slabBox (spacePoint ⟨q, h⟩) hμ) ?_ (hL'.trans ?_)
  · ext z
    constructor
    · rintro ⟨hz, p, hp, ep⟩
      have e2 := congrArg (fun p : E3 => p 2) ep
      have e0 := congrArg (fun p : E3 => p 0) ep
      simp [affineChart, slabBox, spacePoint] at e0 e2
      have hin : |z.proj 2 - h| < μ := by
        rw [← e2, add_sub_cancel_left, abs_mul, abs_of_pos hμ]
        exact mul_lt_of_lt_one_right hμ (hp 1)
      obtain ⟨w, ⟨hw, -⟩, rfl⟩ := (Set.ext_iff.1 hL₀ z).1 ⟨hz, hin⟩
      simp [spacePoint] at e0 e2
      have hwq : w.re = q := strandAbscissae_spacing hw hq (by
        rw [← e0, add_sub_cancel_left, abs_neg]; exact hp 0)
      have e1 := congrArg (fun p : E3 => p 1) ep
      simp [affineChart, slabBox, spacePoint] at e1
      refine ⟨(p, vertical), ⟨⟨?_, e1, rfl⟩, hp⟩, ?_⟩
      · simp
        linarith
      · rw [framed_affineChart]
        refine TotalSpace.ext ep (heq_of_eq ?_)
        show slabBox hμ vertical = normal
        ext i
        fin_cases i <;> simp [slabBox, vertical, normal]
    · rintro ⟨⟨p, v⟩, ⟨⟨h0, h2, hv⟩, hb⟩, rfl⟩
      simp only [Finset.mem_singleton] at h0
      simp only at h2 hv
      subst hv
      refine ⟨?_, p, hb, rfl⟩
      have hin : |μ * p 1| < μ := by
        rw [abs_mul, abs_of_pos hμ]
        exact mul_lt_of_lt_one_right hμ (hb 1)
      refine ((Set.ext_iff.1 hL₀ _).2 ⟨⟨q, h + μ * p 1⟩, ⟨hq, by simpa using hin⟩, ?_⟩).1
      rw [framed_affineChart]
      refine TotalSpace.ext ?_ (heq_of_eq ?_)
      · ext i
        fin_cases i <;> simp [slabBox, spacePoint, h0, h2]
      · show normal = slabBox hμ vertical
        ext i
        fin_cases i <;> simp [slabBox, vertical, normal]
  · have key : ∀ t θ, cn t = -Real.cos θ → sn t = -Real.sin θ →
        (⟨tiltLoop q h (3 / 4) 0 (3 / 4) t, tiltFrame 0 0 1 t⟩ : TangentBundle (𝓡 3) E3) =
          framed (𝓡 3) (affineChart (spacePoint ⟨q, h⟩) (slabBox hμ))
            (circlePt (3 / 4) θ, circlePt 1 θ) := fun t θ hc hs => by
      rw [framed_affineChart]
      refine TotalSpace.ext ?_ (heq_of_eq ?_)
      · ext i
        fin_cases i <;> simp [slabBox, circlePt, spacePoint, tiltLoop, hc, hs]
      · show tiltFrame 0 0 1 t = slabBox hμ (circlePt 1 θ)
        ext i
        fin_cases i <;> simp [slabBox, circlePt, tiltFrame, hc, hs]
    rw [show r 1 = 3 / 4 by simp only [r]; ring, show ((1 : ℝ) - 1) * c = 0 by ring, loopPoints,
      meridianSet, ← range_comp]
    congr 1
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨t, rfl⟩ := hz
      exact ⟨2 * π * t + π, (key t _ (by simp [cn]) (by simp [sn])).symm⟩
    · obtain ⟨θ, rfl⟩ := hz
      have hp : (2 * π : ℝ) ≠ 0 := by positivity
      exact ⟨(θ - π) / (2 * π),
        key _ θ (by simp [cn, mul_div_cancel₀ _ hp]) (by simp [sn, mul_div_cancel₀ _ hp])⟩

end Canon.Skein.PlanePicture

end
