import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatChart
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceCriteria
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.TubePieces

/-!
# From the stretched coordinates to the twice-punctured disc

The radial shrinking of the plane to the disc of radius `4`, applied at every height, carries
curves and framings in the plane less `(± 1, 0)` times an interval to links in the thickened disc.
It deforms radially to the identity.

## Main results

* `Canon.Skein.TwicePuncturedDisc.DiagonalLoop.isDiscSpaceLink_shrink`
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function
open Canon.PlatModel (discShrink discStretch discStretch_discShrink discStretch_eq_iff)

namespace Canon.Skein.TwicePuncturedDisc.DiagonalLoop

private abbrev Pt := (ℝ × ℝ) × ℝ

/-- Two vectors with a nonzero minor are independent. -/
lemma independent_of_minor {v f : Pt}
    (h : v.1.1 * f.1.2 - v.1.2 * f.1.1 ≠ 0 ∨ v.1.1 * f.2 - v.2 * f.1.1 ≠ 0 ∨
      v.1.2 * f.2 - v.2 * f.1.2 ≠ 0) : LinearIndependent ℝ ![v, f] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at hab
  obtain ⟨⟨h1, h2⟩, h3⟩ := hab
  obtain ⟨m, hm, ha, hb⟩ : ∃ m : ℝ, m ≠ 0 ∧ a * m = 0 ∧ b * m = 0 := by
    rcases h with h | h | h
    · exact ⟨_, h, by linear_combination f.1.2 * h1 - f.1.1 * h2,
        by linear_combination v.1.1 * h2 - v.1.2 * h1⟩
    · exact ⟨_, h, by linear_combination f.2 * h1 - f.1.1 * h3,
        by linear_combination v.1.1 * h3 - v.2 * h1⟩
    · exact ⟨_, h, by linear_combination f.2 * h2 - f.1.2 * h3,
        by linear_combination v.1.2 * h3 - v.2 * h2⟩
  exact ⟨(mul_eq_zero.1 ha).resolve_right hm, (mul_eq_zero.1 hb).resolve_right hm⟩

/-- The stretched plane less `(± 1, 0)`, times the interval. -/
def stretchedRegion : Set Pt := {p | (p.1.1 ^ 2 ≠ 1 ∨ p.1.2 ≠ 0) ∧ p.2 ∈ Ioo (0 : ℝ) 1}

lemma isOpen_stretchedRegion : IsOpen stretchedRegion :=
  ((isOpen_ne_fun (by fun_prop) continuous_const).union
      (isOpen_ne_fun (by fun_prop) continuous_const)).inter
    (isOpen_Ioo.preimage continuous_snd)

/-- The radial factor at stage `l`, at squared radius `n`: that of `discShrink` at `l = 0`. -/
def radialFactor (l n : ℝ) : ℝ := (1 - l) * (4 / √(3 + n)) + l

/-- Its derivative in the squared radius. -/
def radialSlope (l n : ℝ) : ℝ := -((1 - l) * (2 / (√(3 + n) * (3 + n))))

/-- The radial map at stage `l`, at every height. -/
def shrinkSpace (l : ℝ) : Pt → Pt := squeezeSpace (radialFactor l)

lemma shrinkSpace_zero (p : Pt) : shrinkSpace 0 p = (discShrink p.1, p.2) := by
  simp [shrinkSpace, squeezeSpace, radialFactor, discShrink, axisSq, Prod.ext_iff]

lemma shrinkSpace_one (p : Pt) : shrinkSpace 1 p = p := by
  simp [shrinkSpace, squeezeSpace, radialFactor]

lemma contDiff_radialFactor : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => radialFactor q.1 q.2)
    {q | 0 ≤ q.2} := by
  refine ((contDiffOn_const.sub contDiffOn_fst).mul (contDiffOn_const.div
    ((contDiffOn_const.add contDiffOn_snd).sqrt fun q hq => ?_) fun q hq => ?_)).add contDiffOn_fst
  · have : (0 : ℝ) < 3 + q.2 := by linarith [show (0 : ℝ) ≤ q.2 from hq]
    exact this.ne'
  · have : (0 : ℝ) < 3 + q.2 := by linarith [show (0 : ℝ) ≤ q.2 from hq]
    exact (sqrt_pos.2 this).ne'

lemma contDiff_shrinkSpace : ContDiff ℝ ∞ fun q : ℝ × Pt => shrinkSpace q.1 q.2 := by
  have hn : ContDiff ℝ ∞ fun q : ℝ × Pt => (q.1, axisSq q.2) :=
    contDiff_fst.prodMk (by unfold axisSq; fun_prop)
  exact ((contDiff_radialFactor.comp_contDiff hn fun q => axisSq_nonneg q.2).smul
    (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)

lemma hasDerivAt_radialFactor (l : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    HasDerivAt (radialFactor l) (radialSlope l n) n := by
  have h3 : 0 < 3 + n := by linarith
  have h := ((((hasDerivAt_id n).const_add 3).sqrt h3.ne').inv (sqrt_pos.2 h3).ne').const_mul
    ((1 - l) * 4)
  refine ((h.add_const l).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id_eq, radialSlope, sq_sqrt h3.le]
    field_simp
    ring
  · exact Filter.Eventually.of_forall fun m => by
      simp [radialFactor, div_eq_mul_inv, mul_assoc]

lemma radialFactor_pos {l n : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hn : 0 ≤ n) :
    0 < radialFactor l n ∧ 0 < radialFactor l n + 2 * radialSlope l n * n := by
  have h3 : 0 < 3 + n := by linarith
  have hs := sqrt_pos.2 h3
  have e : radialFactor l n + 2 * radialSlope l n * n =
      (1 - l) * (12 / (√(3 + n) * (3 + n))) + l := by
    rw [radialFactor, radialSlope]
    field_simp
    ring
  rw [e, radialFactor]
  have h1 : 0 < 4 / √(3 + n) := by positivity
  have h2 : 0 < 12 / (√(3 + n) * (3 + n)) := by positivity
  rcases hl.1.eq_or_lt with rfl | h
  · constructor <;> linarith
  · constructor <;> nlinarith [hl.2]

lemma injective_fderiv_shrinkSpace {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (p : Pt) :
    Injective (fderiv ℝ (shrinkSpace l) p) := by
  obtain ⟨D, hD, -, htriple⟩ :=
    hasFDerivAt_squeezeSpace (hasDerivAt_radialFactor l (axisSq_nonneg p))
  obtain ⟨h1, h2⟩ := radialFactor_pos hl (axisSq_nonneg p)
  rw [shrinkSpace, hD.fderiv]
  exact injective_of_triple_pos (htriple ▸ mul_pos h1 h2)

lemma injOn_shrinkSpace_zero : InjOn (shrinkSpace 0) univ := fun p _ q _ h => by
  simp only [shrinkSpace_zero, Prod.mk.injEq] at h
  exact Prod.ext (by rw [← (discStretch_discShrink p.1).1, h.1, (discStretch_discShrink q.1).1])
    h.2

lemma mapsTo_shrinkSpace_zero : MapsTo (shrinkSpace 0) stretchedRegion discRegion := by
  rintro p ⟨hp, hz⟩
  rw [shrinkSpace_zero]
  obtain ⟨he, hlt⟩ := discStretch_discShrink p.1
  have key : ∀ s : ℝ × ℝ, s = (2, 0) ∨ s = (-2, 0) → discShrink p.1 ≠ s := fun s hs e => by
    have h := (discStretch_eq_iff hlt).2 (e ▸ hs)
    rw [he] at h
    exact hp.elim (· h.1) (· h.2)
  exact ⟨mem_twicePuncturedDisc.2 ⟨hlt, key _ (.inl rfl), key _ (.inr rfl)⟩, hz⟩

/-- A curve and framing in stretched coordinates give a link in the thickened disc. -/
theorem isDiscSpaceLink_shrink {V F : ℝ → Pt} (hV : ContDiff ℝ ∞ V) (hF : ContDiff ℝ ∞ F)
    (hmem : ∀ t, V t ∈ stretchedRegion) (hper : Periodic V 1) (hperF : Periodic F 1)
    (hinj : ∀ s t, V s = V t → ∃ k : ℤ, t = s + k)
    (hind : ∀ t, LinearIndependent ℝ ![deriv V t, F t]) :
    IsDiscSpaceLink (n := 1) (fun _ t => shrinkSpace 0 (V t))
      fun _ t => fderiv ℝ (shrinkSpace 0) (V t) (F t) :=
  isDiscSpaceLink_pushforward isOpen_stretchedRegion
    (contDiff_shrinkSpace.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    (injOn_shrinkSpace_zero.mono (subset_univ _))
    (fun p _ => injective_fderiv_shrinkSpace (l := 0) (by simp) p) mapsTo_shrinkSpace_zero
    (fun _ => hV) (fun _ => hF) (fun _ => hmem) (fun _ => hper) (fun _ => hperF)
    (fun i j s t h => ⟨Subsingleton.elim i j, hinj s t h⟩) fun _ => hind

/-- Smooth families in stretched coordinates stay smooth after shrinking. -/
lemma contDiff_shrink_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : X → ℝ}
    {W H : X → Pt} (hl : ContDiff ℝ ∞ l) (hW : ContDiff ℝ ∞ W) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun x => shrinkSpace (l x) (W x)) ∧
      ContDiff ℝ ∞ fun x => fderiv ℝ (shrinkSpace (l x)) (W x) (H x) := by
  have hd : ContDiff ℝ ∞ fun q : ℝ × Pt => fderiv ℝ (shrinkSpace q.1) q.2 :=
    ContDiff.fderiv (f := fun q : ℝ × Pt => shrinkSpace q.1)
      (contDiff_shrinkSpace.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      contDiff_snd le_rfl
  exact ⟨contDiff_shrinkSpace.comp (hl.prodMk hW), (hd.comp (hl.prodMk hW)).clm_apply hH⟩

end Canon.Skein.TwicePuncturedDisc.DiagonalLoop

end
