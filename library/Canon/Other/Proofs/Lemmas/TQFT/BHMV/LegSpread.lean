import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutsStraight
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpreadCharts

/-!
# Straight lines over the holes spread into legs

Links which over short intervals about the centres of the holes consist of the same straight
lines, in a low box and well below the holes where they pass under the centres, are moved by the
same motions of the plane to links which agree above a level a little below the holes. About the
level touching the holes from below the common part consists of upright legs, one on either side
of each hole for each line, and every other point lies lower.

## Main results

* `Canon.BHMVPlanar.mem_planarRegion_of_box`
* `Canon.BHMVPlanar.exists_legSpread`
-/

noncomputable section

open Set Function Bundle
open Canon.PlanarMatching (petalSize petalPlace)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.Encircling (planarLift)
open Skein.LineKink (Space framed)

variable {g : ℕ}

/-- The low box round the row of the holes is in the disc. -/
lemma mem_planarRegion_of_box (hg : 0 < g) {p : ℝ × ℝ}
    (hx : p.1 ∈ Icc (79 / 50 : ℝ) (3 * g + 137 / 100)) (hy : p.2 ∈ Icc (-(47 / 20) : ℝ) (3 / 2))
    (hoff : ∀ j : Fin g, 1 < |p.1 - petalCentre j| ∨ 1 < |p.2|) : p ∈ planarRegion g := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  refine mem_planarRegion.2 ⟨?_, fun j => ?_⟩
  · have h1 : p.1 ^ 2 ≤ (3 * g + 137 / 100 : ℝ) ^ 2 := by
      have := hx.1; have := hx.2; nlinarith
    have h2 : p.2 ^ 2 ≤ (47 / 20 : ℝ) ^ 2 := by
      have := hy.1; have := hy.2; nlinarith
    nlinarith
  · show 1 < (p.1 - petalCentre j) ^ 2 + p.2 ^ 2
    rcases hoff j with h | h <;>
      nlinarith [(one_lt_sq_iff_one_lt_abs _).2 h, sq_nonneg p.2, sq_nonneg (p.1 - petalCentre j)]

/-- The points of a link in the coordinates of the plane. -/
def planePoints (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) : Set (ℝ × ℝ) :=
  (fun x : Space => (x 0, x 1)) '' (inSpace L).image

/-- A motion of the plane which keeps the points of a link in the region moves the link. -/
theorem exists_moved_plane (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
    {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hΦ : IsEmbeddingFamily Φ)
    (hU : ∀ s, ∀ p ∈ planePoints L, Φ s p ∈ planarRegion g) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      (inSpace L').support = tangentMap (𝓡 3) (𝓡 3) (levelMap (Φ 1)) '' (inSpace L).support ∧
      planePoints L' = Φ 1 '' planePoints L := by
  obtain ⟨L', hiso, hs, hi⟩ := exists_moved_levelMap L hΦ fun s x hx =>
    mem_union_singleton.2 ⟨by simpa using hU s _ (mem_image_of_mem _ hx),
      by simpa using (mem_union_singleton.1 (image_inSpace_subset L hx)).2⟩
  refine ⟨L', hiso, hs, ?_⟩
  rw [planePoints, planePoints, hi, image_image, image_image]
  simp

private lemma tangentMap_levelMap_comp {F G : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (z : TangentBundle (𝓡 3) Space) :
    tangentMap (𝓡 3) (𝓡 3) (levelMap F) (tangentMap (𝓡 3) (𝓡 3) (levelMap G) z) =
      tangentMap (𝓡 3) (𝓡 3) (levelMap (F ∘ G)) z := by
  rw [show levelMap (F ∘ G) = levelMap F ∘ levelMap G from by
    funext p; ext i; fin_cases i <;> simp]
  exact (tangentMap_comp_at z
      ((contDiff_levelMap hF).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((contDiff_levelMap hG).contMDiff.mdifferentiableAt (n := ∞) (by simp))).symm

/-- A convex combination lies in an interval with its ends. -/
private lemma lerp_mem {t x y l r : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hx : x ∈ Icc l r)
    (hy : y ∈ Icc l r) : x + t * (y - x) ∈ Icc l r := by
  simpa using (convex_Icc l r).add_smul_sub_mem hx hy (t := t) ⟨t0, t1⟩

/-- The share that lowers the plane beside the holes. -/
private def lowShare (d : ℝ) : ℝ :=
  Real.smoothTransition ((d ^ 2 - (26 / 25) ^ 2) / ((27 / 25) ^ 2 - (26 / 25) ^ 2))

/-- The share that brings down the ends of the lines along a ramp of width `w`. -/
private def endShare (w d : ℝ) : ℝ := ramp ((d - 57 / 50) / w) + ramp ((-d - 57 / 50) / w)

private lemma lowShare_spec : ContDiff ℝ ∞ lowShare ∧ (∀ d, lowShare d ∈ Icc (0 : ℝ) 1) ∧
    (∀ d, 27 / 25 ≤ |d| → lowShare d = 1) ∧ ∀ d, |d| ≤ 26 / 25 → lowShare d = 0 := by
  refine ⟨Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _),
    fun d => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun d hd => Real.smoothTransition.one_of_one_le ?_,
    fun d hd => Real.smoothTransition.zero_of_nonpos ?_⟩
  · rw [le_div_iff₀ (by norm_num), ← sq_abs d]; nlinarith
  · rw [div_nonpos_iff]
    exact .inr ⟨by rw [← sq_abs d]; nlinarith [abs_nonneg d], by norm_num⟩

private lemma endShare_eq {w : ℝ} (hw : 0 < w) (d : ℝ) :
    endShare w d = ramp ((|d| - 57 / 50) / w) := by
  rcases le_total 0 d with h | h
  · rw [endShare, abs_of_nonneg h,
      (ramp_spec _).1 (div_nonpos_of_nonpos_of_nonneg (show -d - 57 / 50 ≤ 0 by linarith) hw.le),
      add_zero]
  · rw [endShare, abs_of_nonpos h,
      (ramp_spec _).1 (div_nonpos_of_nonpos_of_nonneg (show d - 57 / 50 ≤ 0 by linarith) hw.le),
      zero_add]

private lemma share_low (x : ℝ) : holeShare g lowShare x ∈ Icc (0 : ℝ) 1 ∧
    (∀ j : Fin g, |x - petalCentre j| < 3 / 2 →
      holeShare g lowShare x = lowShare (x - petalCentre j)) ∧
    ((∀ j : Fin g, 27 / 25 ≤ |x - petalCentre j|) → holeShare g lowShare x = 1) :=
  holeShare_spec (by norm_num) lowShare_spec.2.1 lowShare_spec.2.2.1 x

/-- A link lying low which keeps well off the centres below the lines. -/
private def Fits (ε δ₀ : ℝ) (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) : Prop :=
  ∀ p ∈ planePoints L, p.1 ∈ Icc (17 / 10 : ℝ) (3 * g + 13 / 10) ∧
    p.2 ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ∧
    ∀ j : Fin g, |p.1 - petalCentre j| ≤ ε → 1 < p.2 ∨ p.2 < -1 - δ₀

/-- The functions of the motions: the stretch `φ`, the lowering `low` beside the holes, the sign
`side` of the sides and the width of the ramps at the ends of the lines. -/
private structure SpreadData (g : ℕ) (ε δ₀ δ : ℝ) where
  φ : ℝ → ℝ
  low : ℝ → ℝ
  side : ℝ → ℝ
  width : ℝ
  contDiff_φ : ContDiff ℝ ∞ φ
  deriv_φ : ∀ x, 0 < deriv φ x
  φ_mem : ∀ x ∈ Icc (17 / 10 : ℝ) (3 * g + 13 / 10), φ x ∈ Icc (8 / 5 : ℝ) (3 * g + 27 / 20)
  φ_left : ∀ j : Fin g, φ (petalCentre j - ε) = petalCentre j - 127 / 100
  φ_right : ∀ j : Fin g, φ (petalCentre j + ε) = petalCentre j + 127 / 100
  contDiff_low : ContDiff ℝ ∞ low
  deriv_low : ∀ x, 0 < deriv low x
  low_bottom : low (-(3 / 2)) = -(11 / 10)
  low_one : low 1 = 0
  low_top : low (3 / 2) = 1 / 20
  contDiff_side : ContDiff ℝ ∞ side
  abs_side : ∀ x, |side x| ≤ 1
  side_apply : ∀ (j : Fin g) (u : ℝ), |u| ∈ Icc (11 / 10 : ℝ) (13 / 10) →
    side (petalCentre j + u) = if 0 ≤ u then 1 else -1
  width_pos : 0 < width
  width_le : width ≤ 1 / 40
  deriv_shear : ∀ t, 0 < 1 + width * (4 / 5) * deriv side t
  eps_pos : 0 < ε
  delta_le : δ ≤ 1 / 50
  delta_le₀ : δ ≤ δ₀
  low_delta : low (-1 - δ₀) ≤ -1 - δ

namespace SpreadData

variable {ε δ₀ δ : ℝ} (S : SpreadData g ε δ₀ δ)

/-- The stretch. -/
def stretchMap : ℝ → ℝ × ℝ → ℝ × ℝ := squeezeFst S.φ fun _ => 1

/-- The lowering beside the holes. -/
def lowerMap : ℝ → ℝ × ℝ → ℝ × ℝ := squeezeSnd S.low (holeShare g lowShare)

/-- The drop outside the lines. -/
def dropMap : ℝ → ℝ × ℝ → ℝ × ℝ :=
  squeezeSnd (fun y => y - 5 / 4) (holeShare g (endShare S.width))

/-- The shear making the ends upright. -/
def shearMap : ℝ → ℝ × ℝ → ℝ × ℝ :=
  squeezeFst (fun x => x + S.width * (4 / 5) * S.side x) fun y => ramp (y + 3 / 2)

/-- The second coordinate after the lowering. -/
def lowered (p : ℝ × ℝ) : ℝ := p.2 + holeShare g lowShare p.1 * (S.low p.2 - p.2)

/-- The second coordinate after the drop. -/
def dropped (p : ℝ × ℝ) : ℝ :=
  S.lowered p - holeShare g (endShare S.width) p.1 * (5 / 4)

/-- The motions one after the other. -/
def total : ℝ × ℝ → ℝ × ℝ := S.shearMap 1 ∘ S.dropMap 1 ∘ S.lowerMap 1 ∘ S.stretchMap 1

/-- The distance of a leg from its centre for a line at the height `y`. -/
def legDist (y : ℝ) : ℝ := 57 / 50 + S.width * (4 / 5) * (S.low y + 3 / 2)

lemma share_end (x : ℝ) : holeShare g (endShare S.width) x ∈ Icc (0 : ℝ) 1 ∧
    (∀ j : Fin g, |x - petalCentre j| < 3 / 2 →
      holeShare g (endShare S.width) x = endShare S.width (x - petalCentre j)) ∧
    ((∀ j : Fin g, 57 / 50 + S.width ≤ |x - petalCentre j|) →
      holeShare g (endShare S.width) x = 1) :=
  holeShare_spec (by linarith [S.width_le])
    (fun u => by rw [endShare_eq S.width_pos]; exact (ramp_spec _).2.2.1)
    (fun u hu => by
      rw [endShare_eq S.width_pos]
      exact (ramp_spec _).2.1 (by rw [le_div_iff₀ S.width_pos]; linarith)) x

lemma endShare_zero {u : ℝ} (hu : |u| ≤ 57 / 50) : endShare S.width u = 0 := by
  rw [endShare_eq S.width_pos]
  exact (ramp_spec _).1 (div_nonpos_of_nonpos_of_nonneg (by linarith) S.width_pos.le)

lemma isEmbeddingFamily_stretchMap : IsEmbeddingFamily S.stretchMap :=
  isEmbeddingFamily_squeezeFst S.contDiff_φ S.deriv_φ contDiff_const fun _ => ⟨zero_le_one, le_rfl⟩

lemma isEmbeddingFamily_lowerMap : IsEmbeddingFamily S.lowerMap :=
  isEmbeddingFamily_squeezeSnd S.contDiff_low S.deriv_low (contDiff_holeShare lowShare_spec.1)
    fun x => (share_low x).1

lemma isEmbeddingFamily_dropMap : IsEmbeddingFamily S.dropMap :=
  isEmbeddingFamily_squeezeSnd (contDiff_id.sub contDiff_const)
    (fun t => by rw [deriv_sub_const, deriv_id'']; exact one_pos)
    (contDiff_holeShare ((contDiff_ramp.comp ((contDiff_id.sub contDiff_const).div_const _)).add
      (contDiff_ramp.comp ((contDiff_neg.sub contDiff_const).div_const _))))
    fun x => (S.share_end x).1

lemma isEmbeddingFamily_shearMap : IsEmbeddingFamily S.shearMap :=
  isEmbeddingFamily_squeezeFst (contDiff_id.add (contDiff_const.mul S.contDiff_side)) (fun t => by
    rw [((hasDerivAt_id' t).fun_add
      ((S.contDiff_side.differentiable (by simp) t).hasDerivAt.const_mul _)).deriv]
    exact S.deriv_shear t)
    (contDiff_ramp.comp (contDiff_id.add contDiff_const)) fun y => (ramp_spec _).2.2.1

lemma contDiff_total : ContDiff ℝ ∞ S.total :=
  (S.isEmbeddingFamily_shearMap.contDiff_member 1).comp
    ((S.isEmbeddingFamily_dropMap.contDiff_member 1).comp
      ((S.isEmbeddingFamily_lowerMap.contDiff_member 1).comp
        (S.isEmbeddingFamily_stretchMap.contDiff_member 1)))

lemma stretchMap_one (p : ℝ × ℝ) : S.stretchMap 1 p = (S.φ p.1, p.2) := by
  simp [stretchMap, squeezeFst_one]

lemma lowerMap_one (p : ℝ × ℝ) : S.lowerMap 1 p = (p.1, S.lowered p) := by
  simp [lowerMap, squeezeSnd_one, lowered]

lemma dropMap_lowerMap (p : ℝ × ℝ) : S.dropMap 1 (S.lowerMap 1 p) = (p.1, S.dropped p) := by
  rw [lowerMap_one]; simp [dropMap, squeezeSnd_one, dropped]; ring

lemma shearMap_eq (s : ℝ) (p : ℝ × ℝ) : S.shearMap s p =
    (p.1 + Real.smoothTransition s * ramp (p.2 + 3 / 2) * (S.width * (4 / 5) * S.side p.1),
      p.2) := by
  simp [shearMap, squeezeFst]

lemma total_snd (p : ℝ × ℝ) : (S.total p).2 = S.dropped (S.φ p.1, p.2) := by
  simp [total, stretchMap_one, dropMap_lowerMap, shearMap_eq]

lemma total_fst (p : ℝ × ℝ) : (S.total p).1 = S.φ p.1 +
    ramp (S.dropped (S.φ p.1, p.2) + 3 / 2) * (S.width * (4 / 5) * S.side (S.φ p.1)) := by
  simp [total, stretchMap_one, dropMap_lowerMap, shearMap_eq]

lemma low_mem {y : ℝ} (hy : y ∈ Ioo (1 : ℝ) (3 / 2)) : S.low y ∈ Ioo (0 : ℝ) (1 / 20) :=
  ⟨S.low_one ▸ strictMono_of_deriv_pos S.deriv_low hy.1,
    S.low_top ▸ strictMono_of_deriv_pos S.deriv_low hy.2⟩

lemma legDist_mem {y : ℝ} (hy : y ∈ Ioo (1 : ℝ) (3 / 2)) :
    S.legDist y ∈ Ioo (57 / 50 : ℝ) (6 / 5) := by
  obtain ⟨b₁, b₂⟩ := S.low_mem hy
  have := S.width_pos
  have := S.width_le
  constructor <;> simp only [legDist] <;> nlinarith

/-- Where a line crosses the band it is upright over its leg. -/
lemma total_line_fst (j : Fin g) {x y : ℝ} (hy : y ∈ Ioo (1 : ℝ) (3 / 2))
    (hx : |S.φ x - petalCentre j| ≤ 127 / 100)
    (hband : |(S.total (x, y)).2 + 1| ≤ δ) :
    (S.total (x, y)).1 = if 0 ≤ S.φ x - petalCentre j then petalCentre j + S.legDist y
      else petalCentre j - S.legDist y := by
  have hδ := S.delta_le
  have hw := S.width_le
  have hw0 := S.width_pos
  obtain ⟨h₁, h₂⟩ := abs_le.1 hband
  obtain ⟨b₁, b₂⟩ := S.low_mem hy
  rw [S.total_fst]
  rw [S.total_snd] at h₁ h₂
  set u := S.φ x - petalCentre j with hudef
  have hu3 : |S.φ x - petalCentre j| < 3 / 2 := by linarith
  have e₂ := (share_low (S.φ x)).2.1 j hu3
  have e₃ := (S.share_end (S.φ x)).2.1 j hu3
  simp only [dropped, lowered, e₂, e₃] at h₁ h₂ ⊢
  have hu1 : 57 / 50 < |u| := by
    by_contra hle
    rw [S.endShare_zero (not_lt.1 hle)] at h₁ h₂
    obtain ⟨l₀, l₁⟩ := lowShare_spec.2.1 u
    have := (lerp_mem l₀ l₁ (x := y) (y := S.low y) (l := 0) (r := 2)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨b₁.le, by linarith⟩).1
    linarith
  rw [lowShare_spec.2.2.1 u (by linarith), endShare_eq hw0] at h₁ h₂ ⊢
  set t := (|u| - 57 / 50) / S.width with htdef
  have ht := (ramp_spec t).2.2.2.2 ⟨by linarith, by linarith⟩
  rw [(ramp_spec t).2.2.2.1 ht] at h₁ h₂ ⊢
  rw [(ramp_spec _).2.2.2.1 ⟨by linarith, by linarith⟩,
    show S.φ x = petalCentre j + u by rw [hudef]; ring,
    S.side_apply j u ⟨by linarith, by linarith⟩]
  have hu2 : |u| = 57 / 50 + S.width * t := by rw [htdef]; field_simp; ring
  simp only [legDist]
  split_ifs with hs
  · rw [abs_of_nonneg hs] at hu2
    linear_combination hu2
  · rw [abs_of_neg (not_le.1 hs)] at hu2
    linear_combination -hu2

/-- Every level of the band is reached on either side by each line. -/
lemma exists_total_eq (hε : 0 < ε) (j : Fin g) {y b : ℝ} (hy : y ∈ Ioo (1 : ℝ) (3 / 2))
    (hb : |b + 1| ≤ δ) (s : Bool) : ∃ x, |x - petalCentre j| ≤ ε ∧ (S.total (x, y)).2 = b ∧
      |S.φ x - petalCentre j| ≤ 127 / 100 ∧ (0 ≤ S.φ x - petalCentre j ↔ s = true) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hb
  obtain ⟨b₁, b₂⟩ := S.low_mem hy
  have hδ := S.delta_le
  have hw := S.width_le
  have hw0 := S.width_pos
  set t := (S.low y - b) * (4 / 5) with htdef
  have ht : t ∈ Icc (1 / 8 : ℝ) (7 / 8) := ⟨by linarith, by linarith⟩
  set m := 57 / 50 + S.width * t with hmdef
  have hm : 57 / 50 ≤ m ∧ m ≤ 127 / 100 := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  set u : ℝ := if s then m else -m with hudef
  have hu : |u| = m := by
    cases s <;> simp [hudef] <;> linarith [abs_of_nonneg (show 0 ≤ m by linarith)]
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc
    (show petalCentre j - ε ≤ petalCentre j + ε by linarith) S.contDiff_φ.continuous.continuousOn
    (show petalCentre j + u ∈ Icc _ _ by
      rw [S.φ_left, S.φ_right]
      obtain ⟨u₁, u₂⟩ := abs_le.1 (show |u| ≤ 127 / 100 by linarith)
      exact ⟨by linarith, by linarith⟩)
  have hu' : S.φ x - petalCentre j = u := by rw [ex]; ring
  refine ⟨x, abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_, by rw [hu', hu]; linarith, ?_⟩
  · have hu3 : |S.φ x - petalCentre j| < 3 / 2 := by rw [hu', hu]; linarith
    simp only [total_snd, dropped, lowered, (share_low (S.φ x)).2.1 j hu3,
      (S.share_end (S.φ x)).2.1 j hu3, hu', lowShare_spec.2.2.1 u (by linarith), endShare_eq hw0,
      hu, hmdef, show (57 / 50 + S.width * t - 57 / 50) / S.width = t by field_simp; ring,
      (ramp_spec t).2.2.2.1 ht]
    rw [htdef]; ring
  · rw [hu', hudef]
    cases s <;> simp <;> linarith

/-- The motions are continuous and injective. -/
lemma injective_total : Injective S.total :=
  (S.isEmbeddingFamily_shearMap.injective 1).comp ((S.isEmbeddingFamily_dropMap.injective 1).comp
    ((S.isEmbeddingFamily_lowerMap.injective 1).comp (S.isEmbeddingFamily_stretchMap.injective 1)))

/-- From where a line reaches a level of the band it stays below it up to its end. -/
lemma total_outer (j : Fin g) {y b : ℝ} (hy : y ∈ Ioo (1 : ℝ) (3 / 2))
    (hb : |b + 1| ≤ δ) (s : Bool) {x : ℝ} (hx : |x - petalCentre j| ≤ ε)
    (hx' : (S.total (x, y)).2 = b) (hs : 0 ≤ S.φ x - petalCentre j ↔ s = true) {x' : ℝ}
    (h : x' ∈ uIcc x (if s then petalCentre j + ε else petalCentre j - ε)) :
    (S.total (x', y)).2 ≤ b := by
  have hδ := S.delta_le
  have hw := S.width_le
  have hw0 := S.width_pos
  have hm := strictMono_of_deriv_pos S.deriv_φ
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  obtain ⟨b₁, b₂⟩ := abs_le.1 hb
  set e := if s then petalCentre j + ε else petalCentre j - ε with he
  have hend : (S.total (e, y)).2 < b := by
    have hu : |S.φ e - petalCentre j| = 127 / 100 := by
      cases s <;> simp [he, S.φ_left, S.φ_right] <;> norm_num
    have h3 : |S.φ e - petalCentre j| < 3 / 2 := by rw [hu]; norm_num
    simp only [total_snd, dropped, lowered, (share_low (S.φ e)).2.1 j h3,
      (S.share_end (S.φ e)).2.1 j h3, lowShare_spec.2.2.1 _ (by rw [hu]; norm_num),
      endShare_eq hw0, hu, (ramp_spec _).2.1 (show (1 : ℝ) ≤ (127 / 100 - 57 / 50) / S.width by
        rw [le_div_iff₀ hw0]; linarith)]
    linarith [(S.low_mem hy).2]
  have hφ : ∀ t ∈ uIcc x e, |S.φ t - petalCentre j| ≤ 127 / 100 := fun t ht => by
    obtain ⟨t₁, t₂⟩ := ht
    have l₁ : petalCentre j - ε ≤ t := le_trans (le_inf (show petalCentre j - ε ≤ x by linarith) (by
      cases s <;> simp only [he, Bool.false_eq_true, if_false, if_true] <;> linarith
          [S.eps_pos])) t₁
    have l₂ : t ≤ petalCentre j + ε := t₂.trans (sup_le (show x ≤ petalCentre j + ε by linarith) (by
      cases s <;> simp only [he, Bool.false_eq_true, if_false, if_true] <;> linarith [S.eps_pos]))
    exact abs_le.2 ⟨by linarith [hm.monotone l₁, S.φ_left j],
      by linarith [hm.monotone l₂, S.φ_right j]⟩
  by_contra hlt
  have hne : x' ≠ x := fun e' => by rw [e', hx'] at hlt; exact hlt le_rfl
  obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc
    ((continuous_snd.comp (S.contDiff_total.continuous.comp
      (Continuous.prodMk continuous_id continuous_const))).continuousOn (s := uIcc x' e))
    (show b ∈ uIcc (S.total (x', y)).2 (S.total (e, y)).2 from
      mem_uIcc.2 (.inr ⟨hend.le, (not_le.1 hlt).le⟩))
  have hte' : (S.total (t, y)).2 = b := hte
  have htx : t ∈ uIcc x e := uIcc_subset_uIcc_right h ht
  have hband : ∀ {u}, (S.total (u, y)).2 = b → |(S.total (u, y)).2 + 1| ≤ δ := fun e => e ▸ hb
  have hX := S.total_line_fst j hy (hφ x left_mem_uIcc) (hband hx')
  have hX' := S.total_line_fst j hy (hφ t htx) (hband hte')
  have hside : 0 ≤ S.φ t - petalCentre j ↔ s = true := by
    cases s
    · simp only [Bool.false_eq_true, iff_false, not_le] at hs ⊢
      simp only [he, Bool.false_eq_true, if_false] at htx
      rw [uIcc_of_ge (by linarith)] at htx
      linarith [hm.monotone htx.2]
    · simp only [iff_true] at hs ⊢
      simp only [he, if_true] at htx
      rw [uIcc_of_le (by linarith)] at htx
      linarith [hm.monotone htx.1]
  simp only [hs, hside] at hX hX'
  have := S.injective_total (Prod.ext (hX'.trans hX.symm) (hte'.trans hx'.symm) :
    S.total (t, y) = S.total (x, y))
  obtain rfl : t = x := congrArg Prod.fst this
  cases s
  · simp only [he, Bool.false_eq_true, if_false] at h ht
    rw [uIcc_of_ge (by linarith)] at h
    rw [uIcc_of_ge h.1] at ht
    exact hne (le_antisymm h.2 ht.2)
  · simp only [he, if_true] at h ht
    rw [uIcc_of_le (by linarith)] at h
    rw [uIcc_of_le h.2] at ht
    exact hne (le_antisymm ht.1 h.1)

/-- The legs. -/
lemma legs_eq (hε : 0 < ε) {a : Fin g → ℕ} {h : (j : Fin g) → Fin (a j) → ℝ}
    (hh : ∀ j i, h j i ∈ Ioo (1 : ℝ) (3 / 2)) :
    {p ∈ {p ∈ S.total '' {p | ∃ j, |p.1 - petalCentre j| ≤ ε ∧ ∃ i, p.2 = h j i} | -1 - δ ≤ p.2} |
        p.2 ≤ -1 + δ} =
      {p | (∃ r, p.1 = legAt a (fun j i => S.legDist (h j i)) r) ∧
        p.2 ∈ Icc (-1 - δ) (-1 + δ)} := by
  ext ⟨X, b⟩
  constructor
  · rintro ⟨⟨⟨⟨x, y⟩, ⟨j, hx, i, hy⟩, hF⟩, hlo⟩, hhi⟩
    obtain rfl : y = h j i := hy
    simp only at hlo hhi hx
    have hu : |S.φ x - petalCentre j| ≤ 127 / 100 := by
      obtain ⟨x₁, x₂⟩ := abs_le.1 hx
      have hm := strictMono_of_deriv_pos S.deriv_φ
      have := hm.monotone (show petalCentre j - ε ≤ x by linarith)
      have := hm.monotone (show x ≤ petalCentre j + ε by linarith)
      rw [S.φ_left, S.φ_right] at *
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hX := S.total_line_fst j (hh j i) hu (by
      rw [hF]; exact abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩)
    rw [hF] at hX
    refine ⟨⟨petalPlace a j (decide (0 ≤ S.φ x - petalCentre j))
      (if 0 ≤ S.φ x - petalCentre j then i.rev else i), ?_⟩, hlo, hhi⟩
    show X = _
    rw [legAt_place, show X = _ from hX]
    rcases le_or_gt 0 (S.φ x - petalCentre j) with hs | hs
    · rw [if_pos hs, if_pos (decide_eq_true hs), if_pos hs, Fin.rev_rev]
    · rw [if_neg hs.not_ge, if_neg (by simp [hs.not_ge]), if_neg hs.not_ge]
  · rintro ⟨⟨r, hr⟩, hb₁, hb₂⟩
    obtain ⟨j, s, i₀, rfl⟩ := PlanarMatching.exists_petalPlace a r
    obtain ⟨i, hi⟩ : ∃ i, i₀ = if s then i.rev else i :=
      ⟨if s then i₀.rev else i₀, by cases s <;> simp⟩
    simp only at hb₁ hb₂ hr
    obtain ⟨x, hx, hy, hu, hs⟩ := S.exists_total_eq hε j (hh j i) (b := b)
      (abs_le.2 ⟨by linarith, by linarith⟩) s
    have hX := S.total_line_fst j (hh j i) hu (by
      rw [hy]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    refine ⟨⟨⟨(x, h j i), ⟨j, hx, i, rfl⟩, Prod.ext ?_ hy⟩, hb₁⟩, hb₂⟩
    rw [hX, hr, legAt_place, hi]
    cases s
    · rw [if_neg (by simpa using hs)]; simp
    · rw [if_pos (hs.2 rfl)]; simp

/-- Beside the short intervals the stretch moves away from the centres. -/
lemma stretch_out {p : ℝ × ℝ} (j : Fin g) (hj : ε < |p.1 - petalCentre j|) {t : ℝ}
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (|p.1 - petalCentre j| ≤ |p.1 + t * (S.φ p.1 - p.1) - petalCentre j| ∨
        1 < |p.1 + t * (S.φ p.1 - p.1) - petalCentre j|) ∧
      127 / 100 ≤ |S.φ p.1 - petalCentre j| := by
  have hm := strictMono_of_deriv_pos S.deriv_φ
  rcases lt_abs.1 hj with hj | hj
  · have hφj := S.φ_right j ▸ hm (show petalCentre j + ε < p.1 by linarith)
    refine ⟨?_, le_abs.2 (.inl (by linarith))⟩
    rcases le_or_gt (p.1 - petalCentre j) (127 / 100) with hs | hs
    · have := mul_nonneg t0 (show 0 ≤ S.φ p.1 - p.1 by linarith)
      rcases le_or_gt 0 (p.1 - petalCentre j) with h0 | h0
      · exact .inl (by rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; linarith)
      · linarith [S.eps_pos]
    · exact .inr (lt_abs.2 (.inl (by linarith [(lerp_mem t0 t1 (x := p.1) (y := S.φ p.1)
        (l := petalCentre j + 127 / 100) (r := max p.1 (S.φ p.1)) ⟨by linarith, le_max_left _ _⟩
        ⟨by linarith, le_max_right _ _⟩).1])))
  · have hφj := S.φ_left j ▸ hm (show p.1 < petalCentre j - ε by linarith)
    refine ⟨?_, le_abs.2 (.inr (by linarith))⟩
    rcases le_or_gt (petalCentre j - p.1) (127 / 100) with hs | hs
    · have := mul_nonneg t0 (show 0 ≤ p.1 - S.φ p.1 by linarith)
      rcases le_or_gt 0 (petalCentre j - p.1) with h0 | h0
      · exact .inl (by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
      · linarith [S.eps_pos]
    · exact .inr (lt_abs.2 (.inr (by linarith [(lerp_mem t0 t1 (x := p.1) (y := S.φ p.1)
        (l := min p.1 (S.φ p.1)) (r := petalCentre j - 127 / 100) ⟨min_le_left _ _, by linarith⟩
        ⟨min_le_right _ _, by linarith⟩).2])))

lemma stretched_near {p : ℝ × ℝ} (j : Fin g) (hj : |S.φ p.1 - petalCentre j| < 127 / 100) :
    |p.1 - petalCentre j| ≤ ε := by
  by_contra h
  linarith [(S.stretch_out j (not_le.1 h) le_rfl zero_le_one).2]

variable {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}

/-- The stretch moves a fitting link. -/
lemma exists_stretched (hg : 0 < g) (hδ₀ : 0 < δ₀) (hL : Fits ε δ₀ L) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      (inSpace L').support =
        tangentMap (𝓡 3) (𝓡 3) (levelMap (S.stretchMap 1)) '' (inSpace L).support ∧
      ∀ p ∈ planePoints L', p.1 ∈ Icc (8 / 5 : ℝ) (3 * g + 27 / 20) ∧
        p.2 ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ∧
        ∀ j : Fin g, |p.1 - petalCentre j| < 127 / 100 → 1 < p.2 ∨ p.2 < -1 - δ₀ := by
  obtain ⟨L', hiso, hs, hp'⟩ := exists_moved_plane L S.isEmbeddingFamily_stretchMap fun s p hp => by
    obtain ⟨hx, hy, hc⟩ := hL p hp
    have hreg : p ∈ planarRegion g := by
      obtain ⟨x, hxi, rfl⟩ := hp
      exact (mem_union_singleton.1 (image_inSpace_subset L hxi)).1
    have t0 := Real.smoothTransition.nonneg s
    have t1 := Real.smoothTransition.le_one s
    obtain ⟨q₁, q₂⟩ := S.φ_mem p.1 hx
    rw [show S.stretchMap s p = (p.1 + Real.smoothTransition s * (S.φ p.1 - p.1), p.2) by
      simp [stretchMap, squeezeFst]]
    have hX := lerp_mem t0 t1 (x := p.1) (y := S.φ p.1) (l := 79 / 50) (r := 3 * g + 137 / 100)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩
    refine mem_planarRegion.2 ⟨(mem_planarRegion.1 (mem_planarRegion_of_box hg (p := (_, 3 / 2)) hX
      ⟨by norm_num, le_rfl⟩ fun _ => .inr (by norm_num))).1.trans_le' ?_, fun j => ?_⟩
    · simp only; nlinarith [hy.1, hy.2]
    · show 1 < (p.1 + _ - petalCentre j) ^ 2 + p.2 ^ 2
      rcases le_or_gt |p.1 - petalCentre j| ε with hj | hj
      · have : 1 < p.2 ^ 2 := (one_lt_sq_iff_one_lt_abs _).2
          (lt_abs.2 ((hc j hj).imp_right fun h => by linarith))
        nlinarith [sq_nonneg (p.1 + Real.smoothTransition s * (S.φ p.1 - p.1) - petalCentre j)]
      · rcases (S.stretch_out j hj t0 t1).1 with hj | hj
        · have := (mem_planarRegion.1 hreg).2 j
          have := sq_le_sq.2 hj
          simp only [petalCentre] at *
          linarith
        · nlinarith [(one_lt_sq_iff_one_lt_abs _).2 hj, sq_nonneg p.2]
  refine ⟨L', hiso, hs, ?_⟩
  rw [hp']
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨hx, hy, hc⟩ := hL p hp
  rw [stretchMap_one]
  exact ⟨S.φ_mem p.1 hx, hy, fun j hj => hc j (S.stretched_near j hj)⟩

/-- The lowering and the drop keep a stretched link in the region. -/
lemma exists_dropped (hg : 0 < g) (hδ₀ : 0 < δ₀)
    (hL : ∀ p ∈ planePoints L, p.1 ∈ Icc (8 / 5 : ℝ) (3 * g + 27 / 20) ∧
      p.2 ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ∧
      ∀ j : Fin g, |p.1 - petalCentre j| < 127 / 100 → 1 < p.2 ∨ p.2 < -1 - δ₀) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      (inSpace L').support =
        tangentMap (𝓡 3) (𝓡 3) (levelMap (S.dropMap 1 ∘ S.lowerMap 1)) '' (inSpace L).support ∧
      ∀ p ∈ planePoints L', p.1 ∈ Icc (8 / 5 : ℝ) (3 * g + 27 / 20) ∧
        p.2 ∈ Icc (-(47 / 20) : ℝ) (3 / 2) ∧
        ∀ j : Fin g, 26 / 25 < |p.1 - petalCentre j| ∨ 1 < |p.2| := by
  have hwm := strictMono_of_deriv_pos S.deriv_low
  have hlow : ∀ p ∈ planePoints L, ∀ t ∈ Icc (0 : ℝ) 1,
      p.2 + t * holeShare g lowShare p.1 * (S.low p.2 - p.2) ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ∧
      ∀ j : Fin g, 26 / 25 < |p.1 - petalCentre j| ∨
        1 < |p.2 + t * holeShare g lowShare p.1 * (S.low p.2 - p.2)| := by
    intro p hp t ⟨t0, t1⟩
    obtain ⟨-, hy, hc⟩ := hL p hp
    have hθ := (share_low (g := g) p.1).1
    refine ⟨lerp_mem (mul_nonneg t0 hθ.1) (mul_le_one₀ t1 hθ.1 hθ.2) hy
      ⟨by linarith [hwm.monotone hy.1, S.low_bottom], by linarith [hwm.monotone hy.2, S.low_top]⟩,
      fun j => ?_⟩
    rcases lt_or_ge (26 / 25) |p.1 - petalCentre j| with hj | hj
    · exact .inl hj
    · rw [(share_low p.1).2.1 j (by linarith), lowShare_spec.2.2.2 _ hj, mul_zero, zero_mul,
        add_zero]
      exact .inr (lt_abs.2 ((hc j (by linarith)).imp_right fun h => by linarith))
  obtain ⟨L₂, hiso₂, hs₂, hp₂⟩ := exists_moved_plane L S.isEmbeddingFamily_lowerMap fun s p hp => by
    obtain ⟨hx, -⟩ := hL p hp
    obtain ⟨hy, hj⟩ := hlow p hp (Real.smoothTransition s)
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    rw [show S.lowerMap s p = (p.1,
        p.2 + Real.smoothTransition s * holeShare g lowShare p.1 * (S.low p.2 - p.2)) by
      simp [lowerMap, squeezeSnd, squeezeFst]]
    exact mem_planarRegion_of_box hg ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], hy.2⟩ fun j => (hj j).imp_left fun h => by linarith
  have hdrop : ∀ p ∈ planePoints L, ∀ t ∈ Icc (0 : ℝ) 1,
      S.lowered p - t * holeShare g (endShare S.width) p.1 * (5 / 4) ∈
        Icc (-(47 / 20) : ℝ) (3 / 2) ∧
      ∀ j : Fin g, 26 / 25 < |p.1 - petalCentre j| ∨
        1 < |S.lowered p - t * holeShare g (endShare S.width) p.1 * (5 / 4)| := by
    intro p hp t ⟨t0, t1⟩
    obtain ⟨hy, hj⟩ := hlow p hp 1 ⟨zero_le_one, le_rfl⟩
    rw [one_mul] at hy hj
    change S.lowered p ∈ _ at hy
    change ∀ j : Fin g, _ ∨ 1 < |S.lowered p| at hj
    have hθ := (S.share_end p.1).1
    have h0 := mul_nonneg t0 hθ.1
    have h1 := mul_le_one₀ t1 hθ.1 hθ.2
    refine ⟨⟨?_, by linarith [hy.2]⟩, fun j => ?_⟩
    · by_cases hnear : ∃ j : Fin g, |p.1 - petalCentre j| < 57 / 50
      · obtain ⟨j, hj'⟩ := hnear
        rw [(S.share_end p.1).2.1 j (by linarith), S.endShare_zero hj'.le]
        linarith [hy.1]
      · push Not at hnear
        have : -(11 / 10) ≤ S.lowered p := by
          rw [lowered, (share_low p.1).2.2 fun j => le_trans (by norm_num) (hnear j), one_mul,
            add_sub_cancel]
          exact S.low_bottom ▸ hwm.monotone (hL p hp).2.1.1
        linarith
    · rcases lt_or_ge (26 / 25) |p.1 - petalCentre j| with h | h
      · exact .inl h
      · rw [(S.share_end p.1).2.1 j (by linarith), S.endShare_zero (by linarith), mul_zero,
          zero_mul, sub_zero]
        exact hj j
  obtain ⟨L₃, hiso₃, hs₃, hp₃⟩ := exists_moved_plane L₂ S.isEmbeddingFamily_dropMap fun s p hp => by
    rw [hp₂] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨hx, -⟩ := hL p hp
    obtain ⟨hy, hj⟩ := hdrop p hp (Real.smoothTransition s)
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    rw [lowerMap_one, show S.dropMap s (p.1, S.lowered p) = (p.1, S.lowered p -
        Real.smoothTransition s * holeShare g (endShare S.width) p.1 * (5 / 4)) by
      simp [dropMap, squeezeSnd, squeezeFst]; ring]
    exact mem_planarRegion_of_box hg ⟨by linarith [hx.1], by linarith [hx.2]⟩ hy
      fun j => (hj j).imp_left fun h => by linarith
  refine ⟨L₃, .trans _ _ _ hiso₂ hiso₃, ?_, ?_⟩
  · rw [hs₃, hs₂, image_image]
    exact image_congr fun z _ => tangentMap_levelMap_comp
      (S.isEmbeddingFamily_dropMap.contDiff_member 1)
      (S.isEmbeddingFamily_lowerMap.contDiff_member 1) z
  · rw [hp₃, hp₂, image_image]
    rintro _ ⟨p, hp, rfl⟩
    simp only [dropMap_lowerMap]
    have h := hdrop p hp 1 ⟨zero_le_one, le_rfl⟩
    rw [one_mul] at h
    exact ⟨(hL p hp).1, h⟩

/-- All the motions move a fitting link. -/
lemma exists_total (hg : 0 < g) (hδ₀ : 0 < δ₀) (hL : Fits ε δ₀ L) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      (inSpace L').support = tangentMap (𝓡 3) (𝓡 3) (levelMap S.total) '' (inSpace L).support ∧
      ∀ p ∈ planePoints L', p.1 ∈ Icc (79 / 50 : ℝ) (3 * g + 137 / 100) ∧ -(47 / 20) ≤ p.2 := by
  obtain ⟨L₁, hiso₁, hs₁, hb₁⟩ := S.exists_stretched hg hδ₀ hL
  obtain ⟨L₃, hiso₃, hs₃, hb₃⟩ := S.exists_dropped hg hδ₀ hb₁
  have hshift : ∀ (p : ℝ × ℝ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      |t * ramp (p.2 + 3 / 2) * (S.width * (4 / 5) * S.side p.1)| ≤ 1 / 50 := fun p t ⟨t0, t1⟩ => by
    obtain ⟨r0, r1⟩ := (ramp_spec (p.2 + 3 / 2)).2.2.1
    have hk : 0 ≤ S.width * (4 / 5) := mul_nonneg S.width_pos.le (by norm_num)
    rw [abs_mul, abs_mul t, abs_mul (S.width * (4 / 5)), abs_of_nonneg t0, abs_of_nonneg r0,
      abs_of_nonneg hk]
    exact ((mul_le_of_le_one_left (mul_nonneg hk (abs_nonneg _)) (mul_le_one₀ t1 r0 r1)).trans
      (mul_le_of_le_one_right hk (S.abs_side _))).trans (by linarith [S.width_le])
  obtain ⟨L₄, hiso₄, hs₄, hp₄⟩ := exists_moved_plane L₃ S.isEmbeddingFamily_shearMap
      fun s p hp => by
    obtain ⟨hx, hy, hj⟩ := hb₃ p hp
    have := abs_le.1 (hshift p _
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩)
    rw [shearMap_eq]
    refine mem_planarRegion_of_box hg ⟨by linarith [hx.1], by linarith [hx.2]⟩ hy fun j => ?_
    refine (hj j).imp_left fun hj => lt_abs.2 ?_
    rcases lt_abs.1 hj with h | h
    exacts [.inl (by simp only; linarith), .inr (by simp only; linarith)]
  refine ⟨L₄, .trans _ _ _ hiso₁ (.trans _ _ _ hiso₃ hiso₄), ?_, ?_⟩
  · rw [hs₄, hs₃, hs₁, image_image, image_image]
    refine image_congr fun z _ => ?_
    rw [tangentMap_levelMap_comp ((S.isEmbeddingFamily_dropMap.contDiff_member 1).comp
        (S.isEmbeddingFamily_lowerMap.contDiff_member 1))
        (S.isEmbeddingFamily_stretchMap.contDiff_member 1),
      tangentMap_levelMap_comp (S.isEmbeddingFamily_shearMap.contDiff_member 1)
        (((S.isEmbeddingFamily_dropMap.contDiff_member 1).comp
          (S.isEmbeddingFamily_lowerMap.contDiff_member 1)).comp
            (S.isEmbeddingFamily_stretchMap.contDiff_member 1))]
    rfl
  · rw [hp₄]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hx, hy, -⟩ := hb₃ p hp
    rw [shearMap_eq]
    have := abs_le.1 (hshift p _
      ⟨Real.smoothTransition.nonneg 1, Real.smoothTransition.le_one 1⟩)
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy.1⟩

/-- A point off the lines ends below the band. -/
lemma total_rest (hδ : 0 < δ) {p : ℝ × ℝ} (hy : p.2 ∈ Icc (-(3 / 2) : ℝ) (3 / 2))
    (hp : ∀ j : Fin g, |p.1 - petalCentre j| ≤ ε → p.2 < -1 - δ₀) :
    (S.total p).2 < -1 - δ := by
  rw [total_snd, dropped, lowered]
  simp only
  have hwm := strictMono_of_deriv_pos S.deriv_low
  by_cases hnear : ∃ j : Fin g, |S.φ p.1 - petalCentre j| < 127 / 100
  · obtain ⟨j, hj⟩ := hnear
    have h := hp j (S.stretched_near j hj)
    have hl := (hwm h).trans_le S.low_delta
    have h0 := (share_low (g := g) (S.φ p.1)).1
    have h3 := mul_nonneg (S.share_end (S.φ p.1)).1.1 (show (0 : ℝ) ≤ 5 / 4 by norm_num)
    have := (lerp_mem h0.1 h0.2 (x := p.2) (y := S.low p.2) (l := -(2 + |S.low p.2| + |p.2|))
      (r := max p.2 (S.low p.2))
      ⟨by linarith [neg_abs_le p.2, abs_nonneg (S.low p.2)], le_max_left _ _⟩
      ⟨by linarith [neg_abs_le (S.low p.2), abs_nonneg p.2], le_max_right _ _⟩).2
    have := max_lt (show p.2 < -1 - δ by linarith [S.delta_le₀]) hl
    linarith
  · push Not at hnear
    rw [(share_low (S.φ p.1)).2.2 fun j => le_trans (by norm_num) (hnear j),
      (S.share_end (S.φ p.1)).2.2 fun j => by linarith [hnear j, S.width_le]]
    linarith [hwm.monotone hy.2, S.low_top, S.delta_le]

end SpreadData

private lemma exists_spreadData (hg : 0 < g) {ε δ₀ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hδ₀ : 0 < δ₀) : ∃ δ, 0 < δ ∧ Nonempty (SpreadData g ε δ₀ δ) := by
  obtain ⟨φ, hφ, hφ', hφI, hφv⟩ := exists_stretch hg hε hε'
  obtain ⟨σ, M, hσ, hM0, hM, hσ1, hσv⟩ := exists_sideSign g
  obtain ⟨w, hw, hw', hwv⟩ := exists_increasing_through 3 ![-(3 / 2), -1, 1, 3 / 2]
    ![-(11 / 10), -1, 0, 1 / 20]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_one])
  have hwm := strictMono_of_deriv_pos hw'
  have e₁ : w (-1) = -1 := by simpa using hwv 1
  set δ : ℝ := min (1 / 50) (min δ₀ (-1 - w (-1 - δ₀)))
  set w₀ : ℝ := min (1 / 40) (1 / (2 * M))
  have h1 : w₀ * M ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 40) (1 / (2 * M))) hM0.le
    rwa [show 1 / (2 * M) * M = 1 / 2 by field_simp] at this
  have hw₀ : 0 < w₀ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, lt_min (by norm_num)
    (lt_min hδ₀ (by linarith [hwm (show -1 - δ₀ < -1 by linarith)])), ⟨{
    φ := φ, low := w, side := σ, width := w₀
    contDiff_φ := hφ, deriv_φ := hφ', φ_mem := hφI
    φ_left := fun j => (hφv j).1, φ_right := fun j => (hφv j).2.2
    contDiff_low := hw, deriv_low := hw'
    low_bottom := by simpa using hwv 0
    low_one := by simpa using hwv 2
    low_top := by simpa using hwv 3
    contDiff_side := hσ, abs_side := hσ1, side_apply := hσv
    width_pos := hw₀, width_le := min_le_left _ _
    deriv_shear := fun t => by nlinarith [(abs_le.1 (hM t)).1]
    eps_pos := hε
    delta_le := min_le_left _ _
    delta_le₀ := (min_le_right _ _).trans (min_le_left _ _)
    low_delta := by
      linarith [(min_le_right (1 / 50) _).trans (min_le_right δ₀ (-1 - w (-1 - δ₀)))] }⟩⟩

/-- **Lines over the holes spread into legs.** -/
theorem exists_legSpread (hg : 0 < g) {a : Fin g → ℕ} {h : (j : Fin g) → Fin (a j) → ℝ}
    (hanti : ∀ j, StrictAnti (h j)) (hh : ∀ j i, h j i ∈ Ioo (1 : ℝ) (3 / 2)) {ε δ₀ : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hδ₀ : 0 < δ₀) :
    ∃ (δ : ℝ) (q : Fin (petalSize a) → ℝ) (F : ℝ × ℝ → ℝ × ℝ), 0 < δ ∧ δ ≤ 1 / 50 ∧
      StrictMono q ∧ (∀ r, q r ∈ Ioo (8 / 5 : ℝ) (3 * g + 27 / 20)) ∧ Continuous F ∧ Injective F ∧
      {p ∈ F '' {p | ∃ j, |p.1 - petalCentre j| ≤ ε ∧ ∃ i, p.2 = h j i} |
          p.2 ∈ Icc (-1 - δ) (-1 + δ)} =
        {p | (∃ r, p.1 = q r) ∧ p.2 ∈ Icc (-1 - δ) (-1 + δ)} ∧
      (∀ p : ℝ × ℝ, |p.2| ≤ 3 / 2 →
        (∀ j : Fin g, |p.1 - petalCentre j| ≤ ε → p.2 < -1 - δ₀) → (F p).2 < -1 - δ) ∧
      (∀ j i (s : Bool), ∀ b ∈ Icc (-1 - δ) (-1 + δ), ∃ x, |x - petalCentre j| ≤ ε ∧
        F (x, h j i) = (q (petalPlace a j s (if s then i.rev else i)), b) ∧
        ∀ x' ∈ uIcc x (if s then petalCentre j + ε else petalCentre j - ε),
          (F (x', h j i)).2 ≤ b) ∧
      ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
        (∀ x ∈ (inSpace L).image,
          x 0 ∈ Icc (17 / 10 : ℝ) (3 * g + 13 / 10) ∧ |x 1| ≤ 3 / 2) →
        (∀ j, {z ∈ (inSpace L).support | |z.proj 0 - petalCentre j| ≤ ε ∧ 0 ≤ z.proj 1} =
          framed (𝓡 3) (slabMap id) ''
            planarLift {p | |p.1 - petalCentre j| ≤ ε ∧ ∃ i, p.2 = h j i}) →
        (∀ x ∈ (inSpace L).image, ∀ j : Fin g, |x 0 - petalCentre j| ≤ ε → x 1 ≤ 0 →
          x 1 < -1 - δ₀) →
        ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
          (∀ x ∈ (inSpace L').image,
            x 0 ∈ Icc (79 / 50 : ℝ) (3 * g + 137 / 100) ∧ -(47 / 20) ≤ x 1) ∧
          planePoints L' = F '' planePoints L ∧
          (∀ P, (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift P →
            (inSpace L').support = framed (𝓡 3) (slabMap id) '' planarLift (F '' P)) ∧
          {z ∈ (inSpace L').support | -1 - δ ≤ z.proj 1} =
            framed (𝓡 3) (slabMap id) '' planarLift
              {p ∈ F '' {p | ∃ j, |p.1 - petalCentre j| ≤ ε ∧ ∃ i, p.2 = h j i} |
                -1 - δ ≤ p.2} := by
  obtain ⟨δ, hδ, ⟨S⟩⟩ := exists_spreadData hg hε hε' hδ₀
  refine ⟨δ, legAt a (fun j i => S.legDist (h j i)), S.total,
    hδ, S.delta_le, strictMono_legAt (fun j i i' hi => ?_) (fun j i => ?_), fun r => ?_,
    S.contDiff_total.continuous, S.injective_total, ?_,
    fun p hy hp => S.total_rest hδ (abs_le.1 hy) hp, fun j i s b hb => ?_,
    fun L hb hstr hlow => ?_⟩
  · have := mul_lt_mul_of_pos_left (strictMono_of_deriv_pos S.deriv_low (hanti j hi))
      (show 0 < S.width * (4 / 5) by linarith [S.width_pos])
    simp only [SpreadData.legDist]
    linarith
  · exact ⟨by linarith [(S.legDist_mem (hh j i)).1], by linarith [(S.legDist_mem (hh j i)).2]⟩
  · obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
    rw [legAt_place]
    have : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have := S.legDist_mem (hh j i); have := S.legDist_mem (hh j i.rev)
    simp only [mem_Ioo, petalCentre] at *
    split_ifs <;> constructor <;> linarith
  · rw [← S.legs_eq hε hh]
    exact Set.ext fun p => ⟨fun ⟨hp, h₁, h₂⟩ => ⟨⟨hp, h₁⟩, h₂⟩,
      fun ⟨⟨hp, h₁⟩, h₂⟩ => ⟨hp, h₁, h₂⟩⟩
  · have hb' : |b + 1| ≤ δ := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
    obtain ⟨x, hx, hy, hu, hs⟩ := S.exists_total_eq hε j (hh j i) hb' s
    refine ⟨x, hx, Prod.ext ?_ hy, fun x' hx' => S.total_outer j (hh j i) hb' s hx hy hs hx'⟩
    rw [S.total_line_fst j (hh j i) hu (hy ▸ hb'), legAt_place]
    cases s
    · rw [if_neg (by simpa using hs)]; simp
    · rw [if_pos (hs.2 rfl)]; simp
  have hfit : Fits ε δ₀ L := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := id hx
    refine ⟨(hb _ hx).1, abs_le.1 (hb _ hx).2, fun j hj => ?_⟩
    rcases le_or_gt (z.proj 1) 0 with hy | hy
    · exact .inr (hlow _ hx j hj hy)
    · obtain ⟨⟨x', y'⟩, ⟨-, i, e⟩, rfl⟩ :=
        (framed_slabMap_id_image _).subset ((hstr j).subset ⟨hz, hj, hy.le⟩)
      refine .inl ?_
      simp only at e ⊢
      simpa [e] using (hh j i).1
  obtain ⟨L', hiso, hsupp, hbox⟩ := S.exists_total hg hδ₀ hfit
  refine ⟨L', hiso, fun x hx => hbox _ (mem_image_of_mem _ hx), ?_,
    fun P hP => by rw [hsupp, hP, tangentMap_levelMap_image S.contDiff_total], ?_⟩
  · rw [planePoints, planePoints, FramedLink.image, hsupp, image_image, image_image]
    rw [FramedLink.image, image_image, image_image]
    exact image_congr fun z _ => by simp [tangentMap]
  have hflat : ∀ p : ℝ × ℝ, tangentMap (𝓡 3) (𝓡 3) (levelMap S.total)
      (⟨!₂[p.1, p.2, 1 / 2], !₂[0, 0, 2]⟩ : TangentBundle (𝓡 3) Space) =
        ⟨!₂[(S.total p).1, (S.total p).2, 1 / 2], !₂[0, 0, 2]⟩ := fun p => by
    have := (tangentMap_levelMap_image S.contDiff_total {p}).subset
      (mem_image_of_mem _ ((framed_slabMap_id_image {p}).superset ⟨p, rfl, rfl⟩))
    rwa [image_singleton, framed_slabMap_id_image, image_singleton, mem_singleton_iff] at this
  rw [hsupp, framed_slabMap_id_image]
  ext v
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hv⟩
    have hv' : -1 - δ ≤ (S.total (z.proj 0, z.proj 1)).2 := hv
    have hx : z.proj ∈ (inSpace L).image := mem_image_of_mem TotalSpace.proj hz
    by_cases hno : ∀ j : Fin g, |z.proj 0 - petalCentre j| ≤ ε → z.proj 1 < 0
    · linarith [S.total_rest hδ (p := (z.proj 0, z.proj 1)) (abs_le.1 (hb _ hx).2)
        fun j hj => hlow _ hx j hj (hno j hj).le]
    push Not at hno
    obtain ⟨j, hj, hj0⟩ := hno
    obtain ⟨p, hp, rfl⟩ := (framed_slabMap_id_image _).subset ((hstr j).subset ⟨hz, hj, hj0⟩)
    refine ⟨S.total p, ⟨mem_image_of_mem _ ⟨j, hp⟩, ?_⟩, (hflat p).symm⟩
    simpa using hv'
  · rintro ⟨_, ⟨⟨p, ⟨j, hp⟩, rfl⟩, hlo⟩, rfl⟩
    exact ⟨⟨_, ((hstr j).superset ((framed_slabMap_id_image _).superset ⟨p, hp, rfl⟩)).1,
      hflat p⟩, by simpa using hlo⟩

end Canon.BHMVPlanar

end
