import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.WindowTangle
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes.Boxes
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalNet
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Separation

/-!
# Flat petals as links of the handlebody and outside it

In the middle level of the standard handlebody of genus `g` a net of petals round the holes lies
in the handlebody; such a net turned upside down far above the holes, with meridians of the boxes
over the holes, lies outside it.

## Main results

* `Canon.BHMVPlanar.exists_link_petalNet`
* `Canon.BHMVPlanar.exists_link_outerNet`
-/

noncomputable section

open Set Function Real Bundle
open Canon.PlanarMatching (petalSize petalPlace petalNest rowMap)
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift capCurve meridianAt)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- The level of the mirror above the holes of a handlebody of genus `g`. -/
def netHeight (g : ℕ) : ℝ := 3 * g + 4

lemma four_le_netHeight (g : ℕ) : 4 ≤ netHeight g := le_add_of_nonneg_left (by positivity)

lemma det_pos_of_levels {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t)
    (p : ℝ × ℝ) :
    0 < (fderiv ℝ (fun p : ℝ × ℝ => (p.1, f p.2)) p (1, 0)).1 *
        (fderiv ℝ (fun p : ℝ × ℝ => (p.1, f p.2)) p (0, 1)).2 -
      (fderiv ℝ (fun p : ℝ × ℝ => (p.1, f p.2)) p (0, 1)).1 *
        (fderiv ℝ (fun p : ℝ × ℝ => (p.1, f p.2)) p (1, 0)).2 := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
    (((hf.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  rw [(show HasFDerivAt (fun p : ℝ × ℝ => (p.1, f p.2)) _ p from h).fderiv]
  simpa using hf' p.2

lemma isPositiveEmbedding_slabMap_profileMap (n : ℕ) :
    IsPositiveEmbedding (standardOrientation 3) (slabMap (profileMap n)) :=
  isPositiveEmbedding_slabMap (contDiff_profileMap n) (injective_profileMap n)
    (det_pos_of_levels (petalProfile_spec n).1 (petalProfile_spec n).2.1)

lemma isPositiveEmbedding_slabMap_outerMap (Y : ℝ) (n : ℕ) :
    IsPositiveEmbedding (standardOrientation 3) (slabMap (outerMap Y n)) := by
  obtain ⟨hψ, hψ', -⟩ := petalProfile_spec n
  refine isPositiveEmbedding_slabMap (contDiff_outerMap Y n) (injective_outerMap Y n)
    (det_pos_of_levels (f := fun l => Y - petalProfile n (-l))
      (contDiff_const.sub (hψ.comp contDiff_neg)) fun t => ?_)
  have h : HasDerivAt (fun l => Y - petalProfile n (-l)) (deriv (petalProfile n) (-t)) t := by
    have := ((hψ.differentiable (by simp) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).const_sub Y
    simpa using this
  exact h.deriv ▸ hψ' _

lemma isPositiveEmbedding_slabMap_id :
    IsPositiveEmbedding (standardOrientation 3) (slabMap (id : ℝ × ℝ → ℝ × ℝ)) :=
  isPositiveEmbedding_slabMap contDiff_id injective_id fun p => by simp [fderiv_id]

lemma planarLift_union (S T : Set (ℝ × ℝ)) :
    planarLift (S ∪ T) = planarLift S ∪ planarLift T := by
  ext q
  exact ⟨fun ⟨h, h'⟩ => h.imp (⟨·, h'⟩) (⟨·, h'⟩),
    fun h => h.elim (fun h => ⟨.inl h.1, h.2⟩) fun h => ⟨.inr h.1, h.2⟩⟩

lemma planarLift_iUnion {ι : Type*} (S : ι → Set (ℝ × ℝ)) :
    planarLift (⋃ i, S i) = ⋃ i, planarLift (S i) := by
  ext q
  simp only [planarLift, mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨⟨i, h⟩, h'⟩ => ⟨i, h, h'⟩, fun ⟨i, h, h'⟩ => ⟨⟨i, h⟩, h'⟩⟩

/-- The flat points over a plane set lie at one half height over it. -/
lemma proj_image_framed_planarLift (S : Set (ℝ × ℝ)) :
    TotalSpace.proj '' (framed (𝓡 3) (slabMap id) '' planarLift S) =
      (fun p : ℝ × ℝ => (!₂[p.1, p.2, 1 / 2] : Space)) '' S := by
  ext z
  simp only [image_image, mem_image, Skein.Encircling.mem_planarLift]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, by ext i; fin_cases i <;> simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by ext i; fin_cases i <;> simp⟩

/-- A leg lies to the right of the origin, before the edge and off every hole. -/
lemma petalRow_clear (a : Fin g → ℕ) (r : Fin (petalSize a)) :
    0 < petalRow a r ∧ petalRow a r < 3 * g + 6 / 5 ∧
      ∀ k : Fin g, 21 / 20 < |petalRow a r - petalCentre k| := by
  obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
  rw [petalRow_place]
  have hj : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
  have hc : (3 : ℝ) ≤ petalCentre j ∧ petalCentre j ≤ 3 * g := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    simp only [petalCentre]
    constructor <;> linarith
  obtain ⟨⟨l₁, l₂⟩, r₁, r₂⟩ := legX_mem a j i
  have hx : |legX a j s i - petalCentre j| < 6 / 5 ∧ 21 / 20 < |legX a j s i - petalCentre j| := by
    cases s
    · exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_abs.2 (.inr (by linarith))⟩
    · exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_abs.2 (.inl (by linarith))⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hx.1
  refine ⟨by linarith, by linarith, fun k => ?_⟩
  rcases lt_trichotomy j k with e | rfl | e
  · exact lt_abs.2 (.inr (by linarith [petalCentre_add_three_le e]))
  · exact hx.2
  · exact lt_abs.2 (.inl (by linarith [petalCentre_add_three_le e]))

/-- A point of a net lies near the first axis, to the right of the origin, and clear of the
holes. -/
lemma mem_petalNet_bounds {a : Fin g → ℕ} {D : PlanarMatching 0 (petalSize a)} {p : ℝ × ℝ}
    (hp : p ∈ petalNet a D) :
    0 < p.1 ∧ p.1 < 3 * g + 6 / 5 ∧ |p.2| ≤ 3 / 2 ∧
      ∀ k : Fin g, 1 < (p.1 - petalCentre k) ^ 2 + p.2 ^ 2 := by
  obtain ⟨-, -, h0, -, -, h7, h7', hN, hN'⟩ := petalProfile_spec (petalSize a)
  have hm := strictMono_petalProfile (petalSize a)
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨ν, f, i, t, ht, hν, hne, rfl⟩ : ∃ (ν : ℝ) (f : Fin (petalSize a) → Fin (petalSize a))
      (i : Fin (petalSize a)) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ (ν = -1 ∨ ν = 1) ∧ i ≠ f i ∧
        capCurve (petalRow a) ν i (f i) t = x := by
    rcases hx with hx | hx <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx <;>
      rw [sub_zero] at ht
    exacts [⟨-1, _, i, t, ht, .inl rfl, (PlanarMatching.rowMap_ne D i).symm, rfl⟩,
      ⟨1, _, i, t, ht, .inr rfl, (PlanarMatching.rowMap_ne _ i).symm, rfl⟩]
  have hν' : |ν| = 1 := by rcases hν with rfl | rfl <;> simp
  -- the point, its height, and whether it is over an end
  obtain ⟨X, H, hX, hH, hend, e⟩ : ∃ X H, X ∈ uIcc (petalRow a i) (petalRow a (f i)) ∧
      H ∈ Icc (0 : ℝ) (5 * petalSize a + 9) ∧
      (X = petalRow a i ∨ X = petalRow a (f i) ∨ 7 ≤ H) ∧
      capCurve (petalRow a) ν i (f i) t = (X, ν * H) := by
    have hn0 : (0 : ℝ) ≤ petalSize a := Nat.cast_nonneg _
    by_cases h₁ : t < 1 / 6
    · exact ⟨_, 6 * t, left_mem_uIcc, ⟨by linarith [ht.1], by linarith⟩, .inl rfl,
        (Skein.Encircling.capCurve_cut _ ν i _ (by linarith)).1⟩
    by_cases h₂ : 5 / 6 < t
    · have h := (Skein.Encircling.capCurve_cut (petalRow a) ν i (f i)
        (show 1 - t ≤ 1 / 3 by linarith)).2
      rw [sub_sub_cancel] at h
      exact ⟨_, 6 * (1 - t), right_mem_uIcc, ⟨by linarith [ht.2], by linarith⟩, .inr (.inl rfl), h⟩
    · obtain ⟨c₁, ⟨c₂, c₃⟩, c₄, -⟩ := capCurve_cases (petalRow a) hne
        (t := t) ⟨by linarith, by linarith⟩
      refine ⟨_, _, c₁, ⟨by linarith, by linarith⟩, c₄, ?_⟩
      simp [capCurve]
  rw [e]
  simp only [profileMap]
  have hb : |petalProfile (petalSize a) (ν * H)| ≤ 3 / 2 ∧
      (7 ≤ H → 21 / 20 ≤ |petalProfile (petalSize a) (ν * H)|) := by
    rcases hν with rfl | rfl
    · rw [neg_one_mul]
      refine ⟨abs_le.2 ⟨hN' ▸ hm.monotone (neg_le_neg hH.2), ?_⟩, fun h => le_abs.2 (.inr ?_)⟩
      · linarith [hm.monotone (show -H ≤ 0 by linarith [hH.1])]
      · linarith [hm.monotone (neg_le_neg h)]
    · rw [one_mul]
      refine ⟨abs_le.2 ⟨?_, hN ▸ hm.monotone hH.2⟩, fun h => le_abs.2 (.inl (h7 ▸ hm.monotone h))⟩
      linarith [hm.monotone hH.1]
  obtain ⟨i₁, i₂, -⟩ := petalRow_clear a i
  obtain ⟨j₁, j₂, -⟩ := petalRow_clear a (f i)
  obtain ⟨hX₁, hX₂⟩ := hX
  refine ⟨(lt_min i₁ j₁).trans_le hX₁, hX₂.trans_lt (max_lt i₂ j₂), hb.1, fun k => ?_⟩
  have hsq : ∀ u : ℝ, 21 / 20 ≤ |u| → 1 < u ^ 2 := fun u hu =>
    (one_lt_sq_iff_one_lt_abs u).2 (by linarith)
  rcases hend with rfl | rfl | h
  · nlinarith [hsq _ ((petalRow_clear a i).2.2 k).le]
  · nlinarith [hsq _ ((petalRow_clear a (f i)).2.2 k).le]
  · nlinarith [hsq _ (hb.2 h)]

/-- A point of the middle level of the plane in the standard handlebody. -/
lemma mem_handlebody_iff {x y z : ℝ} :
    (!₂[x, y, z] : Space) ∈ standardHandlebodyUnion [g] ↔ x ^ 2 + y ^ 2 < (3 * g + 2) ^ 2 ∧
      (∀ k : Fin g, 1 < (x - petalCentre k) ^ 2 + y ^ 2) ∧ z ∈ Ioo (0 : ℝ) 1 := by
  have e : planeCoord (!₂[x, y, z] : Space) = ⟨x, y⟩ := by simp [planeCoord_apply]
  rw [mem_standardHandlebodyUnion_singleton, e]
  simp only [Complex.norm_def]
  have h : ∀ i : ℕ, Complex.normSq ((⟨x, y⟩ : ℂ) - Canon.holeCentre i) =
      (x - 3 * ((i : ℝ) + 1)) ^ 2 + y ^ 2 := fun i => by
    simp [Complex.normSq_apply, Canon.holeCentre]
    ring
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [Real.sqrt_lt' (by positivity)]
    simp [Complex.normSq_apply, sq]
  · refine ⟨fun H k => ?_, fun H i hi => ?_⟩
    · have := H k k.isLt
      rwa [Real.lt_sqrt zero_le_one, one_pow, h] at this
    · rw [Real.lt_sqrt zero_le_one, one_pow, h]
      exact H ⟨i, hi⟩

/-- Points high above the holes are outside the handlebody. -/
lemma not_mem_handlebody_of_lt {x y z : ℝ} (h : (3 : ℝ) * g + 2 < y) :
    (!₂[x, y, z] : Space) ∉ standardHandlebodyUnion [g] := fun hm => by
  have := (mem_handlebody_iff.1 hm).1
  nlinarith [sq_nonneg x, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

/-- The meridians of a box lie outside the handlebody. -/
lemma meridian_not_mem_handlebody {j : Fin g} {m n : ℕ}
    (B : PetalBox (netHeight g) (petalCentre j) m n) {τ : ℝ} {q : Space × Space}
    (hq : q ∈ meridianAt τ) : slabMap B.chart q.1 ∉ standardHandlebodyUnion [g] := fun hm => by
  obtain ⟨hr, -, -⟩ := Skein.Encircling.axisRadiusSq_of_mem_meridianAt hq
  simp only [Skein.Encircling.axisRadiusSq] at hr
  have e : slabMap B.chart q.1 = (!₂[(B.chart (q.1 0, q.1 1)).1, (B.chart (q.1 0, q.1 1)).2,
      1 / 2 + 2 * q.1 2] : Space) := rfl
  rw [e] at hm
  obtain ⟨hR, hh, hz₁, hz₂⟩ := mem_handlebody_iff.1 hm
  have h0 : 1 / 2 ≤ |q.1 0| ∧ |q.1 0| ≤ 1 := by
    constructor <;> nlinarith [sq_abs (q.1 0), abs_nonneg (q.1 0)]
  rcases B.clear_of_body (q.1 0, q.1 1) h0.1 h0.2 with h | h
  · exact absurd (hh j) (not_lt.2 h.le)
  · refine not_mem_handlebody_of_lt ?_ hm
    simp only [netHeight] at h
    linarith

/-- A net of petals is a link of the handlebody. -/
theorem exists_link_petalNet (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a)) :
    ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift (petalNet a D) := by
  obtain ⟨K, hK⟩ := Skein.Encircling.exists_link_capSet
    (isPositiveEmbedding_slabMap_profileMap (petalSize a)) (strictMono_petalRow a) D (petalNest a)
  rw [framed_image_planarLift (contDiff_profileMap _), ← petalNet] at hK
  obtain ⟨L, hL⟩ := exists_inSpace_eq (genera := [g]) (K := K) (by
    rw [FramedLink.image, hK, proj_image_framed_planarLift]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_petalNet_bounds hp
    refine mem_handlebody_iff.2 ⟨?_, h₄, by norm_num, by norm_num⟩
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g), sq_abs p.2, abs_nonneg p.2])
  exact ⟨L, hL ▸ hK⟩

variable {a b : Fin g → ℕ} {Y : ℝ} (B : ∀ j, PetalBox Y (petalCentre j) (a j) (b j))

/-- A point of a closed box on the bottoms or outside pieces of a pair of nets is an end of its
row. -/
lemma eq_end_of_chart_mem (hY : 4 ≤ Y) {U : Set (ℝ × ℝ)} (hU : ∀ q ∈ U, q.2 ≤ -(4 / 5))
    (E : PlanarMatching 0 (petalSize b)) {j : Fin g} {p : ℝ × ℝ} (hp : |p.1| ≤ 1)
    (hp' : p.2 ∈ Icc (-1) 1) (h : (B j).chart p ∈ U ∪ mirror Y '' petalBottom b E ∪
      ⋃ k, ⋃ s, ⋃ w, sidePiece B k s w) :
    ∃ s w, p = boxEnd B j s w := by
  obtain ⟨hb, hb'⟩ := chart_bounds (B := B) (j := j) hp
  rcases h with (h | ⟨q, hq, hq'⟩) | h
  · linarith [hU _ h, hb'.1]
  · have := ((isPlanarTangle_petalBottom b E).level_mem hq).2
    rw [← hq'] at hb'
    simp only [mirror, mem_Ioo] at hb'
    linarith
  · simp only [mem_iUnion] at h
    obtain ⟨k, s, w, h⟩ := h
    obtain rfl : j = k := eq_of_abs_sub_petalCentre_lt hb (sidePiece_bounds hY h).1
    exact ⟨s, w, eq_boxEnd_of_chart_mem hY hp hp' h⟩

/-- A net of petals upside down above the holes, with meridians of boxes over them, is a link
outside the handlebody. -/
theorem exists_link_outerNet (B : ∀ j, PetalBox (netHeight g) (petalCentre j) (b j) (b j))
    (E : PlanarMatching 0 (petalSize b)) (τ : Fin g → Finset ℝ)
    (hτ : ∀ j, ∀ t ∈ τ j, |t| < 3 / 4) :
    ∃ K : FramedLink (𝓡 3) Space,
      Disjoint K.image (standardHandlebodyUnion [g] : Set Space) ∧
      K.support = framed (𝓡 3) (slabMap id) '' planarLift (mirror (netHeight g) '' petalNet b E) ∪
        ⋃ j, ⋃ t ∈ τ j, framed (𝓡 3) (slabMap (B j).chart) '' meridianAt t := by
  classical
  have hY := four_le_netHeight g
  have hφ : ∀ j, IsPositiveEmbedding (standardOrientation 3) (slabMap (B j).chart) := fun j =>
    isPositiveEmbedding_slabMap (B j).contDiff (B j).injective (B j).det_pos
  set base := framed (𝓡 3) (slabMap id) '' planarLift (mirror (netHeight g) '' petalNet b E)
    with hbase
  obtain ⟨K₀, hK₀⟩ := Skein.Encircling.exists_link_capSet
    (isPositiveEmbedding_slabMap_outerMap (netHeight g) (petalSize b)) (strictMono_petalRow b)
    (petalNest b) E
  rw [framed_image_planarLift (contDiff_outerMap _ _), image_union, image_outerMap_capSet,
    image_outerMap_capSet, neg_neg, union_comm, ← image_union, ← image_union, ← petalNet,
    ← hbase] at hK₀
  -- a meridian meets neither the net nor another meridian
  have hsep : ∀ j t, |t| < 3 / 4 → ∀ q ∈ meridianAt t,
      slabMap (B j).chart q.1 ∉ TotalSpace.proj '' base ∧
      ∀ k u, |u| < 3 / 4 → ∀ q' ∈ meridianAt u,
        slabMap (B j).chart q.1 = slabMap (B k).chart q'.1 →
          (⟨j, t⟩ : Σ _ : Fin g, ℝ) = ⟨k, u⟩ := by
    intro j t ht q hq
    obtain ⟨hr, hl, -⟩ := Skein.Encircling.axisRadiusSq_of_mem_meridianAt hq
    simp only [Skein.Encircling.axisRadiusSq] at hr
    have h0 : |q.1 0| ≤ 1 := by nlinarith [sq_abs (q.1 0), abs_nonneg (q.1 0)]
    refine ⟨?_, fun k u hu q' hq' e => ?_⟩
    · rw [hbase, proj_image_framed_planarLift]
      rintro ⟨p, hp, e⟩
      have e0 : p.1 = ((B j).chart (q.1 0, q.1 1)).1 := by
        simpa using congrArg (fun v : Space => v 0) e
      have e1 : p.2 = ((B j).chart (q.1 0, q.1 1)).2 := by
        simpa using congrArg (fun v : Space => v 1) e
      have e2 : q.1 2 = 0 := by
        have := congrArg (fun v : Space => v 2) e
        simp at this
        linarith
      rw [Prod.ext e0 e1] at hp
      have hmem := subset_union_right (s := petalNet b (petalNest b)) hp
      rw [petalNet_eq b (petalNest b), petalNet_union_eq B, petalMiddle] at hmem
      have hnest : ∀ q ∈ petalBottom b (petalNest b), q.2 ≤ -(4 / 5) := fun q hq =>
        ((isPlanarTangle_petalBottom b _).level_mem hq).2
      have hin : (q.1 0, q.1 1).2 ∈ Icc (-1 : ℝ) 1 := by
        rw [show (q.1 0, q.1 1).2 = t from hl]
        obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
        constructor <;> linarith
      have hnot : ∀ s w, (q.1 0, q.1 1) ≠ boxEnd B j s w := fun s w e => by
        have : t = (boxEnd B j s w).2 := hl.symm.trans (congrArg Prod.snd e)
        cases s <;> simp [boxEnd] at this <;> rw [this] at ht <;> norm_num at ht
      rcases hmem with hmem | hmem
      · obtain ⟨s, w, e⟩ := eq_end_of_chart_mem B hY hnest E h0 hin (.inl hmem)
        exact hnot s w e
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
        rcases hk with hk | ⟨p', ⟨⟨r, hr'⟩, hp'⟩, e'⟩
        · obtain ⟨s, w, e⟩ := eq_end_of_chart_mem B hY hnest E h0 hin
            (.inr (mem_iUnion.2 ⟨k, hk⟩))
          exact hnot s w e
        · have hp1 : |p'.1| ≤ 1 := by rw [hr']; linarith [(B k).abs_row_lt r]
          obtain rfl : j = k := eq_of_abs_sub_petalCentre_lt (chart_bounds (B := B) h0).1
            (e' ▸ (chart_bounds (B := B) hp1).1)
          obtain rfl := (B j).injective e'
          nlinarith [abs_lt.1 ((B j).abs_row_lt r), show q.1 0 = (B j).row r from hr']
    · obtain ⟨hr', hl', -⟩ := Skein.Encircling.axisRadiusSq_of_mem_meridianAt hq'
      simp only [Skein.Encircling.axisRadiusSq] at hr'
      have h0' : |q'.1 0| ≤ 1 := by nlinarith [sq_abs (q'.1 0), abs_nonneg (q'.1 0)]
      have h0'' := (chart_bounds (B := B) (j := k) (p := (q'.1 0, q'.1 1)) h0').1
      have ex : ((B j).chart (q.1 0, q.1 1)).1 = ((B k).chart (q'.1 0, q'.1 1)).1 := by
        simpa using congrArg (fun v : Space => v 0) e
      rw [← ex] at h0''
      obtain rfl : j = k :=
        eq_of_abs_sub_petalCentre_lt (chart_bounds (B := B) (p := (q.1 0, q.1 1)) h0).1 h0''
      rw [← hl, ← hl', (hφ j).1.injective e]
  have key : ∀ S : Finset (Σ _ : Fin g, ℝ), (∀ z ∈ S, |z.2| < 3 / 4) →
      ∃ K : FramedLink (𝓡 3) Space, K.support =
        base ∪ ⋃ z ∈ S, framed (𝓡 3) (slabMap (B z.1).chart) '' meridianAt z.2 := by
    intro S
    induction S using Finset.induction with
    | empty => exact fun _ => ⟨K₀, by simpa using hK₀⟩
    | insert z S hz ih =>
      intro hS
      obtain ⟨K, hK⟩ := ih fun z' h => hS z' (Finset.mem_insert_of_mem h)
      obtain ⟨M, hM⟩ := Skein.Encircling.exists_link_meridianAt (hφ z.1) z.2
      have hd : Disjoint K.image M.image := by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', e⟩
        rw [hM] at hv'
        obtain ⟨q, hq, rfl⟩ := hv'
        obtain ⟨hsep₁, hsep₂⟩ := hsep z.1 z.2 (hS z (Finset.mem_insert_self z S)) q hq
        rw [hK] at hv
        rcases hv with hv | hv
        · exact hsep₁ ⟨v, hv, e.symm⟩
        · obtain ⟨z', hz', q', hq', rfl⟩ := mem_iUnion₂.1 hv
          obtain rfl : z = z' :=
            hsep₂ z'.1 z'.2 (hS z' (Finset.mem_insert_of_mem hz')) q' hq' e
          exact hz hz'
      refine ⟨K.union M hd, ?_⟩
      rw [FramedLink.support_union, hK, hM, Finset.set_biUnion_insert]
      ac_rfl
  obtain ⟨K, hK⟩ := key (Finset.univ.sigma τ) fun z hz => hτ z.1 z.2 (Finset.mem_sigma.1 hz).2
  have hU : (⋃ z ∈ Finset.univ.sigma τ, framed (𝓡 3) (slabMap (B z.1).chart) '' meridianAt z.2) =
      ⋃ j, ⋃ t ∈ τ j, framed (𝓡 3) (slabMap (B j).chart) '' meridianAt t := by
    ext v
    simp only [mem_iUnion, Finset.mem_sigma, Finset.mem_univ, true_and, Sigma.exists]
  rw [hU] at hK
  refine ⟨K, ?_, hK⟩
  rw [FramedLink.image, hK, image_union, disjoint_union_left, hbase, proj_image_framed_planarLift,
    image_image]
  refine ⟨Set.disjoint_left.2 ?_, Set.disjoint_left.2 ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine not_mem_handlebody_of_lt ?_
    simp only [mirror, netHeight]
    linarith [abs_le.1 (mem_petalNet_bounds hp).2.2.1]
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, t, -, q, hq, rfl⟩ : ∃ j t, t ∈ τ j ∧ ∃ q ∈ meridianAt t,
        framed (𝓡 3) (slabMap (B j).chart) q = v := by
      simpa [mem_iUnion] using hv
    exact meridian_not_mem_handlebody (B j) hq

end Canon.BHMVPlanar

end
