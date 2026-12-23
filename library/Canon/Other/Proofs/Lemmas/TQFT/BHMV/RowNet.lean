import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CapLift
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegSpread

/-!
# Nets over rows of legs clear of the holes

Two matchings of a row of positions beside the holes, one below and one above, make a flat link of
the standard handlebody as the nets of petals do. A motion of the plane presses its caps outside
the band of the holes, and may shift the legs beside their holes; then it is banded.

## Main definitions

* `Canon.BHMVPlanar.IsClearAt`: a position beside the holes.
* `Canon.BHMVPlanar.rowNet`: the net of two matchings of a row.
* `Canon.BHMVPlanar.capsBelow`: the caps of a matching below the row, in changed levels.

## Main results

* `Canon.BHMVPlanar.exists_link_rowNet`
* `Canon.BHMVPlanar.exists_squashed`
* `Canon.BHMVPlanar.exists_banded`
-/

noncomputable section

open Set Function Real
open Canon.PlanarMatching (petalSize petalNest rowMap)
open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift capCurve capSet capDepth capTurn)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ}

/-- A position in the handlebody clear of every hole. -/
def IsClearAt (g : ℕ) (t : ℝ) : Prop :=
  0 < t ∧ t < 3 * g + 6 / 5 ∧ ∀ k : Fin g, 21 / 20 < |t - petalCentre k|

/-- A flat point over a clear position, or off the levels of the holes, lies in the region. -/
lemma mem_planarRegion_of_clear {p : ℝ × ℝ} (hx : 0 < p.1 ∧ p.1 < 3 * g + 6 / 5)
    (hy : |p.2| ≤ 3 / 2) (h : IsClearAt g p.1 ∨ 1 < |p.2|) : p ∈ planarRegion g := by
  refine mem_planarRegion.2 ⟨?_, fun j => ?_⟩
  · nlinarith [sq_abs p.2, abs_nonneg p.2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  · show 1 < (p.1 - petalCentre j) ^ 2 + p.2 ^ 2
    rcases h with h | h
    · nlinarith [(one_lt_sq_iff_one_lt_abs _).2 (lt_trans (by norm_num : (1 : ℝ) < 21 / 20)
        (h.2.2 j)), sq_nonneg p.2]
    · nlinarith [(one_lt_sq_iff_one_lt_abs _).2 h, sq_nonneg (p.1 - petalCentre j)]

/-- The net of two matchings of a row, below and above it. -/
def rowNet (x : Fin n → ℝ) (D E : PlanarMatching 0 n) : Set (ℝ × ℝ) :=
  profileMap n '' (capSet x (-1) 0 (rowMap D) ∪ capSet x 1 0 (rowMap E))

/-- The caps of a matching below a row, in changed levels. -/
def capsBelow (h : ℝ → ℝ) (x : Fin n → ℝ) (D : PlanarMatching 0 n) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1, h p.2)) '' capSet x (-1) (1 / 6) (rowMap D)

/-- A point of a cap lies over one of its ends, or high over the positions between them. -/
lemma capCurve_depth_cases (x : Fin n → ℝ) {i k : Fin n} {t : ℝ}
    (ht : t ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    ∃ X H, capCurve x (-1) i k t = (X, -H) ∧ X ∈ uIcc (x i) (x k) ∧
      H ∈ Icc (1 : ℝ) (5 * n + 4) ∧ H ≤ capDepth i k + 10 / 3 ∧
      (X = x i ∨ X = x k ∨ capDepth i k + 8 / 3 ≤ H) := by
  obtain ⟨⟨s0, s1⟩, e0, e1, -⟩ := Skein.Encircling.capTurn_spec t
  obtain ⟨⟨h1, h2⟩, -⟩ := Skein.Encircling.capHeight_bounds (u := 1 / 6) le_rfl i k
    (by constructor <;> linarith [ht.1, ht.2] : t ∈ Icc (1 / 6 : ℝ) (1 - 1 / 6))
  have hd : (0 : ℝ) ≤ capDepth i k := by rw [capDepth]; positivity
  refine ⟨x i + (x k - x i) * capTurn t, Skein.Encircling.capHeight (capDepth i k) t,
    by simp [capCurve], ?_, ⟨by linarith, h2.le⟩, Skein.Encircling.capHeight_le hd t, ?_⟩
  · rcases le_total (x i) (x k) with h | h
    · rw [uIcc_of_le h]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [uIcc_of_ge h]
      exact ⟨by nlinarith, by nlinarith⟩
  · by_cases h4 : t ≤ 4 / 9
    · exact .inl (by rw [e0 h4]; ring)
    by_cases h5 : 5 / 9 ≤ t
    · exact .inr (.inl (by rw [e1 h5]; ring))
    · exact .inr (.inr (Skein.Encircling.capHeight_mem_band _ (not_le.1 h4).le (not_le.1 h5).le).1)

lemma five_le_capDepth {i k : Fin n} (h : i ≠ k) : 5 ≤ capDepth i k := by
  rw [capDepth]
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - k| := by
    rcases lt_or_gt_of_ne h with h | h
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show (i : ℕ) + 1 ≤ k from h)
      exact le_abs.2 (.inr (by linarith))
    · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast (show (k : ℕ) + 1 ≤ i from h)
      exact le_abs.2 (.inl (by linarith))
  linarith

/-- A point of the caps below lies over an end of its cap, or deep between two ends. -/
lemma mem_capsBelow {h : ℝ → ℝ} {x : Fin n → ℝ} {D : PlanarMatching 0 n} {q : ℝ × ℝ}
    (hq : q ∈ capsBelow h x D) :
    ∃ i H, q.2 = h (-H) ∧ H ∈ Icc (1 : ℝ) (5 * n + 4) ∧ q.1 ∈ uIcc (x i) (x (rowMap D i)) ∧
      H ≤ capDepth i (rowMap D i) + 10 / 3 ∧
      (q.1 = x i ∨ q.1 = x (rowMap D i) ∨ capDepth i (rowMap D i) + 8 / 3 ≤ H) := by
  obtain ⟨_, hp, rfl⟩ := hq
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨X, H, e, hX, hH, hle, hc⟩ := capCurve_depth_cases x (i := i) (k := rowMap D i)
    (t := t) ⟨ht.1, by linarith [ht.2]⟩
  rw [e]
  exact ⟨i, H, rfl, hH, hX, hle, hc⟩

/-- The caps below are a tangle to the row. -/
theorem isPlanarTangle_capsBelow {h : ℝ → ℝ} (hc : Continuous h) (hm : StrictMono h)
    {x : Fin n → ℝ} (hx : StrictMono x) (D : PlanarMatching 0 n) :
    IsPlanarTangle Fin.elim0 x (h (-(5 * n + 4))) (h (-1)) (capsBelow h x D) D 0 := by
  have H := Skein.Encircling.isPlanarTangle_capSet_below hx D (u := 1 / 6) le_rfl
  rw [show -((6 : ℝ) * (1 / 6)) = -1 by norm_num] at H
  refine H.image (continuous_fst.prodMk (hc.comp continuous_snd)) (fun p q e =>
    Prod.ext (congrArg Prod.fst e :) (hm.injective (congrArg Prod.snd e :))) (fun i => i.elim0)
    (fun r => rfl) fun p hp => ?_
  exact ⟨⟨hm.monotone hp.1, hm.monotone hp.2⟩, fun e => hm.injective e, fun e => hm.injective e⟩

/-- The plane reflected in the first axis. -/
def axisMirror (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

lemma axisMirror_axisMirror (p : ℝ × ℝ) : axisMirror (axisMirror p) = p :=
  Prod.ext rfl (neg_neg p.2)

/-- The mirror image of a tangle is one of the reflected matching. -/
theorem IsPlanarTangle.axisMirror {m k : ℕ} {x : Fin m → ℝ} {y : Fin k → ℝ} {a b : ℝ}
    {T : Set (ℝ × ℝ)} {D : PlanarMatching m k} {c : ℕ} (h : IsPlanarTangle x y a b T D c) :
    IsPlanarTangle y x (-b) (-a) (BHMVPlanar.axisMirror '' T) D.reflect c := by
  have e : BHMVPlanar.axisMirror '' T = (fun p : ℝ × ℝ => (p.1, p.2 - (a + b))) ''
      ((fun p : ℝ × ℝ => (p.1, a + b - p.2)) '' T) := by
    rw [image_image]
    exact image_congr fun p _ => Prod.ext rfl (by simp [BHMVPlanar.axisMirror])
  rw [e]
  refine h.flip.image (by fun_prop) (fun p q e => ?_) (fun i => Prod.ext rfl (by simp))
    (fun i => Prod.ext rfl (by simp)) fun p hp => ?_
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 (sub_left_injective e2)
  · exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, fun e => by linarith, fun e => by linarith⟩

lemma exists_squashLevel :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧ τ (-(3 / 2)) = -(3 / 2) ∧
      τ (-(4 / 5)) = -(103 / 100) ∧ τ (4 / 5) = 103 / 100 ∧ τ (3 / 2) = 3 / 2 := by
  obtain ⟨τ, h, h', hv⟩ := exists_increasing_through 3 ![-(3 / 2), -(4 / 5), 4 / 5, 3 / 2]
    ![-(3 / 2), -(103 / 100), 103 / 100, 3 / 2]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
  exact ⟨τ, h, h', by simpa using hv 0, by simpa using hv 1, by simpa using hv 2,
    by simpa using hv 3⟩

/-- The levels pressing the caps outside the band of the holes. -/
def squashLevel : ℝ → ℝ := exists_squashLevel.choose

lemma squashLevel_spec : ContDiff ℝ ∞ squashLevel ∧ (∀ t, 0 < deriv squashLevel t) ∧
    squashLevel (-(3 / 2)) = -(3 / 2) ∧ squashLevel (-(4 / 5)) = -(103 / 100) ∧
    squashLevel (4 / 5) = 103 / 100 ∧ squashLevel (3 / 2) = 3 / 2 :=
  exists_squashLevel.choose_spec

/-- The levels of the pressed caps of `n` points below. -/
def lowLevel (n : ℕ) (t : ℝ) : ℝ := squashLevel (petalProfile n t)

/-- The levels of the pressed caps of `n` points above, mirrored. -/
def highLevel (n : ℕ) (t : ℝ) : ℝ := -lowLevel n (-t)

/-- An increasing change of levels that carries the depth of a row just below the band of the
holes. -/
structure IsCapLevel (n : ℕ) (h : ℝ → ℝ) : Prop where
  continuous : Continuous h
  strictMono : StrictMono h
  at_neg_one : h (-1) = -(103 / 100)
  at_bottom : h (-(5 * n + 9)) = -(3 / 2)

lemma isCapLevel_lowLevel (n : ℕ) : IsCapLevel n (lowLevel n) := by
  obtain ⟨hψ, hψ', -, -, p1', -, -, -, pN'⟩ := petalProfile_spec n
  obtain ⟨hτ, hτ', t0, t1, -, -⟩ := squashLevel_spec
  exact ⟨hτ.continuous.comp hψ.continuous,
    (strictMono_of_deriv_pos hτ').comp (strictMono_petalProfile n),
    by rw [lowLevel, p1', t1], by rw [lowLevel, pN', t0]⟩

lemma isCapLevel_highLevel (n : ℕ) : IsCapLevel n (highLevel n) := by
  obtain ⟨hψ, hψ', -, p1, -, -, -, pN, -⟩ := petalProfile_spec n
  obtain ⟨hτ, hτ', -, -, t2, t3⟩ := squashLevel_spec
  refine ⟨((hτ.continuous.comp hψ.continuous).comp continuous_neg).neg, fun s t hst =>
    neg_lt_neg ((strictMono_of_deriv_pos hτ') (strictMono_petalProfile n (neg_lt_neg hst))), ?_, ?_⟩
  · rw [highLevel, neg_neg, lowLevel, p1, t2]
  · rw [highLevel, neg_neg, lowLevel, pN, t3]

lemma IsCapLevel.level_mem {h : ℝ → ℝ} (hh : IsCapLevel n h) {H : ℝ}
    (hH : H ∈ Icc (1 : ℝ) (5 * n + 4)) : h (-H) ∈ Ioc (-(3 / 2) : ℝ) (-(103 / 100)) :=
  ⟨hh.at_bottom ▸ hh.strictMono (by linarith [hH.2]),
    hh.at_neg_one ▸ hh.strictMono.monotone (by linarith [hH.1])⟩

/-- A point of caps below lies in the region, between its extreme positions. -/
lemma capsBelow_bounds {h : ℝ → ℝ} (hh : IsCapLevel n h) {x : Fin n → ℝ}
    (hx : ∀ r, IsClearAt g (x r)) {D : PlanarMatching 0 n} {q : ℝ × ℝ}
    (hq : q ∈ capsBelow h x D) :
    0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧ q.2 ∈ Ioc (-(3 / 2) : ℝ) (-(103 / 100)) := by
  obtain ⟨i, H, e, hH, hX, -, -⟩ := mem_capsBelow hq
  obtain ⟨hX₁, hX₂⟩ := hX
  exact ⟨(lt_min (hx i).1 (hx _).1).trans_le hX₁, hX₂.trans_lt (max_lt (hx i).2.1 (hx _).2.1),
    e ▸ hh.level_mem hH⟩

/-- A point of a net lies over a position of the row or off the levels of the holes. -/
lemma mem_rowNet_bounds {x : Fin n → ℝ} (hx : ∀ r, IsClearAt g (x r))
    {D E : PlanarMatching 0 n} {p : ℝ × ℝ} (hp : p ∈ rowNet x D E) :
    0 < p.1 ∧ p.1 < 3 * g + 6 / 5 ∧ |p.2| ≤ 3 / 2 ∧
      ((∃ r, p.1 = x r) ∨ 21 / 20 ≤ |p.2|) := by
  obtain ⟨-, -, h0, -, -, h7, h7', hN, hN'⟩ := petalProfile_spec n
  have hm := strictMono_petalProfile n
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨ν, F, i, t, ht, hν, hne, rfl⟩ : ∃ (ν : ℝ) (F : PlanarMatching 0 n)
      (i : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ (ν = -1 ∨ ν = 1) ∧ i ≠ rowMap F i ∧
        capCurve x ν i (rowMap F i) t = q := by
    rcases hq with hq | hq <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq <;> rw [sub_zero] at ht
    exacts [⟨-1, D, i, t, ht, .inl rfl, (PlanarMatching.rowMap_ne D i).symm, rfl⟩,
      ⟨1, E, i, t, ht, .inr rfl, (PlanarMatching.rowMap_ne E i).symm, rfl⟩]
  obtain ⟨X, H, hX, hH, hend, e⟩ : ∃ X H, X ∈ uIcc (x i) (x (rowMap F i)) ∧
      H ∈ Icc (0 : ℝ) (5 * n + 9) ∧ (X = x i ∨ X = x (rowMap F i) ∨ 7 ≤ H) ∧
      capCurve x ν i (rowMap F i) t = (X, ν * H) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    by_cases h₁ : t < 1 / 6
    · exact ⟨_, 6 * t, left_mem_uIcc, ⟨by linarith [ht.1], by linarith⟩, .inl rfl,
        (Skein.Encircling.capCurve_cut _ ν i _ (by linarith)).1⟩
    by_cases h₂ : 5 / 6 < t
    · have h := (Skein.Encircling.capCurve_cut x ν i (rowMap F i)
        (show 1 - t ≤ 1 / 3 by linarith)).2
      rw [sub_sub_cancel] at h
      exact ⟨_, 6 * (1 - t), right_mem_uIcc, ⟨by linarith [ht.2], by linarith⟩, .inr (.inl rfl), h⟩
    · obtain ⟨X, H, e, hX, hH, -, hc⟩ := capCurve_depth_cases x (i := i) (k := rowMap F i)
        (t := t) ⟨by linarith, by linarith⟩
      refine ⟨X, H, hX, ⟨by linarith [hH.1], by linarith [hH.2]⟩, hc.imp_right fun h =>
        h.imp_right fun h => by linarith [five_le_capDepth hne], ?_⟩
      simp only [capCurve, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [show Skein.Encircling.capHeight _ t = H by linarith [e.2]]⟩
  rw [e]
  obtain ⟨hX₁, hX₂⟩ := hX
  refine ⟨(lt_min (hx i).1 (hx _).1).trans_le hX₁, hX₂.trans_lt (max_lt (hx i).2.1 (hx _).2.1),
    ?_, ?_⟩
  · simp only [profileMap]
    refine abs_le.2 ⟨hN' ▸ hm.monotone ?_, hN ▸ hm.monotone ?_⟩ <;>
      rcases hν with rfl | rfl <;> linarith [hH.1, hH.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rcases hend with rfl | rfl | h
    · exact .inl ⟨i, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · refine .inr ?_
      simp only [profileMap]
      rcases hν with rfl | rfl
      · exact le_abs.2 (.inr (by linarith [hm.monotone (show -1 * H ≤ -7 by linarith)]))
      · exact le_abs.2 (.inl (h7 ▸ hm.monotone (by linarith)))

/-- A net over a clear row is a link of the handlebody. -/
theorem exists_link_rowNet {x : Fin n → ℝ} (hx : StrictMono x) (hc : ∀ r, IsClearAt g (x r))
    (D E : PlanarMatching 0 n) :
    ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift (rowNet x D E) := by
  obtain ⟨K, hK⟩ := Skein.Encircling.exists_link_capSet
    (isPositiveEmbedding_slabMap_profileMap n) hx D E
  rw [framed_image_planarLift (contDiff_profileMap _), ← rowNet] at hK
  obtain ⟨L, hL⟩ := exists_inSpace_eq (genera := [g]) (K := K) (by
    rw [FramedLink.image, hK, proj_image_framed_planarLift]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_rowNet_bounds hc hp
    refine mem_union_singleton.2 ⟨mem_planarRegion_of_clear (p := (p.1, p.2))
      (by simp [h₁, h₂]) (by simpa using h₃) ?_, by simp; norm_num⟩
    rcases h₄ with ⟨r, hr⟩ | h
    · exact .inl (by simpa [hr] using hc r)
    · exact .inr (by simp; linarith))
  exact ⟨L, hL ▸ hK⟩

/-- The plane points of a flat link are its plane set. -/
lemma planePoints_eq_of_support {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {S : Set (ℝ × ℝ)} (hS : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift S) :
    planePoints L = S := by
  rw [planePoints, FramedLink.image, hS, proj_image_framed_planarLift, image_image]
  simp

/-- A motion of a flat link that keeps it in the region gives an isotopic flat link. -/
theorem exists_moved_flat {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {S : Set (ℝ × ℝ)}
    (hS : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift S)
    {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hΦ : IsEmbeddingFamily Φ)
    (hU : ∀ s, ∀ p ∈ S, Φ s p ∈ planarRegion g) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      (inSpace L').support = framed (𝓡 3) (slabMap id) '' planarLift (Φ 1 '' S) := by
  obtain ⟨L', hiso, hs, -⟩ := exists_moved_plane L hΦ
    (by rw [planePoints_eq_of_support hS]; exact hU)
  exact ⟨L', hiso, by rw [hs, hS, tangentMap_levelMap_image (hΦ.contDiff_member 1)]⟩

/-- **The squash.** A net is isotopic to the one with caps pressed outside the band of the holes
and the legs shifted along clear positions. -/
theorem exists_squashed {x : Fin n → ℝ} (hc : ∀ r, IsClearAt g (x r)) {ξ : ℝ → ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξ' : ∀ t, 0 < deriv ξ t)
    (hseg : ∀ r, ∀ t ∈ uIcc (x r) (ξ (x r)), IsClearAt g t) {D E : PlanarMatching 0 n}
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift (rowNet x D E)) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      (inSpace L').support = framed (𝓡 3) (slabMap id) '' planarLift
        ((fun p : ℝ × ℝ => (ξ p.1, p.2)) '' (capsBelow (lowLevel n) x D ∪
          axisMirror '' capsBelow (highLevel n) x E ∪
          legSegments x (-(103 / 100)) (103 / 100))) := by
  obtain ⟨hτ, hτ', t0, t1, t2, t3⟩ := squashLevel_spec
  have hτm := strictMono_of_deriv_pos hτ'
  have hξm := strictMono_of_deriv_pos hξ'
  set Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s =>
    squeezeFst ξ (fun _ => 1) s ∘ squeezeSnd squashLevel (fun _ => 1) s with hΦd
  have hone : ∀ _ : ℝ, (1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hΦ : IsEmbeddingFamily Φ :=
    (isEmbeddingFamily_squeezeFst hξ hξ' contDiff_const hone).comp
      (isEmbeddingFamily_squeezeSnd hτ hτ' contDiff_const hone)
  have happ : ∀ s p, Φ s p = (p.1 + Real.smoothTransition s * (ξ p.1 - p.1),
      p.2 + Real.smoothTransition s * (squashLevel p.2 - p.2)) := fun s p => by
    simp [Φ, squeezeFst, squeezeSnd]
  obtain ⟨L', hiso, hsupp⟩ := exists_moved_flat hL hΦ fun s p hp => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_rowNet_bounds hc hp
    have hs : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
    obtain ⟨d, hd⟩ : ∃ d, d ∈ rowNet x D E ∧ d = p := ⟨p, hp, rfl⟩
    -- the extreme positions bound the moved point
    have hxr : 0 < ξ p.1 ∧ ξ p.1 < 3 * g + 6 / 5 := by
      obtain ⟨q, hq, e⟩ := hp
      have hXj : ∃ i j, p.1 ∈ segment ℝ (x i) (x j) := by
        rcases hq with hq | hq <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
        on_goal 1 => refine ⟨i, rowMap D i, ?_⟩
        on_goal 2 => refine ⟨i, rowMap E i, ?_⟩
        all_goals
          rw [← e, segment_eq_image']
          exact ⟨capTurn t, (Skein.Encircling.capTurn_spec t).1,
            by simp [profileMap, capCurve]; ring⟩
      obtain ⟨i, j, hX⟩ := hXj
      rw [segment_eq_uIcc] at hX
      obtain ⟨hX₁, hX₂⟩ := hX
      have hb : ∀ j, 0 < ξ (x j) ∧ ξ (x j) < 3 * g + 6 / 5 := fun j =>
        let h := hseg j _ right_mem_uIcc; ⟨h.1, h.2.1⟩
      refine ⟨?_, ?_⟩
      · refine lt_of_lt_of_le ?_ (hξm.monotone hX₁)
        rcases min_choice (x i) (x j) with h | h <;> rw [h] <;> exact (hb _).1
      · refine lt_of_le_of_lt (hξm.monotone hX₂) ?_
        rcases max_choice (x i) (x j) with h | h <;> rw [h] <;> exact (hb _).2
    rw [happ]
    have hxI := (convex_Ioo (0 : ℝ) (3 * g + 6 / 5)).add_smul_sub_mem ⟨h₁, h₂⟩ hxr hs
    have hy' : squashLevel p.2 ∈ Icc (-(3 / 2) : ℝ) (3 / 2) :=
      ⟨t0 ▸ hτm.monotone (abs_le.1 h₃).1, t3 ▸ hτm.monotone (abs_le.1 h₃).2⟩
    have hyI := (convex_Icc (-(3 / 2) : ℝ) (3 / 2)).add_smul_sub_mem (abs_le.1 h₃) hy' hs
    simp only [smul_eq_mul] at hxI hyI
    refine mem_planarRegion_of_clear hxI (abs_le.2 hyI) ?_
    rcases h₄ with ⟨r, hr⟩ | h
    · refine .inl (hseg r _ ?_)
      rw [hr, ← segment_eq_uIcc, segment_eq_image']
      exact ⟨_, hs, rfl⟩
    · refine .inr ?_
      rcases le_abs.1 h with h | h
      · have h' : (103 / 100 : ℝ) ≤ squashLevel p.2 := t2 ▸ hτm.monotone (by linarith)
        have := (convex_Ioi (1 : ℝ)).add_smul_sub_mem (show 1 < p.2 by linarith)
          (show 1 < squashLevel p.2 by linarith) hs
        exact lt_of_lt_of_le this (le_abs_self _)
      · have h' : squashLevel p.2 ≤ -(103 / 100) := t1 ▸ hτm.monotone (by linarith)
        have := (convex_Iio (-1 : ℝ)).add_smul_sub_mem (show p.2 < -1 by linarith)
          (show squashLevel p.2 < -1 by linarith) hs
        simp only [mem_Iio, smul_eq_mul] at this
        exact lt_abs.2 (.inr (by linarith))
  refine ⟨L', hiso, hsupp.trans (congrArg _ (congrArg _ ?_))⟩
  have e1 : Φ 1 = (fun p : ℝ × ℝ => (ξ p.1, p.2)) ∘ fun p => (p.1, squashLevel p.2) :=
    funext fun p => by simp [happ]
  rw [e1, image_comp]
  refine congrArg _ ?_
  rw [rowNet, Skein.Encircling.capSet_zero (by norm_num), Skein.Encircling.capSet_zero (one_mul 1),
    union_union_union_comm, image_union, image_profileMap_segments, image_union, image_union,
    image_union, image_image, image_image]
  congr 1
  · congr 1
    rw [capsBelow, image_image]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      refine ⟨capCurve x (-1) i (rowMap E i) t, mem_iUnion.2 ⟨i, t, ht, rfl⟩, ?_⟩
      simp [axisMirror, highLevel, lowLevel, profileMap, capCurve]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      refine ⟨capCurve x 1 i (rowMap E i) t, mem_iUnion.2 ⟨i, t, ht, rfl⟩, ?_⟩
      simp [axisMirror, highLevel, lowLevel, profileMap, capCurve]
  · ext q
    constructor
    · rintro ⟨p, ⟨hi, h₁, h₂⟩, rfl⟩
      exact ⟨⟨t1 ▸ hτm.monotone h₁, t2 ▸ hτm.monotone h₂⟩, hi⟩
    · rintro ⟨⟨h₁, h₂⟩, hi⟩
      rw [← t1] at h₁
      rw [← t2] at h₂
      obtain ⟨v, hv, e⟩ := intermediate_value_Icc (by norm_num) hτ.continuous.continuousOn
        (show q.2 ∈ Icc (squashLevel (-(4 / 5))) (squashLevel (4 / 5)) from ⟨h₁, h₂⟩)
      exact ⟨(q.1, v), ⟨hi, hv⟩, Prod.ext rfl e⟩

/-- **Squashed nets are banded.** -/
theorem exists_banded {x : Fin n → ℝ} (hx : StrictMono x) (hc : ∀ r, IsClearAt g (x r)) {ξ : ℝ → ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξ' : ∀ t, 0 < deriv ξ t)
    (hseg : ∀ r, ∀ t ∈ uIcc (x r) (ξ (x r)), IsClearAt g t) {D E : PlanarMatching 0 n}
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift (rowNet x D E)) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      IsBandedNet (ξ ∘ x) D E.reflect 0 0 L' := by
  obtain ⟨L', hiso, hs⟩ := exists_squashed hc hξ hξ' hseg hL
  have hξm := strictMono_of_deriv_pos hξ'
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (ξ p.1, p.2)
  have hFc : Continuous F := (hξ.continuous.comp continuous_fst).prodMk continuous_snd
  have hFi : Injective F := fun p q e =>
    Prod.ext (hξm.injective (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  have hl := isCapLevel_lowLevel n
  have hh := isCapLevel_highLevel n
  have hyi : Injective (ξ ∘ x) := hξm.injective.comp hx.injective
  have himg : ∀ {m k : ℕ} {u : Fin m → ℝ} {u' : Fin k → ℝ} {a b : ℝ} {T : Set (ℝ × ℝ)}
      {P : PlanarMatching m k} {c : ℕ}, IsPlanarTangle u u' a b T P c →
      IsPlanarTangle (ξ ∘ u) (ξ ∘ u') a b (F '' T) P c := fun h =>
    h.image hFc hFi (fun i => rfl) (fun i => rfl) fun p hp => ⟨hp, id, id⟩
  have hU := himg (isPlanarTangle_capsBelow hl.continuous hl.strictMono hx D)
  have hV := himg (IsPlanarTangle.axisMirror
    (isPlanarTangle_capsBelow hh.continuous hh.strictMono hx E))
  rw [hl.at_neg_one] at hU
  rw [hh.at_neg_one, neg_neg] at hV
  rw [show ξ ∘ (Fin.elim0 : Fin 0 → ℝ) = Fin.elim0 from funext fun i => i.elim0] at hU hV
  have hn0 : (1 : ℝ) < 5 * n + 4 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hU' := hU.stack (hl.at_neg_one ▸ hl.strictMono (by linarith)) (by norm_num) hyi
    (isPlanarTangle_legSegments hyi (show -(103 / 100 : ℝ) < -(101 / 100) by norm_num))
  rw [PlanarMatching.comp_id, PlanarMatching.loopCount_id_right] at hU'
  have hV' := (isPlanarTangle_legSegments hyi
    (show (101 / 100 : ℝ) < 103 / 100 by norm_num)).stack (by norm_num)
      (lt_neg.2 (hh.at_neg_one ▸ hh.strictMono (by linarith))) hyi hV
  rw [PlanarMatching.id_comp, PlanarMatching.loopCount_id_left] at hV'
  refine ⟨L', hiso, _, _, _, _, hU', hV', ?_, ?_⟩
  · have hbx : ∀ {h : ℝ → ℝ} {G : PlanarMatching 0 n}, IsCapLevel n h →
        ∀ q ∈ capsBelow h x G, 0 < ξ q.1 ∧ ξ q.1 < 3 * g + 6 / 5 ∧ |q.2| < 8 / 5 := by
      intro h G hhl q hq
      obtain ⟨i, H, e, hH, ⟨hX₁, hX₂⟩, -, -⟩ := mem_capsBelow hq
      have hb : ∀ j, 0 < ξ (x j) ∧ ξ (x j) < 3 * g + 6 / 5 := fun j =>
        let h := hseg j _ right_mem_uIcc; ⟨h.1, h.2.1⟩
      refine ⟨lt_of_lt_of_le ?_ (hξm.monotone hX₁), lt_of_le_of_lt (hξm.monotone hX₂) ?_, ?_⟩
      · rcases min_choice (x i) (x (rowMap G i)) with h | h <;> rw [h] <;> exact (hb _).1
      · rcases max_choice (x i) (x (rowMap G i)) with h | h <;> rw [h] <;> exact (hb _).2
      · have := hhl.level_mem hH
        rw [abs_lt, e]
        constructor <;> linarith [this.1, this.2]
    have hleg : ∀ (r : Fin n) (t : ℝ), |t| ≤ 103 / 100 →
        0 < ξ (x r) ∧ ξ (x r) < 3 * g + 6 / 5 ∧ |t| < 8 / 5 := fun r t ht =>
      let h := hseg r _ right_mem_uIcc; ⟨h.1, h.2.1, by linarith⟩
    rintro q ((⟨p, hp, rfl⟩ | ⟨ht, r, hr⟩) | (⟨ht, r, hr⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩))
    · exact hbx hl p hp
    · have := hleg r q.2 (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩)
      simpa [hr] using this
    · have := hleg r q.2 (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
      simpa [hr] using this
    · have := hbx hh p hp
      simpa [F, BHMVPlanar.axisMirror] using this
  · refine hs.trans (congrArg _ (congrArg _ ?_))
    rw [image_union, image_union]
    ext p
    simp only [legSegments, middleLegs, mem_union, mem_image, mem_ofPred_eq, F, comp_apply]
    constructor
    · rintro ((h | h) | ⟨q, ⟨⟨h₁, h₂⟩, r, hr⟩, rfl⟩)
      · exact .inl (.inl (.inl h))
      · exact .inl (.inr (.inr h))
      · rcases le_or_gt q.2 (-(101 / 100)) with h | h
        · exact .inl (.inl (.inr ⟨⟨h₁, h⟩, r, by simp [hr]⟩))
        rcases le_or_gt q.2 (101 / 100) with h' | h'
        · exact .inr ⟨⟨r, by simp [hr]⟩, abs_le.2 ⟨h.le, h'⟩⟩
        · exact .inl (.inr (.inl ⟨⟨h'.le, h₂⟩, r, by simp [hr]⟩))
    · rintro (((h | ⟨⟨h₁, h₂⟩, r, hr⟩) | (⟨⟨h₁, h₂⟩, r, hr⟩ | h)) | ⟨⟨r, hr⟩, h⟩)
      · exact .inl (.inl h)
      · exact .inr ⟨(x r, p.2), ⟨⟨h₁, by linarith⟩, r, rfl⟩, Prod.ext hr.symm rfl⟩
      · exact .inr ⟨(x r, p.2), ⟨⟨by linarith, h₂⟩, r, rfl⟩, Prod.ext hr.symm rfl⟩
      · exact .inl (.inr h)
      · exact .inr ⟨(x r, p.2), ⟨⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩,
          r, rfl⟩, Prod.ext hr.symm rfl⟩

end Canon.BHMVPlanar

end
