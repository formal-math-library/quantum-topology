import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.BandBox
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LoopKind

/-!
# Meridians and longitudes near the boundary of the standard handlebodies

For each hole of a standard handlebody the meridians are loops in the half plane over the first
axis through the centre of the hole, and the longitudes are horizontal circles of radius `5/4`
round the hole. A meridian avoids a part of the handlebodies if it encloses the cut of that part,
and a longitude avoids it if it lies above the part.

## Main results

* `Canon.BHMVPlanar.meridianKind`, `Canon.BHMVPlanar.longitudeKind`
* `Canon.BHMVPlanar.exists_cutShape`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (LoopShape)

/-- The cyclic change of axes which stands horizontal loops upright. -/
def turnAxes : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 2, p 0, p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      invFun := fun p => !₂[p 1, p 2, p 0]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }

@[simp] lemma turnAxes_apply (p : EuclideanSpace ℝ (Fin 3)) :
    turnAxes p = !₂[p 2, p 0, p 1] := rfl

variable {genera : List ℕ} (k : Fin genera.length) (j : Fin genera[k])

/-- The first coordinate of the centre of the `j`-th hole. -/
def holeX : ℝ := 3 * ((j : ℝ) + 1)

/-- Shapes whose upright loops lie in the band through the `j`-th hole of the `k`-th handlebody. -/
structure IsCutShape (S : LoopShape) : Prop where
  height_eq : S.height = holeX k j
  inside : ∀ t ∈ Icc (-1 : ℝ) 1, 1 < S.fst t ∧
    holeX k j ^ 2 + S.fst t ^ 2 < (3 * (genera[k] : ℝ) + 2) ^ 2 ∧
    S.snd t - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1

/-- The middle square of a cut shape covers the cut of a set by the band. -/
def Encloses (S : LoopShape) (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ x ∈ D, x 0 = holeX k j → 1 < x 1 → x 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 →
    x 1 ∈ Ioo (S.fst (-(7 / 10))) (S.fst (7 / 10)) ∧
      x 2 ∈ Ioo (S.snd (-(7 / 10))) (S.snd (7 / 10))

variable {k j}

lemma isCutShape_blend {S T : LoopShape} (hS : IsCutShape k j S) (hT : IsCutShape k j T) (s : ℝ) :
    IsCutShape k j (S.blend T s) := by
  set u := Real.smoothTransition s
  have h0 : 0 ≤ 1 - u := sub_nonneg.2 (Real.smoothTransition.le_one s)
  have h1 : 0 ≤ u := Real.smoothTransition.nonneg s
  refine ⟨?_, fun t ht => ?_⟩
  · show (1 - u) * S.height + u * T.height = _
    rw [hS.height_eq, hT.height_eq]
    ring
  obtain ⟨a1, a2, a3⟩ := hS.inside t ht
  obtain ⟨b1, b2, b3⟩ := hT.inside t ht
  refine ⟨convex_Ioi (1 : ℝ) a1 b1 h0 h1 (sub_add_cancel _ _), ?_, ?_⟩
  · rcases le_total (S.fst t) (T.fst t) with h | h
    · have hle : (S.blend T s).fst t ≤ T.fst t :=
        convex_Iic (T.fst t) h self_mem_Iic h0 h1 (sub_add_cancel _ _)
      have hp : (1 : ℝ) < (S.blend T s).fst t :=
        convex_Ioi (1 : ℝ) a1 b1 h0 h1 (sub_add_cancel _ _)
      nlinarith
    · have hle : (S.blend T s).fst t ≤ S.fst t :=
        convex_Iic (S.fst t) self_mem_Iic h h0 h1 (sub_add_cancel _ _)
      have hp : (1 : ℝ) < (S.blend T s).fst t :=
        convex_Ioi (1 : ℝ) a1 b1 h0 h1 (sub_add_cancel _ _)
      nlinarith
  · have := convex_Ioo (0 : ℝ) 1 a3 b3 h0 h1 (sub_add_cancel _ _)
    simp only [smul_eq_mul] at this
    show (1 - u) * S.snd t + u * T.snd t - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1
    convert this using 1
    ring

lemma encloses_blend {S T : LoopShape} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : Encloses k j S D) (hT : Encloses k j T D) (s : ℝ) : Encloses k j (S.blend T s) D := by
  have h0 := sub_nonneg.2 (Real.smoothTransition.le_one s)
  have h1 := Real.smoothTransition.nonneg s
  intro x hx e0 e1 e2
  obtain ⟨⟨a, b⟩, c, d⟩ := hS x hx e0 e1 e2
  obtain ⟨⟨a', b'⟩, c', d'⟩ := hT x hx e0 e1 e2
  exact ⟨⟨convex_Iio (x 1) a a' h0 h1 (sub_add_cancel _ _),
    convex_Ioi (x 1) b b' h0 h1 (sub_add_cancel _ _)⟩,
    convex_Iio (x 2) c c' h0 h1 (sub_add_cancel _ _),
    convex_Ioi (x 2) d d' h0 h1 (sub_add_cancel _ _)⟩

lemma mem_union_of_cut {S : LoopShape} (hS : IsCutShape k j S) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ turnAxes '' S.curve) :
    p ∈ standardHandlebodyUnion genera ∧ p 0 = holeX k j ∧ 1 < p 1 ∧
      p 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨q, ⟨a, b, hab, q0, q1, q2⟩, rfl⟩ := hp
  have ha : a ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have hb : b ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  obtain ⟨f1, f2, -⟩ := hS.inside a ha
  obtain ⟨-, -, f3⟩ := hS.inside b hb
  rw [← q0] at f1 f2
  rw [← q1] at f3
  have hc : q 2 = holeX k j := q2.trans hS.height_eq
  refine ⟨mem_standardHandlebodyUnion.2 ⟨k, ?_, fun i => ?_, ?_⟩, by simpa using hc,
    by simpa using f1, by simpa using f3⟩
  · rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq]
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    simpa [hc] using f2
  · refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    simp [planeCoord_apply]
    rwa [abs_of_pos (by linarith)]
  · simpa using f3

variable (k j)

/-- A compact part of the handlebodies is enclosed by the middle of an arbitrarily small square
of some cut shape, also on nearby parallel planes. -/
theorem exists_cutShape {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsCompact D)
    (hDU : D ⊆ standardHandlebodyUnion genera) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ (S : LoopShape) (ε : ℝ), IsCutShape k j S ∧ 0 < ε ∧ ε < 1 / 4 ∧
      ∀ x ∈ D, |x 0 - holeX k j| ≤ ε → 1 < x 1 → x 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 →
        x 1 ∈ Ioo (S.fst (-a)) (S.fst a) ∧ x 2 ∈ Ioo (S.snd (-a)) (S.snd a) := by
  obtain ⟨δ, hδ, hδ2, hkey⟩ := exists_margin k j hD hDU
  set c : ℝ := holeX k j with hcdef
  set R : ℝ := 3 * (genera[k] : ℝ) + 2 with hRdef
  have hj : (j : ℝ) + 1 ≤ (genera[k] : ℝ) := mod_cast j.2
  have hc3 : 3 ≤ c := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; simp only [c, holeX]; linarith
  have hcR : c + 2 ≤ R := by simp only [c, R, holeX]; linarith
  have hA : 4 < (R - δ) ^ 2 - (c - δ / 8) ^ 2 := by nlinarith
  have hB : (R - δ) ^ 2 - (c - δ / 8) ^ 2 < (R - δ / 2) ^ 2 - c ^ 2 := by nlinarith
  set lo : ℝ := Real.sqrt ((R - δ) ^ 2 - (c - δ / 8) ^ 2)
  set hi : ℝ := Real.sqrt ((R - δ / 2) ^ 2 - c ^ 2)
  have hlo : 2 < lo := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlh : lo < hi := Real.sqrt_lt_sqrt (by linarith) hB
  obtain ⟨f, hf, hfd, hfv⟩ := exists_increasing_through 3 ![-1, -a, a, 1]
    ![1 + δ / 8, 1 + δ / 2, lo, hi]
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith)
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith)
  obtain ⟨g, hg, hgd, hgv⟩ := exists_increasing_through 3 ![-1, -a, a, 1]
    ![2 * (k : ℝ) + δ / 4, 2 * (k : ℝ) + δ / 2, 2 * (k : ℝ) + 1 - δ / 2,
      2 * (k : ℝ) + 1 - δ / 4]
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith)
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith)
  have f0 : f (-1) = 1 + δ / 8 := hfv 0
  have f1 : f (-a) = 1 + δ / 2 := hfv 1
  have f2 : f a = lo := hfv 2
  have f3 : f 1 = hi := hfv 3
  have g0 : g (-1) = 2 * (k : ℝ) + δ / 4 := hgv 0
  have g1 : g (-a) = 2 * (k : ℝ) + δ / 2 := hgv 1
  have g2 : g a = 2 * (k : ℝ) + 1 - δ / 2 := hgv 2
  have g3 : g 1 = 2 * (k : ℝ) + 1 - δ / 4 := hgv 3
  let S : LoopShape := ⟨f, g, c, hf, hg, hfd, hgd⟩
  refine ⟨S, δ / 8, ⟨rfl, fun t ht => ?_⟩, by linarith, by linarith, fun x hx hu hy hz => ?_⟩
  · have h := S.strictMono_fst.monotone ht.1
    have h' := S.strictMono_fst.monotone ht.2
    have k1 := S.strictMono_snd.monotone ht.1
    have k2 := S.strictMono_snd.monotone ht.2
    simp only [S, f0, f3, g0, g3] at h h' k1 k2 ⊢
    have hp := pow_le_pow_left₀ (by linarith) h' 2
    rw [Real.sq_sqrt (by nlinarith)] at hp
    exact ⟨by linarith, by nlinarith, by linarith, by linarith⟩
  · obtain ⟨hzz, hR', hr⟩ := hkey x hx hz
    rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq] at hR' hr
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero] at hR' hr
    have hRs : x 0 ^ 2 + x 1 ^ 2 < (R - δ) ^ 2 :=
      (Real.sqrt_lt' (show 0 < R - δ by linarith)).1
        (by simp only [R, Fin.getElem_fin] at hR' ⊢; linarith)
    have hrs := (Real.lt_sqrt (show (0 : ℝ) ≤ 1 + δ by linarith)).1 hr
    rw [show 3 * ((j : ℝ) + 1) = c from rfl] at hrs
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    show x 1 ∈ Ioo (f (-a)) (f a) ∧ x 2 ∈ Ioo (g (-a)) (g a)
    rw [f1, f2, g1, g2]
    refine ⟨⟨?_, ?_⟩, by linarith [hzz.1], by linarith [hzz.2]⟩
    · have hus : (x 0 - c) ^ 2 ≤ (δ / 8) ^ 2 := sq_le_sq' hu1 hu2
      by_contra hcon
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ x 1 by linarith) (not_lt.1 hcon) 2
      nlinarith only [hrs, hus, this, hδ, sq_nonneg δ]
    · refine (Real.lt_sqrt (show (0 : ℝ) ≤ x 1 by linarith)).2 ?_
      have : (c - δ / 8) ^ 2 ≤ x 0 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith

/-- The meridians of the `j`-th hole of the `k`-th handlebody. -/
def meridianKind : LoopKind genera where
  toFun := turnAxes
  contMDiff := turnAxes.contDiff.contMDiff
  injective := turnAxes.injective
  injective_mfderiv x := by
    rw [mfderiv_eq_fderiv, turnAxes.fderiv]
    exact turnAxes.injective
  Allowed := IsCutShape k j
  Avoids := Encloses k j
  allowed_blend := isCutShape_blend
  avoids_blend := encloses_blend
  avoids_mono h hS x hx := hS x (h hx)
  avoids_of_forall h x hx := h x hx x rfl
  image_subset hS p hp := (mem_union_of_cut hS hp).1
  disjoint {S D} hS hD := disjoint_left.2 fun p hp hpD => by
    obtain ⟨-, e0, e1, e2⟩ := mem_union_of_cut hS hp
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hD p hpD e0 e1 e2
    obtain ⟨q, ⟨a, b, hab, q0, q1, -⟩, rfl⟩ := hp
    have h1 : turnAxes q 1 = q 0 := by simp
    have h2 : turnAxes q 2 = q 1 := by simp
    rw [h1, q0] at a1 a2
    rw [h2, q1] at b1 b2
    have ha := sq_lt_sq' (S.strictMono_fst.lt_iff_lt.1 a1) (S.strictMono_fst.lt_iff_lt.1 a2)
    have hb := sq_lt_sq' (S.strictMono_snd.lt_iff_lt.1 b1) (S.strictMono_snd.lt_iff_lt.1 b2)
    linarith
  exists_avoids hD hDU := by
    obtain ⟨S, ε, hS, hε, -, h⟩ :=
      exists_cutShape k j hD hDU (a := 7 / 10) (by norm_num) (by norm_num)
    exact ⟨S, hS, fun x hx e0 => h x hx (by rw [e0, sub_self, abs_zero]; exact hε.le)⟩

/-- The longitude round the `j`-th hole of the `k`-th handlebody at a height. -/
def circleShape (h : ℝ) : LoopShape where
  fst x := holeX k j + 5 / 4 * x
  snd x := 5 / 4 * x
  height := h
  contDiff_fst := contDiff_const.add (contDiff_const.mul contDiff_id)
  contDiff_snd := contDiff_const.mul contDiff_id
  deriv_fst_pos x := by
    simp
  deriv_snd_pos x := by
    simp

/-- The longitudes round the `j`-th hole of the `k`-th handlebody. -/
def longitudeKind : LoopKind genera where
  toFun := id
  contMDiff := contMDiff_id
  injective := injective_id
  injective_mfderiv x := by rw [mfderiv_id]; exact injective_id
  Allowed S := ∃ h, h - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ S = circleShape k j h
  Avoids S D := ∀ x ∈ D, x 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 → x 2 < S.height
  allowed_blend := by
    rintro _ _ ⟨h, hh, rfl⟩ ⟨h', hh', rfl⟩ s
    refine ⟨(1 - Real.smoothTransition s) * h + Real.smoothTransition s * h', ?_, ?_⟩
    · have := convex_Ioo (0 : ℝ) 1 hh hh' (sub_nonneg.2 (Real.smoothTransition.le_one s))
        (Real.smoothTransition.nonneg s) (sub_add_cancel _ _)
      simp only [smul_eq_mul] at this
      convert this using 1
      ring
    · ext <;> simp only [LoopShape.blend, circleShape] <;> ring
  avoids_blend {S T D} hS hT s x hx hz := convex_Ioi (x 2) (hS x hx hz) (hT x hx hz)
    (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.smoothTransition.nonneg s)
    (sub_add_cancel _ _)
  avoids_mono h hS x hx := hS x (h hx)
  avoids_of_forall h x hx := h x hx x rfl
  image_subset := by
    rintro _ ⟨h, hh, rfl⟩ _ ⟨p, ⟨a, b, hab, p0, p1, p2⟩, rfl⟩
    simp only [circleShape] at p0 p1 p2
    have hj : (j : ℝ) + 1 ≤ (genera[k] : ℝ) := mod_cast j.2
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have ha := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (show a * a ≤ 1 by nlinarith))
    refine mem_standardHandlebodyUnion.2 ⟨k, ?_, fun i => ?_, by simpa [p2] using hh⟩
    · rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq]
      refine (Real.sqrt_lt' (by positivity)).2 ?_
      simp [p0, p1, holeX]
      simp only [Fin.getElem_fin] at hj ⊢
      nlinarith
    · rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq]
      refine (Real.lt_sqrt zero_le_one).2 ?_
      simp [p0, p1, holeX]
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
      · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := mod_cast hij
        nlinarith
      · rw [hij]; nlinarith
      · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := mod_cast hij
        nlinarith
  disjoint := by
    rintro _ D ⟨h, hh, rfl⟩ hD
    refine disjoint_left.2 ?_
    rintro _ ⟨p, ⟨a, b, -, -, -, p2⟩, rfl⟩ hpD
    simp only [circleShape] at p2
    have := hD p hpD (by rw [p2]; exact hh)
    simp only [circleShape, p2, lt_self_iff_false] at this
  exists_avoids {D} hD hDU := by
    obtain ⟨δ, hδ, hδ2, hkey⟩ := exists_margin k j hD hDU
    refine ⟨circleShape k j (2 * (k : ℝ) + 1 - δ / 2), ⟨_, ?_, rfl⟩, fun x hx hz => ?_⟩
    · constructor <;> linarith
    · have := (hkey x hx hz).1.2
      simp only [circleShape]
      linarith

end Canon.BHMVPlanar
