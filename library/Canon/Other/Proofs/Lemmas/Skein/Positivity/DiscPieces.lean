import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Coords
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FrameCutExists
import Canon.Other.Proofs.Lemmas.Skein.Positivity.ChordParity
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscChords
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Trails

/-!
# The pieces of a diagram in a disc of a window

A piece of a diagram in a disc is an interval across the disc, or a whole loop inside it cut at a
point that is no crossing. The points that two different pieces share are crossings, and the
parity of their number depends only on the ends of the pieces. In the fundamental group of the
free points the value of a segment in the window is given by a potential of its two ends.

## Main definitions

* `Canon.MarkedSurface.CurveDiagram.IsDiscPiece`, `Canon.MarkedSurface.CurveDiagram.Apart`.

## Main statements

* `Canon.MarkedSurface.IsPlanarWindow.exists_potential`;
* `Canon.MarkedSurface.CurveDiagram.IsDiscPiece.ncard_inter_mod_two`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The value of a segment in a window is the quotient of a potential at its ends. -/
theorem IsPlanarWindow.exists_potential {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hφ : IsPlanarWindow S φ) (x₀ : S.freePoints) :
    ∃ P : S.carrier → FundamentalGroup S.freePoints x₀,
      ∀ (f : ℝ → S.carrier) (a b : ℝ), RunsIn x₀ f (uIcc a b) → MapsTo f (uIcc a b) (range φ) →
        segmentValue x₀ f a b = P (f a) * (P (f b))⁻¹ := by
  classical
  set g : S.carrier → ℝ → S.carrier := fun p t => φ ((1 - t) • invFun φ p)
  refine ⟨fun p => segmentValue x₀ (g p) 0 1, fun f a b hf hfr => ?_⟩
  set h : ℝ → S.carrier := fun t => if t ≤ 1 then g (f a) t else g (f b) (2 - t)
  have hgc : ∀ p, Continuous (g p) := fun p => hφ.1.continuous.comp (by fun_prop)
  have hgr : ∀ p, MapsTo (g p) univ (range φ) := fun p t _ => mem_range_self _
  have hj : ∀ z, Joined x₀ ⟨φ z, hφ.mem_freePoints z⟩ := fun z => by
    obtain ⟨z₀, hz₀⟩ := hfr (left_mem_uIcc (a := a) (b := b))
    obtain ⟨h1, h2⟩ := hf.2 a left_mem_uIcc
    rw [show (⟨f a, h1⟩ : S.freePoints) = ⟨φ z₀, hφ.mem_freePoints z₀⟩ from Subtype.ext hz₀.symm]
      at h2
    exact h2.trans ((PathConnectedSpace.joined z₀ z).map
      (f := fun z => (⟨φ z, hφ.mem_freePoints z⟩ : S.freePoints))
      (hφ.1.continuous.subtype_mk _))
  have hrun : ∀ {k : ℝ → S.carrier} {s : Set ℝ}, ContinuousOn k s → MapsTo k s (range φ) →
      RunsIn x₀ k s := fun {k s} hk hr => ⟨hk, fun t ht => by
    obtain ⟨z, hz⟩ := hr ht
    exact ⟨hz ▸ hφ.mem_freePoints z, by simpa only [hz] using hj z⟩⟩
  have hh : RunsIn x₀ h univ := by
    refine hrun (Continuous.continuousOn (Continuous.if_le (hgc _)
      ((hgc _).comp (by fun_prop)) continuous_id continuous_const fun t ht => ?_)) fun t _ => ?_
    · rw [show t = (1 : ℝ) from ht]
      simp [g, show (2 : ℝ) - 1 = 1 by norm_num]
    · simp only [h]
      split_ifs <;> exact mem_range_self _
  have hφi : ∀ t ∈ uIcc a b, φ (invFun φ (f t)) = f t := fun t ht => invFun_eq (hfr ht)
  have h0 : h 0 = f a := by simp [h, g, hφi a left_mem_uIcc]
  have h2 : h 2 = f b := by simp [h, g, hφi b right_mem_uIcc]
  rw [hφ.segmentValue_eq_segmentValue hf (hh.mono (subset_univ (uIcc (0 : ℝ) 2))) hfr
      (fun t _ => by simp only [h]; split_ifs <;> exact mem_range_self _) h0.symm h2.symm,
    ← segmentValue_mul (b := (1 : ℝ)) (l := (0 : ℝ)) (u := 2) (by norm_num) (by norm_num)
      (by norm_num) (hh.mono (subset_univ _))]
  congr 1
  · exact segmentValue_congr (hrun (hgc (f a)).continuousOn ((hgr _).mono_left (subset_univ _)))
      fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        simp [h, ht.2]
  · have hgb : RunsIn x₀ (g (f b)) (Icc 0 1) :=
      hrun (hgc (f b)).continuousOn ((hgr _).mono_left (subset_univ _))
    have hmaps : MapsTo (fun t : ℝ => 2 - t) (uIcc 1 2) (Icc 0 1) := fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      constructor <;> linarith [ht.1, ht.2]
    have e := segmentValue_comp (φ := fun t : ℝ => 2 - t) (a := 1) (b := 2) zero_le_one hgb
      (by fun_prop) hmaps
    rw [show (2 : ℝ) - 1 = 1 by norm_num, sub_self, segmentValue_swap (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact hgb)] at e
    rw [← e]
    refine segmentValue_congr ⟨hgb.1.comp (by fun_prop) hmaps, fun t ht => hgb.2 _ (hmaps ht)⟩
      fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [h, comp_apply]
    split_ifs with ht1
    · obtain rfl : t = 1 := le_antisymm ht1 ht.1
      simp [g, show (2 : ℝ) - 1 = 1 by norm_num]
    · rfl

namespace CurveDiagram

variable {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {r : ℝ} {D : CurveDiagram S}

/-- A piece of `D` in the disc: an interval from rim to rim or one period of a loop inside, cut
at a point that is no crossing. -/
structure IsDiscPiece (D : CurveDiagram S) (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (r : ℝ)
    (j : Fin D.numCurves) (A B : ℝ) : Prop where
  /-- The parameters are in order. -/
  lt : A < B
  /-- There is no more than one period. -/
  le_add_one : B ≤ A + 1
  /-- The parameters are interior ones. -/
  subset_innerDomain : Icc A B ⊆ innerDomain (D.isArc j)
  /-- Between the ends the piece is inside the disc. -/
  mapsTo_ball : MapsTo (D.curve j) (Ioo A B) (φ '' ball 0 r)
  /-- The first point is no crossing. -/
  left_notMem : D.curve j A ∉ D.crossingPoints
  /-- The last point is no crossing. -/
  right_notMem : D.curve j B ∉ D.crossingPoints
  /-- The ends are on the rim, or the piece is a period of a loop inside. -/
  ends : (D.curve j A ∈ φ '' sphere 0 r ∧ D.curve j B ∈ φ '' sphere 0 r) ∨
    (D.isArc j = false ∧ B = A + 1 ∧ D.curve j A ∈ φ '' ball 0 r)

/-- Two intervals of parameters have no inner place in common. -/
def Apart (D : CurveDiagram S) (i : Fin D.numCurves) (A B : ℝ) (j : Fin D.numCurves)
    (A' B' : ℝ) : Prop :=
  ∀ s ∈ Ioo A B, ∀ t ∈ Ioo A' B', ¬(i = j ∧ ∃ k : ℤ, t = s + k)

lemma IsDiscInterval.isDiscPiece (hφ : IsPlanarWindow S φ) (hD : D.IsRimTransverse φ r)
    {j : Fin D.numCurves} {A B : ℝ} (h : D.IsDiscInterval φ r j A B) :
    D.IsDiscPiece φ r j A B where
  lt := h.1
  le_add_one := (h.lt_add_one hD hφ).le
  subset_innerDomain := h.2.1
  mapsTo_ball := h.2.2.1
  left_notMem := by obtain ⟨z, hz, e⟩ := h.2.2.2.1; exact e ▸ hD.1 z hz
  right_notMem := by obtain ⟨z, hz, e⟩ := h.2.2.2.2; exact e ▸ hD.1 z hz
  ends := .inl h.2.2.2

/-- A curve has points off a given finite set near each parameter. -/
lemma exists_mem_Ioo_notMem (j : Fin D.numCurves) {t : ℝ} (ht : t ∈ innerDomain (D.isArc j))
    {X : Set S.carrier} (hX : X.Finite) {l u : ℝ} (hl : l < t) (hu : t < u) :
    ∃ s ∈ Ioo l u, D.curve j s ∉ X := by
  obtain ⟨U, hU, hinj⟩ := D.exists_injOn_nhds j ht
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hU (Ioo_mem_nhds hl hu))
  by_contra! h
  exact (Ioo_infinite (hab.1.trans hab.2)) ((hX.subset (image_subset_iff.2 fun s hs =>
    h s (hsub hs).2)).of_finite_image (hinj.mono fun s hs => (hsub hs).1))

namespace IsDiscPiece

variable {i j : Fin D.numCurves} {A B A' B' : ℝ} (hP : D.IsDiscPiece φ r j A B)

include hP

/-- A piece stays in the closed disc. -/
lemma mapsTo_closedBall : MapsTo (D.curve j) (Icc A B) (φ '' closedBall 0 r) := fun t ht => by
  rcases ht.1.eq_or_lt with rfl | h1
  · rcases hP.ends with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact image_mono sphere_subset_closedBall h
    · exact image_mono ball_subset_closedBall h
  rcases ht.2.eq_or_lt with rfl | h2
  · rcases hP.ends with ⟨-, h⟩ | ⟨hA, e, h⟩
    · exact image_mono sphere_subset_closedBall h
    · rw [e, D.isTransverse.periodic hA A]
      exact image_mono ball_subset_closedBall h
  exact image_mono ball_subset_closedBall (hP.mapsTo_ball ⟨h1, h2⟩)

lemma mapsTo_range : MapsTo (D.curve j) (Icc A B) (range φ) := fun _ ht =>
  image_subset_range _ _ (hP.mapsTo_closedBall ht)

lemma mem_Ioo_of_mem_crossingPoints {t : ℝ} (ht : t ∈ Icc A B)
    (hx : D.curve j t ∈ D.crossingPoints) : t ∈ Ioo A B :=
  ⟨ht.1.lt_of_ne fun e => hP.left_notMem (e ▸ hx),
    ht.2.lt_of_ne fun e => hP.right_notMem (e ▸ hx)⟩

/-- A translate of a piece is a piece. -/
lemma add_int {k : ℤ} (hk : D.isArc j = true → k = 0) :
    D.IsDiscPiece φ r j (A + k) (B + k) := by
  have e := D.isTransverse.apply_add_int hk
  have e' : ∀ t, D.curve j t = D.curve j (t - k) := fun t => by
    rw [← e (t - k), sub_add_cancel]
  refine ⟨by linarith [hP.lt], by linarith [hP.le_add_one], fun t ht => ?_, fun t ht => ?_,
    by rw [e]; exact hP.left_notMem, by rw [e]; exact hP.right_notMem, ?_⟩
  · cases hA : D.isArc j
    · trivial
    · have := hP.subset_innerDomain (show t ∈ Icc A B by simpa [hk hA] using ht)
      rwa [hA] at this
  · rw [e']
    exact hP.mapsTo_ball ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine hP.ends.imp (fun h => ?_) fun h => ⟨h.1, by rw [h.2.1]; ring, by rw [e]; exact h.2.2⟩
    rwa [e, e]

omit hP in
/-- A translate of a piece has the same points. -/
lemma image_add_int {k : ℤ} (hk : D.isArc j = true → k = 0) :
    D.curve j '' Icc (A + k) (B + k) = D.curve j '' Icc A B := by
  rw [← image_add_const_Icc, image_image]
  exact image_congr fun t _ => D.isTransverse.apply_add_int hk t

omit hP in
/-- The points of a whole period are those of all parameters. -/
lemma image_eq_range (hA : D.isArc j = false) (he : B = A + 1) :
    D.curve j '' Icc A B = range (D.curve j) := by
  rw [he]
  exact (D.isTransverse.periodic hA).image_Icc one_pos A

/-- Two pieces through one parameter inside have the same points. -/
theorem image_eq_of_mem (hφ : IsPlanarWindow S φ) (hQ : D.IsDiscPiece φ r j A' B') {t : ℝ}
    (hin : D.curve j t ∈ φ '' ball 0 r) (ht : t ∈ Icc A B) {k : ℤ}
    (hk : D.isArc j = true → k = 0) (ht' : t + k ∈ Icc A' B') :
    D.curve j '' Icc A B = D.curve j '' Icc A' B' := by
  have hdisj := disjoint_image_ball_sphere (r := r) hφ
  have hloop : ∀ {a b a' b'}, D.IsDiscPiece φ r j a b → D.IsDiscPiece φ r j a' b' →
      (D.isArc j = false ∧ b = a + 1 ∧ D.curve j a ∈ φ '' ball 0 r) →
      b' = a' + 1 := fun {a b a' b'} h h' hl => by
    rcases h'.ends with ⟨hs, -⟩ | ⟨-, e, -⟩
    · obtain ⟨s, hs', e⟩ : D.curve j a' ∈ D.curve j '' Icc a (a + 1) :=
        (D.isTransverse.periodic hl.1).image_Icc one_pos a ▸ mem_range_self a'
      have : D.curve j s ∈ φ '' ball 0 r := by
        rcases hs'.1.eq_or_lt with rfl | h1
        · exact hl.2.2
        rcases hs'.2.eq_or_lt with rfl | h2
        · rw [D.isTransverse.periodic hl.1 a]; exact hl.2.2
        exact h.mapsTo_ball ⟨h1, hl.2.1 ▸ h2⟩
      exact (hdisj.le_bot ⟨this, e ▸ hs⟩).elim
    · exact e
  rcases hP.ends with hs | hl
  · rcases hQ.ends with hs' | hl'
    · have hmem : ∀ {a b x}, D.curve j a ∈ φ '' sphere 0 r ∧ D.curve j b ∈ φ '' sphere 0 r →
          x ∈ Icc a b → D.curve j x ∈ φ '' ball 0 r → x ∈ Ioo a b := fun h hx hb =>
        ⟨hx.1.lt_of_ne fun e => hdisj.le_bot ⟨hb, e ▸ h.1⟩,
          hx.2.lt_of_ne fun e => hdisj.le_bot ⟨hb, e ▸ h.2⟩⟩
      have h1 := hP.add_int hk
      rw [← image_add_int hk]
      have ek := D.isTransverse.apply_add_int hk
      have hends : ∀ {a b}, D.IsDiscPiece φ r j a b →
          D.curve j a ∈ φ '' sphere 0 r ∧ D.curve j b ∈ φ '' sphere 0 r →
          D.IsDiscInterval φ r j a b := fun h he =>
        ⟨h.lt, h.subset_innerDomain, h.mapsTo_ball, he⟩
      have hs1 : D.curve j (A + k) ∈ φ '' sphere 0 r ∧ D.curve j (B + k) ∈ φ '' sphere 0 r := by
        rwa [ek, ek]
      obtain ⟨e1, e2⟩ := (hends h1 hs1).eq_of_mem hφ (hends hQ hs') (t := t + k)
        (hmem hs1 ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by rwa [ek]))
        (hmem hs' ht' (by rwa [ek]))
      rw [e1, e2]
    · rw [image_eq_range hl'.1 (hloop hQ hP hl'), image_eq_range hl'.1 hl'.2.1]
  · rw [image_eq_range hl.1 hl.2.1, image_eq_range hl.1 (hloop hP hQ hl)]

end IsDiscPiece

/-- The coordinates of a piece, over the unit interval and the unit disc. -/
def pieceCoord (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (r : ℝ) (c : ℝ → S.carrier) (A B σ : ℝ) :
    ℂ :=
  discCoord φ r (c (A + (B - A) * σ))

variable {i j : Fin D.numCurves} {A B A' B' : ℝ}

lemma mapsTo_affine (hAB : A < B) : MapsTo (fun σ : ℝ => A + (B - A) * σ) (Icc 0 1) (Icc A B) :=
  fun σ hσ => ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩

lemma mapsTo_affine_Ioo (hAB : A < B) :
    MapsTo (fun σ : ℝ => A + (B - A) * σ) (Ioo 0 1) (Ioo A B) :=
  fun σ hσ => ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩

/-- The pairs of parameters at which two pieces meet correspond to their common crossings. -/
theorem ncard_inter_eq_meetings (hr : r ≠ 0) (hP : D.IsDiscPiece φ r i A B)
    (hQ : D.IsDiscPiece φ r j A' B') (hap : D.Apart i A B j A' B') :
    (D.crossingPoints ∩ D.curve i '' Icc A B ∩ D.curve j '' Icc A' B').ncard =
      (ChordParity.meetings (pieceCoord φ r (D.curve i) A B)
        (pieceCoord φ r (D.curve j) A' B')).ncard := by
  have hBA := sub_ne_zero.2 hP.lt.ne'
  have hBA' := sub_ne_zero.2 hQ.lt.ne'
  have heq : ∀ p : ℝ × ℝ, p ∈ ChordParity.meetings (pieceCoord φ r (D.curve i) A B)
      (pieceCoord φ r (D.curve j) A' B') ↔ p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧
        D.curve i (A + (B - A) * p.1) = D.curve j (A' + (B' - A') * p.2) := fun p => by
    refine and_congr_right fun h1 => and_congr_right fun h2 => ⟨fun e => ?_, fun e => ?_⟩
    · replace e := Complex.orthonormalBasisOneI.repr.symm.injective
        (smul_right_injective ℂ (inv_ne_zero hr) e)
      obtain ⟨z, hz⟩ := hP.mapsTo_range (mapsTo_affine hP.lt (Ioo_subset_Icc_self h1))
      obtain ⟨w, hw⟩ := hQ.mapsTo_range (mapsTo_affine hQ.lt (Ioo_subset_Icc_self h2))
      rw [← invFun_eq ⟨z, hz⟩, ← invFun_eq ⟨w, hw⟩, e]
    · simp only [pieceCoord, e]
  symm
  refine Set.ncard_congr (fun p _ => D.curve i (A + (B - A) * p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, e⟩ := (heq p).1 hp
    have m1 := mapsTo_affine_Ioo hP.lt h1
    have m2 := mapsTo_affine_Ioo hQ.lt h2
    exact ⟨⟨⟨i, j, _, hP.subset_innerDomain (Ioo_subset_Icc_self m1), _,
      hQ.subset_innerDomain (Ioo_subset_Icc_self m2), rfl, e.symm, hap _ m1 _ m2⟩,
      mem_image_of_mem _ (Ioo_subset_Icc_self m1)⟩,
      e ▸ mem_image_of_mem _ (Ioo_subset_Icc_self m2)⟩
  · intro p q hp hq e
    obtain ⟨h1, h2, ep⟩ := (heq p).1 hp
    obtain ⟨h3, h4, eq'⟩ := (heq q).1 hq
    have m1 := mapsTo_affine_Ioo hP.lt h1
    have m2 := mapsTo_affine_Ioo hQ.lt h2
    have m3 := mapsTo_affine_Ioo hP.lt h3
    have m4 := mapsTo_affine_Ioo hQ.lt h4
    have inner := @Ioo_subset_Icc_self ℝ _
    have hsame : ∀ {k : Fin D.numCurves} {l u x y : ℝ}, u ≤ l + 1 → x ∈ Ioo l u → y ∈ Ioo l u →
        (k = k ∧ ∃ m : ℤ, y = x + m) → x = y := fun hlu hx hy ⟨_, m, hm⟩ => by
      have h1 : (m : ℝ) < 1 := by linarith [hx.1, hy.2]
      have h2 : (-1 : ℝ) < m := by linarith [hx.2, hy.1]
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      obtain rfl : m = 0 := by omega
      simpa using hm.symm
    have htriple := D.isTransverse.2.2.2.2.2.2.1
    have e1 : p.1 = q.1 := by
      rcases htriple i i j _ (hP.subset_innerDomain (inner m1)) _
        (hP.subset_innerDomain (inner m3)) _ (hQ.subset_innerDomain (inner m4)) e eq' with
        h | h | h
      · exact mul_left_cancel₀ hBA (add_left_cancel (hsame hP.le_add_one m1 m3 h))
      · exact absurd h (hap _ m3 _ m4)
      · exact absurd h (hap _ m1 _ m4)
    have e2 : p.2 = q.2 := by
      rcases htriple j j i _ (hQ.subset_innerDomain (inner m2)) _
        (hQ.subset_innerDomain (inner m4)) _ (hP.subset_innerDomain (inner m3))
        (ep.symm.trans (e.trans eq')) eq'.symm with h | h | h
      · exact mul_left_cancel₀ hBA' (add_left_cancel (hsame hQ.le_add_one m2 m4 h))
      · obtain ⟨hji, m, hm⟩ := h
        exact absurd ⟨hji.symm, -m, by push_cast; linarith⟩ (hap _ m3 _ m4)
      · obtain ⟨hji, m, hm⟩ := h
        exact absurd ⟨hji.symm, -m, by push_cast; linarith⟩ (hap _ m3 _ m2)
    exact Prod.ext e1 e2
  · rintro _ ⟨⟨hx, s, hs, rfl⟩, t, ht, e⟩
    have hs' := hP.mem_Ioo_of_mem_crossingPoints hs hx
    have ht' := hQ.mem_Ioo_of_mem_crossingPoints ht (e ▸ hx)
    have e1 : A + (B - A) * ((s - A) / (B - A)) = s := by field_simp; ring
    have e2 : A' + (B' - A') * ((t - A') / (B' - A')) = t := by field_simp; ring
    refine ⟨((s - A) / (B - A), (t - A') / (B' - A')), (heq _).2 ⟨?_, ?_, ?_⟩, by simp only [e1]⟩
    · exact ⟨div_pos (by linarith [hs'.1]) (sub_pos.2 hP.lt),
        (div_lt_one (sub_pos.2 hP.lt)).2 (by linarith [hs'.2])⟩
    · exact ⟨div_pos (by linarith [ht'.1]) (sub_pos.2 hQ.lt),
        (div_lt_one (sub_pos.2 hQ.lt)).2 (by linarith [ht'.2])⟩
    · simp only [e1, e2, e]

lemma IsDiscPiece.continuousOn_pieceCoord (hφ : IsPlanarWindow S φ)
    (hP : D.IsDiscPiece φ r i A B) :
    ContinuousOn (pieceCoord φ r (D.curve i) A B) (Icc 0 1) := by
  have hinv : ContinuousOn (invFun φ) (range φ) := fun x ⟨z, hz⟩ =>
    hz ▸ (hφ.contMDiffAt_invFun z).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun σ : ℝ => invFun φ (D.curve i (A + (B - A) * σ))) (Icc 0 1) :=
    hinv.comp (((D.continuousOn_curve i).mono
      (hP.subset_innerDomain.trans (innerDomain_subset _))).comp (by fun_prop)
        (mapsTo_affine hP.lt)) fun σ hσ => hP.mapsTo_range (mapsTo_affine hP.lt hσ)
  exact (Complex.orthonormalBasisOneI.repr.symm.continuous.comp_continuousOn hc).const_smul r⁻¹

/-- The velocity of the coordinates of a piece. -/
lemma hasDerivAt_pieceCoord (hφ : IsPlanarWindow S φ) {x : ℝ}
    (hx : A + (B - A) * x ∈ innerDomain (D.isArc i))
    (hxr : D.curve i (A + (B - A) * x) ∈ range φ) :
    HasDerivAt (pieceCoord φ r (D.curve i) A B)
      (r⁻¹ • Complex.orthonormalBasisOneI.repr.symm
        ((B - A) • hφ.coords.differential (D.curve i (A + (B - A) * x))
          (curveVelocityWithin S (D.isArc i) (D.curve i) (A + (B - A) * x)))) x := by
  have h1 := (PlaneCoords.hasDerivWithinAt_comp (κ := hφ.coords) (D.isTransverse.2.1 i)
    (innerDomain_subset _ hx) hxr).hasDerivAt
    (mem_of_superset ((isOpen_innerDomain _).mem_nhds hx) (innerDomain_subset _))
  have h2 : HasDerivAt (fun σ => A + (B - A) * σ) (B - A) x :=
    (hasDerivAt_const_mul (B - A)).const_add A
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv : _ →L[ℝ] _)
  have h4 := (L.hasFDerivAt.comp_hasDerivAt x (h1.scomp x h2)).const_smul r⁻¹
  exact h4

/-- The velocities of two pieces at a meeting are independent. -/
theorem isTransversal_pieceCoord (hφ : IsPlanarWindow S φ) (hr : r ≠ 0)
    (hP : D.IsDiscPiece φ r i A B) (hQ : D.IsDiscPiece φ r j A' B')
    (hap : D.Apart i A B j A' B') :
    ChordParity.IsTransversal (pieceCoord φ r (D.curve i) A B)
      (pieceCoord φ r (D.curve j) A' B') := by
  intro σ hσ τ hτ e
  set L := Complex.orthonormalBasisOneI.repr.symm
  have ms := mapsTo_affine_Ioo hP.lt hσ
  have mt := mapsTo_affine_Ioo hQ.lt hτ
  replace e := L.injective (smul_right_injective ℂ (inv_ne_zero hr) e)
  obtain ⟨z, hz⟩ := hP.mapsTo_range (Ioo_subset_Icc_self ms)
  obtain ⟨w, hw⟩ := hQ.mapsTo_range (Ioo_subset_Icc_self mt)
  have epoint : D.curve i (A + (B - A) * σ) = D.curve j (A' + (B' - A') * τ) := by
    rw [← invFun_eq ⟨z, hz⟩, ← invFun_eq ⟨w, hw⟩, e]
  have hi := hP.subset_innerDomain (Ioo_subset_Icc_self ms)
  have hj := hQ.subset_innerDomain (Ioo_subset_Icc_self mt)
  have hli := (PlaneCoords.linearIndependent_iff (κ := hφ.coords) ⟨z, hz⟩ _ _).1
    (D.isTransverse.2.2.2.2.2.1 i j _ hi _ hj epoint (hap _ ms _ mt))
  refine ⟨_, _, hasDerivAt_pieceCoord hφ hi ⟨z, hz⟩, hasDerivAt_pieceCoord hφ hj ⟨w, hw⟩,
    fun h0 => ?_⟩
  rw [← epoint] at h0
  set v₁ := hφ.coords.differential (D.curve i (A + (B - A) * σ))
    (curveVelocityWithin S (D.isArc i) (D.curve i) (A + (B - A) * σ))
  set v₂ := hφ.coords.differential (D.curve i (A + (B - A) * σ))
    (curveVelocityWithin S (D.isArc j) (D.curve j) (A' + (B' - A') * τ))
  have hc₁ : r⁻¹ * (B - A) ≠ 0 := mul_ne_zero (inv_ne_zero hr) (sub_ne_zero.2 hP.lt.ne')
  have hc₂ : r⁻¹ * (B' - A') ≠ 0 := mul_ne_zero (inv_ne_zero hr) (sub_ne_zero.2 hQ.lt.ne')
  have hzero : (starRingEnd ℂ (L v₁) * L v₂).im = 0 := by
    rw [map_smul L (B - A) v₁, map_smul L (B' - A') v₂] at h0
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal] at h0
    rw [show ((r⁻¹ : ℝ) : ℂ) * (((B - A : ℝ) : ℂ) * starRingEnd ℂ (L v₁)) *
        (((r⁻¹ : ℝ) : ℂ) * (((B' - A' : ℝ) : ℂ) * L v₂)) =
        ((r⁻¹ * (B - A) * (r⁻¹ * (B' - A')) : ℝ) : ℂ) * (starRingEnd ℂ (L v₁) * L v₂) by
      push_cast; ring, Complex.im_ofReal_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hc₁ hc₂)
  -- parallel velocities
  have hv₁ : L v₁ ≠ 0 := fun h => (hli.ne_zero 0) (L.map_eq_zero_iff.1 h)
  have hreal : L v₂ = ((L v₂ / L v₁).re : ℂ) * L v₁ := by
    rw [show ((L v₂ / L v₁).re : ℂ) = L v₂ / L v₁ from Complex.ext (by simp) (by
      simp only [Complex.ofReal_im, Complex.div_im]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hzero
      rw [← sub_div, eq_comm, div_eq_zero_iff]
      exact .inl (by linarith)), div_mul_cancel₀ _ hv₁]
  rw [← Complex.real_smul, ← map_smul] at hreal
  exact one_ne_zero ((LinearIndependent.pair_iff.1 hli) (-(L v₂ / L v₁).re) 1
    (by rw [neg_smul, one_smul, neg_add_eq_zero]; exact (L.injective hreal).symm)).2

/-- The ends of two pieces from rim to rim that are apart are different points. -/
lemma IsDiscPiece.rim_ends_ne (hφ : IsPlanarWindow S φ) (hr : 0 ≤ r) (hD : D.IsRimTransverse φ r)
    (hP : D.IsDiscPiece φ r i A B) (hQ : D.IsDiscPiece φ r j A' B')
    (hap : D.Apart i A B j A' B')
    (hs : D.curve i A ∈ φ '' sphere 0 r ∧ D.curve i B ∈ φ '' sphere 0 r)
    (hs' : D.curve j A' ∈ φ '' sphere 0 r ∧ D.curve j B' ∈ φ '' sphere 0 r) {s t : ℝ}
    (hsm : s = A ∨ s = B) (htm : t = A' ∨ t = B') : D.curve i s ≠ D.curve j t := by
  intro e
  have hsI : s ∈ Icc A B := by rcases hsm with rfl | rfl <;> simp [hP.lt.le]
  have htI : t ∈ Icc A' B' := by rcases htm with rfl | rfl <;> simp [hQ.lt.le]
  have hrim : D.curve i s ∈ φ '' sphere 0 r := by rcases hsm with rfl | rfl; exacts [hs.1, hs.2]
  have hnot : D.curve i s ∉ D.crossingPoints := by
    obtain ⟨z, hz, ez⟩ := hrim
    exact ez ▸ hD.1 z hz
  obtain ⟨rfl, k, rfl⟩ : i = j ∧ ∃ k : ℤ, t = s + k := by
    by_contra hne
    exact hnot ⟨i, j, s, hP.subset_innerDomain hsI, t, hQ.subset_innerDomain htI, rfl, e.symm, hne⟩
  have hk : D.isArc i = true → k = 0 := fun hA => by
    have h1 := hP.subset_innerDomain hsI
    have h2 := hQ.subset_innerDomain htI
    rw [hA] at h1 h2
    have h3 : (k : ℝ) < 1 := by linarith [h1.1, h2.2]
    have h4 : (-1 : ℝ) < k := by linarith [h1.2, h2.1]
    have h3' : k < 1 := by exact_mod_cast h3
    have h4' : -1 < k := by exact_mod_cast h4
    omega
  have hQ₁ : D.IsDiscPiece φ r i (A' + (-k : ℤ)) (B' + (-k : ℤ)) :=
    hQ.add_int fun h => by simp [hk h]
  have ek := D.isTransverse.apply_add_int (i := i) (z := -k) fun h => by simp [hk h]
  have hint : D.IsDiscInterval φ r i (A' + (-k : ℤ)) (B' + (-k : ℤ)) :=
    ⟨hQ₁.lt, hQ₁.subset_innerDomain, hQ₁.mapsTo_ball, by rw [ek]; exact hs'.1,
      by rw [ek]; exact hs'.2⟩
  obtain ⟨p, -, hp⟩ := hD.existsUnique_isDiscInterval hφ hr (hP.subset_innerDomain hsI) hrim
  have e1 := hp (A, B) ⟨⟨hP.lt, hP.subset_innerDomain, hP.mapsTo_ball, hs⟩,
    hsm.imp Eq.symm Eq.symm⟩
  have e2 := hp (A' + (-k : ℤ), B' + (-k : ℤ)) ⟨hint, htm.imp (fun h => by push_cast; linarith)
    fun h => by push_cast; linarith⟩
  obtain ⟨eA, eB⟩ := Prod.mk.inj (e1.trans e2.symm)
  refine hap ((A + B) / 2) ⟨by linarith [hP.lt], by linarith [hP.lt]⟩ ((A' + B') / 2)
    ⟨by linarith [hQ.lt], by linarith [hQ.lt]⟩ ⟨rfl, k, ?_⟩
  push_cast at eA eB
  linarith

private lemma norm_pieceCoord_lt (hφ : IsPlanarWindow S φ) (hr : 0 < r) {c : ℝ → S.carrier}
    {σ : ℝ} (h : c (A + (B - A) * σ) ∈ φ '' ball 0 r) : ‖pieceCoord φ r c A B σ‖ < 1 := by
  obtain ⟨z, hz, e⟩ := h
  rw [pieceCoord, norm_discCoord hr.le, ← e, leftInverse_invFun hφ.2.1 z, div_lt_one hr]
  exact mem_ball_zero_iff.1 hz

private lemma norm_pieceCoord_eq (hφ : IsPlanarWindow S φ) (hr : 0 < r) {c : ℝ → S.carrier}
    {σ : ℝ} (h : c (A + (B - A) * σ) ∈ φ '' sphere 0 r) : ‖pieceCoord φ r c A B σ‖ = 1 := by
  obtain ⟨z, hz, e⟩ := h
  rw [pieceCoord, norm_discCoord hr.le, ← e, leftInverse_invFun hφ.2.1 z,
    mem_sphere_zero_iff_norm.1 hz, div_self hr.ne']

/-- A period of a loop inside meets another piece an even number of times. -/
theorem IsDiscPiece.even_ncard_inter_of_loop (hφ : IsPlanarWindow S φ) (hr : 0 < r)
    (hP : D.IsDiscPiece φ r i A B) (hQ : D.IsDiscPiece φ r j A' B')
    (hap : D.Apart i A B j A' B')
    (hl : D.isArc i = false ∧ B = A + 1 ∧ D.curve i A ∈ φ '' ball 0 r) :
    Even (D.crossingPoints ∩ D.curve i '' Icc A B ∩ D.curve j '' Icc A' B').ncard := by
  rw [ncard_inter_eq_meetings hr.ne' hP hQ hap]
  have hball : ∀ t ∈ Icc A B, D.curve i t ∈ φ '' ball 0 r := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h1
    · exact hl.2.2
    rcases ht.2.eq_or_lt with rfl | h2
    · rw [hl.2.1, D.isTransverse.periodic hl.1 A]; exact hl.2.2
    exact hP.mapsTo_ball ⟨h1, h2⟩
  have hinj : ∀ {p q : ℝ} {c c' : ℝ → S.carrier} {a b a' b' : ℝ},
      pieceCoord φ r c a b p = pieceCoord φ r c' a' b' q →
      c (a + (b - a) * p) ∈ range φ → c' (a' + (b' - a') * q) ∈ range φ →
      c (a + (b - a) * p) = c' (a' + (b' - a') * q) := fun e ⟨z, hz⟩ ⟨w, hw⟩ => by
    replace e := Complex.orthonormalBasisOneI.repr.symm.injective
      (smul_right_injective ℂ (inv_ne_zero hr.ne') e)
    rw [← invFun_eq ⟨z, hz⟩, ← invFun_eq ⟨w, hw⟩, e]
  -- a point of the cut is on no other piece
  have hcut : ∀ t ∈ Icc A' B', D.curve j t ≠ D.curve i A := fun t ht e => by
    refine hP.left_notMem ⟨i, j, A, hP.subset_innerDomain (left_mem_Icc.2 hP.lt.le), t,
      hQ.subset_innerDomain ht, rfl, e, ?_⟩
    rintro ⟨rfl, k, rfl⟩
    rcases eq_or_ne ((A + k)) A' with e' | e'
    · obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (sub_pos.2 hP.lt) (sub_pos.2 hQ.lt))
      have h1 := hδ'.trans_le (min_le_left _ _)
      have h2 := hδ'.trans_le (min_le_right _ _)
      exact hap (A + δ) ⟨by linarith, by linarith⟩ (A' + δ) ⟨by linarith, by linarith⟩
        ⟨rfl, k, by linarith⟩
    · obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (sub_pos.2 hP.lt)
        (sub_pos.2 (ht.1.lt_of_ne e'.symm)))
      have h1 := hδ'.trans_le (min_le_left _ _)
      have h2 := hδ'.trans_le (min_le_right _ _)
      exact hap (B - δ) ⟨by linarith, by linarith⟩ (A + k - δ) ⟨by linarith, by linarith [ht.2]⟩
        ⟨rfl, k - 1, by rw [hl.2.1]; push_cast; ring⟩
  refine ChordParity.even_ncard_meetings_of_closed (hP.continuousOn_pieceCoord hφ)
    (hQ.continuousOn_pieceCoord hφ) ?_ (fun t ht e => ?_) ?_
    (isTransversal_pieceCoord hφ hr.ne' hP hQ hap)
  · simp [pieceCoord, hl.2.1, D.isTransverse.periodic hl.1 A]
  · have := hinj e (hQ.mapsTo_range (mapsTo_affine hQ.lt ht))
      (by simpa using hP.mapsTo_range (left_mem_Icc.2 hP.lt.le))
    exact hcut _ (mapsTo_affine hQ.lt ht) (by simpa using this)
  rcases hQ.ends with ⟨h0, h1⟩ | ⟨hA', e', h0⟩
  · exact .inr ⟨norm_pieceCoord_eq hφ hr (by simpa using h0),
      norm_pieceCoord_eq hφ hr (by simpa using h1),
      fun σ hσ => norm_pieceCoord_lt hφ hr (hball _ (mapsTo_affine hP.lt hσ))⟩
  · refine .inl ⟨by simp [pieceCoord, e', D.isTransverse.periodic hA' A'], fun σ hσ e => ?_⟩
    have := hinj e (hP.mapsTo_range (mapsTo_affine hP.lt hσ))
      (by simpa using hQ.mapsTo_range (left_mem_Icc.2 hQ.lt.le))
    have hs := mapsTo_affine hP.lt hσ
    refine hQ.left_notMem ⟨j, i, A', hQ.subset_innerDomain (left_mem_Icc.2 hQ.lt.le), _,
      hP.subset_innerDomain hs, rfl, by simpa using this, ?_⟩
    rintro ⟨rfl, k, ek⟩
    -- two periods of one loop are never apart
    refine hap (A + Int.fract (A' + 1 / 2 - A)) ⟨?_, ?_⟩ (A' + 1 / 2)
      ⟨by linarith, by linarith⟩ ⟨rfl, ⌊A' + 1 / 2 - A⌋, by rw [Int.fract]; ring⟩
    · refine lt_add_of_pos_right _ ((Int.fract_nonneg _).lt_of_ne fun h => ?_)
      have h' : A' + 1 / 2 - A = (⌊A' + 1 / 2 - A⌋ : ℤ) := by
        rw [Int.fract] at h; linarith
      exact hap (A + 1 / 4) ⟨by linarith, by rw [hl.2.1]; linarith⟩ (A' + 3 / 4)
        ⟨by linarith, by linarith⟩ ⟨rfl, ⌊A' + 1 / 2 - A⌋, by linarith⟩
    · rw [hl.2.1]
      linarith [Int.fract_lt_one (A' + 1 / 2 - A)]

/-- **The parity of the common points of two pieces depends only on their ends.** -/
theorem IsDiscPiece.ncard_inter_mod_two (hφ : IsPlanarWindow S φ) (hr : 0 < r)
    (hD : D.IsRimTransverse φ r) {D' : CurveDiagram S} (hD' : D'.IsRimTransverse φ r)
    {i' j' : Fin D'.numCurves} {C E C' E' : ℝ}
    (hP : D.IsDiscPiece φ r i A B) (hQ : D.IsDiscPiece φ r j A' B')
    (hap : D.Apart i A B j A' B')
    (hP' : D'.IsDiscPiece φ r i' C E) (hQ' : D'.IsDiscPiece φ r j' C' E')
    (hap' : D'.Apart i' C E j' C' E')
    (e₁ : D.curve i A = D'.curve i' C) (e₂ : D.curve i B = D'.curve i' E)
    (e₃ : D.curve j A' = D'.curve j' C') (e₄ : D.curve j B' = D'.curve j' E') :
    (D.crossingPoints ∩ D.curve i '' Icc A B ∩ D.curve j '' Icc A' B').ncard % 2 =
      (D'.crossingPoints ∩ D'.curve i' '' Icc C E ∩ D'.curve j' '' Icc C' E').ncard % 2 := by
  have hdisj := disjoint_image_ball_sphere (r := r) hφ
  have hswap : ∀ {E₀ : CurveDiagram S} {k l : Fin E₀.numCurves} {a b a' b' : ℝ},
      E₀.Apart k a b l a' b' → E₀.Apart l a' b' k a b := fun h s hs t ht ⟨e, m, hm⟩ =>
    h t ht s hs ⟨e.symm, -m, by push_cast; linarith⟩
  rcases hP.ends with hsP | hlP
  swap
  · have hlP' : D'.isArc i' = false ∧ E = C + 1 ∧ D'.curve i' C ∈ φ '' ball 0 r :=
      hP'.ends.resolve_left fun h => hdisj.le_bot ⟨e₁ ▸ hlP.2.2, h.1⟩
    rw [Nat.even_iff.1 (hP.even_ncard_inter_of_loop hφ hr hQ hap hlP),
      Nat.even_iff.1 (hP'.even_ncard_inter_of_loop hφ hr hQ' hap' hlP')]
  rcases hQ.ends with hsQ | hlQ
  swap
  · have hlQ' : D'.isArc j' = false ∧ E' = C' + 1 ∧ D'.curve j' C' ∈ φ '' ball 0 r :=
      hQ'.ends.resolve_left fun h => hdisj.le_bot ⟨e₃ ▸ hlQ.2.2, h.1⟩
    rw [inter_right_comm, inter_right_comm D'.crossingPoints,
      Nat.even_iff.1 (hQ.even_ncard_inter_of_loop hφ hr hP (hswap hap) hlQ),
      Nat.even_iff.1 (hQ'.even_ncard_inter_of_loop hφ hr hP' (hswap hap') hlQ')]
  have hsP' : D'.curve i' C ∈ φ '' sphere 0 r ∧ D'.curve i' E ∈ φ '' sphere 0 r :=
    e₁ ▸ e₂ ▸ hsP
  have hsQ' : D'.curve j' C' ∈ φ '' sphere 0 r ∧ D'.curve j' E' ∈ φ '' sphere 0 r :=
    e₃ ▸ e₄ ▸ hsQ
  have hpair : ∀ {E₀ : CurveDiagram S} {k l : Fin E₀.numCurves} {a b a' b' : ℝ},
      E₀.IsRimTransverse φ r → E₀.IsDiscPiece φ r k a b → E₀.IsDiscPiece φ r l a' b' →
      E₀.Apart k a b l a' b' →
      (E₀.curve k a ∈ φ '' sphere 0 r ∧ E₀.curve k b ∈ φ '' sphere 0 r) →
      (E₀.curve l a' ∈ φ '' sphere 0 r ∧ E₀.curve l b' ∈ φ '' sphere 0 r) →
      ChordParity.IsChordPair (pieceCoord φ r (E₀.curve k) a b)
        (pieceCoord φ r (E₀.curve l) a' b') := by
    intro E₀ k l a b a' b' hE h h' ha hs hs'
    have hne : ∀ {s t : ℝ} {σ τ : ℝ}, s = a ∨ s = b → t = a' ∨ t = b' →
        a + (b - a) * σ = s → a' + (b' - a') * τ = t →
        pieceCoord φ r (E₀.curve k) a b σ ≠ pieceCoord φ r (E₀.curve l) a' b' τ :=
      fun {s t σ τ} hsm htm es et e => by
        replace e := Complex.orthonormalBasisOneI.repr.symm.injective
          (smul_right_injective ℂ (inv_ne_zero hr.ne') e)
        rw [es, et] at e
        have hsr : ∃ z, φ z = E₀.curve k s := h.mapsTo_range (by
          rcases hsm with rfl | rfl <;> simp [h.lt.le])
        have htr : ∃ z, φ z = E₀.curve l t := h'.mapsTo_range (by
          rcases htm with rfl | rfl <;> simp [h'.lt.le])
        exact h.rim_ends_ne hφ hr.le hE h' ha hs hs' hsm htm
          (by rw [← invFun_eq hsr, ← invFun_eq htr, e])
    exact
      { continuousOn_left := h.continuousOn_pieceCoord hφ
        continuousOn_right := h'.continuousOn_pieceCoord hφ
        norm_lt_left := fun σ hσ =>
          norm_pieceCoord_lt hφ hr (h.mapsTo_ball (mapsTo_affine_Ioo h.lt hσ))
        norm_lt_right := fun σ hσ =>
          norm_pieceCoord_lt hφ hr (h'.mapsTo_ball (mapsTo_affine_Ioo h'.lt hσ))
        norm_left := ⟨norm_pieceCoord_eq hφ hr (by simpa using hs.1),
          norm_pieceCoord_eq hφ hr (by simpa using hs.2)⟩
        norm_right := ⟨norm_pieceCoord_eq hφ hr (by simpa using hs'.1),
          norm_pieceCoord_eq hφ hr (by simpa using hs'.2)⟩
        ends_ne := ⟨hne (.inl rfl) (.inl rfl) (by ring) (by ring),
          hne (.inl rfl) (.inr rfl) (by ring) (by ring),
          hne (.inr rfl) (.inl rfl) (by ring) (by ring),
          hne (.inr rfl) (.inr rfl) (by ring) (by ring)⟩
        transversal := isTransversal_pieceCoord hφ hr.ne' h h' ha }
  rw [ncard_inter_eq_meetings hr.ne' hP hQ hap, ncard_inter_eq_meetings hr.ne' hP' hQ' hap']
  exact ChordParity.card_mod_two_eq (hpair hD hP hQ hap hsP hsQ)
    (hpair hD' hP' hQ' hap' hsP' hsQ') (by simp [pieceCoord, e₁]) (by simp [pieceCoord, e₂])
    (by simp [pieceCoord, e₃]) (by simp [pieceCoord, e₄])

end CurveDiagram

end Canon.MarkedSurface

end
