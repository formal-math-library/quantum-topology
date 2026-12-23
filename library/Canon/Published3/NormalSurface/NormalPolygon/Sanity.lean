/-
Tests for discs bounded by normal curves.
-/
import Canon.Lemmas.Links3.NormalSurface.NormalPolygon
import Canon.Lemmas.NormalSurface.Gluing.PieceTypes
import Canon.Published3.NormalSurface.NormalPolygon

/-!
# Tests for normal polygons

* `Published3.NormalSurface.IsNormalPolygon.three_le`: a normal curve has at least three arcs.
* `Published3.NormalSurface.IsNormalPolygon.encard_eq`: their number is the number of points on the
  edges of the tetrahedron.
* `Published3.NormalSurface.isNormalPolygon_of_isPieceOfType`: triangles, squares and octagons are
  bounded by normal curves.
-/

namespace Published3.NormalSurface

open Set Metric _root_.NormalSurface Surface

variable {n : ℕ} [NeZero n] {D : Set (stdSimplex ℝ (Fin 4))}

/-- A normal curve has at least three arcs. -/
theorem IsNormalPolygon.three_le (h : IsNormalPolygon n D) : 3 ≤ n := by
  obtain ⟨_, face, hP, hface⟩ := isNormalPolygon_iff.1 h
  by_contra! hn
  have := NeZero.ne n
  interval_cases n
  exacts [this rfl, hP.face_ne 0 rfl, hface 0 rfl]

/-- No normal curve has five arcs. -/
theorem IsNormalPolygon.ne_five (h : IsNormalPolygon n D) : n ≠ 5 := by
  obtain ⟨_, face, hP, hface⟩ := isNormalPolygon_iff.1 h
  rintro rfl
  exact (by decide : ∀ a b c d e : Fin 4, ¬(a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ e ≠ a ∧
    a ≠ c ∧ b ≠ d ∧ c ≠ e ∧ d ≠ a ∧ e ≠ b)) _ _ _ _ _ ⟨hP.face_ne 0, hP.face_ne 1, hP.face_ne 2,
      hP.face_ne 3, hP.face_ne 4, hface 0, hface 1, hface 2, hface 3, hface 4⟩

/-- **The length of a normal curve** is the number of its points on the edges. -/
theorem IsNormalPolygon.encard_eq (h : IsNormalPolygon n D) :
    {x ∈ D | ∃ i j, i ≠ j ∧ (x : Fin 4 → ℝ) i = 0 ∧ (x : Fin 4 → ℝ) j = 0}.encard = n := by
  obtain ⟨h, face, hP, -⟩ := isNormalPolygon_iff.1 h
  have hset : {x ∈ D | ∃ i j, i ≠ j ∧ (x : Fin 4 → ℝ) i = 0 ∧ (x : Fin 4 → ℝ) j = 0} =
      range fun l : Fin n => h (rim n ((l : ℕ) + (0 : ℝ))) := by
    ext x
    constructor
    · rintro ⟨hx, i, j, hij, hi, hj⟩
      exact hP.exists_corner hx hij hi hj
    · rintro ⟨l, rfl⟩
      refine ⟨hP.image_eq ▸ mem_image_of_mem h (rim_mem_closedBall _ _), face (l - 1), face l, ?_,
        (hP.start l _).2 (.inl rfl), (hP.start l _).2 (.inr rfl)⟩
      simpa using hP.face_ne (l - 1)
  rw [hset, ← image_univ, InjOn.encard_image, encard_univ]
  · simp
  · exact fun l _ m _ e => eq_of_rim_start
      (hP.injOn (rim_mem_closedBall _ _) (rim_mem_closedBall _ _) e)

/-- A disc bounded by a normal curve meets all faces of the tetrahedron but at most one. -/
theorem IsNormalPolygon.meets_faces (h : IsNormalPolygon n D) :
    ∃ a, ∀ i ≠ a, ∃ x ∈ D, (x : Fin 4 → ℝ) i = 0 := by
  obtain ⟨h, face, hP, hface⟩ := isNormalPolygon_iff.1 h
  have hmem : ∀ l, ∃ x ∈ D, (x : Fin 4 → ℝ) (face l) = 0 := fun l =>
    ⟨_, hP.image_eq ▸ mem_image_of_mem h (rim_mem_closedBall _ _), (hP.start l _).2 (.inr rfl)⟩
  obtain ⟨a, ha⟩ := (by decide : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
    ∃ a, ∀ m ≠ a, m = i ∨ m = j ∨ m = k) _ _ _ (hP.face_ne 0)
      (add_one_add_one (0 : Fin n) ▸ hP.face_ne (0 + 1)) (hface 0)
  refine ⟨a, fun i hi => ?_⟩
  rcases ha i hi with rfl | rfl | rfl <;> exact hmem _

/-- A disc bounded by a normal curve misses the vertices. -/
theorem IsNormalPolygon.vertex_notMem (h : IsNormalPolygon n D) (a : Fin 4) :
    (⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ : stdSimplex ℝ (Fin 4)) ∉ D := by
  obtain ⟨h, face, hP, -⟩ := isNormalPolygon_iff.1 h
  intro ha
  have h0 : ∀ i ≠ a, ((⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ : stdSimplex ℝ (Fin 4)) :
    Fin 4 → ℝ) i = 0 := fun i hi => Pi.single_eq_of_ne hi _
  obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := (by decide : ∀ a : Fin 4, ∃ i j k : Fin 4,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ a ∧ j ≠ a ∧ k ≠ a) a
  obtain ⟨l, e⟩ := hP.exists_corner ha hij (h0 i hi) (h0 j hj)
  have hl := hP.start l
  rw [e] at hl
  have h1 := (hl i).1 (h0 i hi)
  have h2 := (hl j).1 (h0 j hj)
  have h3 := (hl k).1 (h0 k hk)
  clear hl e
  grind

/-- A polygon piece is a normal polygon if none of its sides returns to the edge it came from. -/
private theorem isNormalPolygon_of {h : ℂ → stdSimplex ℝ (Fin 4)} {face : Fin n → Fin 4}
    (hP : IsPolygonPiece D h face)
    (hD : ∀ (a b : Fin 4) (p : ℝ → stdSimplex ℝ (Fin 4)), a ≠ b → Continuous p →
      (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ D ∧ (p t : Fin 4 → ℝ) b = 0) → (p 0 : Fin 4 → ℝ) a = 0 →
      (p 1 : Fin 4 → ℝ) a = 0 → p 0 = p 1) : IsNormalPolygon n D := by
  refine isNormalPolygon_iff.2 ⟨h, face, hP, fun l hl => ?_⟩
  have hc := hP.corner (l + 1)
  rw [add_one_add_one, ← hl] at hc
  have hs := hP.start (l + 1)
  rw [add_sub_cancel_right] at hs
  have h01 := hD (face l) (face (l + 1)) (fun t => h (rim n (((l + 1 : Fin n) : ℕ) + t)))
    (hP.face_ne l)
    (hP.continuousOn.comp_continuous ((continuous_rim n).comp (continuous_const.add continuous_id))
      fun t => rim_mem_closedBall _ _)
    (fun t ht => ⟨hP.image_eq ▸ mem_image_of_mem h (rim_mem_closedBall _ _),
      (eq_zero_iff_rim hP (rim_mem_closedBall _ _) _).2 ⟨l + 1, rfl, t, ht, rfl⟩⟩)
    ((hs _).2 (.inl rfl)) ((hc _).2 (.inr rfl))
  have hr := hP.injOn (rim_mem_closedBall _ _) (rim_mem_closedBall _ _) h01
  have h2 := rim_start (l + 1 + 1)
  rw [add_sub_cancel_right] at h2
  exact hP.face_ne (l + 1) (congrArg face (eq_of_rim_start (hr.trans h2.symm)))

/-- The sum over the four vertices in any order. -/
private theorem sum_perm (π : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ) :
    ∑ i, f i = f (π 0) + f (π 1) + f (π 2) + f (π 3) :=
  (Equiv.sum_comp π f).symm.trans (Fin.sum_univ_four _)

/-- A flat disc meets an edge at most once. -/
private theorem eq_of_affineValue {c : Fin 4 → ℝ} (hc : ∀ i, c i ≠ 0) {x y : stdSimplex ℝ (Fin 4)}
    (hx : affineValue c x = 0) (hy : affineValue c y = 0) {a b : Fin 4} (hab : a ≠ b)
    (hxa : (x : Fin 4 → ℝ) a = 0) (hxb : (x : Fin 4 → ℝ) b = 0) (hya : (y : Fin 4 → ℝ) a = 0)
    (hyb : (y : Fin 4 → ℝ) b = 0) : x = y := by
  obtain ⟨π, rfl, rfl⟩ := (by decide : ∀ a b : Fin 4, a ≠ b →
    ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 1 = b) a b hab
  have hx1 := (sum_perm π x).symm.trans x.2.2
  have hy1 := (sum_perm π y).symm.trans y.2.2
  rw [affineValue, sum_perm π] at hx hy
  rw [hxa, hxb] at hx1 hx
  rw [hya, hyb] at hy1 hy
  have h2 : (x : Fin 4 → ℝ) (π 2) = (y : Fin 4 → ℝ) (π 2) := by
    have h : (c (π 2) - c (π 3)) * ((x : Fin 4 → ℝ) (π 2) - (y : Fin 4 → ℝ) (π 2)) = 0 := by
      linear_combination hx - hy - c (π 3) * (hx1 - hy1)
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by linear_combination hx - c (π 3) * hx1 - (x : Fin 4 → ℝ) (π 2) * h) (hc (π 3))
    · exact sub_eq_zero.1 h
  have h3 : (x : Fin 4 → ℝ) (π 3) = (y : Fin 4 → ℝ) (π 3) := by linarith
  ext i
  obtain ⟨k, rfl⟩ := π.surjective i
  fin_cases k
  exacts [hxa.trans hya.symm, hxb.trans hyb.symm, h2, h3]

/-- The octagon may be read in another order of the vertices. -/
private theorem octagonValue_mul {s : Equiv.Perm (Fin 4)} (hs : s ∈ octagonSymmetries)
    (π : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    octagonValue (π * s) x = 0 ↔ octagonValue π x = 0 := by
  have h2 : octagonValue (π * s) x = octagonValue π x ∨
      octagonValue (π * s) x = -octagonValue π x := by
    simp only [octagonSymmetries, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (left; simp [octagonValue]; done)
        | (left; simp [octagonValue, Equiv.swap_apply_def]; ring1)
        | (right; simp [octagonValue, Equiv.swap_apply_def]; ring1)
  rcases h2 with e | e <;> simp [e]

/-- An arc of the octagon in a face does not return to the edge it came from. -/
private theorem eq_of_octagonValue {π : Equiv.Perm (Fin 4)} {q : ℝ → stdSimplex ℝ (Fin 4)}
    (hq : Continuous q) {a b : Fin 4} (hab : a ≠ b)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, octagonValue π (q t) = 0 ∧ (q t : Fin 4 → ℝ) b = 0)
    (h0 : (q 0 : Fin 4 → ℝ) a = 0) (h1 : (q 1 : Fin 4 → ℝ) a = 0) : q 0 = q 1 := by
  obtain ⟨s, hs, rfl, hb⟩ := (by decide : ∀ (π : Equiv.Perm (Fin 4)) (a b : Fin 4), a ≠ b →
    ∃ s ∈ octagonSymmetries, (π * s) 0 = a ∧ ((π * s) 1 = b ∨ (π * s) 2 = b)) π a b hab
  simp only [← octagonValue_mul hs π] at hmem
  generalize π * s = ρ at *
  have hsum := fun t => (sum_perm ρ (q t)).symm.trans (q t).2.2
  have hm0 := hmem 0 (by simp)
  have hm1 := hmem 1 (by simp)
  have hs0 := hsum 0
  have hs1 := hsum 1
  have hext : (∀ k, (q 0 : Fin 4 → ℝ) (ρ k) = (q 1 : Fin 4 → ℝ) (ρ k)) → q 0 = q 1 := fun h => by
    ext i
    obtain ⟨k, rfl⟩ := ρ.surjective i
    exact h k
  rcases hb with rfl | rfl
  · -- the edge is met twice, on either side of its middle, which no point of the face lies over
    simp only [octagonValue, h0, h1, hm0.2, hm1.2] at hm0 hm1 hs0 hs1
    set f : ℝ → ℝ := fun t => (q t : Fin 4 → ℝ) (ρ 2) - (q t : Fin 4 → ℝ) (ρ 3) with hf
    have hfc : Continuous f := by
      have := fun i => (continuous_apply i).comp (continuous_subtype_val.comp hq)
      exact (this (ρ 2)).sub (this (ρ 3))
    have h01 : (f 0 - f 1) * (f 0 + f 1) = 0 := by
      simp only [hf]
      linear_combination
        (((q 0 : Fin 4 → ℝ) (ρ 2) + (q 0 : Fin 4 → ℝ) (ρ 3) + 1) * hs0 -
          ((q 1 : Fin 4 → ℝ) (ρ 2) + (q 1 : Fin 4 → ℝ) (ρ 3) + 1) * hs1) / 5 -
            4 / 5 * (hm0.1 - hm1.1)
    rcases mul_eq_zero.1 h01 with h | h
    · refine hext fun k => ?_
      have h2 : (q 0 : Fin 4 → ℝ) (ρ 2) = (q 1 : Fin 4 → ℝ) (ρ 2) := by
        simp only [hf] at h
        linarith
      have h3 : (q 0 : Fin 4 → ℝ) (ρ 3) = (q 1 : Fin 4 → ℝ) (ρ 3) := by linarith
      fin_cases k
      exacts [h0.trans h1.symm, (hmem 0 (by simp)).2.trans (hmem 1 (by simp)).2.symm, h2, h3]
    · obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc (hfc.continuousOn (s := uIcc 0 1))
        (show (0 : ℝ) ∈ uIcc (f 0) (f 1) by
          rw [mem_uIcc]
          rcases le_total (f 0) 0 with h' | h'
          · exact .inl ⟨h', by linarith⟩
          · exact .inr ⟨by linarith, h'⟩)
      rw [uIcc_of_le zero_le_one] at ht
      have hm := hmem t ht
      have hst := hsum t
      simp only [octagonValue, hm.2] at hm hst
      rw [sub_eq_zero.1 hft] at hm hst
      nlinarith [hm.1, hst, sq_nonneg (2 * (q t : Fin 4 → ℝ) (ρ 0) - (q t : Fin 4 → ℝ) (ρ 3))]
  · have hb0 := hm0.2
    have hb1 := hm1.2
    simp only [octagonValue, h0, h1, hb0, hb1] at hm0 hm1 hs0 hs1
    have h2 : (q 0 : Fin 4 → ℝ) (ρ 1) = (q 1 : Fin 4 → ℝ) (ρ 1) := by
      linear_combination
        (hm0.1 + (1 - (q 0 : Fin 4 → ℝ) (ρ 1) + (q 0 : Fin 4 → ℝ) (ρ 3)) * hs0 -
          hm1.1 - (1 - (q 1 : Fin 4 → ℝ) (ρ 1) + (q 1 : Fin 4 → ℝ) (ρ 3)) * hs1) / 2
    have h3 : (q 0 : Fin 4 → ℝ) (ρ 3) = (q 1 : Fin 4 → ℝ) (ρ 3) := by linarith
    refine hext fun k => ?_
    fin_cases k
    exacts [h0.trans h1.symm, h2, hb0.trans hb1.symm, h3]

/-- **The pieces of the ten types** are bounded by normal curves: the four triangles by curves of
length three, the three squares by curves of length four, and the three octagons by curves of length
eight. -/
theorem isNormalPolygon_of_isPieceOfType {k : Fin 10} (hD : IsPieceOfType k D) :
    IsNormalPolygon (pieceSides k) D := by
  obtain ⟨h, face, hP⟩ := exists_piece_polygon hD
  refine isNormalPolygon_of hP fun a b p hab hp hmem h0 h1 => ?_
  have hz : ∀ {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}, IsFacePreserving φ →
      ∀ {y : stdSimplex ℝ (Fin 4)} {i}, (y : Fin 4 → ℝ) i = 0 → (φ.symm y : Fin 4 → ℝ) i = 0 :=
    fun {φ} hφ {y i} h => (hφ _ i).1 (by rwa [φ.apply_symm_apply])
  have h0m := hmem 0 (by simp)
  have h1m := hmem 1 (by simp)
  have hflat : ∀ {P : Finset (Fin 4)}, IsDiscSeparating P D → p 0 = p 1 := by
    rintro P ⟨φ, c, hφ, hneg, hpos, rfl⟩
    rw [φ.image_eq_preimage_symm] at h0m h1m
    exact φ.symm.injective (eq_of_affineValue
      (fun i => if h : i ∈ P then (hneg i h).ne else (hpos i h).ne') h0m.1 h1m.1 hab (hz hφ h0)
      (hz hφ h0m.2) (hz hφ h1) (hz hφ h1m.2))
  have hoct : ∀ {π : Equiv.Perm (Fin 4)}, IsOctagonOfType π D → p 0 = p 1 := by
    rintro π ⟨φ, hφ, rfl⟩
    rw [φ.image_eq_preimage_symm] at hmem
    exact φ.symm.injective (eq_of_octagonValue (φ.symm.continuous.comp hp) hab
      (fun t ht => ⟨(hmem t ht).1, hz hφ (hmem t ht).2⟩) (hz hφ h0) (hz hφ h1))
  fin_cases k
  exacts [hflat hD, hflat hD, hflat hD, hflat hD, hflat hD, hflat hD, hflat hD, hoct hD, hoct hD,
    hoct hD]

end Published3.NormalSurface
