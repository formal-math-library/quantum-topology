/-
Tests of the normal arcs.
-/
import Canon.Lemmas.Links3.NormalSurface.CornerArc
import Canon.Published3.NormalSurface.CornerArc

/-!
# Tests of the normal arcs

Planes that separate a corner of a face from the other two cut the face in normal arcs, and there
are curved normal arcs. A normal curve meets every edge in as many points as there are arcs at its
two ends. -/

namespace Published3

/-- A plane that separates the corner `b` of a face from the other two cuts the face in a normal arc
at `b`. -/
theorem isCornerArc_plane {a b : Fin 4} (hab : b ≠ a) {v : Fin 4 → ℝ} (hb : v b < 0)
    (hv : ∀ i, i ≠ a → i ≠ b → 0 < v i) : IsCornerArc a b
      {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) a = 0 ∧ NormalSurface.affineValue v x = 0} :=
  isCornerArc_of_affine hab hb hv

/-- An embedded path in a face between inner points of two different sides, which runs otherwise
through the inside of the face, is a normal arc: it cuts off the common corner of the two sides. -/
theorem exists_isCornerArc_range {a i j : Fin 4} (hi : i ≠ a) (hj : j ≠ a) (hij : i ≠ j)
    {γ : C(unitInterval, stdSimplex ℝ (Fin 4))} (hγ : Function.Injective γ)
    (h0 : ∀ k, (γ 0 : Fin 4 → ℝ) k = 0 ↔ k = a ∨ k = i)
    (h1 : ∀ k, (γ 1 : Fin 4 → ℝ) k = 0 ↔ k = a ∨ k = j)
    (ht : ∀ t ∈ Set.Ioo 0 1, ∀ k, (γ t : Fin 4 → ℝ) k = 0 ↔ k = a) :
    ∃ b, b ≠ i ∧ b ≠ j ∧ IsCornerArc a b (Set.range γ) := by
  obtain ⟨b, hbi, hbj, h⟩ : ∃ b, b ≠ i ∧ b ≠ j ∧ [a, b, j, i].Nodup := by
    clear h0 h1 ht
    revert a i j
    decide
  exact ⟨b, hbi, hbj, isCornerArc_iff_exists_path.2 ⟨j, i, h, γ, hγ, rfl, h0, h1, ht⟩⟩

/-- **Three types.**  Every normal arc of a face cuts off exactly one corner. -/
theorem existsUnique_isCornerArc (a : Fin 4) {A : Set (stdSimplex ℝ (Fin 3))}
    (hA : Published2.NormalArc.IsNormalArc A) :
    ∃! b, IsCornerArc a b (stdSimplex.map a.succAbove '' A) := by
  obtain ⟨γ, hγ, rfl, hb, i, j, hij, hi, hj⟩ := id hA
  obtain ⟨k, hki, hkj, hk⟩ : ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l ≠ i → l ≠ j → l = k := by
    clear * - hij; revert i j; decide
  refine ⟨a.succAbove k, ⟨⟨_, hA, rfl⟩, ?_⟩, fun b ⟨_, h⟩ => ?_⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ h
    rw [map_succAbove_apply] at h
    rcases (hb t).1 ⟨k, h⟩ with rfl | rfl
    exacts [hki ((hi k).1 h), hkj ((hj k).1 h)]
  · have h' (t) := h _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove a b with rfl | ⟨l, rfl⟩
    · exact (h' 0 (map_succAbove_self _ _)).elim
    · simp only [map_succAbove_apply] at h'
      rw [hk l (fun e => h' 0 ((hi l).2 e)) fun e => h' 1 ((hj l).2 e)]

/-- The points of the face `0` with three quarters of their weight at the corner `1` are an arc that
cuts off this corner. -/
theorem isCornerArc_height : IsCornerArc 0 1
    {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) 0 = 0 ∧ (x : Fin 4 → ℝ) 1 = 3 / 4} :=
  isCornerArc_weight (by decide) (by norm_num)

/-- They do not cut off another corner. -/
theorem not_isCornerArc_height : ¬IsCornerArc 0 2
    {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) 0 = 0 ∧ (x : Fin 4 → ℝ) 1 = 3 / 4} := fun h => by
  obtain ⟨x, ⟨⟨-, hx⟩, hx'⟩, -⟩ := h.existsUnique (d := 1) (by decide) (by decide)
  rw [hx] at hx'
  norm_num at hx'

/-- Normal arcs may be curved: here is one which is not convex. -/
theorem exists_isCornerArc_not_convex : ∃ E : Set (stdSimplex ℝ (Fin 4)), IsCornerArc 0 1 E ∧
    ¬Convex ℝ ((fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ)) '' E) := by
  let w (t : ℝ) : ℝ := (1 + t * (1 - t)) / 4
  have hw (t : unitInterval) : 0 < w t ∧ w t < 1 := by
    have := mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)
    constructor <;> simp only [w] <;> nlinarith [t.2.1, t.2.2]
  have hmem (t : unitInterval) : ![0, 1 - w t, w t * (1 - t), w t * t] ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      exacts [le_rfl, sub_nonneg.2 (hw t).2.le, mul_nonneg (hw t).1.le (sub_nonneg.2 t.2.2),
        mul_nonneg (hw t).1.le t.2.1]
    · rw [Fin.sum_univ_four]
      change 0 + (1 - w t) + w t * (1 - t) + w t * t = 1
      ring
  let γ : C(unitInterval, stdSimplex ℝ (Fin 4)) := ⟨fun t => ⟨_, hmem t⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp [w] <;> fun_prop⟩
  have h1 (t) : (γ t : Fin 4 → ℝ) 1 = 1 - w t := rfl
  have h2 (t) : (γ t : Fin 4 → ℝ) 2 = w t * (1 - t) := rfl
  have h3 (t) : (γ t : Fin 4 → ℝ) 3 = w t * t := rfl
  have h (t) (i : Fin 4) : (γ t : Fin 4 → ℝ) i = 0 ↔ i = 0 ∨ i = 2 ∧ t = 1 ∨ i = 3 ∧ t = 0 := by
    fin_cases i
    · exact iff_of_true rfl (.inl rfl)
    · exact iff_of_false (sub_pos.2 (hw t).2).ne' (by simp)
    · exact (mul_eq_zero_iff_left (hw t).1.ne').trans (by rw [sub_eq_zero]; simp [eq_comm])
    · exact (mul_eq_zero_iff_left (hw t).1.ne').trans (by simp)
  refine ⟨Set.range γ, isCornerArc_iff_exists_path.2 ⟨2, 3, by decide, γ, fun s t e => ?_, rfl,
    fun i => by simp [h], fun i => by simp [h], fun t ht i => by simp [h, ht.1.ne', ht.2.ne]⟩,
    fun hconv => ?_⟩
  · have e1 : (γ s : Fin 4 → ℝ) 1 = (γ t : Fin 4 → ℝ) 1 := by rw [e]
    have e3 : (γ s : Fin 4 → ℝ) 3 = (γ t : Fin 4 → ℝ) 3 := by rw [e]
    rw [h1, h1, sub_right_inj] at e1
    rw [h3, h3, e1] at e3
    exact Subtype.ext (mul_left_cancel₀ (hw t).1.ne' e3)
  · -- the middle of the segment between the ends is not on the arc
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hconv ⟨_, ⟨0, rfl⟩, rfl⟩ ⟨_, ⟨1, rfl⟩, rfl⟩
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have e1 := congr_fun ht 1
    have e3 := congr_fun ht 3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h3] at e1 e3
    norm_num [w] at e1 e3
    have e2 : (1 + (t : ℝ) * (1 - t)) / 4 = 1 / 4 := by linarith
    rw [e2] at e3
    norm_num [show (t : ℝ) = 1 / 2 by linarith] at e2

/-- A normal arc lies in the face. -/
theorem isCornerArc_eq_zero {a b : Fin 4} {E : Set (stdSimplex ℝ (Fin 4))} (h : IsCornerArc a b E)
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ E) : (x : Fin 4 → ℝ) a = 0 := by
  obtain ⟨c, d, h, γ, -, rfl, h0, h1, ht⟩ := isCornerArc_iff_exists_path.1 h
  obtain ⟨t, rfl⟩ := hx
  rcases eq_zero_or_eq_one_or_mem_Ioo t with rfl | rfl | h'
  exacts [(h0 a).2 (.inl rfl), (h1 a).2 (.inl rfl), (ht t h' a).2 rfl]

/-- A normal arc misses the vertices. -/
theorem isCornerArc_ne_one {a b : Fin 4} {E : Set (stdSimplex ℝ (Fin 4))} (h : IsCornerArc a b E)
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ E) (i : Fin 4) : (x : Fin 4 → ℝ) i ≠ 1 := fun hi => by
  have hj (j : Fin 4) (hj : j ≠ i) : (x : Fin 4 → ℝ) j = 0 := by
    have : (x : Fin 4 → ℝ) i + (x : Fin 4 → ℝ) j ≤ 1 := (Finset.add_le_sum
      (fun i _ => x.2.1 i) (Finset.mem_univ i) (Finset.mem_univ j) hj.symm).trans_eq x.2.2
    exact le_antisymm (by linarith) (x.2.1 j)
  obtain ⟨c, d, h, γ, -, rfl, h0, h1, ht⟩ := isCornerArc_iff_exists_path.1 h
  obtain ⟨t, rfl⟩ := hx
  have key : ∃ e, ∀ j, j ≠ i → j = a ∨ j = e := by
    rcases eq_zero_or_eq_one_or_mem_Ioo t with rfl | rfl | h'
    exacts [⟨d, fun j h => (h0 j).1 (hj j h)⟩, ⟨c, fun j h => (h1 j).1 (hj j h)⟩,
      ⟨a, fun j h => .inl ((ht t h' j).1 (hj j h))⟩]
  exact absurd key (by clear * -; revert a i; decide)

/-- There are normal curves with any numbers of arcs at the corners of the face. -/
theorem exists_layout (a : Fin 4) (n : Fin 4 → ℕ) : ∃ E, IsArcLayout a n E :=
  exists_isArcLayout a n

/-- A normal curve meets the edge opposite the corner `d` of the face in as many points as it has
arcs at the two ends of this edge. -/
theorem ncard_edge {a d : Fin 4} {n : Fin 4 → ℕ}
    {E : (b : Fin 4) → Fin (n b) → Set (stdSimplex ℝ (Fin 4))} (h : IsArcLayout a n E)
    (hd : d ≠ a) :
    {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) d = 0 ∧ ∃ b, b ≠ a ∧ ∃ k, x ∈ E b k}.ncard =
      ∑ b with b ≠ a ∧ b ≠ d, n b :=
  h.ncard_edge hd

/-- Two arcs at the corner `1` are numbered outwards: the one at the height `5/6` comes before the
one at the height `4/6`. -/
theorem isArcLayout_two : IsArcLayout 0 (fun b => if b = 1 then 2 else 0) fun b k =>
    {x | (x : Fin 4 → ℝ) 0 = 0 ∧ (x : Fin 4 → ℝ) b = (5 - k) / 6} := by
  refine isArcLayout_of_heights 0 (θ := fun b k => (5 - k) / 6) (fun b k => ?_) fun b k l h => ?_
  · have hk : (k : ℕ) ≤ 1 := by have := k.2; split_ifs at this <;> omega
    have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  · have : (k : ℝ) < l := by exact_mod_cast h
    linarith

/-- In the opposite order these arcs are not a layout. -/
theorem not_isArcLayout_two : ¬IsArcLayout 0 (fun b => if b = 1 then 2 else 0) fun b k =>
    {x | (x : Fin 4 → ℝ) 0 = 0 ∧ (x : Fin 4 → ℝ) b = (4 + k) / 6} := fun h => by
  obtain ⟨x, ⟨hx, hx2⟩, -⟩ := (h.isCornerArc 1 (by decide) ⟨0, by decide⟩).existsUnique
    (d := 2) (by decide) (by decide)
  obtain ⟨y, ⟨hy, hy2⟩, -⟩ := (h.isCornerArc 1 (by decide) ⟨1, by decide⟩).existsUnique
    (d := 2) (by decide) (by decide)
  have := h.outward 1 2 (by decide) (by decide) (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) x hx y hy hx2 hy2
  rw [hx.2, hy.2] at this
  norm_num at this

end Published3
