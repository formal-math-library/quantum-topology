/-
Drawings of graphs in the plane and their cut points.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.DiagramShear

/-!
# Drawings

A drawing consists of straight segments in the plane, high or low, with heights over them; they
meet at common ends or cross in pairs.  Cut at the crossings it gives the edges of a diagram.

## Main definitions and results

* `HandleCalculus.Shadow.Drawing`, `HandleCalculus.Shadow.Drawing.IsValid`: drawings.
* `HandleCalculus.Shadow.Drawing.Consec`: consecutive cut parameters.
* `HandleCalculus.Shadow.Drawing.IsValid.exists_lift`: heights of cut points with opposite signs
  at the crossings.
-/

noncomputable section

open Set Function

namespace HandleCalculus.Shadow

/-- Segments in the plane over a rectangle, high or low, with a height at their points. -/
structure Drawing (ι : Type*) where
  /-- Half the width of the rectangle. -/
  σ : ℝ
  /-- Half its depth. -/
  ρ : ℝ
  /-- The first end. -/
  fst : ι → ℝ × ℝ
  /-- The other end. -/
  lst : ι → ℝ × ℝ
  /-- Whether the segment is high. -/
  high : ι → Bool
  /-- The height over a point of the segment. -/
  height : ι → ℝ × ℝ → ℝ

namespace Drawing

variable {ι : Type*} {D : Drawing ι} {i j : ι} {x : ℝ × ℝ} {s t t' : ℝ}

/-- The segment. -/
def seg (D : Drawing ι) (i : ι) : Set (ℝ × ℝ) := segment ℝ (D.fst i) (D.lst i)

/-- The ends of the segment. -/
def ends (D : Drawing ι) (i : ι) : Set (ℝ × ℝ) := {D.fst i, D.lst i}

/-- The point of the segment with a parameter. -/
def point (D : Drawing ι) (i : ι) (t : ℝ) : ℝ × ℝ := D.fst i + t • (D.lst i - D.fst i)

/-- The conditions on a drawing: segments meet in points, that are ends of both or crossings of two;
ends are on the lower side of the rectangle, each of one low segment, or inside, each of two
segments or of three high ones; the heights agree at common ends and differ at crossings. -/
structure IsValid (D : Drawing ι) : Prop where
  σ_pos : 0 < D.σ
  ρ_pos : 0 < D.ρ
  fst_ne_lst : ∀ i, D.fst i ≠ D.lst i
  meet : ∀ i j, i ≠ j → (D.seg i ∩ D.seg j).Subsingleton
  mem_ends : ∀ i j, ∀ x ∈ D.ends i, x ∈ D.seg j → x ∈ D.ends j
  pair : ∀ i j k, ∀ x ∈ D.seg i, x ∉ D.ends i → x ∈ D.seg j → x ∈ D.seg k → i ≠ j → i ≠ k → j = k
  bound : ∀ i, ∀ x ∈ D.ends i, |x.1| < D.σ ∧ -D.ρ ≤ x.2 ∧ x.2 < D.ρ
  not_both : ∀ i, ¬ ((D.fst i).2 = -D.ρ ∧ (D.lst i).2 = -D.ρ)
  rim : ∀ i, ∀ x ∈ D.ends i, x.2 = -D.ρ → D.high i = false ∧ ∀ j, x ∈ D.seg j → j = i
  valence : ∀ i, ∀ x ∈ D.ends i, x.2 ≠ -D.ρ →
    (∃ i', i' ≠ i ∧ ∀ j, x ∈ D.seg j ↔ j = i ∨ j = i') ∨
      ∃ i' i'', i' ≠ i ∧ i'' ≠ i ∧ i' ≠ i'' ∧ D.high i = true ∧ D.high i' = true ∧
        D.high i'' = true ∧ ∀ j, x ∈ D.seg j ↔ j = i ∨ j = i' ∨ j = i''
  abs_height : ∀ i, ∀ x ∈ D.seg i, |D.height i x| < 1
  height_end : ∀ i j, ∀ x ∈ D.ends i, x ∈ D.ends j → D.height i x = D.height j x
  height_cross : ∀ i j, i ≠ j → ∀ x ∈ D.seg i, x ∈ D.seg j → x ∉ D.ends i →
    D.height i x ≠ D.height j x
  height_high : ∀ i, D.high i = true → ∀ t ∈ Icc (0 : ℝ) 1,
    D.height i (D.point i t) =
      D.height i (D.fst i) + t * (D.height i (D.lst i) - D.height i (D.fst i))

@[simp] theorem point_zero : D.point i 0 = D.fst i := by simp [point]

@[simp] theorem point_one : D.point i 1 = D.lst i := by simp [point]

/-- The segment by its parameters. -/
theorem mem_seg_iff : x ∈ D.seg i ↔ ∃ t ∈ Icc (0 : ℝ) 1, D.point i t = x := by
  rw [seg, segment_eq_image']
  exact Iff.rfl

/-- The ends are in the segment. -/
theorem mem_seg_of_mem_ends (h : x ∈ D.ends i) : x ∈ D.seg i := by
  rcases h with rfl | rfl
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- Parameters are determined by points. -/
theorem IsValid.point_injective (hD : D.IsValid) (i : ι) : Injective (D.point i) := fun s t h => by
  have : (s - t) • (D.lst i - D.fst i) = 0 := by
    simp only [point, add_right_inj] at h
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 this with h0 | h0
  · linarith
  · exact absurd (sub_eq_zero.1 h0).symm (hD.fst_ne_lst i)

/-- The ends by their parameters. -/
theorem IsValid.point_mem_ends_iff (hD : D.IsValid) :
    D.point i t ∈ D.ends i ↔ t = 0 ∨ t = 1 := by
  rw [ends, mem_insert_iff, mem_singleton_iff, ← point_zero (D := D) (i := i),
    ← point_one (D := D) (i := i), (hD.point_injective i).eq_iff, (hD.point_injective i).eq_iff]

/-- A parameter of an end or of a crossing. -/
def IsCut (D : Drawing ι) (i : ι) (t : ℝ) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧ (t = 0 ∨ t = 1 ∨ ∃ j, j ≠ i ∧ D.point i t ∈ D.seg j)

/-- Consecutive cut parameters. -/
def Consec (D : Drawing ι) (i : ι) (t t' : ℝ) : Prop :=
  D.IsCut i t ∧ D.IsCut i t' ∧ t < t' ∧ ∀ s, D.IsCut i s → s ≤ t ∨ t' ≤ s

theorem isCut_zero : D.IsCut i 0 := ⟨by simp, Or.inl rfl⟩

theorem isCut_one : D.IsCut i 1 := ⟨by simp, Or.inr (Or.inl rfl)⟩

/-- The point of a cut parameter. -/
theorem IsCut.mem_seg (h : D.IsCut i t) : D.point i t ∈ D.seg i := mem_seg_iff.2 ⟨t, h.1, rfl⟩

/-- A cut parameter next to another one is unique. -/
theorem Consec.eq_right (h : D.Consec i t s) (h' : D.Consec i t t') : s = t' := by
  rcases h.2.2.2 t' h'.2.1 with a | a
  · linarith [h'.2.2.1]
  · rcases h'.2.2.2 s h.2.1 with b | b
    · linarith [h.2.2.1]
    · linarith

/-- A cut parameter next before another one is unique. -/
theorem Consec.eq_left (h : D.Consec i s t') (h' : D.Consec i t t') : s = t := by
  rcases h.2.2.2 t h'.1 with a | a
  · rcases h'.2.2.2 s h.1 with b | b
    · linarith
    · linarith [h.2.2.1]
  · linarith [h'.2.2.1]

/-- A cut parameter in a closed interval between consecutive ones is one of them. -/
theorem Consec.eq_of_isCut (h : D.Consec i t t') (hs : s ∈ Icc t t') (hc : D.IsCut i s) :
    s = t ∨ s = t' := by
  rcases h.2.2.2 s hc with a | a
  · exact Or.inl (le_antisymm a hs.1)
  · exact Or.inr (le_antisymm hs.2 a)

/-- Consecutive parameters are in the unit interval. -/
theorem Consec.mem_Icc (h : D.Consec i t t') (hs : s ∈ Icc t t') : s ∈ Icc (0 : ℝ) 1 :=
  ⟨h.1.1.1.trans hs.1, hs.2.trans h.2.1.1.2⟩

variable [Fintype ι]

/-- There are finitely many cut parameters. -/
theorem IsValid.finite_isCut (hD : D.IsValid) (i : ι) : {t | D.IsCut i t}.Finite := by
  classical
  refine (((Set.finite_singleton (0 : ℝ)).union (Set.finite_singleton 1)).union
    (Set.finite_iUnion fun j : {j // j ≠ i} =>
      (((hD.meet i j (Ne.symm j.2)).finite).preimage (hD.point_injective i).injOn))).subset ?_
  rintro t ⟨ht, rfl | rfl | ⟨j, hj, hm⟩⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, mem_seg_iff.2 ⟨t, ht, rfl⟩, hm⟩)

/-- The next cut parameter. -/
theorem IsValid.exists_consec_right (hD : D.IsValid) (ht : D.IsCut i t) (h1 : t < 1) :
    ∃ t', D.Consec i t t' := by
  obtain ⟨t', ⟨hc, hlt⟩, hmin⟩ := Set.exists_min_image _ id
    ((hD.finite_isCut i).inter_of_left (Ioi t)) ⟨1, isCut_one, h1⟩
  exact ⟨t', ht, hc, hlt, fun s hs => (le_or_gt s t).imp id fun h => hmin s ⟨hs, h⟩⟩

/-- The cut parameter before. -/
theorem IsValid.exists_consec_left (hD : D.IsValid) (ht : D.IsCut i t) (h0 : 0 < t) :
    ∃ t', D.Consec i t' t := by
  obtain ⟨t', ⟨hc, hlt⟩, hmax⟩ := Set.exists_max_image _ id
    ((hD.finite_isCut i).inter_of_left (Iio t)) ⟨0, isCut_zero, h0⟩
  exact ⟨t', hc, ht, hlt, fun s hs => (le_or_gt t s).symm.imp (fun h => hmax s ⟨hs, h⟩) id⟩

/-- Consecutive parameters cover the unit interval. -/
theorem IsValid.exists_consec_mem (hD : D.IsValid) (i : ι) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ t t', D.Consec i t t' ∧ s ∈ Icc t t' := by
  rcases hs.2.eq_or_lt with rfl | h1
  · obtain ⟨t, ht⟩ := hD.exists_consec_left (i := i) isCut_one one_pos
    exact ⟨t, 1, ht, ht.2.2.1.le, le_rfl⟩
  obtain ⟨t, ⟨hc, hle⟩, hmax⟩ := Set.exists_max_image _ id
    ((hD.finite_isCut i).inter_of_left (Iic s)) ⟨0, isCut_zero, hs.1⟩
  obtain ⟨t', ht'⟩ := hD.exists_consec_right hc (lt_of_le_of_lt hle h1)
  refine ⟨t, t', ht', hle, le_of_not_gt fun h => ?_⟩
  linarith [show t' ≤ t from hmax t' ⟨ht'.2.1, h.le⟩, ht'.2.2.1]

/-- At an end of a segment just one of its pieces begins. -/
theorem IsValid.exists_other (hD : D.IsValid) (hx : x ∈ D.ends i) :
    ∃ w, D.point i w ≠ x ∧
      (∀ t t', D.Consec i t t' → (D.point i t = x → t' = w) ∧ (D.point i t' = x → t = w)) ∧
      ∃ t t', D.Consec i t t' ∧ ((D.point i t = x ∧ t' = w) ∨ (D.point i t' = x ∧ t = w)) := by
  have hinj := hD.point_injective i
  rcases hx with rfl | rfl
  · obtain ⟨w, hw⟩ := hD.exists_consec_right (i := i) isCut_zero one_pos
    refine ⟨w, fun e => hw.2.2.1.ne' (hinj (by simpa using e)), fun t t' h => ⟨fun e => ?_,
      fun e => ?_⟩, 0, w, hw, Or.inl ⟨point_zero, rfl⟩⟩
    · obtain rfl : t = 0 := hinj (by simpa using e)
      exact h.eq_right hw
    · obtain rfl : t' = 0 := hinj (by simpa using e)
      linarith [h.2.2.1, h.1.1.1]
  · obtain ⟨w, hw⟩ := hD.exists_consec_left (i := i) isCut_one one_pos
    refine ⟨w, fun e => hw.2.2.1.ne (hinj (by simpa using e)), fun t t' h => ⟨fun e => ?_,
      fun e => ?_⟩, w, 1, hw, Or.inr ⟨point_one, rfl⟩⟩
    · obtain rfl : t = 1 := hinj (by simpa using e)
      linarith [h.2.2.1, h.2.1.1.2]
    · obtain rfl : t' = 1 := hinj (by simpa using e)
      exact h.eq_left hw

omit [Fintype ι] in
/-- A crossing inside a segment is shared with exactly one other segment. -/
theorem IsValid.exists_partner (hD : D.IsValid) (hc : D.IsCut i t) (hx : D.point i t ∉ D.ends i) :
    ∃ j, j ≠ i ∧ (∀ k, D.point i t ∈ D.seg k ↔ k = i ∨ k = j) ∧
      ∀ k, D.point i t ∉ D.ends k := by
  obtain ⟨ht, rfl | rfl | ⟨j, hj, hm⟩⟩ := hc
  · simp [ends] at hx
  · simp [ends] at hx
  have hseg : D.point i t ∈ D.seg i := mem_seg_iff.2 ⟨t, ht, rfl⟩
  refine ⟨j, hj, fun k => ⟨fun hk => ?_, ?_⟩, fun k hk => hx (hD.mem_ends k i _ hk hseg)⟩
  · by_cases hki : k = i
    · exact Or.inl hki
    · exact Or.inr (hD.pair i j k _ hseg hx hm hk (Ne.symm hj) (Ne.symm hki)).symm
  · rintro (rfl | rfl)
    exacts [hseg, hm]

/-- The set of cut points. -/
def cutPoints (D : Drawing ι) : Set (ℝ × ℝ) := ⋃ i, D.point i '' {t | D.IsCut i t}

/-- There are finitely many cut points. -/
theorem IsValid.finite_cutPoints (hD : D.IsValid) : D.cutPoints.Finite :=
  Set.finite_iUnion fun i => (hD.finite_isCut i).image _

/-- Heights over the cut points: one small positive number at the ends and opposite numbers at
the crossings, obtained from those of the drawing by subtracting a function of the point. -/
theorem IsValid.exists_lift (hD : D.IsValid) :
    ∃ (g : ℝ × ℝ → ℝ) (c : ℝ), 0 < c ∧ (∀ x ∈ D.cutPoints, |g x| < 1) ∧
      (∀ i, ∀ x ∈ D.ends i, D.height i x - g x = c) ∧
      ∀ i j, i ≠ j → ∀ x, x ∈ D.seg i → x ∈ D.seg j → x ∉ D.ends i →
        (D.height i x - g x) + (D.height j x - g x) = 0 ∧ D.height i x - g x ≠ 0 := by
  classical
  have hfin : (⋃ i, (fun x => |D.height i x|) '' D.ends i).Finite :=
    Set.finite_iUnion fun i => ((finite_singleton _).insert _).image _
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, M < 1 ∧ ∀ i, ∀ x ∈ D.ends i, |D.height i x| ≤ M := by
    rcases (⋃ i, (fun x => |D.height i x|) '' D.ends i).eq_empty_or_nonempty with h | h
    · refine ⟨0, one_pos, fun i x hx => ?_⟩
      exact absurd (h.subset (mem_iUnion.2 ⟨i, x, hx, rfl⟩)) (notMem_empty _)
    · obtain ⟨M, hM, hmax⟩ := hfin.exists_maximal h
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hM
      refine ⟨_, hD.abs_height i x (mem_seg_of_mem_ends hx), fun j y hy => ?_⟩
      exact (le_total _ _).elim id fun h => hmax (mem_iUnion.2 ⟨j, y, hy, rfl⟩) h
  let g : ℝ × ℝ → ℝ := fun x =>
    if h : ∃ i, x ∈ D.ends i then D.height h.choose x - (1 - M) / 2
    else (∑ k with x ∈ D.seg k, D.height k x) / 2
  have hend : ∀ i, ∀ x ∈ D.ends i, g x = D.height i x - (1 - M) / 2 := fun i x hx => by
    have hex : ∃ i, x ∈ D.ends i := ⟨i, hx⟩
    simp only [g, dif_pos hex, hD.height_end hex.choose i x hex.choose_spec hx]
  have hcross : ∀ i j, i ≠ j → ∀ x, x ∈ D.seg i → x ∈ D.seg j → x ∉ D.ends i →
      g x = (D.height i x + D.height j x) / 2 := fun i j hij x hi hj hx => by
    have hex : ¬ ∃ k, x ∈ D.ends k := fun ⟨k, hk⟩ => hx (hD.mem_ends k i x hk hi)
    have hset : Finset.univ.filter (fun k => x ∈ D.seg k) = {i, j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hk => ?_, ?_⟩
      · by_cases hki : k = i
        · exact Or.inl hki
        · exact Or.inr (hD.pair i j k x hi hx hj hk hij (Ne.symm hki)).symm
      · rintro (rfl | rfl)
        exacts [hi, hj]
    simp only [g, dif_neg hex, hset, Finset.sum_pair hij]
  refine ⟨g, (1 - M) / 2, by linarith, fun x hx => ?_, fun i x hx => ?_,
    fun i j hij x hi hj hx => ?_⟩
  · obtain ⟨i, t, hc, rfl⟩ := mem_iUnion.1 hx
    by_cases he : D.point i t ∈ D.ends i
    · rw [hend i _ he, abs_lt]
      have := abs_le.1 (hM i _ he)
      constructor <;> linarith
    · obtain ⟨j, hj, hk, -⟩ := hD.exists_partner hc he
      rw [hcross i j (Ne.symm hj) _ hc.mem_seg ((hk j).2 (Or.inr rfl)) he, abs_lt]
      have h1 := abs_lt.1 (hD.abs_height i _ hc.mem_seg)
      have h2 := abs_lt.1 (hD.abs_height j _ ((hk j).2 (Or.inr rfl)))
      constructor <;> linarith
  · rw [hend i x hx]
    ring
  · rw [hcross i j hij x hi hj hx]
    refine ⟨by ring, fun h => hD.height_cross i j hij x hi hj hx ?_⟩
    linarith

end Drawing

end HandleCalculus.Shadow
