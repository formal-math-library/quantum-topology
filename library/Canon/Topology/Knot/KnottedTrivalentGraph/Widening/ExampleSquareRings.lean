import Canon.Topology.Knot.KnottedTrivalentGraph
import Canon.Models.SquareCylinder


open Set Metric

namespace KTGSquareRings

open RibbonTrivalentGraph

def emptyGraph : RibbonTrivalentGraph ((ℝ × ℝ) × ℝ) where
  nV := 0
  nE := 0
  nC := 0
  ends := fun p ↦ Fin.elim0 p.1
  card_ends := fun v ↦ Fin.elim0 v
  disc := Fin.elim0
  band := Fin.elim0
  ring := Fin.elim0
  twist := Fin.elim0
  continuousOn_disc := fun v ↦ Fin.elim0 v
  continuousOn_band := fun i ↦ Fin.elim0 i
  continuous_ring := fun j ↦ Fin.elim0 j
  ring_periodic := fun j ↦ Fin.elim0 j
  band_end := fun i ↦ Fin.elim0 i
  injOn_end := by rintro ⟨⟨i, _⟩, _⟩; exact Fin.elim0 i
  injOn := by
    rintro ⟨c, q⟩ _
    rcases c with v | i | j
    exacts [v.elim0, i.elim0, j.elim0]
  tame := ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i,
    fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i,
    fun j ↦ Fin.elim0 j, by
      rintro ⟨c, q⟩ _
      rcases c with v | i | j
      exacts [v.elim0, i.elim0, j.elim0]⟩

theorem emptyGraph_ribbon : emptyGraph.ribbon = ∅ := by
  simp [ribbon, discs, emptyGraph]

theorem emptyGraph_discs : emptyGraph.discs = ∅ := by
  simp [discs, emptyGraph]

def annulusSet : Set (ℝ × ℝ) :=
  Icc (1 / 8) (7 / 8) ×ˢ Icc (1 / 8) (7 / 8) \ Ioo (1 / 4) (3 / 4) ×ˢ Ioo (1 / 4) (3 / 4)

theorem annulusSet_eq : {p : ℝ × ℝ | 5 / 16 - 1 / 16 ≤ ‖p - (1 / 2, 1 / 2)‖ ∧
    ‖p - (1 / 2, 1 / 2)‖ ≤ 5 / 16 + 1 / 16} = annulusSet := by
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, annulusSet, mem_sdiff, mem_prod, mem_Icc, mem_Ioo, Prod.mk_sub_mk,
    Prod.norm_def, Real.norm_eq_abs, le_max_iff, max_le_iff, abs_le, le_abs]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
    rintro ⟨⟨a, b⟩, c, d⟩
    rcases h1 with (h | h) | (h | h) <;> linarith
  · rintro ⟨⟨⟨a, b⟩, c, d⟩, hn⟩
    refine ⟨?_, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    by_contra hc
    push Not at hc
    exact hn ⟨⟨by linarith [hc.1.2], by linarith [hc.1.1]⟩, by linarith [hc.2.2],
      by linarith [hc.2.1]⟩

theorem flat_annulusSet_subset_box : flat annulusSet ⊆ LocalMove.box := by
  rintro ⟨⟨x, y⟩, z⟩ ⟨⟨⟨⟨hx, hx'⟩, hy, hy'⟩, -⟩, hz⟩
  simp only [mem_singleton_iff] at hz
  simp only [LocalMove.box, mem_prod, mem_Icc, hz]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> norm_num <;> linarith

noncomputable def annulusRing (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  (SquareLoop.sweep (1 / 2, 1 / 2) (5 / 16) (1 / 16) q, 0)

noncomputable def annulusThick (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (SquareLoop.sweep (1 / 2, 1 / 2) (5 / 16) (1 / 16) q.1, q.2)

noncomputable def squareUnknot : RibbonTrivalentGraph ((ℝ × ℝ) × ℝ) where
  nV := 0
  nE := 0
  nC := 1
  ends := fun p ↦ Fin.elim0 p.1
  card_ends := fun v ↦ Fin.elim0 v
  disc := Fin.elim0
  band := Fin.elim0
  ring := fun _ ↦ annulusRing
  twist := fun _ ↦ 1
  continuousOn_disc := fun v ↦ Fin.elim0 v
  continuousOn_band := fun i ↦ Fin.elim0 i
  continuous_ring := fun _ ↦ (SquareLoop.continuous_sweep _ _ _).prodMk continuous_const
  ring_periodic := fun _ t s ↦ by
    simp only [annulusRing, SquareLoop.sweep_add_one, Units.val_one, Int.cast_one, one_mul]
  band_end := fun i ↦ Fin.elim0 i
  injOn_end := by rintro ⟨⟨i, _⟩, _⟩; exact Fin.elim0 i
  injOn := by
    rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
    rcases c with v | i | j
    · exact v.elim0
    · exact i.elim0
    rcases c' with v | i | j'
    · exact v.elim0
    · exact i.elim0
    obtain rfl := Subsingleton.elim j j'
    simp only [mem_ofPred_eq, Sum.elim_inr] at hq hq' h
    rw [SquareLoop.sweep_injOn (by norm_num) (by norm_num) hq hq' (congrArg Prod.fst h)]
  tame := ⟨Fin.elim0, Fin.elim0, fun _ ↦ annulusThick, fun v ↦ Fin.elim0 v,
    fun i ↦ Fin.elim0 i,
    fun _ ↦ ((SquareLoop.continuous_sweep _ _ _).comp continuous_fst).prodMk continuous_snd,
    fun _ t s u ↦ by
      simp only [annulusThick, SquareLoop.sweep_add_one, Units.val_one, Int.cast_one, one_mul],
    fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i, fun _ _ ↦ rfl, by
      rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
      rcases c with v | i | j
      · exact v.elim0
      · exact i.elim0
      rcases c' with v | i | j'
      · exact v.elim0
      · exact i.elim0
      obtain rfl := Subsingleton.elim j j'
      simp only [mem_ofPred_eq, Sum.elim_inr, mem_prod] at hq hq' h
      have h1 := SquareLoop.sweep_injOn (c := (1 / 2, 1 / 2)) (by norm_num) (by norm_num)
        hq.1 hq'.1 (congrArg Prod.fst h)
      have h2 : q.2 = q'.2 := by
        have := congrArg Prod.snd h
        simpa only [annulusThick] using this
      rw [Prod.ext h1 h2]⟩

theorem squareUnknot_discs : squareUnknot.discs = ∅ := by
  simp [discs, squareUnknot]

theorem squareUnknot_ribbon : squareUnknot.ribbon = flat annulusSet := by
  have hr : annulusRing '' (univ ×ˢ Icc (-1) 1) =
      (SquareLoop.sweep (1 / 2, 1 / 2) (5 / 16) (1 / 16) '' (univ ×ˢ Icc (-1) 1)) ×ˢ {0} := by
    ext ⟨p, z⟩
    simp only [annulusRing, mem_image, mem_prod, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨q, hq, rfl, rfl⟩; exact ⟨⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl, rfl⟩
  simp only [ribbon, squareUnknot_discs, empty_union, flat]
  rw [← annulusSet_eq, ← SquareLoop.image_sweep (by norm_num) (by norm_num), ← hr]
  simp only [squareUnknot, iUnion_of_empty, empty_union]
  exact iUnion_const _

theorem isUnknotMove_emptyGraph_squareUnknot : IsUnknotMove emptyGraph squareUnknot := by
  refine ⟨emptyGraph_ribbon, id, Topology.IsOpenEmbedding.id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [emptyGraph_ribbon, flat]
  · simp [emptyGraph_discs, flat]
  · rw [squareUnknot_ribbon, image_id, image_id]
    exact inter_eq_left.2 flat_annulusSet_subset_box
  · simp [squareUnknot_discs, flat]
  · rw [emptyGraph_ribbon, squareUnknot_ribbon, image_id, empty_sdiff,
      sdiff_eq_empty.2 flat_annulusSet_subset_box]
  · rw [emptyGraph_discs, squareUnknot_discs]

theorem squareUnknot_nondegenerate : squareUnknot.nC = 1 ∧ (∀ j, squareUnknot.twist j = 1) ∧
    ((1 / 8, 1 / 2), (0 : ℝ)) ∈ squareUnknot.ribbon ∧
    ((1 / 2, 1 / 2), (0 : ℝ)) ∉ squareUnknot.ribbon := by
  refine ⟨rfl, fun _ ↦ rfl, ?_, ?_⟩ <;>
    simp only [squareUnknot_ribbon, flat, annulusSet, mem_prod, mem_sdiff, mem_Icc, mem_Ioo,
      mem_singleton_iff] <;> norm_num

theorem not_isUnknotMove_squareUnknot_self : ¬ IsUnknotMove squareUnknot squareUnknot := by
  rintro ⟨h0, -⟩
  have := squareUnknot_nondegenerate.2.2.1
  rw [h0] at this
  exact this

theorem not_isUnknotMove_emptyGraph_self : ¬ IsUnknotMove emptyGraph emptyGraph := by
  rintro ⟨-, e, -, -, -, hP', -⟩
  have hm : e ((1 / 8, 1 / 2), 0) ∈ e '' flat annulusSet := by
    refine mem_image_of_mem e ?_
    simp only [flat, annulusSet, mem_prod, mem_sdiff, mem_Icc, mem_Ioo, mem_singleton_iff]
    norm_num
  have h : e ((1 / 8, 1 / 2), 0) ∈ emptyGraph.ribbon ∩ e '' LocalMove.box := by
    rw [hP']; exact hm
  rw [emptyGraph_ribbon, empty_inter] at h
  exact h


def strips : Set ℝ := Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)

noncomputable def strandCentre : Fin 2 → ℝ := ![1 / 4, 3 / 4]

noncomputable def splitRing (j : Fin 2) (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  SquareCylinder.cyl (strandCentre j + q.2 / 8) (8 * q.1) 1

noncomputable def splitThick (j : Fin 2) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  SquareCylinder.cyl (strandCentre j + q.1.2 / 8) (8 * q.1.1) (1 + q.2 / 4)

theorem strandCentre_cases (j : Fin 2) : strandCentre j = 1 / 4 ∨ strandCentre j = 3 / 4 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem eight_mul_add_one (t : ℝ) : 8 * (t + 1) = 8 * t + ((1 : ℤ) : ℝ) * 8 := by
  push_cast; ring

theorem eq_of_eight_mul {t t' : ℝ} {k : ℤ} (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (h : 8 * t' = 8 * t + k * 8) : t = t' := by
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨h3, h4⟩ := ht'
  have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hk2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have : k = 0 := by omega
  subst this
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  linarith

theorem strand_inj {j j' : Fin 2} {s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (h : strandCentre j + s / 8 = strandCentre j' + s' / 8) : j = j' ∧ s = s' := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := hs'
  fin_cases j <;> fin_cases j' <;> simp [strandCentre] at h ⊢ <;> linarith

noncomputable def splitPair : RibbonTrivalentGraph ((ℝ × ℝ) × ℝ) where
  nV := 0
  nE := 0
  nC := 2
  ends := fun p ↦ Fin.elim0 p.1
  card_ends := fun v ↦ Fin.elim0 v
  disc := Fin.elim0
  band := Fin.elim0
  ring := splitRing
  twist := fun _ ↦ 1
  continuousOn_disc := fun v ↦ Fin.elim0 v
  continuousOn_band := fun i ↦ Fin.elim0 i
  continuous_ring := fun j ↦ SquareCylinder.continuous_cyl
    (continuous_const.add (continuous_snd.div_const _)) (continuous_const.mul continuous_fst)
    continuous_const
  ring_periodic := fun j t s ↦ by
    simp only [splitRing, Units.val_one, Int.cast_one, one_mul]
    rw [eight_mul_add_one, SquareCylinder.cyl_add_int_mul]
  band_end := fun i ↦ Fin.elim0 i
  injOn_end := by rintro ⟨⟨i, _⟩, _⟩; exact Fin.elim0 i
  injOn := by
    rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
    rcases c with v | i | j
    · exact v.elim0
    · exact i.elim0
    rcases c' with v | i | j'
    · exact v.elim0
    · exact i.elim0
    simp only [mem_ofPred_eq, Sum.elim_inr, mem_prod] at hq hq' h
    obtain ⟨hx, -, k, hk⟩ := SquareCylinder.cyl_inj one_pos one_pos h
    obtain ⟨rfl, hs⟩ := strand_inj hq.2 hq'.2 hx
    have ht := eq_of_eight_mul hq.1 hq'.1 hk
    rw [Prod.ext ht hs]
  tame := ⟨Fin.elim0, Fin.elim0, splitThick, fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i,
    fun j ↦ SquareCylinder.continuous_cyl
      (continuous_const.add ((continuous_snd.comp continuous_fst).div_const _))
      (continuous_const.mul (continuous_fst.comp continuous_fst))
      (continuous_const.add (continuous_snd.div_const _)),
    fun j t s u ↦ by
      simp only [splitThick, Units.val_one, Int.cast_one, one_mul]
      rw [eight_mul_add_one, SquareCylinder.cyl_add_int_mul],
    fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i,
    fun j p ↦ by simp only [splitThick, splitRing, zero_div, add_zero], by
      rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
      rcases c with v | i | j
      · exact v.elim0
      · exact i.elim0
      rcases c' with v | i | j'
      · exact v.elim0
      · exact i.elim0
      simp only [mem_ofPred_eq, Sum.elim_inr, mem_prod, mem_Icc] at hq hq' h
      obtain ⟨hx, hr, k, hk⟩ := SquareCylinder.cyl_inj (by linarith) (by linarith) h
      obtain ⟨rfl, hs⟩ := strand_inj hq.1.2 hq'.1.2 hx
      have ht := eq_of_eight_mul hq.1.1 hq'.1.1 hk
      have hu : q.2 = q'.2 := by linarith
      rw [Prod.ext (Prod.ext ht hs) hu]⟩

noncomputable def sumFrame : ℝ × ℝ → ℝ × ℝ :=
  SquareCylinder.frame (1 / 2, -7 / 2) (1 / 4) (1 / 8) (61 / 16) (1 / 16)

def frameSet : Set (ℝ × ℝ) :=
  {p | |p.1 - 1 / 2| ≤ 3 / 8 ∧ |p.2 + 7 / 2| ≤ 31 / 8 ∧
    (1 / 8 ≤ |p.1 - 1 / 2| ∨ 15 / 4 ≤ |p.2 + 7 / 2|)}

theorem image_sumFrame : sumFrame '' (univ ×ˢ Icc (-1) 1) = frameSet := by
  rw [sumFrame, SquareCylinder.image_frame (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  ext p
  simp only [mem_ofPred_eq, frameSet]
  norm_num

noncomputable def sumRing (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  SquareCylinder.cyl (sumFrame q).1 (sumFrame q).2 1

noncomputable def sumThick (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  SquareCylinder.cyl (sumFrame q.1).1 (sumFrame q.1).2 (1 + q.2 / 4)

theorem sumFrame_inj {q q' : ℝ × ℝ} (hq : q ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hq' : q' ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hx : (sumFrame q).1 = (sumFrame q').1)
    {k : ℤ} (hk : (sumFrame q').2 = (sumFrame q).2 + k * 8) : q = q' := by
  have m1 : sumFrame q ∈ frameSet := image_sumFrame ▸ mem_image_of_mem _ ⟨mem_univ _, hq.2⟩
  have m2 : sumFrame q' ∈ frameSet := image_sumFrame ▸ mem_image_of_mem _ ⟨mem_univ _, hq'.2⟩
  obtain ⟨-, b1, -⟩ := m1
  obtain ⟨-, b2, -⟩ := m2
  rw [abs_le] at b1 b2
  have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hk2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have : k = 0 := by omega
  subst this
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  exact SquareCylinder.frame_injOn (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq hq'
    (Prod.ext hx hk.symm)

noncomputable def bandSum : RibbonTrivalentGraph ((ℝ × ℝ) × ℝ) where
  nV := 0
  nE := 0
  nC := 1
  ends := fun p ↦ Fin.elim0 p.1
  card_ends := fun v ↦ Fin.elim0 v
  disc := Fin.elim0
  band := Fin.elim0
  ring := fun _ ↦ sumRing
  twist := fun _ ↦ 1
  continuousOn_disc := fun v ↦ Fin.elim0 v
  continuousOn_band := fun i ↦ Fin.elim0 i
  continuous_ring := fun _ ↦ SquareCylinder.continuous_cyl
    (continuous_fst.comp (SquareCylinder.continuous_frame _ _ _ _ _))
    (continuous_snd.comp (SquareCylinder.continuous_frame _ _ _ _ _)) continuous_const
  ring_periodic := fun _ t s ↦ by
    simp only [sumRing, sumFrame, SquareCylinder.frame_add_one, Units.val_one, Int.cast_one,
      one_mul]
  band_end := fun i ↦ Fin.elim0 i
  injOn_end := by rintro ⟨⟨i, _⟩, _⟩; exact Fin.elim0 i
  injOn := by
    rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
    rcases c with v | i | j
    · exact v.elim0
    · exact i.elim0
    rcases c' with v | i | j'
    · exact v.elim0
    · exact i.elim0
    obtain rfl := Subsingleton.elim j j'
    simp only [mem_ofPred_eq, Sum.elim_inr] at hq hq' h
    obtain ⟨hx, -, k, hk⟩ := SquareCylinder.cyl_inj one_pos one_pos h
    rw [sumFrame_inj hq hq' hx hk]
  tame := ⟨Fin.elim0, Fin.elim0, fun _ ↦ sumThick, fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i,
    fun _ ↦ SquareCylinder.continuous_cyl
      (continuous_fst.comp ((SquareCylinder.continuous_frame _ _ _ _ _).comp continuous_fst))
      (continuous_snd.comp ((SquareCylinder.continuous_frame _ _ _ _ _).comp continuous_fst))
      (continuous_const.add (continuous_snd.div_const _)),
    fun _ t s u ↦ by
      simp only [sumThick, sumFrame, SquareCylinder.frame_add_one, Units.val_one, Int.cast_one,
        one_mul],
    fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i,
    fun _ p ↦ by simp only [sumThick, sumRing, zero_div, add_zero], by
      rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
      rcases c with v | i | j
      · exact v.elim0
      · exact i.elim0
      rcases c' with v | i | j'
      · exact v.elim0
      · exact i.elim0
      obtain rfl := Subsingleton.elim j j'
      simp only [mem_ofPred_eq, Sum.elim_inr, mem_prod, mem_Icc] at hq hq' h
      obtain ⟨hx, hr, k, hk⟩ := SquareCylinder.cyl_inj (by linarith) (by linarith) h
      have h1 := sumFrame_inj (q := q.1) (q' := q'.1) ⟨hq.1.1, hq.1.2⟩ ⟨hq'.1.1, hq'.1.2⟩ hx hk
      have hu : q.2 = q'.2 := by linarith
      rw [Prod.ext h1 hu]⟩

noncomputable def cylMap (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ := SquareCylinder.cyl q.1 q.2 1

theorem cylMap_mem_box (q : ℝ × ℝ) :
    cylMap q ∈ LocalMove.box ↔ q.1 ∈ Icc 0 1 ∧ ∃ k : ℤ, q.2 + k * 8 ∈ Icc 0 1 :=
  SquareCylinder.cyl_mem_box_iff q.1 q.2

theorem splitPair_discs : splitPair.discs = ∅ := by
  simp [discs, splitPair]

theorem bandSum_discs : bandSum.discs = ∅ := by
  simp [discs, bandSum]

theorem splitPair_ribbon : splitPair.ribbon = cylMap '' (strips ×ˢ univ) := by
  ext p
  simp only [ribbon, splitPair_discs, empty_union, mem_union, mem_iUnion, mem_image, mem_prod,
    mem_univ, true_and, and_true, mem_Icc, Prod.exists]
  constructor
  · rintro (⟨i, -⟩ | ⟨j, t, s, ⟨hs1, hs2⟩, rfl⟩)
    · exact i.elim0
    refine ⟨strandCentre j + s / 8, 8 * t, ?_, rfl⟩
    rcases strandCentre_cases j with h | h <;> rw [h]
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro ⟨x, θ, hx, rfl⟩
    right
    have e2 : 8 * (θ / 8) = θ := by ring
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(0 : Fin 2), θ / 8, 8 * (x - 1 / 4), ⟨by linarith, by linarith⟩, ?_⟩
      have e1 : strandCentre 0 + 8 * (x - 1 / 4) / 8 = x := by simp [strandCentre]
      show SquareCylinder.cyl _ _ 1 = _
      rw [e1, e2]; rfl
    · refine ⟨(1 : Fin 2), θ / 8, 8 * (x - 3 / 4), ⟨by linarith, by linarith⟩, ?_⟩
      have e1 : strandCentre 1 + 8 * (x - 3 / 4) / 8 = x := by simp [strandCentre]
      show SquareCylinder.cyl _ _ 1 = _
      rw [e1, e2]; rfl

theorem bandSum_ribbon : bandSum.ribbon = cylMap '' frameSet := by
  have h : sumRing '' (univ ×ˢ Icc (-1) 1) = cylMap '' frameSet := by
    rw [← image_sumFrame, image_image]; rfl
  simp only [ribbon, bandSum_discs, empty_union]
  simp only [bandSum, iUnion_of_empty, empty_union]
  rw [iUnion_const, h]

theorem frame_slice {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {k : ℤ}
    (h : (x, y - k * 8) ∈ frameSet) : (x, y) ∈ stubs ∪ bars := by
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hx, hθ, hd⟩ := h
  simp only at hx hθ hd
  rw [abs_le] at hx hθ
  have hk1 : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by linarith)
  have hk2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  simp only [stubs, bars, mem_union, mem_prod, mem_Icc]
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · simp only [Int.cast_zero, zero_mul, sub_zero] at hθ hd
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y + 7 / 2)] at hd
    rcases le_or_gt (1 / 4) y with h4 | h4
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, Or.inl ⟨h4, by linarith⟩⟩
    · rcases hd with hd | hd
      · rw [le_abs] at hd
        refine Or.inl ⟨?_, Or.inl ⟨hy1, h4.le⟩⟩
        rcases hd with hd | hd
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · linarith
  · simp only [Int.cast_one, one_mul] at hθ hd
    rw [abs_of_nonpos (by linarith : y - 8 + 7 / 2 ≤ 0)] at hd
    rcases le_or_gt y (3 / 4) with h4 | h4
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, h4⟩⟩
    · rcases hd with hd | hd
      · rw [le_abs] at hd
        refine Or.inl ⟨?_, Or.inr ⟨h4.le, hy2⟩⟩
        rcases hd with hd | hd
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · linarith

theorem frame_slice_lo {x y : ℝ} (h : (x, y) ∈ stubs ∪ bars) (hy : y ≤ 1 / 2) :
    (x, y) ∈ frameSet := by
  simp only [stubs, bars, mem_union, mem_prod, mem_Icc] at h
  simp only [frameSet, mem_ofPred_eq]
  rcases h with ⟨hx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y + 7 / 2)]
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_of_nonpos (by linarith : x - 1 / 2 ≤ 0)]
      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1 / 2)]
      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · linarith
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y + 7 / 2)]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, Or.inr (by linarith)⟩
  · linarith

theorem frame_slice_hi {x y : ℝ} (h : (x, y) ∈ stubs ∪ bars) (hy : 1 / 2 ≤ y) :
    (x, y - 8) ∈ frameSet := by
  simp only [stubs, bars, mem_union, mem_prod, mem_Icc] at h
  simp only [frameSet, mem_ofPred_eq]
  rcases h with ⟨hx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · linarith
  · rw [abs_of_nonpos (by linarith : y - 8 + 7 / 2 ≤ 0)]
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_of_nonpos (by linarith : x - 1 / 2 ≤ 0)]
      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1 / 2)]
      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · linarith
  · rw [abs_of_nonpos (by linarith : y - 8 + 7 / 2 ≤ 0)]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, Or.inr (by linarith)⟩

theorem splitPair_inter_box :
    splitPair.ribbon ∩ LocalMove.box = flat (strips ×ˢ Icc 0 1) := by
  rw [splitPair_ribbon]
  ext ⟨⟨x, y⟩, z⟩
  constructor
  · rintro ⟨⟨⟨x', θ⟩, ⟨hx, -⟩, he⟩, hb⟩
    rw [← he] at hb ⊢
    obtain ⟨-, k, hk1, hk2⟩ := (cylMap_mem_box _).1 hb
    simp only [cylMap] at hk1 hk2 ⊢
    rw [← SquareCylinder.cyl_add_int_mul x' θ 1 k,
      SquareCylinder.cyl_top (by linarith) (by linarith)]
    exact ⟨⟨hx, hk1, hk2⟩, rfl⟩
  · rintro ⟨⟨hx, hy⟩, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    have he : cylMap (x, y) = ((x, y), 0) := SquareCylinder.cyl_top (by linarith [hy.1])
      (by linarith [hy.2])
    refine ⟨⟨(x, y), ⟨hx, mem_univ _⟩, he⟩, ?_⟩
    rw [← he]
    refine (cylMap_mem_box _).2 ⟨?_, 0, ?_⟩
    · rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
    · simpa using hy

theorem bandSum_inter_box : bandSum.ribbon ∩ LocalMove.box = flat (stubs ∪ bars) := by
  rw [bandSum_ribbon]
  ext ⟨⟨x, y⟩, z⟩
  constructor
  · rintro ⟨⟨⟨x', θ⟩, hf, he⟩, hb⟩
    rw [← he] at hb ⊢
    obtain ⟨-, k, hk1, hk2⟩ := (cylMap_mem_box _).1 hb
    simp only [cylMap] at hk1 hk2 ⊢
    rw [← SquareCylinder.cyl_add_int_mul x' θ 1 k,
      SquareCylinder.cyl_top (by linarith) (by linarith)]
    refine ⟨frame_slice (k := k) ⟨hk1, hk2⟩ ?_, rfl⟩
    simpa only [add_sub_cancel_right] using hf
  · rintro ⟨hp, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    have hy : y ∈ Icc (0 : ℝ) 1 := by
      simp only [stubs, bars, mem_union, mem_prod, mem_Icc] at hp
      rcases hp with ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
        constructor <;> linarith
    have hx : x ∈ Icc (0 : ℝ) 1 := by
      simp only [stubs, bars, mem_union, mem_prod, mem_Icc] at hp
      rcases hp with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩ <;> constructor <;> linarith
    have he : cylMap (x, y) = ((x, y), 0) := SquareCylinder.cyl_top (by linarith [hy.1])
      (by linarith [hy.2])
    have hb : ((x, y), (0 : ℝ)) ∈ LocalMove.box := by
      rw [← he]; exact (cylMap_mem_box _).2 ⟨hx, 0, by simpa using hy⟩
    refine ⟨?_, hb⟩
    rcases le_total y (1 / 2) with h | h
    · exact ⟨(x, y), frame_slice_lo hp h, he⟩
    · refine ⟨(x, y - 8), frame_slice_hi hp h, ?_⟩
      have e : cylMap (x, y - 8) = cylMap (x, y) := by
        simp only [cylMap]
        rw [← SquareCylinder.cyl_add_int_mul x (y - 8) 1 1]
        norm_num
      rw [e, he]

theorem splitPair_diff_box :
    splitPair.ribbon \ LocalMove.box = bandSum.ribbon \ LocalMove.box := by
  rw [splitPair_ribbon, bandSum_ribbon]
  ext p
  constructor
  · rintro ⟨⟨⟨x, θ⟩, ⟨hx, -⟩, rfl⟩, hb⟩
    obtain ⟨θ₀, n, ⟨h1, h2⟩, rfl⟩ := SquareCylinder.exists_reduce (-7) θ
    have hx01 : x ∈ Icc (0 : ℝ) 1 := by
      rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
    have hne : ∀ k : ℤ, θ₀ + n * 8 + k * 8 ∉ Icc (0 : ℝ) 1 := fun k hk ↦
      hb ((cylMap_mem_box _).2 ⟨hx01, k, hk⟩)
    have a1 : θ₀ ∉ Icc (0 : ℝ) 1 := fun h ↦ hne (-n) (by push_cast; convert h using 1; ring)
    have a2 : θ₀ + 8 ∉ Icc (0 : ℝ) 1 := fun h ↦
      hne (1 - n) (by push_cast; convert h using 1; ring)
    simp only [mem_Icc, not_and_or, not_le] at a1 a2
    have l1 : θ₀ < 0 := by rcases a1 with a | a <;> linarith
    have l2 : -7 < θ₀ := by rcases a2 with a | a <;> linarith
    have he : cylMap (x, θ₀ + n * 8) = cylMap (x, θ₀) := SquareCylinder.cyl_add_int_mul x θ₀ 1 n
    refine ⟨⟨(x, θ₀), ?_, he.symm⟩, hb⟩
    simp only [frameSet, mem_ofPred_eq]
    refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩, Or.inl ?_⟩
    · rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    · rcases hx with ⟨a, b⟩ | ⟨a, b⟩
      · rw [abs_of_nonpos (by linarith : x - 1 / 2 ≤ 0)]; linarith
      · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1 / 2)]; linarith
  · rintro ⟨⟨⟨x, θ⟩, hf, rfl⟩, hb⟩
    obtain ⟨hx, hθ, hd⟩ := hf
    simp only at hx hθ hd
    rw [abs_le] at hx hθ
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hne : ∀ k : ℤ, θ + k * 8 ∉ Icc (0 : ℝ) 1 := fun k hk ↦
      hb ((cylMap_mem_box _).2 ⟨hx01, k, hk⟩)
    have a1 := hne 0
    have a2 := hne 1
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul, mem_Icc, not_and_or,
      not_le] at a1 a2
    have l1 : θ < 0 := by rcases a1 with a | a <;> linarith
    have l2 : -7 < θ := by rcases a2 with a | a <;> linarith
    have hd' : 1 / 8 ≤ |x - 1 / 2| := by
      rcases hd with hd | hd
      · exact hd
      · exfalso
        have : |θ + 7 / 2| < 15 / 4 := by rw [abs_lt]; constructor <;> linarith
        linarith
    refine ⟨⟨(x, θ), ⟨?_, mem_univ _⟩, rfl⟩, hb⟩
    rw [le_abs] at hd'
    rcases hd' with hd' | hd'
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

theorem isBandSumMove_splitPair_bandSum : IsBandSumMove splitPair bandSum := by
  refine ⟨id, ?_, Topology.IsOpenEmbedding.id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_id, splitPair_ribbon]
    rintro _ ⟨⟨x, θ⟩, ⟨hx, -⟩, rfl⟩
    show x ≠ 1 / 2
    intro h
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  · rw [image_id, image_id]; exact splitPair_inter_box
  · simp [splitPair_discs, flat]
  · rw [image_id, image_id]; exact bandSum_inter_box
  · simp [bandSum_discs, flat]
  · rw [image_id]; exact splitPair_diff_box
  · rw [splitPair_discs, bandSum_discs]

theorem connectedSum_nondegenerate : splitPair.nC = 2 ∧ bandSum.nC = 1 ∧
    ((1 / 2, 5 / 16), (0 : ℝ)) ∈ bandSum.ribbon ∧ ((1 / 2, 5 / 16), (0 : ℝ)) ∉ splitPair.ribbon ∧
    ((1 / 4, 1 / 2), (0 : ℝ)) ∈ splitPair.ribbon ∧ ((1 / 4, 1 / 2), (0 : ℝ)) ∉ bandSum.ribbon := by
  have b1 : ((1 / 2, 5 / 16), (0 : ℝ)) ∈ LocalMove.box := by
    simp only [LocalMove.box, mem_prod, mem_Icc]; norm_num
  have b2 : ((1 / 4, 1 / 2), (0 : ℝ)) ∈ LocalMove.box := by
    simp only [LocalMove.box, mem_prod, mem_Icc]; norm_num
  refine ⟨rfl, rfl, ?_, fun h ↦ ?_, ?_, fun h ↦ ?_⟩
  · have : ((1 / 2, 5 / 16), (0 : ℝ)) ∈ bandSum.ribbon ∩ LocalMove.box := by
      rw [bandSum_inter_box]
      simp only [flat, stubs, bars, mem_prod, mem_union, mem_Icc, mem_singleton_iff]
      norm_num
    exact this.1
  · have : ((1 / 2, 5 / 16), (0 : ℝ)) ∈ splitPair.ribbon ∩ LocalMove.box := ⟨h, b1⟩
    rw [splitPair_inter_box] at this
    simp only [flat, strips, mem_prod, mem_union, mem_Icc, mem_singleton_iff] at this
    norm_num at this
  · have : ((1 / 4, 1 / 2), (0 : ℝ)) ∈ splitPair.ribbon ∩ LocalMove.box := by
      rw [splitPair_inter_box]
      simp only [flat, strips, mem_prod, mem_union, mem_Icc, mem_singleton_iff]
      norm_num
    exact this.1
  · have : ((1 / 4, 1 / 2), (0 : ℝ)) ∈ bandSum.ribbon ∩ LocalMove.box := ⟨h, b2⟩
    rw [bandSum_inter_box] at this
    simp only [flat, stubs, bars, mem_prod, mem_union, mem_Icc, mem_singleton_iff] at this
    norm_num at this

theorem not_isBandSumMove_splitPair_self : ¬ IsBandSumMove splitPair splitPair := by
  rintro ⟨e, -, he, hP, -, hP', -⟩
  rw [hP] at hP'
  have hf := he.injective.image_injective hP'
  have hm : ((1 / 4, 1 / 2), (0 : ℝ)) ∈ flat ((Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ
      Icc (0 : ℝ) 1) := by
    simp only [flat, mem_prod, mem_union, mem_Icc, mem_singleton_iff]; norm_num
  rw [hf] at hm
  simp only [flat, stubs, bars, mem_prod, mem_union, mem_Icc, mem_singleton_iff] at hm
  norm_num at hm

theorem isPreconnected_bandSum_ribbon : IsPreconnected bandSum.ribbon := by
  rw [bandSum_ribbon, ← image_sumFrame, image_image]
  exact (isPreconnected_univ.prod isPreconnected_Icc).image _
    (SquareCylinder.continuous_cyl
      (continuous_fst.comp (SquareCylinder.continuous_frame _ _ _ _ _))
      (continuous_snd.comp (SquareCylinder.continuous_frame _ _ _ _ _))
      continuous_const).continuousOn

theorem not_isBandSumMove_bandSum (Γ : RibbonTrivalentGraph ((ℝ × ℝ) × ℝ)) :
    ¬ IsBandSumMove bandSum Γ := by
  rintro ⟨e, hsep, he, hP, -⟩
  have hmem : ∀ a : ℝ, a ∈ Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8) (7 / 8) →
      e ((a, 1 / 2), 0) ∈ bandSum.ribbon := fun a ha ↦ by
    have : e ((a, 1 / 2), 0) ∈ bandSum.ribbon ∩ e '' LocalMove.box := by
      rw [hP]; refine mem_image_of_mem e ⟨⟨ha, ?_⟩, rfl⟩; norm_num
    exact this.1
  obtain ⟨x, -, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ := isPreconnected_bandSum_ribbon
    (e '' {p | p.1.1 < 1 / 2}) (e '' {p | 1 / 2 < p.1.1})
    (he.isOpenMap _ (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const))
    (he.isOpenMap _ (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)))
    (fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := hsep hx
      rcases lt_or_gt_of_ne (show p.1.1 ≠ 1 / 2 from hp) with hl | hl
      exacts [Or.inl ⟨p, hl, rfl⟩, Or.inr ⟨p, hl, rfl⟩])
    ⟨_, hmem (1 / 4) (Or.inl (by norm_num)), _, show (1 / 4 : ℝ) < 1 / 2 by norm_num, rfl⟩
    ⟨_, hmem (3 / 4) (Or.inr (by norm_num)), _, show (1 / 2 : ℝ) < 3 / 4 by norm_num, rfl⟩
  rw [he.injective hab] at hb
  exact lt_asymm (show a.1.1 < 1 / 2 from ha) hb

end KTGSquareRings
