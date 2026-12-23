import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.StateExpansion
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.OneStrand

/-!
# A loop round a row expands

A loop round a row of two or more strands is its value times the row plus a combination of flat
tangles that narrow: the row is moved to put its last strand on the axis, and each state with a
turn of the zigzags narrows at the level of that turn.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)
open PlanarMatching

lemma exists_width {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000 ∧ ∀ i j, i < j → 16 * δ < x j - x i := by
  set S : Finset ℝ := insert (1 / 50) ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image
    fun p => x p.2 - x p.1)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  have hpos : 0 < S.min' hS := (Finset.lt_min'_iff S hS).2 fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · norm_num
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      simpa using hx (Finset.mem_filter.1 hp).2
  refine ⟨S.min' hS / 32, by linarith, ?_, fun i j hij => ?_⟩
  · linarith [S.min'_le (1 / 50) (Finset.mem_insert_self _ _)]
  · linarith [S.min'_le (x j - x i) (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(i, j), by simp [hij], rfl⟩))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {R : Type*}
  [CommRing R] {A : Rˣ}

/-- **Expansion.** A loop round a row of at least two strands expands into narrowing tangles. -/
theorem exists_expands {k : ℕ} (x : Fin (k + 2) → ℝ) (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) :
    ∃ (ι : Type) (_ : Fintype ι) (coef : ι → R) (N : ι → NarrowTangle x), Expands o A x coef N := by
  classical
  set a := x (Fin.last (k + 1)) with ha
  set x₀ : Fin (k + 1) → ℝ := fun i => x i.castSucc - a
  have hsnoc : ∀ i, (Fin.snoc x₀ 0 : Fin (k + 2) → ℝ) i + a = x i :=
    Fin.lastCases (by simp [ha]) fun i => by simp [x₀]
  have hval : ∀ i, (Fin.snoc x₀ 0 : Fin (k + 2) → ℝ) i = x i - a := fun i => by linarith [hsnoc i]
  obtain ⟨δ, hδ, hδs, hgap⟩ := exists_width hx
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 (hxs (Fin.last (k + 1)))
  have hrow : IsRow δ x₀ := by
    refine ⟨hδ, hδs, fun j => ?_, fun i j hij => ?_, fun j => ?_⟩
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 (hxs j.castSucc)
      exact ⟨by linarith, by linarith [hx (Fin.castSucc_lt_last j)]⟩
    · linarith [hgap _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)]
    · linarith [hgap _ _ (Fin.castSucc_lt_last j)]
  have hturn : ∀ z : TurnState k, ∃ p, ¬IsGraphState z.1.1 z.1.2 p := fun z => by
    have := z.2
    rw [ne_eq, ← forall_isGraphState_iff] at this
    exact not_forall.1 this
  choose c i lower upper D₁ D₂ c₁ c₂ hlev hlow hup hle hset using fun z : TurnState k =>
    hrow.exists_narrow_state z.1.1 z.1.2 (hturn z)
  have hsmall : ∀ i, |(Fin.snoc x₀ 0 : Fin (k + 2) → ℝ) i| < 1 / 8 := fun i => by
    rw [hval]
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (hxs i)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hmid : ∀ (j : Fin (k + 1)) l, x₀ (j.succAbove l) + a = x (j.succAbove l).castSucc :=
    fun j l => by simp [x₀]
  have hd : |a| ≤ 1 / 16 := (hxs _).le
  have hrow4 : ∀ i, |x₀ i| ≤ 1 / 4 := fun i => by
    have := hsmall i.castSucc
    simp only [Fin.snoc_castSucc] at this
    linarith
  let N : TurnState k → NarrowTangle x := fun z =>
    { level := c z
      width := δ / 8
      middle := fun l => x ((i z).succAbove l).castSucc
      lower := shiftPlane a '' lower z
      upper := shiftPlane a '' upper z
      lowerMatching := D₁ z
      upperMatching := D₂ z
      lowerCircles := c₁ z
      upperCircles := c₂ z
      width_pos := by linarith
      abs_level_lt := by linarith [hlev z]
      middle_strictMono := hx.comp (Fin.strictMono_castSucc.comp (Fin.strictMono_succAbove _))
      abs_middle_lt := fun l => hxs _
      isPlanarTangle_lower := by
        have h := (hlow z).image_shiftPlane hd (fun l => (hsmall l).le.trans (by norm_num))
          fun l => hrow4 _
        rw [funext hsnoc] at h
        simpa [comp_def, hmid] using h
      isPlanarTangle_upper := by
        have h := (hup z).image_shiftPlane hd (fun l => hrow4 _)
          fun l => (hsmall l).le.trans (by norm_num)
        rw [funext hsnoc] at h
        simpa [comp_def, hmid] using h
      abs_fst_le := by
        rw [← image_union]
        rintro _ ⟨p, hp, rfl⟩
        exact (abs_shiftPlane_le hd p).trans (by linarith [hle z p hp]) }
  refine ⟨TurnState k, inferInstance, fun z => stateCoef A z.1.1 z.1.2, N,
    fun φ hφ C L L₀ hL hL₀ => ?_⟩
  have hsum : (fun l => (Fin.snoc x₀ 0 : Fin (k + 2) → ℝ) l + a) = x := funext hsnoc
  obtain ⟨L', hL', heq⟩ := hrow.exists_loop_states (R := R)
    (isPositiveEmbedding_comp_rowShift hφ hd) A
    ((holdsInBox_rowShift_loopedRow hφ hd (fun l => (hsmall l).le.trans (by norm_num)) _).2
      (hsum.symm ▸ hL))
    ((holdsInBox_rowShift_loopedRow hφ hd (fun l => (hsmall l).le.trans (by norm_num)) _).2
      (hsum.symm ▸ hL₀))
  refine ⟨L', fun z => ?_, heq⟩
  refine ((hL' z).of_rowShift_planarLift hφ hd fun p hp =>
    (hrow.abs_fst_of_mem_statePlane hp).trans_lt (by norm_num)).congr ?_
  refine inBox_planarLift_congr fun P _ hP => ?_
  obtain ⟨hP₁, hP₂⟩ := abs_lt.1 hP
  have hsets : shiftPlane a '' (statePlane z.1.1 δ x₀ z.1.2 ∩ {P | P.2 ∈ Icc (-1) 1}) =
      (N z).lower ∪ (N z).straight ∪ (N z).upper := by
    rw [hset z, image_union, image_union]
    congr 2
    ext Q
    have hw : ∀ l, shiftWeight (x₀ ((i z).succAbove l)) = 1 := fun l =>
      evenCutoff_of_abs_le (by norm_num) (by norm_num) (hrow4 _)
    simp only [NarrowTangle.straight, mem_image, mem_ofPred_eq, shiftPlane, N]
    constructor
    · rintro ⟨q, ⟨hq, l, hl⟩, rfl⟩
      exact ⟨hq, l, by simp only; rw [hl, hw, mul_one, hmid]⟩
    · rintro ⟨hq, l, hl⟩
      exact ⟨(x₀ ((i z).succAbove l), Q.2), ⟨hq, l, rfl⟩,
        Prod.ext (by simp only; rw [hw, mul_one, hmid, hl]) rfl⟩
  rw [← hsets]
  exact ⟨fun ⟨q, hq, e⟩ => ⟨q, ⟨hq, by
      rw [← e] at hP₁ hP₂; exact ⟨hP₁.le, hP₂.le⟩⟩, e⟩,
    fun ⟨q, hq, e⟩ => ⟨q, hq.1, e⟩⟩

/-- **Band reduction.** Every multiple of the product of the loop values reduces to split
tangles. -/
theorem exists_reduces_of_dvd (n : ℕ) (x : Fin n → ℝ) (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) (q : Polynomial R) (hq : rootPoly A n ∣ q) :
    ∃ (ι : Type) (_ : Fintype ι) (coef : ι → R) (T : ι → SplitTangle x), Reduces o A x q coef T :=
  exists_reduces (fun _ x hx hxs => exists_expands x hx hxs) oneStrandValue n x hx hxs q hq

end Canon.Skein.Encircling

end
