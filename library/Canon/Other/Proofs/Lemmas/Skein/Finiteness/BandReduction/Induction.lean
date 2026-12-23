import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.EmptyLoop
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.WindowTangle

/-!
# Reducing the product of the loop values

Loops round a row, combined by a polynomial that all the values of one loop round the row and the
narrower rows of the same parity divide, reduce to split tangles: one loop expands into tangles
that narrow, the others slide into their straight parts, and the narrower row reduces by
induction.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)

/-- Summing against the coefficients of a multiple of `X - μ` is summing differences against
those of the cofactor. -/
lemma sum_coeff_X_sub_C_mul {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (μ : R) {r : R[X]} (hr : r ≠ 0) (f : ℕ → V) :
    ((X - C μ) * r).natDegree = r.natDegree + 1 ∧
    ∑ j ∈ Finset.range (((X - C μ) * r).natDegree + 1), ((X - C μ) * r).coeff j • f j =
      ∑ j ∈ Finset.range (r.natDegree + 1), r.coeff j • (f (j + 1) - μ • f j) := by
  have : Nontrivial R := ⟨⟨0, 1, fun h => hr (by
    have : Subsingleton R := subsingleton_of_zero_eq_one h
    exact Subsingleton.elim _ _)⟩⟩
  refine ⟨by rw [(monic_X_sub_C μ).natDegree_mul' hr, natDegree_X_sub_C, add_comm], ?_⟩
  have hsum : ∀ (p : R[X]) (g : ℕ → V),
      Polynomial.lsum (fun j => LinearMap.toSpanSingleton R V (g j)) p =
        ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • g j := fun p g => by
    rw [lsum_apply, sum_over_range p fun j => by simp]
    simp
  rw [← hsum, ← hsum]
  have key : (Polynomial.lsum fun j => LinearMap.toSpanSingleton R V (f j)) ∘ₗ
      LinearMap.mulLeft R (X - C μ) =
      Polynomial.lsum fun j => LinearMap.toSpanSingleton R V (f (j + 1) - μ • f j) := by
    refine Polynomial.lhom_ext' fun n => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, sub_mul,
      map_sub, X_mul_monomial, C_mul_monomial]
    simp [sum_monomial_index]
  exact LinearMap.congr_fun key r

/-- Some levels for loops, as many as wished. -/
def someLevels (j : ℕ) : Finset ℝ :=
  (Finset.range j).image fun i : ℕ => (1 : ℝ) / (2 * ((i : ℝ) + 2))

/-- The levels are as many as wished, in the first quarter of the box. -/
lemma someLevels_spec (j : ℕ) : (someLevels j).card = j ∧ ∀ t ∈ someLevels j, t ∈ Ioc 0 (1 / 4) :=
    by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [someLevels, Finset.card_image_of_injective _ fun a b h => ?_, Finset.card_range]
    have : (a : ℝ) = b := by
      field_simp at h
      linarith
    exact_mod_cast this
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- Levels outside the middle half of the box, as many as wished. -/
def outerLevels (j : ℕ) : Finset ℝ := (someLevels j).image fun t => t / 2 + 9 / 16

/-- The outer levels are as many as wished, between the middle half and the level three
quarters. -/
lemma outerLevels_spec (j : ℕ) :
    (outerLevels j).card = j ∧ ∀ t ∈ outerLevels j, t ∈ Ioo (1 / 2) (3 / 4) := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [outerLevels, Finset.card_image_of_injective _ fun a b h => by simpa using h,
      (someLevels_spec j).1]
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨h0, h1⟩ := (someLevels_spec j).2 i hi
    constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {R : Type*}
  [CommRing R] {A : Rˣ} {φ : Space → M} {C : Set (TangentBundle I M)} {L : FramedLink I M}

/-- Strands and loops of a row may be arranged so that in the window of the middle half there is
a looped row with some of the loops. -/
lemma HoldsInBox.exists_window_row (hφ : IsPositiveEmbedding o φ) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, |x i| < 1 / 16) {τ Sin : Finset ℝ} (hτ : ∀ t ∈ τ, |t| < 3 / 4) {j : ℕ}
    (hin : ∀ t ∈ Sin, |t| < 1) (hcard : τ.card = Sin.card + j)
    (h : HoldsInBox φ C (loopedRow x τ) L) :
    ∃ L', L.IsIsotopic L' ∧ HoldsInBox (φ ∘ windowMap 0 (1 / 2))
      (windowRest I φ C x 0 (1 / 2) (rowSegments x (-1) (-(1 / 2))) (rowSegments x (1 / 2) 1)
        (outerLevels j)) (loopedRow x Sin) L' := by
  rw [loopedRow_eq] at h
  set F : ℝ → ℝ := fun y => 0 + 1 / 2 * y
  have himg : ∀ t ∈ Sin.image F, |t| < 1 / 2 := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    simp only [F, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hin s hs]
  have hdisj : Disjoint (outerLevels j) (Sin.image F) := Finset.disjoint_left.2 fun t ht ht' => by
    linarith [((outerLevels_spec j).2 t ht).1, le_abs_self t, himg t ht']
  obtain ⟨L', hiso, hL'⟩ := h.exists_meridiansAt hφ (T' := outerLevels j ∪ Sin.image F)
    (fun q hq => by
      obtain ⟨⟨i, hi⟩, h2, -⟩ := hq
      rw [axisRadiusSq, h2, show q.1 0 = x i from hi]
      nlinarith [hx i, sq_abs (x i), abs_nonneg (x i)])
    (by rw [Finset.card_union_of_disjoint hdisj, (outerLevels_spec j).1,
      Finset.card_image_of_injective _ (fun a b e => by simpa [F] using e), hcard, add_comm])
    hτ fun t ht => by
      rcases Finset.mem_union.1 ht with ht | ht
      · obtain ⟨h0, h1⟩ := (outerLevels_spec j).2 t ht
        rw [abs_lt]; constructor <;> linarith
      · linarith [himg t ht]
  refine ⟨L', hiso, HoldsInBox.pullback_window hφ (by norm_num) (by norm_num)
    (fun p hp => by linarith [(mem_rowSegments.1 hp).1.2])
    (fun p hp => by linarith [(mem_rowSegments.1 hp).1.1]) hin
    (fun t ht => by rw [sub_zero]; linarith [((outerLevels_spec j).2 t ht).1, le_abs_self t])
    (hL'.congr ?_)⟩
  rw [inBox_union, inBox_union]
  refine congrArg (· ∪ _) (inBox_planarLift_congr fun p _ hp => ?_)
  obtain ⟨hp0, hp1⟩ := abs_lt.1 hp
  constructor
  · intro hX
    by_cases hmid : |p.2 - 0| ≤ 1 / 2
    · exact .inl (.inr ⟨hX, hmid⟩)
    · rw [sub_zero, abs_le, not_and_or, not_le, not_le] at hmid
      rcases hmid with h | h
      · exact .inl (.inl (mem_rowSegments.2 ⟨⟨hp0.le, h.le⟩, hX⟩))
      · exact .inr (mem_rowSegments.2 ⟨⟨h.le, hp1.le⟩, hX⟩)
  · rintro ((h | h) | h)
    exacts [(mem_rowSegments.1 h).2, h.1, (mem_rowSegments.1 h).2]

/-- Loops round no strands are trivial circles. -/
lemma mk_eq_pow_smul_of_loopedRow (hφ : IsPositiveEmbedding o φ) (x : Fin 0 → ℝ)
    {L : ℕ → FramedLink I M} {τ : ℕ → Finset ℝ} {N : ℕ}
    (hL : ∀ j ≤ N, (τ j).card = j ∧ (∀ t ∈ τ j, |t| < 3 / 4) ∧
      HoldsInBox φ C (loopedRow x (τ j)) (L j)) :
    ∀ j ≤ N, SkeinModule.mk o R A (L j) =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ j • SkeinModule.mk o R A (L 0) := by
  intro j
  induction j with
  | zero => exact fun _ => by rw [pow_zero, one_smul]
  | succ j ih =>
    intro hj
    obtain ⟨hc, hb, h⟩ := hL (j + 1) hj
    obtain ⟨hc', hb', h'⟩ := hL j (by omega)
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (τ (j + 1)).card by omega)
    rw [loopedRow_eq] at h h'
    have hcard : ((τ (j + 1)).erase t).card = j := by rw [Finset.card_erase_of_mem ht, hc]; rfl
    obtain ⟨W, hiso, hW⟩ := h'.exists_meridiansAt hφ (T' := (τ (j + 1)).erase t)
      (fun q hq => hq.1.elim fun i _ => i.elim0) (hcard.trans hc'.symm) hb'
      fun s hs => hb s (Finset.mem_of_mem_erase hs)
    obtain ⟨ε, hε, hεT⟩ : ∃ ε > 0, ∀ s ∈ (τ (j + 1)).erase t, ε ≤ |s - t| := by
      by_cases hne : ((τ (j + 1)).erase t).Nonempty
      · refine ⟨((τ (j + 1)).erase t).inf' hne fun s => |s - t|, ?_,
          fun s hs => Finset.inf'_le _ hs⟩
        rw [gt_iff_lt, Finset.lt_inf'_iff]
        exact fun s hs => abs_pos.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hs))
      · exact ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hne⟩
    have hsplit : planarLift (rowLines x) ∪ ⋃ s ∈ τ (j + 1), meridianAt s =
        (planarLift (rowLines x) ∪ ⋃ s ∈ (τ (j + 1)).erase t, meridianAt s) ∪ meridianAt t := by
      conv_lhs => rw [← Finset.insert_erase ht, Finset.set_biUnion_insert]
      rw [union_comm (meridianAt t), union_assoc]
    rw [hsplit] at h
    rw [h.mk_eq_smul_of_meridianAt hφ hW hε (by linarith [hb t ht]) (fun q hq hlt => ?_),
      ← SkeinModule.mk_eq_mk_of_isIsotopic hiso, ih (by omega), smul_smul, ← pow_succ']
    rcases hq with hq | hq
    · exact hq.1.elim fun i _ => i.elim0
    · obtain ⟨s, hs, hq⟩ := mem_iUnion₂.1 hq
      rw [(axisRadiusSq_of_mem_meridianAt hq).2.1] at hlt
      linarith [hεT s hs]

variable (o A)

/-- One loop round one strand is its value times the strand. -/
def OneStrandValue : Prop :=
  ∀ x : Fin 1 → ℝ, |x 0| < 1 / 16 → ∀ (φ : Space → M), IsPositiveEmbedding o φ →
    ∀ (C : Set (TangentBundle I M)) (L L₀ : FramedLink I M),
    HoldsInBox φ C (loopedRow x {0}) L → HoldsInBox φ C (loopedRow x ∅) L₀ →
    SkeinModule.mk o R A L = loopEigen A 1 • SkeinModule.mk o R A L₀

omit [T2Space M] in
/-- The zero polynomial reduces to nothing. -/
lemma reduces_zero {n : ℕ} (x : Fin n → ℝ) :
    Reduces o A x (0 : R[X]) (fun i : Fin 0 => i.elim0) fun i => i.elim0 := fun _ _ _ _ _ _ =>
  ⟨fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- Every multiple of the product of the loop values of an empty row reduces. -/
theorem exists_reduces_zero (x : Fin 0 → ℝ) (q : R[X]) :
    ∃ (ι : Type) (_ : Fintype ι) (coef : ι → R) (T : ι → SplitTangle x), Reduces o A x q coef T :=
        by
  let T : SplitTangle x :=
    ⟨∅, ∅, PlanarMatching.id 0, PlanarMatching.id 0, 0, 0,
      Subsingleton.elim x Fin.elim0 ▸ isPlanarTangle_empty _ _ _ _ _,
      Subsingleton.elim x Fin.elim0 ▸ isPlanarTangle_empty _ _ _ _ _, by simp⟩
  refine ⟨Unit, inferInstance, fun _ => ∑ j ∈ Finset.range (q.natDegree + 1),
    q.coeff j * (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ j, fun _ => T, fun φ hφ C L τ hL => ?_⟩
  obtain ⟨h0, -, hL0⟩ := hL 0 (Nat.zero_le _)
  rw [Finset.card_eq_zero.1 h0] at hL0
  refine ⟨fun _ => L 0, fun _ => hL0.congr ?_, ?_⟩
  · rw [loopedRow_eq]
    simp [T, SplitTangle.framedPoints, rowLines, planarLift]
  · rw [Fintype.sum_unique, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [mk_eq_pow_smul_of_loopedRow hφ x hL j hj', smul_smul]

variable {o A}

/-- **Reduction of the loop polynomial.** If one loop round two or more strands expands into
narrowing tangles and one loop round one strand is its value, then every multiple of the product
of the loop values reduces to split tangles. -/
theorem exists_reduces
    (h2 : ∀ k (x : Fin (k + 2) → ℝ), StrictMono x → (∀ i, |x i| < 1 / 16) →
      ∃ (ι : Type) (_ : Fintype ι) (coef : ι → R) (N : ι → NarrowTangle x), Expands o A x coef N)
    (h1 : OneStrandValue o A) : ∀ (n : ℕ) (x : Fin n → ℝ), StrictMono x →
      (∀ i, |x i| < 1 / 16) → ∀ q, rootPoly A n ∣ q →
      ∃ (ι : Type) (_ : Fintype ι) (coef : ι → R) (T : ι → SplitTangle x),
        Reduces o A x q coef T := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact fun x _ _ q _ => exists_reduces_zero o A x q
  | one =>
    intro x _ hxs q hq
    obtain ⟨r, rfl⟩ := hq
    refine ⟨Fin 0, inferInstance, fun i => i.elim0, fun i => i.elim0, fun φ hφ C L τ hL => ?_⟩
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    simp only [rootPoly] at hL ⊢
    obtain ⟨hdeg, hsum⟩ := sum_coeff_X_sub_C_mul (loopEigen A 1) hr
      fun j => SkeinModule.mk o R A (L j)
    rw [hsum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ r.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    obtain ⟨hc, hb, hh⟩ := hL (j + 1) (by omega)
    obtain ⟨hc', hb', hh'⟩ := hL j (by omega)
    obtain ⟨LA, hA, hA'⟩ := hh.exists_window_row hφ hxs (Sin := {0}) (j := j) hb (by simp)
      (by rw [hc, Finset.card_singleton, add_comm])
    obtain ⟨LB, hB, hB'⟩ := hh'.exists_window_row hφ hxs (Sin := ∅) (j := j) hb' (by simp)
      (by simp [hc'])
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hA, SkeinModule.mk_eq_mk_of_isIsotopic hB,
      h1 x (hxs 0) _ ((isPositiveEmbedding_planeMap (by norm_num)).comp hφ.2.1 hφ.1.injective
        hφ.isOrientationPreserving) _ LA LB hA' hB', sub_self, smul_zero]
  | more n ih _ =>
    intro x hx hxs q hq
    obtain ⟨s, rfl⟩ := hq
    set r := rootPoly A n * s with hr_def
    rw [show rootPoly A (n + 2) * s = (X - C (loopEigen A (n + 2))) * r by
      rw [rootPoly, mul_assoc]]
    rcases eq_or_ne r 0 with hr | hr
    · rw [hr, mul_zero]
      exact ⟨Fin 0, inferInstance, _, _, reduces_zero o A x⟩
    obtain ⟨ι, hι, c, N, hN⟩ := h2 n x hx hxs
    choose κ hκ d T hT using fun i => ih (N i).middle (N i).middle_strictMono (N i).abs_middle_lt r
      (dvd_mul_right _ _)
    choose U ψ hψ hψ' hψout hU using fun i k => (N i).exists_splitTangle hx hxs (T i k)
    refine ⟨Σ i, κ i, inferInstance, fun z => c z.1 * d z.1 z.2, fun z => U z.1 z.2,
      fun φ hφ C L τ hL => ?_⟩
    obtain ⟨hdeg, hsum⟩ := sum_coeff_X_sub_C_mul (loopEigen A (n + 2)) hr
      fun j => SkeinModule.mk o R A (L j)
    rw [hdeg] at hL
    have hpos : ∀ l w : ℝ, 0 < w → IsPositiveEmbedding o (φ ∘ windowMap l w) := fun l w hw =>
      (isPositiveEmbedding_planeMap (by simpa using hw)).comp hφ.2.1 hφ.1.injective
        hφ.isOrientationPreserving
    -- expand one loop and slide the others into the straight parts
    have step : ∀ j ≤ r.natDegree, ∃ W : ι → FramedLink I M,
        (∀ i, HoldsInBox (φ ∘ windowMap (N i).midLevel (N i).midWidth)
          (windowRest I φ C (N i).middle (N i).midLevel (N i).midWidth (N i).below (N i).above ∅)
          (loopedRow (N i).middle (someLevels j)) (W i)) ∧
        SkeinModule.mk o R A (L (j + 1)) - loopEigen A (n + 2) • SkeinModule.mk o R A (L j) =
          ∑ i, c i • SkeinModule.mk o R A (W i) := by
      intro j hj
      obtain ⟨hc, hb, hh⟩ := hL (j + 1) (by omega)
      obtain ⟨hc', hb', hh'⟩ := hL j (by omega)
      obtain ⟨LA, hA, hA'⟩ := hh.exists_window_row hφ hxs (Sin := {0}) (j := j) hb (by simp)
        (by rw [hc, Finset.card_singleton, add_comm])
      obtain ⟨LB, hB, hB'⟩ := hh'.exists_window_row hφ hxs (Sin := ∅) (j := j) hb' (by simp)
        (by simp [hc'])
      obtain ⟨X, hX, heq⟩ := hN _ (hpos 0 (1 / 2) (by norm_num)) _ LA LB hA' hB'
      have hmove : ∀ i, ∃ W, (X i).IsIsotopic W ∧
          HoldsInBox (φ ∘ windowMap (N i).midLevel (N i).midWidth)
            (windowRest I φ C (N i).middle (N i).midLevel (N i).midWidth (N i).below (N i).above ∅)
            (loopedRow (N i).middle (someLevels j)) W := by
        intro i
        obtain ⟨hw, hlw⟩ := (N i).midWidth_pos
        obtain ⟨hlo, hup⟩ := (N i).level_below_above
        have hT : ∀ p ∈ (N i).lower ∪ (N i).straight ∪ (N i).upper, |p.1| < 1 ∧ |p.2| ≤ 1 ∧
            (|p.2| = 1 → windowPlane 0 (1 / 2) p ∈
              rowSegments x (-1) (-(1 / 2)) ∪ rowSegments x (1 / 2) 1) := by
          have hl := abs_le.1 (le_refl |(N i).level|)
          have hlw' := (N i).abs_level_lt
          have hw' := (N i).width_pos
          rintro p ((hp | hp) | hp)
          · obtain ⟨h0, h1⟩ := (N i).isPlanarTangle_lower.level_mem hp
            refine ⟨((N i).abs_fst_le p (.inl hp)).trans_lt (by norm_num),
              abs_le.2 ⟨h0, by linarith⟩, fun e => ?_⟩
            have e' : p.2 = -1 := by
              rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith
            obtain ⟨l, rfl⟩ := (N i).isPlanarTangle_lower.eq_low (by linarith) hp e'
            exact .inl (mem_rowSegments.2 ⟨⟨by norm_num [windowPlane], by norm_num [windowPlane]⟩,
              l, rfl⟩)
          · obtain ⟨hpl, l, hpm⟩ := hp
            obtain ⟨h0, h1⟩ := abs_le.1 hpl
            refine ⟨by rw [hpm]; linarith [(N i).abs_middle_lt l], abs_le.2 ⟨by linarith,
              by linarith⟩, fun e => ?_⟩
            rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith
          · obtain ⟨h0, h1⟩ := (N i).isPlanarTangle_upper.level_mem hp
            refine ⟨((N i).abs_fst_le p (.inr hp)).trans_lt (by norm_num),
              abs_le.2 ⟨by linarith, h1⟩, fun e => ?_⟩
            have e' : p.2 = 1 := by
              rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith
            obtain ⟨l, rfl⟩ := (N i).isPlanarTangle_upper.eq_high (by linarith) hp e'
            exact .inr (mem_rowSegments.2 ⟨⟨by norm_num [windowPlane], by norm_num [windowPlane]⟩,
              l, rfl⟩)
        have hends : ∀ p ∈ windowLines x 0 (1 / 2), |p.2 - 0| = 1 / 2 →
            p ∈ rowSegments x (-1) (-(1 / 2)) ∪ rowSegments x (1 / 2) 1 := by
          intro p hp e
          rw [sub_zero] at e
          rcases eq_or_eq_neg_of_abs_eq e with e | e
          · exact .inr (mem_rowSegments.2 ⟨⟨e.ge, by linarith⟩, hp.1⟩)
          · exact .inl (mem_rowSegments.2 ⟨⟨by linarith, e.le⟩, hp.1⟩)
        have hW := HoldsInBox.pushforward_window hφ hh' (by norm_num) (by norm_num)
          (fun p hp => by linarith [(mem_rowSegments.1 hp).1.2])
          (fun p hp => by linarith [(mem_rowSegments.1 hp).1.1]) hends
          (fun t ht => by
            rw [sub_zero]; linarith [((outerLevels_spec j).2 t ht).1, le_abs_self t])
          hT (hX i)
        rw [image_union, image_union, (N i).image_straight,
          show rowSegments x (-1) (-(1 / 2)) ∪ (windowPlane 0 (1 / 2) '' (N i).lower ∪
            windowLines (N i).middle (N i).midLevel (N i).midWidth ∪
            windowPlane 0 (1 / 2) '' (N i).upper) ∪ rowSegments x (1 / 2) 1 =
            (N i).below ∪ windowLines (N i).middle (N i).midLevel (N i).midWidth ∪ (N i).above by
            simp only [NarrowTangle.below, NarrowTangle.above]; ac_rfl] at hW
        set F : ℝ → ℝ := fun y => (N i).midLevel + (N i).midWidth * y
        have hFb : ∀ t ∈ (someLevels j).image F, |t| < 3 / 4 := fun t ht => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
          obtain ⟨hu0, hu1⟩ := (someLevels_spec j).2 u hu
          have := abs_add_le (N i).midLevel ((N i).midWidth * u)
          have : |(N i).midWidth * u| ≤ (N i).midWidth := by
            rw [abs_mul, abs_of_pos hw, abs_of_pos hu0]
            exact mul_le_of_le_one_right hw.le (by linarith)
          show |(N i).midLevel + (N i).midWidth * u| < 3 / 4
          linarith
        have hflat : ∀ q ∈ planarLift ((N i).below ∪
            windowLines (N i).middle (N i).midLevel (N i).midWidth ∪ (N i).above),
            axisRadiusSq q.1 ≤ 25 / 64 := fun q hq => by
          have hb : |q.1 0| ≤ 5 / 8 := by
            rcases hq.1 with (hq' | ⟨⟨l, hl⟩, -⟩) | hq'
            exacts [(N i).abs_fst_le' hxs (p := (q.1 0, q.1 1)) (.inl hq'),
              by rw [show q.1 0 = _ from hl]; linarith [(N i).abs_middle_lt l],
              (N i).abs_fst_le' hxs (p := (q.1 0, q.1 1)) (.inr hq')]
          rw [axisRadiusSq, hq.2.1]
          nlinarith [sq_abs (q.1 0), abs_nonneg (q.1 0)]
        obtain ⟨W, hiso, hW'⟩ := hW.exists_meridiansAt hφ (T' := (someLevels j).image F)
          hflat (by
            rw [Finset.card_image_of_injective _ fun a b e => mul_left_cancel₀ hw.ne'
              (add_left_cancel e), (someLevels_spec j).1, (outerLevels_spec j).1])
          (fun t ht => by
            obtain ⟨t0, t1⟩ := (outerLevels_spec j).2 t ht
            rw [abs_lt]; constructor <;> linarith) hFb
        refine ⟨W, hiso, HoldsInBox.pullback_window hφ hw (by linarith) hlo hup
          (fun t ht => ?_) (by simp) (hW'.congr (by rw [Finset.empty_union]))⟩
        obtain ⟨h0, h1⟩ := (someLevels_spec j).2 t ht
        rw [abs_lt]; constructor <;> linarith
      choose W hiso hW using hmove
      refine ⟨W, hW, ?_⟩
      rw [SkeinModule.mk_eq_mk_of_isIsotopic hA, SkeinModule.mk_eq_mk_of_isIsotopic hB, heq]
      exact Finset.sum_congr rfl fun i _ => by rw [SkeinModule.mk_eq_mk_of_isIsotopic (hiso i)]
    have : Nonempty (ι → FramedLink I M) := ⟨fun _ => L 0⟩
    choose! W hW hWsum using step
    -- reduce in the straight parts
    choose V hV hVsum using fun i => hT i _ (hpos _ _ (N i).midWidth_pos.1) _ (fun j => W j i)
      someLevels fun j hj => ⟨(someLevels_spec j).1, fun t ht => by
        obtain ⟨h0, h1⟩ := (someLevels_spec j).2 t ht
        rw [abs_lt]; constructor <;> linarith, hW j hj i⟩
    have hmove : ∀ i k, ∃ V', (V i k).IsIsotopic V' ∧
        HoldsInBox φ C (U i k).framedPoints V' := by
      intro i k
      obtain ⟨hw, hlw⟩ := (N i).midWidth_pos
      obtain ⟨hlo, hup⟩ := (N i).level_below_above
      obtain ⟨-, -, h0⟩ := hL 0 (Nat.zero_le _)
      have hends : ∀ p ∈ windowLines (N i).middle (N i).midLevel (N i).midWidth,
          |p.2 - (N i).midLevel| = (N i).midWidth → p ∈ (N i).below ∪ (N i).above := by
        rintro ⟨p0, p1⟩ ⟨⟨l, hl⟩, -⟩ e
        obtain rfl : p0 = (N i).middle l := hl
        rcases eq_or_eq_neg_of_abs_eq e with e | e
        · exact .inr ((show p1 = (N i).midLevel + (N i).midWidth by linarith) ▸
            ((N i).ends_mem l).2)
        · exact .inl ((show p1 = (N i).midLevel - (N i).midWidth by linarith) ▸
            ((N i).ends_mem l).1)
      have hTk : ∀ p ∈ (T i k).lower ∪ (T i k).upper, |p.1| < 1 ∧ |p.2| ≤ 1 ∧ (|p.2| = 1 →
          windowPlane (N i).midLevel (N i).midWidth p ∈ (N i).below ∪ (N i).above) := by
        intro p hp
        refine ⟨((T i k).abs_fst_le p hp).trans_lt (by norm_num), ?_⟩
        rcases hp with hp | hp
        · obtain ⟨h0, h1⟩ := (T i k).isPlanarTangle_lower.level_mem hp
          refine ⟨abs_le.2 ⟨h0, by linarith⟩, fun e => ?_⟩
          have e' : p.2 = -1 := by rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith
          obtain ⟨l, rfl⟩ := (T i k).isPlanarTangle_lower.eq_low (by norm_num) hp e'
          refine .inl ?_
          rw [show windowPlane (N i).midLevel (N i).midWidth ((N i).middle l, -1) =
            ((N i).middle l, (N i).midLevel - (N i).midWidth) from Prod.ext rfl
              (by simp [windowPlane]; ring)]
          exact ((N i).ends_mem l).1
        · obtain ⟨h0, h1⟩ := (T i k).isPlanarTangle_upper.level_mem hp
          refine ⟨abs_le.2 ⟨by linarith, h1⟩, fun e => ?_⟩
          have e' : p.2 = 1 := by rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith
          obtain ⟨l, rfl⟩ := (T i k).isPlanarTangle_upper.eq_high (by norm_num) hp e'
          refine .inr ?_
          rw [show windowPlane (N i).midLevel (N i).midWidth ((N i).middle l, 1) =
            ((N i).middle l, (N i).midLevel + (N i).midWidth) from Prod.ext rfl
              (by simp [windowPlane])]
          exact ((N i).ends_mem l).2
      have hP := HoldsInBox.pushforward_window (Sout := ∅) hφ h0 hw (by linarith) hlo hup hends
        (by simp) hTk (hV i k)
      have hP' := hP.congr (Q' := planarLift ((N i).below ∪
        windowPlane (N i).midLevel (N i).midWidth '' ((T i k).lower ∪ (T i k).upper) ∪
          (N i).above)) (by simp)
      have hflat : ∀ q ∈ planarLift ((N i).below ∪
          windowPlane (N i).midLevel (N i).midWidth '' ((T i k).lower ∪ (T i k).upper) ∪
            (N i).above), axisRadiusSq q.1 ≤ 25 / 64 ∧ q.2 1 = 0 := fun q hq => by
        have hb : |q.1 0| ≤ 5 / 8 := by
          rcases hq.1 with (hq' | ⟨p, hp, e⟩) | hq'
          exacts [(N i).abs_fst_le' hxs (p := (q.1 0, q.1 1)) (.inl hq'),
            by rw [show q.1 0 = p.1 from (congrArg Prod.fst e).symm]; exact (T i k).abs_fst_le p hp,
            (N i).abs_fst_le' hxs (p := (q.1 0, q.1 1)) (.inr hq')]
        refine ⟨?_, by rw [hq.2.2]; simp [vertical]⟩
        rw [axisRadiusSq, hq.2.1]
        nlinarith [sq_abs (q.1 0), abs_nonneg (q.1 0)]
      obtain ⟨V', hiso, hV'⟩ := hP'.exists_moveLevels_all hφ (c := 25 / 64) (by norm_num) hflat
        (hψ i k) (hψ' i k) (hψout i k)
      refine ⟨V', hiso, hV'.congr ?_⟩
      rw [levelMove_image_planarLift, hU i k]
      rfl
    choose V' hiso hV' using hmove
    refine ⟨fun z => V' z.1 z.2, fun z => hV' z.1 z.2, ?_⟩
    rw [hsum, Finset.sum_congr rfl fun j hj => by
      rw [hWsum j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), Finset.smul_sum],
      Finset.sum_comm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_congr rfl fun k _ => (smul_smul (c i) (d i k) _), ← Finset.smul_sum,
      ← Finset.sum_congr rfl fun k _ => congrArg (d i k • ·)
        (SkeinModule.mk_eq_mk_of_isIsotopic (o := o) (R := R) (A := A) (hiso i k)),
      ← hVsum i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end Canon.Skein.Encircling

end
