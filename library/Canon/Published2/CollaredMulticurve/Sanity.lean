/-
Tests for multicurves with a collar.
-/
import Canon.Published2.CollaredMulticurve
import Canon.Published2.DehnTwist.Band.Sanity

/-!
# Tests for multicurves with a collar

* The multicurve of disjoint bands is two-sided, the collar fills the open bands, and the union of
  the cores is a compact set with a bicollar.
* Example: two parallel circles on the torus.
* A band taken twice gives no multicurve with a collar.
-/

namespace Published2.CollaredMulticurve.Sanity

open Set Topology DehnTwist
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
  (b : Fin n → AnnularBand I S) (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))

/-- The image of the multicurve is the union of the cores. -/
theorem range_curves : range (curves b) = ⋃ i, range (b i).core := by
  ext x
  simp [curves, mem_range, mem_iUnion]

include hb

/-- The multicurve of disjoint bands is two-sided. -/
theorem isTwoSided : (curves b).IsTwoSided := by
  refine ⟨(curves b).continuous.isClosedEmbedding fun p q h => ?_, ⟨bicollar b hb⟩⟩
  have h' : (bicollar b hb).toFun (p, 0) = (bicollar b hb).toFun (q, 0) := by
    rw [(bicollar b hb).zero, (bicollar b hb).zero, h]
  exact congrArg Prod.fst ((bicollar b hb).isOpenEmbedding.injective h')

/-- The collar fills the open bands. -/
theorem range_bicollar :
    range (bicollar b hb).toFun = ⋃ i, b i '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
  ext x
  simp only [mem_range, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨i, z⟩, t⟩, rfl⟩
    exact ⟨i, _, ⟨unitInterval.sigmoid_pos t, unitInterval.sigmoid_lt_one t⟩, rfl⟩
  · rintro ⟨i, ⟨z, s⟩, hs, rfl⟩
    have : s ∈ range unitInterval.sigmoid := by
      rw [unitInterval.range_sigmoid]
      exact hs
    obtain ⟨t, rfl⟩ := this
    exact ⟨((i, z), t), rfl⟩

/-- The union of the cores is a compact subset, and its inclusion has a bicollar. -/
theorem nonempty_bicollar_inclusion :
    IsCompact (⋃ i, range (b i).core) ∧
      Nonempty (ContinuousMap.mk (Subtype.val : (⋃ i, range (b i).core) → S)
        continuous_subtype_val).Bicollar := by
  rw [← range_curves b]
  refine ⟨isCompact_range (curves b).continuous, ?_⟩
  let e := (isTwoSided b hb).1.isEmbedding.toHomeomorph
  exact ⟨{
    toFun := (bicollar b hb).toFun.comp ⟨fun p => (e.symm p.1, p.2), by fun_prop⟩
    isOpenEmbedding := (bicollar b hb).isOpenEmbedding.comp
      (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
    zero := fun x => ((bicollar b hb).zero _).trans (congrArg Subtype.val (e.apply_symm_apply x)) }⟩

end General

/-! ### Circles on the torus -/

/-- Two bands on the torus, around the circles of second angle `0` and `π`. -/
noncomputable def torusBands : Fin 2 → AnnularBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
  ![BandSanity.torusBand 0, BandSanity.torusBand Real.pi]

/-- The two bands are disjoint. -/
theorem pairwise_torusBands :
    Pairwise fun i j => Disjoint (range (torusBands i)) (range (torusBands j)) := by
  have h : Disjoint (range (torusBands 0)) (range (torusBands 1)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨z, s⟩, rfl⟩ ⟨⟨w, t⟩, h⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h :
      Circle.exp (Real.pi + t - 1 / 2) = Circle.exp (0 + s - 1 / 2))
    have h₁ : (1 - 2 * m : ℝ) * Real.pi = s - t := by linarith
    have h₂ : |(1 - 2 * m : ℝ)| * Real.pi ≤ 1 := by
      rw [← abs_of_pos Real.pi_pos, ← abs_mul, h₁, abs_le]
      constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
    have h₃ : (1 : ℝ) ≤ |(1 - 2 * m : ℝ)| := by
      exact_mod_cast Int.one_le_abs (by omega : 1 - 2 * m ≠ 0)
    nlinarith [Real.pi_gt_three]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h
  · exact h.symm
  · exact (hij rfl).elim

/-- Example. The multicurve of these bands consists of the two circles. -/
theorem curves_torusBands (z : Circle) :
    curves torusBands (0, z) = (z, 1) ∧ curves torusBands (1, z) = (z, Circle.exp Real.pi) :=
  ⟨(BandSanity.core_torusBand 0 z).trans (by rw [Circle.exp_zero]),
    BandSanity.core_torusBand Real.pi z⟩

/-- A band taken twice gives no multicurve with a collar. -/
theorem isEmpty_bicollar (b : AnnularBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    IsEmpty (curves fun _ : Fin 2 => b).Bicollar := by
  refine ⟨fun C => ?_⟩
  have h : C.toFun ((0, 1), 0) = C.toFun ((1, 1), 0) := by
    rw [C.zero, C.zero]
    rfl
  exact zero_ne_one (congrArg (fun p => p.1.1) (C.isOpenEmbedding.injective h))

end Published2.CollaredMulticurve.Sanity
