import Canon.RepresentationTheory.GeometricLanglands.Hecke.Stratification
import Mathlib.Tactic.Group

noncomputable section

open CategoryTheory Matrix.GeneralLinearGroup AlgebraicGeometry

namespace HeckeStratificationSanity

/-- For `n = 1`, `P_{1,m}^{++}` is the single element `(m)`. -/
theorem partitionWeights_one (m : ℕ) : partitionWeights 1 m = {fun _ => (m : ℤ)} := by
  ext μ
  simp only [partitionWeights, dominantWeights, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Fin.sum_univ_one]
  constructor
  · rintro ⟨-, -, h⟩
    funext i
    rw [Subsingleton.elim i 0, h]
  · rintro rfl
    exact ⟨fun _ _ _ => le_rfl, fun _ => Int.natCast_nonneg m, rfl⟩

/-- Degenerate: `GL_0` has no partition of `1` (its only weight has sum `0`). -/
theorem partitionWeights_zero_one : partitionWeights 0 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun μ ⟨_, _, h⟩ => by simp at h

/-- Non-instance: `(0, 1)` is not dominant, so it is not in `P_{2,1}^{++}`. -/
theorem not_mem_partitionWeights_increasing : ![0, 1] ∉ partitionWeights 2 1 := by
  rintro ⟨h, -, -⟩
  have h' : Antitone (![0, 1] : Fin 2 → ℤ) := h
  have := h' (show (0 : Fin 2) ≤ 1 by decide)
  simp at this

/-- Non-instance: `(2, -1)` is dominant with sum `1` but has a negative part. -/
theorem not_mem_partitionWeights_negative : ![2, -1] ∉ partitionWeights 2 1 := by
  rintro ⟨-, h, -⟩
  have := h 1
  simp at this

/-- `t^a ∈ GL_1(ℚ((t)))`. -/
def tPowGL (a : ℤ) : GL (Fin 1) (LaurentSeries ℚ) :=
  ⟨!![HahnSeries.single a 1], !![HahnSeries.single (-a) 1],
    by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, HahnSeries.single_mul_single],
    by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, HahnSeries.single_mul_single]⟩

/-- On `GL_1`, position `≤ (m)` means `ord g ≥ -m` and `ord g⁻¹ ≥ m`, i.e. `M = M''(m·x)`. -/
theorem isBoundedModification_fin_one_iff (m : ℤ) (g : GL (Fin 1) (LaurentSeries ℚ)) :
    IsBoundedModification ![m] g ↔
      ((-m : ℤ) : WithTop ℤ) ≤ ((g : Matrix (Fin 1) (Fin 1) (LaurentSeries ℚ)) 0 0).orderTop ∧
      ((m : ℤ) : WithTop ℤ) ≤
        (((g⁻¹ : GL (Fin 1) (LaurentSeries ℚ)) : Matrix (Fin 1) (Fin 1) (LaurentSeries ℚ))
          0 0).orderTop := by
  constructor
  · intro h
    simpa [Matrix.det_unique] using h 1 le_rfl (fun _ => 0) (fun _ => 0)
  · rintro ⟨h1, h2⟩ i hi r c
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · simp [Matrix.det_isEmpty]
    · obtain rfl : r = fun _ => 0 := Subsingleton.elim _ _
      obtain rfl : c = fun _ => 0 := Subsingleton.elim _ _
      simpa [Matrix.det_unique] using And.intro h1 h2

lemma tPowGL_val (a : ℤ) :
    (tPowGL a : Matrix (Fin 1) (Fin 1) (LaurentSeries ℚ)) 0 0 = HahnSeries.single a 1 := rfl

lemma tPowGL_inv_val (a : ℤ) : (((tPowGL a)⁻¹ : GL (Fin 1) (LaurentSeries ℚ)) :
    Matrix (Fin 1) (Fin 1) (LaurentSeries ℚ)) 0 0 = HahnSeries.single (-a) 1 := rfl

/-- `M = t^{-1}O ⊃ M'' = O` is a modification of type `(1)`. -/
theorem isBoundedModification_tPow : IsBoundedModification ![1] (tPowGL (-1)) := by
  rw [isBoundedModification_fin_one_iff, tPowGL_val, tPowGL_inv_val,
    HahnSeries.orderTop_single one_ne_zero, HahnSeries.orderTop_single one_ne_zero]
  exact ⟨by decide, by decide⟩

/-- Non-instance: the trivial modification `M = M''` is not of type `(1)`. -/
theorem not_isBoundedModification_one :
    ¬ IsBoundedModification ![1] (1 : GL (Fin 1) (LaurentSeries ℚ)) := by
  rw [isBoundedModification_fin_one_iff]
  rintro ⟨-, h⟩
  rw [inv_one, Units.val_one, Matrix.one_apply_eq, HahnSeries.orderTop_one] at h
  exact absurd h (by decide)

/-- Non-instance: `M = t^{-1}O` is not of type `(0)`. -/
theorem not_isBoundedModification_tPow_zero : ¬ IsBoundedModification ![0] (tPowGL (-1)) := by
  rw [isBoundedModification_fin_one_iff, tPowGL_val, HahnSeries.orderTop_single one_ne_zero]
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-- `diag(t^a, t^b) ∈ GL_2(ℚ((t)))`. -/
def diagT (a b : ℤ) : GL (Fin 2) (LaurentSeries ℚ) :=
  ⟨!![HahnSeries.single a 1, 0; 0, HahnSeries.single b 1],
    !![HahnSeries.single (-a) 1, 0; 0, HahnSeries.single (-b) 1],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
        HahnSeries.single_zero_one, mul_zero, zero_mul, add_zero, zero_add, HahnSeries.coeff_one,
        HahnSeries.coeff_zero, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, Matrix.one_apply_ne],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_two, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
        HahnSeries.single_zero_one, mul_zero, zero_mul, add_zero, zero_add, HahnSeries.coeff_one,
        HahnSeries.coeff_zero, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, Matrix.one_apply_ne]⟩

lemma diagT_inv (a b : ℤ) : (diagT a b)⁻¹ = diagT (-a) (-b) := by
  rw [inv_eq_iff_mul_eq_one]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [diagT, neg_neg, Fin.zero_eta, Fin.isValue, Fin.mk_one, Units.val_mul,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, HahnSeries.single_mul_single,
      add_neg_cancel, mul_one, HahnSeries.single_zero_one, mul_zero, zero_mul, add_zero, zero_add,
      HahnSeries.coeff_one, HahnSeries.coeff_zero, Units.val_one, Nat.reduceAdd, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_eq, Matrix.one_apply_ne]

/-- `M = t^{-2}O ⊕ O ⊃ M'' = O²` is of type `(2, 0)`: the minors of `g⁻¹ = diag(t², 1)` are
bounded below by the `w₀λ` sums `λ_2 = 0` and `λ_2 + λ_1 = 2`, not by the `λ` sums `2, 2`. -/
theorem isBoundedModification_diagT : IsBoundedModification ![2, 0] (diagT (-2) 0) := by
  intro i hi r c
  rw [diagT_inv]
  interval_cases i
  · simp only [Finset.univ_eq_empty, Nat.succ_eq_add_one, Nat.reduceAdd, Finset.sum_empty,
      neg_zero, WithTop.coe_zero, Int.reduceNeg, Matrix.submatrix_empty, Matrix.det_fin_zero,
      HahnSeries.orderTop_one, Std.le_refl, neg_neg, and_self]
  · constructor <;>
    · obtain ⟨r, rfl⟩ : ∃ a, r = fun _ => a := ⟨r 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
      obtain ⟨c, rfl⟩ : ∃ a, c = fun _ => a := ⟨c 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
      fin_cases r <;> fin_cases c <;>
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Nat.succ_eq_add_one,
          Nat.reduceAdd, Finset.sum_singleton, Fin.castLE_zero, Matrix.cons_val_zero,
          Int.reduceNeg, WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_ofNat, diagT,
          HahnSeries.single_zero_one, neg_neg, neg_zero, Fin.zero_eta, Fin.mk_one,
          Matrix.det_unique, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_fin_one, Matrix.cons_val_one, ne_eq, one_ne_zero, not_false_eq_true,
          HahnSeries.orderTop_single, Std.le_refl, HahnSeries.orderTop_zero, le_top,
          HahnSeries.orderTop_one, Fin.rev_zero, Fin.reduceLast, WithTop.coe_zero,
          Nat.ofNat_nonneg'] <;>
        decide
  · constructor <;>
    · simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Fin.sum_univ_two]
      generalize r 0 = a0, r 1 = a1, c 0 = b0, c 1 = b1
      fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.castLE_refl,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, zero_add,
          Int.reduceNeg, WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_ofNat, diagT,
          HahnSeries.single_zero_one, neg_neg, neg_zero, Fin.zero_eta, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val', HahnSeries.single_mul_single, Int.reduceAdd, mul_one,
          one_mul, mul_zero, zero_mul, sub_self, sub_zero, zero_sub, HahnSeries.orderTop_zero,
          le_top, ne_eq, one_ne_zero, not_false_eq_true, HahnSeries.orderTop_single, Std.le_refl,
          HahnSeries.orderTop_neg, Fin.rev_zero, Fin.reduceLast, Fin.reduceRev]

/-- Non-instance: `diag(t^{-2}, 1)` is not of type `(1, 1)`, since `(2, 0) ≰ (1, 1)`. -/
theorem not_isBoundedModification_diagT_one_one :
    ¬ IsBoundedModification ![1, 1] (diagT (-2) 0) := by
  intro h
  have := (h 1 (by decide) (fun _ => 0) (fun _ => 0)).1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Nat.succ_eq_add_one,
    Nat.reduceAdd, Finset.sum_singleton, Fin.castLE_zero, Matrix.cons_val_zero, Int.reduceNeg,
    WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_one, diagT, HahnSeries.single_zero_one,
    neg_neg, neg_zero, Matrix.det_unique, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, ne_eq, one_ne_zero, not_false_eq_true,
    HahnSeries.orderTop_single, WithTop.coe_ofNat] at this
  exact absurd this (by decide)

/-- `Gr_{GL_n} = GL_n(K)/GL_n(O)` over `ℚ`. -/
abbrev GrGL (n : ℕ) : Type :=
  GL (Fin n) (LaurentSeries ℚ) ⧸ (map (n := Fin n) (HahnSeries.ofPowerSeries ℤ ℚ)).range

/-- The identity fibre identification of the universal modification `Gr → Unit`. -/
def univFiber (n : ℕ) (b : Unit) : {z : GrGL n // (fun _ => ()) z = b} ≃ GrGL n :=
  Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _

lemma zero_le_orderTop_coe (f : PowerSeries ℚ) :
    0 ≤ (HahnSeries.ofPowerSeries ℤ ℚ f).orderTop :=
  HahnSeries.le_orderTop_iff_forall.mpr fun j hj => by
    rw [PowerSeries.coeff_coe, if_pos (by exact_mod_cast hj)]

lemma orderTop_unit_eq_zero (u : GL (Fin 1) (PowerSeries ℚ)) :
    (HahnSeries.ofPowerSeries ℤ ℚ ((u : Matrix (Fin 1) (Fin 1) (PowerSeries ℚ)) 0 0)).orderTop
      = 0 := by
  have hu : (u : Matrix (Fin 1) (Fin 1) (PowerSeries ℚ)) 0 0 *
      ((u⁻¹ : GL (Fin 1) (PowerSeries ℚ)) : Matrix (Fin 1) (Fin 1) (PowerSeries ℚ)) 0 0 = 1 := by
    have := congrFun (congrFun u.mul_inv 0) 0
    simpa [Matrix.mul_apply] using this
  have h := congrArg (fun x => (HahnSeries.ofPowerSeries ℤ ℚ x).orderTop) hu
  simp only [map_mul, map_one, HahnSeries.orderTop_mul, HahnSeries.orderTop_one] at h
  exact le_antisymm (h ▸ le_add_of_nonneg_right (zero_le_orderTop_coe _)) (zero_le_orderTop_coe _)

/-- Non-instance: the base point `M = M''` is not in `xHn^{(1)}`. -/
theorem one_not_mem_boundedHeckeStack :
    (QuotientGroup.mk 1 : GrGL 1) ∉ boundedHeckeStack (fun _ => ()) (univFiber 1) ![1] :=
  fun h => not_isBoundedModification_one (h 1 rfl)

/-- Non-instance: `M = t^{-1}O` is not in `xHn^{(0)}`. -/
theorem tPow_not_mem_boundedHeckeStack_zero :
    (QuotientGroup.mk (tPowGL (-1)) : GrGL 1) ∉
      boundedHeckeStack (fun _ => ()) (univFiber 1) ![0] :=
  fun h => not_isBoundedModification_tPow_zero (h _ rfl)

/-- `M = t^{-1}O` is in `xHn^{(1)}`: every representative `t^{-1}u`, `u ∈ GL_1(O)`, is bounded. -/
theorem tPow_mem_boundedHeckeStack :
    (QuotientGroup.mk (tPowGL (-1)) : GrGL 1) ∈
      boundedHeckeStack (fun _ => ()) (univFiber 1) ![1] := by
  intro g hg
  have hg' : (QuotientGroup.mk (tPowGL (-1)) : GrGL 1) = QuotientGroup.mk g := hg
  obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hg')
  obtain rfl : g = tPowGL (-1) * map (HahnSeries.ofPowerSeries ℤ ℚ) u := by
    rw [hu, mul_inv_cancel_left]
  rw [isBoundedModification_fin_one_iff, mul_inv_rev, ← map_inv]
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, Matrix.GeneralLinearGroup.map_apply,
    HahnSeries.orderTop_mul, orderTop_unit_eq_zero]
  rw [tPowGL_val, tPowGL_inv_val, HahnSeries.orderTop_single one_ne_zero,
    HahnSeries.orderTop_single one_ne_zero, add_zero, zero_add]
  exact ⟨by decide, by decide⟩

/-- The trivial modification `M = M''` lies in `xHn^0` for every `n`. -/
theorem one_mem_boundedHeckeStack_zero (n : ℕ) :
    (QuotientGroup.mk 1 : GrGL n) ∈ boundedHeckeStack (fun _ => ()) (univFiber n) 0 := by
  intro g hg
  have hg' : (QuotientGroup.mk 1 : GrGL n) = QuotientGroup.mk g := hg
  obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hg')
  rw [inv_one, one_mul] at hu
  subst hu
  have minor (w : GL (Fin n) (PowerSeries ℚ)) (i : ℕ) (r c : Fin i → Fin n) :
      0 ≤ (((map (HahnSeries.ofPowerSeries ℤ ℚ) w : GL (Fin n) (LaurentSeries ℚ)) :
        Matrix (Fin n) (Fin n) (LaurentSeries ℚ)).submatrix r c).det.orderTop := by
    have : ((map (HahnSeries.ofPowerSeries ℤ ℚ) w : GL (Fin n) (LaurentSeries ℚ)) :
        Matrix (Fin n) (Fin n) (LaurentSeries ℚ)).submatrix r c =
        (HahnSeries.ofPowerSeries ℤ ℚ).mapMatrix
          ((w : Matrix (Fin n) (Fin n) (PowerSeries ℚ)).submatrix r c) := rfl
    rw [this, ← RingHom.map_det]
    exact zero_le_orderTop_coe _
  intro i hi r c
  simp only [Pi.zero_apply, Finset.sum_const_zero, neg_zero, WithTop.coe_zero]
  rw [← map_inv]
  exact ⟨minor u i r c, minor u⁻¹ i r c⟩

lemma latticeOrder_fin_one (g : GL (Fin 1) (LaurentSeries ℚ))
    (v : {s : Finset (Fin 1) // s.card = 1} → LaurentSeries ℚ) :
    latticeOrder g 1 v = ((((g⁻¹ : GL (Fin 1) (LaurentSeries ℚ)) :
      Matrix (Fin 1) (Fin 1) (LaurentSeries ℚ)) 0 0) * v ⟨{0}, rfl⟩).orderTop := by
  have hu : (Finset.univ : Finset {s : Finset (Fin 1) // s.card = 1}) = {⟨{0}, rfl⟩} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun s _ => Subtype.ext (by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.2
      rw [ha, Subsingleton.elim a 0])⟩
  simp only [latticeOrder, hu, Finset.inf_singleton, Finset.sum_singleton, Matrix.det_unique,
    Matrix.submatrix_apply, Finset.orderEmbOfFin_singleton]

/-- `t` is a nowhere-vanishing section of `Λ^1 M` for `M = tO`. -/
theorem latticeOrder_tPow : latticeOrder (tPowGL 1) 1 (fun _ => HahnSeries.single 1 1) = 0 := by
  rw [latticeOrder_fin_one]
  simp [tPowGL, HahnSeries.single_mul_single]

/-- Relative to the trivial lattice `O`, the order is that of the coordinate: `ord t = 1`. -/
theorem latticeOrder_one : latticeOrder (1 : GL (Fin 1) (LaurentSeries ℚ)) 1
    (fun _ => HahnSeries.single (1 : ℤ) (1 : ℚ)) = 1 := by
  rw [latticeOrder_fin_one]
  simp [HahnSeries.orderTop_single]

/-- The local datum `M = tO ⊂ M'' = O`, `κ_1 = t`. -/
def datumT : GL (Fin 1) (LaurentSeries ℚ) ×
    ∀ i : Fin 1, {s : Finset (Fin 1) // s.card = (i : ℕ) + 1} → LaurentSeries ℚ :=
  (tPowGL 1, fun _ _ => HahnSeries.single 1 1)

/-- `κ_1 = t` has order `0` in `M = tO` and `1` in `M'' = O`: `(d1, d2) = ((0), (1))`. -/
theorem datumT_mem : datumT ∈ zeroPoleStratum ![0] ![1] := by
  refine ⟨fun a b => ?_, ?_, fun i => ?_⟩
  · fin_cases a; fin_cases b; simp [datumT, tPowGL, HahnSeries.orderTop_single]
  · simp [datumT, tPowGL, HahnSeries.orderTop_single]
  · fin_cases i
    show latticeOrder (tPowGL 1) 1 (fun _ => HahnSeries.single 1 1) = _ ∧
      latticeOrder (1 : GL (Fin 1) (LaurentSeries ℚ)) 1 (fun _ => HahnSeries.single 1 1) = _
    rw [latticeOrder_tPow, latticeOrder_one]
    simp

/-- Non-instance: with the roles of `M` and `M''` swapped the datum is not in the stratum. -/
theorem datumT_not_mem_swapped : datumT ∉ zeroPoleStratum ![1] ![0] := by
  rintro ⟨-, -, h⟩
  have h0 := (h 0).1
  change latticeOrder (tPowGL 1) 1 (fun _ => HahnSeries.single 1 1) = _ at h0
  rw [latticeOrder_tPow] at h0
  simp at h0

/-- Degenerate: the trivial modification `M = M''` (length `0`) lies in no stratum. -/
theorem one_not_mem_zeroPoleStratum (n : ℕ) (d1 d2 : Fin n → ℕ)
    (κ : ∀ i : Fin n, {s : Finset (Fin n) // s.card = (i : ℕ) + 1} → LaurentSeries ℚ) :
    ((1 : GL (Fin n) (LaurentSeries ℚ)), κ) ∉ zeroPoleStratum d1 d2 := by
  rintro ⟨-, h, -⟩
  simp at h

/-- `g = [[t, 0], [1, 1]]`, a representative of `M = tO ⊕ O ⊂ O²`; `g⁻¹ = [[t⁻¹, 0], [-t⁻¹, 1]]`. -/
def gLow : GL (Fin 2) (LaurentSeries ℚ) :=
  ⟨!![HahnSeries.single 1 1, 0; 1, 1],
    !![HahnSeries.single (-1) 1, 0; -HahnSeries.single (-1) 1, 1],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Int.reduceNeg, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, HahnSeries.single_mul_single, add_neg_cancel,
        mul_one, one_mul, HahnSeries.single_zero_one, mul_neg, zero_mul, mul_zero, neg_zero,
        add_zero, zero_add, HahnSeries.coeff_one, HahnSeries.coeff_zero, Matrix.one_apply_eq,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Int.reduceNeg, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, HahnSeries.single_mul_single, neg_add_cancel,
        mul_one, HahnSeries.single_zero_one, neg_mul, mul_zero, add_zero, zero_add,
        HahnSeries.coeff_one, HahnSeries.coeff_zero, Matrix.one_apply_eq, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true, Matrix.one_apply_ne]⟩

/-- `κ_1 = e_2` and `κ_2 = t·e_1∧e_2`, in Plücker coordinates on `Λ^i K²`. -/
def kappaLow : ∀ i : Fin 2, {s : Finset (Fin 2) // s.card = (i : ℕ) + 1} → LaurentSeries ℚ
  | 0, s => if (1 : Fin 2) ∈ s.1 then 1 else 0
  | 1, _ => HahnSeries.single 1 1

lemma univ_card_eq_one : (Finset.univ : Finset {s : Finset (Fin 2) // s.card = 1}) =
    {⟨{0}, rfl⟩, ⟨{1}, rfl⟩} := by
  decide

lemma univ_card_eq_two : (Finset.univ : Finset {s : Finset (Fin 2) // s.card = 2}) =
    {⟨Finset.univ, rfl⟩} := by
  decide

lemma orderEmbOfFin_univ_two :
    ⇑((Finset.univ : Finset (Fin 2)).orderEmbOfFin (rfl : Finset.univ.card = 2)) = id :=
  (Finset.orderEmbOfFin_unique _ (fun x => Finset.mem_univ x) strictMono_id).symm

/-- `M = tO ⊕ O ⊂ O²`, `κ_1 = e_2`, `κ_2 = t·e_1∧e_2`: `κ_1` generates `Λ^1 M` at the second
coordinate (`d1_1 = 0`, `d2_1 = 0`), and `κ_2 = t·e_1∧e_2` generates `Λ^2 M = t·Λ^2 O²`
(`d1_2 = 0`) but vanishes to order `1` in `Λ^2 O²` (`d2_2 = 1`). -/
theorem gLow_kappaLow_mem : (gLow, kappaLow) ∈ zeroPoleStratum ![0, 0] ![0, 1] := by
  refine ⟨fun a b => ?_, ?_, fun i => ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, gLow, Int.reduceNeg, Fin.zero_eta,
        Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, one_ne_zero, not_false_eq_true,
        HahnSeries.orderTop_single, WithTop.coe_one, zero_le_one, HahnSeries.orderTop_zero,
        le_top, HahnSeries.orderTop_one, Std.le_refl]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, gLow, Int.reduceNeg, Matrix.det_fin_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_one, sub_zero, ne_eq, one_ne_zero,
      not_false_eq_true, HahnSeries.orderTop_single, WithTop.coe_one]
  · fin_cases i
    · simp only [latticeOrder, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, univ_card_eq_one, gLow, Int.reduceNeg, Units.inv_mk,
        Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, kappaLow, mul_ite, mul_one, mul_zero,
        Finset.mem_singleton, one_ne_zero, ↓reduceIte, implies_true,
        Finset.sum_insert_of_eq_zero_if_notMem, Finset.sum_singleton,
        Finset.orderEmbOfFin_singleton, Matrix.cons_val_one, Finset.inf_insert,
        Matrix.cons_val_zero, HahnSeries.orderTop_zero, Finset.inf_singleton,
        HahnSeries.orderTop_one, le_top, inf_of_le_right, CharP.cast_eq_zero, WithTop.coe_zero,
        inv_one, Units.val_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
        Matrix.one_apply_eq, and_self]
    · simp only [latticeOrder, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, univ_card_eq_two, gLow, Int.reduceNeg, Units.inv_mk,
        Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, kappaLow, Finset.sum_singleton, orderEmbOfFin_univ_two, id_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, HahnSeries.orderTop_mul, ne_eq, one_ne_zero,
        not_false_eq_true, HahnSeries.orderTop_single, WithTop.coe_one, Finset.inf_singleton,
        mul_one, mul_neg, zero_mul, neg_zero, sub_zero,
        WithTop.LinearOrderedAddCommGroup.coe_neg,
        LinearOrderedAddCommGroupWithTop.isAddUnit_iff, WithTop.one_ne_top,
        IsAddUnit.neg_add_cancel, CharP.cast_eq_zero, WithTop.coe_zero, inv_one, Units.val_one,
        Matrix.one_apply_eq, zero_ne_one, Matrix.one_apply_ne, mul_zero,
        HahnSeries.orderTop_one, zero_add, Nat.cast_one, and_self]

/-- `κ_1 = e_1` and `κ_2 = t·e_1∧e_2`, in Plücker coordinates on `Λ^i K²`. -/
def kappaD : ∀ i : Fin 2, {s : Finset (Fin 2) // s.card = (i : ℕ) + 1} → LaurentSeries ℚ
  | 0, s => if (0 : Fin 2) ∈ s.1 then 1 else 0
  | 1, _ => HahnSeries.single 1 1

/-- Non-instance: `M = t^{-1}O ⊕ t²O` has `ord det = 1`, and with `κ` its orders are those of the
stratum `((1, 0), (0, 1))`, but `M ⊄ M'' = O²` (the entry `t^{-1}`), so it lies in no stratum. -/
theorem diagT_kappaD_not_mem : (diagT (-1) 2, kappaD) ∉ zeroPoleStratum ![1, 0] ![0, 1] := by
  rintro ⟨h, -, -⟩
  have := h 0 0
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, diagT, Int.reduceNeg, neg_neg, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, ne_eq,
    one_ne_zero, not_false_eq_true, HahnSeries.orderTop_single,
    WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_one] at this
  exact absurd this (by decide)

section RelativePosition

universe u

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {Bun Xo : Type u}

/-- Agreement: the fibre of the relative position over `G(O) t^χ G(O)` is `stratum χ`. -/
theorem relativePosition_eq_tPow_iff (Hc : HeckeCorrespondence k H Bun Xo)
    (lam : H →ₐc[k] LaurentPolynomial k) (z : Hc.hecke) :
    Hc.relativePosition z = DoubleCoset.mk _ _ (AffineGrassmannian.tPow k H lam) ↔
      z ∈ Hc.stratum lam := by
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (Hc.fiberGr (Hc.hRight z) ⟨z, rfl⟩)
  have hpos : Hc.relativePosition z = DoubleCoset.mk _ _ g₀ := by
    simp only [HeckeCorrespondence.relativePosition]; rw [← hg₀]; rfl
  simp only [HeckeCorrespondence.stratum, AffineGrassmannian.cartanOrbit, Set.mem_ofPred_eq,
    Set.mem_range]
  rw [hpos, ← hg₀, DoubleCoset.eq]
  constructor
  · rintro ⟨h, hh, k', hk', he⟩
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hh
    refine ⟨a⁻¹, QuotientGroup.eq.mpr ?_⟩
    have : (ArcGroup.toLoopGroup k H k a⁻¹ * AffineGrassmannian.tPow k H lam)⁻¹ * g₀ = k'⁻¹ := by
      rw [he, map_inv]; group
    rw [this]
    exact inv_mem hk'
  · rintro ⟨a, ha⟩
    obtain ⟨c, hc⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp ha)
    refine ⟨(ArcGroup.toLoopGroup k H k a)⁻¹, inv_mem (MonoidHom.mem_range.mpr ⟨a, rfl⟩),
      (ArcGroup.toLoopGroup k H k c)⁻¹, inv_mem (MonoidHom.mem_range.mpr ⟨c, rfl⟩), ?_⟩
    rw [hc]; group

/-- The trivial stratum: relative position `G(O)` exactly when the point of `Gr` is the base
point (the modification extends across `x`). -/
theorem relativePosition_eq_one_iff (Hc : HeckeCorrespondence k H Bun Xo) (z : Hc.hecke) :
    Hc.relativePosition z = DoubleCoset.mk _ _ 1 ↔
      Hc.fiberGr (Hc.hRight z) ⟨z, rfl⟩ = (QuotientGroup.mk 1 : AffineGrassmannian k H k) := by
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (Hc.fiberGr (Hc.hRight z) ⟨z, rfl⟩)
  have hpos : Hc.relativePosition z = DoubleCoset.mk _ _ g₀ := by
    simp only [HeckeCorrespondence.relativePosition]; rw [← hg₀]; rfl
  rw [hpos, ← hg₀, DoubleCoset.eq, eq_comm, QuotientGroup.eq]
  constructor
  · rintro ⟨h, hh, k', hk', he⟩
    have : (1 : LoopGroup k H k)⁻¹ * g₀ = (k' * (h * g₀ * k')⁻¹ * h)⁻¹ := by group
    rw [this, ← he, inv_one, mul_one]
    exact inv_mem (mul_mem hk' hh)
  · intro hm
    exact ⟨1, one_mem _, g₀⁻¹, inv_mem (by simpa using hm), by group⟩

end RelativePosition

/-- `Γ(Gr, F) = ℚ × ℚ` on the one-object category. -/
def secs : Discrete PUnit.{1} ⥤ ModuleCat.{0} ℚ :=
  (Functor.const (Discrete PUnit.{1})).obj (ModuleCat.of ℚ (ℚ × ℚ))

/-- `Fun(Isom) = ℚ × ℚ` acting on `Γ = ℚ × ℚ` by multiplication. -/
def mulAct (F : Discrete PUnit.{1}) : ℚ × ℚ →+* Module.End ℚ (secs.obj F) :=
  (Algebra.lmul ℚ (ℚ × ℚ)).toRingHom

/-- `Γ_Hecke` with unit section the first projection `ε = fst`. -/
def gammaEx : Discrete PUnit.{1} ⥤ ModuleCat.{0} ℚ :=
  Functor.gammaHecke secs mulAct (fun _ _ _ => rfl) (RingHom.fst ℚ ℚ)

/-- `(0, 1)`, killed by the unit section, vanishes in the fibre at the unit. -/
theorem gammaEx_kills : (Submodule.Quotient.mk ((0 : ℚ), (1 : ℚ)) : gammaEx.obj ⟨⟨⟩⟩) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span
    ⟨((0 : ℚ), (1 : ℚ)), by simp, ((0 : ℚ), (1 : ℚ)), by
      change ((0 : ℚ), (1 : ℚ)) * ((0 : ℚ), (1 : ℚ)) = _; simp⟩)

/-- `(1, 0)` survives in the fibre at the unit: `Γ_Hecke` is not zero. -/
theorem gammaEx_survives : (Submodule.Quotient.mk ((1 : ℚ), (0 : ℚ)) : gammaEx.obj ⟨⟨⟩⟩) ≠ 0 := by
  intro h
  have h' := (Submodule.Quotient.mk_eq_zero _).mp h
  have hle : Submodule.span ℚ {y : ℚ × ℚ | ∃ a ∈ RingHom.ker (RingHom.fst ℚ ℚ), ∃ x,
      mulAct ⟨⟨⟩⟩ a x = y} ≤ LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, ⟨x1, x2⟩, rfl⟩
    change (a * ((x1, x2) : ℚ × ℚ)).1 = 0
    rw [RingHom.mem_ker] at ha
    simp [Prod.fst_mul, show a.1 = 0 from ha]
  have := hle h'
  simp at this

end HeckeStratificationSanity
