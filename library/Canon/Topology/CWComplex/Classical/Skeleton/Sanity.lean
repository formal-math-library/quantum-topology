import Canon.Topology.CWComplex.Classical.Skeleton
import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Manifold3.LensSpace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Metric Set Topology

universe u v

noncomputable section

namespace SkeletonSanity

theorem unitDisk_zero :
    EuclideanSpace.closedUnitDisk 0 = {0} ∧ EuclideanSpace.openUnitDisk 0 = {0} := by
  constructor <;> ext x <;> rw [show x = 0 from PiLp.ext fun i => i.elim0] <;>
    simp [EuclideanSpace.closedUnitDisk, EuclideanSpace.openUnitDisk]

theorem single_mem_unitDisk_one :
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
      EuclideanSpace.closedUnitDisk 1 \ EuclideanSpace.openUnitDisk 1 := by
  simp [EuclideanSpace.closedUnitDisk, EuclideanSpace.openUnitDisk]

theorem not_mem_unitDisk_two :
    (!₂[4 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2)) ∉ EuclideanSpace.closedUnitDisk 2 := by
  rw [EuclideanSpace.closedUnitDisk, mem_closedBall_zero_iff, EuclideanSpace.norm_eq, not_le,
    Real.lt_sqrt zero_le_one]
  norm_num [Fin.sum_univ_two]

theorem mem_closedUnitDisk_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ EuclideanSpace.closedUnitDisk n ↔ ∑ i, x i ^ 2 ≤ 1 := by
  rw [EuclideanSpace.closedUnitDisk, mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
    Real.sqrt_le_one]
  simp

theorem mem_openUnitDisk_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ EuclideanSpace.openUnitDisk n ↔ ∑ i, x i ^ 2 < 1 := by
  rw [EuclideanSpace.openUnitDisk, mem_ball_zero_iff, EuclideanSpace.norm_eq,
    Real.sqrt_lt' one_pos]
  simp

theorem mem_openUnitDisk_two :
    (!₂[3 / 5, 3 / 5] : EuclideanSpace ℝ (Fin 2)) ∈ EuclideanSpace.openUnitDisk 2 := by
  rw [mem_openUnitDisk_iff]
  norm_num [Fin.sum_univ_two]

theorem not_mem_openUnitDisk_two :
    (!₂[4 / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2)) ∉ EuclideanSpace.openUnitDisk 2 := by
  rw [mem_openUnitDisk_iff]
  norm_num [Fin.sum_univ_two]

theorem openUnitDisk_subset_closedUnitDisk (n : ℕ) :
    EuclideanSpace.openUnitDisk n ⊆ EuclideanSpace.closedUnitDisk n :=
  ball_subset_closedBall

theorem closedUnitDisk_diff_openUnitDisk (n : ℕ) :
    EuclideanSpace.closedUnitDisk n \ EuclideanSpace.openUnitDisk n =
      {x | ‖x‖ = 1} := by
  ext x
  simp only [EuclideanSpace.closedUnitDisk, EuclideanSpace.openUnitDisk, mem_sdiff,
    mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, mem_ofPred_eq]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem interior_closedUnitDisk (n : ℕ) :
    interior (EuclideanSpace.closedUnitDisk n) = EuclideanSpace.openUnitDisk n :=
  interior_closedBall 0 one_ne_zero

theorem closure_openUnitDisk (n : ℕ) :
    closure (EuclideanSpace.openUnitDisk n) = EuclideanSpace.closedUnitDisk n :=
  closure_ball 0 one_ne_zero

theorem frontier_closedUnitDisk (n : ℕ) :
    frontier (EuclideanSpace.closedUnitDisk n) = sphere 0 1 :=
  frontier_closedBall 0 one_ne_zero

theorem frontier_closedUnitDisk_zero : frontier (EuclideanSpace.closedUnitDisk 0) = ∅ := by
  rw [frontier_closedUnitDisk]
  ext x
  simp [show x = 0 from PiLp.ext fun i => i.elim0]

theorem single_mem_frontier_closedUnitDisk (n : ℕ) (i : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ∈ frontier (EuclideanSpace.closedUnitDisk n) ∧
      EuclideanSpace.single i (1 : ℝ) ∉ EuclideanSpace.openUnitDisk n := by
  rw [frontier_closedUnitDisk]
  simp [EuclideanSpace.openUnitDisk]

theorem isCompact_closedUnitDisk (n : ℕ) : IsCompact (EuclideanSpace.closedUnitDisk n) :=
  isCompact_closedBall 0 1

theorem isOpen_openUnitDisk (n : ℕ) : IsOpen (EuclideanSpace.openUnitDisk n) :=
  isOpen_ball

theorem not_isOpen_closedUnitDisk_one : ¬ IsOpen (EuclideanSpace.closedUnitDisk 1) := by
  intro h
  have h1 := (single_mem_frontier_closedUnitDisk 1 0).2
  rw [← interior_closedUnitDisk, h.interior_eq] at h1
  exact h1 (by simp [EuclideanSpace.closedUnitDisk])

theorem closedUnitDisk_one_eq :
    EuclideanSpace.closedUnitDisk 1 = {x | x 0 ∈ Icc (-1 : ℝ) 1} := by
  ext x
  rw [mem_closedUnitDisk_iff]
  simp only [Fin.sum_univ_one, mem_ofPred_eq, mem_Icc]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    nlinarith

theorem isOpenCell_euclideanSpace (n : ℕ) : IsOpenCell n (EuclideanSpace ℝ (Fin n)) :=
  ⟨Homeomorph.unitBall⟩

theorem isOpenCell_zero : IsOpenCell 0 Unit ∧ ¬ IsOpenCell 0 Empty := by
  refine ⟨⟨{ toFun := fun _ => ⟨0, by simp [EuclideanSpace.openUnitDisk]⟩
             invFun := fun _ => ()
             left_inv := fun _ => rfl
             right_inv := fun x => Subtype.ext (PiLp.ext fun i => i.elim0)
             continuous_toFun := continuous_const
             continuous_invFun := continuous_const }⟩, fun ⟨h⟩ => ?_⟩
  exact (h.symm ⟨0, by simp [EuclideanSpace.openUnitDisk]⟩).elim

theorem not_isOpenCell_unitDisk : ¬ IsOpenCell 1 (EuclideanSpace.closedUnitDisk 1) := by
  rintro ⟨h⟩
  have : CompactSpace (EuclideanSpace.closedUnitDisk 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have := h.compactSpace
  have hc : IsClosed (EuclideanSpace.openUnitDisk 1) :=
    (isCompact_iff_compactSpace.2 this).isClosed
  have h1 := single_mem_unitDisk_one
  rw [EuclideanSpace.closedUnitDisk,
    ← closure_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero] at h1
  exact h1.2 (hc.closure_subset h1.1)

variable {X : Type u} [TopologicalSpace X] [T2Space X]

theorem skeleton_zero_eq (C : Set X) [CWComplex C] :
    (RelCWComplex.skeleton C 0 : Set X) =
      ⋃ j : RelCWComplex.cell C 0, RelCWComplex.openCell 0 j := by
  ext x
  rw [SetLike.mem_coe, CWComplex.mem_skeleton_iff, mem_iUnion]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    obtain rfl : m = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hm
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨0, le_rfl, j, hj⟩

theorem skeleton_one_eq_of_cells (C : Set X) [CWComplex C]
    (h1 : Nonempty (RelCWComplex.cell C 1))
    (hgt : ∀ m, 1 < m → IsEmpty (RelCWComplex.cell C m)) :
    (RelCWComplex.skeleton C 1 : Set X) = C ∧ (RelCWComplex.skeleton C 0 : Set X) ≠ C := by
  refine ⟨subset_antisymm (RelCWComplex.Subcomplex.subset_complex _) fun x hx => ?_, fun h0 => ?_⟩
  · rw [← RelCWComplex.union_iUnion_openCell_eq_complex (C := C)] at hx
    rw [SetLike.mem_coe, RelCWComplex.mem_skeleton_iff]
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨m, j, hj⟩ := mem_iUnion₂.1 hx
      refine Or.inr ⟨m, ?_, j, hj⟩
      by_contra h
      exact (hgt m (by exact_mod_cast not_le.1 h)).elim j
  · obtain ⟨j⟩ := h1
    have hm := RelCWComplex.map_zero_mem_openCell 1 j
    have hs : RelCWComplex.map 1 j 0 ∈ (RelCWComplex.skeleton C 0 : Set X) := by
      rw [h0]
      exact RelCWComplex.openCell_subset_complex 1 j hm
    exact (RelCWComplex.disjoint_skeleton_openCell (by norm_num)).ne_of_mem hs hm rfl

theorem dimension_eq_of_cells (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ)
    (hn : Nonempty (RelCWComplex.cell C n))
    (hgt : ∀ m, n < m → IsEmpty (RelCWComplex.cell C m)) :
    RelCWComplex.dimension C = n := by
  apply le_antisymm
  · apply sInf_le
    show (RelCWComplex.skeleton C n : Set X) = C
    refine subset_antisymm (RelCWComplex.Subcomplex.subset_complex _) fun x hx => ?_
    rw [← RelCWComplex.union_iUnion_openCell_eq_complex (C := C)] at hx
    rw [SetLike.mem_coe, RelCWComplex.mem_skeleton_iff]
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨m, j, hj⟩ := mem_iUnion₂.1 hx
      refine Or.inr ⟨m, ?_, j, hj⟩
      by_contra h
      exact (hgt m (by exact_mod_cast not_le.1 h)).elim j
  · refine le_sInf fun k hk => not_lt.1 fun hlt => ?_
    obtain ⟨j⟩ := hn
    have h0 := RelCWComplex.map_zero_mem_openCell n j
    have h1 : RelCWComplex.map n j 0 ∈ (RelCWComplex.skeleton C k : Set X) := by
      rw [show (RelCWComplex.skeleton C k : Set X) = C from hk]
      exact RelCWComplex.openCell_subset_complex n j h0
    exact (RelCWComplex.disjoint_skeleton_openCell hlt).ne_of_mem h1 h0 rfl

@[instance_reducible]
noncomputable def emptyCWSpace : CWSpace Empty where
  toCWComplex := CWComplex.ofDiscreteTopology

attribute [local instance] emptyCWSpace

theorem dimension_empty : RelCWComplex.dimension (univ : Set Empty) = 0 :=
  le_antisymm (sInf_le (show (RelCWComplex.skeleton (univ : Set Empty) 0 : Set Empty) = univ from
    eq_univ_of_forall fun x => x.elim)) zero_le

theorem isCWApproximation_id (Y : Type u) [TopologicalSpace Y] [CWSpace Y] :
    (ContinuousMap.id Y).IsCWApproximation :=
  ⟨⟨fun q q' h => by
      induction q
      induction q'
      exact h, fun q => ⟨q, by induction q; rfl⟩⟩,
    fun n x => ⟨fun q q' h => by
      induction q using Quotient.inductionOn
      induction q' using Quotient.inductionOn
      exact h, fun q => ⟨q, by induction q using Quotient.inductionOn; rfl⟩⟩⟩

theorem not_isCWApproximation_empty : ¬ (ContinuousMap.const Empty ()).IsCWApproximation := by
  intro h
  obtain ⟨q, -⟩ := h.1.2 (ZerothHomotopy.mk ())
  induction q with
  | mk z => exact z.elim

theorem isCWApproximation_iff {Y : Type u} {Z : Type v} [TopologicalSpace Y] [CWSpace Y]
    [TopologicalSpace Z] (f : C(Y, Z)) : f.IsCWApproximation ↔ f.IsWeakHomotopyEquiv :=
  Iff.rfl

theorem exp_eq_exp_ofReal (p : ℕ+) :
    Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) =
      Complex.exp (((2 * Real.pi / (p : ℕ) : ℝ) : ℂ) * Complex.I) := by
  congr 1
  push_cast
  ring

theorem lensSpace_one_mk_injective (q : ℤ) :
    Function.Injective (LensSpace.mk 1 q isCoprime_one_left) := by
  have hζ : Complex.exp (2 * Real.pi * Complex.I / ((1 : ℕ+) : ℕ)) = 1 := by
    simp
  intro x y h
  change Quot.mk _ x = Quot.mk _ y at h
  have hE := Quot.eqvGen_exact h
  clear h
  induction hE with
  | rel a b hab =>
    obtain ⟨k, hk⟩ := hab
    refine Subtype.ext (hk.trans ?_).symm
    rw [LensSpace.diagRotation, hζ, one_zpow, one_zpow, one_mul, one_mul]
    ext i
    fin_cases i <;> rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem lensSpace_two_one_mk_eq_iff (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk 2 1 isCoprime_one_right x = LensSpace.mk 2 1 isCoprime_one_right y ↔
      (y : EuclideanSpace ℂ (Fin 2)) = x ∨ (y : EuclideanSpace ℂ (Fin 2)) = -x := by
  have hζ : Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ+) : ℕ)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / (((2 : ℕ+) : ℕ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hrot : ∀ (k : ℤ) (w : EuclideanSpace ℂ (Fin 2)),
      LensSpace.diagRotation 2 1 k w = w ∨ LensSpace.diagRotation 2 1 k w = -w := by
    intro k w
    rw [LensSpace.diagRotation, hζ, one_mul]
    rcases Int.even_or_odd k with hk | hk
    · left
      rw [hk.neg_one_zpow]
      ext i
      fin_cases i <;> simp
    · right
      rw [hk.neg_one_zpow]
      ext i
      fin_cases i <;> simp
  change Quot.mk _ x = Quot.mk _ y ↔ _
  constructor
  · intro h
    have hE := Quot.eqvGen_exact h
    clear h
    induction hE with
    | rel a b hab =>
      obtain ⟨k, hk⟩ := hab
      rw [hk]
      exact hrot k a
    | refl => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with h | h
      · exact Or.inl h.symm
      · right
        rw [h, neg_neg]
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2 <;> simp [h1, h2]
  · rintro (h | h)
    · rw [Subtype.ext h]
    · refine Quot.sound ⟨1, ?_⟩
      rw [h, LensSpace.diagRotation, hζ]
      ext i
      fin_cases i <;> simp

theorem lensSpace_three_two_mk_ne :
    ∃ x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (x : EuclideanSpace ℂ (Fin 2)) = !₂[(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹] ∧
      (y : EuclideanSpace ℂ (Fin 2)) =
        !₂[Complex.exp (2 * Real.pi * Complex.I / 3) * (Real.sqrt 2 : ℂ)⁻¹,
          Complex.exp (2 * Real.pi * Complex.I / 3) * (Real.sqrt 2 : ℂ)⁻¹] ∧
      LensSpace.mk 3 2 ⟨1, -1, by norm_num⟩ x ≠ LensSpace.mk 3 2 ⟨1, -1, by norm_num⟩ y := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 3) with hζdef
  have hp : IsPrimitiveRoot ζ 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hζ1 : ‖ζ‖ = 1 := by
    have := exp_eq_exp_ofReal 3
    simp only [PNat.val_ofNat, Nat.cast_ofNat] at this
    rw [hζdef, this]
    exact Complex.norm_exp_ofReal_mul_I _
  have hc : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = 2⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt zero_le_two]
  have hsum : Real.sqrt (2⁻¹ + 2⁻¹) = 1 := by norm_num
  refine ⟨⟨!₂[(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹], ?_⟩,
    ⟨!₂[ζ * (Real.sqrt 2 : ℂ)⁻¹, ζ * (Real.sqrt 2 : ℂ)⁻¹], ?_⟩, rfl, rfl, fun h => ?_⟩
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [hc] using hsum
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [hc, norm_mul, mul_pow, hζ1] using hsum
  have hF : ∀ a b : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (∃ k : ℤ, (b : EuclideanSpace ℂ (Fin 2)) = LensSpace.diagRotation 3 2 k a) →
        (a : EuclideanSpace ℂ (Fin 2)) 0 * (a : EuclideanSpace ℂ (Fin 2)) 1 =
          (b : EuclideanSpace ℂ (Fin 2)) 0 * (b : EuclideanSpace ℂ (Fin 2)) 1 := by
    rintro a b ⟨k, hk⟩
    have h3 : ζ ^ k * ζ ^ (2 * k) = 1 := by
      rw [← zpow_add₀ (Complex.exp_ne_zero _), show k + 2 * k = (3 : ℕ) * k by push_cast; ring,
        zpow_mul, zpow_natCast, hp.pow_eq_one, one_zpow]
    rw [hk, LensSpace.diagRotation]
    simp only [PNat.val_ofNat, Nat.cast_ofNat]
    change _ = ζ ^ k * _ * (ζ ^ (2 * k) * _)
    linear_combination (-(a : EuclideanSpace ℂ (Fin 2)) 0 * (a : EuclideanSpace ℂ (Fin 2)) 1) * h3
  have := congrArg (Quot.lift _ hF) h
  change (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ =
    ζ * (Real.sqrt 2 : ℂ)⁻¹ * (ζ * (Real.sqrt 2 : ℂ)⁻¹) at this
  have hs : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := by
    have : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    simp [this]
  refine hp.pow_ne_one_of_pos_of_lt (l := 2) two_ne_zero (by norm_num) (mul_right_cancel₀ hs ?_)
  linear_combination this.symm

theorem lensSpace_four_two_not_formed :
    ∃ (D : Prop) (F : D → Type), HEq (LensSpace 4 2) F ∧ ¬ D :=
  ⟨_, _, HEq.rfl, fun h => absurd (Int.isCoprime_iff_gcd_eq_one.mp h) (by norm_num)⟩

theorem baseCell_one_ends (p : ℕ+) (q r : ℤ) (hqr : q * r ≡ 1 [ZMOD (p : ℕ)]) :
    LensSpace.baseCell p 0 ⊆ LensSpace.baseCell p 1 ∧
      LensSpace.diagRotation p q r '' LensSpace.baseCell p 0 ⊆ LensSpace.baseCell p 1 := by
  have hp := Complex.isPrimitiveRoot_exp (p : ℕ) p.ne_zero
  have h1 : Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ (q * r) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) := by
    rw [show q * r = (q * r - 1) + 1 by ring, zpow_add₀ (Complex.exp_ne_zero _),
      (hp.zpow_eq_one_iff_dvd _).2 hqr.symm.dvd, one_mul, zpow_one]
  simp only [LensSpace.baseCell, singleton_subset_iff, image_singleton, mem_ofPred_eq]
  refine ⟨⟨by simp, 0, mem_Icc.2 ⟨le_rfl, by positivity⟩, by simp⟩, ?_⟩
  refine ⟨by simp [LensSpace.diagRotation], 2 * Real.pi / (p : ℕ),
    mem_Icc.2 ⟨by positivity, le_rfl⟩, ?_⟩
  rw [LensSpace.diagRotation]
  show Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ (q * r) * 1 = _
  rw [h1, mul_one, exp_eq_exp_ofReal]

theorem baseCell_faces (p : ℕ+) (q : ℤ) :
    LensSpace.baseCell p 1 ⊆ LensSpace.baseCell p 2 ∧
      LensSpace.baseCell p 2 ⊆ LensSpace.baseCell p 3 ∧
      LensSpace.diagRotation p q 1 '' LensSpace.baseCell p 2 ⊆ LensSpace.baseCell p 3 := by
  have hζ1 : ‖Complex.exp (2 * Real.pi * Complex.I / (p : ℕ))‖ = 1 := by
    rw [exp_eq_exp_ofReal]
    exact Complex.norm_exp_ofReal_mul_I _
  simp only [LensSpace.baseCell, subset_def, mem_image, mem_ofPred_eq]
  refine ⟨fun x ⟨h0, θ, _, h1⟩ => ⟨?_, 0, le_rfl, by simp [h0]⟩,
    fun x ⟨hx, r, hr, h0⟩ => ⟨hx, 0, mem_Icc.2 ⟨le_rfl, by positivity⟩, r, hr, by simp [h0]⟩, ?_⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1, Complex.norm_exp_ofReal_mul_I]
    simp
  · rintro _ ⟨x, ⟨hx, r, hr, h0⟩, rfl⟩
    rw [LensSpace.diagRotation]
    refine ⟨?_, 2 * Real.pi / (p : ℕ), mem_Icc.2 ⟨by positivity, le_rfl⟩, r, hr, ?_⟩
    · rw [← hx, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, norm_zpow, hζ1]
    · show Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ (1 : ℤ) * x 0 = _
      rw [h0, zpow_one, exp_eq_exp_ofReal, mul_comm]

theorem mem_skeleton_zero (p : ℕ+) (q : ℤ) (S : LensSpace.EquivariantCWStructure p q) :
    letI := S.cwComplex
    (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)) ∈
      (RelCWComplex.skeleton (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) 0 : Set _) := by
  let _ := S.cwComplex
  have hsub := RelCWComplex.closedCell_subset_skeleton
    (C := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) 0 ((S.cellEquiv 0 (by norm_num)).symm 0)
  rw [Nat.cast_zero] at hsub
  apply hsub
  rw [S.closedCell_eq]
  refine ⟨!₂[0, 1], rfl, ?_⟩
  simp [LensSpace.diagRotation]

theorem dimension_eq_three (p : ℕ+) (q : ℤ) (S : LensSpace.EquivariantCWStructure p q) :
    letI := S.cwComplex
    RelCWComplex.dimension (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) = 3 := by
  let _ := S.cwComplex
  exact_mod_cast dimension_eq_of_cells _ 3 ⟨(S.cellEquiv 3 le_rfl).symm 0⟩
    fun m hm => S.isEmpty_cell m hm

theorem isEmpty_equivariantCWStructure_two_zero :
    IsEmpty (LensSpace.EquivariantCWStructure 2 0) := by
  refine ⟨fun S => ?_⟩
  let _ := S.cwComplex
  let e := (S.cellEquiv 0 (by norm_num)).symm
  have hc : ∀ k : ZMod ((2 : ℕ+) : ℕ),
      RelCWComplex.closedCell (C := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) 0 (e k) =
        {!₂[0, 1]} := by
    intro k
    rw [S.closedCell_eq]
    simp [LensSpace.baseCell, LensSpace.diagRotation]
  have hmem : ∀ k : ZMod ((2 : ℕ+) : ℕ),
      RelCWComplex.map (C := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) 0 (e k) 0 = !₂[0, 1] :=
    fun k => by
      have h := RelCWComplex.openCell_subset_closedCell
        (C := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) 0 (e k)
        (RelCWComplex.map_zero_mem_openCell _ _)
      rwa [hc k] at h
  have hne : (⟨0, e 0⟩ : Σ n, RelCWComplex.cell (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) n) ≠
      ⟨0, e 1⟩ := by
    intro h
    exact absurd (e.injective (eq_of_heq (Sigma.mk.inj h).2)) (by decide)
  refine (RelCWComplex.disjoint_openCell_of_ne hne).ne_of_mem
    (RelCWComplex.map_zero_mem_openCell _ _) (RelCWComplex.map_zero_mem_openCell _ _) ?_
  exact (hmem 0).trans (hmem 1).symm

theorem dimension_unit : RelCWComplex.dimension (univ : Set Unit) = 0 := by
  exact_mod_cast dimension_eq_of_cells (univ : Set Unit) 0 ⟨⟨(), trivial⟩⟩ fun m hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact (inferInstance : IsEmpty PEmpty)

theorem not_isCWApproximation_empty_unit :
    letI : CWSpace Empty := { toCWComplex := CWComplex.ofDiscreteTopology }
    ¬ (ContinuousMap.const Empty ()).IsCWApproximation := by
  intro h
  obtain ⟨q, -⟩ := h.1.2 (ZerothHomotopy.mk ())
  induction q with
  | mk z => exact z.elim

/-! ### The action of `ℤ/p` on the sphere and the lens space -/

/-- `ζ = e^{2πi/p}` satisfies `ζ ^ k = 1` exactly when `p` divides `k`. -/
theorem zeta_zpow_eq_one_iff (p : ℕ+) (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ k = 1 ↔ ((p : ℕ) : ℤ) ∣ k := by
  have hp : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.ne_zero
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h3 : (k : ℂ) = ((((p : ℕ) : ℤ) * n : ℤ) : ℂ) := by
      field_simp at hn
      rw [hn]
      push_cast
      ring
    exact_mod_cast h3
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp

/-- `ζ = e^{2πi/p}` has absolute value `1`. -/
theorem norm_zeta_zpow (p : ℕ+) (k : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ k‖ = 1 := by
  rw [exp_eq_exp_ofReal, norm_zpow, Complex.norm_exp_ofReal_mul_I, one_zpow]

variable (p : ℕ+) (q : ℤ)

/-- The generator of `ℤ/p` acts by `(w₁, w₂) ↦ (ζ w₁, ζ^q w₂)` with `ζ = e^{2πi/p}`. -/
theorem diagRotation_one (w : EuclideanSpace ℂ (Fin 2)) :
    LensSpace.diagRotation p q 1 w =
      !₂[Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) * w 0,
        Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ q * w 1] := by
  rw [LensSpace.diagRotation, zpow_one, mul_one]

/-- The identity of `ℤ/p` acts trivially. -/
theorem diagRotation_zero (w : EuclideanSpace ℂ (Fin 2)) : LensSpace.diagRotation p q 0 w = w := by
  rw [LensSpace.diagRotation, mul_zero, zpow_zero, one_mul, one_mul]
  ext i
  fin_cases i <;> rfl

/-- The rotations compose as the integers add: this is an action of `ℤ`. -/
theorem diagRotation_add (k l : ℤ) (w : EuclideanSpace ℂ (Fin 2)) :
    LensSpace.diagRotation p q (k + l) w =
      LensSpace.diagRotation p q k (LensSpace.diagRotation p q l w) := by
  have hζ : Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ≠ 0 := Complex.exp_ne_zero _
  simp only [LensSpace.diagRotation]
  generalize Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) = ζ at hζ ⊢
  ext i
  fin_cases i
  · simp [zpow_add₀ hζ, mul_assoc]
  · simp [mul_add, zpow_add₀ hζ, mul_assoc]

/-- The action has period `p`: it is an action of `ℤ/p`. -/
theorem diagRotation_add_period (k : ℤ) (w : EuclideanSpace ℂ (Fin 2)) :
    LensSpace.diagRotation p q (k + (p : ℕ)) w = LensSpace.diagRotation p q k w := by
  have hζ : Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ (((p : ℕ) : ℤ)) = 1 :=
    (zeta_zpow_eq_one_iff p _).2 dvd_rfl
  have h2 : Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ (q * ((p : ℕ) : ℤ)) = 1 :=
    (zeta_zpow_eq_one_iff p _).2 (dvd_mul_left _ _)
  simp only [LensSpace.diagRotation, mul_add, zpow_add₀ hζ, h1, h2, mul_one]

/-- The rotations are isometries of `ℂ²`; in particular they preserve the unit sphere `S³`. -/
theorem norm_diagRotation (k : ℤ) (w : EuclideanSpace ℂ (Fin 2)) :
    ‖LensSpace.diagRotation p q k w‖ = ‖w‖ := by
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I / (p : ℕ))‖ = 1 := by
    simpa using norm_zeta_zpow p 1
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [LensSpace.diagRotation]
  generalize Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) = ζ at h1 ⊢
  simp [Fin.sum_univ_two, h1]

/-- A rotation by a multiple of `p` is the identity. -/
theorem diagRotation_of_dvd {k : ℤ} (hk : ((p : ℕ) : ℤ) ∣ k) (w : EuclideanSpace ℂ (Fin 2)) :
    LensSpace.diagRotation p q k w = w := by
  have h1 := (zeta_zpow_eq_one_iff p k).2 hk
  have h2 := (zeta_zpow_eq_one_iff p (q * k)).2 (hk.mul_left q)
  rw [LensSpace.diagRotation, h1, h2, one_mul, one_mul]
  ext i
  fin_cases i <;> rfl

/-- The action of `ℤ/p` on `S³` is free: for `gcd(p, q) = 1` a rotation fixes a point of the
unit sphere only if `p` divides `k`, that is, only if it is the identity. -/
theorem diagRotation_eq_self_iff (h : IsCoprime (p : ℤ) q) (k : ℤ)
    (w : EuclideanSpace ℂ (Fin 2)) (hw : ‖w‖ = 1) :
    LensSpace.diagRotation p q k w = w ↔ ((p : ℕ) : ℤ) ∣ k := by
  refine ⟨fun hfix => ?_, fun hk => diagRotation_of_dvd p q hk w⟩
  have h0 : Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ k * w 0 = w 0 :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) hfix
  have h1 : Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ (q * k) * w 1 = w 1 :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) hfix
  by_cases hw0 : w 0 = 0
  · have hw1 : w 1 ≠ 0 := by
      intro hw1
      have hz : w = 0 := by
        ext i
        fin_cases i
        · exact hw0
        · exact hw1
      rw [hz, norm_zero] at hw
      exact zero_ne_one hw
    exact h.dvd_of_dvd_mul_left
      ((zeta_zpow_eq_one_iff p _).1 (mul_right_cancel₀ hw1 (h1.trans (one_mul _).symm)))
  · exact (zeta_zpow_eq_one_iff p _).1 (mul_right_cancel₀ hw0 (h0.trans (one_mul _).symm))

/-- The orbit of a point of `S³` has exactly `p` points: two rotates agree exactly when the
exponents are congruent modulo `p`. -/
theorem diagRotation_eq_diagRotation_iff (h : IsCoprime (p : ℤ) q) (k l : ℤ)
    (w : EuclideanSpace ℂ (Fin 2)) (hw : ‖w‖ = 1) :
    LensSpace.diagRotation p q k w = LensSpace.diagRotation p q l w ↔ k ≡ l [ZMOD (p : ℕ)] := by
  rw [Int.modEq_iff_dvd, ← diagRotation_eq_self_iff p q h (l - k) w hw]
  constructor
  · intro hkl
    rw [sub_eq_neg_add, diagRotation_add, ← hkl, ← diagRotation_add, neg_add_cancel,
      diagRotation_zero]
  · intro hkl
    have hl : LensSpace.diagRotation p q l w =
        LensSpace.diagRotation p q k (LensSpace.diagRotation p q (l - k) w) := by
      rw [← diagRotation_add, add_sub_cancel]
    rw [hl, hkl]

/-- The fibre criterion: two points of `S³` have the same image in `L(p, q)` exactly when one
is a rotate of the other. -/
theorem mk_eq_mk_iff (h : IsCoprime (p : ℤ) q)
    (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk p q h x = LensSpace.mk p q h y ↔
      ∃ k : ℤ, (y : EuclideanSpace ℂ (Fin 2)) = LensSpace.diagRotation p q k x := by
  change Quot.mk _ x = Quot.mk _ y ↔ _
  constructor
  · intro hxy
    have hE := Quot.eqvGen_exact hxy
    clear hxy
    induction hE with
    | rel a b hab => exact hab
    | refl a => exact ⟨0, (diagRotation_zero p q _).symm⟩
    | symm a b _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨-k, by rw [hk, ← diagRotation_add, neg_add_cancel, diagRotation_zero]⟩
    | trans a b c _ _ ih1 ih2 =>
      obtain ⟨k, hk⟩ := ih1
      obtain ⟨l, hl⟩ := ih2
      exact ⟨l + k, by rw [hl, hk, diagRotation_add]⟩
  · exact fun hk => Quot.sound hk

/-- Every point of the lens space is the class of a point of `S³`. -/
theorem mk_surjective (h : IsCoprime (p : ℤ) q) : Function.Surjective (LensSpace.mk p q h) :=
  Quot.mk_surjective

/-- The lens space carries the quotient topology of `S³`. -/
theorem isQuotientMap_mk (h : IsCoprime (p : ℤ) q) :
    IsQuotientMap (LensSpace.mk p q h) :=
  isQuotientMap_quot_mk

/-- Lens spaces are compact. -/
theorem compactSpace_lensSpace (h : IsCoprime (p : ℤ) q) : CompactSpace (LensSpace p q h) :=
  Quot.compactSpace

/-- In `L(4, 3)`, `ζ = i` and the generator sends `(1, 1)` to `(i, i³) = (i, -i)`. -/
theorem diagRotation_four_three :
    LensSpace.diagRotation 4 3 1 !₂[1, 1] = !₂[Complex.I, -Complex.I] := by
  have hζ : Complex.exp (2 * Real.pi * Complex.I / ((4 : ℕ+) : ℕ)) = Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / (((4 : ℕ+) : ℕ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  rw [LensSpace.diagRotation, hζ]
  ext i
  fin_cases i
  · simp
  · simp [zpow_ofNat, pow_succ]

/-- In `L(2, 1)`, `ζ = -1` and the generator is the antipodal map. -/
theorem diagRotation_two_one (w : EuclideanSpace ℂ (Fin 2)) :
    LensSpace.diagRotation 2 1 1 w = -w := by
  have hζ : Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ+) : ℕ)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / (((2 : ℕ+) : ℕ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  rw [LensSpace.diagRotation, hζ]
  ext i
  fin_cases i <;> simp

/-- The map `f(z₁, z₂) = (z₁ √(1 − |z₂|²), z₂)` of the solid torus model of `S³`. -/
def solidTorusMap (z : ℂ × ℂ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[z.1 * (Real.sqrt (1 - ‖z.2‖ ^ 2) : ℝ), z.2]

/-- `f` sends the solid torus `|z₁| = 1`, `|z₂| ≤ 1` into `S³`. -/
theorem norm_solidTorusMap (z : ℂ × ℂ) (h1 : ‖z.1‖ = 1) (h2 : ‖z.2‖ ≤ 1) :
    ‖solidTorusMap z‖ = 1 := by
  have h3 : 0 ≤ 1 - ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2]
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [solidTorusMap, Fin.sum_univ_two, h1, Real.sq_sqrt h3, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `f` is equivariant for the rotation `(z₁, z₂) ↦ (ζ z₁, ζ^q z₂)` of the solid torus and the
action of the generator on `S³`. -/
theorem solidTorusMap_equivariant (z : ℂ × ℂ) :
    solidTorusMap (Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) * z.1,
        Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ q * z.2) =
      LensSpace.diagRotation p q 1 (solidTorusMap z) := by
  have hn : ‖Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ q * z.2‖ = ‖z.2‖ := by
    rw [norm_mul, norm_zeta_zpow, one_mul]
  rw [diagRotation_one]
  simp only [solidTorusMap, hn]
  ext i
  fin_cases i <;> simp [mul_assoc]

/-- `f` is onto `S³`. -/
theorem exists_solidTorusMap_eq (w : EuclideanSpace ℂ (Fin 2)) (hw : ‖w‖ = 1) :
    ∃ z : ℂ × ℂ, ‖z.1‖ = 1 ∧ ‖z.2‖ ≤ 1 ∧ solidTorusMap z = w := by
  have hsum : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
    have h := hw
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simpa [Fin.sum_univ_two] using h
  have hs : Real.sqrt (1 - ‖w 1‖ ^ 2) = ‖w 0‖ := by
    rw [show 1 - ‖w 1‖ ^ 2 = ‖w 0‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have h1 : ‖w 1‖ ≤ 1 := by nlinarith [norm_nonneg (w 0), norm_nonneg (w 1)]
  by_cases hw0 : w 0 = 0
  · refine ⟨(1, w 1), by simp, h1, ?_⟩
    ext i
    fin_cases i
    · simp [solidTorusMap, hs, hw0]
    · simp [solidTorusMap]
  · have hn : (‖w 0‖ : ℂ) ≠ 0 := by simpa using hw0
    refine ⟨(w 0 / ‖w 0‖, w 1), by simp [hw0], h1, ?_⟩
    ext i
    fin_cases i
    · simp [solidTorusMap, hs, div_mul_cancel₀ _ hn]
    · simp [solidTorusMap]

/-- `f` identifies two points of the solid torus exactly when they have the same `z₂` and either
the same `z₁` or `|z₂| = 1`. -/
theorem solidTorusMap_eq_iff (z z' : ℂ × ℂ) (h2 : ‖z.2‖ ≤ 1) :
    solidTorusMap z = solidTorusMap z' ↔ z.2 = z'.2 ∧ (z.1 = z'.1 ∨ ‖z.2‖ = 1) := by
  constructor
  · intro h
    have hb : z.2 = z'.2 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h
    have ha : z.1 * (Real.sqrt (1 - ‖z.2‖ ^ 2) : ℝ) = z'.1 * (Real.sqrt (1 - ‖z'.2‖ ^ 2) : ℝ) :=
      congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
    refine ⟨hb, ?_⟩
    rw [← hb] at ha
    by_cases hs : Real.sqrt (1 - ‖z.2‖ ^ 2) = 0
    · right
      have h3 : 1 - ‖z.2‖ ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 hs
      nlinarith [norm_nonneg z.2]
    · left
      exact mul_right_cancel₀ (by exact_mod_cast hs) ha
  · rintro ⟨hb, h | h⟩
    · rw [show z = z' from Prod.ext h hb]
    · have hs : Real.sqrt (1 - ‖z.2‖ ^ 2) = 0 := by rw [h]; simp
      have hs' : Real.sqrt (1 - ‖z'.2‖ ^ 2) = 0 := by rw [← hb]; exact hs
      ext i
      fin_cases i
      · simp [solidTorusMap, hs, hs']
      · simpa [solidTorusMap] using hb

/-! ### The link with `Manifold3.LensSpace` -/

/-- The root of unity of `Manifold3.lensSetoid`, a point of the circle, is `e^{2πi/p}`. -/
theorem coe_circle_exp_zpow (k : ℤ) :
    ((Circle.exp (2 * Real.pi / ((p : ℕ) : ℝ)) ^ k : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) ^ k := by
  rw [Circle.coe_zpow, Circle.coe_exp, exp_eq_exp_ofReal]

/-- The two lens spaces of the library have the same fibres over the sphere: the classes of
`LensSpace p q` and of `Manifold3.LensSpace p q` agree. -/
theorem mk_eq_mk_iff_manifold3 (h : IsCoprime (p : ℤ) q)
    (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk p q h x = LensSpace.mk p q h y ↔
      Manifold3.LensSpace.mk p q x = Manifold3.LensSpace.mk p q y := by
  rw [mk_eq_mk_iff]
  change _ ↔ Quotient.mk (Manifold3.lensSetoid p q) x = Quotient.mk (Manifold3.lensSetoid p q) y
  rw [Quotient.eq]
  change _ ↔ ∃ k : ℤ, _ ∧ _
  refine exists_congr fun k => ?_
  rw [coe_circle_exp_zpow, coe_circle_exp_zpow]
  constructor
  · intro hy
    rw [hy]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- The lens space of this file is homeomorphic to `Manifold3.LensSpace p q`, by the map that
is the identity on representatives in the sphere. -/
def lensSpaceHomeomorph (h : IsCoprime (p : ℤ) q) : LensSpace p q h ≃ₜ Manifold3.LensSpace p q where
  toFun := Quot.lift (Manifold3.LensSpace.mk p q)
    fun x y hxy => (mk_eq_mk_iff_manifold3 p q h x y).1 (Quot.sound hxy)
  invFun := Quotient.lift (LensSpace.mk p q h)
    fun x y hxy => (mk_eq_mk_iff_manifold3 p q h x y).2 (Quotient.sound hxy)
  left_inv := by rintro ⟨x⟩; rfl
  right_inv := by rintro ⟨x⟩; rfl
  continuous_toFun := continuous_quot_lift _ continuous_quotient_mk'
  continuous_invFun := continuous_quot_lift _ (LensSpace.mk p q h).continuous

/-- The homeomorphism commutes with the projections from the sphere. -/
theorem lensSpaceHomeomorph_mk (h : IsCoprime (p : ℤ) q)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceHomeomorph p q h (LensSpace.mk p q h x) = Manifold3.LensSpace.mk p q x :=
  rfl

/-! ### Points of the base cells -/

/-- The point `(1, 0)` lies in the base `2`-cell: its first coordinate is a nonnegative real. -/
theorem single_mem_baseCell_two (p : ℕ+) :
    (!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) ∈ LensSpace.baseCell p 2 :=
  ⟨by simp [EuclideanSpace.norm_eq], 1, zero_le_one, by simp⟩

/-- The point `(1, 0)` lies in the base `3`-cell, at the angle `θ = 0`. -/
theorem single_mem_baseCell_three (p : ℕ+) :
    (!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) ∈ LensSpace.baseCell p 3 :=
  ⟨by simp [EuclideanSpace.norm_eq], 0, ⟨le_rfl, by positivity⟩, 1, zero_le_one, by simp⟩

end SkeletonSanity

namespace HT.Witnesses.Topology.CWComplex.Classical.Skeleton

open Set Metric

noncomputable section

abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

def coord (w : C2) : Fin 4 → ℝ := ![(w 1).re, (w 1).im, (w 0).re, (w 0).im]

def ofCoord (u : Fin 4 → ℝ) : C2 := !₂[⟨u 2, u 3⟩, ⟨u 0, u 1⟩]

theorem coord_ofCoord (u : Fin 4 → ℝ) : coord (ofCoord u) = u := by
  funext j
  fin_cases j <;> rfl

theorem coord_smul (r : ℝ) (w : C2) : coord (r • w) = r • coord w := by
  funext j
  fin_cases j <;> simp [coord]

theorem coord_neg (w : C2) : coord (-w) = -coord w := by
  funext j
  fin_cases j <;> simp [coord]

theorem ofCoord_smul (r : ℝ) (u : Fin 4 → ℝ) : ofCoord (r • u) = r • ofCoord u := by
  ext i
  fin_cases i <;> apply Complex.ext <;> simp [ofCoord]

theorem ofCoord_coord (w : C2) : ofCoord (coord w) = w := by
  ext i
  fin_cases i <;> apply Complex.ext <;> simp [ofCoord, coord]

theorem continuous_coord : Continuous coord := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> simp only [coord] <;> fun_prop

theorem norm_sq_eq (w : C2) : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem coord_eq_zero {w : C2} (h : coord w = 0) : w = 0 := by
  rw [← ofCoord_coord w, h]
  ext i
  fin_cases i <;> apply Complex.ext <;> simp [ofCoord]

def pad (n : ℕ) (y : Fin n → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  fun j => if h : (j : ℕ) < n then y ⟨j, h⟩ else if (j : ℕ) = n then t else 0

def first (n : ℕ) (u : Fin 4 → ℝ) : Fin n → ℝ :=
  fun i => if h : (i : ℕ) < 4 then u ⟨i, h⟩ else 0

def hgt (n : ℕ) (u : Fin 4 → ℝ) : ℝ := if h : n < 4 then u ⟨n, h⟩ else 0

theorem first_pad {n : ℕ} (hn : n ≤ 3) (y : Fin n → ℝ) (t : ℝ) : first n (pad n y t) = y := by
  funext i
  have := i.2
  simp [first, pad, show (i : ℕ) < 4 by omega]

theorem hgt_pad {n : ℕ} (hn : n ≤ 3) (y : Fin n → ℝ) (t : ℝ) : hgt n (pad n y t) = t := by
  simp [hgt, pad, show n < 4 by omega]

theorem pad_eq_zero_of_lt {n : ℕ} (y : Fin n → ℝ) (t : ℝ) (j : Fin 4) (hj : n < (j : ℕ)) :
    pad n y t j = 0 := by
  simp [pad, show ¬ (j : ℕ) < n by omega, show (j : ℕ) ≠ n by omega]

theorem pad_first_hgt {n : ℕ} (hn : n ≤ 3) (u : Fin 4 → ℝ)
    (hu : ∀ j : Fin 4, n < (j : ℕ) → u j = 0) : pad n (first n u) (hgt n u) = u := by
  funext j
  simp only [pad, first, hgt]
  split_ifs with h1 h2 h3 h4
  · rfl
  · omega
  · subst h3; rfl
  · omega
  · exact (hu j (by omega)).symm

theorem pad_smul (n : ℕ) (r : ℝ) (y : Fin n → ℝ) (t : ℝ) :
    pad n (r • y) (r * t) = r • pad n y t := by
  funext j
  simp only [pad, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem first_smul (n : ℕ) (r : ℝ) (u : Fin 4 → ℝ) : first n (r • u) = r • first n u := by
  funext i
  simp only [first, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem hgt_smul (n : ℕ) (r : ℝ) (u : Fin 4 → ℝ) : hgt n (r • u) = r * hgt n u := by
  simp only [hgt, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem hgt_neg (n : ℕ) (u : Fin 4 → ℝ) : hgt n (-u) = -hgt n u := by
  simp only [hgt, Pi.neg_apply]
  split_ifs <;> simp

theorem continuous_first (n : ℕ) : Continuous (first n) :=
  continuous_pi fun i => by
    simp only [first]
    split_ifs <;> fun_prop

theorem continuous_hgt (n : ℕ) : Continuous (hgt n) := by
  by_cases h : n < 4
  · rw [show hgt n = fun u => u ⟨n, h⟩ from funext fun u => dif_pos h]
    fun_prop
  · rw [show hgt n = fun _ => 0 from funext fun u => dif_neg h]
    fun_prop

theorem coord_zero : coord 0 = 0 := by
  funext j
  fin_cases j <;> simp [coord]

def vec (n : ℕ) (y : Fin n → ℝ) : C2 := ofCoord (pad n y (1 - ‖y‖))

theorem vec_ne_zero {n : ℕ} (hn : n ≤ 3) (y : Fin n → ℝ) : vec n y ≠ 0 := by
  intro h
  have h0 : pad n y (1 - ‖y‖) = 0 := by
    rw [← coord_ofCoord (pad n y (1 - ‖y‖)), ← vec, h, coord_zero]
  have hy : y = 0 := by
    rw [← first_pad hn y (1 - ‖y‖), h0]
    funext i
    simp [first]
  have ht := hgt_pad hn y (1 - ‖y‖)
  rw [h0, hy] at ht
  simp [hgt] at ht

def charMap (n : ℕ) (y : Fin n → ℝ) : C2 := ‖vec n y‖⁻¹ • vec n y

theorem coord_charMap (n : ℕ) (y : Fin n → ℝ) :
    coord (charMap n y) = ‖vec n y‖⁻¹ • pad n y (1 - ‖y‖) := by
  rw [charMap, coord_smul, vec, coord_ofCoord]

theorem norm_charMap {n : ℕ} (hn : n ≤ 3) (y : Fin n → ℝ) : ‖charMap n y‖ = 1 := by
  rw [charMap, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (vec_ne_zero hn y))]

theorem continuous_charMap {n : ℕ} (hn : n ≤ 3) : Continuous (charMap n) := by
  have hv : Continuous (vec n) := by
    have : Continuous fun y : Fin n → ℝ => pad n y (1 - ‖y‖) := by
      refine continuous_pi fun j => ?_
      simp only [pad]
      split_ifs <;> fun_prop
    have hof : Continuous ofCoord := by
      refine PiLp.continuous_toLp 2 _ |>.comp (continuous_pi fun i => ?_)
      fin_cases i
      · show Continuous fun a : Fin 4 → ℝ => (⟨a 2, a 3⟩ : ℂ)
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (by fun_prop : Continuous fun a : Fin 4 → ℝ => (a 2, a 3))
      · show Continuous fun a : Fin 4 → ℝ => (⟨a 0, a 1⟩ : ℂ)
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (by fun_prop : Continuous fun a : Fin 4 → ℝ => (a 0, a 1))
    exact hof.comp this
  exact ((hv.norm.inv₀ fun y => norm_ne_zero_iff.2 (vec_ne_zero hn y))).smul hv

def denom (n : ℕ) (w : C2) : ℝ := hgt n (coord w) + ‖first n (coord w)‖

def invMap (n : ℕ) (w : C2) : Fin n → ℝ := (denom n w)⁻¹ • first n (coord w)

theorem denom_charMap {n : ℕ} (hn : n ≤ 3) (y : Fin n → ℝ) :
    denom n (charMap n y) = ‖vec n y‖⁻¹ := by
  rw [denom, coord_charMap, hgt_smul, first_smul, hgt_pad hn, first_pad hn, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  ring

theorem invMap_charMap {n : ℕ} (hn : n ≤ 3) (y : Fin n → ℝ) : invMap n (charMap n y) = y := by
  rw [invMap, denom_charMap hn, coord_charMap, first_smul, first_pad hn, inv_inv, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 (vec_ne_zero hn y)), one_smul]

theorem coord_charMap_of_lt {n : ℕ} (y : Fin n → ℝ) (j : Fin 4) (hj : n < (j : ℕ)) :
    coord (charMap n y) j = 0 := by
  rw [coord_charMap, Pi.smul_apply, pad_eq_zero_of_lt y _ j hj, smul_zero]

theorem hgt_charMap {n : ℕ} (hn : n ≤ 3) (y : Fin n → ℝ) :
    hgt n (coord (charMap n y)) = ‖vec n y‖⁻¹ * (1 - ‖y‖) := by
  rw [coord_charMap, hgt_smul, hgt_pad hn]

def H (n : ℕ) : Set C2 :=
  {w | ‖w‖ = 1 ∧ (∀ j : Fin 4, n < (j : ℕ) → coord w j = 0) ∧ 0 ≤ hgt n (coord w)}

theorem charMap_mem_H {n : ℕ} (hn : n ≤ 3) {y : Fin n → ℝ} (hy : ‖y‖ ≤ 1) :
    charMap n y ∈ H n :=
  ⟨norm_charMap hn y, coord_charMap_of_lt y, by
    rw [hgt_charMap hn]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (by linarith)⟩

theorem denom_pos {n : ℕ} (hn : n ≤ 3) {w : C2} (hw : w ∈ H n) : 0 < denom n w := by
  obtain ⟨h1, hz, hh⟩ := hw
  refine lt_of_le_of_ne (add_nonneg hh (norm_nonneg _)) fun h => ?_
  rw [denom] at h
  have ha : hgt n (coord w) = 0 := by linarith [norm_nonneg (first n (coord w))]
  have hf : first n (coord w) = 0 := norm_eq_zero.1 (by linarith)
  have hu := pad_first_hgt hn (coord w) hz
  rw [ha, hf] at hu
  have : coord w = 0 := by
    rw [← hu]
    funext j
    simp only [pad, Pi.zero_apply]
    split_ifs <;> rfl
  rw [coord_eq_zero this, norm_zero] at h1
  exact zero_ne_one h1

theorem charMap_invMap {n : ℕ} (hn : n ≤ 3) {w : C2} (hw : w ∈ H n) :
    charMap n (invMap n w) = w := by
  have hD := denom_pos hn hw
  have hny : ‖invMap n w‖ = (denom n w)⁻¹ * ‖first n (coord w)‖ := by
    rw [invMap, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hD.le)]
  have ht : 1 - ‖invMap n w‖ = (denom n w)⁻¹ * hgt n (coord w) := by
    rw [hny, denom] at *
    field_simp
    ring
  have hv : vec n (invMap n w) = (denom n w)⁻¹ • w := by
    rw [vec, ht, invMap, pad_smul, pad_first_hgt hn _ hw.2.1, ofCoord_smul, ofCoord_coord]
  rw [charMap, hv, norm_smul, hw.1, mul_one, Real.norm_of_nonneg (inv_nonneg.2 hD.le), inv_inv,
    smul_smul, mul_inv_cancel₀ hD.ne', one_smul]

theorem norm_invMap_le {n : ℕ} (hn : n ≤ 3) {w : C2} (hw : w ∈ H n) : ‖invMap n w‖ ≤ 1 := by
  have hD := denom_pos hn hw
  rw [invMap, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hD.le), inv_mul_le_iff₀ hD, mul_one,
    denom]
  linarith [hw.2.2]

abbrev Z2 : Type := ZMod ((2 : ℕ+) : ℕ)

theorem Z2_cases (k : Z2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem one_ne_zero_Z2 : (1 : Z2) ≠ 0 := by decide

def sgn (k : Z2) (w : C2) : C2 := if k = 0 then w else -w

theorem sgn_one (w : C2) : sgn 1 w = -w := if_neg one_ne_zero_Z2

theorem sgn_zero (w : C2) : sgn 0 w = w := if_pos rfl

theorem sgn_sgn (k : Z2) (w : C2) : sgn k (sgn k w) = w := by
  unfold sgn
  split_ifs <;> simp

theorem continuous_sgn (k : Z2) : Continuous (sgn k) := by
  by_cases h : k = 0
  · rw [show sgn k = id from funext fun w => if_pos h]
    exact continuous_id
  · rw [show sgn k = Neg.neg from funext fun w => if_neg h]
    exact continuous_neg

theorem norm_sgn (k : Z2) (w : C2) : ‖sgn k w‖ = ‖w‖ := by
  unfold sgn
  split_ifs <;> simp

theorem coord_sgn (k : Z2) (w : C2) : coord (sgn k w) = coord w ∨ coord (sgn k w) = -coord w := by
  unfold sgn
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (coord_neg w)

theorem sgn_of_ne {k l : Z2} (h : k ≠ l) (w : C2) : sgn l w = -sgn k w := by
  rcases Z2_cases k with rfl | rfl <;> rcases Z2_cases l with rfl | rfl
  · exact absurd rfl h
  · rw [sgn_one, sgn_zero]
  · rw [sgn_one, sgn_zero, neg_neg]
  · exact absurd rfl h

def cellMap (n : ℕ) (hn : n ≤ 3) (k : Z2) : PartialEquiv (Fin n → ℝ) C2 where
  toFun y := sgn k (charMap n y)
  invFun w := invMap n (sgn k w)
  source := ball 0 1
  target := (fun y => sgn k (charMap n y)) '' ball 0 1
  map_source' y hy := ⟨y, hy, rfl⟩
  map_target' := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [sgn_sgn, invMap_charMap hn]
  left_inv' y _ := by
    rw [sgn_sgn, invMap_charMap hn]
  right_inv' := by
    rintro _ ⟨y, hy, rfl⟩
    simp only
    rw [sgn_sgn, invMap_charMap hn]

theorem cellMap_apply (n : ℕ) (hn : n ≤ 3) (k : Z2) (y : Fin n → ℝ) :
    cellMap n hn k y = sgn k (charMap n y) := rfl

theorem cellMap_image_closedBall (n : ℕ) (hn : n ≤ 3) (k : Z2) :
    cellMap n hn k '' closedBall 0 1 = {w | sgn k w ∈ H n} := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    change sgn k (cellMap n hn k y) ∈ H n
    rw [cellMap_apply, sgn_sgn]
    exact charMap_mem_H hn (mem_closedBall_zero_iff.1 hy)
  · intro hw
    refine ⟨invMap n (sgn k w), mem_closedBall_zero_iff.2 (norm_invMap_le hn hw), ?_⟩
    rw [cellMap_apply, charMap_invMap hn hw, sgn_sgn]

theorem mem_openCell {n : ℕ} {hn : n ≤ 3} {k : Z2} {w : C2}
    (hw : w ∈ cellMap n hn k '' ball 0 1) :
    (∀ j : Fin 4, n < (j : ℕ) → coord w j = 0) ∧ 0 < hgt n (coord (sgn k w)) := by
  obtain ⟨y, hy, rfl⟩ := hw
  rw [cellMap_apply, sgn_sgn, hgt_charMap hn]
  refine ⟨fun j hj => ?_, mul_pos (inv_pos.2 (norm_pos_iff.2 (vec_ne_zero hn y)))
    (by linarith [mem_ball_zero_iff.1 hy])⟩
  rcases coord_sgn k (charMap n y) with h | h <;> rw [h]
  · exact coord_charMap_of_lt y j hj
  · rw [Pi.neg_apply, coord_charMap_of_lt y j hj, neg_zero]

theorem exists_sgn_mem_H {m : ℕ} {w : C2} (h1 : ‖w‖ = 1)
    (hz : ∀ j : Fin 4, m < (j : ℕ) → coord w j = 0) : ∃ k : Z2, sgn k w ∈ H m := by
  by_cases h : 0 ≤ hgt m (coord w)
  · exact ⟨0, by rw [sgn_zero]; exact ⟨h1, hz, h⟩⟩
  · refine ⟨1, ?_⟩
    rw [sgn_one]
    refine ⟨by rw [norm_neg, h1], fun j hj => ?_, ?_⟩
    · rw [coord_neg, Pi.neg_apply, hz j hj, neg_zero]
    · rw [coord_neg, hgt_neg]
      linarith

def Cell (n : ℕ) : Type := {_k : Z2 // n ≤ 3}

@[instance_reducible]
def sphereCW : _root_.Topology.CWComplex (sphere (0 : C2) 1) :=
  _root_.Topology.CWComplex.mkFinite (sphere (0 : C2) 1) Cell (fun n i => cellMap n i.2 i.1)
    (Filter.eventually_atTop.2 ⟨4, fun n hn => ⟨fun i => absurd i.2 (by omega)⟩⟩)
    (fun n => inferInstanceAs (Finite {_k : Z2 // n ≤ 3}))
    (fun _ _ => rfl)
    (fun n i => (continuous_sgn i.1).comp_continuousOn (continuous_charMap i.2).continuousOn)
    (fun n i => by
      have hD : ContinuousOn (fun w => denom n (sgn i.1 w)) (cellMap n i.2 i.1).target :=
        ((continuous_hgt n).comp continuous_coord |>.add
          ((continuous_first n).comp continuous_coord).norm).comp (continuous_sgn i.1)
          |>.continuousOn
      refine (hD.inv₀ ?_).smul ((continuous_first n).comp continuous_coord
        |>.comp (continuous_sgn i.1)).continuousOn
      rintro _ ⟨y, -, rfl⟩
      simp only
      rw [sgn_sgn, denom_charMap i.2]
      exact inv_ne_zero (norm_ne_zero_iff.2 (vec_ne_zero i.2 y)))
    (by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun, Set.disjoint_left]
      intro w hw1 hw2
      obtain ⟨hz1, hp1⟩ := mem_openCell hw1
      obtain ⟨hz2, hp2⟩ := mem_openCell hw2
      rcases lt_trichotomy n m with hnm | rfl | hnm
      · have h0 : hgt m (coord w) = 0 := by
          rw [hgt, dif_pos (by have := j.2; omega)]
          exact hz1 _ hnm
        rcases coord_sgn j.1 w with h | h <;> rw [h] at hp2
        · linarith
        · rw [hgt_neg] at hp2
          linarith
      · have hij : i.1 ≠ j.1 := fun h => hne (by rw [Subtype.ext h])
        rw [sgn_of_ne hij, coord_neg, hgt_neg] at hp2
        linarith
      · have h0 : hgt n (coord w) = 0 := by
          rw [hgt, dif_pos (by have := i.2; omega)]
          exact hz2 _ hnm
        rcases coord_sgn i.1 w with h | h <;> rw [h] at hp1
        · linarith
        · rw [hgt_neg] at hp1
          linarith)
    (by
      rintro n ⟨k, hn⟩ y hy
      have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
        subst h
        rw [Subsingleton.elim y 0, norm_zero] at hy1
        exact zero_ne_one hy1
      have hz : ∀ j : Fin 4, m < (j : ℕ) → coord (cellMap (m + 1) hn k y) j = 0 := by
        intro j hj
        have hc : coord (charMap (m + 1) y) j = 0 := by
          rcases Nat.lt_or_ge (m + 1) j with h | h
          · exact coord_charMap_of_lt y j h
          · have hj' : (j : ℕ) = m + 1 := by omega
            have := hgt_charMap hn y
            rw [hy1, sub_self, mul_zero, hgt, dif_pos (by omega)] at this
            rwa [show j = ⟨m + 1, by omega⟩ from Fin.ext hj']
        rw [cellMap_apply]
        rcases coord_sgn k (charMap (m + 1) y) with h | h <;> rw [h]
        · exact hc
        · rw [Pi.neg_apply, hc, neg_zero]
      have h1 : ‖cellMap (m + 1) hn k y‖ = 1 := by
        rw [cellMap_apply, norm_sgn, norm_charMap hn]
      obtain ⟨l, hl⟩ := exists_sgn_mem_H h1 hz
      simp only [mem_iUnion]
      refine ⟨m, Nat.lt_succ_self m, ⟨l, by omega⟩, ?_⟩
      show _ ∈ cellMap m _ l '' closedBall 0 1
      rw [cellMap_image_closedBall]
      exact hl)
    (by
      ext w
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, i, y, -, rfl⟩
        rw [mem_sphere_zero_iff_norm]
        exact (norm_sgn _ _).trans (norm_charMap i.2 y)
      · intro hw
        obtain ⟨l, hl⟩ := exists_sgn_mem_H (m := 3) (mem_sphere_zero_iff_norm.1 hw)
          (fun j hj => absurd j.2 (by omega))
        refine ⟨3, ⟨l, le_rfl⟩, ?_⟩
        show _ ∈ cellMap 3 _ l '' closedBall 0 1
        rw [cellMap_image_closedBall]
        exact hl)

theorem norm_eq_one_iff (w : C2) :
    ‖w‖ = 1 ↔ (w 0).re ^ 2 + (w 0).im ^ 2 + (w 1).re ^ 2 + (w 1).im ^ 2 = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero, norm_sq_eq, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  constructor <;> intro h <;> linarith

theorem two_pi_div_two : 2 * Real.pi / (((2 : ℕ+) : ℕ) : ℝ) = Real.pi := by
  norm_num

theorem exists_polar {z : ℂ} (hz : 0 ≤ z.im) :
    ∃ θ ∈ Icc 0 Real.pi, z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  ⟨Complex.arg z, ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩,
    (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem im_polar_nonneg {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 Real.pi) :
    0 ≤ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im := by
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)

theorem baseCell_zero : LensSpace.baseCell 2 0 = H 0 := by
  ext w
  simp only [LensSpace.baseCell, mem_singleton_iff, H, mem_ofPred_eq, hgt, coord]
  constructor
  · rintro rfl
    refine ⟨by rw [norm_eq_one_iff]; simp, fun j hj => ?_, by simp⟩
    fin_cases j <;> simp_all
  · rintro ⟨h1, hz, h0⟩
    have hb := hz 1 (by decide)
    have ha := hz 2 (by decide)
    have hc := hz 3 (by decide)
    change 0 ≤ (w 1).re at h0
    simp only [Fin.isValue, Matrix.cons_val] at hb ha hc
    rw [norm_eq_one_iff, ha, hc, hb] at h1
    have hr : (w 1).re = 1 := by nlinarith
    ext i
    fin_cases i <;> apply Complex.ext <;> simp_all

theorem baseCell_one : LensSpace.baseCell 2 1 = H 1 := by
  ext w
  simp only [LensSpace.baseCell, H, mem_ofPred_eq, hgt, coord, two_pi_div_two]
  constructor
  · rintro ⟨h0, θ, hθ, h1⟩
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero, norm_sq_eq, h0, h1,
        Complex.norm_exp_ofReal_mul_I]
      simp
    · fin_cases j <;> simp_all
    · simpa [h1] using im_polar_nonneg zero_le_one hθ
  · rintro ⟨h1, hz, h0⟩
    have ha := hz 2 (by decide)
    have hc := hz 3 (by decide)
    simp only [Fin.isValue, Matrix.cons_val] at ha hc h0
    have hw0 : w 0 = 0 := Complex.ext ha hc
    have hn : ‖w 1‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero, norm_sq_eq, hw0,
        norm_zero] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h1)
    obtain ⟨θ, hθ, h⟩ := exists_polar h0
    exact ⟨hw0, θ, hθ, by rw [h, hn]; simp⟩

theorem baseCell_two : LensSpace.baseCell 2 2 = H 2 := by
  ext w
  simp only [LensSpace.baseCell, H, mem_ofPred_eq, hgt, coord]
  constructor
  · rintro ⟨h1, r, hr, h0⟩
    refine ⟨h1, fun j hj => ?_, by simpa [h0] using hr⟩
    have : (j : ℕ) = 3 := by omega
    rw [show j = 3 from Fin.ext this]
    simp [h0]
  · rintro ⟨h1, hz, h0⟩
    have hc := hz 3 (by decide)
    simp only [Fin.isValue, Matrix.cons_val] at hc h0
    exact ⟨h1, (w 0).re, h0, Complex.ext (by simp) (by simp [hc])⟩

theorem baseCell_three : LensSpace.baseCell 2 3 = H 3 := by
  ext w
  simp only [LensSpace.baseCell, H, mem_ofPred_eq, hgt, coord, two_pi_div_two]
  constructor
  · rintro ⟨h1, θ, hθ, r, hr, h0⟩
    refine ⟨h1, fun j hj => absurd j.2 (by omega), ?_⟩
    simpa [h0] using im_polar_nonneg hr hθ
  · rintro ⟨h1, -, h0⟩
    change 0 ≤ (w 0).im at h0
    obtain ⟨θ, hθ, h⟩ := exists_polar h0
    exact ⟨h1, θ, hθ, ‖w 0‖, norm_nonneg _, h⟩

theorem baseCell_eq {n : ℕ} (hn : n ≤ 3) : LensSpace.baseCell 2 n = H n := by
  interval_cases n
  exacts [baseCell_zero, baseCell_one, baseCell_two, baseCell_three]

theorem diagRotation_eq (k : Z2) : LensSpace.diagRotation 2 1 (k.val : ℤ) = sgn k := by
  have hζ : Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ+) : ℕ)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / (((2 : ℕ+) : ℕ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hv0 : (0 : Z2).val = 0 := rfl
  have hv1 : (1 : Z2).val = 1 := rfl
  funext w
  rcases Z2_cases k with rfl | rfl
  · rw [sgn_zero, LensSpace.diagRotation, hζ, hv0]
    ext i
    fin_cases i <;> simp
  · rw [sgn_one, LensSpace.diagRotation, hζ, hv1]
    ext i
    fin_cases i <;> simp

def equivariantCWStructure : LensSpace.EquivariantCWStructure 2 1 where
  cwComplex := sphereCW
  cellEquiv n hn := Equiv.subtypeUnivEquiv fun _ => hn
  isEmpty_cell n hn := ⟨fun i => absurd i.2 (by omega)⟩
  closedCell_eq n hn k := by
    change cellMap n hn k '' closedBall 0 1 = _
    rw [cellMap_image_closedBall, diagRotation_eq, baseCell_eq hn,
      image_eq_preimage_of_inverse (sgn_sgn k) (sgn_sgn k)]
    rfl

/-- The sphere `S³` carries a `ℤ/2`-equivariant cell structure with two cells in each dimension
`0, …, 3`, lifting the cell structure of `L(2, 1) = ℝP³`. -/
theorem nonempty_equivariantCWStructure_two_one :
    Nonempty (LensSpace.EquivariantCWStructure 2 1) :=
  ⟨equivariantCWStructure⟩

end

end HT.Witnesses.Topology.CWComplex.Classical.Skeleton
