import Canon.Skein.MultiCurve.DehnThurston
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.ProjIcc
import Canon.Lemmas.Skein.PerforatedDisc
import Canon.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

open Set Topology CurveDiagram Real DehnThurston
open scoped Manifold

namespace DehnThurston.Sanity

section Pants

theorem notMem_ball_of_re {z c : ℂ} (h : 1 ≤ |z.re - c.re|) : z ∉ Metric.ball c 1 := by
  intro hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have := Complex.abs_re_le_norm (z - c)
  rw [Complex.sub_re] at this
  linarith

/-- The three feet of `Y` lie in `P`: the boundary circles belong to the pair of pants. -/
theorem feet_mem_pants : (4 * Complex.I : ℂ) ∈ pants ∧ (-1 : ℂ) ∈ pants ∧ (1 : ℂ) ∈ pants := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [Metric.mem_closedBall]
  · rintro (h | h) <;> exact notMem_ball_of_re (by norm_num) h
  · simp [Metric.mem_closedBall]
  · rintro (h | h) <;> exact notMem_ball_of_re (by norm_num) h
  · simp [Metric.mem_closedBall]
  · rintro (h | h) <;> exact notMem_ball_of_re (by norm_num) h

theorem segments_subset_pants :
    segment ℝ 0 (4 * Complex.I) ∪ segment ℝ (-1 : ℂ) 1 ⊆ pants := by
  rintro z (hz | hz)
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hz : a • (0 : ℂ) + b • (4 * Complex.I) = ((4 * b : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
      ring
    rw [hz]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    · rintro (h | h) <;> exact notMem_ball_of_re (by norm_num) h
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hz : a • (-1 : ℂ) + b • (1 : ℂ) = ((b - a : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    rw [hz]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rintro (h | h)
      · refine notMem_ball_of_re ?_ h
        rw [Complex.ofReal_re, Complex.neg_re, Complex.re_ofNat, abs_of_nonneg (by linarith)]
        linarith
      · refine notMem_ball_of_re ?_ h
        rw [Complex.ofReal_re, Complex.re_ofNat, abs_of_nonpos (by linarith)]
        linarith

theorem pantsCircle_foot :
    pantsCircle 0 4 0 = 4 * Complex.I ∧ pantsCircle 1 1 0 = -1 ∧ pantsCircle 2 1 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pantsCircle, Complex.exp_mul_I]
  · simp [pantsCircle]; norm_num
  · simp [pantsCircle]; norm_num

/-- The three edges of `Y` are the segment from `0` to `4i` and the two halves of `[-1, 1]`. -/
theorem pantsY_eq : pantsY = segment ℝ 0 (4 * Complex.I) ∪ segment ℝ (-1 : ℂ) 1 := by
  have e : (⋃ k, segment ℝ 0 (pantsCircle k (![4, 1, 1] k) 0)) =
      segment ℝ 0 (4 * Complex.I) ∪ segment ℝ (-1 : ℂ) 1 := by
    have h₀ : segment ℝ (-1 : ℂ) 1 = segment ℝ 0 (-1) ∪ segment ℝ 0 1 := by
      apply Subset.antisymm
      · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        rcases le_total a b with h | h
        · refine Or.inr ⟨2 * a, b - a, by linarith, by linarith, by linarith, ?_⟩
          apply Complex.ext <;> simp; linarith
        · refine Or.inl ⟨2 * b, a - b, by linarith, by linarith, by linarith, ?_⟩
          apply Complex.ext <;> simp; linarith
      · have h0 : (0 : ℂ) ∈ segment ℝ (-1 : ℂ) 1 :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by apply Complex.ext <;> simp⟩
        exact union_subset ((convex_segment _ _).segment_subset h0 (left_mem_segment _ _ _))
          ((convex_segment _ _).segment_subset h0 (right_mem_segment _ _ _))
    obtain ⟨f0, f1, f2⟩ := pantsCircle_foot
    ext z
    simp only [mem_iUnion, Fin.exists_fin_succ, h₀, mem_union]
    simp [f0, f1, f2]
  rw [pantsY, e, inter_eq_right.2 segments_subset_pants]

/-- The edge towards `∂₀P` reaches the top `4i` of the outer circle. -/
theorem four_I_mem_pantsY : 4 * Complex.I ∈ pantsY := by
  rw [pantsY_eq]; exact Or.inl (right_mem_segment ℝ _ _)

/-- The base graph `Y` lies in the pair of pants `P`. -/
theorem pantsY_subset_pants : pantsY ⊆ pants := fun _ h ↦ h.1

end Pants

theorem mem_annulusDiagram_one_one :
    (Circle.exp (3 * π / 2), (-1 / 2 : ℝ)) ∈ annulusDiagram 1 1 := by
  rw [annulusDiagram, if_neg one_ne_zero]
  refine mem_iUnion.2 ⟨0, -1 / 2, ⟨by norm_num, by norm_num⟩, Prod.ext ?_ rfl⟩
  show Circle.exp _ = Circle.exp _
  congr 1
  simp only [Fin.val_zero, Nat.cast_zero, Int.cast_one, Nat.cast_one]; ring

theorem annulusDiagram_zero_of_nonpos {t : ℤ} (ht : t ≤ 0) : annulusDiagram 0 t = ∅ := by
  have h0 : t.toNat = 0 := Int.toNat_eq_zero.2 ht
  rw [annulusDiagram, if_pos rfl]
  ext x
  simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
  intro k
  exact (Fin.cast h0 k).elim0

theorem one_notMem_annulusDiagram_one_zero (h : ℝ) :
    ((1 : Circle), h) ∉ annulusDiagram 1 0 := by
  intro hmem
  rw [annulusDiagram, if_neg one_ne_zero] at hmem
  obtain ⟨k, x, -, hx⟩ := mem_iUnion.1 hmem
  have h1 : Circle.exp
      (2 * π * (((k : ℕ) : ℝ) + 1 / 2 + ((0 : ℤ) : ℝ) * (x + 1) / 2) / ((1 : ℕ) : ℝ)) = 1 :=
    congrArg Prod.fst hx
  have hk : ((k : ℕ) : ℝ) = 0 := by
    rw [Subsingleton.elim k 0]; simp only [Fin.isValue, Fin.val_eq_zero, CharP.cast_eq_zero]
  have harg :
      2 * π * (((k : ℕ) : ℝ) + 1 / 2 + ((0 : ℤ) : ℝ) * (x + 1) / 2) / ((1 : ℕ) : ℝ) = π := by
    rw [hk]; push_cast; ring
  rw [harg] at h1
  have h2 := congrArg (fun z : Circle ↦ (z : ℂ)) h1
  simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h2
  norm_num at h2

theorem annulusDiagram_nonempty {n : ℕ} {t : ℤ} (h : n ≠ 0 ∨ 0 < t) :
    (annulusDiagram n t).Nonempty := by
  unfold annulusDiagram
  split_ifs with hn
  · have hpos : 0 < t.toNat := by omega
    exact ⟨_, mem_iUnion.2 ⟨⟨0, hpos⟩, mk_mem_prod (mem_univ (1 : Circle)) (mem_singleton _)⟩⟩
  · exact ⟨_, mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero hn⟩,
      mem_image_of_mem _ (left_mem_Icc.2 (by norm_num))⟩⟩

noncomputable def unitLoop : SimpleCurveSystem 𝓘(ℝ, ℂ) ℂ ∅ where
  nA := 0
  nL := 1
  path _ s := (Circle.exp (2 * π * s) : ℂ)
  continuousOn _ := by
    apply Continuous.continuousOn
    fun_prop
  periodic _ s := by simp only [mul_add, mul_one, Circle.exp_add_two_pi]
  injective := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ hs hs' h
    rcases c with i | i
    · exact i.elim0
    rcases c' with j | j
    · exact j.elim0
    obtain rfl := Subsingleton.elim i j
    simp only [Sum.elim_inr, mem_Ico] at hs hs'
    have h' : Circle.exp (2 * π * s) = Circle.exp (2 * π * s') := Circle.ext h
    have hm : ∀ x : ℝ, 0 ≤ x ∧ x < 1 → 2 * π * x ∈ Ico 0 (2 * π) := fun x hx ↦
      ⟨mul_nonneg (by positivity) hx.1, mul_lt_of_lt_one_right (by positivity) hx.2⟩
    have h2 := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith) (hm s hs) (hm s' hs') h'
    rw [mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h2]
  notMem_boundary _ _ _ := by simp only [ModelWithCorners.Boundaryless.boundary_eq_empty,
    Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_ofNat, mem_empty_iff_false,
    not_false_eq_true]
  end_mem i := i.elim0

theorem unitLoop_isTrivial : unitLoop.IsTrivial (.inr ⟨0, Nat.one_pos⟩) := by
  unfold SimpleCurveSystem.IsTrivial
  refine ⟨Subtype.val, IsEmbedding.subtypeVal, ?_⟩
  show Subtype.val '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
    range (fun s : ℝ ↦ (Circle.exp (2 * π * s) : ℂ))
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, -, ht⟩ := Circle.surjOn_exp_neg_pi_pi
      (mem_univ (⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩ : Circle))
    refine ⟨t / (2 * π), ?_⟩
    have htt : 2 * π * (t / (2 * π)) = t := by
      field_simp
    show ((Circle.exp (2 * π * (t / (2 * π))) : ℂ)) = z
    rw [htt, ht]
  · rintro ⟨s, rfl⟩
    exact ⟨⟨(Circle.exp (2 * π * s) : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
      Circle.norm_coe _, rfl⟩

theorem unitLoop_not_reduced : ¬ ∀ c, ¬ unitLoop.IsTrivial c := fun h ↦ h _ unitLoop_isTrivial

theorem pantsDiagram_zero : pantsDiagram 0 = ∅ := by
  simp only [pantsDiagram, Pi.zero_apply, add_zero, Nat.not_odd_zero, ↓reduceIte, Std.le_refl,
    and_self, Nat.add_zero, Nat.sub_zero, Nat.reduceDiv, Fin.isValue, tsub_self, Nat.zero_div,
    zero_tsub, CharP.cast_eq_zero, zero_add, div_one, iUnion_of_empty, neg_add_rev, union_self]

theorem pantsDiagram_of_odd {n : Fin 3 → ℕ} (h : Odd (n 0 + n 1 + n 2)) : pantsDiagram n = ∅ := by
  unfold pantsDiagram
  exact if_pos h

theorem pantsCircle_mem_pantsDiagram_two_zero_zero :
    pantsCircle 0 4 (π / 2) ∈ pantsDiagram ![2, 0, 0] ∧
      pantsCircle 0 4 (3 * π / 2) ∈ pantsDiagram ![2, 0, 0] := by
  have h₀ : (![2, 0, 0] : Fin 3 → ℕ) 0 = 2 := rfl
  have h₁ : (![2, 0, 0] : Fin 3 → ℕ) 1 = 0 := rfl
  have h₂ : (![2, 0, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  have h₄ : (![4, 1, 1] : Fin 3 → ℝ) 0 = 4 := rfl
  unfold pantsDiagram pantsArc
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  refine ⟨Or.inl (Or.inl (mem_iUnion.2 ⟨⟨0, by decide⟩, Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩,
    ?_⟩)⟩)), Or.inl (Or.inl (mem_iUnion.2 ⟨⟨0, by decide⟩, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩,
    ?_⟩⟩))⟩
  · simp only [h₀, h₄]
    congr 1
    norm_num
    try ring
  · simp only [h₀, h₁, h₂, h₄]
    congr 1
    norm_num
    try ring

theorem neg_three_eighths_mem_pantsDiagram : (-3 / 8 : ℂ) ∈ pantsDiagram ![2, 0, 0] := by
  have h₂ : (![2, 0, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  unfold pantsDiagram pantsArc
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  refine Or.inl (Or.inl (mem_iUnion.2 ⟨⟨0, by decide⟩, Or.inl (Or.inr (mem_iUnion.2 ⟨⟨0, by decide⟩,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩⟩))⟩))
  apply Complex.ext <;> norm_num [h₂]

theorem mk_mem_segment_of_le {a b x h : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    (⟨x, h⟩ : ℂ) ∈ segment ℝ (⟨a, h⟩ : ℂ) ⟨b, h⟩ := by
  rcases eq_or_lt_of_le (ha.trans hb) with hab | hab
  · obtain rfl : x = a := le_antisymm (hab ▸ hb) ha
    exact left_mem_segment _ _ _
  · have hba : b - a ≠ 0 := by linarith
    refine ⟨(b - x) / (b - a), (x - a) / (b - a), div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), by field_simp; ring, ?_⟩
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> field_simp <;> ring

theorem pantsCircle_mem_pantsDiagram_three_two_three :
    pantsCircle 1 1 (π / 2) ∈ pantsDiagram ![3, 2, 3] ∧
      pantsCircle 1 1 (3 * π / 2) ∈ pantsDiagram ![3, 2, 3] := by
  have h₀ : (![3, 2, 3] : Fin 3 → ℕ) 0 = 3 := rfl
  have h₁ : (![3, 2, 3] : Fin 3 → ℕ) 1 = 2 := rfl
  have h₂ : (![3, 2, 3] : Fin 3 → ℕ) 2 = 3 := rfl
  have h₄ : (![4, 1, 1] : Fin 3 → ℝ) 1 = 1 := rfl
  unfold pantsDiagram pantsArc
  rw [if_neg (by decide), if_pos (by decide)]
  refine ⟨Or.inl (Or.inl (mem_iUnion.2 ⟨⟨0, by decide⟩, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩,
    ?_⟩⟩)), Or.inl (Or.inr (mem_iUnion.2 ⟨⟨0, by decide⟩, Or.inl (Or.inl ⟨0,
    ⟨le_rfl, zero_le_one⟩, ?_⟩)⟩))⟩
  · simp only [h₀, h₁, h₂, h₄]
    congr 1
    norm_num
    try ring
  · simp only [h₀, h₁, h₂, h₄]
    congr 1
    norm_num
    try ring

theorem mem_pantsDiagram_one_one_zero : (⟨-7 / 2, 1 / 2⟩ : ℂ) ∈ pantsDiagram ![1, 1, 0] := by
  have h₀ : (![1, 1, 0] : Fin 3 → ℕ) 0 = 1 := rfl
  have h₁ : (![1, 1, 0] : Fin 3 → ℕ) 1 = 1 := rfl
  have h₂ : (![1, 1, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  have hR : 7 / 2 ≤ √(221 / 16) := (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  have hr : √(21 / 16) ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  unfold pantsDiagram pantsArc
  rw [if_neg (by decide), if_pos (by decide)]
  refine Or.inl (Or.inl (mem_iUnion.2 ⟨⟨0, by decide⟩, Or.inl (Or.inr (mem_iUnion.2
    ⟨⟨0, by decide⟩, ?_⟩))⟩))
  convert mk_mem_segment_of_le (h := 1 / 2) (a := -√(221 / 16)) (b := -2 - √(21 / 16))
    (x := -7 / 2) (by linarith) (by linarith) using 2 <;>
    apply Complex.ext <;> norm_num [h₀, h₁, h₂]

theorem eleven_sixteenths_mem_pantsDiagram_zero_two_zero :
    (11 / 16 : ℂ) ∈ pantsDiagram ![0, 2, 0] ∧ (11 / 16 : ℂ) ∈ pantsY := by
  rw [pantsY_eq]
  have h₂ : (![0, 2, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  refine ⟨?_, Or.inr ⟨5 / 32, 27 / 32, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  unfold pantsDiagram pantsArc
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  refine Or.inl (Or.inl (mem_iUnion.2 ⟨⟨0, by decide⟩, Or.inl (Or.inr (mem_iUnion.2
    ⟨⟨1, by decide⟩, ⟨63 / 71, 8 / 71, by norm_num, by norm_num, by norm_num, ?_⟩⟩))⟩))
  apply Complex.ext <;> norm_num [h₂]

theorem I_div_two_mem_pantsDiagram_one_two_five :
    Complex.I / 2 ∈ pantsDiagram ![1, 2, 5] ∧ Complex.I / 2 ∈ pantsY := by
  rw [pantsY_eq]
  have hI : Complex.I / 2 = ⟨0, 1 / 2⟩ := by
    apply Complex.ext <;> simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re,
      Complex.I_im, zero_div, one_div]
  have h₀ : (![1, 2, 5] : Fin 3 → ℕ) 0 = 1 := rfl
  have h₁ : (![1, 2, 5] : Fin 3 → ℕ) 1 = 2 := rfl
  have h₂ : (![1, 2, 5] : Fin 3 → ℕ) 2 = 5 := rfl
  have hr : √(21 / 16) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  refine ⟨?_, Or.inl ⟨7 / 8, 1 / 8, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · unfold pantsDiagram pantsArc
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    refine Or.inl (Or.inl (mem_iUnion.2 ⟨⟨0, by decide⟩, Or.inl (Or.inr (mem_iUnion.2
      ⟨⟨0, by decide⟩, ?_⟩))⟩))
    rw [segment_symm, hI]
    convert mk_mem_segment_of_le (h := 1 / 2) (a := -11 / 16) (b := 2 - √(21 / 16)) (x := 0)
      (by norm_num) (by linarith) using 2 <;>
      apply Complex.ext <;> norm_num [h₀, h₁, h₂]
  · apply Complex.ext <;> norm_num

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {B : Finset S}

theorem support_out_empty :
    (⋃ c, (Quot.out (ReducedMultiCurve.empty I S B)).1.path c '' dom c) = ∅ := by
  let f : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c} → Prop :=
    fun X ↦ (⋃ c, X.1.path c '' dom c) = ∅
  have hf : ∀ X Y : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c},
      SimpleCurveSystem.IsotopicRel (B : Set S) (⋃ c, X.1.path c '' dom c)
        (⋃ c, Y.1.path c '' dom c) → f X = f Y := by
    rintro X Y ⟨h, -, -, -, hh⟩
    simp only [f, ← hh, image_eq_empty]
  have hE : f ⟨SimpleCurveSystem.empty I S B, fun c ↦ c.elim Fin.elim0 Fin.elim0⟩ := by
    simp only [f]
    exact eq_empty_iff_forall_notMem.2 fun x hx ↦ by
      obtain ⟨c, -⟩ := mem_iUnion.1 hx
      exact c.elim Fin.elim0 Fin.elim0
  exact (congrArg (Quot.lift f hf) (Quot.out_eq (ReducedMultiCurve.empty I S B))).mpr hE

theorem isotopicRel_refl (K X : Set S) : SimpleCurveSystem.IsotopicRel K X X :=
  ⟨fun _ ↦ Homeomorph.refl S, (Homeomorph.refl S).continuous.comp continuous_snd, rfl,
    fun _ _ _ ↦ rfl, by simp only [Homeomorph.refl_apply, id_eq, image_id']⟩

variable (P : ParametrizedPantsDecomposition I S B)

theorem inStandardPosition_empty : P.InStandardPosition ∅ (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨fun i ↦ ⟨fun _ ↦ le_rfl, ?_⟩, fun p ↦ ?_⟩
  · rw [empty_inter]
    show ∅ = P.annulus i '' annulusDiagram 0 0
    rw [annulusDiagram_zero_of_nonpos le_rfl, image_empty]
  · rw [empty_inter]
    show ∅ = P.chart p '' pantsDiagram 0
    rw [pantsDiagram_zero, image_empty]

theorem coords_emptyMultiCurve : P.coords (ReducedMultiCurve.empty I S B) = 0 := by
  unfold ParametrizedPantsDecomposition.coords
  split
  next h =>
    obtain ⟨Y, hY, hcan⟩ := h.choose_spec
    obtain ⟨g, -, -, -, hg⟩ := hY
    rw [support_out_empty, image_empty] at hg
    subst hg
    have hv : ∀ i, h.choose.1 i = 0 ∧ h.choose.2 i = 0 := by
      intro i
      obtain ⟨hle, heq⟩ := hcan.1 i
      rw [empty_inter, eq_comm, image_eq_empty] at heq
      by_cases hc : h.choose.1 i ≠ 0 ∨ 0 < h.choose.2 i
      · exact absurd heq (annulusDiagram_nonempty hc).ne_empty
      · simp only [not_or, ne_eq, not_not, not_lt] at hc
        exact ⟨hc.1, le_antisymm hc.2 (hle hc.1)⟩
    exact Prod.ext (funext fun i ↦ (hv i).1) (funext fun i ↦ (hv i).2)
  next h =>
    exact (h ⟨(fun _ ↦ 0, fun _ ↦ 0), ∅, by rw [support_out_empty]; exact isotopicRel_refl _ _,
      inStandardPosition_empty P⟩).elim

theorem coords_eq_of_inStandardPosition (C : ReducedMultiCurve I S B)
    (n : Fin (P.d + P.s) → ℕ) (t : Fin (P.d + P.s) → ℤ)
    (h : P.InStandardPosition (⋃ c, (Quot.out C).1.path c '' dom c) n t)
    (huniq : ∀ (v : (Fin (P.d + P.s) → ℕ) × (Fin (P.d + P.s) → ℤ)) (Y : Set S),
      SimpleCurveSystem.IsotopicRel {x ∈ (B : Set S) | ∃ i, ∃ h ∈ ({-1, 1} : Set ℝ), P.annulus i (1, h) = x}
        (⋃ c, (Quot.out C).1.path c '' dom c) Y → P.InStandardPosition Y v.1 v.2 → v = (n, t)) :
    P.coords C = (n, t) := by
  have hex : ∃ v : (Fin (P.d + P.s) → ℕ) × (Fin (P.d + P.s) → ℤ), ∃ Y,
      SimpleCurveSystem.IsotopicRel {x ∈ (B : Set S) | ∃ i, ∃ h ∈ ({-1, 1} : Set ℝ), P.annulus i (1, h) = x}
        (⋃ c, (Quot.out C).1.path c '' dom c) Y ∧ P.InStandardPosition Y v.1 v.2 :=
    ⟨(n, t), _, isotopicRel_refl _ _, h⟩
  unfold ParametrizedPantsDecomposition.coords
  rw [dif_pos hex]
  obtain ⟨Y, hY, hs⟩ := hex.choose_spec
  exact huniq _ Y hY hs

theorem emptyMultiCurve_mem_withCoords : ReducedMultiCurve.empty I S B ∈ P.withCoords 0 0 :=
  coords_emptyMultiCurve P

theorem withCoords_eq_empty {n : Fin (P.d + P.s) → ℕ} {t : Fin (P.d + P.s) → ℤ}
    {i : Fin (P.d + P.s)} (hn : n i = 0) (ht : t i < 0) : P.withCoords n t = ∅ := by
  ext C
  simp only [ParametrizedPantsDecomposition.withCoords, mem_ofPred_eq, mem_empty_iff_false,
    iff_false]
  intro hC
  unfold ParametrizedPantsDecomposition.coords at hC
  split at hC
  next h =>
    obtain ⟨Y, -, hcan⟩ := h.choose_spec
    rw [hC] at hcan
    exact absurd ((hcan.1 i).1 hn) (not_le.2 ht)
  next h =>
    have h0 : (0 : ℤ) = t i := congrArg (fun v ↦ v.2 i) hC
    omega

theorem mem_fibre_empty :
    (∀ b : B, P.boundaryCount (ReducedMultiCurve.empty I S B) b = (0 : B → ℕ) b) ∧
      ∀ j, (P.coords (ReducedMultiCurve.empty I S B)).1 (Fin.natAdd P.d j) =
        (0 : Fin P.s → ℕ) j := by
  refine ⟨fun b ↦ ?_, fun j ↦ ?_⟩
  · unfold ParametrizedPantsDecomposition.boundaryCount
    rw [support_out_empty, empty_inter, ncard_empty]
    rfl
  · rw [coords_emptyMultiCurve]
    rfl

theorem realizable_zero : P.Realizable 0 0 := by
  unfold ParametrizedPantsDecomposition.Realizable
  exact ⟨_, mem_fibre_empty P⟩

theorem realizable_iff_hSpace_ne_bot (R : Type*) [Semiring R] [Nontrivial R] (ν : B → ℕ)
    (m : Fin P.s → ℕ) : P.Realizable ν m ↔ P.hSpace R ν m ≠ ⊥ := by
  unfold ParametrizedPantsDecomposition.Realizable
  constructor
  · rintro ⟨C, hC⟩ hbot
    have hmem : Finsupp.single C (1 : R) ∈ P.hSpace R ν m := Finsupp.single_mem_supported R 1 hC
    rw [hbot, Submodule.mem_bot, Finsupp.single_eq_zero] at hmem
    exact one_ne_zero hmem
  · intro h
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
    obtain ⟨C, hC⟩ := Finsupp.support_nonempty_iff.2 hx0
    exact ⟨C, (Finsupp.mem_supported R x).1 hx hC⟩

theorem hSpaceToLaurent_single (R : Type*) [CommSemiring R] (ν : B → ℕ) (m : Fin P.s → ℕ)
    (C : ReducedMultiCurve I S B) (r : R) (h : Finsupp.single C r ∈ P.hSpace R ν m) :
    P.hSpaceToLaurent R ν m ⟨_, h⟩ = AddMonoidAlgebra.single (P.coords C).2 r := by
  show (AddMonoidAlgebra.coeffLinearEquiv R).symm
    (Finsupp.mapDomain (fun C ↦ (P.coords C).2) (Finsupp.single C r)) = _
  rw [Finsupp.mapDomain_single]
  rfl

theorem hSpaceToLaurent_empty (R : Type*) [CommSemiring R] :
    P.hSpaceToLaurent R 0 0
      ⟨_, Finsupp.single_mem_supported R (1 : R) (mem_fibre_empty P)⟩ = 1 := by
  refine (hSpaceToLaurent_single P R 0 0 (ReducedMultiCurve.empty I S B) 1 _).trans ?_
  rw [coords_emptyMultiCurve]
  exact AddMonoidAlgebra.one_def.symm

theorem isOmega_empty_of_forall
    (hP : ∀ i : Fin (P.d + P.s),
      (i : ℕ) < P.d ∧ Disjoint (P.annulus i '' (univ ×ˢ {-1} : Set (Circle × ℝ))) (B : Set S)) :
    P.IsOmega (ReducedMultiCurve.empty I S B) := by
  unfold ParametrizedPantsDecomposition.IsOmega
  rw [coords_emptyMultiCurve]
  exact Prod.ext (funext fun i ↦ (if_pos (hP i)).symm) rfl

open Classical in
theorem not_isOmega_empty {i : Fin (P.d + P.s)}
    (hi : ¬ ((i : ℕ) < P.d ∧
      Disjoint (P.annulus i '' (univ ×ˢ {-1} : Set (Circle × ℝ))) (B : Set S))) :
    ¬ P.IsOmega (ReducedMultiCurve.empty I S B) := by
  intro hΩ
  unfold ParametrizedPantsDecomposition.IsOmega at hΩ
  rw [coords_emptyMultiCurve] at hΩ
  have h : (0 : ℕ) = if (i : ℕ) < P.d ∧
      Disjoint (P.annulus i '' (univ ×ˢ {-1} : Set (Circle × ℝ))) (B : Set S) then 0 else 2 :=
    congrArg (fun v ↦ v.1 i) hΩ
  rw [if_neg hi] at h
  exact absurd h (by norm_num)

theorem single_mem_hSpace_of_isOmega (R : Type*) [Semiring R] {C : ReducedMultiCurve I S B}
    (hΩ : P.IsOmega C) :
    Finsupp.single C (1 : R) ∈ P.hSpace R (fun b ↦ P.boundaryCount C b) (fun _ ↦ 2) := by
  refine Finsupp.single_mem_supported R 1 ⟨fun b ↦ rfl, fun j ↦ ?_⟩
  unfold ParametrizedPantsDecomposition.IsOmega at hΩ
  rw [hΩ]
  exact if_neg fun h ↦ absurd h.1 (Nat.not_lt.2 (Nat.le_add_right _ _))

theorem orderKey_lt_of_weight_lt {C C' : ReducedMultiCurve I S B}
    (h : ∑ i, (P.coords C).1 i < ∑ i, (P.coords C').1 i) : P.orderKey C < P.orderKey C' := by
  unfold ParametrizedPantsDecomposition.orderKey
  exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem empty_mem_triangular : ReducedMultiCurve.empty I S B ∈ P.triangular := by
  simp only [ParametrizedPantsDecomposition.triangular, mem_ofPred_eq, coords_emptyMultiCurve]
  exact ⟨fun p ↦ ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, fun i _ ↦ rfl⟩

theorem not_mem_triangular_of_isOmega {C : ReducedMultiCurve I S B} (hΩ : P.IsOmega C)
    (p : P.Pants)
    (h0 : ((P.leg p 0).1 : ℕ) < P.d ∧
      Disjoint (P.annulus (P.leg p 0).1 '' (univ ×ˢ {-1} : Set (Circle × ℝ))) (B : Set S))
    (h1 : ((P.leg p 1).1 : ℕ) < P.d ∧
      Disjoint (P.annulus (P.leg p 1).1 '' (univ ×ˢ {-1} : Set (Circle × ℝ))) (B : Set S))
    (h2 : ¬ (((P.leg p 2).1 : ℕ) < P.d ∧
      Disjoint (P.annulus (P.leg p 2).1 '' (univ ×ˢ {-1} : Set (Circle × ℝ))) (B : Set S))) :
    C ∉ P.triangular := by
  intro hC
  have h := (hC.1 p).2.2
  unfold ParametrizedPantsDecomposition.IsOmega at hΩ
  rw [hΩ] at h
  simp only [if_pos h0, if_pos h1, if_neg h2] at h
  omega

end Generic

theorem leadingTerm_example :
    Finsupp.leadingTerm id (Finsupp.single 1 2 + Finsupp.single 3 5 : ℕ →₀ ℤ) =
      Finsupp.single 3 5 := by
  have hx : ∀ a, (Finsupp.single 1 2 + Finsupp.single 3 5 : ℕ →₀ ℤ) a =
      (if a = 1 then 2 else 0) + (if a = 3 then 5 else 0) := by
    intro a
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hsupp : ∀ a, (Finsupp.single 1 2 + Finsupp.single 3 5 : ℕ →₀ ℤ) a ≠ 0 ↔ a = 1 ∨ a = 3 := by
    intro a
    rw [hx]
    split_ifs <;> constructor <;> intro h <;> omega
  ext a
  simp only [Finsupp.leadingTerm, Finsupp.filter_apply, Finsupp.mem_support_iff, hsupp, id_eq]
  rw [hx, Finsupp.single_apply]
  by_cases hc : ∀ a' ∈ (Finsupp.single 1 2 + Finsupp.single 3 5 : ℕ →₀ ℤ).support, a' ≤ a
  · have h3 := hc 3 (by rw [Finsupp.mem_support_iff, hsupp]; exact Or.inr rfl)
    rw [if_pos hc]
    split_ifs <;> omega
  · rw [if_neg hc]
    have ha : a < 3 := by
      by_contra hlt
      exact hc fun a' h' ↦ by rw [Finsupp.mem_support_iff, hsupp] at h'; omega
    split_ifs <;> omega

theorem pantsCorrection_example :
    pantsCorrection (Units.mk0 (2 : ℚ) two_ne_zero) ![3, 1, 0] 0 1 2 =
      AddMonoidAlgebra.single (Pi.single 1 1) 2 +
        AddMonoidAlgebra.single (Pi.single 0 1 - Pi.single 2 1) (1 / 2) := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, pantsCorrection, Fin.isValue,
    Matrix.cons_val_zero, Nat.cast_ofNat, Matrix.cons_val_one, Nat.cast_one, Int.reduceSub,
    Matrix.cons_val, CharP.cast_eq_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    EuclideanDomain.div_self, zpow_ofNat, pow_one, Units.val_mk0, Int.reduceNeg, zpow_neg,
    Units.val_inv_eq_inv_val, one_div]

theorem pantsCorrection_of_eq_add {R ι : Type*} [CommSemiring R] [DecidableEq ι] (A : Rˣ)
    (n : ι → ℕ) {i j k : ι} (h : n i = n j + n k) :
    pantsCorrection A n i j k = AddMonoidAlgebra.single (Pi.single j 1) 1 +
      AddMonoidAlgebra.single (Pi.single i 1 - Pi.single k 1) 1 := by
  have h0 : ((n i : ℤ) - n j - n k) / 2 = 0 := by rw [h]; push_cast; omega
  simp only [pantsCorrection, h0, neg_zero, zpow_zero, Units.val_one]

section Annulus

instance fact_neg_one_lt_one : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩

instance fact_neg_one_le_one : Fact ((-1 : ℝ) ≤ 1) := ⟨by norm_num⟩

open Classical in
noncomputable def starMarks : Finset (Circle × Icc (-1 : ℝ) 1) := {(1, ⊥), (1, ⊤)}

theorem boundary_annulus :
    ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (-1 : ℝ) 1) = univ ×ˢ {⊥, ⊤} :=
  boundary_product (𝓡 1)

theorem mem_connectedComponentIn_boundary (z : Circle) {q : Icc (-1 : ℝ) 1}
    (hq : q = ⊥ ∨ q = ⊤) :
    (z, q) ∈ connectedComponentIn (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (-1 : ℝ) 1))
      (1, q) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hpre : IsPreconnected (range fun u : ℝ ↦ (Circle.exp u, q)) :=
    isPreconnected_range (Circle.exp.continuous.prodMk continuous_const)
  refine hpre.subset_connectedComponentIn (x := (1, q)) ⟨0, Prod.ext Circle.exp_zero rfl⟩ ?_
    ⟨t, rfl⟩
  rintro _ ⟨u, rfl⟩
  rw [boundary_annulus]
  refine ⟨mem_univ _, ?_⟩
  rcases hq with rfl | rfl
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton _)

noncomputable def arcPath (s : ℝ) : Circle × Icc (-1 : ℝ) 1 :=
  (Circle.exp π, projIcc (-1) 1 (by norm_num) (2 * s - 1))

theorem continuous_arcPath : Continuous arcPath :=
  continuous_const.prodMk (continuous_projIcc.comp (by fun_prop))

theorem arcPath_snd {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (arcPath s).2 = ⟨2 * s - 1, by constructor <;> linarith [hs.1, hs.2]⟩ := by
  show projIcc (-1 : ℝ) 1 (by norm_num) (2 * s - 1) = _
  exact projIcc_of_mem _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem arcPath_zero : arcPath 0 = (Circle.exp π, ⊥) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [arcPath, coe_projIcc, Set.Icc.coe_bot]
  norm_num [min_def, max_def]

theorem arcPath_one : arcPath 1 = (Circle.exp π, ⊤) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [arcPath, coe_projIcc, Set.Icc.coe_top]
  norm_num [min_def, max_def]

theorem exp_pi_ne_one : Circle.exp π ≠ 1 := by
  intro h
  have h2 := congrArg (fun z : Circle ↦ (z : ℂ)) h
  simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h2
  norm_num at h2

theorem mk_notMem_bot_top {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (h : x ∈ Icc (-1 : ℝ) 1) :
    (⟨x, h⟩ : Icc (-1 : ℝ) 1) ∉ ({⊥, ⊤} : Set (Icc (-1 : ℝ) 1)) := by
  rintro (h1 | h1)
  · have h2 := congrArg Subtype.val h1
    simp only [Set.Icc.coe_bot] at h2
    linarith [hx.1]
  · rw [mem_singleton_iff] at h1
    have h2 := congrArg Subtype.val h1
    simp only [Set.Icc.coe_top] at h2
    linarith [hx.2]

theorem arcEnd_spec {q : Icc (-1 : ℝ) 1} (hq : q = ⊥ ∨ q = ⊤) :
    (Circle.exp π, q) ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (-1 : ℝ) 1) \ ↑starMarks ∧
      ∃ b ∈ starMarks, (Circle.exp π, q) ∈ connectedComponentIn
        (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (-1 : ℝ) 1)) b := by
  have hmem : ∀ z : Circle, (z, q) ∈ starMarks ↔ z = 1 := by
    intro z
    simp only [starMarks, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases hq with rfl | rfl
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
  refine ⟨⟨?_, fun h ↦ exp_pi_ne_one ((hmem _).1 (Finset.mem_coe.1 h))⟩, (1, q), (hmem 1).2 rfl,
    mem_connectedComponentIn_boundary _ hq⟩
  rw [boundary_annulus]
  refine ⟨mem_univ _, ?_⟩
  rcases hq with rfl | rfl
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton _)

noncomputable def annulusArc :
    SimpleCurveSystem ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (-1 : ℝ) 1) starMarks where
  nA := 1
  nL := 0
  path _ := arcPath
  continuousOn _ := continuous_arcPath.continuousOn
  periodic j := j.elim0
  injective := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ hs hs' h
    rcases c with i | i
    swap
    · exact i.elim0
    rcases c' with j | j
    swap
    · exact j.elim0
    obtain rfl := Subsingleton.elim i j
    simp only [Sum.elim_inl] at hs hs'
    have h2 : (2 * s - 1 : ℝ) = 2 * s' - 1 := by
      have h3 := congrArg Prod.snd h
      rw [arcPath_snd hs, arcPath_snd hs'] at h3
      exact congrArg Subtype.val h3
    have hss : s = s' := by linarith
    subst hss
    rfl
  notMem_boundary := by
    rintro (i | i) s hs
    swap
    · exact i.elim0
    simp only [openDom, Sum.elim_inl, mem_Ioo] at hs
    rw [boundary_annulus]
    rintro ⟨-, h⟩
    rw [arcPath_snd ⟨hs.1.le, hs.2.le⟩] at h
    exact mk_notMem_bot_top ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ h
  end_mem i e he := by
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · rw [arcPath_zero]
      exact arcEnd_spec (Or.inl rfl)
    · rw [arcPath_one]
      exact arcEnd_spec (Or.inr rfl)

theorem annulusArc_nA_nL : annulusArc.nA = 1 ∧ annulusArc.nL = 0 := ⟨rfl, rfl⟩

end Annulus

instance emptyChartedSpace : ChartedSpace ℝ Empty := ChartedSpace.empty ℝ Empty

/-- A surface is not empty: a decomposition needs a connected space. -/
theorem isEmpty_parametrizedPantsDecomposition_empty :
    IsEmpty (ParametrizedPantsDecomposition 𝓘(ℝ, ℝ) Empty ∅) :=
  ⟨fun P ↦ P.isConnectedSurface.2.2.toNonempty.elim fun x ↦ x.elim⟩

/-- A surface with a parametrised pants decomposition is compact. -/
theorem compactSpace_of_parametrizedPantsDecomposition {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] {B : Finset S}
    (P : ParametrizedPantsDecomposition I S B) : CompactSpace S := by
  have := P.finite_pants
  have hP : IsCompact pants :=
    (isCompact_closedBall _ _).diff (Metric.isOpen_ball.union Metric.isOpen_ball)
  refine ⟨P.cover ▸ (isCompact_iUnion fun i ↦ ?_).union (isCompact_iUnion fun p ↦ ?_)⟩
  · exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (continuousOn_iff_continuous_domRestrict.2 (P.isEmbedding_annulus i).continuous)
  · exact hP.image_of_continuousOn
      (continuousOn_iff_continuous_domRestrict.2 (P.isEmbedding_chart p).continuous)

/-- Non-example: the plane is not compact, so it has no decomposition into finitely many annuli
and pairs of pants. -/
theorem isEmpty_parametrizedPantsDecomposition_plane :
    IsEmpty (ParametrizedPantsDecomposition 𝓘(ℝ, ℂ) ℂ ∅) :=
  ⟨fun P ↦ not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℂ)
    (compactSpace_of_parametrizedPantsDecomposition P)⟩

end DehnThurston.Sanity

namespace DehnThurston.Sanity.CollaredPants

noncomputable section

open Complex Manifold WithLp ComplexConjugate

def collared : Set ℂ := {x | ‖x - 0‖ ≤ 5 ∧ 1 / 2 ≤ ‖x - -2‖ ∧ 1 / 2 ≤ ‖x - 2‖}

abbrev Surf : Type := ↥collared

theorem zero_mem_collared : (0 : ℂ) ∈ collared := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num

open Classical in
def toF (z : ℂ) : Surf := if h : z ∈ collared then ⟨z, h⟩ else ⟨0, zero_mem_collared⟩

theorem toF_of_mem {z : ℂ} (h : z ∈ collared) : toF z = ⟨z, h⟩ := dif_pos h

theorem toF_val {z : ℂ} (h : z ∈ collared) : (toF z).1 = z := by rw [toF_of_mem h]

theorem toF_coe (x : Surf) : toF x.1 = x := toF_of_mem x.2

theorem toF_injOn {z w : ℂ} (hz : z ∈ collared) (hw : w ∈ collared) (h : toF z = toF w) :
    z = w := by
  rw [← toF_val hz, ← toF_val hw, h]

theorem continuousOn_toF {X : Type*} [TopologicalSpace X] {f : X → ℂ} {s : Set X}
    (hf : ContinuousOn f s) (hm : MapsTo f s collared) :
    ContinuousOn (fun x ↦ toF (f x)) s := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  exact hf.congr fun x hx ↦ by simp only [Function.comp_apply, toF_val (hm hx)]

theorem far (x a b : ℂ) : ‖a - b‖ - ‖x - a‖ ≤ ‖x - b‖ := by
  have := norm_sub_le (x - b) (x - a)
  rw [show x - b - (x - a) = a - b by ring] at this
  linarith

theorem near (x a b : ℂ) : ‖x - b‖ ≤ ‖x - a‖ + ‖a - b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem norm_sub_numeral :
    ‖(0 : ℂ) - -2‖ = 2 ∧ ‖(0 : ℂ) - 2‖ = 2 ∧ ‖(-2 : ℂ) - 0‖ = 2 ∧ ‖(-2 : ℂ) - 2‖ = 4 ∧
      ‖(2 : ℂ) - 0‖ = 2 ∧ ‖(2 : ℂ) - -2‖ = 4 := by
  norm_num

def pt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := toLp 2 ![a, b]

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl

@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

theorem pt_eta (y : EuclideanSpace ℝ (Fin 2)) : pt (y 0) (y 1) = y := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> rfl

theorem continuousOn_pt {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ pt (f x) (g x)) s :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.2 fun i ↦ by fin_cases i <;> simpa)

theorem continuous_coord (i : Fin 2) : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y i :=
  PiLp.continuous_apply 2 _ i

theorem mul_conj_circle (x : ℂ) (u : Circle) : x * (u : ℂ) * conj (u : ℂ) = x := by
  rw [mul_assoc, mul_conj, Circle.normSq_coe, ofReal_one, mul_one]

theorem conj_mul_circle (x : ℂ) (u : Circle) : x * conj (u : ℂ) * (u : ℂ) = x := by
  rw [mul_assoc, mul_comm (conj _), mul_conj, Circle.normSq_coe, ofReal_one, mul_one]

theorem isInducing_val_half :
    IsInducing (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
  IsInducing.subtypeVal

def unitVec (b : ℝ) : ℂ := (Real.sqrt (1 - b ^ 2) : ℝ) + b * I

theorem norm_unitVec {b : ℝ} (hb : b ^ 2 ≤ 1) : ‖unitVec b‖ = 1 := by
  have h2 : ‖unitVec b‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, unitVec, normSq_add_mul_I, Real.sq_sqrt (by linarith)]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_one]

theorem re_unitVec (b : ℝ) : (unitVec b).re = Real.sqrt (1 - b ^ 2) := by simp [unitVec]

theorem im_unitVec (b : ℝ) : (unitVec b).im = b := by simp [unitVec]

def bdFun (c : ℂ) (ρ σ : ℝ) (u : Circle) (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  pt (σ * (‖z - c‖ - ρ)) (((z - c) * conj (u : ℂ)).im / ‖z - c‖)

def bdInv (c : ℂ) (ρ σ : ℝ) (u : Circle) (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  c + ((ρ + σ * y 0 : ℝ) * unitVec (y 1)) * u

theorem bdInv_sub (c : ℂ) (ρ σ : ℝ) (u : Circle) (y : EuclideanSpace ℝ (Fin 2)) :
    (bdInv c ρ σ u y - c) * conj (u : ℂ) = (ρ + σ * y 0 : ℝ) * unitVec (y 1) := by
  rw [bdInv, add_sub_cancel_left, mul_conj_circle]

theorem norm_bdInv_sub (c : ℂ) (ρ σ : ℝ) (u : Circle) (y : EuclideanSpace ℝ (Fin 2))
    (hr : 0 ≤ ρ + σ * y 0) (hb : y 1 ^ 2 ≤ 1) : ‖bdInv c ρ σ u y - c‖ = ρ + σ * y 0 := by
  rw [bdInv, add_sub_cancel_left, norm_mul, norm_mul, Circle.norm_coe, norm_unitVec hb,
    norm_real, Real.norm_of_nonneg hr, mul_one, mul_one]

theorem norm_mul_conj (v : ℂ) (u : Circle) : ‖v * conj (u : ℂ)‖ = ‖v‖ := by
  rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]

theorem bdInv_bdFun (c : ℂ) (ρ σ : ℝ) (u : Circle) (hσ : σ * σ = 1) (z : ℂ)
    (hz : 0 < ((z - c) * conj (u : ℂ)).re) : bdInv c ρ σ u (bdFun c ρ σ u z) = z := by
  set w := (z - c) * conj (u : ℂ) with hw
  have hrw : ‖w‖ = ‖z - c‖ := norm_mul_conj _ _
  have hpos : 0 < ‖z - c‖ := by
    rw [← hrw]; exact lt_of_lt_of_le hz (re_le_norm w)
  have hsq : w.re ^ 2 + w.im ^ 2 = ‖z - c‖ ^ 2 := by
    rw [← hrw, Complex.sq_norm, normSq_apply]; ring
  have hr : ρ + σ * (σ * (‖z - c‖ - ρ)) = ‖z - c‖ := by
    rw [← mul_assoc, hσ]; ring
  have hsqrt : Real.sqrt (1 - (w.im / ‖z - c‖) ^ 2) = w.re / ‖z - c‖ := by
    rw [show 1 - (w.im / ‖z - c‖) ^ 2 = (w.re / ‖z - c‖) ^ 2 by
      field_simp; linarith]
    exact Real.sqrt_sq (div_nonneg hz.le hpos.le)
  have hw' : ((‖z - c‖ : ℝ) : ℂ) * unitVec (w.im / ‖z - c‖) = w := by
    rw [unitVec, hsqrt]
    apply Complex.ext <;> simp <;> field_simp
  simp only [bdInv, bdFun, pt_zero, pt_one]
  rw [hr, hw', hw, conj_mul_circle]
  ring

def bdChart (c : ℂ) (ρ σ δ : ℝ) (u : Circle) (hσ : σ * σ = 1)
    (hr : ∀ a : ℝ, 0 ≤ a → a < δ → 0 < ρ + σ * a)
    (hT : ∀ z ∈ collared, 0 ≤ σ * (‖z - c‖ - ρ))
    (hT' : ∀ p : ℂ, 0 ≤ σ * (‖p - c‖ - ρ) → σ * (‖p - c‖ - ρ) < δ → p ∈ collared) :
    OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) where
  toFun z := ⟨bdFun c ρ σ u z.1, by simpa [bdFun] using hT z.1 z.2⟩
  invFun y := toF (bdInv c ρ σ u y.1)
  source := {z | σ * (‖z.1 - c‖ - ρ) < δ ∧ 0 < ((z.1 - c) * conj (u : ℂ)).re}
  target := {y | y.1 0 < δ ∧ -1 < y.1 1 ∧ y.1 1 < 1}
  map_source' := by
    rintro z ⟨h1, h2⟩
    set w := (z.1 - c) * conj (u : ℂ)
    have hrw : ‖w‖ = ‖z.1 - c‖ := norm_mul_conj _ _
    have hlt : |w.im| < ‖w‖ := abs_im_lt_norm.2 h2.ne'
    have hpos : 0 < ‖w‖ := lt_of_le_of_lt (abs_nonneg _) hlt
    rw [hrw] at hlt hpos
    refine ⟨by simpa [bdFun] using h1, ?_, ?_⟩
    · show -1 < w.im / ‖z.1 - c‖
      rw [lt_div_iff₀ hpos]; linarith [neg_abs_le w.im]
    · show w.im / ‖z.1 - c‖ < 1
      rw [div_lt_one hpos]; linarith [le_abs_self w.im]
  map_target' := by
    rintro ⟨y, hy0⟩ ⟨h1, h2, h3⟩
    have hy0' : 0 ≤ y 0 := hy0
    have hb : y 1 ^ 2 ≤ 1 := by nlinarith
    have hr' := hr _ hy0' h1
    have hn := norm_bdInv_sub c ρ σ u y hr'.le hb
    have hsig : σ * (‖bdInv c ρ σ u y - c‖ - ρ) = y 0 := by
      rw [hn, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
    have hm : bdInv c ρ σ u y ∈ collared :=
      hT' _ (by rw [hsig]; exact hy0') (by rw [hsig]; exact h1)
    show σ * (‖(toF _).1 - c‖ - ρ) < δ ∧ 0 < (((toF _).1 - c) * conj (u : ℂ)).re
    rw [toF_val hm, hsig, bdInv_sub]
    refine ⟨h1, ?_⟩
    rw [re_ofReal_mul, re_unitVec]
    exact mul_pos hr' (Real.sqrt_pos.2 (by nlinarith))
  left_inv' := by
    rintro z ⟨-, h2⟩
    show toF (bdInv c ρ σ u (bdFun c ρ σ u z.1)) = z
    rw [bdInv_bdFun c ρ σ u hσ z.1 h2, toF_coe]
  right_inv' := by
    rintro ⟨y, hy0⟩ ⟨h1, h2, h3⟩
    have hy0' : 0 ≤ y 0 := hy0
    have hb : y 1 ^ 2 ≤ 1 := by nlinarith
    have hr' := hr _ hy0' h1
    have hn := norm_bdInv_sub c ρ σ u y hr'.le hb
    have hsig : σ * (‖bdInv c ρ σ u y - c‖ - ρ) = y 0 := by
      rw [hn, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
    have hm : bdInv c ρ σ u y ∈ collared :=
      hT' _ (by rw [hsig]; exact hy0') (by rw [hsig]; exact h1)
    apply Subtype.ext
    show bdFun c ρ σ u (toF (bdInv c ρ σ u y)).1 = y
    rw [toF_val hm, bdFun, hsig, bdInv_sub, hn, im_ofReal_mul, im_unitVec,
      mul_div_cancel_left₀ _ hr'.ne', pt_eta]
  open_source := by
    have h1 : Continuous fun x : ℂ ↦ σ * (‖x - c‖ - ρ) := by fun_prop
    have h2 : Continuous fun x : ℂ ↦ ((x - c) * conj (u : ℂ)).re :=
      continuous_re.comp (by fun_prop)
    have : IsOpen {x : ℂ | σ * (‖x - c‖ - ρ) < δ ∧ 0 < ((x - c) * conj (u : ℂ)).re} :=
      (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2)
    exact this.preimage continuous_subtype_val
  open_target := by
    have : IsOpen {v : EuclideanSpace ℝ (Fin 2) | v 0 < δ ∧ -1 < v 1 ∧ v 1 < 1} :=
      (isOpen_lt (continuous_coord 0) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_coord 1)).inter
          (isOpen_lt (continuous_coord 1) continuous_const))
    exact this.preimage continuous_subtype_val
  continuousOn_toFun := by
    rw [isInducing_val_half.continuousOn_iff]
    show ContinuousOn (fun z : Surf ↦ bdFun c ρ σ u z.1) _
    refine ContinuousOn.comp (g := bdFun c ρ σ u) (f := fun z : Surf ↦ z.1)
      (t := {x : ℂ | x ≠ c}) ?_ continuous_subtype_val.continuousOn ?_
    · refine continuousOn_pt (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
      intro x hx
      exact norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
    · rintro z ⟨-, h2⟩ hz
      simp only [hz, sub_self, zero_mul, zero_re, lt_self_iff_false] at h2
  continuousOn_invFun := by
    refine continuousOn_toF ?_ ?_
    · refine Continuous.continuousOn ?_
      have h0 : Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 0 :=
        (continuous_coord 0).comp continuous_subtype_val
      have h1 : Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 1 :=
        (continuous_coord 1).comp continuous_subtype_val
      simp only [bdInv, unitVec]
      fun_prop
    · rintro ⟨y, hy0⟩ ⟨h1, h2, h3⟩
      have hy0' : 0 ≤ y 0 := hy0
      have hb : y 1 ^ 2 ≤ 1 := by nlinarith
      have hr' := hr _ hy0' h1
      have hsig : σ * (‖bdInv c ρ σ u y - c‖ - ρ) = y 0 := by
        rw [norm_bdInv_sub c ρ σ u y hr'.le hb, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
      exact hT' _ (by rw [hsig]; exact hy0') (by rw [hsig]; exact h1)

def interiorF : Set ℂ := {x | ‖x - 0‖ < 5 ∧ 1 / 2 < ‖x - -2‖ ∧ 1 / 2 < ‖x - 2‖}

theorem isOpen_interiorF : IsOpen interiorF := by
  have h0 : Continuous fun x : ℂ ↦ ‖x - 0‖ := by fun_prop
  have h1 : Continuous fun x : ℂ ↦ ‖x - -2‖ := by fun_prop
  have h2 : Continuous fun x : ℂ ↦ ‖x - 2‖ := by fun_prop
  exact (isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2))

theorem interiorF_subset : interiorF ⊆ collared := fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

def inFun (z : ℂ) : EuclideanSpace ℝ (Fin 2) := pt (z.re + 10) z.im

def inInv (y : EuclideanSpace ℝ (Fin 2)) : ℂ := ((y 0 - 10 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * I

theorem inInv_inFun (z : ℂ) : inInv (inFun z) = z := by
  apply Complex.ext <;> simp [inInv, inFun]

theorem inFun_inInv (y : EuclideanSpace ℝ (Fin 2)) : inFun (inInv y) = y := by
  have h1 : (inInv y).re = y 0 - 10 := by simp [inInv]
  have h2 : (inInv y).im = y 1 := by simp [inInv]
  rw [inFun, h1, h2, sub_add_cancel, pt_eta]

theorem continuous_inFun : Continuous inFun :=
  continuousOn_univ.1 (continuousOn_pt (by fun_prop) (by fun_prop))

theorem continuous_inInv : Continuous inInv := by
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  unfold inInv
  fun_prop

theorem re_add_ten_pos (z : Surf) : 0 < z.1.re + 10 := by
  have h1 := abs_re_le_norm z.1
  have h2 : ‖z.1 - 0‖ ≤ 5 := z.2.1
  rw [sub_zero] at h2
  linarith [neg_abs_le z.1.re]

def interiorChart : OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) where
  toFun z := ⟨inFun z.1, (re_add_ten_pos z).le⟩
  invFun y := toF (inInv y.1)
  source := {z | z.1 ∈ interiorF}
  target := {y | inInv y.1 ∈ interiorF}
  map_source' z hz := by
    show inInv (inFun z.1) ∈ interiorF
    rw [inInv_inFun]; exact hz
  map_target' y hy := by
    show (toF (inInv y.1)).1 ∈ interiorF
    rw [toF_val (interiorF_subset hy)]; exact hy
  left_inv' z _ := by
    show toF (inInv (inFun z.1)) = z
    rw [inInv_inFun, toF_coe]
  right_inv' y hy := by
    apply Subtype.ext
    show inFun (toF (inInv y.1)).1 = y.1
    rw [toF_val (interiorF_subset hy), inFun_inInv]
  open_source := isOpen_interiorF.preimage continuous_subtype_val
  open_target := isOpen_interiorF.preimage (continuous_inInv.comp continuous_subtype_val)
  continuousOn_toFun := by
    rw [isInducing_val_half.continuousOn_iff]
    exact (continuous_inFun.comp continuous_subtype_val).continuousOn
  continuousOn_invFun :=
    continuousOn_toF (continuous_inInv.comp continuous_subtype_val).continuousOn
      fun _ hy ↦ interiorF_subset hy

def outerChart (u : Circle) : OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) :=
  bdChart 0 5 (-1) 1 u (by norm_num) (fun a _ ha ↦ by linarith)
    (fun z hz ↦ by have := hz.1; linarith)
    (fun p h1 h2 ↦ by
      have a := near p (-2) 0
      have b := near p 2 0
      obtain ⟨-, -, c3, -, c5, -⟩ := norm_sub_numeral
      rw [c3] at a
      rw [c5] at b
      exact ⟨by linarith, by linarith, by linarith⟩)

def leftChart (u : Circle) : OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) :=
  bdChart (-2) (1 / 2) 1 (1 / 2) u (by norm_num) (fun a ha _ ↦ by linarith)
    (fun z hz ↦ by have := hz.2.1; linarith)
    (fun p h1 h2 ↦ by
      have a := near p (-2) 0
      have b := far p (-2) 2
      obtain ⟨-, -, c3, c4, -⟩ := norm_sub_numeral
      rw [c3] at a
      rw [c4] at b
      exact ⟨by linarith, by linarith, by linarith⟩)

def rightChart (u : Circle) : OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) :=
  bdChart 2 (1 / 2) 1 (1 / 2) u (by norm_num) (fun a ha _ ↦ by linarith)
    (fun z hz ↦ by have := hz.2.2; linarith)
    (fun p h1 h2 ↦ by
      have a := near p 2 0
      have b := far p 2 (-2)
      obtain ⟨-, -, -, -, c5, c6⟩ := norm_sub_numeral
      rw [c5] at a
      rw [c6] at b
      exact ⟨by linarith, by linarith, by linarith⟩)

theorem re_mul_conj_exp_arg (v : ℂ) :
    (v * conj ((Circle.exp (arg v) : Circle) : ℂ)).re = ‖v‖ := by
  have h := norm_mul_exp_arg_mul_I v
  calc (v * conj ((Circle.exp (arg v) : Circle) : ℂ)).re
      = ((‖v‖ : ℂ) * (((Circle.exp (arg v) : Circle) : ℂ) *
          conj ((Circle.exp (arg v) : Circle) : ℂ))).re := by
        rw [← mul_assoc, Circle.coe_exp, h]
    _ = ‖v‖ := by rw [mul_conj, Circle.normSq_coe]; simp

open Classical in
def chartAtF (x : Surf) : OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) :=
  if ‖x.1 - 0‖ = 5 then outerChart (Circle.exp (arg (x.1 - 0)))
  else if ‖x.1 - -2‖ = 1 / 2 then leftChart (Circle.exp (arg (x.1 - -2)))
  else if ‖x.1 - 2‖ = 1 / 2 then rightChart (Circle.exp (arg (x.1 - 2)))
  else interiorChart

theorem ne_of_norm_eq {x c : ℂ} {r : ℝ} (h : ‖x - c‖ = r) (hr : 0 < r) : 0 < ‖x - c‖ := by
  rw [h]; exact hr

instance : ChartedSpace (EuclideanHalfSpace 2) Surf where
  atlas := range chartAtF
  chartAt := chartAtF
  mem_chart_source x := by
    unfold chartAtF
    split_ifs with h0 h1 h2
    · refine ⟨by rw [h0]; norm_num, ?_⟩
      rw [re_mul_conj_exp_arg]; exact ne_of_norm_eq h0 (by norm_num)
    · refine ⟨by rw [h1]; norm_num, ?_⟩
      rw [re_mul_conj_exp_arg]; exact ne_of_norm_eq h1 (by norm_num)
    · refine ⟨by rw [h2]; norm_num, ?_⟩
      rw [re_mul_conj_exp_arg]; exact ne_of_norm_eq h2 (by norm_num)
    · exact ⟨lt_of_le_of_ne x.2.1 h0, lt_of_le_of_ne x.2.2.1 (Ne.symm h1),
        lt_of_le_of_ne x.2.2.2 (Ne.symm h2)⟩
  chart_mem_atlas x := ⟨x, rfl⟩

theorem mem_boundary_iff (x : Surf) : x ∈ (𝓡∂ 2).boundary Surf ↔
    (‖x.1 - 0‖ = 5 ∨ ‖x.1 - -2‖ = 1 / 2 ∨ ‖x.1 - 2‖ = 1 / 2) := by
  show (𝓡∂ 2).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_coe,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  show 0 = (chartAtF x x).1 0 ↔ _
  unfold chartAtF
  split_ifs with h0 h1 h2
  · refine iff_of_true ?_ (Or.inl h0)
    show 0 = -1 * (‖x.1 - 0‖ - 5)
    rw [h0]; ring
  · refine iff_of_true ?_ (Or.inr (Or.inl h1))
    show 0 = 1 * (‖x.1 - -2‖ - 1 / 2)
    rw [h1]; ring
  · refine iff_of_true ?_ (Or.inr (Or.inr h2))
    show 0 = 1 * (‖x.1 - 2‖ - 1 / 2)
    rw [h2]; ring
  · refine iff_of_false ?_ (by tauto)
    show ¬ (0 = x.1.re + 10)
    exact (re_add_ten_pos x).ne

def collarMap : Fin 3 → Circle × ℝ → ℂ :=
  ![fun p ↦ ((9 - p.2) / 2 : ℝ) * I * (p.1 : ℂ),
    fun p ↦ -2 + ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ),
    fun p ↦ 2 - ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ)]

theorem pinned_zero (θ : ℝ) :
    _root_.DehnThurston.pantsCircle 0 4 θ = collarMap 0 (Circle.exp θ, 1) := by
  rw [show collarMap 0 (Circle.exp θ, 1) = ((9 - 1) / 2 : ℝ) * I * cexp (θ * I) from rfl]
  simp only [_root_.DehnThurston.pantsCircle, Matrix.cons_val_zero]
  rw [ofReal_add, add_mul, Complex.exp_add, exp_mul_I ((Real.pi / 2 : ℝ) : ℂ), ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

theorem pinned_one (θ : ℝ) :
    _root_.DehnThurston.pantsCircle 1 1 θ = collarMap 1 (Circle.exp (-θ), 1) := by
  rw [show collarMap 1 (Circle.exp (-θ), 1) =
    -2 + ((3 + 1) / 4 : ℝ) * conj (cexp ((-θ : ℝ) * I)) from rfl]
  rw [← Complex.exp_conj]
  simp only [_root_.DehnThurston.pantsCircle, map_mul, conj_ofReal, conj_I]
  simp
  ring_nf

theorem pinned_two (θ : ℝ) :
    _root_.DehnThurston.pantsCircle 2 1 θ = collarMap 2 (Circle.exp (-θ), 1) := by
  rw [show collarMap 2 (Circle.exp (-θ), 1) =
    2 - ((3 + 1) / 4 : ℝ) * conj (cexp ((-θ : ℝ) * I)) from rfl]
  rw [← Complex.exp_conj]
  simp only [_root_.DehnThurston.pantsCircle, map_mul, conj_ofReal, conj_I]
  simp [add_mul, Complex.exp_add, exp_pi_mul_I]
  ring_nf

theorem collarMap_pinned (k : Fin 3) (θ : ℝ) :
    _root_.DehnThurston.pantsCircle k (![4, 1, 1] k) θ =
      collarMap k (Circle.exp (if (k = 0 ↔ true = true) then θ else -θ),
        if true then 1 else -1) := by
  fin_cases k
  · simpa using pinned_zero θ
  · simpa using pinned_one θ
  · simpa using pinned_two θ

theorem norm_collarMap_zero (z : Circle) (h : ℝ) (hh : h ≤ 1) :
    ‖collarMap 0 (z, h) - 0‖ = (9 - h) / 2 := by
  rw [sub_zero, show collarMap 0 (z, h) = ((9 - h) / 2 : ℝ) * I * (z : ℂ) from rfl, norm_mul,
    norm_mul, norm_real, norm_I, Circle.norm_coe, Real.norm_of_nonneg (by linarith)]
  ring

theorem norm_collarMap_one (z : Circle) (h : ℝ) (hh : -1 ≤ h) :
    ‖collarMap 1 (z, h) - -2‖ = (3 + h) / 4 := by
  rw [show collarMap 1 (z, h) - -2 = ((3 + h) / 4 : ℝ) * conj (z : ℂ) by
    rw [show collarMap 1 (z, h) = -2 + ((3 + h) / 4 : ℝ) * conj (z : ℂ) from rfl]
    ring, norm_mul, norm_real, RCLike.norm_conj, Circle.norm_coe,
    Real.norm_of_nonneg (by linarith)]
  ring

theorem norm_collarMap_two (z : Circle) (h : ℝ) (hh : -1 ≤ h) :
    ‖collarMap 2 (z, h) - 2‖ = (3 + h) / 4 := by
  rw [show collarMap 2 (z, h) - 2 = -(((3 + h) / 4 : ℝ) * conj (z : ℂ)) by
    rw [show collarMap 2 (z, h) = 2 - ((3 + h) / 4 : ℝ) * conj (z : ℂ) from rfl]
    ring, norm_neg, norm_mul, norm_real, RCLike.norm_conj, Circle.norm_coe,
    Real.norm_of_nonneg (by linarith)]
  ring

theorem mem_pants_iff (x : ℂ) : x ∈ _root_.DehnThurston.pants ↔
    ‖x - 0‖ ≤ 4 ∧ 1 ≤ ‖x - -2‖ ∧ 1 ≤ ‖x - 2‖ := by
  simp only [_root_.DehnThurston.pants, mem_sdiff, Metric.mem_closedBall, mem_union,
    Metric.mem_ball, dist_eq_norm, not_or, not_lt]

theorem collarMap_norms (k : Fin 3) (z : Circle) (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    let x := collarMap k (z, h)
    (k = 0 → ‖x - 0‖ = (9 - h) / 2 ∧ 2 ≤ ‖x - -2‖ ∧ 2 ≤ ‖x - 2‖) ∧
    (k = 1 → ‖x - -2‖ = (3 + h) / 4 ∧ ‖x - 0‖ ≤ 3 ∧ 3 ≤ ‖x - 2‖) ∧
    (k = 2 → ‖x - 2‖ = (3 + h) / 4 ∧ ‖x - 0‖ ≤ 3 ∧ 3 ≤ ‖x - -2‖) := by
  intro x
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := norm_sub_numeral
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩ <;> subst hk
  · have hn := norm_collarMap_zero z h hh.2
    have a := near x (-2) 0
    have b := near x 2 0
    rw [c3] at a; rw [c5] at b
    exact ⟨hn, by linarith [hh.2], by linarith [hh.2]⟩
  · have hn := norm_collarMap_one z h hh.1
    have a := near x (-2) 0
    have b := far x (-2) 2
    rw [c3] at a; rw [c4] at b
    exact ⟨hn, by linarith [hh.2], by linarith [hh.2]⟩
  · have hn := norm_collarMap_two z h hh.1
    have a := near x 2 0
    have b := far x 2 (-2)
    rw [c5] at a; rw [c6] at b
    exact ⟨hn, by linarith [hh.2], by linarith [hh.2]⟩

theorem collarMap_mem (k : Fin 3) (z : Circle) (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    collarMap k (z, h) ∈ collared := by
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h hh
  have := hh.1; have := hh.2
  fin_cases k
  · obtain ⟨a, b, c⟩ := n0 rfl
    exact ⟨by simp only [Fin.zero_eta] at a ⊢; linarith, by linarith, by linarith⟩
  · obtain ⟨a, b, c⟩ := n1 rfl
    exact ⟨by linarith, by simp only [Fin.mk_one] at a ⊢; linarith, by linarith⟩
  · obtain ⟨a, b, c⟩ := n2 rfl
    exact ⟨by linarith, by linarith, by linarith⟩

theorem collarMap_mem_boundary_iff (k : Fin 3) (z : Circle) (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    toF (collarMap k (z, h)) ∈ (𝓡∂ 2).boundary Surf ↔ h = -1 := by
  rw [mem_boundary_iff, toF_val (collarMap_mem k z h hh)]
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h hh
  have := hh.1; have := hh.2
  fin_cases k
  · obtain ⟨a, b, c⟩ := n0 rfl
    simp only [Fin.zero_eta] at a b c ⊢
    constructor
    · rintro (e | e | e) <;> linarith
    · intro e; left; rw [a, e]; norm_num
  · obtain ⟨a, b, c⟩ := n1 rfl
    simp only [Fin.mk_one] at a b c ⊢
    constructor
    · rintro (e | e | e) <;> linarith
    · intro e; right; left; rw [a, e]; norm_num
  · obtain ⟨a, b, c⟩ := n2 rfl
    constructor
    · rintro (e | e | e) <;> linarith
    · intro e; right; right; rw [a, e]; norm_num

theorem collarMap_mem_pants_iff (k : Fin 3) (z : Circle) (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    collarMap k (z, h) ∈ _root_.DehnThurston.pants ↔ h = 1 := by
  rw [mem_pants_iff]
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h hh
  have := hh.1; have := hh.2
  fin_cases k
  · obtain ⟨a, b, c⟩ := n0 rfl
    simp only [Fin.zero_eta] at a b c ⊢
    constructor
    · rintro ⟨e, -, -⟩; linarith
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨a, b, c⟩ := n1 rfl
    simp only [Fin.mk_one] at a b c ⊢
    constructor
    · rintro ⟨-, e, -⟩; linarith
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨a, b, c⟩ := n2 rfl
    constructor
    · rintro ⟨-, -, e⟩; linarith
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith⟩

theorem continuous_collarMap (k : Fin 3) : Continuous (collarMap k) := by
  have hc : Continuous fun p : Circle × ℝ ↦ (p.1 : ℂ) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous fun p : Circle × ℝ ↦ p.2 := continuous_snd
  fin_cases k
  · show Continuous fun p : Circle × ℝ ↦ ((9 - p.2) / 2 : ℝ) * I * (p.1 : ℂ)
    fun_prop
  · show Continuous fun p : Circle × ℝ ↦ -2 + ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ)
    have := Complex.continuous_conj
    fun_prop
  · show Continuous fun p : Circle × ℝ ↦ 2 - ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ)
    have := Complex.continuous_conj
    fun_prop

theorem injOn_collarMap (k : Fin 3) :
    InjOn (collarMap k) (univ ×ˢ Icc (-1 : ℝ) 1) := by
  rintro ⟨z, h⟩ ⟨-, hh⟩ ⟨z', h'⟩ ⟨-, hh'⟩ e
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h hh
  obtain ⟨n0', n1', n2'⟩ := collarMap_norms k z' h' hh'
  change collarMap k (z, h) = collarMap k (z', h') at e
  fin_cases k
  · have a := (n0 rfl).1; have a' := (n0' rfl).1
    rw [e] at a
    have hh2 : h = h' := by simp only [Fin.zero_eta] at a a'; linarith
    subst hh2
    refine Prod.ext (Circle.ext ?_) rfl
    have e' : ((9 - h) / 2 : ℝ) * I * (z : ℂ) = ((9 - h) / 2 : ℝ) * I * (z' : ℂ) := e
    refine mul_left_cancel₀ (mul_ne_zero ?_ I_ne_zero) e'
    exact ofReal_ne_zero.2 (by linarith [hh.2])
  · have a := (n1 rfl).1; have a' := (n1' rfl).1
    rw [e] at a
    have hh2 : h = h' := by simp only [Fin.mk_one] at a a'; linarith
    subst hh2
    refine Prod.ext (Circle.ext ?_) rfl
    have e' : -2 + ((3 + h) / 4 : ℝ) * conj (z : ℂ) = -2 + ((3 + h) / 4 : ℝ) * conj (z' : ℂ) := e
    have := mul_left_cancel₀ (ofReal_ne_zero.2 (by linarith [hh.1])) (add_left_cancel e')
    exact (starRingEnd ℂ).injective this
  · have a := (n2 rfl).1; have a' := (n2' rfl).1
    rw [e] at a
    have hh2 : h = h' := by linarith
    subst hh2
    refine Prod.ext (Circle.ext ?_) rfl
    have e' : 2 - ((3 + h) / 4 : ℝ) * conj (z : ℂ) = 2 - ((3 + h) / 4 : ℝ) * conj (z' : ℂ) := e
    have := mul_left_cancel₀ (ofReal_ne_zero.2 (by linarith [hh.1])) (sub_right_injective e')
    exact (starRingEnd ℂ).injective this

def dirCircle (v : ℂ) (hv : v ≠ 0) : Circle where
  val := v / (‖v‖ : ℂ)
  property := mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hv)]

theorem coe_dirCircle (v : ℂ) (hv : v ≠ 0) : (dirCircle v hv : ℂ) = v / (‖v‖ : ℂ) := rfl

theorem collarMap_zero_surj (x : ℂ) (h1 : 4 ≤ ‖x - 0‖) (h2 : ‖x - 0‖ ≤ 5) :
    ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap 0 p = x := by
  rw [sub_zero] at h1 h2
  have hx : x ≠ 0 := by
    rintro rfl; rw [norm_zero] at h1; linarith
  have hv : x / I ≠ 0 := div_ne_zero hx I_ne_zero
  refine ⟨(dirCircle (x / I) hv, 9 - 2 * ‖x‖), ⟨trivial, by linarith, by linarith⟩, ?_⟩
  show ((9 - (9 - 2 * ‖x‖)) / 2 : ℝ) * I * (dirCircle (x / I) hv : ℂ) = x
  have hn : (‖x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [coe_dirCircle, norm_div, norm_I, div_one,
    show ((9 - (9 - 2 * ‖x‖)) / 2 : ℝ) = ‖x‖ by ring]
  field_simp

theorem collarMap_one_surj (x : ℂ) (h1 : 1 / 2 ≤ ‖x - -2‖) (h2 : ‖x - -2‖ ≤ 1) :
    ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap 1 p = x := by
  have hx : x - -2 ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  have hv : conj (x - -2) ≠ 0 := (map_ne_zero _).2 hx
  refine ⟨(dirCircle _ hv, 4 * ‖x - -2‖ - 3), ⟨trivial, by linarith, by linarith⟩, ?_⟩
  show -2 + ((3 + (4 * ‖x - -2‖ - 3)) / 4 : ℝ) * conj (dirCircle _ hv : ℂ) = x
  have hn : (‖x - -2‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [coe_dirCircle, map_div₀, conj_conj, RCLike.norm_conj, conj_ofReal,
    show ((3 + (4 * ‖x - -2‖ - 3)) / 4 : ℝ) = ‖x - -2‖ by ring, mul_div_cancel₀ _ hn]
  ring

theorem collarMap_two_surj (x : ℂ) (h1 : 1 / 2 ≤ ‖x - 2‖) (h2 : ‖x - 2‖ ≤ 1) :
    ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap 2 p = x := by
  have hx : 2 - x ≠ 0 := by
    intro h; rw [norm_sub_rev, h, norm_zero] at h1; linarith
  have hv : conj (2 - x) ≠ 0 := (map_ne_zero _).2 hx
  have hr : ‖2 - x‖ = ‖x - 2‖ := norm_sub_rev _ _
  refine ⟨(dirCircle _ hv, 4 * ‖x - 2‖ - 3), ⟨trivial, by linarith, by linarith⟩, ?_⟩
  show 2 - ((3 + (4 * ‖x - 2‖ - 3)) / 4 : ℝ) * conj (dirCircle _ hv : ℂ) = x
  have hn : (‖2 - x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [coe_dirCircle, map_div₀, conj_conj, RCLike.norm_conj, conj_ofReal,
    show ((3 + (4 * ‖x - 2‖ - 3)) / 4 : ℝ) = ‖2 - x‖ by rw [hr]; ring, mul_div_cancel₀ _ hn]
  ring

theorem isClosed_pants : IsClosed _root_.DehnThurston.pants :=
  Metric.isClosed_closedBall.sdiff (Metric.isOpen_ball.union Metric.isOpen_ball)

theorem isCompact_pants : IsCompact _root_.DehnThurston.pants :=
  (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset isClosed_pants sdiff_subset

theorem pants_subset_collared : _root_.DehnThurston.pants ⊆ collared := by
  intro x hx
  rw [mem_pants_iff] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩

theorem interior_pants : interior _root_.DehnThurston.pants =
    {x | ‖x - 0‖ < 4 ∧ 1 < ‖x - -2‖ ∧ 1 < ‖x - 2‖} := by
  rw [_root_.DehnThurston.pants, sdiff_eq, compl_union, interior_inter, interior_inter,
    interior_closedBall _ (by norm_num), interior_compl, interior_compl,
    closure_ball _ (by norm_num), closure_ball _ (by norm_num)]
  ext x
  simp only [mem_inter_iff, Metric.mem_ball, mem_compl_iff, Metric.mem_closedBall, dist_eq_norm,
    not_le, mem_ofPred_eq]

theorem mem_frontier_pants (x : ℂ) : x ∈ frontier _root_.DehnThurston.pants ↔
    x ∈ _root_.DehnThurston.pants ∧ (‖x - 0‖ = 4 ∨ ‖x - -2‖ = 1 ∨ ‖x - 2‖ = 1) := by
  rw [isClosed_pants.frontier_eq, mem_sdiff, interior_pants]
  refine and_congr_right fun hx ↦ ?_
  rw [mem_pants_iff] at hx
  obtain ⟨a, b, c⟩ := hx
  show ¬ (‖x - 0‖ < 4 ∧ 1 < ‖x - -2‖ ∧ 1 < ‖x - 2‖) ↔ _
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h ⟨lt_of_le_of_ne a h'.1, lt_of_le_of_ne b (Ne.symm h'.2.1),
      lt_of_le_of_ne c (Ne.symm h'.2.2)⟩
  · rintro (e | e | e) ⟨p, q, r⟩ <;> linarith

theorem isEmbedding_toF {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {f : X → ℂ} (hf : ContinuousOn f s) (hinj : InjOn f s) (hm : MapsTo f s collared) :
    IsEmbedding (s.domRestrict fun x ↦ toF (f x)) := by
  have := isCompact_iff_compactSpace.mp hs
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact (continuousOn_toF hf hm).domRestrict
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (hinj ha hb (toF_injOn (hm ha) (hm hb) h))

theorem collarMap_ne (i j : Fin 3) (hij : i ≠ j) (p q : Circle × ℝ)
    (hp : p ∈ univ ×ˢ Icc (-1 : ℝ) 1) (hq : q ∈ univ ×ˢ Icc (-1 : ℝ) 1) :
    collarMap i p ≠ collarMap j q := by
  intro e
  obtain ⟨n0, n1, n2⟩ := collarMap_norms i p.1 p.2 hp.2
  obtain ⟨m0, m1, m2⟩ := collarMap_norms j q.1 q.2 hq.2
  simp only [Prod.mk.eta] at n0 n1 n2 m0 m1 m2
  rw [← e] at m0 m1 m2
  have := hp.2.1; have := hp.2.2; have := hq.2.1; have := hq.2.2
  have key := far (collarMap i p) (-2) 2
  obtain ⟨-, -, -, c4, -⟩ := norm_sub_numeral
  rw [c4] at key
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hij rfl
    | (obtain ⟨a, b, c⟩ := n0 rfl; obtain ⟨a', b', c'⟩ := m1 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n0 rfl; obtain ⟨a', b', c'⟩ := m2 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n1 rfl; obtain ⟨a', b', c'⟩ := m0 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n2 rfl; obtain ⟨a', b', c'⟩ := m0 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n1 rfl; obtain ⟨a', b', c'⟩ := m2 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n2 rfl; obtain ⟨a', b', c'⟩ := m1 rfl; linarith)

open Classical in
def marks : Finset Surf := Finset.univ.image fun i : Fin 3 ↦ toF (collarMap i (1, -1))

theorem neg_one_mem_Icc : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩

theorem one_mem_Icc : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩

theorem collared_cases (x : ℂ) (hx : x ∈ collared) :
    (∃ i : Fin 3, ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap i p = x) ∨
      x ∈ _root_.DehnThurston.pants := by
  obtain ⟨a, b, c⟩ := hx
  by_cases h0 : 4 ≤ ‖x - 0‖
  · exact Or.inl ⟨0, collarMap_zero_surj x h0 a⟩
  by_cases h1 : ‖x - -2‖ ≤ 1
  · exact Or.inl ⟨1, collarMap_one_surj x b h1⟩
  by_cases h2 : ‖x - 2‖ ≤ 1
  · exact Or.inl ⟨2, collarMap_two_surj x c h2⟩
  push Not at h0 h1 h2
  exact Or.inr ((mem_pants_iff x).2 ⟨h0.le, h1.le, h2.le⟩)

end

end DehnThurston.Sanity.CollaredPants

namespace DehnThurston.Sanity

open CollaredPants

theorem connectedSpace_surf : ConnectedSpace Surf := by
  refine isConnected_iff_connectedSpace.1 ?_
  simpa [collared] using Complex.isConnected_perforatedDisc (R := 5) (r := 1 / 2)
    (by norm_num) (by norm_num)

noncomputable def collaredPantsDecomposition_prepWitness :
    ParametrizedPantsDecomposition (𝓡∂ 2) Surf marks := {
  d := 3
  s := 0
  isConnectedSurface := ⟨by simp, inferInstance, connectedSpace_surf⟩
  annulus i p := toF (collarMap i p)
  isEmbedding_annulus i := isEmbedding_toF (isCompact_univ.prod isCompact_Icc)
    (continuous_collarMap i).continuousOn (injOn_collarMap i)
    fun p hp ↦ collarMap_mem i p.1 p.2 hp.2
  disjoint_annulus i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    exact collarMap_ne i j hij p q hp hq
      (toF_injOn (collarMap_mem i p.1 p.2 hp.2) (collarMap_mem j q.1 q.2 hq.2) e.symm)
  finite_pants := inferInstanceAs (Finite Unit)
  leg_injective q q' h := Prod.ext rfl (congrArg Prod.fst h)
  exists_leg_bottom i := ⟨fun ⟨_, _, h⟩ ↦ absurd (congrArg Prod.snd h) Bool.true_eq_false.mp,
    fun h ↦ absurd h (by have := i.isLt; omega)⟩
  exists_leg_top i := Or.inr ⟨(), i, rfl⟩
  inter_boundary i := by
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hb⟩
      have e := (collarMap_mem_boundary_iff i p.1 p.2 hp.2).1 hb
      exact ⟨p, ⟨trivial, Or.inl ⟨e, by have := i.isLt; omega⟩⟩, rfl⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      have hp' : p.2 = -1 := hp.elim (fun h ↦ h.1) fun h ↦ (h.2.false ()).elim
      refine ⟨⟨p, ⟨trivial, hp' ▸ neg_one_mem_Icc⟩, rfl⟩, ?_⟩
      exact (collarMap_mem_boundary_iff i p.1 p.2 (hp' ▸ neg_one_mem_Icc)).2 hp'
  boundary_subset x hx := by
    rw [mem_boundary_iff] at hx
    obtain ⟨a, b, c⟩ := x.2
    have h : ∃ i : Fin 3, ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap i p = x.1 := by
      rcases hx with e | e | e
      · exact ⟨0, collarMap_zero_surj x.1 (by linarith) a⟩
      · exact ⟨1, collarMap_one_surj x.1 b (by linarith)⟩
      · exact ⟨2, collarMap_two_surj x.1 c (by linarith)⟩
    obtain ⟨i, p, hp, e⟩ := h
    exact mem_iUnion.2 ⟨i, p, hp, by show toF _ = x; rw [e, toF_coe]⟩
  subset_boundary x hx := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact (collarMap_mem_boundary_iff i 1 (-1) neg_one_mem_Icc).2 rfl
  base_mem i h hh hB := by
    rcases hh with rfl | rfl
    · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    · obtain ⟨_, ⟨p, ⟨-, hp⟩, rfl⟩, hx⟩ := hB
      obtain ⟨j, -, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      have hp' : p.2 = 1 := hp
      have hb := (collarMap_mem_boundary_iff j 1 (-1) neg_one_mem_Icc).2 rfl
      rw [e] at hb
      have := (collarMap_mem_boundary_iff i p.1 p.2 (by rw [hp']; norm_num)).1 hb
      norm_num [hp'] at this
  Pants := Unit
  leg _ k := (k, true)
  chart _ z := toF z
  isEmbedding_chart _ := isEmbedding_toF isCompact_pants continuousOn_id (injOn_id _)
    pants_subset_collared
  chart_boundary _ k θ := congrArg toF (collarMap_pinned k θ)
  inter_annulus _ := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hU⟩
      obtain ⟨i, ⟨w, h⟩, hp, e⟩ := mem_iUnion.1 hU
      have e' : collarMap i (w, h) = x :=
        toF_injOn (collarMap_mem i w h hp.2) (pants_subset_collared hx) e
      have h1 : h = 1 := (collarMap_mem_pants_iff i w h hp.2).1 (e' ▸ hx)
      subst h1
      obtain ⟨n0, n1, n2⟩ := collarMap_norms i w 1 hp.2
      rw [e'] at n0 n1 n2
      refine ⟨x, (mem_frontier_pants x).2 ⟨hx, ?_⟩, rfl⟩
      fin_cases i
      · left; rw [(n0 rfl).1]; norm_num
      · right; left; rw [(n1 rfl).1]; norm_num
      · right; right; rw [(n2 rfl).1]; norm_num
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hP, hx'⟩ := (mem_frontier_pants x).1 hx
      obtain ⟨a, b, c⟩ := (mem_pants_iff x).1 hP
      refine ⟨⟨x, hP, rfl⟩, ?_⟩
      have h : ∃ i : Fin 3, ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap i p = x := by
        rcases hx' with e | e | e
        · exact ⟨0, collarMap_zero_surj x (by linarith) (by linarith)⟩
        · exact ⟨1, collarMap_one_surj x (by linarith) (by linarith)⟩
        · exact ⟨2, collarMap_two_surj x (by linarith) (by linarith)⟩
      obtain ⟨i, p, hp, e⟩ := h
      exact mem_iUnion.2 ⟨i, p, hp, by show toF _ = toF x; rw [e]⟩
  disjoint_chart p q h := (h (Subsingleton.elim p q)).elim
  cover := by
    refine eq_univ_of_forall fun y ↦ ?_
    rcases collared_cases y.1 y.2 with ⟨i, p, hp, e⟩ | hP
    · exact Or.inl (mem_iUnion.2 ⟨i, p, hp, by show toF _ = y; rw [e, toF_coe]⟩)
    · exact Or.inr (mem_iUnion.2 ⟨(), y.1, hP, toF_coe y⟩) }

theorem zero_mem_pants_and_two_notMem_pants : (0 : ℂ) ∈ pants ∧ (2 : ℂ) ∉ pants := by
  refine ⟨⟨by simp, ?_⟩, fun h ↦ h.2 (Or.inr (Metric.mem_ball_self one_pos))⟩
  rintro (h | h) <;> norm_num [Metric.mem_ball, dist_eq_norm] at h

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {B : Finset S}

theorem support_out_mk_nonempty (D : SimpleCurveSystem I S B) (hD : ∀ c, ¬ D.IsTrivial c)
    (hc : 0 < D.nA + D.nL) :
    (⋃ c, (Quot.out (ReducedMultiCurve.mk D hD)).1.path c '' dom c).Nonempty := by
  let f : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c} → Prop :=
    fun X ↦ (⋃ c, X.1.path c '' dom c).Nonempty
  have hf : ∀ X Y : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c},
      SimpleCurveSystem.IsotopicRel (B : Set S) (⋃ c, X.1.path c '' dom c)
        (⋃ c, Y.1.path c '' dom c) → f X = f Y := by
    rintro X Y ⟨h, -, -, -, hh⟩
    simp only [f, ← hh, image_nonempty]
  have hE : f ⟨D, hD⟩ := by
    obtain ⟨c⟩ : Nonempty (Fin D.nA ⊕ Fin D.nL) := by
      rcases Nat.eq_zero_or_pos D.nA with h | h
      · exact ⟨.inr ⟨0, by omega⟩⟩
      · exact ⟨.inl ⟨0, h⟩⟩
    refine ⟨D.path c 0, mem_iUnion.2 ⟨c, 0, ?_, rfl⟩⟩
    rcases c with i | i
    · show (0 : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨le_rfl, zero_le_one⟩
    · show (0 : ℝ) ∈ (univ : Set ℝ)
      exact mem_univ _
  exact (congrArg (Quot.lift f hf) (Quot.out_eq (ReducedMultiCurve.mk D hD))).mpr hE

theorem single_empty_mem_triangularSpan (P : ParametrizedPantsDecomposition I S B) (R : Type*)
    [Semiring R] [Nontrivial R] :
    Finsupp.single (ReducedMultiCurve.empty I S B) (1 : R) ∈ P.triangularSpan R ∧
      P.triangularSpan R ≠ ⊥ := by
  have hm : Finsupp.single (ReducedMultiCurve.empty I S B) (1 : R) ∈ P.triangularSpan R :=
    Finsupp.single_mem_supported R 1 (empty_mem_triangular P)
  refine ⟨hm, fun h ↦ ?_⟩
  rw [h, Submodule.mem_bot, Finsupp.single_eq_zero] at hm
  exact one_ne_zero hm

end Generic

theorem single_empty_mem_triangularSpan_collared :
    Finsupp.single (ReducedMultiCurve.empty (𝓡∂ 2) Surf marks) (1 : ℤ) ∈
        collaredPantsDecomposition_prepWitness.triangularSpan ℤ ∧
      collaredPantsDecomposition_prepWitness.triangularSpan ℤ ≠ ⊥ :=
  single_empty_mem_triangularSpan _ ℤ

end DehnThurston.Sanity

open Set Topology CurveDiagram Real
open scoped Manifold

namespace DehnThurston.PantsCurveExamples

open DehnThurston.Sanity.CollaredPants

noncomputable section

def pc : Fin 1 ⊕ Fin 1 → ℝ → ℂ
  | .inl _ => fun s ↦ ((-5 + 5 / 2 * s : ℝ) : ℂ)
  | .inr _ => fun t ↦ 2 + ((3 / 4 : ℝ) : ℂ) * (Circle.exp (2 * π * t) : ℂ)

theorem norm_arc (s c : ℝ) : ‖((-5 + 5 / 2 * s : ℝ) : ℂ) - c‖ = |-5 + 5 / 2 * s - c| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem norm_loop_sub_two (t : ℝ) :
    ‖2 + ((3 / 4 : ℝ) : ℂ) * (Circle.exp (2 * π * t) : ℂ) - 2‖ = 3 / 4 := by
  rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem loop_norms (t : ℝ) :
    ‖pc (.inr 0) t - 0‖ ≤ 11 / 4 ∧ 13 / 4 ≤ ‖pc (.inr 0) t - -2‖ ∧
      ‖pc (.inr 0) t - 2‖ = 3 / 4 := by
  have h2 : ‖pc (.inr 0) t - 2‖ = 3 / 4 := norm_loop_sub_two t
  have a := near (pc (.inr 0) t) 2 0
  have b := far (pc (.inr 0) t) 2 (-2)
  have c1 : ‖(2 : ℂ) - 0‖ = 2 := by norm_num
  have c2 : ‖(2 : ℂ) - -2‖ = 4 := by norm_num
  refine ⟨by linarith, by linarith, h2⟩

theorem arc_norms {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖pc (.inl 0) s - 0‖ = 5 - 5 / 2 * s ∧ ‖pc (.inl 0) s - -2‖ = 3 - 5 / 2 * s ∧
      ‖pc (.inl 0) s - 2‖ = 7 - 5 / 2 * s := by
  obtain ⟨h0, h1⟩ := hs
  simp only [pc]
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by simp,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, norm_arc, norm_arc, norm_arc]
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_of_nonpos (by linarith)] <;> ring

theorem pc_mem (c : Fin 1 ⊕ Fin 1) {s : ℝ} (hs : s ∈ dom c) : pc c s ∈ collared := by
  rcases c with i | i <;> obtain rfl := Subsingleton.elim i 0
  · obtain ⟨a, b, d⟩ := arc_norms hs
    have := hs.1; have := hs.2
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨a, b, d⟩ := loop_norms s
    exact ⟨by linarith, by linarith, by linarith⟩

theorem loop_injOn {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (h : pc (.inr 0) t = pc (.inr 0) t') : t = t' := by
  simp only [pc, add_right_inj] at h
  have h' : (Circle.exp (2 * π * t) : ℂ) = Circle.exp (2 * π * t') :=
    mul_left_cancel₀ (by norm_num) h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext h')
  have hm' : t - t' = m := by
    have h3 : 2 * π * (t - t' - m) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (by positivity)
    · linarith
  have h1 : (m : ℝ) < 1 := by linarith [ht.1, ht'.2, ht.2, ht'.1]
  have h2 : (-1 : ℝ) < m := by linarith [ht.1, ht'.2, ht.2, ht'.1]
  have : m = 0 := by
    have : m < 1 := by exact_mod_cast h1
    have : -1 < m := by exact_mod_cast h2
    omega
  subst this
  simp at hm'
  linarith

theorem arc_zero : pc (.inl 0) 0 = collarMap 0 (Circle.exp (π / 2), -1) := by
  simp only [pc, collarMap, Matrix.cons_val_zero, Circle.coe_exp]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem arc_one : pc (.inl 0) 1 = collarMap 1 (Circle.exp π, -1) := by
  rw [show collarMap 1 (Circle.exp π, -1) =
      -2 + ((3 + -1) / 4 : ℝ) * (starRingEnd ℂ) (Circle.exp π : ℂ) from rfl,
    Circle.coe_exp, Complex.exp_pi_mul_I, map_neg, map_one]
  show ((-5 + 5 / 2 * 1 : ℝ) : ℂ) = _
  rw [Complex.ext_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im]
  norm_num

theorem exp_pi_div_two_ne_one : Circle.exp (π / 2) ≠ 1 := by
  intro h
  have h2 := congrArg (fun z : Circle ↦ (z : ℂ).re) h
  simp only [Circle.coe_exp, Circle.coe_one, Complex.one_re] at h2
  push_cast at h2
  rw [Complex.exp_pi_div_two_mul_I, Complex.I_re] at h2
  norm_num at h2

theorem mem_component (k : Fin 3) (u : ℝ) :
    toF (collarMap k (Circle.exp u, -1)) ∈ connectedComponentIn ((𝓡∂ 2).boundary Surf)
      (toF (collarMap k (1, -1))) := by
  have hc : Continuous fun v : ℝ ↦ toF (collarMap k (Circle.exp v, -1)) := by
    rw [← continuousOn_univ]
    refine continuousOn_toF ((continuous_collarMap k).comp
      (Circle.exp.continuous.prodMk continuous_const)).continuousOn ?_
    intro v _
    exact collarMap_mem k _ _ neg_one_mem_Icc
  refine (isPreconnected_range hc).subset_connectedComponentIn
    ⟨0, by beta_reduce; rw [Circle.exp_zero]⟩ ?_
    ⟨u, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact (collarMap_mem_boundary_iff k _ _ neg_one_mem_Icc).2 rfl

theorem end_spec (k : Fin 3) (u : ℝ) (hu : Circle.exp u ≠ 1) :
    toF (collarMap k (Circle.exp u, -1)) ∈ (𝓡∂ 2).boundary Surf \ ↑marks ∧
      ∃ b ∈ marks, toF (collarMap k (Circle.exp u, -1)) ∈
        connectedComponentIn ((𝓡∂ 2).boundary Surf) b := by
  refine ⟨⟨(collarMap_mem_boundary_iff k _ _ neg_one_mem_Icc).2 rfl, fun hm ↦ ?_⟩,
    _, Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩, mem_component k u⟩
  obtain ⟨i, -, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hm)
  have e' := toF_injOn (collarMap_mem i _ _ neg_one_mem_Icc)
    (collarMap_mem k _ _ neg_one_mem_Icc) e
  have hm1 : ((1 : Circle), (-1 : ℝ)) ∈ univ ×ˢ Icc (-1 : ℝ) 1 := ⟨trivial, neg_one_mem_Icc⟩
  have hm2 : (Circle.exp u, (-1 : ℝ)) ∈ univ ×ˢ Icc (-1 : ℝ) 1 := ⟨trivial, neg_one_mem_Icc⟩
  by_cases hik : i = k
  · subst hik
    exact hu (congrArg Prod.fst (injOn_collarMap i hm1 hm2 e')).symm
  · exact collarMap_ne i k hik _ _ hm1 hm2 e'

theorem mem_dom_of_window {c : Fin 1 ⊕ Fin 1} {s : ℝ}
    (hs : s ∈ Sum.elim (fun _ ↦ Icc (0 : ℝ) 1) (fun _ ↦ Ico 0 1) c) : s ∈ dom c := by
  rcases c with i | i
  · exact hs
  · exact mem_univ s

theorem mem_dom_of_openDom {c : Fin 1 ⊕ Fin 1} {s : ℝ} (hs : s ∈ openDom c) : s ∈ dom c := by
  rcases c with i | i
  · exact Ioo_subset_Icc_self hs
  · exact mem_univ s

def arcAndLoop : SimpleCurveSystem (𝓡∂ 2) Surf marks where
  nA := 1
  nL := 1
  path c s := toF (pc c s)
  continuousOn c := by
    refine continuousOn_toF ?_ fun s hs ↦ pc_mem c hs
    rcases c with i | i
    · exact (by fun_prop : Continuous fun s : ℝ ↦ ((-5 + 5 / 2 * s : ℝ) : ℂ)).continuousOn
    · exact (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_id))))).continuousOn
  periodic j t := by
    show toF (2 + _ * _) = toF (2 + _ * _)
    rw [mul_add, mul_one, Circle.periodic_exp]
  injective := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ hs hs' h
    have e := toF_injOn (pc_mem c (mem_dom_of_window hs)) (pc_mem c' (mem_dom_of_window hs')) h
    rcases c with i | i <;> rcases c' with i' | i' <;>
      obtain rfl := Subsingleton.elim i 0 <;> obtain rfl := Subsingleton.elim i' 0
    · have h1 := (arc_norms hs).1
      have h2 := (arc_norms hs').1
      rw [e] at h1
      have : s = s' := by linarith
      rw [this]
    · have h1 := (arc_norms hs).2.2
      have h2 := (loop_norms s').2.2
      have := hs.2
      rw [e] at h1; linarith
    · have h1 := (arc_norms hs').2.2
      have h2 := (loop_norms s).2.2
      have := hs'.2
      rw [e] at h2; linarith
    · obtain rfl : s = s' := loop_injOn hs hs' e
      rfl
  notMem_boundary c s hs := by
    rw [mem_boundary_iff, toF_val (pc_mem c (mem_dom_of_openDom hs))]
    rcases c with i | i <;> obtain rfl := Subsingleton.elim i 0
    · obtain ⟨a, b, d⟩ := arc_norms (Ioo_subset_Icc_self hs)
      have := hs.1; have := hs.2
      rintro (e | e | e) <;> linarith
    · obtain ⟨a, b, d⟩ := loop_norms s
      rintro (e | e | e) <;> linarith
  end_mem i e he := by
    obtain rfl := Subsingleton.elim i 0
    rcases he with rfl | he
    · show toF (pc (.inl 0) 0) ∈ _ ∧ _
      rw [arc_zero]
      exact end_spec 0 _ exp_pi_div_two_ne_one
    · rw [mem_singleton_iff] at he
      subst he
      show toF (pc (.inl 0) 1) ∈ _ ∧ _
      rw [arc_one]
      exact end_spec 1 _ DehnThurston.Sanity.exp_pi_ne_one

theorem arcAndLoop_nA_nL : arcAndLoop.nA = 1 ∧ arcAndLoop.nL = 1 := ⟨rfl, rfl⟩

theorem exists_log_disc (f : Metric.closedBall (0 : ℂ) 1 → ℂ) (hf : Continuous f)
    (h0 : ∀ z, f z ≠ 2) : ∃ ψ : Metric.closedBall (0 : ℂ) 1 → ℂ, Continuous ψ ∧
      ∀ z, Complex.exp (ψ z) = f z - 2 := by
  have hmem : ∀ (t : unitInterval) (z : Metric.closedBall (0 : ℂ) 1),
      ((t : ℂ) * z) ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro t z
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg t.2.1]
    have := mem_closedBall_zero_iff.1 z.2
    nlinarith [t.2.2, norm_nonneg (z : ℂ), t.2.1]
  let H : C(unitInterval × Metric.closedBall (0 : ℂ) 1, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨f ⟨(p.1 : ℂ) * p.2, hmem p.1 p.2⟩ - 2, sub_ne_zero.2 (h0 _)⟩,
      ((hf.comp (Continuous.subtype_mk (by fun_prop) _)).sub continuous_const).subtype_mk _⟩
  have hz : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  let g : C(Metric.closedBall (0 : ℂ) 1, ℂ) :=
    ContinuousMap.const _ (Complex.log (f ⟨0, hz⟩ - 2))
  have H_0 : ∀ a, H (0, a) = (⟨Complex.exp (g a), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    intro a
    apply Subtype.ext
    have : (⟨((0 : unitInterval) : ℂ) * a, hmem 0 a⟩ : Metric.closedBall (0 : ℂ) 1) = ⟨0, hz⟩ :=
      Subtype.ext (by simp)
    simp only [H, g, ContinuousMap.coe_mk, ContinuousMap.const_apply, this]
    rw [Complex.exp_log (sub_ne_zero.2 (h0 _))]
  let L := Complex.isCoveringMap_exp.liftHomotopy H g H_0
  refine ⟨fun z ↦ L (1, z), by fun_prop, fun z ↦ ?_⟩
  have := congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H g H_0) (1, z))
  have h1 : (⟨((1 : unitInterval) : ℂ) * z, hmem 1 z⟩ : Metric.closedBall (0 : ℂ) 1) = z :=
    Subtype.ext (by simp)
  simp only [Function.comp_apply, H, ContinuousMap.coe_mk, h1] at this
  exact this

theorem loop_not_isTrivial : ¬ arcAndLoop.IsTrivial (.inr ⟨0, Nat.one_pos⟩) := by
  rintro ⟨e, he, hc⟩
  have hc' : e '' {z | ‖(z : ℂ)‖ = 1} = range (arcAndLoop.path (.inr ⟨0, Nat.one_pos⟩)) := hc
  obtain ⟨ψ, hψ, hexp⟩ := exists_log_disc (fun z ↦ (e z).1)
    (continuous_subtype_val.comp he.continuous) (fun z h ↦ by
      have := (e z).2.2.2
      rw [h] at this
      norm_num at this)
  let γ : ℝ → Surf := fun θ ↦ arcAndLoop.path (.inr ⟨0, Nat.one_pos⟩) (θ / (2 * π))
  have hγ : ∀ θ, γ θ ∈ range e := fun θ ↦ by
    have : γ θ ∈ e '' {z | ‖(z : ℂ)‖ = 1} := hc' ▸ ⟨_, rfl⟩
    obtain ⟨z, -, hz⟩ := this
    exact ⟨z, hz⟩
  have hγc : Continuous γ := by
    have := arcAndLoop.continuousOn (.inr ⟨0, Nat.one_pos⟩)
    exact (continuousOn_univ.1 this).comp (by fun_prop)
  have hγv : ∀ θ : ℝ, (γ θ).1 - 2 = (3 / 4 : ℂ) * Complex.exp (θ * Complex.I) := by
    intro θ
    show (toF (pc (.inr ⟨0, Nat.one_pos⟩) _)).1 - 2 = _
    rw [toF_val (pc_mem (.inr ⟨0, Nat.one_pos⟩) (mem_univ _))]
    simp only [pc, Circle.coe_exp, add_sub_cancel_left]
    have : 2 * π * (θ / (2 * π)) = θ := by field_simp
    rw [this]
    push_cast
    ring
  have key : ∀ θ, e (he.toHomeomorph.symm ⟨γ θ, hγ θ⟩) = γ θ := fun θ ↦ by
    have h := he.toHomeomorph.apply_symm_apply ⟨γ θ, hγ θ⟩
    rw [Subtype.ext_iff, IsEmbedding.toHomeomorph_apply_coe] at h
    exact h
  have hper : γ 0 = γ (2 * π) := by
    simp only [γ]
    rw [div_self (by positivity), zero_div]
    have := arcAndLoop.periodic ⟨0, Nat.one_pos⟩ 0
    rw [zero_add] at this
    exact this.symm
  refine Schoenflies.Log.circle (fun θ ↦ ψ (he.toHomeomorph.symm ⟨γ θ, hγ θ⟩))
    (hψ.comp (he.toHomeomorph.symm.continuous.comp (hγc.subtype_mk _))) (3 / 4)
    (by norm_num) (fun θ ↦ by rw [hexp, key, hγv]) ?_
  congr 3

theorem arc_boundary {y : Surf} (hy : y ∈ arcAndLoop.path (.inl ⟨0, Nat.one_pos⟩) '' Icc 0 1)
    (hb : y ∈ (𝓡∂ 2).boundary Surf) : ∃ s ∈ ({0, 1} : Set ℝ),
      y = arcAndLoop.path (.inl ⟨0, Nat.one_pos⟩) s ∧ ‖y.1 - 0‖ = 5 - 5 / 2 * s := by
  obtain ⟨s, hs, rfl⟩ := hy
  have hn : ‖(arcAndLoop.path (.inl ⟨0, Nat.one_pos⟩) s).1 - 0‖ = 5 - 5 / 2 * s := by
    show ‖(toF (pc (.inl 0) s)).1 - 0‖ = _
    rw [toF_val (pc_mem (.inl 0) hs)]
    exact (arc_norms hs).1
  refine ⟨s, ?_, rfl, hn⟩
  by_contra h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
  exact arcAndLoop.notMem_boundary (.inl ⟨0, Nat.one_pos⟩) s
    ⟨lt_of_le_of_ne hs.1 (Ne.symm h.1), lt_of_le_of_ne hs.2 h.2⟩ hb

theorem arc_not_isTrivial : ¬ arcAndLoop.IsTrivial (.inl ⟨0, Nat.one_pos⟩) := by
  rintro ⟨e, he, hup, hlow⟩
  let c : ℝ → Metric.closedBall (0 : ℂ) 1 := fun t ↦
    ⟨Complex.exp (t * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I]⟩
  have hcc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have c0 : (c 0 : ℂ) = 1 := by simp [c]
  have cpi : (c (-π) : ℂ) = -1 := by
    show Complex.exp (((-π : ℝ) : ℂ) * Complex.I) = -1
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hsub : c '' Icc (-π) 0 ⊆ {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨Complex.norm_exp_ofReal_mul_I t, ?_⟩
    show (Complex.exp (t * Complex.I)).im ≤ 0
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1
  have hup' : ∀ t, ((c t : ℂ) = 1 ∨ (c t : ℂ) = -1) →
      e (c t) ∈ arcAndLoop.path (.inl ⟨0, Nat.one_pos⟩) '' Icc 0 1 := by
    intro t ht
    rw [← hup]
    refine ⟨c t, ⟨?_, ?_⟩, rfl⟩ <;> rcases ht with h | h <;> simp [h]
  have hb : ∀ t ∈ Icc (-π) 0, e (c t) ∈ (𝓡∂ 2).boundary Surf := fun t ht ↦
    hlow ⟨c t, hsub ⟨t, ht, rfl⟩, rfl⟩
  obtain ⟨s₁, hs₁, e₁, n₁⟩ := arc_boundary (hup' 0 (Or.inl c0))
    (hb 0 ⟨by linarith [pi_pos], le_rfl⟩)
  obtain ⟨s₂, hs₂, e₂, n₂⟩ := arc_boundary (hup' (-π) (Or.inr cpi))
    (hb (-π) ⟨le_rfl, by linarith [pi_pos]⟩)
  have hne : s₁ ≠ s₂ := by
    rintro rfl
    have h := he.injective (e₁.trans e₂.symm)
    have h2 := congrArg Subtype.val h
    rw [c0, cpi] at h2
    norm_num at h2
  let N : Metric.closedBall (0 : ℂ) 1 → ℝ := fun z ↦ ‖(e z).1 - 0‖
  have hN : Continuous N := by fun_prop
  have hpc : IsPreconnected (N '' (c '' Icc (-π) 0)) :=
    (isPreconnected_Icc.image _ hcc.continuousOn).image _ hN.continuousOn
  have h4 : (4 : ℝ) ∈ N '' (c '' Icc (-π) 0) := by
    have m₁ : N (c 0) ∈ N '' (c '' Icc (-π) 0) :=
      ⟨c 0, ⟨0, ⟨by linarith [pi_pos], le_rfl⟩, rfl⟩, rfl⟩
    have m₂ : N (c (-π)) ∈ N '' (c '' Icc (-π) 0) :=
      ⟨c (-π), ⟨-π, ⟨le_rfl, by linarith [pi_pos]⟩, rfl⟩, rfl⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hpc.Icc_subset m₂ m₁ ⟨by simp only [N]; linarith, by simp only [N]; linarith⟩
    · exact hpc.Icc_subset m₁ m₂ ⟨by simp only [N]; linarith, by simp only [N]; linarith⟩
    · exact absurd rfl hne
  obtain ⟨_, ⟨t, ht, rfl⟩, hN4⟩ := h4
  have hbt := (mem_boundary_iff _).1 (hb t ht)
  have a := near (e (c t)).1 (-2) 0
  have b := near (e (c t)).1 2 0
  have c1 : ‖(-2 : ℂ) - 0‖ = 2 := by norm_num
  have c2 : ‖(2 : ℂ) - 0‖ = 2 := by norm_num
  simp only [N] at hN4
  rcases hbt with h | h | h <;> linarith

theorem arcAndLoop_reduced : ∀ c, ¬ arcAndLoop.IsTrivial c := by
  rintro (i | i)
  · have hi : i = ⟨0, Nat.one_pos⟩ :=
      Fin.ext (by have := i.isLt; change (i : ℕ) < 1 at this; show (i : ℕ) = 0; omega)
    subst hi
    exact arc_not_isTrivial
  · have hi : i = ⟨0, Nat.one_pos⟩ :=
      Fin.ext (by have := i.isLt; change (i : ℕ) < 1 at this; show (i : ℕ) = 0; omega)
    subst hi
    exact loop_not_isTrivial

theorem mk_arcAndLoop_ne_empty :
    ReducedMultiCurve.mk arcAndLoop arcAndLoop_reduced ≠
      ReducedMultiCurve.empty (𝓡∂ 2) Surf marks := by
  intro h
  have h1 := DehnThurston.Sanity.support_out_mk_nonempty arcAndLoop arcAndLoop_reduced
    (by decide)
  rw [h, DehnThurston.Sanity.support_out_empty] at h1
  exact not_nonempty_empty h1

end

end DehnThurston.PantsCurveExamples

namespace DehnThurston.Sanity

section Isotopy

variable {S : Type*} [TopologicalSpace S]

/-- Isotopies concatenate: first `X` to `Y` at double speed, then `Y` to `Z`. -/
theorem isotopicRel_trans {K X Y Z : Set S} (h₁ : SimpleCurveSystem.IsotopicRel K X Y)
    (h₂ : SimpleCurveSystem.IsotopicRel K Y Z) : SimpleCurveSystem.IsotopicRel K X Z := by
  obtain ⟨h, hc, h0, hK, hX⟩ := h₁
  obtain ⟨g, gc, g0, gK, gY⟩ := h₂
  have p1 : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
  have p0 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
  have hp : Continuous fun p : unitInterval × S ↦
      (projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ)), p.2) :=
    (continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd
  have hq : Continuous fun p : unitInterval × S ↦
      (projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) - 1), h 1 p.2) :=
    (continuous_projIcc.comp (by fun_prop)).prodMk ((h 1).continuous.comp continuous_snd)
  let k : unitInterval → S ≃ₜ S := fun t ↦
    if (t : ℝ) ≤ 1 / 2 then h (projIcc 0 1 zero_le_one (2 * (t : ℝ)))
    else (h 1).trans (g (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)))
  have k_le : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      k t = h (projIcc 0 1 zero_le_one (2 * (t : ℝ))) := fun t ht ↦ if_pos ht
  have k_gt : ∀ t : unitInterval, ¬ (t : ℝ) ≤ 1 / 2 →
      k t = (h 1).trans (g (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))) := fun t ht ↦ if_neg ht
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · have key : Continuous fun p : unitInterval × S ↦ if (p.1 : ℝ) ≤ 1 / 2
        then h (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ))) p.2
        else g (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1)) (h 1 p.2) := by
      refine Continuous.if_le (hc.comp hp) (gc.comp hq) (by fun_prop) continuous_const ?_
      intro p hp2
      have e1 : 2 * (p.1 : ℝ) = 1 := by rw [hp2]; norm_num
      have e0 : 2 * (p.1 : ℝ) - 1 = 0 := by rw [hp2]; norm_num
      show h (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ))) p.2 =
        g (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1)) (h 1 p.2)
      rw [e0, e1, p1, p0, g0]
      rfl
    refine key.congr fun p ↦ ?_
    by_cases hp2 : (p.1 : ℝ) ≤ 1 / 2
    · rw [if_pos hp2, k_le _ hp2]
    · rw [if_neg hp2, k_gt _ hp2]
      rfl
  · have hz : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by
      show (0 : ℝ) ≤ 1 / 2
      norm_num
    have e0 : 2 * ((0 : unitInterval) : ℝ) = 0 := mul_zero _
    rw [k_le _ hz, e0, p0, h0]
  · intro t x hx
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [k_le _ ht]
      exact hK _ x hx
    · rw [k_gt _ ht]
      show g _ (h 1 x) = x
      rw [hK 1 x hx, gK _ x hx]
  · have hlt : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by
      show ¬ ((1 : ℝ) ≤ 1 / 2)
      norm_num
    have e1 : 2 * ((1 : unitInterval) : ℝ) - 1 = 1 := by
      show 2 * (1 : ℝ) - 1 = 1
      norm_num
    rw [k_gt _ hlt, e1, p1, ← gY, ← hX, image_image]
    rfl

/-- On a compact Hausdorff space the reversed family `h_t⁻¹` is again an isotopy. -/
theorem isotopicRel_symm [CompactSpace S] [T2Space S] {K X Y : Set S}
    (h₁ : SimpleCurveSystem.IsotopicRel K X Y) : SimpleCurveSystem.IsotopicRel K Y X := by
  obtain ⟨h, hc, h0, hK, hX⟩ := h₁
  let Φ : unitInterval × S ≃ unitInterval × S :=
    { toFun := fun p ↦ (p.1, h p.1 p.2)
      invFun := fun p ↦ (p.1, (h p.1).symm p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  have hΦ : Continuous Φ := continuous_fst.prodMk hc
  refine ⟨fun t ↦ (h t).symm, ?_, ?_, ?_, ?_⟩
  · exact continuous_snd.comp (hΦ.homeoOfEquivCompactToT2).symm.continuous
  · show (h 0).symm = Homeomorph.refl S
    rw [h0]; rfl
  · intro t x hx
    show (h t).symm x = x
    rw [Homeomorph.symm_apply_eq, hK t x hx]
  · rw [← hX, ← image_comp]
    simp

/-- An isotopy rel `K` does not move the part of a set lying in `K`. -/
theorem inter_eq_of_isotopicRel {K X Y : Set S} (h₁ : SimpleCurveSystem.IsotopicRel K X Y) :
    X ∩ K = Y ∩ K := by
  obtain ⟨h, -, -, hK, rfl⟩ := h₁
  ext x
  constructor
  · rintro ⟨hx, hxK⟩
    exact ⟨⟨x, hx, hK 1 x hxK⟩, hxK⟩
  · rintro ⟨⟨y, hy, hyx⟩, hxK⟩
    have : y = x := (h 1).injective (hyx.trans (hK 1 x hxK).symm)
    exact ⟨this ▸ hy, hxK⟩

end Isotopy

/-- A genuine isotopy: scaling by `1 + t` fixes `0` and carries the point `1` to `2`. -/
theorem isotopicRel_scale : SimpleCurveSystem.IsotopicRel ({0} : Set ℝ) {1} {2} := by
  have hne : ∀ t : unitInterval, (1 + (t : ℝ)) ≠ 0 := fun t ↦ by
    have := t.2.1; positivity
  refine ⟨fun t ↦ Homeomorph.mulRight₀ (1 + (t : ℝ)) (hne t), ?_, ?_, ?_, ?_⟩
  · show Continuous fun p : unitInterval × ℝ ↦ p.2 * (1 + (p.1 : ℝ))
    fun_prop
  · ext x
    simp
  · intro t x hx
    rw [mem_singleton_iff.1 hx]
    simp
  · rw [image_singleton]
    show ({1 * (1 + ((1 : unitInterval) : ℝ))} : Set ℝ) = {2}
    rw [one_mul]
    show ({1 + (1 : ℝ)} : Set ℝ) = {2}
    norm_num

/-- A point of `K` cannot be moved. -/
theorem not_isotopicRel_of_mem : ¬ SimpleCurveSystem.IsotopicRel ({1} : Set ℝ) {1} {2} := by
  intro h
  have h2 := inter_eq_of_isotopicRel h
  have h3 : (1 : ℝ) ∈ ({1} ∩ {1} : Set ℝ) := ⟨rfl, rfl⟩
  rw [h2] at h3
  have := h3.1
  norm_num at this

/-- The two ends of `[0, 1]` are exchanged by a homeomorphism, but by no isotopy. -/
theorem not_isotopicRel_endpoints :
    (∃ φ : unitInterval ≃ₜ unitInterval, φ '' {0} = {1}) ∧
      ¬ SimpleCurveSystem.IsotopicRel (∅ : Set unitInterval) {0} {1} := by
  refine ⟨⟨Homeomorph.mk ⟨unitInterval.symm, unitInterval.symm, unitInterval.symm_symm,
    unitInterval.symm_symm⟩ unitInterval.continuous_symm unitInterval.continuous_symm, by simp⟩, ?_⟩
  rintro ⟨h, hc, h0, -, h1⟩
  -- every homeomorphism of `[0, 1]` sends `0` to an end
  have hend : ∀ φ : unitInterval ≃ₜ unitInterval, (φ 0 : ℝ) = 0 ∨ (φ 0 : ℝ) = 1 := by
    intro φ
    let f : ℝ → ℝ := fun x ↦ (φ (projIcc 0 1 zero_le_one x) : ℝ)
    have hf : ContinuousOn f (Icc 0 1) :=
      (continuous_subtype_val.comp (φ.continuous.comp continuous_projIcc)).continuousOn
    have hi : InjOn f (Icc 0 1) := by
      intro x hx y hy hxy
      have := φ.injective (Subtype.ext hxy)
      rw [projIcc_of_mem _ hx, projIcc_of_mem _ hy] at this
      exact congrArg Subtype.val this
    have hval : ∀ x : unitInterval, f x = φ x := fun x ↦ by
      simp only [f, projIcc_of_mem _ x.2]
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rcases hf.strictMonoOn_of_injOn_Icc' zero_le_one hi with hm | hm
    · left
      obtain ⟨x, hx⟩ := φ.surjective 0
      have h2 : f 0 ≤ f x := hm.monotoneOn m0 x.2 x.2.1
      have h3 : f 0 = φ 0 := hval 0
      rw [hval x, hx] at h2
      exact le_antisymm (h3 ▸ h2) (φ 0).2.1
    · right
      obtain ⟨x, hx⟩ := φ.surjective 1
      have h2 : f x ≤ f 0 := hm.antitoneOn m0 x.2 x.2.1
      have h3 : f 0 = φ 0 := hval 0
      rw [hval x, hx] at h2
      exact le_antisymm (φ 0).2.2 (h3 ▸ h2)
  have hcont : Continuous fun t : unitInterval ↦ ((h t 0 : unitInterval) : ℝ) :=
    continuous_subtype_val.comp (hc.comp (continuous_id.prodMk continuous_const))
  have hz : ((h 0 0 : unitInterval) : ℝ) = 0 := by rw [h0]; rfl
  have ho : ((h 1 0 : unitInterval) : ℝ) = 1 := by
    have : h 1 0 ∈ ({1} : Set unitInterval) := h1 ▸ mem_image_of_mem _ rfl
    rw [mem_singleton_iff.1 this]; rfl
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hcont
    (show (1 / 2 : ℝ) ∈ Icc _ _ by rw [hz, ho]; constructor <;> norm_num)
  have ht' : ((h t 0 : unitInterval) : ℝ) = 1 / 2 := ht
  rcases hend (h t) with h' | h' <;> rw [h'] at ht' <;> norm_num at ht'

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {B : Finset S}

/-- The empty system has no points. -/
theorem support_empty : (⋃ c, (SimpleCurveSystem.empty I S B).path c '' dom c) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hx ↦ by
    obtain ⟨c, -⟩ := mem_iUnion.1 hx
    exact c.elim Fin.elim0 Fin.elim0

/-- A system is without components exactly when it has no points. -/
theorem support_eq_empty_iff (D : SimpleCurveSystem I S B) :
    (⋃ c, D.path c '' dom c) = ∅ ↔ D.nA = 0 ∧ D.nL = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨c⟩ : Nonempty (Fin D.nA ⊕ Fin D.nL) := by
      rcases Nat.eq_zero_or_pos D.nA with h0 | h0
      · exact ⟨.inr ⟨0, by omega⟩⟩
      · exact ⟨.inl ⟨0, h0⟩⟩
    have hm : D.path c 0 ∈ ⋃ c, D.path c '' dom c := by
      refine mem_iUnion.2 ⟨c, 0, ?_, rfl⟩
      rcases c with i | i
      · show (0 : ℝ) ∈ Icc (0 : ℝ) 1
        exact ⟨le_rfl, zero_le_one⟩
      · show (0 : ℝ) ∈ (univ : Set ℝ)
        exact mem_univ _
    rw [h] at hm
    exact hm
  · rintro ⟨hA, hL⟩
    refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    obtain ⟨c, -⟩ := mem_iUnion.1 hx
    rcases c with i | i
    · exact (Fin.cast hA i).elim0
    · exact (Fin.cast hL i).elim0

/-- The empty reduced multi-curve is the class of the empty system. -/
theorem mk_empty (h : ∀ c, ¬ (SimpleCurveSystem.empty I S B).IsTrivial c) :
    ReducedMultiCurve.mk (SimpleCurveSystem.empty I S B) h = ReducedMultiCurve.empty I S B :=
  rfl

/-- Every reduced multi-curve is the class of a system without trivial components. -/
theorem exists_mk_eq (C : ReducedMultiCurve I S B) :
    ∃ (D : SimpleCurveSystem I S B) (hD : ∀ c, ¬ D.IsTrivial c), ReducedMultiCurve.mk D hD = C :=
  ⟨(Quot.out C).1, (Quot.out C).2, Quot.out_eq C⟩

/-- Systems isotopic rel `B` give the same reduced multi-curve. -/
theorem mk_eq_mk_of_isotopicRel {D₁ D₂ : SimpleCurveSystem I S B} (h₁ : ∀ c, ¬ D₁.IsTrivial c)
    (h₂ : ∀ c, ¬ D₂.IsTrivial c)
    (h : SimpleCurveSystem.IsotopicRel (B : Set S) (⋃ c, D₁.path c '' dom c)
      (⋃ c, D₂.path c '' dom c)) :
    ReducedMultiCurve.mk D₁ h₁ = ReducedMultiCurve.mk D₂ h₂ :=
  Quot.sound h

/-- The marked points on a reduced multi-curve do not depend on the representative: the
isotopies are rel `B`. -/
theorem inter_marks_eq_of_mk_eq {D₁ D₂ : SimpleCurveSystem I S B} (h₁ : ∀ c, ¬ D₁.IsTrivial c)
    (h₂ : ∀ c, ¬ D₂.IsTrivial c)
    (h : ReducedMultiCurve.mk D₁ h₁ = ReducedMultiCurve.mk D₂ h₂) :
    (⋃ c, D₁.path c '' dom c) ∩ B = (⋃ c, D₂.path c '' dom c) ∩ B := by
  let f : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c} → Set S :=
    fun X ↦ (⋃ c, X.1.path c '' dom c) ∩ B
  have hf : ∀ X Y : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c},
      SimpleCurveSystem.IsotopicRel (B : Set S) (⋃ c, X.1.path c '' dom c)
        (⋃ c, Y.1.path c '' dom c) → f X = f Y :=
    fun X Y hXY ↦ inter_eq_of_isotopicRel hXY
  exact congrArg (Quot.lift f hf) h

/-- On a compact Hausdorff surface, two systems give the same reduced multi-curve exactly when
they are isotopic rel `B`. -/
theorem mk_eq_mk_iff [CompactSpace S] [T2Space S] {D₁ D₂ : SimpleCurveSystem I S B}
    (h₁ : ∀ c, ¬ D₁.IsTrivial c) (h₂ : ∀ c, ¬ D₂.IsTrivial c) :
    ReducedMultiCurve.mk D₁ h₁ = ReducedMultiCurve.mk D₂ h₂ ↔
      SimpleCurveSystem.IsotopicRel (B : Set S) (⋃ c, D₁.path c '' dom c)
        (⋃ c, D₂.path c '' dom c) := by
  refine ⟨fun h ↦ ?_, mk_eq_mk_of_isotopicRel h₁ h₂⟩
  have h' := Quot.eqvGen_exact h
  suffices key : ∀ X Y : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c},
      Relation.EqvGen (fun X Y : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c} ↦
        SimpleCurveSystem.IsotopicRel (B : Set S) (⋃ c, X.1.path c '' dom c)
          (⋃ c, Y.1.path c '' dom c)) X Y →
      SimpleCurveSystem.IsotopicRel (B : Set S) (⋃ c, X.1.path c '' dom c)
        (⋃ c, Y.1.path c '' dom c) from key _ _ h'
  intro X Y hXY
  induction hXY with
  | rel _ _ h => exact h
  | refl _ => exact isotopicRel_refl _ _
  | symm _ _ _ ih => exact isotopicRel_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact isotopicRel_trans ih₁ ih₂

/-- The empty reduced multi-curve is the one whose representative has no points. -/
theorem eq_empty_iff (C : ReducedMultiCurve I S B) :
    C = ReducedMultiCurve.empty I S B ↔ (⋃ c, (Quot.out C).1.path c '' dom c) = ∅ := by
  constructor
  · rintro rfl
    exact support_out_empty
  · intro h
    rw [← Quot.out_eq C]
    refine Quot.sound ?_
    rw [h, support_empty]
    exact isotopicRel_refl _ _

end Generic

section Annulus

theorem capHeight_mem {u v : ℝ} (hv : |v| ≤ √(1 - u ^ 2)) (hu : √(1 - u ^ 2) ≤ 1) :
    -1 + (v + √(1 - u ^ 2)) / 2 ∈ Icc (-1 : ℝ) 1 := by
  have := abs_le.1 hv
  constructor <;> linarith [this.1, this.2]

theorem sqrt_one_sub_sq_le_one (u : ℝ) : √(1 - u ^ 2) ≤ 1 :=
  Real.sqrt_le_one.2 (by nlinarith [sq_nonneg u])

/-- A cap over the bottom circle: from angle `π - 1` up to height `0` and back down at `π + 1`. -/
noncomputable def capPath (s : ℝ) : Circle × Icc (-1 : ℝ) 1 :=
  (Circle.exp (π + (2 * s - 1)),
    projIcc (-1) 1 (by norm_num) (-1 + √(1 - (2 * s - 1) ^ 2)))

theorem continuous_capPath : Continuous capPath :=
  (Circle.exp.continuous.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop))

theorem capPath_snd (s : ℝ) : ((capPath s).2 : ℝ) = -1 + √(1 - (2 * s - 1) ^ 2) := by
  have h1 := sqrt_one_sub_sq_le_one (2 * s - 1)
  have h0 := Real.sqrt_nonneg (1 - (2 * s - 1) ^ 2)
  show ((projIcc (-1 : ℝ) 1 (by norm_num) (-1 + √(1 - (2 * s - 1) ^ 2)) : Icc (-1 : ℝ) 1) : ℝ) = _
  rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]

theorem exp_pi_add_injOn {u v : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1)
    (h : Circle.exp (π + u) = Circle.exp (π + v)) : u = v := by
  have h3 := Real.pi_gt_three
  have hm : ∀ x ∈ Icc (-1 : ℝ) 1, π + x ∈ Ico 0 (2 * π) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith) (hm u hu) (hm v hv) h
  linarith

theorem exp_pi_add_ne_one {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : Circle.exp (π + u) ≠ 1 := by
  have h3 := Real.pi_gt_three
  intro h
  rw [← Circle.exp_zero] at h
  have := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨le_rfl, by linarith⟩ h
  linarith [hu.1]

theorem capEnd_spec {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    (Circle.exp (π + u), (⊥ : Icc (-1 : ℝ) 1)) ∈
        ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (-1 : ℝ) 1) \ ↑starMarks ∧
      ∃ b ∈ starMarks, (Circle.exp (π + u), (⊥ : Icc (-1 : ℝ) 1)) ∈ connectedComponentIn
        (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (-1 : ℝ) 1)) b := by
  refine ⟨⟨?_, fun h ↦ ?_⟩, (1, ⊥), ?_, mem_connectedComponentIn_boundary _ (Or.inl rfl)⟩
  · rw [boundary_annulus]
    exact ⟨mem_univ _, mem_insert _ _⟩
  · simp only [starMarks, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact exp_pi_add_ne_one hu h
  · simp only [starMarks, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
    exact Or.inl trivial

/-- The boundary-parallel arc of the marked annulus: one arc, both ends on the bottom circle. -/
noncomputable def capArc :
    SimpleCurveSystem ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (-1 : ℝ) 1) starMarks where
  nA := 1
  nL := 0
  path _ := capPath
  continuousOn _ := continuous_capPath.continuousOn
  periodic j := j.elim0
  injective := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ hs hs' h
    rcases c with i | i
    swap
    · exact i.elim0
    rcases c' with j | j
    swap
    · exact j.elim0
    obtain rfl := Subsingleton.elim i j
    simp only [Sum.elim_inl] at hs hs'
    have h2 := exp_pi_add_injOn (u := 2 * s - 1) (v := 2 * s' - 1)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      (congrArg Prod.fst h)
    have hss : s = s' := by linarith
    subst hss
    rfl
  notMem_boundary := by
    rintro (i | i) s hs
    swap
    · exact i.elim0
    simp only [openDom, Sum.elim_inl, mem_Ioo] at hs
    rw [boundary_annulus]
    rintro ⟨-, h⟩
    have hpos : 0 < √(1 - (2 * s - 1) ^ 2) := Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])
    have h1 := sqrt_one_sub_sq_le_one (2 * s - 1)
    have hv := capPath_snd s
    rcases h with h | h
    · rw [h, Set.Icc.coe_bot] at hv
      linarith
    · rw [mem_singleton_iff.1 h, Set.Icc.coe_top] at hv
      linarith
  end_mem i e he := by
    have key : ∀ s : ℝ, (2 * s - 1) ^ 2 = 1 → s ∈ Icc (0 : ℝ) 1 →
        capPath s = (Circle.exp (π + (2 * s - 1)), ⊥) := by
      intro s hs hs'
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [capPath_snd, hs, sub_self, Real.sqrt_zero, add_zero, Set.Icc.coe_bot]
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · rw [key 0 (by norm_num) ⟨le_rfl, zero_le_one⟩]
      exact capEnd_spec ⟨by norm_num, by norm_num⟩
    · rw [key 1 (by norm_num) ⟨zero_le_one, le_rfl⟩]
      exact capEnd_spec ⟨by norm_num, by norm_num⟩

theorem capArc_nA_nL : capArc.nA = 1 ∧ capArc.nL = 0 := ⟨rfl, rfl⟩

/-- The half-disc under the cap: the closed unit disc, squeezed onto the region between the bottom
circle and the cap. -/
noncomputable def capDisc (z : Metric.closedBall (0 : ℂ) 1) : Circle × Icc (-1 : ℝ) 1 :=
  (Circle.exp (π + (z : ℂ).re),
    projIcc (-1) 1 (by norm_num) (-1 + ((z : ℂ).im + √(1 - (z : ℂ).re ^ 2)) / 2))

theorem closedBall_re_im (z : Metric.closedBall (0 : ℂ) 1) :
    (z : ℂ).re ∈ Icc (-1 : ℝ) 1 ∧ |(z : ℂ).im| ≤ √(1 - (z : ℂ).re ^ 2) := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have h2 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
    have := Complex.sq_norm (z : ℂ)
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg (z : ℂ)]
  refine ⟨⟨by nlinarith [sq_nonneg (z : ℂ).im], by nlinarith [sq_nonneg (z : ℂ).im]⟩, ?_⟩
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

theorem capDisc_snd (z : Metric.closedBall (0 : ℂ) 1) :
    ((capDisc z).2 : ℝ) = -1 + ((z : ℂ).im + √(1 - (z : ℂ).re ^ 2)) / 2 := by
  show ((projIcc (-1 : ℝ) 1 (by norm_num) _ : Icc (-1 : ℝ) 1) : ℝ) = _
  rw [projIcc_of_mem _ (capHeight_mem (closedBall_re_im z).2 (sqrt_one_sub_sq_le_one _))]

theorem isEmbedding_capDisc : IsEmbedding capDisc := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hc : Continuous capDisc :=
    (Circle.exp.continuous.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop))
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro z w h
  have hre : (z : ℂ).re = (w : ℂ).re :=
    exp_pi_add_injOn (closedBall_re_im z).1 (closedBall_re_im w).1 (congrArg Prod.fst h)
  have him : (z : ℂ).im = (w : ℂ).im := by
    have h2 := congrArg (fun p : Circle × Icc (-1 : ℝ) 1 ↦ (p.2 : ℝ)) h
    simp only [capDisc_snd, hre] at h2
    linarith
  exact Subtype.ext (Complex.ext hre him)

theorem sqrt_of_unit {z : ℂ} (hz : ‖z‖ = 1) : √(1 - z.re ^ 2) = |z.im| := by
  have := Complex.sq_norm z
  rw [Complex.normSq_apply, hz] at this
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  nlinarith

/-- The cap is boundary parallel: it cobounds the half-disc `capDisc` with the bottom circle. -/
theorem capArc_isTrivial : capArc.IsTrivial (.inl ⟨0, Nat.one_pos⟩) := by
  refine ⟨capDisc, isEmbedding_capDisc, ?_, ?_⟩
  · show capDisc '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} = capPath '' Icc 0 1
    ext x
    constructor
    · rintro ⟨z, ⟨hz, him⟩, rfl⟩
      have hre := (closedBall_re_im z).1
      refine ⟨((z : ℂ).re + 1) / 2, ⟨by linarith [hre.1], by linarith [hre.2]⟩, ?_⟩
      have e : 2 * (((z : ℂ).re + 1) / 2) - 1 = (z : ℂ).re := by ring
      refine Prod.ext ?_ (Subtype.ext ?_)
      · show Circle.exp (π + (2 * (((z : ℂ).re + 1) / 2) - 1)) = Circle.exp (π + (z : ℂ).re)
        rw [e]
      · rw [capPath_snd, capDisc_snd, e, sqrt_of_unit hz, abs_of_nonneg him]
        ring
    · rintro ⟨s, hs, rfl⟩
      have hu : (2 * s - 1) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have h0 : 0 ≤ √(1 - (2 * s - 1) ^ 2) := Real.sqrt_nonneg _
      have hn : ‖(⟨2 * s - 1, √(1 - (2 * s - 1) ^ 2)⟩ : ℂ)‖ = 1 := by
        have := Complex.sq_norm (⟨2 * s - 1, √(1 - (2 * s - 1) ^ 2)⟩ : ℂ)
        rw [Complex.normSq_apply] at this
        simp only at this
        rw [← sq, ← sq, Real.sq_sqrt (by linarith)] at this
        have h1 : ‖(⟨2 * s - 1, √(1 - (2 * s - 1) ^ 2)⟩ : ℂ)‖ ^ 2 = 1 := by rw [this]; ring
        nlinarith [norm_nonneg (⟨2 * s - 1, √(1 - (2 * s - 1) ^ 2)⟩ : ℂ)]
      refine ⟨⟨⟨2 * s - 1, √(1 - (2 * s - 1) ^ 2)⟩, mem_closedBall_zero_iff.2 hn.le⟩,
        ⟨hn, h0⟩, Prod.ext rfl (Subtype.ext ?_)⟩
      rw [capPath_snd, capDisc_snd]
      ring
  · rintro _ ⟨z, ⟨hz, him⟩, rfl⟩
    rw [boundary_annulus]
    refine ⟨mem_univ _, Or.inl (Subtype.ext ?_)⟩
    rw [capDisc_snd, sqrt_of_unit hz, abs_of_nonpos him, Set.Icc.coe_bot]
    ring

/-- Some arc of the marked annulus is boundary parallel. -/
theorem exists_isTrivial_arc :
    ∃ D : SimpleCurveSystem ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (-1 : ℝ) 1) starMarks,
      ∃ i, D.IsTrivial (.inl i) :=
  ⟨capArc, _, capArc_isTrivial⟩

/-- So the cap is not a reduced multi-curve. -/
theorem capArc_not_reduced : ¬ ∀ c, ¬ capArc.IsTrivial c := fun h ↦ h _ capArc_isTrivial

/-- Marked points under the cap do not matter: as in the source, the segment of the boundary onto
which an arc is moved may contain points of `B`. -/
theorem exists_isTrivial_arc_of_marks {B : Finset (Circle × Icc (-1 : ℝ) 1)} (hB : starMarks ⊆ B)
    (h : ∀ s ∈ ({0, 1} : Set ℝ), capPath s ∉ B) :
    ∃ (D : SimpleCurveSystem ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (-1 : ℝ) 1) B) (i : Fin D.nA),
      D.path (.inl i) = capPath ∧ D.IsTrivial (.inl i) :=
  ⟨{ capArc with
    end_mem := fun i e he ↦ ⟨⟨(capArc.end_mem i e he).1.1, h e he⟩,
      (capArc.end_mem i e he).2.imp fun _ hb ↦ ⟨hB hb.1, hb.2⟩⟩ },
    ⟨0, Nat.one_pos⟩, rfl, capArc_isTrivial⟩

/-- The arc `T(1, 0)` joins the two boundary circles, so it is not boundary parallel. -/
theorem annulusArc_reduced : ∀ c, ¬ annulusArc.IsTrivial c := by
  rintro (i | i)
  swap
  · exact i.elim0
  rintro ⟨e, he, hup, hlow⟩
  have hup' : e '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} = arcPath '' Icc 0 1 := hup
  rw [boundary_annulus] at hlow
  let c : ℝ → Metric.closedBall (0 : ℂ) 1 := fun t ↦
    ⟨Complex.exp (t * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I]⟩
  have hcc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have c0 : (c 0 : ℂ) = 1 := by simp [c]
  have cpi : (c (-π) : ℂ) = -1 := by
    show Complex.exp (((-π : ℝ) : ℂ) * Complex.I) = -1
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hsub : ∀ t ∈ Icc (-π) 0, c t ∈ {z : Metric.closedBall (0 : ℂ) 1 |
      ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} := by
    intro t ht
    refine ⟨Complex.norm_exp_ofReal_mul_I t, ?_⟩
    show (Complex.exp (t * Complex.I)).im ≤ 0
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1
  -- heights along the lower half circle are `±1`
  let N : ℝ → ℝ := fun t ↦ ((e (c t)).2 : ℝ)
  have hN : Continuous N := continuous_subtype_val.comp
    (continuous_snd.comp (he.continuous.comp hcc))
  have hval : ∀ t ∈ Icc (-π) 0, N t = -1 ∨ N t = 1 := by
    intro t ht
    have := (hlow ⟨c t, hsub t ht, rfl⟩).2
    rcases this with h | h
    · left; show ((e (c t)).2 : ℝ) = -1; rw [h]; rfl
    · right; show ((e (c t)).2 : ℝ) = 1; rw [mem_singleton_iff.1 h]; rfl
  -- the two ends of the half circle go to the two ends of the arc
  have hend : ∀ t, ((c t : ℂ) = 1 ∨ (c t : ℂ) = -1) → t ∈ Icc (-π) 0 →
      ∃ s ∈ ({0, 1} : Set ℝ), e (c t) = arcPath s := by
    intro t ht htm
    have hm : e (c t) ∈ arcPath '' Icc 0 1 := by
      rw [← hup']
      refine ⟨c t, ⟨?_, ?_⟩, rfl⟩ <;> rcases ht with h | h <;> simp [h]
    obtain ⟨s, hs, hse⟩ := hm
    refine ⟨s, ?_, hse.symm⟩
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have h2 := hval t htm
    have h3 : N t = 2 * s - 1 := by
      show ((e (c t)).2 : ℝ) = _
      rw [← hse, arcPath_snd hs]
    rcases h2 with h | h <;> rw [h3] at h
    · exact hne.1 (by linarith)
    · exact hne.2 (by linarith)
  have m0 : (0 : ℝ) ∈ Icc (-π) 0 := ⟨by linarith [pi_pos], le_rfl⟩
  have mpi : (-π : ℝ) ∈ Icc (-π) 0 := ⟨le_rfl, by linarith [pi_pos]⟩
  obtain ⟨s₁, hs₁, e₁⟩ := hend 0 (Or.inl c0) m0
  obtain ⟨s₂, hs₂, e₂⟩ := hend (-π) (Or.inr cpi) mpi
  have hne : s₁ ≠ s₂ := by
    rintro rfl
    have h := he.injective (e₁.trans e₂.symm)
    have h2 := congrArg Subtype.val h
    rw [c0, cpi] at h2
    norm_num at h2
  have v₁ : N 0 = 2 * s₁ - 1 := by
    show ((e (c 0)).2 : ℝ) = _
    rw [e₁, arcPath_snd (by rcases hs₁ with rfl | rfl <;> simp)]
  have v₂ : N (-π) = 2 * s₂ - 1 := by
    show ((e (c (-π))).2 : ℝ) = _
    rw [e₂, arcPath_snd (by rcases hs₂ with rfl | rfl <;> simp)]
  have hpc : IsPreconnected (N '' Icc (-π) 0) := isPreconnected_Icc.image _ hN.continuousOn
  have h0 : (0 : ℝ) ∈ N '' Icc (-π) 0 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hpc.Icc_subset ⟨0, m0, rfl⟩ ⟨-π, mpi, rfl⟩ ⟨by rw [v₁]; norm_num, by rw [v₂]; norm_num⟩
    · exact hpc.Icc_subset ⟨-π, mpi, rfl⟩ ⟨0, m0, rfl⟩ ⟨by rw [v₂]; norm_num, by rw [v₁]; norm_num⟩
    · exact absurd rfl hne
  obtain ⟨t, ht, hNt⟩ := h0
  rcases hval t ht with h | h <;> rw [hNt] at h <;> norm_num at h

/-- The arc `T(1, 0)` of the marked annulus is a non-empty reduced multi-curve. -/
theorem mk_annulusArc_ne_empty :
    ReducedMultiCurve.mk annulusArc annulusArc_reduced ≠
      ReducedMultiCurve.empty ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (-1 : ℝ) 1) starMarks := by
  intro h
  have h1 := support_out_mk_nonempty annulusArc annulusArc_reduced (by decide)
  rw [h, support_out_empty] at h1
  exact not_nonempty_empty h1

/-- The arc of `annulusArc` is the canonical diagram `T(1, 0)` of the model annulus. -/
theorem annulusArc_support :
    (fun p : Circle × Icc (-1 : ℝ) 1 ↦ (p.1, (p.2 : ℝ))) '' (⋃ c, annulusArc.path c '' dom c) =
      annulusDiagram 1 0 := by
  have hA : annulusDiagram 1 0 = (fun h : ℝ ↦ (Circle.exp π, h)) '' Icc (-1) 1 := by
    rw [annulusDiagram, if_neg one_ne_zero]
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨k, h, hh, rfl⟩
      refine ⟨h, hh, Prod.ext ?_ rfl⟩
      show Circle.exp π = Circle.exp _
      congr 1
      have hk : ((k : ℕ) : ℝ) = 0 := by
        rw [Subsingleton.elim k 0]; simp only [Fin.isValue, Fin.val_eq_zero, CharP.cast_eq_zero]
      rw [hk]; push_cast; ring
    · rintro ⟨h, hh, rfl⟩
      refine ⟨0, h, hh, Prod.ext ?_ rfl⟩
      show Circle.exp _ = Circle.exp π
      congr 1
      simp only [Fin.isValue, Fin.val_eq_zero, CharP.cast_eq_zero]; push_cast; ring
  rw [hA]
  ext x
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.1 hy
    rcases c with i | i
    swap
    · exact i.elim0
    have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    refine ⟨2 * s - 1, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, Prod.ext rfl ?_⟩
    show (2 * s - 1 : ℝ) = ((arcPath s).2 : ℝ)
    rw [arcPath_snd hs']
  · rintro ⟨h, hh, rfl⟩
    have hs : (h + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    refine ⟨arcPath ((h + 1) / 2), mem_iUnion.2 ⟨.inl ⟨0, Nat.one_pos⟩, (h + 1) / 2, hs, rfl⟩,
      Prod.ext rfl ?_⟩
    show ((arcPath ((h + 1) / 2)).2 : ℝ) = h
    rw [arcPath_snd hs]
    show 2 * ((h + 1) / 2) - 1 = h
    ring

end Annulus

section Regions

variable {S : Type*} [TopologicalSpace S]

/-- A homeomorphism that carries `X` onto `Y` and fixes two points carries the region of the
complement of `X` that holds them into a region of the complement of `Y`. -/
theorem mem_connectedComponentIn_compl_of_image_eq {X Y : Set S} (g : S ≃ₜ S) (hg : g '' X = Y)
    {b b' : S} (hb : g b = b) (hb' : g b' = b') (h : b' ∈ connectedComponentIn Xᶜ b) :
    b' ∈ connectedComponentIn Yᶜ b := by
  have hbX : b ∈ Xᶜ := by
    by_contra hn
    rw [connectedComponentIn_eq_empty hn] at h
    exact h
  have hsub : g '' connectedComponentIn Xᶜ b ⊆ Yᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hy
    rw [← hg] at hy
    obtain ⟨x', hx', hxx⟩ := hy
    exact connectedComponentIn_subset _ _ hx (g.injective hxx ▸ hx')
  have hmem : b ∈ g '' connectedComponentIn Xᶜ b := ⟨b, mem_connectedComponentIn hbX, hb⟩
  exact (isPreconnected_connectedComponentIn.image g g.continuous.continuousOn).subset_connectedComponentIn
    hmem hsub ⟨b', h, hb'⟩

/-- An isotopy rel `K` does not change which points of `K` lie in the same region of the
complement. -/
theorem mem_connectedComponentIn_compl_iff_of_isotopicRel {K X Y : Set S}
    (h₁ : SimpleCurveSystem.IsotopicRel K X Y) {b b' : S} (hb : b ∈ K) (hb' : b' ∈ K) :
    b' ∈ connectedComponentIn Xᶜ b ↔ b' ∈ connectedComponentIn Yᶜ b := by
  obtain ⟨h, -, -, hK, hXY⟩ := h₁
  refine ⟨mem_connectedComponentIn_compl_of_image_eq (h 1) hXY (hK 1 b hb) (hK 1 b' hb'),
    mem_connectedComponentIn_compl_of_image_eq (h 1).symm ?_ ?_ ?_⟩
  · rw [← hXY, ← image_comp]
    simp
  · rw [Homeomorph.symm_apply_eq, hK 1 b hb]
  · rw [Homeomorph.symm_apply_eq, hK 1 b' hb']

end Regions

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {B : Finset S}

/-- A reduced multi-curve separates the marked points in a way that does not depend on the
representative: two marked points lie in the same region of the complement of one representative
exactly when they do for any other.  So an arc is not the same reduced multi-curve as the arc
obtained by sliding one of its ends along the boundary past a marked point, as happens when an
arc is twisted around a marked boundary curve. -/
theorem mem_connectedComponentIn_compl_iff_of_mk_eq {D₁ D₂ : SimpleCurveSystem I S B}
    (h₁ : ∀ c, ¬ D₁.IsTrivial c) (h₂ : ∀ c, ¬ D₂.IsTrivial c)
    (h : ReducedMultiCurve.mk D₁ h₁ = ReducedMultiCurve.mk D₂ h₂) {b b' : S} (hb : b ∈ B)
    (hb' : b' ∈ B) :
    b' ∈ connectedComponentIn (⋃ c, D₁.path c '' dom c)ᶜ b ↔
      b' ∈ connectedComponentIn (⋃ c, D₂.path c '' dom c)ᶜ b := by
  let f : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c} → Prop :=
    fun X ↦ b' ∈ connectedComponentIn (⋃ c, X.1.path c '' dom c)ᶜ b
  have hf : ∀ X Y : {D : SimpleCurveSystem I S B // ∀ c, ¬ D.IsTrivial c},
      SimpleCurveSystem.IsotopicRel (B : Set S) (⋃ c, X.1.path c '' dom c)
        (⋃ c, Y.1.path c '' dom c) → f X = f Y :=
    fun X Y hXY ↦ propext (mem_connectedComponentIn_compl_iff_of_isotopicRel hXY
      (Finset.mem_coe.2 hb) (Finset.mem_coe.2 hb'))
  exact iff_of_eq (congrArg (Quot.lift f hf) h)

end Generic


section Strip

theorem boundary_strip :
    (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (-1 : ℝ) 1) = univ ×ˢ {⊥, ⊤} :=
  boundary_product 𝓘(ℝ, ℝ)

open Classical in
/-- The marked points: `(0, -1)`, `(0, 1)` and `(3, 1)`, all on the boundary lines. -/
noncomputable def stripMarks : Finset (ℝ × Icc (-1 : ℝ) 1) := {(0, ⊥), (0, ⊤), (3, ⊤)}

theorem mem_stripMarks_of_fst_eq_zero {q : Icc (-1 : ℝ) 1} (hq : q = ⊥ ∨ q = ⊤) :
    ((0 : ℝ), q) ∈ stripMarks := by
  rcases hq with rfl | rfl <;> simp [stripMarks]

theorem fst_of_mem_stripMarks {p : ℝ × Icc (-1 : ℝ) 1} (hp : p ∈ stripMarks) : p.1 = 0 ∨ p.1 = 3 := by
  simp only [stripMarks, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mem_component_strip (x : ℝ) {q : Icc (-1 : ℝ) 1} (hq : q = ⊥ ∨ q = ⊤) :
    (x, q) ∈ connectedComponentIn
      ((𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (-1 : ℝ) 1)) (0, q) := by
  have hpre : IsPreconnected (range fun u : ℝ ↦ (u, q)) :=
    isPreconnected_range (continuous_id.prodMk continuous_const)
  refine hpre.subset_connectedComponentIn (x := (0, q)) ⟨0, rfl⟩ ?_ ⟨x, rfl⟩
  rintro _ ⟨u, rfl⟩
  rw [boundary_strip]
  refine ⟨mem_univ _, ?_⟩
  rcases hq with rfl | rfl
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton _)

/-- The vertical arc at `x`, from the bottom line to the top line. -/
noncomputable def stripPath (x s : ℝ) : ℝ × Icc (-1 : ℝ) 1 :=
  (x, projIcc (-1) 1 (by norm_num) (2 * s - 1))

theorem stripPath_snd (x : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((stripPath x s).2 : ℝ) = 2 * s - 1 := by
  show ((projIcc (-1 : ℝ) 1 (by norm_num) (2 * s - 1) : Icc (-1 : ℝ) 1) : ℝ) = _
  rw [projIcc_of_mem _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]

theorem stripPath_zero (x : ℝ) : stripPath x 0 = (x, ⊥) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [stripPath_snd x ⟨le_rfl, zero_le_one⟩, Set.Icc.coe_bot]
  norm_num

theorem stripPath_one (x : ℝ) : stripPath x 1 = (x, ⊤) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [stripPath_snd x ⟨zero_le_one, le_rfl⟩, Set.Icc.coe_top]
  norm_num

theorem stripEnd_spec {x : ℝ} (hx : x ≠ 0) (hx3 : x ≠ 3) {q : Icc (-1 : ℝ) 1} (hq : q = ⊥ ∨ q = ⊤) :
    (x, q) ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (-1 : ℝ) 1) \ ↑stripMarks ∧
      ∃ b ∈ stripMarks, (x, q) ∈ connectedComponentIn
        ((𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (-1 : ℝ) 1)) b := by
  refine ⟨⟨?_, fun h ↦ ?_⟩, (0, q), mem_stripMarks_of_fst_eq_zero hq, mem_component_strip x hq⟩
  · rw [boundary_strip]
    refine ⟨mem_univ _, ?_⟩
    rcases hq with rfl | rfl
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_singleton _)
  · rcases fst_of_mem_stripMarks (Finset.mem_coe.1 h) with h0 | h3
    · exact hx h0
    · exact hx3 h3

/-- The vertical arc at `x`, for `x` other than `0` and `3`, as a curve system of the marked
strip. -/
noncomputable def stripArc (x : ℝ) (hx : x ≠ 0) (hx3 : x ≠ 3) :
    SimpleCurveSystem (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (ℝ × Icc (-1 : ℝ) 1) stripMarks where
  nA := 1
  nL := 0
  path _ := stripPath x
  continuousOn _ :=
    (continuous_const.prodMk (continuous_projIcc.comp (by fun_prop))).continuousOn
  periodic j := j.elim0
  injective := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ hs hs' h
    rcases c with i | i
    swap
    · exact i.elim0
    rcases c' with j | j
    swap
    · exact j.elim0
    obtain rfl := Subsingleton.elim i j
    simp only [Sum.elim_inl] at hs hs'
    have h2 : (2 * s - 1 : ℝ) = 2 * s' - 1 := by
      have h3 := congrArg (fun p : ℝ × Icc (-1 : ℝ) 1 ↦ (p.2 : ℝ)) h
      simp only at h3
      rwa [stripPath_snd x hs, stripPath_snd x hs'] at h3
    have hss : s = s' := by linarith
    subst hss
    rfl
  notMem_boundary := by
    rintro (i | i) s hs
    swap
    · exact i.elim0
    simp only [openDom, Sum.elim_inl, mem_Ioo] at hs
    rw [boundary_strip]
    rintro ⟨-, h⟩
    have hv := stripPath_snd x (s := s) ⟨hs.1.le, hs.2.le⟩
    rcases h with h | h
    · rw [h, Set.Icc.coe_bot] at hv
      linarith [hs.1]
    · rw [mem_singleton_iff.1 h, Set.Icc.coe_top] at hv
      linarith [hs.2]
  end_mem i e he := by
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · rw [stripPath_zero]
      exact stripEnd_spec hx hx3 (Or.inl rfl)
    · rw [stripPath_one]
      exact stripEnd_spec hx hx3 (Or.inr rfl)

/-- A vertical arc joins the two boundary lines, so it is not boundary parallel. -/
theorem stripArc_reduced (x : ℝ) (hx : x ≠ 0) (hx3 : x ≠ 3) :
    ∀ c, ¬ (stripArc x hx hx3).IsTrivial c := by
  rintro (i | i)
  swap
  · exact i.elim0
  rintro ⟨e, he, hup, hlow⟩
  have hup' : e '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} = stripPath x '' Icc 0 1 := hup
  rw [boundary_strip] at hlow
  let c : ℝ → Metric.closedBall (0 : ℂ) 1 := fun t ↦
    ⟨Complex.exp (t * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I]⟩
  have hcc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have c0 : (c 0 : ℂ) = 1 := by simp [c]
  have cpi : (c (-π) : ℂ) = -1 := by
    show Complex.exp (((-π : ℝ) : ℂ) * Complex.I) = -1
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hsub : ∀ t ∈ Icc (-π) 0, c t ∈ {z : Metric.closedBall (0 : ℂ) 1 |
      ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} := by
    intro t ht
    refine ⟨Complex.norm_exp_ofReal_mul_I t, ?_⟩
    show (Complex.exp (t * Complex.I)).im ≤ 0
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1
  let N : ℝ → ℝ := fun t ↦ ((e (c t)).2 : ℝ)
  have hN : Continuous N := continuous_subtype_val.comp
    (continuous_snd.comp (he.continuous.comp hcc))
  have hval : ∀ t ∈ Icc (-π) 0, N t = -1 ∨ N t = 1 := by
    intro t ht
    have := (hlow ⟨c t, hsub t ht, rfl⟩).2
    rcases this with h | h
    · left; show ((e (c t)).2 : ℝ) = -1; rw [h]; rfl
    · right; show ((e (c t)).2 : ℝ) = 1; rw [mem_singleton_iff.1 h]; rfl
  have hend : ∀ t, ((c t : ℂ) = 1 ∨ (c t : ℂ) = -1) → t ∈ Icc (-π) 0 →
      ∃ s ∈ ({0, 1} : Set ℝ), e (c t) = stripPath x s := by
    intro t ht htm
    have hm : e (c t) ∈ stripPath x '' Icc 0 1 := by
      rw [← hup']
      refine ⟨c t, ⟨?_, ?_⟩, rfl⟩ <;> rcases ht with h | h <;> simp [h]
    obtain ⟨s, hs, hse⟩ := hm
    refine ⟨s, ?_, hse.symm⟩
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have h2 := hval t htm
    have h3 : N t = 2 * s - 1 := by
      show ((e (c t)).2 : ℝ) = _
      rw [← hse, stripPath_snd x hs]
    rcases h2 with h | h <;> rw [h3] at h
    · exact hne.1 (by linarith)
    · exact hne.2 (by linarith)
  have m0 : (0 : ℝ) ∈ Icc (-π) 0 := ⟨by linarith [pi_pos], le_rfl⟩
  have mpi : (-π : ℝ) ∈ Icc (-π) 0 := ⟨le_rfl, by linarith [pi_pos]⟩
  obtain ⟨s₁, hs₁, e₁⟩ := hend 0 (Or.inl c0) m0
  obtain ⟨s₂, hs₂, e₂⟩ := hend (-π) (Or.inr cpi) mpi
  have hne : s₁ ≠ s₂ := by
    rintro rfl
    have h := he.injective (e₁.trans e₂.symm)
    have h2 := congrArg Subtype.val h
    rw [c0, cpi] at h2
    norm_num at h2
  have v₁ : N 0 = 2 * s₁ - 1 := by
    show ((e (c 0)).2 : ℝ) = _
    rw [e₁, stripPath_snd x (by rcases hs₁ with rfl | rfl <;> simp)]
  have v₂ : N (-π) = 2 * s₂ - 1 := by
    show ((e (c (-π))).2 : ℝ) = _
    rw [e₂, stripPath_snd x (by rcases hs₂ with rfl | rfl <;> simp)]
  have hpc : IsPreconnected (N '' Icc (-π) 0) := isPreconnected_Icc.image _ hN.continuousOn
  have h0 : (0 : ℝ) ∈ N '' Icc (-π) 0 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hpc.Icc_subset ⟨0, m0, rfl⟩ ⟨-π, mpi, rfl⟩ ⟨by rw [v₁]; norm_num, by rw [v₂]; norm_num⟩
    · exact hpc.Icc_subset ⟨-π, mpi, rfl⟩ ⟨0, m0, rfl⟩ ⟨by rw [v₂]; norm_num, by rw [v₁]; norm_num⟩
    · exact absurd rfl hne
  obtain ⟨t, ht, hNt⟩ := h0
  rcases hval t ht with h | h <;> rw [hNt] at h <;> norm_num at h

/-- Every point of the vertical line at `x` lies on the vertical arc at `x`. -/
theorem mem_support_stripArc (x : ℝ) (hx : x ≠ 0) (hx3 : x ≠ 3) (q : Icc (-1 : ℝ) 1) :
    (x, q) ∈ ⋃ c, (stripArc x hx hx3).path c '' dom c := by
  have hs : ((q : ℝ) + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [q.2.1], by linarith [q.2.2]⟩
  refine mem_iUnion.2 ⟨.inl ⟨0, Nat.one_pos⟩, ((q : ℝ) + 1) / 2, hs, ?_⟩
  refine Prod.ext rfl (Subtype.ext ?_)
  show ((stripPath x (((q : ℝ) + 1) / 2)).2 : ℝ) = q
  rw [stripPath_snd x hs]
  ring

/-- The vertical arc at `x` does not meet the part of the strip to the left of `x`. -/
theorem Iio_prod_subset_compl_support_stripArc (x : ℝ) (hx : x ≠ 0) (hx3 : x ≠ 3) :
    Iio x ×ˢ (univ : Set (Icc (-1 : ℝ) 1)) ⊆ (⋃ c, (stripArc x hx hx3).path c '' dom c)ᶜ := by
  rintro p ⟨hp, -⟩ hm
  obtain ⟨c, s, -, hs⟩ := mem_iUnion.1 hm
  have h1 : x = p.1 := congrArg Prod.fst hs
  exact absurd h1 (ne_of_gt hp)

/-- The translations carry the vertical arc at `x = 1` of the marked strip onto the one at
`x = 4`: the two arcs are isotopic when the marked points are allowed to move. -/
theorem isotopicRel_empty_stripArc_one_stripArc_four :
    SimpleCurveSystem.IsotopicRel (∅ : Set (ℝ × Icc (-1 : ℝ) 1))
      (⋃ c, (stripArc 1 one_ne_zero (by norm_num)).path c '' dom c)
      (⋃ c, (stripArc 4 (by norm_num) (by norm_num)).path c '' dom c) := by
  refine ⟨fun t ↦ (Homeomorph.addRight (3 * (t : ℝ))).prodCongr (Homeomorph.refl _), ?_, ?_,
    fun _ _ hx ↦ hx.elim, ?_⟩
  · show Continuous fun p : unitInterval × (ℝ × Icc (-1 : ℝ) 1) ↦
      (p.2.1 + 3 * (p.1 : ℝ), p.2.2)
    fun_prop
  · ext p
    · show p.1 + 3 * ((0 : unitInterval) : ℝ) = p.1
      show p.1 + 3 * (0 : ℝ) = p.1
      ring
    · rfl
  · rw [image_iUnion]
    refine iUnion_congr fun c ↦ ?_
    rw [image_image]
    refine image_congr fun s _ ↦ ?_
    refine Prod.ext ?_ rfl
    show (1 : ℝ) + 3 * ((1 : unitInterval) : ℝ) = 4
    show (1 : ℝ) + 3 * 1 = 4
    norm_num

/-- On the strip marked at `(0, -1)`, `(0, 1)` and `(3, 1)`, the vertical arcs at `x = 1` and at
`x = 4` are different reduced multi-curves, although the translations carry one onto the other:
the upper end of the second has been slid past the marked point `(3, 1)`, so the first arc
separates `(0, -1)` from `(3, 1)` and the second does not. -/
theorem mk_stripArc_one_ne_mk_stripArc_four :
    ReducedMultiCurve.mk (stripArc 1 one_ne_zero (by norm_num))
        (stripArc_reduced 1 one_ne_zero (by norm_num)) ≠
      ReducedMultiCurve.mk (stripArc 4 (by norm_num) (by norm_num))
        (stripArc_reduced 4 (by norm_num) (by norm_num)) := by
  intro h
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have h13 : (1 : ℝ) ≠ 3 := by norm_num
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have h43 : (4 : ℝ) ≠ 3 := by norm_num
  have hb : ((0 : ℝ), (⊥ : Icc (-1 : ℝ) 1)) ∈ stripMarks := by simp [stripMarks]
  have hb' : ((3 : ℝ), (⊤ : Icc (-1 : ℝ) 1)) ∈ stripMarks := by simp [stripMarks]
  have heq := mem_connectedComponentIn_compl_iff_of_mk_eq (stripArc_reduced 1 h1 h13)
    (stripArc_reduced 4 h4 h43) h hb hb'
  have hR : ((3 : ℝ), (⊤ : Icc (-1 : ℝ) 1)) ∈
      connectedComponentIn (⋃ c, (stripArc 4 h4 h43).path c '' dom c)ᶜ (0, ⊥) :=
    (isPreconnected_Iio.prod isPreconnected_univ).subset_connectedComponentIn
      (⟨show (0 : ℝ) < 4 by norm_num, mem_univ _⟩ : ((0 : ℝ), (⊥ : Icc (-1 : ℝ) 1)) ∈
        Iio (4 : ℝ) ×ˢ (univ : Set (Icc (-1 : ℝ) 1)))
      (Iio_prod_subset_compl_support_stripArc 4 h4 h43)
      ⟨show (3 : ℝ) < 4 by norm_num, mem_univ _⟩
  have hL := heq.2 hR
  have hpc : IsPreconnected (Prod.fst '' connectedComponentIn
      (⋃ c, (stripArc 1 h1 h13).path c '' dom c)ᶜ ((0 : ℝ), (⊥ : Icc (-1 : ℝ) 1))) :=
    isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
  have h0 : ((0 : ℝ), (⊥ : Icc (-1 : ℝ) 1)) ∈ connectedComponentIn
      (⋃ c, (stripArc 1 h1 h13).path c '' dom c)ᶜ ((0 : ℝ), (⊥ : Icc (-1 : ℝ) 1)) := by
    refine mem_connectedComponentIn ?_
    by_contra hn
    rw [connectedComponentIn_eq_empty hn] at hL
    exact hL
  obtain ⟨p, hp, hp1⟩ := hpc.Icc_subset ⟨_, h0, rfl⟩ ⟨_, hL, rfl⟩
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 3 by constructor <;> norm_num)
  have hp' : p = ((1 : ℝ), p.2) := Prod.ext hp1 rfl
  exact connectedComponentIn_subset _ _ hp (hp' ▸ mem_support_stripArc 1 h1 h13 p.2)

/-- The homeomorphism of the line that fixes the half-line `x ≥ 0` and stretches the half-line
`x ≤ 0` by the factor `1 + t`. -/
noncomputable def stretchLeft (t : unitInterval) : ℝ ≃ₜ ℝ where
  toFun x := x + (t : ℝ) * min x 0
  invFun y := y - (t : ℝ) / (1 + (t : ℝ)) * min y 0
  left_inv x := by
    have ht : (0 : ℝ) ≤ t := t.2.1
    have hne : (1 + (t : ℝ)) ≠ 0 := by positivity
    rcases le_total x 0 with hx | hx
    · have h2 : x + (t : ℝ) * x ≤ 0 := by nlinarith
      show x + (t : ℝ) * min x 0 - (t : ℝ) / (1 + (t : ℝ)) * min (x + (t : ℝ) * min x 0) 0 = x
      rw [min_eq_left hx, min_eq_left h2]
      field_simp
      ring
    · show x + (t : ℝ) * min x 0 - (t : ℝ) / (1 + (t : ℝ)) * min (x + (t : ℝ) * min x 0) 0 = x
      rw [min_eq_right hx, mul_zero, add_zero, min_eq_right hx, mul_zero, sub_zero]
  right_inv y := by
    have ht : (0 : ℝ) ≤ t := t.2.1
    have hne : (1 + (t : ℝ)) ≠ 0 := by positivity
    rcases le_total y 0 with hy | hy
    · have h2 : y - (t : ℝ) / (1 + (t : ℝ)) * y ≤ 0 := by
        have : y - (t : ℝ) / (1 + (t : ℝ)) * y = y / (1 + (t : ℝ)) := by
          field_simp
          ring
        rw [this]
        exact div_nonpos_of_nonpos_of_nonneg hy (by positivity)
      show y - (t : ℝ) / (1 + (t : ℝ)) * min y 0 +
        (t : ℝ) * min (y - (t : ℝ) / (1 + (t : ℝ)) * min y 0) 0 = y
      rw [min_eq_left hy, min_eq_left h2]
      field_simp
      ring
    · show y - (t : ℝ) / (1 + (t : ℝ)) * min y 0 +
        (t : ℝ) * min (y - (t : ℝ) / (1 + (t : ℝ)) * min y 0) 0 = y
      rw [min_eq_right hy, mul_zero, sub_zero, min_eq_right hy, mul_zero, add_zero]
  continuous_toFun := continuous_id.add (continuous_const.mul (continuous_id.min continuous_const))
  continuous_invFun :=
    continuous_id.sub (continuous_const.mul (continuous_id.min continuous_const))

/-- Sliding an arc along the boundary without passing a marked point does not change the
reduced multi-curve: the vertical arcs at `x = -1` and at `x = -2` of the marked strip, both to
the left of the three marked points, are the same reduced multi-curve. -/
theorem mk_stripArc_neg_one_eq_mk_stripArc_neg_two :
    ReducedMultiCurve.mk (stripArc (-1) (by norm_num) (by norm_num))
        (stripArc_reduced (-1) (by norm_num) (by norm_num)) =
      ReducedMultiCurve.mk (stripArc (-2) (by norm_num) (by norm_num))
        (stripArc_reduced (-2) (by norm_num) (by norm_num)) := by
  refine mk_eq_mk_of_isotopicRel _ _ ⟨fun t ↦ (stretchLeft t).prodCongr (Homeomorph.refl _),
    ?_, ?_, ?_, ?_⟩
  · show Continuous fun p : unitInterval × (ℝ × Icc (-1 : ℝ) 1) ↦
      (p.2.1 + (p.1 : ℝ) * min p.2.1 0, p.2.2)
    exact ((continuous_fst.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_fst.comp continuous_snd).min continuous_const))).prodMk
      (continuous_snd.comp continuous_snd)
  · ext p
    · show p.1 + ((0 : unitInterval) : ℝ) * min p.1 0 = p.1
      show p.1 + (0 : ℝ) * min p.1 0 = p.1
      ring
    · rfl
  · intro t x hx
    rcases fst_of_mem_stripMarks (Finset.mem_coe.1 hx) with h0 | h3
    · refine Prod.ext ?_ rfl
      show x.1 + (t : ℝ) * min x.1 0 = x.1
      rw [h0, min_self, mul_zero, add_zero]
    · refine Prod.ext ?_ rfl
      show x.1 + (t : ℝ) * min x.1 0 = x.1
      rw [h3, min_eq_right (by norm_num : (0 : ℝ) ≤ 3), mul_zero, add_zero]
  · rw [image_iUnion]
    refine iUnion_congr fun c ↦ ?_
    rw [image_image]
    refine image_congr fun s _ ↦ ?_
    refine Prod.ext ?_ rfl
    show (-1 : ℝ) + ((1 : unitInterval) : ℝ) * min (-1) 0 = -2
    show (-1 : ℝ) + (1 : ℝ) * min (-1) 0 = -2
    rw [min_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
    norm_num

end Strip

section Twist

/-- A continuous integer-valued function is constant on a preconnected set. -/
theorem const_of_int_valued {X : Type*} [TopologicalSpace X] {Z : Set X} (hZ : IsPreconnected Z)
    {u : X → ℝ} (hu : ContinuousOn u Z) (hint : ∀ x ∈ Z, ∃ n : ℤ, u x = n) {x y : X}
    (hx : x ∈ Z) (hy : y ∈ Z) : u x = u y := by
  have key : ∀ x ∈ Z, ∀ y ∈ Z, ¬ (u x < u y) := by
    intro x hx y hy hlt
    obtain ⟨n, hn⟩ := hint x hx
    obtain ⟨m, hm⟩ := hint y hy
    have hnm : n < m := by rw [hn, hm] at hlt; exact_mod_cast hlt
    have hnm' : (n:ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hmem : (n : ℝ) + 1 / 2 ∈ u '' Z := by
      refine (hZ.image u hu).ordConnected.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨?_, ?_⟩
      · rw [hn]; linarith
      · rw [hm]; linarith
    obtain ⟨w, hw, hwe⟩ := hmem
    obtain ⟨k, hk⟩ := hint w hw
    rw [hk] at hwe
    have h2 : (2 * k : ℤ) = 2 * n + 1 := by
      have : (2 * (k:ℝ)) = 2 * n + 1 := by linarith
      exact_mod_cast this
    omega
  exact le_antisymm (not_lt.mp (key y hy x hx)) (not_lt.mp (key x hx y hy))

/-- The path of the arc `T(1, 1)`: from angle `π` at height `-1` once around the annulus, across
the base interval at height `0`, back to angle `π` at height `1`. -/
noncomputable def twistPath (s : ℝ) : Circle × Icc (-1 : ℝ) 1 :=
  (Circle.exp (π + 2 * π * s), projIcc (-1) 1 (by norm_num) (2 * s - 1))

theorem continuous_twistPath : Continuous twistPath :=
  (Circle.exp.continuous.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop))

theorem twistPath_snd {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (twistPath s).2 = ⟨2 * s - 1, by constructor <;> linarith [hs.1, hs.2]⟩ := by
  show projIcc (-1 : ℝ) 1 (by norm_num) (2 * s - 1) = _
  exact projIcc_of_mem _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem twistPath_zero : twistPath 0 = (Circle.exp π, ⊥) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show Circle.exp (π + 2 * π * 0) = Circle.exp π
    rw [mul_zero, add_zero]
  · simp only [twistPath, coe_projIcc, Set.Icc.coe_bot]
    norm_num [min_def, max_def]

theorem twistPath_one : twistPath 1 = (Circle.exp π, ⊤) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show Circle.exp (π + 2 * π * 1) = Circle.exp π
    rw [mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · simp only [twistPath, coe_projIcc, Set.Icc.coe_top]
    norm_num [min_def, max_def]

/-- The arc `T(1, 1)` of the marked annulus `(S¹ × [-1, 1], {*} × {±1})`: the arc `T(1, 0)` twisted
once around the annulus, with the same two ends. -/
noncomputable def twistArc :
    SimpleCurveSystem ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (-1 : ℝ) 1) starMarks where
  nA := 1
  nL := 0
  path _ := twistPath
  continuousOn _ := continuous_twistPath.continuousOn
  periodic j := j.elim0
  injective := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ hs hs' h
    rcases c with i | i
    swap
    · exact i.elim0
    rcases c' with j | j
    swap
    · exact j.elim0
    obtain rfl := Subsingleton.elim i j
    simp only [Sum.elim_inl] at hs hs'
    have h2 : (2 * s - 1 : ℝ) = 2 * s' - 1 := by
      have h3 := congrArg Prod.snd h
      rw [twistPath_snd hs, twistPath_snd hs'] at h3
      exact congrArg Subtype.val h3
    have hss : s = s' := by linarith
    subst hss
    rfl
  notMem_boundary := by
    rintro (i | i) s hs
    swap
    · exact i.elim0
    simp only [openDom, Sum.elim_inl, mem_Ioo] at hs
    rw [boundary_annulus]
    rintro ⟨-, h⟩
    rw [twistPath_snd ⟨hs.1.le, hs.2.le⟩] at h
    exact mk_notMem_bot_top ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ h
  end_mem i e he := by
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · rw [twistPath_zero]
      exact arcEnd_spec (Or.inl rfl)
    · rw [twistPath_one]
      exact arcEnd_spec (Or.inr rfl)

/-- The arc of `twistArc` is the canonical diagram `T(1, 1)` of the model annulus. -/
theorem twistArc_support :
    (fun p : Circle × Icc (-1 : ℝ) 1 ↦ (p.1, (p.2 : ℝ))) '' (⋃ c, twistArc.path c '' dom c) =
      annulusDiagram 1 1 := by
  have hA : annulusDiagram 1 1 = (fun h : ℝ ↦ (Circle.exp (π + π * (h + 1)), h)) '' Icc (-1) 1 := by
    rw [annulusDiagram, if_neg one_ne_zero]
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨k, h, hh, rfl⟩
      refine ⟨h, hh, Prod.ext ?_ rfl⟩
      show Circle.exp _ = Circle.exp _
      congr 1
      have hk : ((k : ℕ) : ℝ) = 0 := by
        rw [Subsingleton.elim k 0]; simp only [Fin.isValue, Fin.val_eq_zero, CharP.cast_eq_zero]
      rw [hk]; push_cast; ring
    · rintro ⟨h, hh, rfl⟩
      refine ⟨0, h, hh, Prod.ext ?_ rfl⟩
      show Circle.exp _ = Circle.exp _
      congr 1
      simp only [Fin.isValue, Fin.val_eq_zero, CharP.cast_eq_zero]; push_cast; ring
  rw [hA]
  ext x
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.1 hy
    rcases c with i | i
    swap
    · exact i.elim0
    have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    refine ⟨2 * s - 1, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, Prod.ext ?_ ?_⟩
    · show Circle.exp (π + π * (2 * s - 1 + 1)) = Circle.exp (π + 2 * π * s)
      congr 1
      ring
    · show (2 * s - 1 : ℝ) = ((twistPath s).2 : ℝ)
      rw [twistPath_snd hs']
  · rintro ⟨h, hh, rfl⟩
    have hs : (h + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    refine ⟨twistPath ((h + 1) / 2), mem_iUnion.2 ⟨.inl ⟨0, Nat.one_pos⟩, (h + 1) / 2, hs, rfl⟩,
      Prod.ext ?_ ?_⟩
    · show Circle.exp (π + 2 * π * ((h + 1) / 2)) = Circle.exp (π + π * (h + 1))
      congr 1
      ring
    · show ((twistPath ((h + 1) / 2)).2 : ℝ) = h
      rw [twistPath_snd hs]
      show 2 * ((h + 1) / 2) - 1 = h
      ring

/-- An arc of the annulus whose height rises from `-1` to `1` joins the two boundary circles, so
it is not boundary parallel. -/
theorem not_isTrivial_of_snd {B : Finset (Circle × Icc (-1 : ℝ) 1)}
    (D : SimpleCurveSystem ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (-1 : ℝ) 1) B) (i : Fin D.nA)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ((D.path (.inl i) s).2 : ℝ) = 2 * s - 1) :
    ¬ D.IsTrivial (.inl i) := by
  rintro ⟨e, he, hup, hlow⟩
  have hup' : e '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} = D.path (.inl i) '' Icc 0 1 := hup
  rw [boundary_annulus] at hlow
  let c : ℝ → Metric.closedBall (0 : ℂ) 1 := fun t ↦
    ⟨Complex.exp (t * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I]⟩
  have hcc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have c0 : (c 0 : ℂ) = 1 := by simp [c]
  have cpi : (c (-π) : ℂ) = -1 := by
    show Complex.exp (((-π : ℝ) : ℂ) * Complex.I) = -1
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hsub : ∀ t ∈ Icc (-π) 0, c t ∈ {z : Metric.closedBall (0 : ℂ) 1 |
      ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} := by
    intro t ht
    refine ⟨Complex.norm_exp_ofReal_mul_I t, ?_⟩
    show (Complex.exp (t * Complex.I)).im ≤ 0
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1
  -- heights along the lower half circle are `±1`
  let N : ℝ → ℝ := fun t ↦ ((e (c t)).2 : ℝ)
  have hN : Continuous N := continuous_subtype_val.comp
    (continuous_snd.comp (he.continuous.comp hcc))
  have hval : ∀ t ∈ Icc (-π) 0, N t = -1 ∨ N t = 1 := by
    intro t ht
    have := (hlow ⟨c t, hsub t ht, rfl⟩).2
    rcases this with h | h
    · left; show ((e (c t)).2 : ℝ) = -1; rw [h]; rfl
    · right; show ((e (c t)).2 : ℝ) = 1; rw [mem_singleton_iff.1 h]; rfl
  -- the two ends of the half circle go to the two ends of the arc
  have hend : ∀ t, ((c t : ℂ) = 1 ∨ (c t : ℂ) = -1) → t ∈ Icc (-π) 0 →
      ∃ s ∈ ({0, 1} : Set ℝ), e (c t) = D.path (.inl i) s := by
    intro t ht htm
    have hm : e (c t) ∈ D.path (.inl i) '' Icc 0 1 := by
      rw [← hup']
      refine ⟨c t, ⟨?_, ?_⟩, rfl⟩ <;> rcases ht with h | h <;> simp [h]
    obtain ⟨s, hs, hse⟩ := hm
    refine ⟨s, ?_, hse.symm⟩
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have h2 := hval t htm
    have h3 : N t = 2 * s - 1 := by
      show ((e (c t)).2 : ℝ) = _
      rw [← hse]
      exact hD s hs
    rcases h2 with h | h <;> rw [h3] at h
    · exact hne.1 (by linarith)
    · exact hne.2 (by linarith)
  have m0 : (0 : ℝ) ∈ Icc (-π) 0 := ⟨by linarith [pi_pos], le_rfl⟩
  have mpi : (-π : ℝ) ∈ Icc (-π) 0 := ⟨le_rfl, by linarith [pi_pos]⟩
  obtain ⟨s₁, hs₁, e₁⟩ := hend 0 (Or.inl c0) m0
  obtain ⟨s₂, hs₂, e₂⟩ := hend (-π) (Or.inr cpi) mpi
  have hne : s₁ ≠ s₂ := by
    rintro rfl
    have h := he.injective (e₁.trans e₂.symm)
    have h2 := congrArg Subtype.val h
    rw [c0, cpi] at h2
    norm_num at h2
  have v₁ : N 0 = 2 * s₁ - 1 := by
    show ((e (c 0)).2 : ℝ) = _
    rw [e₁]
    exact hD s₁ (by rcases hs₁ with rfl | rfl <;> simp)
  have v₂ : N (-π) = 2 * s₂ - 1 := by
    show ((e (c (-π))).2 : ℝ) = _
    rw [e₂]
    exact hD s₂ (by rcases hs₂ with rfl | rfl <;> simp)
  have hpc : IsPreconnected (N '' Icc (-π) 0) := isPreconnected_Icc.image _ hN.continuousOn
  have h0 : (0 : ℝ) ∈ N '' Icc (-π) 0 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hpc.Icc_subset ⟨0, m0, rfl⟩ ⟨-π, mpi, rfl⟩ ⟨by rw [v₁]; norm_num, by rw [v₂]; norm_num⟩
    · exact hpc.Icc_subset ⟨-π, mpi, rfl⟩ ⟨0, m0, rfl⟩ ⟨by rw [v₂]; norm_num, by rw [v₁]; norm_num⟩
    · exact absurd rfl hne
  obtain ⟨t, ht, hNt⟩ := h0
  rcases hval t ht with h | h <;> rw [hNt] at h <;> norm_num at h

/-- The arc `T(1, 1)` joins the two boundary circles, so it is not boundary parallel. -/
theorem twistArc_reduced : ∀ c, ¬ twistArc.IsTrivial c := by
  rintro (i | i)
  · refine not_isTrivial_of_snd twistArc i fun s hs ↦ ?_
    show ((twistPath s).2 : ℝ) = 2 * s - 1
    rw [twistPath_snd hs]
  · exact i.elim0

/-- No isotopy of the annulus that fixes the two marked points `(*, ±1)` carries the straight arc
`T(1, 0)` onto the twisted arc `T(1, 1)`.  The isotopy moves the base interval `{*} × [-1, 1]`
with its ends fixed, so the angle along its image still has total variation `0`; but an arc from
`(*, -1)` to `(*, 1)` that misses `T(1, 1)` turns once around the annulus. -/
theorem not_isotopicRel_annulusArc_twistArc :
    ¬ SimpleCurveSystem.IsotopicRel (starMarks : Set (Circle × Icc (-1 : ℝ) 1))
      (⋃ c, annulusArc.path c '' dom c) (⋃ c, twistArc.path c '' dom c) := by
  rintro ⟨h, hc, h0, hfix, himg⟩
  have hbot : ((1 : Circle), (⊥ : Icc (-1 : ℝ) 1)) ∈
      (starMarks : Set (Circle × Icc (-1 : ℝ) 1)) := by simp [starMarks]
  have htop : ((1 : Circle), (⊤ : Icc (-1 : ℝ) 1)) ∈
      (starMarks : Set (Circle × Icc (-1 : ℝ) 1)) := by simp [starMarks]
  -- the angle of the moving base interval, lifted through the exponential
  let G : C(unitInterval × Icc (-1 : ℝ) 1, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨((h p.1 (1, p.2)).1 : ℂ), Circle.coe_ne_zero _⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp
        (hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))) _⟩
  let g : C(Icc (-1 : ℝ) 1, ℂ) := ContinuousMap.const _ 0
  have G_0 : ∀ a, G (0, a) = (⟨Complex.exp (g a), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    intro a
    apply Subtype.ext
    show ((h 0 (1, a)).1 : ℂ) = Complex.exp 0
    rw [h0, Complex.exp_zero]
    rfl
  let L := Complex.isCoveringMap_exp.liftHomotopy G g G_0
  have hL : ∀ (t : unitInterval) (v : Icc (-1 : ℝ) 1),
      Complex.exp (L (t, v)) = ((h t (1, v)).1 : ℂ) := fun t v ↦
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts G g G_0) (t, v))
  have hL0 : ∀ v, L (0, v) = 0 := fun v ↦ Complex.isCoveringMap_exp.liftHomotopy_zero G g G_0 v
  -- at a marked point the lift stays `0`
  have hmark : ∀ q : Icc (-1 : ℝ) 1,
      ((1 : Circle), q) ∈ (starMarks : Set (Circle × Icc (-1 : ℝ) 1)) → L (1, q) = 0 := by
    intro q hq
    have key : ∀ t : unitInterval, ∃ n : ℤ, L (t, q) = n * (2 * π * Complex.I) := by
      intro t
      refine Complex.exp_eq_one_iff.1 ?_
      rw [hL, hfix t _ hq]
      rfl
    have him : ∀ (t : unitInterval) (n : ℤ), L (t, q) = n * (2 * π * Complex.I) →
        (L (t, q)).im / (2 * π) = n := by
      intro t n hn
      have h1 : (L (t, q)).im = n * (2 * π) := by rw [hn]; simp
      rw [h1, mul_div_assoc, div_self (by positivity), mul_one]
    have hcont : Continuous fun t : unitInterval ↦ (L (t, q)).im / (2 * π) :=
      (Complex.continuous_im.comp
        (L.continuous.comp (continuous_id.prodMk continuous_const))).div_const _
    have hconst := const_of_int_valued (Z := univ) isPreconnected_univ
      hcont.continuousOn (fun t _ ↦ (key t).imp fun n hn ↦ him t n hn)
      (mem_univ (1 : unitInterval)) (mem_univ (0 : unitInterval))
    obtain ⟨n, hn⟩ := key 1
    have hn0 : (n : ℝ) = 0 := by
      have h1 := him 1 n hn
      have h2 : (L ((0 : unitInterval), q)).im / (2 * π) = 0 := by rw [hL0]; simp
      rw [← h1]
      exact hconst.trans h2
    rw [hn, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, hn0]
    simp
  -- the function that vanishes where the moved base interval meets `T(1, 1)`
  let ψ : Icc (-1 : ℝ) 1 → ℝ := fun v ↦ (L (1, v)).im - π * ((h 1 (1, v)).2 : ℝ)
  have hψ : Continuous ψ :=
    (Complex.continuous_im.comp (L.continuous.comp (continuous_const.prodMk continuous_id))).sub
      (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp
        ((h 1).continuous.comp (continuous_const.prodMk continuous_id)))))
  have hψbot : ψ ⊥ = π := by
    show (L (1, ⊥)).im - π * ((h 1 (1, ⊥)).2 : ℝ) = π
    rw [hmark ⊥ hbot, hfix 1 _ hbot]
    simp
  have hψtop : ψ ⊤ = -π := by
    show (L (1, ⊤)).im - π * ((h 1 (1, ⊤)).2 : ℝ) = -π
    rw [hmark ⊤ htop, hfix 1 _ htop]
    simp
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨v, hv⟩ : (0 : ℝ) ∈ range ψ := intermediate_value_univ ⊤ ⊥ hψ
    ⟨by rw [hψtop]; linarith [pi_pos], by rw [hψbot]; exact pi_pos.le⟩
  -- there the moved base interval is on `T(1, 1)`
  set η : ℝ := ((h 1 (1, v)).2 : ℝ) with hη
  have hηmem : η ∈ Icc (-1 : ℝ) 1 := (h 1 (1, v)).2.2
  have him : (L (1, v)).im = π * η := by
    have : (L (1, v)).im - π * η = 0 := hv
    linarith
  have hre : (L (1, v)).re = 0 := by
    have h1 : ‖Complex.exp (L (1, v))‖ = 1 := by
      rw [hL]
      exact Circle.norm_coe _
    rw [Complex.norm_exp] at h1
    exact Real.exp_eq_one_iff _ |>.1 h1
  have hLv : L (1, v) = ((π * η : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [hre]; simp
    · rw [him]; simp
  have hs : (η + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hηmem.1], by linarith [hηmem.2]⟩
  have hpt : h 1 (1, v) = twistPath ((η + 1) / 2) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((h 1 (1, v)).1 : ℂ) = (Circle.exp (π + 2 * π * ((η + 1) / 2)) : ℂ)
      rw [← hL, hLv, show π + 2 * π * ((η + 1) / 2) = π * η + 2 * π by ring, Circle.exp_add,
        Circle.exp_two_pi, mul_one, Circle.coe_exp]
    · rw [twistPath_snd hs]
      refine Subtype.ext ?_
      show η = 2 * ((η + 1) / 2) - 1
      ring
  have hmem : h 1 (1, v) ∈ h 1 '' (⋃ c, annulusArc.path c '' dom c) := by
    rw [himg, hpt]
    exact mem_iUnion.2 ⟨.inl ⟨0, Nat.one_pos⟩, (η + 1) / 2, hs, rfl⟩
  obtain ⟨x, hx, hxe⟩ := hmem
  rw [(h 1).injective hxe] at hx
  obtain ⟨c, s, -, hse⟩ := mem_iUnion.1 hx
  rcases c with i | i
  swap
  · exact i.elim0
  exact exp_pi_ne_one (congrArg Prod.fst hse)

/-- The arcs `T(1, 0)` and `T(1, 1)` of the marked annulus are different reduced multi-curves:
twisting an arc once around the annulus changes its class, because the isotopies fix the marked
points on the boundary. -/
theorem mk_annulusArc_ne_mk_twistArc :
    ReducedMultiCurve.mk annulusArc annulusArc_reduced ≠
      ReducedMultiCurve.mk twistArc twistArc_reduced :=
  fun h ↦ not_isotopicRel_annulusArc_twistArc ((mk_eq_mk_iff _ _).1 h)

end Twist

end DehnThurston.Sanity

namespace DehnThurston.Sanity

open scoped Manifold

/-- A doubly wound circle is no component of a curve system: components are simple. -/
theorem not_exists_doubleLoop :
    ¬ ∃ (D : SimpleCurveSystem (𝓡 1) Circle ∅) (j : Fin D.nL),
      ∀ s, D.path (.inr j) s = Circle.exp (4 * π * s) := by
  rintro ⟨D, j, h⟩
  have he : D.path (.inr j) 0 = D.path (.inr j) (1 / 2) := by
    rw [h, h, mul_zero, Circle.exp_zero, show 4 * π * (1 / 2) = 2 * π by ring, Circle.exp_two_pi]
  have := congrArg Prod.snd (D.injective (.inr j, 0) (.inr j, 1 / 2) ⟨le_rfl, zero_lt_one⟩
    ⟨by norm_num, by norm_num⟩ he)
  norm_num at this

/-- A surface without boundary carries no arcs, arcs being properly embedded. -/
theorem nA_eq_zero_of_circle (D : SimpleCurveSystem (𝓡 1) Circle ∅) : D.nA = 0 := by
  by_contra h
  have hm := (D.end_mem ⟨0, Nat.pos_of_ne_zero h⟩ 0 (Or.inl rfl)).1.1
  rwa [ModelWithCorners.Boundaryless.boundary_eq_empty] at hm

/-- `Y` meets `∂P` exactly in its three feet `4i`, `-1`, `1`, the points at angle `0` of the three
boundary circles. -/
theorem pantsY_inter_frontier :
    pantsY ∩ frontier pants = {4 * Complex.I, -1, 1} ∧
      ∀ k, pantsCircle k (![4, 1, 1] k) 0 ∈ pantsY := by
  rw [pantsY_eq]
  refine ⟨?_, fun k => ?_⟩
  · ext z
    rw [mem_inter_iff, CollaredPants.mem_frontier_pants]
    constructor
    · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩, hP, hd⟩
      · have hb1 : b = 1 := by
          rcases hd with h | h | h
          · simp [abs_of_nonneg hb] at h
            linarith
          · exfalso
            have := Complex.abs_re_le_norm (a • (0 : ℂ) + b • (4 * Complex.I) - -2)
            rw [h] at this
            norm_num at this
          · exfalso
            have := Complex.abs_re_le_norm (a • (0 : ℂ) + b • (4 * Complex.I) - 2)
            rw [h] at this
            norm_num at this
        subst hb1
        simp
      · rcases hd with h | h | h
        · exfalso
          have h4 : ‖a • (-1 : ℂ) + b • (1 : ℂ) - 0‖ ≤ 1 := by
            have e : a • (-1 : ℂ) + b • (1 : ℂ) - 0 = ((b - a : ℝ) : ℂ) := by
              apply Complex.ext <;> simp; ring
            rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
            constructor <;> linarith
          linarith
        · have e : a • (-1 : ℂ) + b • (1 : ℂ) - -2 = ((b - a + 2 : ℝ) : ℂ) := by
            apply Complex.ext <;> simp; ring
          rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h
          obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := ⟨by linarith, by linarith⟩
          simp
        · have e : a • (-1 : ℂ) + b • (1 : ℂ) - 2 = ((b - a - 2 : ℝ) : ℂ) := by
            apply Complex.ext <;> simp; ring
          rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at h
          obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := ⟨by linarith, by linarith⟩
          simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl (right_mem_segment ℝ _ _), feet_mem_pants.1, Or.inl (by simp)⟩
      · exact ⟨Or.inr (left_mem_segment ℝ _ _), feet_mem_pants.2.1,
          Or.inr (Or.inl (by norm_num))⟩
      · exact ⟨Or.inr (right_mem_segment ℝ _ _), feet_mem_pants.2.2,
          Or.inr (Or.inr (by norm_num))⟩
  · fin_cases k
    · refine Or.inl ?_
      have : pantsCircle 0 4 0 = 4 * Complex.I := by
        simp [pantsCircle, Complex.exp_mul_I]
      simpa [this] using right_mem_segment ℝ (0 : ℂ) (4 * Complex.I)
    · refine Or.inr ?_
      have : pantsCircle 1 1 0 = -1 := by simp [pantsCircle]; norm_num
      simpa [this] using left_mem_segment ℝ (-1 : ℂ) 1
    · refine Or.inr ?_
      have : pantsCircle 2 1 0 = 1 := by simp [pantsCircle]; norm_num
      simpa [this] using right_mem_segment ℝ (-1 : ℂ) 1

/-- The three edges of `Y` share the vertex `0`: with each of its points, `Y` contains the
straight path to `0`; so it is connected. -/
theorem pantsY_starConvex : StarConvex ℝ (0 : ℂ) pantsY ∧ IsConnected pantsY := by
  rw [pantsY_eq]
  have h₀ : (0 : ℂ) ∈ segment ℝ (-1 : ℂ) 1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      apply Complex.ext <;> simp⟩
  have h : StarConvex ℝ (0 : ℂ) (segment ℝ 0 (4 * Complex.I) ∪ segment ℝ (-1 : ℂ) 1) :=
    ((convex_segment _ _).starConvex (left_mem_segment ℝ _ _)).union
      ((convex_segment _ _).starConvex h₀)
  exact ⟨h, (StarConvex.isPathConnected h (Or.inl (left_mem_segment ℝ _ _))).isConnected⟩

end DehnThurston.Sanity

namespace DehnThurston.Sanity

section AnnulusDecomposition

/-- The chart of the annulus `S¹ × [-1, 1]` as the one annulus of its decomposition. -/
noncomputable def annulusChart (x : Circle × ℝ) : Circle × Icc (-1 : ℝ) 1 :=
  (x.1, projIcc (-1) 1 (neg_le_self zero_le_one) x.2)

theorem annulusChart_of_mem {x : Circle × ℝ} (hx : x.2 ∈ Icc (-1 : ℝ) 1) :
    annulusChart x = (x.1, ⟨x.2, hx⟩) := Prod.ext rfl (projIcc_of_mem (neg_le_self zero_le_one) hx)

theorem annulusChart_coe (q : Circle × Icc (-1 : ℝ) 1) : annulusChart (q.1, (q.2 : ℝ)) = q := by
  rw [annulusChart_of_mem q.2.2]

theorem annulusChart_image : annulusChart '' univ ×ˢ Icc (-1) 1 = univ :=
  eq_univ_of_forall fun q ↦ ⟨(q.1, (q.2 : ℝ)), ⟨trivial, q.2.2⟩, annulusChart_coe q⟩

/-- The source's decomposition of the annulus: `d = 1`, `s = 0`, one chart and no pants. -/
noncomputable def markedAnnulusDecomposition :
    ParametrizedPantsDecomposition ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (-1 : ℝ) 1) starMarks where
  d := 1
  s := 0
  isConnectedSurface := ⟨by simp, inferInstance,
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have : ConnectedSpace (Icc (-1 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc (by norm_num))
    inferInstance
  ⟩
  annulus _ := annulusChart
  isEmbedding_annulus _ := by
    have hc : Continuous annulusChart := by unfold annulusChart; fun_prop
    have : CompactSpace ↥(univ ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ)) :=
      isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
    refine ((hc.comp continuous_subtype_val).isClosedEmbedding ?_).isEmbedding
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    simp only [Function.comp_apply, annulusChart_of_mem hx.2, annulusChart_of_mem hy.2,
      Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  disjoint_annulus i j hij := absurd (Fin.ext (by omega)) hij
  Pants := Empty
  finite_pants := inferInstance
  leg p := p.elim
  leg_injective q := q.1.elim
  exists_leg_bottom i := ⟨fun ⟨p, _⟩ ↦ p.elim, fun h ↦ absurd h (by simp)⟩
  exists_leg_top _ := Or.inl inferInstance
  inter_boundary i := by
    rw [annulusChart_image, univ_inter, boundary_annulus]
    ext ⟨z, q⟩
    constructor
    · rintro ⟨-, rfl | rfl⟩
      · exact ⟨(z, -1), ⟨trivial, Or.inl ⟨rfl, by simp⟩⟩,
          by rw [annulusChart_of_mem ⟨le_rfl, by norm_num⟩]; rfl⟩
      · exact ⟨(z, 1), ⟨trivial, Or.inr ⟨rfl, inferInstance⟩⟩,
          by rw [annulusChart_of_mem ⟨by norm_num, le_rfl⟩]; rfl⟩
    · rintro ⟨⟨w, h⟩, ⟨-, hh⟩, e⟩
      rcases hh with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [annulusChart_of_mem ⟨le_rfl, by norm_num⟩] at e
        exact ⟨trivial, Or.inl (congrArg Prod.snd e).symm⟩
      · rw [annulusChart_of_mem ⟨by norm_num, le_rfl⟩] at e
        exact ⟨trivial, Or.inr (congrArg Prod.snd e).symm⟩
  boundary_subset x _ := mem_iUnion.2 ⟨0, annulusChart_image ▸ mem_univ x⟩
  subset_boundary := by
    rw [boundary_annulus]
    intro x hx
    simp only [starMarks, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  base_mem i h hh _ := by
    rcases hh with rfl | rfl
    · rw [annulusChart_of_mem ⟨le_rfl, by norm_num⟩]; simp [starMarks]; left; rfl
    · rw [annulusChart_of_mem ⟨by norm_num, le_rfl⟩]; simp [starMarks]; right; rfl
  chart p := p.elim
  isEmbedding_chart p := p.elim
  chart_boundary p := p.elim
  inter_annulus p := p.elim
  disjoint_chart p _ _ := p.elim
  cover := by
    refine eq_univ_of_forall fun x ↦ Or.inl (mem_iUnion.2 ⟨0, ?_⟩)
    rw [annulusChart_image]
    trivial

/-- A set that the coordinates carry onto `T(n, t)` is in standard position with these numbers. -/
theorem inStandardPosition_markedAnnulus {Y : Set (Circle × Icc (-1 : ℝ) 1)} {n : ℕ} {t : ℤ}
    (hn : n ≠ 0)
    (hY : (fun p : Circle × Icc (-1 : ℝ) 1 ↦ (p.1, (p.2 : ℝ))) '' Y = annulusDiagram n t) :
    markedAnnulusDecomposition.InStandardPosition Y (fun _ ↦ n) (fun _ ↦ t) := by
  refine ⟨fun i ↦ ⟨fun h ↦ absurd h hn, ?_⟩, fun p ↦ p.elim⟩
  show Y ∩ annulusChart '' univ ×ˢ Icc (-1) 1 = annulusChart '' annulusDiagram n t
  rw [annulusChart_image, inter_univ, ← hY, image_image]
  exact (image_id' Y).symm.trans (image_congr fun q _ ↦ (annulusChart_coe q).symm)

/-- The two arcs of the marked annulus are in standard position, as `T(1, 0)` and `T(1, 1)`. -/
theorem inStandardPosition_annulus_arcs :
    markedAnnulusDecomposition.InStandardPosition (⋃ c, annulusArc.path c '' dom c)
        (fun _ ↦ 1) (fun _ ↦ 0) ∧
      markedAnnulusDecomposition.InStandardPosition (⋃ c, twistArc.path c '' dom c)
        (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨inStandardPosition_markedAnnulus one_ne_zero annulusArc_support,
    inStandardPosition_markedAnnulus one_ne_zero twistArc_support⟩

/-- The annulus is decomposed without pants. -/
theorem exists_decomposition_annulus_isEmpty_pants :
    ∃ P : ParametrizedPantsDecomposition ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (-1 : ℝ) 1) starMarks,
      IsEmpty P.Pants :=
  ⟨markedAnnulusDecomposition, inferInstanceAs (IsEmpty Empty)⟩

end AnnulusDecomposition

end DehnThurston.Sanity
