/-
Tests for integral and weakly integral fusion rings.
-/
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Published3.FusionRing.Integral
import Canon.RingTheory.FrobeniusPerronDim.Sanity
import Canon.RingTheory.ZPlusRing.Sanity
import Canon.TensorCat.Integral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for integral and weakly integral fusion rings

* The group ring of a finite group and the representation ring of the symmetric group on three
  letters are integral; the Ising ring is weakly integral and not integral; the Yang–Lee ring is
  not weakly integral; the ring of `2 × 2` matrices is not a fusion ring, hence neither.
* A fusion ring is integral exactly when the dimensions of its basis elements are integers, and an
  integral fusion ring is weakly integral.
* Lemma 3.5.6 of the source: if the dimension of a sum of two elements with non-negative coordinates
  is an integer, then so are their dimensions.  Hence in a weakly integral fusion ring the squares
  of the dimensions of the basis elements are integers.
* The Grothendieck ring of a fusion category is integral or weakly integral exactly when the
  category is.
-/

namespace Published3.FusionRingIntegralSanity

open Module ZPlusRingB FrobeniusPerronDimSanity

/-! ### Properties -/

section Properties

variable {ι A : Type*} [Ring A] {b : Basis ι ℤ A}

/-- A fusion ring is integral exactly when its basis elements have integers as dimensions. -/
theorem isIntegralFusionRing_iff_basis (hb : IsFusionRing b) :
    IsIntegralFusionRing b ↔ ∀ i, ∃ n : ℤ, FPdim b (b i) = n := by
  refine ⟨fun h i => h.2 _, fun h => ⟨hb, fun x => ?_⟩⟩
  choose n hn using h
  refine ⟨(b.repr x).sum fun i c => c * n i, ?_⟩
  rw [FrobeniusPerronDimSanity.FPdim_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ZPlusRingB.FPdim_basis, hn, Int.cast_mul]

/-- An integral fusion ring is weakly integral. -/
theorem isWeaklyIntegral_of_isIntegral (h : IsIntegralFusionRing b) :
    IsWeaklyIntegralFusionRing b := by
  have := h.1.2.2
  cases nonempty_fintype ι
  choose n hn using fun i => h.2 (b i)
  refine ⟨h.1, ∑ i, n i ^ 2, ?_⟩
  rw [FPdimRing_eq_sum]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [hn]

/-- In a fusion ring the dimension of an element with non-negative coordinates is at least the
absolute value of each of its algebraic conjugates. -/
theorem norm_le_FPdim (hb : IsFusionRing b) {x : A} (hx : ∀ i, 0 ≤ b.repr x i) {z : ℂ}
    (hz : Polynomial.aeval z (minpoly ℤ (FPdim b x)) = 0) : ‖z‖ ≤ FPdim b x := by
  classical
  have := hb.2.2
  have := FusionRing.nonempty hb
  cases nonempty_fintype ι
  rw [ZPlusRingB.FPdim_eq_perronEigenvalue b (FusionRing.isZPlusBasis hb)
    (isTransitive_of_isFusionRing b hb) hx] at hz ⊢
  refine norm_le_perronEigenvalue_of_aeval_minpoly b x (fun k j => ?_) hz
  rw [Algebra.leftMulMatrix_eq_repr_mul, ← b.sum_repr x, Finset.sum_mul, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [smul_mul_assoc, map_zsmul]
  exact mul_nonneg (hx i) (FusionRing.isZPlusBasis hb i j k)

/-- A real algebraic integer `a` is an integer if, for some integer `n`, the conjugates of `a` have
absolute value at most `a` and those of `n - a` have absolute value at most `n - a`. -/
theorem exists_int_eq_of_conjugates {a : ℝ} (ha : IsIntegral ℤ a) (n : ℤ)
    (h1 : ∀ z : ℂ, Polynomial.aeval z (minpoly ℤ a) = 0 → ‖z‖ ≤ a)
    (h2 : ∀ z : ℂ, Polynomial.aeval z (minpoly ℤ ((n : ℝ) - a)) = 0 → ‖z‖ ≤ n - a) :
    ∃ m : ℤ, a = m := by
  have hroot : ∀ z : ℂ, Polynomial.aeval z (minpoly ℤ a) = 0 → z = a := fun z hz => by
    have hdvd : minpoly ℤ a ∣ (minpoly ℤ ((n : ℝ) - a)).comp (Polynomial.C n - Polynomial.X) :=
      minpoly.isIntegrallyClosed_dvd ha (by
        rw [Polynomial.aeval_comp]
        simp)
    obtain ⟨q, hq⟩ := hdvd
    have hz' : Polynomial.aeval ((n : ℂ) - z) (minpoly ℤ ((n : ℝ) - a)) = 0 := by
      have := congrArg (Polynomial.aeval z) hq
      rw [map_mul, hz, zero_mul, Polynomial.aeval_comp] at this
      simpa using this
    have hz1 := h1 z hz
    have hz2 := h2 _ hz'
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hre' : ((n : ℂ) - z).re ≤ ‖(n : ℂ) - z‖ := Complex.re_le_norm _
    have hre'' : ((n : ℂ) - z).re = n - z.re := by simp
    have hnorm : z.re = ‖z‖ := by linarith
    have hzre : z.re = a := by linarith
    have him : z.im = 0 := by
      have := Complex.sq_norm z
      rw [← hnorm, Complex.normSq_apply] at this
      nlinarith
    exact Complex.ext hzre (by simpa using him)
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha
  have hcard := Polynomial.card_rootSet_eq_natDegree
    (minpoly.irreducible (ha.tower_top (A := ℚ))).separable
    (IsAlgClosed.splits ((minpoly ℚ a).map (algebraMap ℚ ℂ)))
  have hsub : Subsingleton ((minpoly ℚ a).rootSet ℂ) := ⟨fun z w => Subtype.ext <| by
    have key : ∀ z ∈ (minpoly ℚ a).rootSet ℂ, z = a := fun z hz => hroot z <| by
      have := Polynomial.aeval_eq_zero_of_mem_rootSet hz
      rwa [hmap, Polynomial.aeval_map_algebraMap] at this
    rw [key z z.2, key w w.2]⟩
  have hdeg : (minpoly ℤ a).natDegree = 1 := by
    have hle := Fintype.card_le_one_iff_subsingleton.2 hsub
    rw [hcard, hmap, (minpoly.monic ha).natDegree_map] at hle
    exact le_antisymm hle (minpoly.natDegree_pos ha)
  obtain ⟨m, hm⟩ := minpoly.natDegree_eq_one_iff.1 hdeg
  exact ⟨m, hm.symm⟩

/-- Lemma 3.5.6 of the source: if `x` and `y` have non-negative coordinates in the basis of a
fusion ring and the dimension of `x + y` is an integer, then so is that of `x`. -/
theorem exists_int_eq_FPdim_of_add (hb : IsFusionRing b) {x y : A} (hx : ∀ i, 0 ≤ b.repr x i)
    (hy : ∀ i, 0 ≤ b.repr y i) {n : ℤ} (hn : FPdim b (x + y) = n) : ∃ m : ℤ, FPdim b x = m := by
  have := hb.2.2
  have := FusionRing.nonempty hb
  have hy' : (n : ℝ) - FPdim b x = FPdim b y := by rw [← hn, map_add, add_sub_cancel_left]
  refine exists_int_eq_of_conjugates (ZPlusRingB.isIntegral_FPdim b (FusionRing.isZPlusBasis hb)
    (isTransitive_of_isFusionRing b hb) x) n (fun z => norm_le_FPdim hb hx) ?_
  rw [hy']
  exact fun z => norm_le_FPdim hb hy

/-- In a weakly integral fusion ring the square of the dimension of a basis element is an integer,
the first step of Proposition 3.5.7 of the source. -/
theorem exists_int_eq_FPdim_sq (h : IsWeaklyIntegralFusionRing b) (i : ι) :
    ∃ m : ℤ, FPdim b (b i) ^ 2 = m := by
  classical
  have hb := h.1
  have := hb.2.2
  cases nonempty_fintype ι
  obtain ⟨i₀, h1⟩ := hb.2.1
  obtain ⟨-, star, hinv, hanti, hτ, -⟩ := hb.1
  have hdim : ∀ j, FPdim b (b j * b (star j)) = FPdim b (b j) ^ 2 := fun j => by
    rw [FusionRing.FPdim_mul hb, FusionRing.FPdim_star hb star hinv hanti hτ, sq]
  obtain ⟨n, hn⟩ := h.2
  rw [← hdim]
  refine exists_int_eq_FPdim_of_add hb (y := ∑ j ∈ Finset.univ.erase i, b j * b (star j))
    (FusionRing.isZPlusBasis hb _ _) (fun k => ?_) (n := n) ?_
  · rw [map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun j _ => FusionRing.isZPlusBasis hb _ _ _
  · rw [Finset.add_sum_erase _ (fun j => b j * b (star j)) (Finset.mem_univ i), map_sum, ← hn,
      FPdimRing_eq_sum]
    exact Finset.sum_congr rfl fun j _ => hdim j

end Properties

/-! ### Examples -/

section Examples

/-- The group ring of a finite group is an integral fusion ring: all its basis elements have
dimension `1`. -/
theorem isIntegralFusionRing_groupRing (G : Type*) [Group G] [Finite G] :
    IsIntegralFusionRing (MonoidAlgebra.basis G ℤ) :=
  (isIntegralFusionRing_iff_basis ((ZPlusRingSanity.isFusionRing_groupRing_iff G).2 ‹_›)).2
    fun g => ⟨1, by rw [FPdim_groupRing, Int.cast_one]⟩

/-- The group ring of an infinite group is not an integral fusion ring: it is not a fusion ring. -/
theorem not_isIntegralFusionRing_groupRing (G : Type*) [Group G] [Infinite G] :
    ¬ IsIntegralFusionRing (MonoidAlgebra.basis G ℤ) := fun h =>
  not_finite_iff_infinite.2 ‹_› ((ZPlusRingSanity.isFusionRing_groupRing_iff G).1 h.1)

/-- The representation ring of the symmetric group on three letters is an integral fusion ring: its
basis elements have the dimensions `1, 1, 2`. -/
theorem isIntegralFusionRing_repS3 : IsIntegralFusionRing StructureConstants.repS3.basis := by
  refine (isIntegralFusionRing_iff_basis ⟨StructureConstants.repS3.isBasedRing_basis id (by decide)
    (by decide) (by decide) (by decide) (by decide), ⟨0, StructureConstants.repS3_basis_zero⟩,
    inferInstance⟩).2 fun i => ?_
  fin_cases i
  · exact ⟨1, FPdim_repS3.1.trans Int.cast_one.symm⟩
  · exact ⟨1, FPdim_repS3.2.1.trans Int.cast_one.symm⟩
  · exact ⟨2, FPdim_repS3.2.2.trans (Int.cast_ofNat 2).symm⟩

/-- The Ising ring is weakly integral: it has dimension `4`. -/
theorem isWeaklyIntegral_ising : IsWeaklyIntegralFusionRing StructureConstants.ising.basis :=
  ⟨⟨StructureConstants.ising.isBasedRing_basis id (by decide) (by decide) (by decide)
    (by decide) (by decide), ⟨0, StructureConstants.ising_basis_zero⟩, inferInstance⟩, 4,
    FPdimRing_ising.trans (Int.cast_ofNat 4).symm⟩

/-- The Ising ring is not integral: its basis element `V` has dimension `√2`. -/
theorem not_isIntegral_ising : ¬ IsIntegralFusionRing StructureConstants.ising.basis := by
  intro h
  obtain ⟨n, hn⟩ := h.2 (StructureConstants.ising.basis 2)
  rw [FPdim_ising.2.2] at hn
  exact irrational_sqrt_two ⟨n, by rw [hn, Rat.cast_intCast]⟩

/-- The Yang–Lee ring is not weakly integral: its dimension is `(5 + √5) / 2`. -/
theorem not_isWeaklyIntegral_yangLee :
    ¬ IsWeaklyIntegralFusionRing (QuadraticAlgebra.basis (1 : ℤ) 1) := by
  rintro ⟨-, n, hn⟩
  rw [FPdimRing_yangLee] at hn
  have h5 : Irrational √5 := by simpa using (show Nat.Prime 5 by norm_num).irrational_sqrt
  exact h5 ⟨2 * n - 5, by push_cast; linarith⟩

end Examples

/-! ### Fusion categories -/

section FusionCategory

open CategoryTheory MonoidalCategory TensorCat

universe w v u

/-- The Grothendieck ring of a fusion category, with its basis of the classes of the simple objects,
is weakly integral exactly when the category is, and integral exactly when the category is. -/
theorem exists_basis_grothendieckRing (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C), (∀ a, b a = GrothendieckRing.mk a.out) ∧
      (IsWeaklyIntegralFusionRing b ↔ IsWeaklyIntegral k C) ∧
      (IsIntegralFusionRing b ↔ TensorCat.IsIntegral k C) := by
  obtain ⟨b, hb', hb, -, -⟩ := GrothendieckRing.exists_basis_isTransitiveZPlusRing k (C := C)
  have hF : IsFusionRing b := GrothendieckRing.isFusionRing_of_range_eq k b hb
  have hd (X : C) : TensorCat.FPdim X = ZPlusRingB.FPdim b (GrothendieckRing.mk X) :=
    GrothendieckRing.perronEigenvalue_mk_eq_FPdim k b hb X
  have hR : FPdimCat k C = FPdimRing b := finsum_congr fun a => by rw [hd, hb']
  refine ⟨b, hb', ⟨fun h => ⟨inferInstance, hR ▸ h.2⟩, fun ⟨_, h⟩ => ⟨hF, hR ▸ h⟩⟩,
    fun h => ⟨inferInstance, fun X => hd X ▸ h.2 _⟩, fun ⟨_, h⟩ =>
      (isIntegralFusionRing_iff_basis hF).2 fun a => ?_⟩
  rw [hb', ← hd]
  exact h _

end FusionCategory

end Published3.FusionRingIntegralSanity
