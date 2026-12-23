import Canon.QHolonomic.EssentialEquality
import Canon.QHolonomic.MEssentialEquality
import Canon.APolynomial
import Canon.Lemmas.AlgebraicSet.PurePart
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto

/-!
# Tests for essential equality of plane algebraic sets

The relation is reflexive and transitive, sees a set only through its Zariski closure, and ignores
finite sets, the whole plane and lines `M = a` added to the first set. The zero sets of the
trefoil polynomials `(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)` and `(L - 1) (L M ^ 6 + 1)` are
essentially equal in this order but not in the other, and a line `L = 1` is not essentially
empty. The deformation variety of a group with two peripheral elements is essentially equal to the
zero set of its A-polynomial.
-/

namespace QHolonomic

open MvPolynomial

/-- Essential equality is reflexive. -/
theorem isEssentiallyEqual_refl (V : Set (Fin 2 → ℂ)) : IsEssentiallyEqual V V :=
  ⟨∅, by simp⟩

/-- Essential equality is transitive. -/
theorem isEssentiallyEqual_trans {U V W : Set (Fin 2 → ℂ)} (h₁ : IsEssentiallyEqual U V)
    (h₂ : IsEssentiallyEqual V W) : IsEssentiallyEqual U W := by
  classical
  obtain ⟨S, hS⟩ := h₁
  obtain ⟨T, hT⟩ := h₂
  refine ⟨T ∪ S, ?_⟩
  rw [hS, hT, Set.union_assoc]
  congr 1
  ext p
  simp

/-- Essential equality sees the first set only through its Zariski closure. -/
theorem isEssentiallyEqual_closure_left {V W : Set (Fin 2 → ℂ)} :
    IsEssentiallyEqual (zeroLocus ℂ (vanishingIdeal ℂ V)) W ↔ IsEssentiallyEqual V W := by
  simp only [IsEssentiallyEqual, purePart_zeroLocus_vanishingIdeal]

/-- Essential equality sees the second set only through its Zariski closure. -/
theorem isEssentiallyEqual_closure_right {V W : Set (Fin 2 → ℂ)} :
    IsEssentiallyEqual V (zeroLocus ℂ (vanishingIdeal ℂ W)) ↔ IsEssentiallyEqual V W := by
  simp only [IsEssentiallyEqual, purePart_zeroLocus_vanishingIdeal]

/-- Finitely many points added to a set do not matter. -/
theorem isEssentiallyEqual_union_finite (V : Set (Fin 2 → ℂ)) {F : Set (Fin 2 → ℂ)}
    (hF : F.Finite) : IsEssentiallyEqual (V ∪ F) V ∧ IsEssentiallyEqual V (V ∪ F) := by
  constructor <;> exact ⟨∅, by rw [purePart_union_finite one_ne_zero V hF]; simp⟩

/-- The Zariski closure of a plane set `V` is the union `V₀ ∪ V₁ ∪ V₂` of its parts of pure
dimension zero, one and two, which are pairwise disjoint, and `V` is essentially equal to its
part `V₁` of dimension one, in either order: essential equality only sees `V₁`. -/
theorem isEssentiallyEqual_purePart_one (V : Set (Fin 2 → ℂ)) :
    zeroLocus ℂ (vanishingIdeal ℂ V) = purePart ℂ 0 V ∪ purePart ℂ 1 V ∪ purePart ℂ 2 V ∧
      (∀ d e : ℕ, d ≠ e → Disjoint (purePart ℂ d V) (purePart ℂ e V)) ∧
      IsEssentiallyEqual V (purePart ℂ 1 V) ∧ IsEssentiallyEqual (purePart ℂ 1 V) V := by
  obtain ⟨f, hf, h⟩ := exists_purePart_one_eq_zeroLocus_span_singleton (K := ℂ) V
  have h1 : purePart ℂ 1 (purePart ℂ 1 V) = purePart ℂ 1 V := by
    rw [h, purePart_one_zeroLocus_span_singleton hf]
  exact ⟨zeroLocus_vanishingIdeal_eq_union_purePart V,
    fun d e hde => disjoint_purePart_fin_two V hde,
    ⟨∅, by rw [h1]; simp⟩, ⟨∅, by rw [h1]; simp⟩⟩

/-- The whole plane has no component of dimension one: it is essentially empty. -/
theorem isEssentiallyEqual_univ_empty : IsEssentiallyEqual Set.univ ∅ :=
  ⟨∅, by rw [purePart_univ_of_ne_two (by norm_num), purePart_empty]; simp⟩

/-- For two plane curves, essential equality says that the first curve is the second together
with finitely many lines `M = a`. -/
theorem isEssentiallyEqual_zeroLocus_iff {f g : MvPolynomial (Fin 2) ℂ} (hf : f ≠ 0)
    (hg : g ≠ 0) :
    IsEssentiallyEqual (zeroLocus ℂ (Ideal.span {f})) (zeroLocus ℂ (Ideal.span {g})) ↔
      ∃ S : Finset ℂ,
        zeroLocus ℂ (Ideal.span {f}) = zeroLocus ℂ (Ideal.span {g}) ∪ {p | p 1 ∈ S} := by
  simp only [IsEssentiallyEqual, purePart_one_zeroLocus_span_singleton hf,
    purePart_one_zeroLocus_span_singleton hg]

/-- The value at a point of a polynomial in the variable `M = X 1` alone. -/
theorem eval_aeval_X_one (a : Polynomial ℂ) (p : Fin 2 → ℂ) :
    eval p (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) a) = Polynomial.eval (p 1) a := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, eval_X]
  have h : (eval p).comp (algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) = RingHom.id ℂ := by
    ext z
    simp
  rw [h, Polynomial.eval₂_id]

/-- A factor depending on `M` alone may be dropped from the first curve: if `f = a(M) * g` with
`a ≠ 0`, the zero set of `f` is essentially equal to the zero set of `g`. -/
theorem isEssentiallyEqual_of_eq_mul {f g : MvPolynomial (Fin 2) ℂ} {a : Polynomial ℂ}
    (ha : a ≠ 0) (hg : g ≠ 0) (h : f = Polynomial.aeval (X 1) a * g) :
    IsEssentiallyEqual (zeroLocus ℂ (Ideal.span {f})) (zeroLocus ℂ (Ideal.span {g})) := by
  classical
  have ha' : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) a ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset a.roots.toFinset
    have h1 := congrArg (eval (fun _ : Fin 2 => y)) h0
    rw [eval_aeval_X_one, map_zero] at h1
    exact hy (by simpa [Polynomial.mem_roots ha] using h1)
  have hf : f ≠ 0 := h ▸ mul_ne_zero ha' hg
  rw [isEssentiallyEqual_zeroLocus_iff hf hg]
  refine ⟨a.roots.toFinset, ?_⟩
  rw [h, zeroLocus_span_mul, Set.union_comm]
  congr 1
  ext p
  simp [zeroLocus_span, eval_aeval_X_one, Polynomial.mem_roots ha]

/-- The zero set of `(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)`, Lê's value of the recurrence polynomial
of the right-handed trefoil at `t = -1`, is a plane curve. -/
theorem trefoil_recurrence_curve :
    {p : Fin 2 → ℂ | (p 1 ^ 4 - 1) * (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} =
      zeroLocus ℂ (Ideal.span
        {((X 1 ^ 4 - 1) * (X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℂ)}) ∧
    ((X 1 ^ 4 - 1) * (X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  constructor
  · ext p
    simp [zeroLocus_span]
  · intro h
    have h1 := congrArg (eval (fun _ => (2 : ℂ))) h
    norm_num at h1

/-- The zero set of `(L - 1) (L M ^ 6 + 1)`, the A-polynomial of the trefoil with its factor
`L - 1`, is a plane curve. -/
theorem trefoil_deformation_curve :
    {p : Fin 2 → ℂ | (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} =
      zeroLocus ℂ (Ideal.span
        {((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℂ)}) ∧
    ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  constructor
  · ext p
    simp [zeroLocus_span]
  · intro h
    have h1 := congrArg (eval (fun _ => (2 : ℂ))) h
    norm_num at h1

/-- The trefoil: the zero set of `(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)` is essentially equal to the
zero set of `(L - 1) (L M ^ 6 + 1)`; the extra lines are the four lines `M ^ 4 = 1`. -/
theorem isEssentiallyEqual_trefoil :
    IsEssentiallyEqual {p : Fin 2 → ℂ | (p 1 ^ 4 - 1) * (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0}
      {p : Fin 2 → ℂ | (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} := by
  classical
  refine ⟨{1, -1, Complex.I, -Complex.I}, ?_⟩
  have hV : purePart ℂ 1 {p : Fin 2 → ℂ | (p 1 ^ 4 - 1) * (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} =
      {p : Fin 2 → ℂ | (p 1 ^ 4 - 1) * (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} := by
    rw [trefoil_recurrence_curve.1]
    exact purePart_one_zeroLocus_span_singleton trefoil_recurrence_curve.2
  have hW : purePart ℂ 1 {p : Fin 2 → ℂ | (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} =
      {p : Fin 2 → ℂ | (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} := by
    rw [trefoil_deformation_curve.1]
    exact purePart_one_zeroLocus_span_singleton trefoil_deformation_curve.2
  rw [hV, hW]
  ext p
  have h4 : p 1 ^ 4 - 1 = (p 1 - 1) * (p 1 + 1) * (p 1 - Complex.I) * (p 1 + Complex.I) := by
    linear_combination (p 1 ^ 2 - 1) * Complex.I_sq
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
  rw [h4]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- Essential equality is not symmetric: the zero set of `(L - 1) (L M ^ 6 + 1)` is not the zero
set of `(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)` together with lines, since it does not contain the
point `(2, 1)` of the line `M = 1`. -/
theorem not_isEssentiallyEqual_trefoil_symm :
    ¬ IsEssentiallyEqual {p : Fin 2 → ℂ | (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0}
      {p : Fin 2 → ℂ | (p 1 ^ 4 - 1) * (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} := by
  rintro ⟨S, hS⟩
  have hV : purePart ℂ 1 {p : Fin 2 → ℂ | (p 1 ^ 4 - 1) * (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} =
      {p : Fin 2 → ℂ | (p 1 ^ 4 - 1) * (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} := by
    rw [trefoil_recurrence_curve.1]
    exact purePart_one_zeroLocus_span_singleton trefoil_recurrence_curve.2
  have hW : purePart ℂ 1 {p : Fin 2 → ℂ | (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} =
      {p : Fin 2 → ℂ | (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} := by
    rw [trefoil_deformation_curve.1]
    exact purePart_one_zeroLocus_span_singleton trefoil_deformation_curve.2
  rw [hV, hW] at hS
  have hp : (![2, 1] : Fin 2 → ℂ) ∈
      {p : Fin 2 → ℂ | (p 1 ^ 4 - 1) * (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} ∪ {p | p 1 ∈ S} :=
    Or.inl (by simp)
  rw [← hS] at hp
  norm_num at hp

/-- A line on which the first coordinate `L` is constant is not essentially empty. -/
theorem not_isEssentiallyEqual_line_empty :
    ¬ IsEssentiallyEqual {p : Fin 2 → ℂ | p 0 = 1} ∅ := by
  rintro ⟨S, hS⟩
  have hset : {p : Fin 2 → ℂ | p 0 = 1} =
      zeroLocus ℂ (Ideal.span {(X 0 - 1 : MvPolynomial (Fin 2) ℂ)}) := by
    ext p
    simp [zeroLocus_span, sub_eq_zero]
  have hne : (X 0 - 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg (eval (fun _ => (2 : ℂ))) h
    norm_num at h1
  rw [purePart_empty, hset, purePart_one_zeroLocus_span_singleton hne, ← hset] at hS
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S
  have hp : (![1, y] : Fin 2 → ℂ) ∈ {p : Fin 2 → ℂ | p 0 = 1} := by simp
  rw [hS] at hp
  simp [hy] at hp

/-- Essentially equal sets have `M`-essentially equal parts of dimension one; these parts are
plane curves, hence algebraic sets. -/
theorem IsEssentiallyEqual.isMEssentiallyEqualSet {V W : Set (Fin 2 → ℂ)}
    (h : IsEssentiallyEqual V W) :
    IsMEssentiallyEqualSet (purePart ℂ 1 V) (purePart ℂ 1 W) := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨f, -, hf⟩ := exists_purePart_one_eq_zeroLocus_span_singleton (K := ℂ) V
  obtain ⟨g, -, hg⟩ := exists_purePart_one_eq_zeroLocus_span_singleton (K := ℂ) W
  exact ⟨⟨_, hf⟩, ⟨_, hg⟩, ∅, S, by rw [hS]; simp⟩

/-- The deformation variety of a group with two peripheral elements, such as a knot group with a
longitude and a meridian, is essentially equal to the plane curve that is the zero set of its
A-polynomial, in either order: the curve is the one-dimensional part of the variety. -/
theorem isEssentiallyEqual_deformationVariety_of_isAPolynomial {G : Type*} [Group G] {ℓ μ : G}
    {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial G ℓ μ A) :
    IsEssentiallyEqual (APolynomial.deformationVariety G ℓ μ)
        (zeroLocus ℂ (Ideal.span {MvPolynomial.map (Int.castRingHom ℂ) A})) ∧
      IsEssentiallyEqual (zeroLocus ℂ (Ideal.span {MvPolynomial.map (Int.castRingHom ℂ) A}))
        (APolynomial.deformationVariety G ℓ μ) := by
  have h1 := purePart_one_zeroLocus_span_singleton (K := ℂ) hA.2.1.ne_zero
  exact ⟨⟨∅, by rw [h1, hA.2.2]; simp⟩, ⟨∅, by rw [h1, hA.2.2]; simp⟩⟩

end QHolonomic
