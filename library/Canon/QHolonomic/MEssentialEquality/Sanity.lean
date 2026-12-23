import Canon.QHolonomic.MEssentialEquality
import Canon.QHolonomic.EssentialEquality
import Canon.AffineVariety.AlgebraicSet
import Canon.Lemmas.AlgebraicSet.PurePart
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Tests for `M`-essential equality

For polynomials: the relation is an equivalence, it is equality up to a nonzero rational function
of `M`, it preserves the degree in `L`, and it holds for the trefoil and unknot polynomials of the
AJ conjecture but not between `L - 1` and `L + 1` or `(L - 1) ^ 2`. For sets: the relation is an
equivalence on the algebraic subsets of the plane, it is agreement away from finitely many lines
`M = c`, it ignores finite sets, it separates the lines `L = 1` and `L = 2`, and it does not hold
for the plane without the origin, which is not algebraic. The two notions are linked through zero
sets, and with Garoufalidis' essential equality of plane sets: `M`-essentially equal polynomials
have essentially equal zero sets when the second polynomial has no factor in `M` alone.
-/

namespace QHolonomic

open Polynomial

section Polynomials

variable {k : Type*} [CommRing k] [IsDomain k]

/-- `M`-essential equality is reflexive. -/
theorem isMEssentiallyEqual_refl (f : k[X][X]) : IsMEssentiallyEqual f f :=
  ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩

/-- `M`-essential equality is symmetric. -/
theorem isMEssentiallyEqual_symm {f g : k[X][X]} (h : IsMEssentiallyEqual f g) :
    IsMEssentiallyEqual g f := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨b, a, hb, ha, h.symm⟩

/-- `M`-essential equality is transitive. -/
theorem isMEssentiallyEqual_trans {f g h : k[X][X]} (hfg : IsMEssentiallyEqual f g)
    (hgh : IsMEssentiallyEqual g h) : IsMEssentiallyEqual f h := by
  obtain ⟨a, b, ha, hb, h1⟩ := hfg
  obtain ⟨c, d, hc, hd, h2⟩ := hgh
  refine ⟨c * a, b * d, mul_ne_zero hc ha, mul_ne_zero hb hd, ?_⟩
  rw [C_mul, C_mul, mul_assoc, h1, mul_left_comm, h2, mul_assoc]

/-- Only the zero polynomial is `M`-essentially equal to zero. -/
theorem isMEssentiallyEqual_zero_right_iff {f : k[X][X]} : IsMEssentiallyEqual f 0 ↔ f = 0 := by
  constructor
  · rintro ⟨a, b, ha, -, h⟩
    rw [mul_zero, mul_eq_zero, C_eq_zero] at h
    exact h.resolve_left ha
  · rintro rfl
    exact isMEssentiallyEqual_refl 0

/-- A nonzero factor depending on `M` alone may be dropped. -/
theorem isMEssentiallyEqual_C_mul {a : k[X]} (ha : a ≠ 0) (f : k[X][X]) :
    IsMEssentiallyEqual (C a * f) f :=
  ⟨1, a, one_ne_zero, ha, by rw [C_1, one_mul]⟩

/-- `M`-essentially equal polynomials have the same degree in `L`. -/
theorem IsMEssentiallyEqual.natDegree_eq {f g : k[X][X]} (h : IsMEssentiallyEqual f g) :
    f.natDegree = g.natDegree := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  rw [← natDegree_C_mul ha, h, natDegree_C_mul hb]

/-- The sources' wording: `f` is `M`-essentially equal to `g` exactly when, as polynomials in `L`
over the field of rational functions of `M`, they differ by a nonzero rational function of `M`;
for `g ≠ 0` this says that the quotient `f / g` is a rational function of `M` alone. -/
theorem isMEssentiallyEqual_iff_ratFunc {f g : k[X][X]} :
    IsMEssentiallyEqual f g ↔ ∃ c : RatFunc k, c ≠ 0 ∧
      f.map (algebraMap k[X] (RatFunc k)) = C c * g.map (algebraMap k[X] (RatFunc k)) := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    have ha' : algebraMap k[X] (RatFunc k) a ≠ 0 := by
      simpa using ha
    have hb' : algebraMap k[X] (RatFunc k) b ≠ 0 := by
      simpa using hb
    refine ⟨algebraMap k[X] (RatFunc k) b / algebraMap k[X] (RatFunc k) a,
      div_ne_zero hb' ha', ?_⟩
    have h' := congrArg (Polynomial.map (algebraMap k[X] (RatFunc k))) h
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C] at h'
    have hCa : (C (algebraMap k[X] (RatFunc k) a) : (RatFunc k)[X]) ≠ 0 := by
      simpa using ha'
    apply mul_left_cancel₀ hCa
    rw [h', ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha']
  · rintro ⟨c, hc, h⟩
    obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) c
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have ha' : algebraMap k[X] (RatFunc k) a ≠ 0 := by
      simpa using ha0
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hc
    refine ⟨a, b, ha0, hb0, ?_⟩
    apply Polynomial.map_injective (algebraMap k[X] (RatFunc k))
      (IsFractionRing.injective k[X] (RatFunc k))
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, h, ← mul_assoc, ← C_mul,
      mul_div_cancel₀ _ ha']

/-- Lê's example: for the right-handed trefoil the recurrence polynomial at `t = -1` is
`(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)`, and it is `M`-essentially equal to `(L - 1) (L M ^ 6 + 1)`,
the A-polynomial of the trefoil with its factor `L - 1`. -/
theorem isMEssentiallyEqual_trefoil :
    IsMEssentiallyEqual (C (X ^ 4 - 1) * (X - 1) * (C (X ^ 6) * X + 1) : ℂ[X][X])
      ((X - 1) * (C (X ^ 6) * X + 1)) := by
  rw [mul_assoc]
  exact isMEssentiallyEqual_C_mul (by simpa using X_pow_sub_C_ne_zero (R := ℂ) (by norm_num) 1) _

/-- The unknot: the polynomial `(M ^ 2 - 1) L - (M ^ 2 - 1)` is `M`-essentially equal to
`L - 1`. -/
theorem isMEssentiallyEqual_unknot :
    IsMEssentiallyEqual (C (X ^ 2 - 1) * X - C (X ^ 2 - 1) : ℂ[X][X]) (X - 1) := by
  rw [← mul_sub_one]
  exact isMEssentiallyEqual_C_mul (by simpa using X_pow_sub_C_ne_zero (R := ℂ) (by norm_num) 1) _

/-- The polynomials `L - 1` and `L + 1` are not `M`-essentially equal. -/
theorem not_isMEssentiallyEqual_sub_one_add_one :
    ¬ IsMEssentiallyEqual (X - 1 : ℂ[X][X]) (X + 1) := by
  rintro ⟨a, b, ha, hb, h⟩
  have h0 := congrArg (fun p : ℂ[X][X] => p.coeff 0) h
  have h1 := congrArg (fun p : ℂ[X][X] => p.coeff 1) h
  simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_zero, coeff_X_one, coeff_one] at h0 h1
  norm_num at h0 h1
  rw [← h1] at h0
  have h2 : (2 : ℂ[X]) * a = 0 := by linear_combination -h0
  exact ha ((mul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- A repeated factor matters: `L - 1` and `(L - 1) ^ 2` are not `M`-essentially equal. -/
theorem not_isMEssentiallyEqual_sub_one_sq :
    ¬ IsMEssentiallyEqual (X - 1 : ℂ[X][X]) ((X - 1) ^ 2) := by
  intro h
  have h1 := h.natDegree_eq
  have h2 : (X - 1 : ℂ[X][X]).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ℂ[X])
  rw [natDegree_pow, h2] at h1
  norm_num at h1

end Polynomials

section Sets

/-- The zero locus of a product of two ideals is the union of their zero loci. -/
theorem zeroLocus_mul_eq_union (I J : Ideal (MvPolynomial (Fin 2) ℂ)) :
    MvPolynomial.zeroLocus ℂ (I * J) =
      MvPolynomial.zeroLocus ℂ I ∪ MvPolynomial.zeroLocus ℂ J := by
  ext x
  simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_union]
  constructor
  · intro h
    by_contra hx
    rw [not_or, not_forall, not_forall] at hx
    obtain ⟨⟨p, hp⟩, q, hq⟩ := hx
    rw [Classical.not_imp] at hp hq
    have h0 := h (p * q) (Ideal.mul_mem_mul hp.1 hq.1)
    rw [map_mul] at h0
    exact mul_ne_zero hp.2 hq.2 h0
  · rintro (h | h) p hp
    · exact h p (Ideal.mul_le_left hp)
    · exact h p (Ideal.mul_le_right hp)

/-- The union of two algebraic sets is algebraic. -/
theorem exists_zeroLocus_union {V W : Set (Fin 2 → ℂ)}
    (hV : ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), V = MvPolynomial.zeroLocus ℂ I)
    (hW : ∃ J : Ideal (MvPolynomial (Fin 2) ℂ), W = MvPolynomial.zeroLocus ℂ J) :
    ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), V ∪ W = MvPolynomial.zeroLocus ℂ I := by
  obtain ⟨I, rfl⟩ := hV
  obtain ⟨J, rfl⟩ := hW
  exact ⟨I * J, (zeroLocus_mul_eq_union I J).symm⟩

/-- The zero set of one polynomial in the coordinates `X 0 = L` and `X 1 = M` is algebraic. -/
theorem exists_zeroLocus_eval (A : MvPolynomial (Fin 2) ℂ) :
    ∃ I : Ideal (MvPolynomial (Fin 2) ℂ),
      {p : Fin 2 → ℂ | MvPolynomial.eval p A = 0} = MvPolynomial.zeroLocus ℂ I :=
  ⟨Ideal.span {A}, by simp [MvPolynomial.zeroLocus_span]⟩

/-- A finite union of lines `M = c` is algebraic: it is the zero set of the product of the
polynomials `M - c`. -/
theorem exists_zeroLocus_lines (S : Finset ℂ) :
    ∃ I : Ideal (MvPolynomial (Fin 2) ℂ),
      {p : Fin 2 → ℂ | p 1 ∈ S} = MvPolynomial.zeroLocus ℂ I := by
  obtain ⟨I, hI⟩ := exists_zeroLocus_eval (∏ c ∈ S, (MvPolynomial.X 1 - MvPolynomial.C c))
  refine ⟨I, ?_⟩
  rw [← hI]
  ext p
  simp only [Set.mem_ofPred_eq, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h
    exact ⟨p 1, h, rfl⟩
  · rintro ⟨c, hc, h⟩
    rwa [h]

/-- A finite set of points of the plane is algebraic. -/
theorem exists_zeroLocus_finite {F : Set (Fin 2 → ℂ)} (hF : F.Finite) :
    ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), F = MvPolynomial.zeroLocus ℂ I := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨⊤, by simp⟩
  | @insert x F hx hF ih =>
    rw [Set.insert_eq]
    refine exists_zeroLocus_union ?_ ih
    refine ⟨Ideal.span {MvPolynomial.X 0 - MvPolynomial.C (x 0),
      MvPolynomial.X 1 - MvPolynomial.C (x 1)}, ?_⟩
    ext p
    simp only [Set.mem_singleton_iff, MvPolynomial.zeroLocus_span, Set.mem_insert_iff,
      forall_eq_or_imp, forall_eq, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1

/-- The plane without the origin is not algebraic: a polynomial that vanishes on it vanishes on
the line `L = M` but for one point, hence at the origin as well. -/
theorem not_exists_zeroLocus_ne_zero :
    ¬ ∃ I : Ideal (MvPolynomial (Fin 2) ℂ),
      {p : Fin 2 → ℂ | p ≠ 0} = MvPolynomial.zeroLocus ℂ I := by
  rintro ⟨I, hI⟩
  have hline : ∀ (f : MvPolynomial (Fin 2) ℂ) (t : ℂ),
      MvPolynomial.aeval (fun _ : Fin 2 => t) f =
        eval t (MvPolynomial.aeval (fun _ : Fin 2 => (X : ℂ[X])) f) := by
    intro f t
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add q r hq hr => simp only [map_add, eval_add, hq, hr]
    | mul_X q i hq => simp only [map_mul, eval_mul, hq, MvPolynomial.aeval_X, eval_X]
  have h0 : (0 : Fin 2 → ℂ) ∈ MvPolynomial.zeroLocus ℂ I := by
    intro f hf
    have hroot : ∀ t : ℂ, t ≠ 0 →
        (MvPolynomial.aeval (fun _ : Fin 2 => (X : ℂ[X])) f).IsRoot t := by
      intro t ht
      have hmem : (fun _ : Fin 2 => t) ∈ {p : Fin 2 → ℂ | p ≠ 0} := fun h =>
        ht (congrFun h 0)
      rw [hI] at hmem
      rw [IsRoot.def, ← hline f t]
      exact hmem f hf
    have hzero : MvPolynomial.aeval (fun _ : Fin 2 => (X : ℂ[X])) f = 0 :=
      eq_zero_of_infinite_isRoot _
        ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => hroot t ht)
    have h := hline f 0
    rw [hzero, eval_zero] at h
    exact h
  rw [← hI] at h0
  exact h0 rfl

/-- `M`-essential equality of algebraic sets is reflexive. -/
theorem isMEssentiallyEqualSet_refl {V : Set (Fin 2 → ℂ)}
    (hV : ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), V = MvPolynomial.zeroLocus ℂ I) :
    IsMEssentiallyEqualSet V V :=
  ⟨hV, hV, ∅, ∅, rfl⟩

/-- `M`-essential equality of sets is symmetric. -/
theorem isMEssentiallyEqualSet_symm {V W : Set (Fin 2 → ℂ)} (h : IsMEssentiallyEqualSet V W) :
    IsMEssentiallyEqualSet W V := by
  obtain ⟨hV, hW, S, T, h⟩ := h
  exact ⟨hW, hV, T, S, h.symm⟩

/-- `M`-essential equality of sets is transitive. -/
theorem isMEssentiallyEqualSet_trans {U V W : Set (Fin 2 → ℂ)}
    (h₁ : IsMEssentiallyEqualSet U V) (h₂ : IsMEssentiallyEqualSet V W) :
    IsMEssentiallyEqualSet U W := by
  classical
  obtain ⟨hU, -, S, T, h⟩ := h₁
  obtain ⟨-, hW, S', T', h'⟩ := h₂
  refine ⟨hU, hW, S ∪ S', T ∪ T', ?_⟩
  ext p
  have hp := Set.ext_iff.1 h p
  have hp' := Set.ext_iff.1 h' p
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hp hp'
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_union]
  tauto

/-- The source's wording: two algebraic subsets of the plane are `M`-essentially equal exactly
when they are the same up to adding finitely many lines `M = c` to each of them. -/
theorem isMEssentiallyEqualSet_iff {V W : Set (Fin 2 → ℂ)}
    (hV : ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), V = MvPolynomial.zeroLocus ℂ I)
    (hW : ∃ J : Ideal (MvPolynomial (Fin 2) ℂ), W = MvPolynomial.zeroLocus ℂ J) :
    IsMEssentiallyEqualSet V W ↔ ∃ S T : Finset ℂ, V ∪ {p | p 1 ∈ S} = W ∪ {p | p 1 ∈ T} :=
  ⟨fun h => h.2.2, fun h => ⟨hV, hW, h⟩⟩

/-- The algebraic sets of the definition are those of the library: `M`-essentially equal sets are
algebraic sets in the sense of `AffineVariety.IsAlgebraicSet`, common zero sets of families of
polynomials, that agree up to finitely many lines `M = c`. -/
theorem isMEssentiallyEqualSet_iff_isAlgebraicSet {V W : Set (Fin 2 → ℂ)} :
    IsMEssentiallyEqualSet V W ↔ AffineVariety.IsAlgebraicSet V ∧
      AffineVariety.IsAlgebraicSet W ∧
      ∃ S T : Finset ℂ, V ∪ {p | p 1 ∈ S} = W ∪ {p | p 1 ∈ T} := by
  have key : ∀ U : Set (Fin 2 → ℂ),
      (∃ I : Ideal (MvPolynomial (Fin 2) ℂ), U = MvPolynomial.zeroLocus ℂ I) ↔
        AffineVariety.IsAlgebraicSet U := by
    intro U
    constructor
    · rintro ⟨I, rfl⟩
      exact ⟨(I : Set (MvPolynomial (Fin 2) ℂ)), rfl⟩
    · rintro ⟨S, rfl⟩
      exact ⟨Ideal.span S, by simp [MvPolynomial.zeroLocus_span]⟩
  rw [IsMEssentiallyEqualSet, key, key]

/-- Two algebraic sets are `M`-essentially equal exactly when they agree away from finitely many
lines `M = c`. -/
theorem isMEssentiallyEqualSet_iff_diff {V W : Set (Fin 2 → ℂ)}
    (hV : ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), V = MvPolynomial.zeroLocus ℂ I)
    (hW : ∃ J : Ideal (MvPolynomial (Fin 2) ℂ), W = MvPolynomial.zeroLocus ℂ J) :
    IsMEssentiallyEqualSet V W ↔
      ∃ S : Finset ℂ, V \ {p | p 1 ∈ S} = W \ {p | p 1 ∈ S} := by
  classical
  rw [isMEssentiallyEqualSet_iff hV hW]
  constructor
  · rintro ⟨S, T, h⟩
    refine ⟨S ∪ T, ?_⟩
    ext p
    have hp := Set.ext_iff.1 h p
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hp
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_union, not_or]
    tauto
  · rintro ⟨S, h⟩
    refine ⟨S, S, ?_⟩
    ext p
    have hp := Set.ext_iff.1 h p
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto

/-- Adding a line `M = c` does not change an algebraic set up to `M`-essential equality. -/
theorem isMEssentiallyEqualSet_union_line {V : Set (Fin 2 → ℂ)}
    (hV : ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), V = MvPolynomial.zeroLocus ℂ I) (c : ℂ) :
    IsMEssentiallyEqualSet (V ∪ {p | p 1 = c}) V := by
  have hline : {p : Fin 2 → ℂ | p 1 = c} = {p | p 1 ∈ ({c} : Finset ℂ)} := by
    ext p
    simp
  refine ⟨hline ▸ exists_zeroLocus_union hV (exists_zeroLocus_lines {c}), hV, ∅, {c}, ?_⟩
  ext p
  simp

/-- A finite union of lines `M = c` is `M`-essentially empty. -/
theorem isMEssentiallyEqualSet_lines_empty (S : Finset ℂ) :
    IsMEssentiallyEqualSet {p : Fin 2 → ℂ | p 1 ∈ S} ∅ := by
  refine ⟨exists_zeroLocus_lines S, ⟨⊤, by simp⟩, ∅, S, ?_⟩
  ext p
  simp

/-- Finitely many points do not matter, since each of them lies on a line `M = c`. -/
theorem isMEssentiallyEqualSet_union_finite {V : Set (Fin 2 → ℂ)}
    (hV : ∃ I : Ideal (MvPolynomial (Fin 2) ℂ), V = MvPolynomial.zeroLocus ℂ I)
    {F : Set (Fin 2 → ℂ)} (hF : F.Finite) : IsMEssentiallyEqualSet (V ∪ F) V := by
  classical
  rw [isMEssentiallyEqualSet_iff_diff (exists_zeroLocus_union hV (exists_zeroLocus_finite hF)) hV]
  refine ⟨hF.toFinset.image (fun p => p 1), ?_⟩
  ext p
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_image,
    Set.Finite.mem_toFinset, not_exists, not_and]
  constructor
  · rintro ⟨hp | hp, h⟩
    · exact ⟨hp, h⟩
    · exact absurd rfl (h p hp)
  · rintro ⟨hp, h⟩
    exact ⟨Or.inl hp, h⟩

/-- The line `L = 1` is not `M`-essentially empty: lines on which `L` is constant count. -/
theorem not_isMEssentiallyEqualSet_line_empty :
    ¬ IsMEssentiallyEqualSet {p : Fin 2 → ℂ | p 0 = 1} ∅ := by
  intro h0
  obtain ⟨S, h⟩ := (isMEssentiallyEqualSet_iff_diff h0.1 h0.2.1).1 h0
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S
  have hp : (![1, y] : Fin 2 → ℂ) ∈ {p : Fin 2 → ℂ | p 0 = 1} \ {p | p 1 ∈ S} := by
    simp [hy]
  rw [h] at hp
  simp at hp

/-- The lines `L = 1` and `L = 2` are not `M`-essentially equal. -/
theorem not_isMEssentiallyEqualSet_lines :
    ¬ IsMEssentiallyEqualSet {p : Fin 2 → ℂ | p 0 = 1} {p | p 0 = 2} := by
  intro h0
  obtain ⟨S, h⟩ := (isMEssentiallyEqualSet_iff_diff h0.1 h0.2.1).1 h0
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset S
  have hp : (![1, y] : Fin 2 → ℂ) ∈ {p : Fin 2 → ℂ | p 0 = 1} \ {p | p 1 ∈ S} := by
    simp [hy]
  rw [h] at hp
  simp at hp

/-- The relation is one of algebraic sets.  The plane without the origin becomes the whole plane
when the line `M = 0` is added, but it is not algebraic: it is `M`-essentially equal neither to
the plane nor to itself. -/
theorem not_isMEssentiallyEqualSet_ne_zero :
    {p : Fin 2 → ℂ | p ≠ 0} ∪ {p | p 1 ∈ ({0} : Finset ℂ)} =
        Set.univ ∪ {p | p 1 ∈ (∅ : Finset ℂ)} ∧
      ¬ IsMEssentiallyEqualSet {p : Fin 2 → ℂ | p ≠ 0} Set.univ ∧
      ¬ IsMEssentiallyEqualSet Set.univ {p : Fin 2 → ℂ | p ≠ 0} ∧
      ¬ IsMEssentiallyEqualSet {p : Fin 2 → ℂ | p ≠ 0} {p : Fin 2 → ℂ | p ≠ 0} := by
  refine ⟨?_, fun h => not_exists_zeroLocus_ne_zero h.1,
    fun h => not_exists_zeroLocus_ne_zero h.2.1, fun h => not_exists_zeroLocus_ne_zero h.1⟩
  ext p
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_singleton, Set.mem_univ,
    Finset.notMem_empty, or_false, iff_true]
  by_cases h : p 1 = 0
  · exact Or.inr h
  · exact Or.inl fun hp => h (by rw [hp]; rfl)

/-- The zero set of `(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)` is `M`-essentially equal to the zero set
of `(L - 1) (L M ^ 6 + 1)`: they differ by the four lines `M ^ 4 = 1`. -/
theorem isMEssentiallyEqualSet_trefoil :
    IsMEssentiallyEqualSet
      {p : Fin 2 → ℂ | (p 1 ^ 4 - 1) * (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0}
      {p : Fin 2 → ℂ | (p 0 - 1) * (p 0 * p 1 ^ 6 + 1) = 0} := by
  classical
  have h1 := exists_zeroLocus_eval ((MvPolynomial.X 1 ^ 4 - 1) * (MvPolynomial.X 0 - 1) *
    (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 + 1))
  have h2 := exists_zeroLocus_eval ((MvPolynomial.X 0 - 1) *
    (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 + 1))
  simp only [map_mul, map_sub, map_add, map_pow, map_one, MvPolynomial.eval_X] at h1 h2
  refine ⟨h1, h2, ∅, {1, -1, Complex.I, -Complex.I}, ?_⟩
  ext p
  have h4 : p 1 ^ 4 - 1 = (p 1 - 1) * (p 1 + 1) * (p 1 - Complex.I) * (p 1 + Complex.I) := by
    linear_combination (p 1 ^ 2 - 1) * Complex.I_sq
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.notMem_empty, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  rw [h4]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

end Sets

section Link

/-- The two ways of writing a polynomial in `L` and `M` agree on values: a polynomial `A` in the
variables `X 0 = L` and `X 1 = M`, rewritten as a polynomial in `L` with coefficients in `M`,
takes at `L = p 0`, `M = p 1` the value of `A` at the point `p`. -/
theorem eval_map_aeval (A : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) :
    eval (p 0) ((MvPolynomial.aeval ![(X : ℂ[X][X]), C X] A).map (evalRingHom (p 1))) =
      MvPolynomial.eval p A := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp only [map_add, Polynomial.map_add, eval_add, hq, hr]
  | mul_X q i hq =>
    simp only [map_mul, Polynomial.map_mul, eval_mul, hq, MvPolynomial.aeval_X,
      MvPolynomial.eval_X]
    congr 1
    fin_cases i <;> simp

/-- The zero set in the plane of a polynomial in `L` with coefficients polynomial in `M` is
algebraic; the point `p` has `L = p 0` and `M = p 1`. -/
theorem exists_zeroLocus_evalEval (f : ℂ[X][X]) :
    ∃ I : Ideal (MvPolynomial (Fin 2) ℂ),
      {p : Fin 2 → ℂ | evalEval (p 1) (p 0) f = 0} = MvPolynomial.zeroLocus ℂ I := by
  obtain ⟨I, hI⟩ := exists_zeroLocus_eval
    (eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0) f)
  refine ⟨I, ?_⟩
  rw [← hI]
  have key : ∀ p : Fin 2 → ℂ, MvPolynomial.eval p
      (eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0) f) =
        evalEval (p 1) (p 0) f := by
    intro p
    have h : (MvPolynomial.eval p).comp
        (eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0)) =
          evalEvalRingHom (p 1) (p 0) := by
      ext <;> simp
    exact congr($h f)
  ext p
  simp only [Set.mem_ofPred_eq, key]

/-- If `f` is `M`-essentially equal to `g`, then the zero sets `{f = 0}` and `{g = 0}` in the
plane are `M`-essentially equal; the point `p` has `L = p 0` and `M = p 1`. -/
theorem IsMEssentiallyEqual.isMEssentiallyEqualSet {f g : ℂ[X][X]}
    (h : IsMEssentiallyEqual f g) :
    IsMEssentiallyEqualSet
      {p : Fin 2 → ℂ | evalEval (p 1) (p 0) f = 0}
      {p : Fin 2 → ℂ | evalEval (p 1) (p 0) g = 0} := by
  classical
  obtain ⟨a, b, ha, hb, h⟩ := h
  refine ⟨exists_zeroLocus_evalEval f, exists_zeroLocus_evalEval g,
    a.roots.toFinset, b.roots.toFinset, ?_⟩
  ext p
  have hp := congrArg (evalEval (p 1) (p 0)) h
  simp only [evalEval_mul, evalEval_C] at hp
  have h1 : eval (p 1) a * evalEval (p 1) (p 0) f = 0 ↔
      eval (p 1) b * evalEval (p 1) (p 0) g = 0 := by rw [hp]
  simp only [mul_eq_zero] at h1
  simp only [Set.mem_union, Set.mem_ofPred_eq, Multiset.mem_toFinset, mem_roots ha, mem_roots hb,
    IsRoot.def]
  tauto

/-- Polynomials in the variables `X 0 = L`, `X 1 = M` that are `M`-essentially equal have
`M`-essentially equal zero loci. -/
theorem isMEssentiallyEqualSet_zeroLocus {A B : MvPolynomial (Fin 2) ℂ}
    (h : IsMEssentiallyEqual (MvPolynomial.aeval ![(X : ℂ[X][X]), C X] A)
      (MvPolynomial.aeval ![(X : ℂ[X][X]), C X] B)) :
    IsMEssentiallyEqualSet (MvPolynomial.zeroLocus ℂ (Ideal.span {A}))
      (MvPolynomial.zeroLocus ℂ (Ideal.span {B})) := by
  have h1 := h.isMEssentiallyEqualSet
  simp only [← map_evalRingHom_eval, eval_map_aeval] at h1
  simpa [MvPolynomial.zeroLocus_span] using h1

/-- If `f` is `M`-essentially equal to `g` and no non-constant polynomial in `M` alone divides
`g`, then `f` is the product of `g` and a non-zero polynomial in `M`. -/
theorem IsMEssentiallyEqual.exists_eq_C_mul {k : Type*} [Field k] {f g : k[X][X]}
    (h : IsMEssentiallyEqual f g) (hg : g.IsPrimitive) : ∃ c : k[X], c ≠ 0 ∧ f = C c * g := by
  classical
  obtain ⟨a, b, ha, hb, h⟩ := h
  obtain ⟨d, a', b', x, y, hd, rfl, rfl, hbez⟩ :
      ∃ d a' b' x y : k[X], d ≠ 0 ∧ a = d * a' ∧ b = d * b' ∧ d = a * x + b * y :=
    ⟨EuclideanDomain.gcd a b, _, _, EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b,
      fun e => ha (EuclideanDomain.gcd_eq_zero_iff.1 e).1,
      (EuclideanDomain.gcd_dvd_left a b).choose_spec,
      (EuclideanDomain.gcd_dvd_right a b).choose_spec, EuclideanDomain.gcd_eq_gcd_ab a b⟩
  have h1 : C a' * f = C b' * g := by
    apply mul_left_cancel₀ (C_ne_zero.2 hd)
    rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, h]
  have h2 : a' * x + b' * y = 1 := by
    apply mul_left_cancel₀ hd
    rw [mul_one, mul_add, ← mul_assoc, ← mul_assoc, ← hbez]
  have h3 : g = C a' * (C x * g + C y * f) := by
    calc g = C (a' * x + b' * y) * g := by rw [h2, C_1, one_mul]
      _ = C a' * C x * g + C y * (C b' * g) := by simp only [C_add, C_mul]; ring
      _ = C a' * C x * g + C y * (C a' * f) := by rw [h1]
      _ = C a' * (C x * g + C y * f) := by ring
  obtain ⟨u, rfl⟩ := hg a' ⟨_, h3⟩
  refine ⟨(↑u⁻¹ : k[X]) * b', ?_, ?_⟩
  · intro e
    rcases mul_eq_zero.1 e with e | e
    · exact u⁻¹.ne_zero e
    · exact hb (by rw [e, mul_zero])
  · calc f = C ((↑u⁻¹ : k[X]) * (u : k[X])) * f := by rw [Units.inv_mul, C_1, one_mul]
      _ = C (↑u⁻¹ : k[X]) * (C (u : k[X]) * f) := by rw [C_mul, mul_assoc]
      _ = C ((↑u⁻¹ : k[X]) * b') * g := by rw [h1, C_mul, mul_assoc]

/-- If `f` is `M`-essentially equal to `g` and no non-constant polynomial in `M` alone divides
`g`, then the zero set of `f` is essentially equal to the zero set of `g`: it is the zero set of
`g` together with finitely many lines `M = a`. Here `f` and `g` are polynomials in the variables
`X 0 = L` and `X 1 = M`. -/
theorem IsMEssentiallyEqual.isEssentiallyEqual_zeroLocus {A B : MvPolynomial (Fin 2) ℂ}
    (hB : B ≠ 0)
    (h : IsMEssentiallyEqual (MvPolynomial.aeval ![(X : ℂ[X][X]), C X] A)
      (MvPolynomial.aeval ![(X : ℂ[X][X]), C X] B))
    (hprim : (MvPolynomial.aeval ![(X : ℂ[X][X]), C X] B).IsPrimitive) :
    IsEssentiallyEqual (MvPolynomial.zeroLocus ℂ (Ideal.span {A}))
      (MvPolynomial.zeroLocus ℂ (Ideal.span {B})) := by
  classical
  obtain ⟨c, hc, hfc⟩ := h.exists_eq_C_mul hprim
  have hval : ∀ p : Fin 2 → ℂ, MvPolynomial.eval p A = eval (p 1) c * MvPolynomial.eval p B := by
    intro p
    rw [← eval_map_aeval A p, hfc, Polynomial.map_mul, eval_mul, map_C, eval_C, eval_map_aeval,
      coe_evalRingHom]
  have hA : A ≠ 0 := by
    rintro rfl
    rw [map_zero] at hfc
    have h0 : MvPolynomial.aeval ![(X : ℂ[X][X]), C X] B = 0 :=
      (mul_eq_zero.1 hfc.symm).resolve_left (C_ne_zero.2 hc)
    apply hB
    apply MvPolynomial.funext
    intro p
    rw [← eval_map_aeval B p, h0]
    simp
  refine ⟨c.roots.toFinset, ?_⟩
  rw [MvPolynomial.purePart_one_zeroLocus_span_singleton hA,
    MvPolynomial.purePart_one_zeroLocus_span_singleton hB]
  ext p
  simp only [MvPolynomial.zeroLocus_span, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq,
    Set.mem_union, Multiset.mem_toFinset, mem_roots hc, IsRoot.def, MvPolynomial.aeval_eq_eval,
    hval, mul_eq_zero]
  tauto

/-- The hypothesis on `g` is needed, because essential equality puts the extra lines in the first
set: `L - 1` is `M`-essentially equal to `(M - 1) (L - 1)`, but the line `L = 1` is not the zero
set of `(M - 1) (L - 1)` together with lines `M = a`. -/
theorem isMEssentiallyEqual_and_not_isEssentiallyEqual :
    IsMEssentiallyEqual
        (MvPolynomial.aeval ![(X : ℂ[X][X]), C X]
          (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℂ))
        (MvPolynomial.aeval ![(X : ℂ[X][X]), C X]
          ((MvPolynomial.X 1 - 1) * (MvPolynomial.X 0 - 1) : MvPolynomial (Fin 2) ℂ)) ∧
      ¬ IsEssentiallyEqual
        (MvPolynomial.zeroLocus ℂ (Ideal.span {(MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℂ)}))
        (MvPolynomial.zeroLocus ℂ
          (Ideal.span {((MvPolynomial.X 1 - 1) * (MvPolynomial.X 0 - 1) :
            MvPolynomial (Fin 2) ℂ)})) := by
  have h0 : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro e
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (2 : ℂ))) e
    norm_num at this
  have h1 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro e
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (2 : ℂ))) e
    norm_num at this
  refine ⟨⟨X - 1, 1, X_sub_C_ne_zero 1, one_ne_zero, by simp⟩, ?_⟩
  rintro ⟨S, hS⟩
  rw [MvPolynomial.purePart_one_zeroLocus_span_singleton h0,
    MvPolynomial.purePart_one_zeroLocus_span_singleton (mul_ne_zero h1 h0)] at hS
  have hp : (![2, 1] : Fin 2 → ℂ) ∈ MvPolynomial.zeroLocus ℂ
      (Ideal.span {((MvPolynomial.X 1 - 1) * (MvPolynomial.X 0 - 1) : MvPolynomial (Fin 2) ℂ)}) ∪
        {p | p 1 ∈ S} := by
    left
    simp [MvPolynomial.zeroLocus_span]
  rw [← hS] at hp
  simp [MvPolynomial.zeroLocus_span] at hp
  norm_num at hp

end Link

end QHolonomic
