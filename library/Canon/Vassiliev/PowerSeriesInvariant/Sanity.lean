/-
Tests for `Canon.Vassiliev.PowerSeriesInvariant`: power series Vassiliev invariants of knots.
-/
import Canon.Vassiliev.PowerSeriesInvariant
import Canon.Vassiliev.KnotInvariants.Sanity
import Canon.Knot.ConwayPolynomial.Sanity
import Canon.Knot.FiniteType.Sanity
import Canon.Lemmas.Vassiliev.ConwayCoeff
import Canon.Lemmas.Vassiliev.BirmanLin
import Canon.Lemmas.Vassiliev.KnotDegreeTwo

/-!
# Tests for power series Vassiliev invariants

A sequence of functions of knots is a power series Vassiliev invariant exactly when its member
number `n` is a Vassiliev invariant of order at most `n`, for every `n`. The members of degree `0`
and `1` of a power series invariant are constant, a member of degree `2` need not be, and the sum
of the members of degree at most `n` is an invariant of degree at most `n`. Two power series
invariants have a product, whose member of degree `n` collects the products of the members of
degrees `p` and `q` with `p + q = n`. The direct sum of the modules `V_n` embeds in the module of
the power series invariants, with the sequences that have finitely many nonzero members as its
image, and some power series invariant has no zero member.

Examples: the Conway polynomial, whose member of degree `n` is the Conway coefficient `c_n`; on
every knot only finitely many of its members are nonzero, and its member of degree `2` is not
constant. The Jones polynomial at `t = e ^ h`, with the coefficient of `h ^ n` as the member of
degree `n`. Every sequence of constants, so that infinitely many members may be nonzero, and a
sequence with only one nonzero member. The sequence with the Conway coefficient `c_2` in degree
`1`, and the sequence whose members all are the function that tells the trivial knots from the
others, are not power series invariants.
-/

namespace Vassiliev

namespace PowerSeriesInvariantSanity

open scoped Manifold DirectSum

open Knot

/-! ### The members of a power series invariant -/

section Members

variable {F : Type*} [CommRing F]

/-- A sequence of functions of knots is a power series invariant exactly when, for every `n`, its
member number `n` is a Vassiliev invariant of order at most `n`: it takes the same value on
isotopic knots and its extension vanishes on the singular knots with more than `n` double
points. -/
theorem mem_powerSeriesInvariants_iff
    {f : ℕ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F} :
    f ∈ powerSeriesInvariants F ↔ ∀ n, Link.IsVassilievOfOrderLE n (f n) :=
  forall_congr' fun _ => KnotInvariantsSanity.mem_knotInvariantsOfDegreeLE_iff

/-- Each member of a power series invariant is a knot invariant: it takes the same value on
isotopic knots. -/
theorem apply_eq_of_isotopic
    {f : ℕ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F}
    (hf : f ∈ powerSeriesInvariants F) (n : ℕ)
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : f n K = f n K' :=
  KnotInvariantsSanity.eq_of_isotopic_of_mem (hf n) h

/-- **Approximation by Vassiliev invariants.** The sum of the members of degree at most `n` of a
power series invariant is a Vassiliev invariant of knots of degree at most `n`. -/
theorem sum_range_succ_mem
    {f : ℕ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F}
    (hf : f ∈ powerSeriesInvariants F) (n : ℕ) :
    (fun K => ∑ i ∈ Finset.range (n + 1), f i K) ∈ knotInvariantsOfDegreeLE F n := by
  have h : (fun K => ∑ i ∈ Finset.range (n + 1), f i K) = ∑ i ∈ Finset.range (n + 1), f i := by
    funext K
    rw [Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i hi => KnotInvariantsSanity.knotInvariantsOfDegreeLE_mono
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (hf i)

/-- The member of degree `0` of a power series invariant is constant. -/
theorem exists_apply_zero_eq
    {f : ℕ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F}
    (hf : f ∈ powerSeriesInvariants F) : ∃ c : F, ∀ K, f 0 K = c := by
  obtain ⟨c, hc⟩ := (KnotInvariantsSanity.mem_knotInvariantsOfDegreeLE_zero_iff _).1 (hf 0)
  exact ⟨c, fun K => congrFun hc K⟩

/-- The member of degree `1` of a power series invariant is constant: there is no knot invariant
of degree exactly one. -/
theorem exists_apply_one_eq
    {f : ℕ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F}
    (hf : f ∈ powerSeriesInvariants F) : ∃ c : F, ∀ K, f 1 K = c := by
  have h := hf 1
  rw [KnotInvariantsSanity.knotInvariantsOfDegreeLE_one_eq_zero] at h
  obtain ⟨c, hc⟩ := (KnotInvariantsSanity.mem_knotInvariantsOfDegreeLE_zero_iff _).1 h
  exact ⟨c, fun K => congrFun hc K⟩

/-- **The product.** The product of two power series invariants `f` and `g` is a power series
invariant: its member of degree `n` is the sum of the products of the member of degree `p` of
`f` and the member of degree `q` of `g` over all `p` and `q` with `p + q = n`. -/
theorem sum_antidiagonal_mul_mem
    {f g : ℕ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F}
    (hf : f ∈ powerSeriesInvariants F) (hg : g ∈ powerSeriesInvariants F) :
    (fun n K => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 K * g p.2 K) ∈
      powerSeriesInvariants F := by
  intro n
  have h : (fun K => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 K * g p.2 K) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * g p.2 := by
    funext K
    rw [Finset.sum_apply]
    rfl
  show (fun K => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 K * g p.2 K) ∈
    knotInvariantsOfDegreeLE F n
  rw [h]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
  exact KnotInvariantsSanity.mul_mem_knotInvariantsOfDegreeLE (hf p.1) (hg p.2)

end Members

/-! ### The direct sum of the modules `V_n` -/

/-- Every sequence of constants is a power series invariant: the member of degree `n` is the
constant function with the value `c n`. With `c n = 1` for all `n`, no member vanishes. -/
theorem exists_mem_apply_eq_const {F : Type*} [CommRing F] (c : ℕ → F) :
    ∃ f ∈ powerSeriesInvariants F, ∀ n K, f n K = c n :=
  ⟨fun n _ => c n, fun n => KnotInvariantsSanity.knotInvariantsOfDegreeLE_mono (Nat.zero_le n)
    ((KnotInvariantsSanity.mem_knotInvariantsOfDegreeLE_zero_iff _).2 ⟨c n, rfl⟩),
    fun _ _ => rfl⟩

/-- **Polynomial invariants.** The direct sum of the modules `V_n` embeds in the module of the
power series invariants: a finite sum of invariants of given degrees goes to the sequence of its
summands. The image consists of the power series invariants with finitely many nonzero
members. -/
theorem exists_linearMap_directSum (F : Type*) [CommRing F] :
    ∃ φ : (⨁ n : ℕ, knotInvariantsOfDegreeLE F n) →ₗ[F] powerSeriesInvariants F,
      Function.Injective φ ∧ (∀ x n, (φ x).1 n = (x n).1) ∧
      ∀ f : powerSeriesInvariants F, f ∈ LinearMap.range φ ↔ ∃ N, ∀ n, N ≤ n → f.1 n = 0 := by
  classical
  let φ : (⨁ n : ℕ, knotInvariantsOfDegreeLE F n) →ₗ[F] powerSeriesInvariants F :=
    { toFun := fun x => ⟨fun n => (x n).1, fun n => (x n).2⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  refine ⟨φ, fun x y h => ?_, fun _ _ => rfl, fun f => ⟨?_, ?_⟩⟩
  · refine DFinsupp.ext fun n => Subtype.ext ?_
    exact congrFun (congrArg Subtype.val h) n
  · rintro ⟨x, rfl⟩
    refine ⟨x.support.sup id + 1, fun n hn => ?_⟩
    have hx : x n = 0 := by
      by_contra h0
      have := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.2 h0)
      simp only [id] at this
      omega
    show (x n).1 = 0
    rw [hx]
    rfl
  · rintro ⟨N, hN⟩
    refine ⟨DFinsupp.mk (Finset.range N) fun n => ⟨f.1 n, f.2 n⟩, ?_⟩
    refine Subtype.ext (funext fun n => ?_)
    show ((DFinsupp.mk (Finset.range N) fun n => ⟨f.1 n, f.2 n⟩ :
      Π₀ n : ℕ, knotInvariantsOfDegreeLE F n) n).1 = f.1 n
    rw [DFinsupp.mk_apply]
    split_ifs with h
    · rfl
    · rw [hN n (not_lt.1 fun h' => h (Finset.mem_range.2 h'))]
      rfl

/-- A power series invariant that is not a polynomial invariant: none of its members is zero. -/
theorem exists_mem_forall_apply_ne_zero : ∃ f ∈ powerSeriesInvariants ℚ, ∀ n, f n ≠ 0 := by
  obtain ⟨f, hf, h⟩ := exists_mem_apply_eq_const fun _ => (1 : ℚ)
  refine ⟨f, hf, fun n h0 => ?_⟩
  have h1 := h n unknot
  rw [h0] at h1
  exact zero_ne_one h1

/-! ### Examples -/

/-- A power series invariant with rational values whose member of degree `2` is not constant: its
values on the left-handed trefoil and on the unknot differ by one. All its other members are
zero. -/
theorem exists_mem_apply_two_sub_eq_one :
    ∃ f ∈ powerSeriesInvariants ℚ, f 2 leftTrefoil - f 2 unknot = 1 ∧ ∀ n, n ≠ 2 → f n = 0 := by
  obtain ⟨v, hv, hd⟩ := exists_mem_invariantsOfOrderLE_two_sub_eq_one ℚ
  refine ⟨fun n => if n = 2 then v else 0, fun n => ?_, by simpa using hd, fun n hn => if_neg hn⟩
  show (if n = 2 then v else 0) ∈ knotInvariantsOfDegreeLE ℚ n
  by_cases h : n = 2
  · rw [if_pos h, h]
    exact KnotInvariantsSanity.mem_knotInvariantsOfDegreeLE_iff.2 hv
  · rw [if_neg h]
    exact zero_mem _

/-- **The Conway polynomial** is a power series invariant with integer values: its member of
degree `n` is the Conway coefficient `c_n`. On every knot all members but finitely many vanish,
the value being a polynomial, and the member of degree `2` is not constant: it is `0` on the
unknot and `1` on the left-handed trefoil. -/
theorem conwayCoefficient_mem :
    (fun n K => Link.conwayCoefficient K n) ∈ powerSeriesInvariants ℤ ∧
      (∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        ∃ N, ∀ n, N < n → K.conwayCoefficient n = 0) ∧
      unknot.conwayCoefficient 2 = 0 ∧ leftTrefoil.conwayCoefficient 2 = 1 :=
  ⟨fun n => KnotInvariantsSanity.mem_knotInvariantsOfDegreeLE_iff.2
      (isVassilievOfOrderLE_coeff_conway (C := Link.conwayPolynomial)
        (fun K D o h => (Link.ConwayPolynomialSanity.conwayPolynomial_eq_conway K D o h).symm) n),
    fun K => ⟨K.conwayPolynomial.natDegree, fun _ hn =>
      Polynomial.coeff_eq_zero_of_natDegree_lt hn⟩,
    Link.ConwayPolynomialSanity.conwayCoefficient_two.2.2.2.1,
    Link.ConwayPolynomialSanity.conwayCoefficient_two.1⟩

/-- **The Jones polynomial** at `t = e ^ h` is a power series invariant with rational values: its
member of degree `n` is the coefficient of `h ^ n`, the same for all diagrams of the knot. The
member of degree `2` is `-3` on the left-handed trefoil, and the member of degree `3` is `6` on
the left-handed and `-6` on the right-handed trefoil. -/
theorem exists_mem_apply_eq_coeff_jones :
    ∃ f ∈ powerSeriesInvariants ℚ,
      (∀ (n : ℕ) (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → f n K =
          PowerSeries.coeff n (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D o))) ∧
      f 2 leftTrefoil = -3 ∧ f 3 leftTrefoil = 6 ∧ f 3 rightTrefoil = -6 := by
  obtain ⟨S, hS, hV⟩ := exists_isVassilievOfOrderLE_coeff_jones ℚ
  have hf : ∀ (n : ℕ) (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → PowerSeries.coeff n (S K) =
        PowerSeries.coeff n (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D o)) :=
    fun n K D o h => by rw [hS K D o h]
  have hval := Link.Sanity.coeff_jones_unknot_trefoil (hf 2) (hf 3)
  exact ⟨fun n K => PowerSeries.coeff n (S K),
    fun n => KnotInvariantsSanity.mem_knotInvariantsOfDegreeLE_iff.2 (hV n), hf, hval.1.2.1,
    hval.2.2.1, hval.2.2.2⟩

/-! ### Sequences that are not power series invariants -/

/-- The sequence with the Conway coefficient `c_2` in degree `1` and zero in the other degrees is
not a power series invariant: `c_2` has degree two and is not constant. -/
theorem conwayCoefficient_two_not_mem :
    (fun n K => if n = 1 then Link.conwayCoefficient K 2 else 0) ∉ powerSeriesInvariants ℤ := by
  intro hf
  obtain ⟨c, hc⟩ := exists_apply_one_eq hf
  have h1 := hc unknot
  have h2 := hc leftTrefoil
  simp only [if_true] at h1 h2
  rw [Link.ConwayPolynomialSanity.conwayCoefficient_two.2.2.2.1] at h1
  rw [Link.ConwayPolynomialSanity.conwayCoefficient_two.1, ← h1] at h2
  exact one_ne_zero h2

open Classical in
/-- The sequence whose members all are the function that is `1` on the trivial knots and `0` on
the other knots is not a power series invariant: this function is not constant. -/
theorem indicator_isUnknot_not_mem :
    (fun _ K => if Link.IsUnknot K then (1 : ℚ) else 0) ∉ powerSeriesInvariants ℚ := fun hf =>
  KnotInvariantsSanity.indicator_isUnknot_not_mem (hf 1)

end PowerSeriesInvariantSanity

end Vassiliev
