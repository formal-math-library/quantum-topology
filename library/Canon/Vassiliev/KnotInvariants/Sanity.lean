/-
Tests for `Canon.Vassiliev.KnotInvariants`: the modules `V_n` of Vassiliev invariants of knots.
-/
import Canon.Vassiliev.KnotInvariants
import Canon.Vassiliev.Symbol.Sanity
import Canon.Lemmas.Vassiliev.KnotDegreeTwo
import Canon.Lemmas.Vassiliev.Fundamental.Assembly
import Canon.Lemmas.Vassiliev.SingularCriterion

/-!
# Tests for the modules `V_n` of Vassiliev knot invariants

The module `V_n` is defined by the Vassiliev skein relation, through the positive resolutions of
singular knots. It is the module of invariants of order at most `n` of links with one component,
for which all complete resolutions are used, whichever of the two crossings is called the first;
every singular knot has a positive resolution and one of them is enough, and so are the singular
knots with exactly `n + 1` double points. The modules increase with `n`; `V_0` consists of the constant
functions and `V_1 = V_0`; `V_2` is larger, since it contains the coefficient of `h ^ 2` of the
Jones polynomial at `t = e ^ h`, and `V_3` contains an invariant that tells the two trefoils
apart. The product of an element of `V_p` and an element of `V_q` lies in `V_(p + q)`. An element
of `V_(n + 1)` lies in `V_n` exactly when its symbol vanishes. The function that is `1` on the
trivial knots and `0` on the others is a knot invariant outside `V_1`. Over a ring that contains
the rational numbers, so over the real and the complex numbers, `V_1` is a proper submodule of
`V_2`, and the symbol identifies `V_0` and the quotients `V_(n + 1) / V_n` with the modules of
unframed weight systems.
-/

namespace Vassiliev

namespace KnotInvariantsSanity

open scoped Manifold

open Knot

/-! ### The definition -/

section Definition

variable {F : Type*} [CommRing F] {n : ℕ}

/-- The module `V_n` of knot invariants is the module of the Vassiliev invariants of order at most
`n` of links with one component: the alternating sums vanish over the positive resolutions exactly
when they vanish over all complete resolutions, because a complete resolution is a positive one
with the two crossings exchanged at some double points, which changes the sum by a sign. -/
theorem knotInvariantsOfDegreeLE_eq (F : Type*) [CommRing F] (n : ℕ) :
    knotInvariantsOfDegreeLE F n = invariantsOfOrderLE F 1 n :=
  Submodule.ext fun _ => Sanity.mem_invariantsOfOrderLE_iff_isPositiveResolution.symm

/-- The elements of `V_n` are the functions on knots that are Vassiliev invariants of order at
most `n`, in the sense that uses every complete resolution of a singular knot, with no choice of
which crossing at a double point is the positive one. -/
theorem mem_knotInvariantsOfDegreeLE_iff
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F} :
    v ∈ knotInvariantsOfDegreeLE F n ↔ Link.IsVassilievOfOrderLE n v := by
  rw [knotInvariantsOfDegreeLE_eq]
  exact Iff.rfl

/-- The extension is defined on every singular knot and does not depend on the resolution: a
function of knots lies in `V_n` exactly when it takes the same value on isotopic knots and every
singular knot with more than `n` double points has a positive resolution over which the
alternating sum of the function vanishes. In particular every singular knot has a positive
resolution, so that no condition of the definition is empty. -/
theorem mem_knotInvariantsOfDegreeLE_iff_exists_isPositiveResolution
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F} :
    v ∈ knotInvariantsOfDegreeLE F n ↔
      (∀ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' → v K = v K') ∧
      ∀ (k : ℕ)
        (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
        n < k → ∃ T, K.IsPositiveResolution T ∧ ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  constructor
  · intro hv
    refine ⟨hv.1, fun k K hk => ?_⟩
    obtain ⟨T, hT⟩ := Sanity.exists_isPositiveResolution K
    exact ⟨T, hT, hv.2 k K T hk hT⟩
  · rintro ⟨h1, h2⟩
    exact mem_knotInvariantsOfDegreeLE_iff.2
      (Link.isVassilievOfOrderLE_of_exists_isPositiveResolution n v h1 h2)

/-- The singular knots with exactly `n + 1` double points decide: a function of knots lies in
`V_n` exactly when it takes the same value on isotopic knots and its alternating sums vanish over
the positive resolutions of the singular knots with `n + 1` double points. For more double points
the sums then vanish by the Vassiliev skein relation. -/
theorem mem_knotInvariantsOfDegreeLE_iff_succ
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F} :
    v ∈ knotInvariantsOfDegreeLE F n ↔
      (∀ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' → v K = v K') ∧
      ∀ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (n + 1))
        (T : (Fin (n + 1) → Bool) →
          Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        K.IsPositiveResolution T →
        ∑ ε : Fin (n + 1) → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  constructor
  · intro hv
    exact ⟨hv.1, fun K T hT => hv.2 (n + 1) K T (Nat.lt_succ_self n) hT⟩
  · rintro ⟨h1, h2⟩
    rw [mem_knotInvariantsOfDegreeLE_iff, Link.Sanity.isVassilievOfOrderLE_iff_succ]
    exact ⟨h1, fun K T hT => hT.sum_eq_zero_of_forall_pos v
      fun G T' hG hpos hT' => h2 K T' ⟨G, hG, hpos, hT'⟩⟩

/-- An element of `V_n` is a knot invariant: it takes the same value on isotopic knots. -/
theorem eq_of_isotopic_of_mem
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F}
    (hv : v ∈ knotInvariantsOfDegreeLE F n)
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : v K = v K' :=
  hv.1 K K' h

/-- The modules `V_n` increase with `n`. -/
theorem knotInvariantsOfDegreeLE_mono {n m : ℕ} (h : n ≤ m) :
    knotInvariantsOfDegreeLE F n ≤ knotInvariantsOfDegreeLE F m := by
  rw [knotInvariantsOfDegreeLE_eq, knotInvariantsOfDegreeLE_eq]
  exact Sanity.invariantsOfOrderLE_mono h

end Definition

/-! ### Small degrees -/

/-- **Degree zero.** The module `V_0` consists of the constant functions on knots. -/
theorem mem_knotInvariantsOfDegreeLE_zero_iff {F : Type*} [CommRing F]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F) :
    v ∈ knotInvariantsOfDegreeLE F 0 ↔ ∃ c : F, v = fun _ => c := by
  rw [knotInvariantsOfDegreeLE_eq]
  exact Sanity.mem_invariantsOfOrderLE_zero_iff v

/-- **Degree one.** There is no knot invariant of degree exactly one: `V_1 = V_0`. -/
theorem knotInvariantsOfDegreeLE_one_eq_zero (F : Type*) [CommRing F] :
    knotInvariantsOfDegreeLE F 1 = knotInvariantsOfDegreeLE F 0 := by
  rw [knotInvariantsOfDegreeLE_eq, knotInvariantsOfDegreeLE_eq]
  exact Sanity.invariantsOfOrderLE_one_eq_zero F

/-- **An invariant of degree two.** The module `V_2` of rational knot invariants contains an
invariant with the value `0` on the unknot and `-3` on the two trefoils; it is the coefficient of
`h ^ 2` of the Jones polynomial at `t = e ^ h`. -/
theorem exists_mem_knotInvariantsOfDegreeLE_two :
    ∃ v ∈ knotInvariantsOfDegreeLE ℚ 2, v unknot = 0 ∧ v leftTrefoil = -3 ∧ v rightTrefoil = -3 := by
  obtain ⟨v, hv, -, h⟩ := Sanity.exists_mem_invariantsOfOrderLE_two_jones
  exact ⟨v, mem_knotInvariantsOfDegreeLE_iff.2 hv, h⟩

/-- **An invariant of degree three.** The module `V_3` of rational knot invariants contains an
invariant that tells the left-handed trefoil from the right-handed one: it is `0` on the unknot,
`6` on the left-handed trefoil and `-6` on the right-handed trefoil. -/
theorem exists_mem_knotInvariantsOfDegreeLE_three :
    ∃ v ∈ knotInvariantsOfDegreeLE ℚ 3, v unknot = 0 ∧ v leftTrefoil = 6 ∧ v rightTrefoil = -6 := by
  obtain ⟨v, hv, -, h⟩ := Sanity.exists_mem_invariantsOfOrderLE_three_jones
  exact ⟨v, mem_knotInvariantsOfDegreeLE_iff.2 hv, h⟩

/-- The first knot invariants that are not constant have degree two: over the rational numbers
`V_1` is strictly smaller than `V_2`. -/
theorem knotInvariantsOfDegreeLE_one_lt_two :
    knotInvariantsOfDegreeLE ℚ 1 < knotInvariantsOfDegreeLE ℚ 2 := by
  rw [knotInvariantsOfDegreeLE_eq, knotInvariantsOfDegreeLE_eq]
  exact Sanity.invariantsOfOrderLE_one_lt_two

/-- Over a nonzero commutative ring that contains the rational numbers `V_1` is a proper
submodule of `V_2`. -/
theorem knotInvariantsOfDegreeLE_one_lt_two_of_algebra (F : Type*) [CommRing F] [Algebra ℚ F]
    [Nontrivial F] : knotInvariantsOfDegreeLE F 1 < knotInvariantsOfDegreeLE F 2 := by
  rw [knotInvariantsOfDegreeLE_eq, knotInvariantsOfDegreeLE_eq]
  exact invariantsOfOrderLE_one_lt_two F

/-- Over the real and over the complex numbers `V_1` is a proper subspace of `V_2`. -/
theorem knotInvariantsOfDegreeLE_one_lt_two_real_complex :
    knotInvariantsOfDegreeLE ℝ 1 < knotInvariantsOfDegreeLE ℝ 2 ∧
      knotInvariantsOfDegreeLE ℂ 1 < knotInvariantsOfDegreeLE ℂ 2 :=
  ⟨knotInvariantsOfDegreeLE_one_lt_two_of_algebra ℝ,
    knotInvariantsOfDegreeLE_one_lt_two_of_algebra ℂ⟩

/-- Over a commutative ring that contains the rational numbers the module `V_2` contains an
invariant whose value on the left-handed trefoil exceeds its value on the unknot by one. -/
theorem exists_mem_knotInvariantsOfDegreeLE_two_sub_eq_one (F : Type*) [CommRing F]
    [Algebra ℚ F] : ∃ v ∈ knotInvariantsOfDegreeLE F 2, v leftTrefoil - v unknot = 1 := by
  rw [knotInvariantsOfDegreeLE_eq]
  exact exists_mem_invariantsOfOrderLE_two_sub_eq_one F

/-! ### Properties -/

/-- **The graded pieces.** Over a commutative ring that contains the rational numbers the symbol
identifies `V_0` with the unframed weight systems of order `0`, and the quotient of `V_(n + 1)`
by `V_n` with the unframed weight systems of order `n + 1`. -/
theorem exists_linearEquiv_isSymbol (F : Type*) [CommRing F] [Algebra ℚ F] :
    (∃ e : ↥(knotInvariantsOfDegreeLE F 0) ≃ₗ[F] ↥(ChordDiagram.unframedWeightSystem F 0),
      ∀ v : ↥(knotInvariantsOfDegreeLE F 0), IsSymbol 0 v.1 (e v).1) ∧
    ∀ n : ℕ, ∃ e : (↥(knotInvariantsOfDegreeLE F (n + 1)) ⧸
        (knotInvariantsOfDegreeLE F n).submoduleOf (knotInvariantsOfDegreeLE F (n + 1))) ≃ₗ[F]
          ↥(ChordDiagram.unframedWeightSystem F (n + 1)),
      ∀ v : ↥(knotInvariantsOfDegreeLE F (n + 1)),
        IsSymbol (n + 1) v.1 (e (Submodule.Quotient.mk v)).1 := by
  rw [show knotInvariantsOfDegreeLE F = fun m => invariantsOfOrderLE F 1 m from
    funext (knotInvariantsOfDegreeLE_eq F)]
  exact Vassiliev.exists_linearEquiv_isSymbol

/-- The product of a knot invariant of degree at most `p` and a knot invariant of degree at most
`q` is a knot invariant of degree at most `p + q`. -/
theorem mul_mem_knotInvariantsOfDegreeLE {F : Type*} [CommRing F] {p q : ℕ}
    {v w : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F}
    (hv : v ∈ knotInvariantsOfDegreeLE F p) (hw : w ∈ knotInvariantsOfDegreeLE F q) :
    v * w ∈ knotInvariantsOfDegreeLE F (p + q) := by
  rw [knotInvariantsOfDegreeLE_eq] at hv hw ⊢
  exact Sanity.mul_mem_invariantsOfOrderLE hv hw

/-- The kernel of the symbol: an element of `V_(n + 1)` lies in `V_n` exactly when its symbol in
order `n + 1` is zero. -/
theorem isSymbol_zero_iff_mem {F : Type*} [CommRing F] {n : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F}
    (hv : v ∈ knotInvariantsOfDegreeLE F (n + 1)) :
    IsSymbol (n + 1) v (fun _ => 0) ↔ v ∈ knotInvariantsOfDegreeLE F n := by
  rw [knotInvariantsOfDegreeLE_eq] at hv ⊢
  exact Sanity.isSymbol_zero_iff_mem hv

/-! ### Functions outside the modules -/

open Classical in
/-- A knot invariant that does not lie in `V_1`: the function that is `1` on the trivial knots
and `0` on all other knots. It is not constant, because the left-handed trefoil is not trivial. -/
theorem indicator_isUnknot_not_mem :
    (fun K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
      if K.IsUnknot then (1 : ℚ) else 0) ∉ knotInvariantsOfDegreeLE ℚ 1 := by
  intro h
  rw [knotInvariantsOfDegreeLE_one_eq_zero] at h
  obtain ⟨c, hc⟩ := (mem_knotInvariantsOfDegreeLE_zero_iff _).1 h
  obtain ⟨v, hv, h0, h3, -⟩ := exists_mem_knotInvariantsOfDegreeLE_two
  have hnot : ¬ leftTrefoil.IsUnknot := fun hu => by
    have := eq_of_isotopic_of_mem hv hu
    rw [h0, h3] at this
    norm_num at this
  have h1 := congrFun hc unknot
  have h2 := congrFun hc leftTrefoil
  simp only [if_pos (show unknot.IsUnknot from Link.IsotopicB.refl _)] at h1
  simp only [if_neg hnot] at h2
  rw [← h2] at h1
  norm_num at h1

end KnotInvariantsSanity

end Vassiliev
