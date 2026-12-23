/-
Tests for the bases of the quantum skein algebra that lift the bracelets basis.
-/
import Canon.Skein.Muller.BraceletsLift
import Canon.Skein.MullerBracelet.Sanity
import Canon.Skein.Muller.QuantumBracelet.Sanity
import Canon.Lemmas.Skein.MullerEmptyBracelet
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tests for the lifts of the bracelets basis

* The form of the entry: a basis lifts the bracelets exactly when its members can be labelled
  by the bracelets of `Sk(Σ)` so that the specialisation sends the member with the label `b` to
  `b`; every bracelet of an integer lamination is the image of exactly one member, the unit
  among them; every member goes to a bracelet, and two members with one image are one member.
* Properties: the condition does not depend on the indexing of the basis; the members may be
  multiplied by powers of `q`, so a lift is not unique; if a lift exists, the bracelets span
  `Sk(Σ)` over the integers.
* The quantum bracelets: every bracelet of `Sk(Σ)` is the image of a bracelet of the same
  lamination over `ℤ[q, q⁻¹]`; a basis whose members are the bracelets over `ℤ[q, q⁻¹]` of the
  integer laminations lifts the bracelets exactly when the specialisation separates its members.
* The surface of the entry, without marked points: the bracelets of `Sk(Σ)` are the quantum
  bracelets at `q = 1` of `Skein.MullerSkein.IsQuantumBracelet`, so the condition is the one
  in the conjecture of Thurston on a positive basis.
* A real surface: on the torus a lift has exactly one member over the bracelet `T_n(⟨K⟩)` of
  the loop `Circle × {1}` with the weight `n ≥ 1`, which is the image of `T_n` of the class of
  the band over the loop in `Sk_q`.
* The surface without points, where `Sk_q` is `ℤ[q, q⁻¹]` and `Sk` is `ℤ`: a basis lifts the
  bracelets exactly when all its members go to `1`; the basis `{1}` is a lift, and so is the
  basis `{q ^ n}` for every integer `n`.
* What fails: changing the sign of a member of a lift whose image `b` has `b + b ≠ 0` gives a
  basis that is no lift; on the surface without points the basis `{-1}` is no lift.
-/

namespace BraceletsLiftSanity

open scoped Manifold ContDiff LaurentPolynomial
open Set Skein Skein.MullerSkein

/-! ### The form of the entry and general properties -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) {ι : Type*}
  (x : Module.Basis ι ℤ[T;T⁻¹] (MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))

/-- **The members of a lift are labelled by the bracelets.**  A basis lifts the bracelets exactly
when its index set can be identified with the set of the bracelets of `Sk(Σ)` in such a way that
the specialisation sends the member with the label `b` to `b`: the form `π(x_μ) = b_μ`. -/
theorem isBraceletsLift_iff_exists_equiv :
    IsBraceletsLift o P x ↔ ∃ e : ι ≃ {b // ∃ μ, IsBracelet o P ℤ 1 μ b},
      ∀ i, specialize o P (1 : ℤˣ) (x i) = e i := by
  constructor
  · intro h
    refine ⟨Equiv.ofBijective (fun i => ⟨specialize o P (1 : ℤˣ) (x i), h.mapsTo ⟨i, rfl⟩⟩)
      ⟨fun i j hij => x.injective (h.injOn ⟨i, rfl⟩ ⟨j, rfl⟩ (congrArg Subtype.val hij)),
        fun b => ?_⟩, fun i => rfl⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h.surjOn b.2
    exact ⟨i, Subtype.ext hi⟩
  · rintro ⟨e, he⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      rw [he]
      exact (e i).2
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [he, he] at hij
      rw [e.injective (Subtype.ext hij)]
    · intro b hb
      exact ⟨_, ⟨e.symm ⟨b, hb⟩, rfl⟩, by rw [he, Equiv.apply_symm_apply]⟩

/-- Lifting the bracelets is a property of the set of the members of a basis: it is kept when
the basis is indexed in another way. -/
theorem isBraceletsLift_reindex {ι' : Type*} (e : ι ≃ ι') :
    IsBraceletsLift o P (x.reindex e) ↔ IsBraceletsLift o P x := by
  rw [IsBraceletsLift, IsBraceletsLift, Module.Basis.range_reindex]

/-- **A lift is not unique.**  Multiplying the members of a basis by powers of `q` gives a basis
with the same images under the specialisation, so one of the two lifts the bracelets exactly
when the other does. -/
theorem isBraceletsLift_unitsSMul_zpow (n : ι → ℤ) :
    IsBraceletsLift o P (x.unitsSMul fun i => (LaurentPolynomial.isUnit_T 1).unit ^ n i) ↔
      IsBraceletsLift o P x := by
  have key : ∀ i, specialize o P (1 : ℤˣ)
      (x.unitsSMul (fun i => (LaurentPolynomial.isUnit_T 1).unit ^ n i) i) =
        specialize o P (1 : ℤˣ) (x i) := by
    intro i
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, QuantumBraceletSanity.val_unit_T_zpow,
      MullerBraceletSanity.specialize_T_smul, one_zpow, Units.val_one]
    exact one_smul ℤ _
  rw [isBraceletsLift_iff_exists_equiv, isBraceletsLift_iff_exists_equiv]
  exact exists_congr fun e => forall_congr' fun i => by rw [key]

variable {o P x}

/-- Every bracelet of an integer lamination is the image of exactly one member of a lift: the
member `x_μ` of the basis. -/
theorem existsUnique_specialize_eq (h : IsBraceletsLift o P x) {μ : Set S →₀ ℕ}
    {b : MullerSkein o P ℤ 1} (hb : IsBracelet o P ℤ 1 μ b) :
    ∃! i, specialize o P (1 : ℤˣ) (x i) = b := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h.surjOn ⟨μ, hb⟩
  exact ⟨i, hi, fun j hj => x.injective (h.injOn ⟨j, rfl⟩ ⟨i, rfl⟩ (hj.trans hi.symm))⟩

/-- The empty lamination: exactly one member of a lift is sent to the unit of `Sk(Σ)`. -/
theorem existsUnique_specialize_eq_one (h : IsBraceletsLift o P x) :
    ∃! i, specialize o P (1 : ℤˣ) (x i) = 1 :=
  existsUnique_specialize_eq h ((MullerBraceletSanity.isBracelet_zero_iff o P ℤ 1 1).2 rfl)

/-- Every member of a lift is sent to a bracelet of an integer lamination. -/
theorem exists_isBracelet_specialize (h : IsBraceletsLift o P x) (i : ι) :
    ∃ μ, IsBracelet o P ℤ 1 μ (specialize o P (1 : ℤˣ) (x i)) :=
  h.mapsTo ⟨i, rfl⟩

/-- Two members of a lift with the same image are one member. -/
theorem eq_of_specialize_eq (h : IsBraceletsLift o P x) {i j : ι}
    (hij : specialize o P (1 : ℤˣ) (x i) = specialize o P (1 : ℤˣ) (x j)) : i = j :=
  x.injective (h.injOn ⟨i, rfl⟩ ⟨j, rfl⟩ hij)

/-- **If a lift exists, the bracelets span `Sk(Σ)`.**  The specialisation is surjective and
semilinear, and it sends the members of a lift, which span `Sk_q(Σ)`, to bracelets. -/
theorem span_setOf_isBracelet_eq_top (h : IsBraceletsLift o P x) :
    Submodule.span ℤ {b : MullerSkein o P ℤ 1 | ∃ μ, IsBracelet o P ℤ 1 μ b} = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨z, rfl⟩ := MullerBraceletSanity.specialize_surjective o P (1 : ℤˣ) y
  have hz : z ∈ Submodule.span ℤ[T;T⁻¹] (range x) := by
    rw [x.span_eq]
    trivial
  induction hz using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span (h.mapsTo hz)
  | zero =>
    rw [MullerBraceletSanity.specialize_zero]
    exact zero_mem _
  | add z w _ _ hz hw =>
    rw [MullerBraceletSanity.specialize_add]
    exact add_mem hz hw
  | smul r z _ hz =>
    rw [MullerBraceletSanity.specialize_smul]
    exact Submodule.smul_mem _ _ hz

/-- **Something that fails.**  Changing the sign of one member of a lift, whose image `b` in
`Sk(Σ)` has `b + b ≠ 0`, gives a basis that does not lift the bracelets: if `-b` is a bracelet,
it is the image of another member, and two members of the new basis have one image. -/
theorem not_isBraceletsLift_unitsSMul_neg [DecidableEq ι] (h : IsBraceletsLift o P x) (i₀ : ι)
    (h2 : specialize o P (1 : ℤˣ) (x i₀) + specialize o P (1 : ℤˣ) (x i₀) ≠ 0) :
    ¬ IsBraceletsLift o P (x.unitsSMul (Function.update (fun _ => 1) i₀ (-1))) := by
  intro h'
  have hi₀ : specialize o P (1 : ℤˣ)
      (x.unitsSMul (Function.update (fun _ => 1) i₀ (-1)) i₀) =
        -specialize o P (1 : ℤˣ) (x i₀) := by
    rw [Module.Basis.unitsSMul_apply, Function.update_self, Units.smul_def, Units.val_neg,
      Units.val_one, MullerBraceletSanity.specialize_smul, map_neg, map_one, neg_one_smul]
  obtain ⟨μ, hμ⟩ := exists_isBracelet_specialize h' i₀
  rw [hi₀] at hμ
  obtain ⟨j, hj, -⟩ := existsUnique_specialize_eq h hμ
  have hne : j ≠ i₀ := by
    rintro rfl
    exact h2 (by rw [← neg_eq_iff_add_eq_zero, ← hj])
  have hj' : specialize o P (1 : ℤˣ)
      (x.unitsSMul (Function.update (fun _ => 1) i₀ (-1)) j) =
        specialize o P (1 : ℤˣ) (x j) := by
    rw [Module.Basis.unitsSMul_apply, Function.update_of_ne hne, one_smul]
  exact hne (eq_of_specialize_eq h' (by rw [hj', hj, hi₀]))

end General

/-! ### The quantum bracelets -/

section Quantum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) {ι : Type*}
  (x : Module.Basis ι ℤ[T;T⁻¹] (MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))

/-- Every bracelet of `Sk(Σ)` is the image of a bracelet of the same lamination over the Laurent
polynomials: the product of the same factors, for the same bands over the curves. -/
theorem exists_isBracelet_specialize_eq {μ : Set S →₀ ℕ} {b : MullerSkein o P ℤ 1}
    (hb : IsBracelet o P ℤ 1 μ b) :
    ∃ y, IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ y ∧
      specialize o P (1 : ℤˣ) y = b := by
  classical
  obtain ⟨hμ, l, K, hl, hK, rfl⟩ := hb
  refine ⟨_, ⟨hμ, l, K, hl, hK, rfl⟩, ?_⟩
  have hprod : ∀ l' : List (MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
      specialize o P (1 : ℤˣ) l'.prod = (l'.map (specialize o P (1 : ℤˣ))).prod := by
    intro l'
    induction l' with
    | nil => rw [List.prod_nil, List.map_nil, List.prod_nil, MullerBraceletSanity.specialize_one]
    | cons y l' ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, MullerBraceletSanity.specialize_mul, ih]
  rw [hprod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun C _ => ?_)
  simp only [Function.comp_apply]
  split_ifs
  · rw [MullerBraceletSanity.specialize_aeval, MullerBraceletSanity.specialize_mk,
      Polynomial.Chebyshev.map_C]
  · have hpow : ∀ n : ℕ, specialize o P (1 : ℤˣ)
        (mk o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit (K C) ^ n) =
        mk o P ℤ 1 (K C) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, MullerBraceletSanity.specialize_one]
      | succ n ih =>
        rw [pow_succ, pow_succ, MullerBraceletSanity.specialize_mul, ih,
          MullerBraceletSanity.specialize_mk]
    exact hpow _

/-- **The quantum bracelets.**  A basis of `Sk_q(Σ)` whose members are the bracelets over
`ℤ[q, q⁻¹]` of the integer laminations lifts the bracelets exactly when the specialisation
separates its members: the images are bracelets, and every bracelet of `Sk(Σ)` is an image. -/
theorem isBraceletsLift_iff_injOn_of_range_eq
    (hx : range x = {y | ∃ μ, IsBracelet o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit μ y}) :
    IsBraceletsLift o P x ↔ InjOn (specialize o P (1 : ℤˣ)) (range x) := by
  refine ⟨fun h => h.injOn, fun h => ⟨fun y hy => ?_, h, fun b hb => ?_⟩⟩
  · rw [hx] at hy
    obtain ⟨μ, hμ⟩ := hy
    exact ⟨μ, MullerBraceletSanity.isBracelet_specialize o P 1 hμ⟩
  · obtain ⟨μ, hμ⟩ := hb
    obtain ⟨y, hy, rfl⟩ := exists_isBracelet_specialize_eq o P hμ
    exact ⟨y, by rw [hx]; exact ⟨μ, hy⟩, rfl⟩

end Quantum

/-! ### The surface of the entry: no marked points -/

section Unmarked

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {ι : Type*}
  (x : Module.Basis ι ℤ[T;T⁻¹] (MullerSkein o ∅ ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))

/-- On a surface without marked points the bracelets of `Sk(Σ)` are the quantum bracelets at
`q = 1`: each integer lamination has one bracelet, the product of its factors. -/
theorem setOf_isBracelet_eq_setOf_isQuantumBracelet (hE : Module.finrank ℝ E = 2) :
    {b : MullerSkein o ∅ ℤ 1 | ∃ μ, IsBracelet o ∅ ℤ 1 μ b} =
      {b | ∃ μ, IsQuantumBracelet o ∅ ℤ 1 μ b} :=
  Set.ext fun b => exists_congr fun _ =>
    (QuantumBraceletSanity.isQuantumBracelet_iff_isBracelet_of_loops o ∅ ℤ 1
      ⟨hE, finite_empty, empty_subset _⟩
      (fun C _ => inter_empty C) b).symm

/-- **The condition of the positivity conjecture.**  On a surface without marked points a basis
lifts the bracelets exactly when the specialisation maps its members bijectively onto the
quantum bracelets at `q = 1`. -/
theorem isBraceletsLift_iff_bijOn_isQuantumBracelet (hE : Module.finrank ℝ E = 2) :
    IsBraceletsLift o ∅ x ↔ BijOn (specialize o ∅ (1 : ℤˣ)) (range x)
      {b | ∃ μ, IsQuantumBracelet o ∅ ℤ 1 μ b} := by
  rw [IsBraceletsLift, setOf_isBracelet_eq_setOf_isQuantumBracelet o hE]

end Unmarked

/-! ### A real surface: the torus -/

section Torus

open MullerBraceletSanity

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) {ι : Type*}
  (x : Module.Basis ι ℤ[T;T⁻¹]
    (MullerSkein o (∅ : Set (Circle × Circle)) ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))

/-- The Chebyshev polynomial `T_n` of the class in `Sk_q` of the band over the loop
`Circle × {1}` of the torus is sent by the specialisation to the same polynomial of the class of
the band in `Sk`, the bracelet of the loop with the weight `n`. -/
theorem specialize_aeval_torus_loop (n : ℕ) :
    specialize o ∅ (1 : ℤˣ)
        (Polynomial.aeval (mk o ∅ ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
          (linkTangle ∅ Unit isBandFamily_torus_loop)) (Polynomial.Chebyshev.C ℤ[T;T⁻¹] n)) =
      Polynomial.aeval (mk o ∅ ℤ 1 (linkTangle ∅ Unit isBandFamily_torus_loop))
        (Polynomial.Chebyshev.C ℤ n) := by
  rw [specialize_aeval, specialize_mk, Polynomial.Chebyshev.map_C]

/-- **A lift on the torus** has exactly one member over the bracelet `T_n(⟨K⟩)` of the loop
`Circle × {1}` with the weight `n ≥ 1`. -/
theorem existsUnique_specialize_eq_torus_loop (h : IsBraceletsLift o ∅ x) {n : ℕ} (hn : n ≠ 0) :
    ∃! i, specialize o ∅ (1 : ℤˣ) (x i) =
      Polynomial.aeval (mk o ∅ ℤ 1 (linkTangle ∅ Unit isBandFamily_torus_loop))
        (Polynomial.Chebyshev.C ℤ n) :=
  existsUnique_specialize_eq h ((isBracelet_torus_loop_iff o ℤ 1 hn _).2 rfl)

end Torus

/-! ### The surface without points -/

section Empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [IsEmpty S]
  (o : Manifold.Orientation I S) (P : Set S) {ι : Type*}
  (x : Module.Basis ι ℤ[T;T⁻¹] (MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))

/-- **All the lifts on a surface without points.**  There `Sk_q` is `ℤ[q, q⁻¹]`, the unit is the
only bracelet of `Sk`, and a basis lifts the bracelets exactly when the specialisation sends its
members to `1`. -/
theorem isBraceletsLift_iff_of_isEmpty :
    IsBraceletsLift o P x ↔ ∀ i, specialize o P (1 : ℤˣ) (x i) = 1 := by
  have e : ι ≃ Unit :=
    x.indexEquiv (unitBasis o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
  constructor
  · intro h i
    obtain ⟨μ, hμ⟩ := exists_isBracelet_specialize h i
    exact ((isBracelet_iff_of_isEmpty o P ℤ 1 μ _).1 hμ).2
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨0, (isBracelet_iff_of_isEmpty o P ℤ 1 0 _).2 ⟨rfl, h i⟩⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
      rw [e.injective (Subsingleton.elim (e i) (e j))]
    · rintro b ⟨μ, hμ⟩
      exact ⟨_, ⟨e.symm (), rfl⟩,
        (h _).trans ((isBracelet_iff_of_isEmpty o P ℤ 1 μ b).1 hμ).2.symm⟩

end Empty

/-- **A real lift.**  On the surface without points the basis `{1}` of `Sk_q = ℤ[q, q⁻¹]` lifts
the bracelets. -/
theorem isBraceletsLift_unitBasis :
    IsBraceletsLift noPoints ∅
      (unitBasis noPoints ∅ ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) := by
  rw [isBraceletsLift_iff_of_isEmpty]
  intro i
  rw [unitBasis_apply, MullerBraceletSanity.specialize_one]

/-- **Other lifts.**  On the surface without points the basis `{q ^ n}` lifts the bracelets, for
every integer `n`. -/
theorem isBraceletsLift_unitsSMul_unitBasis (n : ℤ) :
    IsBraceletsLift noPoints ∅
      ((unitBasis noPoints ∅ ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit).unitsSMul
        fun _ => (LaurentPolynomial.isUnit_T 1).unit ^ n) :=
  (isBraceletsLift_unitsSMul_zpow noPoints ∅ _ fun _ => n).2 isBraceletsLift_unitBasis

/-- **A basis that is no lift.**  On the surface without points the basis `{-1}` does not lift
the bracelets: its member goes to `-1`, which is no bracelet. -/
theorem not_isBraceletsLift_neg_unitBasis :
    ¬ IsBraceletsLift noPoints ∅
      ((unitBasis noPoints ∅ ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit).unitsSMul
        fun _ => -1) := by
  rw [isBraceletsLift_iff_of_isEmpty]
  intro h
  have h1 := h ()
  rw [Module.Basis.unitsSMul_apply, unitBasis_apply, Units.smul_def, Units.val_neg, Units.val_one,
    specialize_smul_one, map_neg, map_one] at h1
  have h2 := smul_one_injective_of_isEmpty noPoints ∅ ℤ 1 (h1.trans (one_smul ℤ _).symm)
  exact absurd h2 (by decide)

end BraceletsLiftSanity
