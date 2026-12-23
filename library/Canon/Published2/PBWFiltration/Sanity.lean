import Canon.Algebra.Lie.UniversalEnveloping.Filtration
import Canon.Published2.PBWFiltration
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.NoncommRing

/-!
# Tests for the PBW filtration of a universal enveloping algebra

* The terms of negative degree vanish, the term of degree `0` consists of the scalars, and the term
  of degree `p` is the `p`-th power of the sum of the scalars and the Lie algebra. So the filtration
  agrees with `UniversalEnvelopingAlgebra.standardFiltration`, which is indexed by natural numbers.
* The filtration is increasing, multiplicative and exhaustive.
* The commutator of elements of degrees `p` and `q` has degree `p + q - 1`.
* For the one-dimensional Lie algebra the algebra consists of the polynomials in one variable, with
  their filtration by the degree.
-/

namespace Published2.PBWFiltration.Sanity

open UniversalEnvelopingAlgebra Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The terms of negative degree vanish. -/
theorem filtration_of_neg {p : ℤ} (hp : p < 0) : filtration R L p = ⊥ :=
  Submodule.span_eq_bot.2 fun _ ⟨l, hl, _⟩ => by omega

/-- The product of at most `p` elements of the Lie algebra has degree at most `p`. -/
theorem prod_mem {p : ℤ} {l : List L} (hl : l.length ≤ p) : (l.map (ι R)).prod ∈ filtration R L p :=
  Submodule.subset_span ⟨l, hl, rfl⟩

/-- The filtration is increasing. -/
theorem monotone_filtration : Monotone (filtration R L) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨l, hl, e⟩ => ⟨l, hl.trans h, e⟩

/-- The filtration is multiplicative. -/
theorem mul_mem {p q : ℤ} {u v : UniversalEnvelopingAlgebra R L} (hu : u ∈ filtration R L p)
    (hv : v ∈ filtration R L q) : u * v ∈ filtration R L (p + q) := by
  have h : filtration R L p * filtration R L q ≤ filtration R L (p + q) := by
    rw [filtration, filtration, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨l ++ m, by rw [List.length_append]; omega, by rw [List.map_append, List.prod_append]⟩
  exact h (Submodule.mul_mem_mul hu hv)

/-- The term of degree `0` consists of the scalars. -/
theorem filtration_zero : filtration R L 0 = 1 := by
  rw [Submodule.one_eq_span, filtration]
  congr 1
  ext u
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain rfl := List.length_eq_zero_iff.1 (by omega : l.length = 0)
    rfl
  · rintro rfl
    exact ⟨[], le_rfl, rfl⟩

/-- The term of degree `p` is the `p`-th power of the sum of the scalars and the Lie algebra. -/
theorem filtration_natCast (p : ℕ) :
    filtration R L p = (1 ⊔ LinearMap.range (ι R : L →ₗ⁅R⁆ _).toLinearMap) ^ p := by
  set M := 1 ⊔ LinearMap.range (ι R : L →ₗ⁅R⁆ _).toLinearMap
  have h1 : (1 : UniversalEnvelopingAlgebra R L) ∈ M :=
    Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩)
  apply le_antisymm
  · rw [filtration, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    induction p generalizing l with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.1 (by omega : l.length = 0)
      exact Submodule.mem_one.2 ⟨1, map_one _⟩
    | succ p ih =>
      rw [pow_succ']
      cases l with
      | nil => simpa using Submodule.mul_mem_mul h1 (ih [] (by simp))
      | cons x l =>
        rw [List.map_cons, List.prod_cons]
        refine Submodule.mul_mem_mul (Submodule.mem_sup_right ⟨x, rfl⟩) (ih l ?_)
        rw [List.length_cons] at hl
        omega
  · have hM : M ≤ filtration R L 1 := by
      refine sup_le ?_ ?_
      · exact filtration_zero.ge.trans (monotone_filtration zero_le_one)
      · rintro _ ⟨x, rfl⟩
        simpa using prod_mem (R := R) (l := [x]) (p := 1) le_rfl
    induction p with
    | zero => exact filtration_zero.ge
    | succ p ih =>
      rw [pow_succ', Submodule.mul_le, Nat.cast_succ, add_comm]
      exact fun u hu v hv => mul_mem (hM hu) (ih hv)

/-- The filtration agrees with the one indexed by the natural numbers. -/
theorem filtration_eq_standardFiltration (p : ℕ) : filtration R L p = standardFiltration R L p :=
  filtration_natCast p

/-- The filtration is exhaustive. -/
theorem exists_mem (u : UniversalEnvelopingAlgebra R L) : ∃ p, u ∈ filtration R L p := by
  let S : Subalgebra R (UniversalEnvelopingAlgebra R L) :=
    { carrier := {u | ∃ p, u ∈ filtration R L p}
      mul_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, mul_mem hp hq⟩
      add_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨max p q,
        add_mem (monotone_filtration (le_max_left p q) hp)
          (monotone_filtration (le_max_right p q) hq)⟩
      algebraMap_mem' := fun r => ⟨0, filtration_zero.ge (Submodule.mem_one.2 ⟨r, rfl⟩)⟩ }
  let f : L →ₗ⁅R⁆ S :=
    { toFun := fun x => ⟨ι R x, 1, by simpa using prod_mem (R := R) (l := [x]) (p := 1) le_rfl⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun r x => Subtype.ext (map_smul _ r x)
      map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie _ x y) }
  have h : S.val.comp (lift R f) = AlgHom.id R _ := by
    ext x
    exact congrArg Subtype.val (lift_ι_apply R f x)
  obtain ⟨p, hp⟩ := (lift R f u).2
  have hu : (lift R f u : UniversalEnvelopingAlgebra R L) = u := AlgHom.congr_fun h u
  exact ⟨p, hu ▸ hp⟩

/-- The commutator of elements of degrees `p` and `q` has degree `p + q - 1`. -/
theorem commutator_mem {p q : ℤ} {u v : UniversalEnvelopingAlgebra R L} (hu : u ∈ filtration R L p)
    (hv : v ∈ filtration R L q) : u * v - v * u ∈ filtration R L (p + q - 1) := by
  have hι (x : L) : ι R x ∈ filtration R L 1 := by
    simpa using prod_mem (R := R) (l := [x]) (p := 1) le_rfl
  -- the commutator with an element of the Lie algebra does not raise the degree
  have key (x : L) {q : ℤ} {v : UniversalEnvelopingAlgebra R L} (hv : v ∈ filtration R L q) :
      ι R x * v - v * ι R x ∈ filtration R L q := by
    induction hv using Submodule.span_induction with
    | zero => simp
    | add v w _ _ hv hw => convert add_mem hv hw using 1; noncomm_ring
    | smul r v _ hv => convert Submodule.smul_mem _ r hv using 1; simp [smul_sub]
    | mem v hv =>
      obtain ⟨l, hl, rfl⟩ := hv
      induction l generalizing q with
      | nil => simp
      | cons y l ih =>
        rw [List.length_cons] at hl
        have h1 : ι R ⁅x, y⁆ * (l.map (ι R)).prod ∈ filtration R L q :=
          prod_mem (l := ⁅x, y⁆ :: l) (by simpa using hl)
        have h2 := mul_mem (hι y) (ih (q := q - 1) (by push_cast at hl; omega))
        rw [add_sub_cancel] at h2
        convert add_mem h1 h2 using 1
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, List.map_cons, List.prod_cons]
        noncomm_ring
  induction hu using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => convert add_mem hu hw using 1; noncomm_ring
  | smul r u _ hu => convert Submodule.smul_mem _ r hu using 1; simp [smul_sub]
  | mem u hu =>
    obtain ⟨l, hl, rfl⟩ := hu
    induction l generalizing p with
    | nil => simp
    | cons y l ih =>
      rw [List.length_cons] at hl
      have hl' : (l.length : ℤ) ≤ p - 1 := by push_cast at hl; omega
      have h1 := mul_mem (hι y) (ih hl')
      have h2 := mul_mem (key y hv) (prod_mem (R := R) hl')
      rw [show 1 + (p - 1 + q - 1) = p + q - 1 by ring] at h1
      rw [show q + (p - 1) = p + q - 1 by ring] at h2
      convert add_mem h1 h2 using 1
      rw [List.map_cons, List.prod_cons]
      noncomm_ring

end General

/-- The Lie algebra homomorphism from the one-dimensional Lie algebra to the polynomials that sends
the generator to the variable. -/
noncomputable def lineToPolynomial (R : Type*) [CommRing R] : R →ₗ⁅R⁆ R[X] where
  toLinearMap := LinearMap.toSpanSingleton R R[X] X
  map_lie' {a b} := by
    simp [LieRing.of_associative_ring_bracket, mul_comm]

/-- For the one-dimensional Lie algebra, every element is a polynomial in the generator, and it has
degree at most `p` for the filtration when the polynomial has degree at most `p`. -/
theorem line {R : Type*} [CommRing R] :
    Function.Bijective (aeval (ι R (1 : R)) : R[X] →ₐ[R] UniversalEnvelopingAlgebra R R) ∧
      ∀ (f : R[X]) (p : ℤ), aeval (ι R (1 : R)) f ∈ filtration R R p ↔
        ∀ n : ℕ, p < n → f.coeff n = 0 := by
  have h0 (r : R) : lift R (lineToPolynomial R) (ι R r) = r • X := lift_ι_apply R _ r
  have h1 (f : R[X]) : lift R (lineToPolynomial R) (aeval (ι R (1 : R)) f) = f := by
    rw [← aeval_algHom_apply, h0, one_smul, aeval_X_left_apply]
  have h2 : (aeval (ι R (1 : R))).comp (lift R (lineToPolynomial R)) = AlgHom.id R _ := by
    ext r
    change aeval (ι R (1 : R)) (lift R (lineToPolynomial R) (ι R r)) = ι R r
    rw [h0, map_smul, aeval_X, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective
    (AlgHom.congr_fun h2)⟩, fun f p => ⟨fun h n hn => ?_, fun h => ?_⟩⟩
  · rw [← h1 f]
    generalize aeval (ι R (1 : R)) f = u at h
    induction h using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, coeff_add, hu, hv, add_zero]
    | smul r u _ hu => rw [map_smul, coeff_smul, hu, smul_zero]
    | mem u hu =>
      obtain ⟨l, hl, rfl⟩ := hu
      have h3 : lift R (lineToPolynomial R) (l.map (ι R)).prod = l.prod • X ^ l.length := by
        clear hl
        induction l with
        | nil => simp
        | cons r l ih =>
          rw [List.map_cons, List.prod_cons, map_mul, h0, ih, List.prod_cons, List.length_cons,
            smul_mul_smul_comm, pow_succ']
      rw [h3, coeff_smul, coeff_X_pow, if_neg (by omega), smul_zero]
  · rw [aeval_eq_sum_range]
    refine sum_mem fun n _ => ?_
    by_cases hn : p < n
    · rw [h n hn, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨List.replicate n 1, ?_, by simp⟩)
      simpa using hn

end Published2.PBWFiltration.Sanity
