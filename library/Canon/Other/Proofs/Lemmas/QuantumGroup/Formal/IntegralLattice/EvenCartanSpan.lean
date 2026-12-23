import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenBinomialSpan
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GenericImage

/-!
# The even part of the Cartan lattice of `U_ℏ`

For a matrix `M` whose rows are moved past the generators by integral multiples of the `d i` and
combine integrally to the `d i H i`, the span over `ℤ[v, v⁻¹]` of the even binomials of the rows
is closed under products, moves past the divided powers into itself, and contains the even
binomials of each `K i`. The diagonal of the `d i` and the inverse Gram matrix are such matrices:
they give the even parts of the lattice of `U_ℏ` and of its simply connected form.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.4 and 5.5.

## Main definitions

* `Canon.FormalQuantumGroup.IsIntegralRows`: the condition on the matrix.
* `Canon.FormalQuantumGroup.evenCartanSpan`: the lattice.

## Main statements

* `Canon.FormalQuantumGroup.isIntegralRows_diagonal`, `isIntegralRows_gramMatrix_inv`.
* `Canon.FormalQuantumGroup.mul_mem_evenCartanSpan`, `exists_dividedE_mul`,
  `exists_mul_dividedF`, `cartanBinomial_mem_evenCartanSpan`.
-/

noncomputable section

open PowerSeries
open Finsupp (single)
open scoped IsMulCommutative

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The rows of `M` are moved past the generators by integral multiples of the `d i`, and each
`d i H i` is a combination of them with integers `c` such that `c j d j` is a multiple of
`d i`. -/
def IsIntegralRows (D : CartanDatum I) (M : Matrix I I ℂ) : Prop :=
  (∀ i j, ∃ n : ℤ, ∑ l, M i l * (D.a l j : ℂ) = (n : ℂ) * (D.d i : ℂ)) ∧
    ∀ i, ∃ c c' : I → ℤ, (∀ j, c j * D.d j = D.d i * c' j) ∧
      ∀ l, ∑ j, (c j : ℂ) * M j l = if i = l then (D.d i : ℂ) else 0

/-- The diagonal of the symmetrisers has integral rows. -/
theorem isIntegralRows_diagonal {D : CartanDatum I} {d : I → ℂˣ}
    (hd : ∀ i, (d i : ℂ) = D.d i) :
    IsIntegralRows D (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
  refine ⟨fun i j ↦ ⟨D.a i j, ?_⟩, fun i ↦ ⟨Pi.single i 1, Pi.single i 1, fun j ↦ ?_, fun l ↦ ?_⟩⟩
  · rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp),
      Matrix.diagonal_apply_eq, hd, mul_comm]
  · rcases eq_or_ne j i with rfl | hj <;> simp [*, mul_comm]
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), Pi.single_eq_same,
      Int.cast_one, one_mul, Matrix.diagonal_apply, hd]

/-- The inverse of the Gram matrix has integral rows: they are the elements of the fundamental
weights. -/
theorem isIntegralRows_gramMatrix_inv {D : CartanDatum I} {d : I → ℂˣ}
    (hd : ∀ i, (d i : ℂ) = D.d i) (hdet : IsUnit (gramMatrix D.a d).det) :
    IsIntegralRows D (gramMatrix D.a d)⁻¹ := by
  have hsym : ∀ i j, (D.d i : ℂ) * D.a i j = D.d j * D.a j i := fun i j ↦ by
    exact_mod_cast D.symmetrizable i j
  have hne : ∀ i, (D.d i : ℂ) ≠ 0 := fun i ↦ hd i ▸ (d i).ne_zero
  have hG : ∀ i j, gramMatrix D.a d i j = (D.a j i : ℂ) * (D.d i : ℂ)⁻¹ := fun i j ↦ by
    rw [gramMatrix, Matrix.of_apply, Units.val_inv_eq_inv_val, hd]
  refine ⟨fun i j ↦ ⟨if i = j then 1 else 0, ?_⟩, fun i ↦ ⟨fun j ↦ D.a j i, fun j ↦ D.a i j,
    fun j ↦ ?_, fun l ↦ ?_⟩⟩
  · have h : ∀ l, (D.a l j : ℂ) = (D.d j : ℂ) * gramMatrix D.a d l j := fun l ↦ by
      have := hne l
      rw [hG]
      field_simp
      rw [mul_comm, hsym l j]
    calc ∑ l, (gramMatrix D.a d)⁻¹ i l * (D.a l j : ℂ)
        = (D.d j : ℂ) * ((gramMatrix D.a d)⁻¹ * gramMatrix D.a d) i j := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [h l]; ring
      _ = _ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
          split_ifs with e <;> simp [*]
  · linarith [D.symmetrizable i j, mul_comm (D.a j i) (D.d j : ℤ)]
  · calc ∑ j, ((D.a j i : ℤ) : ℂ) * (gramMatrix D.a d)⁻¹ j l
        = (D.d i : ℂ) * (gramMatrix D.a d * (gramMatrix D.a d)⁻¹) i l := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have := hne i
          rw [hG]
          field_simp
      _ = _ := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply]
          split_ifs <;> simp

variable (a : I → I → ℤ) (d : I → ℂˣ) (M : Matrix I I ℂ)

/-- The span over `ℤ[v, v⁻¹]` of the products of even binomials of the rows of a matrix. -/
def evenCartanSpan : Submodule ↥formalParameterHom.range (FormalQuantumGroup a d) :=
  Submodule.span _ (Set.range (evenCartanMonomial a d M))

/-- The rows as classes generate a commutative algebra, on which polynomials are evaluated. -/
def rowHom : MvPolynomial I ℂ →ₐ[ℂ] FormalQuantumGroup a d :=
  let s : Set (FormalQuantumGroup a d) := Set.range fun i ↦ constClass a d (cartanRow M i)
  haveI := Algebra.isMulCommutative_adjoin ℂ (s := s) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (commute_constClass_cartanRow a d M i j).eq)
  (Algebra.adjoin ℂ s).val.comp (MvPolynomial.aeval fun i ↦
    (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ s))

omit [DecidableEq I] in
/-- The variables go to the rows. -/
theorem rowHom_X (i : I) : rowHom a d M (MvPolynomial.X i) = constClass a d (cartanRow M i) := by
  simp [rowHom]

omit [DecidableEq I] in
/-- Polynomials in the rows are classes of constants. -/
theorem rowHom_mem_range (p : MvPolynomial I ℂ) : rowHom a d M p ∈ (constClass a d).range := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, rowHom_X]; exact mul_mem hp (AlgHom.mem_range_self _ _)

/-- The rows, in the classes of constants. -/
def rowHomRange : MvPolynomial I ℂ →ₐ[ℂ] (constClass a d).range :=
  (rowHom a d M).codRestrict _ (rowHom_mem_range a d M)

/-- A series in the variables as an element of `U_ℏ`. -/
def seriesInRows : VariableSeries I →+* FormalQuantumGroup a d where
  toFun f := mk a d (symbolLift a d (mapAlgHom (rowHomRange a d M) f))
  map_one' := by
    rw [mk_eq_of_rangeRestrict (y := 1) (by rw [mapAlgHom_symbolLift, map_one, map_one]), map_one]
  map_mul' u v := by
    rw [← map_mul (mk a d)]
    exact mk_eq_of_rangeRestrict (by simp [mapAlgHom_symbolLift])
  map_zero' := by
    rw [mk_eq_of_rangeRestrict (y := 0) (by rw [mapAlgHom_symbolLift, map_zero, map_zero]),
      map_zero]
  map_add' u v := by
    rw [← map_add (mk a d)]
    exact mk_eq_of_rangeRestrict (by simp [mapAlgHom_symbolLift])

variable {a d M}

omit [DecidableEq I] in
/-- A series in the variables with the coefficients of a series of symbols. -/
theorem seriesInRows_eq_mk {f : VariableSeries I} {x : PowerSeries (Free I ℂ)}
    (h : mapAlgHom (rowHom a d M) f = mapAlgHom (constClass a d) x) :
    seriesInRows a d M f = mk a d x := by
  refine mk_eq_of_rangeRestrict ((mapAlgHom_symbolLift _).trans (PowerSeries.ext fun n ↦
    Subtype.ext ?_))
  simpa [mapAlgHom_apply, rowHomRange] using congrArg (coeff n) h

omit [DecidableEq I] in
/-- Scalar series go to scalars. -/
theorem seriesInRows_scalarSeries_mul (s : PowerSeries ℂ) (f : VariableSeries I) :
    seriesInRows a d M (scalarSeries s * f) = s • seriesInRows a d M f := by
  rw [map_mul, seriesInRows_eq_mk (x := scalarSeries s)
    (by rw [mapAlgHom_scalarSeries, mapAlgHom_scalarSeries]), Algebra.smul_def]
  rfl

omit [DecidableEq I] in
/-- Exponentials go to exponentials. -/
theorem seriesInRows_expSeries (p : MvPolynomial I ℂ) {x : Free I ℂ}
    (h : rowHom a d M p = constClass a d x) :
    seriesInRows a d M (expSeries (k := ℂ) p) = mk a d (expSeries (k := ℂ) x) :=
  seriesInRows_eq_mk (by rw [mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, h])

omit [DecidableEq I] in
/-- Binomials go to binomials. -/
theorem seriesInRows_evenCartanSeries (c : ℂ) (n : ℕ) (p : MvPolynomial I ℂ) {x : Free I ℂ}
    (h : rowHom a d M p = constClass a d x) :
    seriesInRows a d M (evenCartanSeries c p n) = mk a d (evenCartanSeries c x n) :=
  seriesInRows_eq_mk (by rw [mapAlgHom_evenCartanSeries, mapAlgHom_evenCartanSeries, h])

section Datum

variable {D : CartanDatum I}

omit [DecidableEq I] in
/-- The products of binomials go to the products of binomials of the rows. -/
theorem seriesInRows_variableBinomial (hd : ∀ i, (d i : ℂ) = D.d i) (κ : I → ℕ) :
    seriesInRows a d M (variableBinomial D.d κ) = evenCartanMonomial a d M κ := by
  rw [variableBinomial, ← Finset.noncommProd_eq_prod, evenCartanMonomial]
  refine (Finset.map_noncommProd _ _ _ (seriesInRows a d M)).trans
    (Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _)
  rw [← hd i]
  exact seriesInRows_evenCartanSeries _ _ _ (rowHom_X a d M i)

omit [DecidableEq I] in
/-- The lattice is the image of the lattice in the variables. -/
theorem mem_evenCartanSpan_iff (hd : ∀ i, (d i : ℂ) = D.d i) {x : FormalQuantumGroup a d} :
    x ∈ evenCartanSpan a d M ↔ ∃ f ∈ binomialSpan D.d, seriesInRows a d M f = x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨κ, rfl⟩ := hy
      exact ⟨_, Submodule.subset_span ⟨κ, rfl⟩, seriesInRows_variableBinomial hd κ⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨f, hf, rfl⟩ := hu
      obtain ⟨g, hg, rfl⟩ := hv
      exact ⟨f + g, add_mem hf hg, map_add _ _ _⟩
    | smul r u _ hu =>
      obtain ⟨f, hf, rfl⟩ := hu
      exact ⟨r • f, Submodule.smul_mem _ _ hf, by
        rw [subring_smul_eq, seriesInRows_scalarSeries_mul, Subring.smul_def]⟩
  · rintro ⟨f, hf, rfl⟩
    induction hf using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨κ, rfl⟩ := hy
      rw [seriesInRows_variableBinomial hd]
      exact Submodule.subset_span ⟨κ, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul r u _ hu =>
      rw [subring_smul_eq, seriesInRows_scalarSeries_mul, ← Subring.smul_def]
      exact Submodule.smul_mem _ _ hu

end Datum

variable {D : CartanDatum I} {d : I → ℂˣ} (hd : ∀ i, (d i : ℂ) = D.d i)
include hd

omit [DecidableEq I] in
/-- One is in the lattice. -/
theorem one_mem_evenCartanSpan : (1 : FormalQuantumGroup D.a d) ∈ evenCartanSpan D.a d M :=
  (mem_evenCartanSpan_iff hd).2 ⟨1, one_mem_binomialSpan, map_one _⟩

omit [DecidableEq I] in
/-- The lattice is closed under products. -/
theorem mul_mem_evenCartanSpan {x y : FormalQuantumGroup D.a d}
    (hx : x ∈ evenCartanSpan D.a d M) (hy : y ∈ evenCartanSpan D.a d M) :
    x * y ∈ evenCartanSpan D.a d M := by
  obtain ⟨f, hf, rfl⟩ := (mem_evenCartanSpan_iff hd).1 hx
  obtain ⟨g, hg, rfl⟩ := (mem_evenCartanSpan_iff hd).1 hy
  exact (mem_evenCartanSpan_iff hd).2
    ⟨f * g, binomialSpan_mul_mem (fun i ↦ (D.d_pos i).ne') hf hg, map_mul _ _ _⟩

variable (hM : IsIntegralRows D M)
include hM

omit hd in
/-- An element of weight `± α_j` moves past the rows by the shifts of the variables. -/
theorem exists_shift (j : I) (s : ℤ) : ∃ N : I → ℤ, ∀ (g : Free I ℂ),
    (∀ i, constClass D.a d (freeH i) * constClass D.a d g =
      constClass D.a d g * constClass D.a d (freeH i) +
        ((s * D.a i j : ℤ) : ℂ) • constClass D.a d g) →
    ∀ f : VariableSeries I,
      seriesInRows D.a d M f * mk D.a d (PowerSeries.C g) =
          mk D.a d (PowerSeries.C g) * seriesInRows D.a d M (shiftVariables D.d N f) ∧
        mk D.a d (PowerSeries.C g) * seriesInRows D.a d M f =
          seriesInRows D.a d M (shiftVariables D.d (-N) f) * mk D.a d (PowerSeries.C g) := by
  choose n hn using hM.1
  refine ⟨fun i ↦ s * n i j, fun g hg ↦ ?_⟩
  set G := constClass D.a d g
  have hrow : ∀ i, constClass D.a d (cartanRow M i) * G = G * (constClass D.a d (cartanRow M i) +
      (((s * n i j : ℤ) : ℂ) * (D.d i : ℂ)) • (1 : FormalQuantumGroup D.a d)) := by
    intro i
    simp only [cartanRow, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, hg, smul_add,
      Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_smul_comm, mul_one, smul_smul]
    congr 1
    rw [← Finset.sum_smul, Int.cast_mul, mul_assoc, ← hn, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by push_cast; ring
  have hneg : ∀ i, G * constClass D.a d (cartanRow M i) = (constClass D.a d (cartanRow M i) +
      (((-(s * n i j) : ℤ) : ℂ) * (D.d i : ℂ)) • (1 : FormalQuantumGroup D.a d)) * G := by
    intro i
    rw [add_mul, hrow, smul_mul_assoc, one_mul, mul_add, mul_smul_comm, mul_one, add_assoc,
      ← add_smul, Int.cast_neg, neg_mul, add_neg_cancel, zero_smul, add_zero]
  have hC : ∀ c : ℂ, rowHom D.a d M (MvPolynomial.C c) = c • (1 : FormalQuantumGroup D.a d) :=
    fun c ↦ by rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  have hright : ∀ (c : I → ℂ), (∀ i, constClass D.a d (cartanRow M i) * G =
        G * (constClass D.a d (cartanRow M i) + c i • (1 : FormalQuantumGroup D.a d))) →
      ∀ p : MvPolynomial I ℂ, rowHom D.a d M p * G = G * rowHom D.a d M
        (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)) p) := by
    intro c hc p
    induction p using MvPolynomial.induction_on with
    | C r => simp [hC]
    | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, map_add, rowHom_X, hC]
      rw [mul_assoc, hc i, ← mul_assoc, hp, mul_assoc]
  have hleft : ∀ (c : I → ℂ), (∀ i, G * constClass D.a d (cartanRow M i) =
        (constClass D.a d (cartanRow M i) + c i • (1 : FormalQuantumGroup D.a d)) * G) →
      ∀ p : MvPolynomial I ℂ, G * rowHom D.a d M p = rowHom D.a d M
        (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)) p) * G := by
    intro c hc p
    induction p using MvPolynomial.induction_on with
    | C r => simp [hC]
    | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, map_add, rowHom_X, hC]
      rw [← mul_assoc, hp, mul_assoc, hc i, ← mul_assoc]
  intro f
  obtain ⟨x, hx⟩ : ∃ x, seriesInRows D.a d M f = mk D.a d x ∧
      mapAlgHom (constClass D.a d) x = mapAlgHom (rowHom D.a d M) f :=
    ⟨_, rfl, PowerSeries.ext fun m ↦ by
      simpa [mapAlgHom_apply, Subtype.ext_iff, rowHomRange] using
        congrArg (coeff m) (mapAlgHom_symbolLift (mapAlgHom (rowHomRange D.a d M) f))⟩
  have key : ∀ N : I → ℤ, ∃ y, seriesInRows D.a d M (shiftVariables D.d N f) = mk D.a d y ∧
      mapAlgHom (constClass D.a d) y = mapAlgHom (rowHom D.a d M) (shiftVariables D.d N f) :=
    fun N ↦ ⟨_, rfl, PowerSeries.ext fun m ↦ by
      simpa [mapAlgHom_apply, Subtype.ext_iff, rowHomRange] using congrArg (coeff m)
        (mapAlgHom_symbolLift (mapAlgHom (rowHomRange D.a d M) (shiftVariables D.d N f)))⟩
  obtain ⟨y, hy, hy'⟩ := key fun i ↦ s * n i j
  obtain ⟨z, hz, hz'⟩ := key (-fun i ↦ s * n i j)
  have hC : mapAlgHom (constClass D.a d) (PowerSeries.C g) = PowerSeries.C G :=
    PowerSeries.ext fun m ↦ by by_cases h : m = 0 <;> simp [mapAlgHom_apply, coeff_C, h, G]
  refine ⟨?_, ?_⟩
  · rw [hx.1, hy, ← map_mul, ← map_mul]
    refine mk_congr ?_
    rw [map_mul, map_mul, hC, hx.2, hy']
    ext m : 1
    simp only [coeff_C_mul, coeff_mul_C, shiftVariables, mapAlgHom_apply, coeff_map,
      RingHom.coe_coe]
    exact hright _ hrow _
  · rw [hx.1, hz, ← map_mul, ← map_mul]
    refine mk_congr ?_
    rw [map_mul, map_mul, hC, hx.2, hz']
    ext m : 1
    simp only [coeff_C_mul, coeff_mul_C, shiftVariables, mapAlgHom_apply, coeff_map,
      RingHom.coe_coe, Pi.neg_apply]
    exact hleft _ hneg _

/-- A power of a generator of negative weight moves to the left of the lattice. -/
theorem exists_mul_F_pow (j : I) (r : ℕ) {x : FormalQuantumGroup D.a d}
    (hx : x ∈ evenCartanSpan D.a d M) :
    ∃ y ∈ evenCartanSpan D.a d M, x * F D.a d j ^ r = F D.a d j ^ r * y := by
  obtain ⟨N, hN⟩ := exists_shift (d := d) hM j (-1)
  obtain ⟨f, hf, rfl⟩ := (mem_evenCartanSpan_iff hd).1 hx
  induction r generalizing f with
  | zero => exact ⟨_, hx, by simp⟩
  | succ r ih =>
    have hg := shiftVariables_mem_binomialSpan (fun i ↦ (D.d_pos i).ne') N hf
    obtain ⟨y, hy, e⟩ := ih _ hg ((mem_evenCartanSpan_iff hd).2 ⟨_, hg, rfl⟩)
    have h1 := (hN (freeF j)
      (fun i ↦ by simpa using constClass_H_mul_F (a := D.a) (d := d) i j) f).1
    refine ⟨y, hy, ?_⟩
    have hF : F D.a d j = mk D.a d (PowerSeries.C (freeF j : Free I ℂ)) := rfl
    rw [pow_succ', ← mul_assoc, hF, h1, mul_assoc, ← hF, e, mul_assoc]

/-- A divided power of a generator of negative weight moves to the left of the lattice. -/
theorem exists_mul_dividedF (j : I) (r : ℕ) {x : FormalQuantumGroup D.a d}
    (hx : x ∈ evenCartanSpan D.a d M) :
    ∃ y ∈ evenCartanSpan D.a d M, x * dividedF D.a d j r = dividedF D.a d j r * y := by
  obtain ⟨y, hy, e⟩ := exists_mul_F_pow hd hM j r hx
  exact ⟨y, hy, by rw [dividedF, mul_smul_comm, smul_mul_assoc, e]⟩

/-- A power of a generator of positive weight moves to the right of the lattice. -/
theorem exists_E_pow_mul (j : I) (r : ℕ) {x : FormalQuantumGroup D.a d}
    (hx : x ∈ evenCartanSpan D.a d M) :
    ∃ y ∈ evenCartanSpan D.a d M, E D.a d j ^ r * x = y * E D.a d j ^ r := by
  obtain ⟨N, hN⟩ := exists_shift (d := d) hM j 1
  obtain ⟨f, hf, rfl⟩ := (mem_evenCartanSpan_iff hd).1 hx
  induction r generalizing f with
  | zero => exact ⟨_, hx, by simp⟩
  | succ r ih =>
    have hg := shiftVariables_mem_binomialSpan (fun i ↦ (D.d_pos i).ne') (-N) hf
    obtain ⟨y, hy, e⟩ := ih _ hg ((mem_evenCartanSpan_iff hd).2 ⟨_, hg, rfl⟩)
    have h1 := (hN (freeE j)
      (fun i ↦ by simpa using constClass_H_mul_E (a := D.a) (d := d) i j) f).2
    refine ⟨y, hy, ?_⟩
    have hE : E D.a d j = mk D.a d (PowerSeries.C (freeE j : Free I ℂ)) := rfl
    rw [pow_succ, mul_assoc, hE, h1, ← hE, ← mul_assoc, e, mul_assoc]

/-- A divided power of a generator of positive weight moves to the right of the lattice. -/
theorem exists_dividedE_mul (j : I) (r : ℕ) {x : FormalQuantumGroup D.a d}
    (hx : x ∈ evenCartanSpan D.a d M) :
    ∃ y ∈ evenCartanSpan D.a d M, dividedE D.a d j r * x = y * dividedE D.a d j r := by
  obtain ⟨y, hy, e⟩ := exists_E_pow_mul hd hM j r hx
  exact ⟨y, hy, by rw [dividedE, mul_smul_comm, smul_mul_assoc, e]⟩

/-- The binomials of the `K i` times their even powers are in the lattice. -/
theorem cartanBinomial_mem_evenCartanSpan (i : I) (m u : ℤ) (t : ℕ) :
    K D.a d ((2 * m) • single i (1 : ℤ)) * mk D.a d (evenCartanSeries (d i : ℂ)
      ((d i : ℂ) • freeH i + ((u : ℂ) * (d i : ℂ)) • (1 : Free I ℂ)) t) ∈
      evenCartanSpan D.a d M := by
  obtain ⟨c, c', hc, hrow⟩ := hM.2 i
  refine (mem_evenCartanSpan_iff hd).2
    ⟨_, binomial_combination_mem (fun i ↦ (D.d_pos i).ne') i c c' (m • c) hc u t, ?_⟩
  have hlin : rowHom D.a d M (∑ j, (c j : ℂ) • (MvPolynomial.X j : MvPolynomial I ℂ)) =
      constClass D.a d ((d i : ℂ) • freeH i) := by
    simp only [map_sum, map_smul, rowHom_X, cartanRow, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hrow, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, hd]
  rw [map_mul, hd i, seriesInRows_evenCartanSeries (D.d i : ℂ) t _
    (x := (D.d i : ℂ) • freeH i + ((u : ℂ) * (D.d i : ℂ)) • (1 : Free I ℂ))
    (by simp only [map_add, hlin, map_smul, map_one, hd]),
    variableExp, seriesInRows_expSeries _ (x := cartanSymbol d ((2 * m) • single i (1 : ℤ))),
    ← K_eq_mk]
  rw [show (∑ j, ((m • c) j : ℂ) • (MvPolynomial.X j : MvPolynomial I ℂ)) =
      (m : ℂ) • ∑ j, (c j : ℂ) • (MvPolynomial.X j : MvPolynomial I ℂ) by
    simp [Finset.smul_sum, smul_smul], map_smul, hlin, ← map_smul, cartanSymbol,
    Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl.symm]) (by simp), smul_smul]
  congr 2
  simp [half, eq_ratCast]
  ring

end Canon.FormalQuantumGroup

end
