/-
Tests of normalised Cartan data and of factors of type `G₂`.
-/
import Canon.RootSystem.Datum
import Canon.RootSystem.Basic
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests of `Canon.RootSystem.Datum`

The data are the Cartan data of the types `A_n`, `B₂`, `G₂` of
`Canon.Lemmas.QuantumGroup.CartanExamples`, in which the short simple roots have symmetrizer
`1`, and five further data defined here:

* `scaledA1`: the type `A₁` with symmetrizer `2`, the invariant form of `sl₂` scaled by `2`;
* `typeA1A1Scaled`: the type `A₁ × A₁` with symmetrizers `(1, 2)`, normalised on the first
  factor only;
* `typeG2A1`: the type `G₂ × A₁`;
* `typeG2Tail`: a datum of rank three whose first two indices carry the Cartan matrix of `G₂`
  and whose second index is joined to the third;
* `typeG2Head`: the same with the first index joined to the third.

The normalisation determines the symmetrizers of a Cartan matrix (`IsNormalized.d_eq`): the
invariant form with a simple root of square length `2` in every component is unique.
-/

namespace QuantumGroup

namespace CartanDatum

section Data

/-- The Cartan datum of type `A₁` with symmetrizer `2`: the simple root has square length
`4`. -/
def scaledA1 : CartanDatum (Fin 1) where
  cartan := !![2]
  d := ![2]
  cartan_diag := by decide
  cartan_nonpos := fun i j h => absurd (Subsingleton.elim i j) h
  d_pos := by decide
  symm := by decide

/-- The Cartan datum of type `A₁ × A₁` with symmetrizers `(1, 2)`. -/
def typeA1A1Scaled : CartanDatum (Fin 2) where
  cartan := !![2, 0; 0, 2]
  d := ![1, 2]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- The Cartan datum of type `G₂ × A₁`, with symmetrizers `(1, 3, 1)`. -/
def typeG2A1 : CartanDatum (Fin 3) where
  cartan := !![2, -3, 0; -1, 2, 0; 0, 0, 2]
  d := ![1, 3, 1]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- A Cartan datum of rank three, with symmetrizers `(1, 3, 3)`: the first two indices carry
the Cartan matrix of `G₂`, and the second index is joined to the third.  It is not of finite
type. -/
def typeG2Tail : CartanDatum (Fin 3) where
  cartan := !![2, -3, 0; -1, 2, -1; 0, -1, 2]
  d := ![1, 3, 3]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- A Cartan datum of rank three, with symmetrizers `(1, 3, 1)`: the first two indices carry
the Cartan matrix of `G₂`, and the first index is joined to the third.  It is not of finite
type. -/
def typeG2Head : CartanDatum (Fin 3) where
  cartan := !![2, -3, -1; -1, 2, 0; -1, 0, 2]
  d := ![1, 3, 1]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

end Data

section Normalized

variable {I : Type*} (C : CartanDatum I)

/-- A datum all of whose symmetrizers are `1` is normalised. -/
theorem isNormalized_of_forall_d_eq_one [Finite I] (h : ∀ i, C.d i = 1) : C.IsNormalized :=
  fun _ hS _ => ⟨hS.choose, hS.choose_spec, h _⟩

/-- The type `A_n`, with all roots of square length `2`, is normalised. -/
theorem isNormalized_typeA (n : ℕ) : (typeA n).IsNormalized :=
  isNormalized_of_forall_d_eq_one _ fun _ => rfl

/-- The type `B₂` with symmetrizers `(1, 2)` is normalised. -/
theorem isNormalized_typeB2 : typeB2.IsNormalized := by decide

/-- The type `G₂` with symmetrizers `(1, 3)` is normalised. -/
theorem isNormalized_typeG2 : typeG2.IsNormalized := by decide

/-- The type `G₂ × A₁` with symmetrizers `(1, 3, 1)` is normalised. -/
theorem isNormalized_typeG2A1 : typeG2A1.IsNormalized := by decide

/-- The type `A₁` with symmetrizer `2` is not normalised: its roots have square length `4`. -/
theorem not_isNormalized_scaledA1 : ¬ scaledA1.IsNormalized := by decide

/-- The type `A₁ × A₁` with symmetrizers `(1, 2)` is not normalised, although one symmetrizer
is `1`: the second factor has none. -/
theorem not_isNormalized_typeA1A1Scaled : ¬ typeA1A1Scaled.IsNormalized := by decide

/-- In a normalised datum with a nonempty index set some symmetrizer is `1`. -/
theorem IsNormalized.exists_d_eq_one [Fintype I] [Nonempty I] (h : C.IsNormalized) :
    ∃ j, C.d j = 1 := by
  obtain ⟨j, -, hj⟩ := h Finset.univ Finset.univ_nonempty
    (fun _ _ j hj => absurd (Finset.mem_univ j) hj)
  exact ⟨j, hj⟩

/-- Every component of a normalised datum has a simple root of square length `2` for the
invariant form: each index set closed under the links of the Dynkin diagram, if not empty,
contains an index `j` with `(α_j, α_j) = 2`. -/
theorem IsNormalized.exists_rootNorm_eq_two [Fintype I] [DecidableEq I] (h : C.IsNormalized)
    (S : Finset I) (hS : S.Nonempty) (hc : ∀ i ∈ S, ∀ j ∉ S, C.cartan i j = 0) :
    ∃ j ∈ S, C.rootNorm (Pi.single j 1) = 2 := by
  obtain ⟨j, hjS, hj⟩ := h S hS (fun i hi k hk hl => absurd (hc i hi k hk) (ne_of_lt hl))
  refine ⟨j, hjS, ?_⟩
  have h1 : C.toWeight (Pi.single j 1) = C.simpleRoot j := by
    rw [toWeight, Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul])
      (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same, one_smul]
  rw [rootNorm, h1, form, Finset.sum_eq_single j
    (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul])
    (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same, hj]
  simp [simpleRoot, C.cartan_diag]

/-- For an indecomposable datum, being normalised says that some symmetrizer is `1`. -/
theorem isNormalized_iff_exists_of_isIndecomposable [Fintype I] (h : C.IsIndecomposable) :
    C.IsNormalized ↔ ∃ j, C.d j = 1 := by
  have := h.1
  refine ⟨fun hn => hn.exists_d_eq_one, fun ⟨j, hj⟩ S hS hc => ⟨j, ?_, hj⟩⟩
  have hS' : S = Finset.univ := h.2 S hS fun i hi k hk => by
    have hik : i ≠ k := fun e => hk (e ▸ hi)
    exact le_antisymm (C.cartan_nonpos i k hik) (not_lt.1 (hc i hi k hk))
  rw [hS']
  exact Finset.mem_univ j

/-- **The normalisation determines the symmetrizers.**  Two normalised data with the same Cartan
matrix have the same symmetrizers: the invariant form in which every component has a simple root
of square length `2` is unique. -/
theorem IsNormalized.d_eq [Finite I] {C C' : CartanDatum I} (h : C.IsNormalized)
    (h' : C'.IsNormalized) (hc : C.cartan = C'.cartan) : C.d = C'.d := by
  classical
  have := Fintype.ofFinite I
  funext i₀
  -- along a link the two families of symmetrizers have the same ratio
  have hlink : ∀ i j, C.cartan i j < 0 → C.d i * C'.d j = C.d j * C'.d i := by
    intro i j hij
    have h1 := C.symm i j
    have h2 := C'.symm i j
    rw [← hc] at h2
    have hd : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
    have hji : C.cartan j i ≠ 0 := by
      rintro e
      rw [e, mul_zero] at h1
      have : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
      rcases mul_eq_zero.1 h1 with h0 | h0
      · exact absurd h0 this.ne'
      · exact absurd h0 hij.ne
    have h3 : ((C.d i : ℤ) * C'.d j) * (C.cartan i j * C.cartan j i) =
        ((C.d j : ℤ) * C'.d i) * (C.cartan i j * C.cartan j i) := by
      calc ((C.d i : ℤ) * C'.d j) * (C.cartan i j * C.cartan j i)
          = ((C.d i : ℤ) * C.cartan i j) * ((C'.d j : ℤ) * C.cartan j i) := by ring
        _ = ((C.d j : ℤ) * C.cartan j i) * ((C'.d i : ℤ) * C.cartan i j) := by rw [h1, h2]
        _ = ((C.d j : ℤ) * C'.d i) * (C.cartan i j * C.cartan j i) := by ring
    have h4 := mul_right_cancel₀ (mul_ne_zero hij.ne hji) h3
    exact_mod_cast h4
  -- the indices on which the ratio is the one at `i₀` are a union of components
  have hmem : ∀ i, i ∈ Finset.univ.filter (fun i => C.d i * C'.d i₀ = C.d i₀ * C'.d i) ↔
      C.d i * C'.d i₀ = C.d i₀ * C'.d i := fun i => by simp
  have hi₀ : i₀ ∈ Finset.univ.filter (fun i => C.d i * C'.d i₀ = C.d i₀ * C'.d i) :=
    (hmem i₀).2 rfl
  have hcu : ∀ i ∈ Finset.univ.filter (fun i => C.d i * C'.d i₀ = C.d i₀ * C'.d i),
      ∀ j ∉ Finset.univ.filter (fun i => C.d i * C'.d i₀ = C.d i₀ * C'.d i),
      ¬ C.cartan i j < 0 := by
    intro i hi j hj hij
    refine hj ((hmem j).2 ?_)
    have e1 := hlink i j hij
    have e2 := (hmem i).1 hi
    refine Nat.eq_of_mul_eq_mul_right (C'.d_pos i) ?_
    calc C.d j * C'.d i₀ * C'.d i = (C.d j * C'.d i) * C'.d i₀ := by ring
      _ = (C.d i * C'.d i₀) * C'.d j := by rw [← e1]; ring
      _ = C.d i₀ * C'.d j * C'.d i := by rw [e2]; ring
  obtain ⟨j, hjS, hj⟩ := h _ ⟨i₀, hi₀⟩ hcu
  obtain ⟨k, hkS, hk⟩ := h' _ ⟨i₀, hi₀⟩ (fun i hi j hj => by
    have := hcu i hi j hj
    unfold IsLinked
    rwa [← hc])
  have e1 := (hmem j).1 hjS
  have e2 := (hmem k).1 hkS
  rw [hj, one_mul] at e1
  rw [hk, mul_one] at e2
  refine le_antisymm ?_ ?_
  · rw [e1]
    exact Nat.le_mul_of_pos_right _ (C'.d_pos j)
  · rw [← e2]
    exact Nat.le_mul_of_pos_left _ (C.d_pos k)

end Normalized

section FactorG2

variable {I : Type*} (C : CartanDatum I)

/-- The type `G₂` has a factor of type `G₂`. -/
theorem hasFactorG2_typeG2 : typeG2.HasFactorG2 := by decide

/-- The type `G₂ × A₁` has a factor of type `G₂`. -/
theorem hasFactorG2_typeG2A1 : typeG2A1.HasFactorG2 := by decide

/-- The type `B₂` has no factor of type `G₂`. -/
theorem not_hasFactorG2_typeB2 : ¬ typeB2.HasFactorG2 := by decide

/-- The datum `typeG2Tail` has no factor of type `G₂`: its two indices with the Cartan
integers `-3` and `-1` do not form a component, as the second is joined to the third. -/
theorem not_hasFactorG2_typeG2Tail : ¬ typeG2Tail.HasFactorG2 := by decide

/-- The datum `typeG2Head` has no factor of type `G₂`: its two indices with the Cartan
integers `-3` and `-1` do not form a component, as the first is joined to the third. -/
theorem not_hasFactorG2_typeG2Head : ¬ typeG2Head.HasFactorG2 := by decide

/-- A datum with a symmetric Cartan matrix has no factor of type `G₂`. -/
theorem not_hasFactorG2_of_symm (h : ∀ i j, C.cartan i j = C.cartan j i) : ¬ C.HasFactorG2 := by
  rintro ⟨i, j, h1, h2, -⟩
  rw [h i j, h2] at h1
  exact absurd h1 (by decide)

/-- The type `A_n` has no factor of type `G₂`. -/
theorem not_hasFactorG2_typeA (n : ℕ) : ¬ (typeA n).HasFactorG2 :=
  not_hasFactorG2_of_symm _ fun i j => (CartanMatrix.A_isSymm n).apply j i

/-- In a datum with a factor of type `G₂` the ratio of two symmetrizers is `3`, the ratio of the
square lengths of a long and a short root of `G₂`. -/
theorem HasFactorG2.exists_d_eq (h : C.HasFactorG2) : ∃ i j, C.d j = 3 * C.d i := by
  obtain ⟨i, j, h1, h2, -⟩ := h
  refine ⟨i, j, ?_⟩
  have := C.symm i j
  rw [h1, h2] at this
  omega

/-- The two indices of a factor of type `G₂` are distinct, and any two such factors with the
same first index agree. -/
theorem HasFactorG2.exists_ne (h : C.HasFactorG2) : ∃ i j, i ≠ j ∧ C.cartan i j = -3 := by
  obtain ⟨i, j, h1, -, -⟩ := h
  refine ⟨i, j, fun e => ?_, h1⟩
  rw [e, C.cartan_diag] at h1
  exact absurd h1 (by decide)

end FactorG2

end CartanDatum

end QuantumGroup
