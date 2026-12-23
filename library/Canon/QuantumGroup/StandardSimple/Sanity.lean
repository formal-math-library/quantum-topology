import Canon.QuantumGroup.StandardSimple
import Canon.QuantumGroup.UnrolledSimple.Sanity

/-!
# Tests for the standard simple modules `S_i`

* `S_i` is the module `standardModule r i`.
* Values: the dimension is `i + 1`; the first basis vector is a highest weight vector of weight
  `i`; the weights are `i, i - 2, …, -i`; the actions of `K`, `F` and `E` on the basis; for
  `r = 2` the module `S_1` is the plane on which `E` and `F` exchange the two basis vectors.
* `S_i` is simple.
* The degree of `S_i` in `ℂ / 2 ℤ` is the class of `i`, and not the class of `i + 1`.
* The `S_i` are pairwise non-isomorphic; `S_0` is the trivial module, the unit of the tensor
  product, and `S_(r-1)` is the module `V_0`.
* Modules that are not standard: the modules `V_α` with `α ≠ 0` and the one-dimensional modules
  `ℂ^H_(k r)` with `k ≠ 0`.
-/

namespace QuantumGroup.UnrolledSl2.StandardSimpleSanity

open CGP CategoryTheory MonoidalCategory

/-! ### The link with `standardModule` -/

/-- Link.  The standard simple module `S_i` is the module `standardModule r i`. -/
theorem standardSimple_eq (r : ℕ) (i : Fin r) : standardSimple r i = standardModule r i :=
  rfl

/-! ### Values -/

/-- Value.  The module `S_i` has dimension `i + 1`. -/
theorem finrank_standardSimple (r : ℕ) (i : Fin r) :
    Module.finrank ℂ (standardSimple r i).obj.V = i + 1 :=
  SimpleSanity.finrank_standardModule r i

/-- Value.  The first basis vector of `S_i` is a highest weight vector of weight `i`: it is
killed by `E` and it is an eigenvector of `H` with eigenvalue `i`. -/
theorem standardSimple_highest (r : ℕ) (i : Fin r) :
    (standardSimple r i).obj.ρ E (Pi.single ⟨0, Nat.succ_pos i⟩ 1) = 0 ∧
      (standardSimple r i).obj.ρ H (Pi.single ⟨0, Nat.succ_pos i⟩ 1) =
        ((i : ℕ) : ℂ) • (Pi.single ⟨0, Nat.succ_pos i⟩ 1 : Fin (Nat.succ i) → ℂ) := by
  refine ⟨SimpleSanity.standardModule_E_highest r i, ?_⟩
  exact (SimpleSanity.standardModule_H_single r i ⟨0, Nat.succ_pos i⟩).trans
    (by congr 1; simp)

/-- Value.  On `S_i` the basis vector `v_j` has weight `i - 2 j`: the weights are
`i, i - 2, …, -i`. -/
theorem standardSimple_H_single (r : ℕ) (i : Fin r) (j : Fin (Nat.succ i)) :
    (standardSimple r i).obj.ρ H (Pi.single j 1) =
      (((i : ℕ) : ℂ) - 2 * (j : ℕ)) • (Pi.single j 1 : Fin (Nat.succ i) → ℂ) :=
  SimpleSanity.standardModule_H_single r i j

/-- Value.  On `S_i` the generator `K` multiplies `v_j` by `q ^ (i - 2 j)`. -/
theorem standardSimple_K_single (r : ℕ) (i : Fin r) (j : Fin (Nat.succ i)) :
    (standardSimple r i).obj.ρ K (Pi.single j 1) =
      qPow r (((i : ℕ) : ℂ) - 2 * (j : ℕ)) • (Pi.single j 1 : Fin (Nat.succ i) → ℂ) :=
  SimpleSanity.standardModule_K_single r i j

/-- Value.  On `S_i` the generator `F` sends `v_j` to `v_(j+1)` and kills the last basis vector
`v_i`. -/
theorem standardSimple_F_single {r : ℕ} (i : Fin r) :
    (∀ (j : ℕ) (hj : j + 1 < Nat.succ i),
      (standardSimple r i).obj.ρ F (Pi.single ⟨j, Nat.lt_of_succ_lt hj⟩ 1) =
        (Pi.single ⟨j + 1, hj⟩ 1 : Fin (Nat.succ i) → ℂ)) ∧
      (standardSimple r i).obj.ρ F (Pi.single ⟨i, Nat.lt_succ_self i⟩ 1) = 0 :=
  ⟨fun _ hj => SimpleSanity.standardModule_F_single i hj,
    SimpleSanity.standardModule_F_last r i⟩

/-- Value.  On `S_i` the generator `E` sends `v_(j+1)` to `({j+1}{i-j} / {1}²) v_j`. -/
theorem standardSimple_E_single_succ {r : ℕ} (i : Fin r) {j : ℕ} (hj : j + 1 < Nat.succ i) :
    (standardSimple r i).obj.ρ E (Pi.single ⟨j + 1, hj⟩ 1) =
      (qBrace r ((j + 1 : ℕ) : ℂ) * qBrace r (((i : ℕ) : ℂ) - (j : ℕ)) / qBrace r 1 ^ 2) •
        (Pi.single ⟨j, Nat.lt_of_succ_lt hj⟩ 1 : Fin (Nat.succ i) → ℂ) :=
  SimpleSanity.standardModule_E_single_succ i hj

/-- Example.  For `r = 2`, that is `q = i`, the module `S_1` is a plane with basis `v_0`, `v_1`
of weights `1` and `-1`, on which `F v_0 = v_1` and `E v_1 = v_0`. -/
theorem standardSimple_two_one :
    (standardSimple 2 1).obj.ρ H (Pi.single 0 1) = (Pi.single 0 1 : Fin 2 → ℂ) ∧
      (standardSimple 2 1).obj.ρ H (Pi.single 1 1) = -(Pi.single 1 1 : Fin 2 → ℂ) ∧
      (standardSimple 2 1).obj.ρ F (Pi.single 0 1) = (Pi.single 1 1 : Fin 2 → ℂ) ∧
      (standardSimple 2 1).obj.ρ E (Pi.single 1 1) = (Pi.single 0 1 : Fin 2 → ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (SimpleSanity.standardModule_H_single 2 1 0).trans
      ((congrArg (· • (Pi.single 0 1 : Fin 2 → ℂ)) (by norm_num)).trans (one_smul ℂ _))
  · have h := SimpleSanity.standardModule_H_single 2 1 1
    have h1 : (((1 : Fin 2) : ℕ) : ℂ) - 2 * (((1 : Fin 2) : ℕ) : ℂ) = -1 := by
      norm_num
    rw [h1, neg_one_smul] at h
    exact h
  · exact SimpleSanity.standardModule_F_single (r := 2) 1 (j := 0) (by decide)
  · have h := SimpleSanity.standardModule_E_single_succ (r := 2) 1 (j := 0) (by decide)
    have h0 : qBrace 2 1 ≠ 0 := QBrace.one_ne_zero (by norm_num)
    have h1 : qBrace 2 ((0 + 1 : ℕ) : ℂ) * qBrace 2 ((((1 : Fin 2) : ℕ) : ℂ) - ((0 : ℕ) : ℂ)) /
        qBrace 2 1 ^ 2 = 1 := by
      have h2 : ((((1 : Fin 2) : ℕ) : ℂ) - ((0 : ℕ) : ℂ)) = 1 := by norm_num
      have h3 : ((0 + 1 : ℕ) : ℂ) = 1 := by norm_num
      rw [h2, h3]
      field_simp
    rw [h1, one_smul] at h
    exact h

/-! ### Simplicity and the degree -/

/-- Property.  The module `S_i` is simple: a subspace stable under `E` and `F` is zero or
everything. -/
theorem standardSimple_simple {r : ℕ} (i : Fin r) (W : Submodule ℂ (standardSimple r i).obj.V)
    (hE : ∀ w ∈ W, (standardSimple r i).obj.ρ E w ∈ W)
    (hF : ∀ w ∈ W, (standardSimple r i).obj.ρ F w ∈ W) : W = ⊥ ∨ W = ⊤ :=
  SimpleSanity.standardModule_simple i W hE hF

/-- Value.  The module `S_i` is homogeneous in the grading by `ℂ / 2 ℤ`: its degree is the class
of `i`. -/
theorem standardSimple_hasDegree (r : ℕ) (i : Fin r) :
    WeightModuleB.hasDegree r (QuotientAddGroup.mk ((i : ℕ) : ℂ)) (standardSimple r i) :=
  SimpleSanity.standardModule_hasDegree r i

/-- Non-example.  The degree of `S_i` is not the class of `i + 1`. -/
theorem not_standardSimple_hasDegree (r : ℕ) (i : Fin r) :
    ¬ WeightModuleB.hasDegree r (QuotientAddGroup.mk (((i : ℕ) : ℂ) + 1)) (standardSimple r i) :=
  SimpleSanity.not_standardModule_hasDegree r i

/-! ### The list of the standard simple modules -/

/-- Property.  The modules `S_i` are pairwise non-isomorphic. -/
theorem standardSimple_iso_iff {r : ℕ} (i j : Fin r) :
    Nonempty (standardSimple r i ≅ standardSimple r j) ↔ i = j :=
  SimpleSanity.standardModule_iso_iff i j

/-- Value.  The module `S_0` is the trivial module, the unit of the tensor product. -/
theorem standardSimple_zero_iso_unit (r : ℕ) [NeZero r] :
    Nonempty (standardSimple r ⟨0, NeZero.pos r⟩ ≅ 𝟙_ (WeightModuleB r)) := by
  rw [standardSimple_eq, SimpleSanity.standardModule_zero]
  exact SimpleSanity.oneDimModule_zero_iso_unit r

/-- Value.  The last module `S_(r-1)` is the module `V_0` of dimension `r`. -/
theorem standardSimple_last (m : ℕ) :
    standardSimple (m + 1) (Fin.last m) = typicalModule (m + 1) 0 :=
  SimpleSanity.standardModule_last m

/-- Non-example.  The module `V_α` is a standard simple module only for `α = 0`, and then it is
the last one. -/
theorem typicalModule_iso_standardSimple {r : ℕ} (α : ℂ) (i : Fin r)
    (h : Nonempty (typicalModule r α ≅ standardSimple r i)) : α = 0 ∧ (i : ℕ) + 1 = r := by
  obtain ⟨e⟩ := h
  have h1 := finrank_eq_of_fdRep_iso ((ObjectProperty.ι _).mapIso e)
  simp only [ObjectProperty.ι_obj] at h1
  rw [finrank_standardSimple, Module.finrank_fin_fun] at h1
  refine ⟨?_, h1.symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨i, by omega⟩
  have h2 : i = Fin.last m := Fin.ext (by change (i : ℕ) = m; omega)
  subst h2
  rw [standardSimple_eq, SimpleSanity.standardModule_last] at e
  exact (SimpleSanity.typicalModule_iso_iff (Nat.succ_ne_zero m) α 0).1 ⟨e⟩

/-- Non-example.  The one-dimensional module `ℂ^H_(k r)` is a standard simple module only for
`k = 0`, and then it is `S_0`. -/
theorem oneDimModule_iso_standardSimple {r : ℕ} [NeZero r] (k : ℤ) (i : Fin r)
    (h : Nonempty (oneDimModule r k ≅ standardSimple r i)) : k = 0 ∧ (i : ℕ) = 0 := by
  obtain ⟨e⟩ := h
  have h1 := finrank_eq_of_fdRep_iso ((ObjectProperty.ι _).mapIso e)
  simp only [ObjectProperty.ι_obj] at h1
  rw [finrank_standardSimple, Module.finrank_fin_fun] at h1
  have h2 : i = ⟨0, NeZero.pos r⟩ := Fin.ext (by change (i : ℕ) = 0; omega)
  subst h2
  rw [standardSimple_eq, SimpleSanity.standardModule_zero] at e
  exact ⟨(SimpleSanity.oneDimModule_iso_iff r k 0).1 ⟨e⟩, rfl⟩

end QuantumGroup.UnrolledSl2.StandardSimpleSanity
