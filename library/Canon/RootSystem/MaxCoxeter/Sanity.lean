/-
Tests of the Coxeter number of a Cartan datum that need not be indecomposable.
-/
import Canon.RootSystem.MaxCoxeter
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.SmallRank
import Canon.RootSystem.Witnesses.SmallRank

/-!
# Tests of `Canon.RootSystem.MaxCoxeter`

For a datum of finite type the number `maxCoxeterNumber` is the least positive `ℓ` with
`⟨ρ, β^∨⟩ < ℓ` for all roots `β`.  It is the Coxeter number `coxeterNumber` of a simple Lie
algebra whenever the highest short root is a root at which `⟨ρ, β^∨⟩` is greatest, as in the
types `A₁`, `A₂`, `B₂`, `G₂`, where it takes the values `2, 3, 4, 6`.  On the decomposable data
`A₁ × A₁` and `A₁ × A₂` it is `2` and `3`, the greatest Coxeter number of a factor, while
`coxeterNumber` is `1` on `A₁ × A₁` and the least common multiple of the Coxeter numbers of the
factors of `A₁ × A₂` is `6`.
-/

namespace QuantumGroup.CartanDatum.MaxCoxeterSanity

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The Coxeter number is at least `1`. -/
theorem one_le_maxCoxeterNumber : 1 ≤ C.maxCoxeterNumber :=
  Nat.le_add_left 1 _

/-- If `m` is the greatest value of `⟨ρ, β^∨⟩` over the roots `β`, the Coxeter number is
`m + 1`. -/
theorem maxCoxeterNumber_eq_of_isGreatest {m : ℕ}
    (h : IsGreatest {n : ℕ | ∃ β ∈ C.roots, (n : ℤ) = C.corootPairing β C.rho} m) :
    C.maxCoxeterNumber = m + 1 := by
  rw [maxCoxeterNumber, h.csSup_eq]

/-- The reflections `β ↦ β - ⟨β, α_i^∨⟩ α_i` of the root lattice preserve the square length. -/
theorem rootNorm_rootReflection [DecidableEq I] (i : I) (β : I → ℤ) :
    C.rootNorm (C.rootReflection i β) = C.rootNorm β := by
  rw [rootReflection, rootNorm_sub, rootNorm_smul, rootNorm_single, toWeight_smul,
    form_smul_right, form_toWeight_comm, form_single_left]
  ring

/-- A Cartan datum of finite type has finitely many roots: they have the square lengths of the
simple roots. -/
theorem finite_roots (hC : C.IsFiniteType) : C.roots.Finite := by
  classical
  refine (hC.finite_setOf_rootNorm_le_const (2 * ∑ i, (C.d i : ℤ))).subset ?_
  intro β hβ
  obtain ⟨w, hw, i, hi⟩ := C.exists_weylGroup_of_mem_roots hβ
  have hS : ∀ j, ∀ x ∈ C.toWeight '' {γ | C.rootNorm γ ≤ 2 * ∑ i, (C.d i : ℤ)},
      C.simpleReflection j x ∈ C.toWeight '' {γ | C.rootNorm γ ≤ 2 * ∑ i, (C.d i : ℤ)} := by
    rintro j x ⟨γ, hγ, rfl⟩
    refine ⟨C.rootReflection j γ, ?_, C.toWeight_rootReflection j γ⟩
    change C.rootNorm (C.rootReflection j γ) ≤ _
    rw [rootNorm_rootReflection]
    exact hγ
  have hi1 : Pi.single i 1 ∈ {γ | C.rootNorm γ ≤ 2 * ∑ i, (C.d i : ℤ)} := by
    change C.rootNorm (Pi.single i 1) ≤ _
    rw [rootNorm_single]
    have := Finset.single_le_sum (f := fun j => (C.d j : ℤ)) (fun j _ => Int.natCast_nonneg _)
      (Finset.mem_univ i)
    omega
  obtain ⟨γ, hγ, hγ'⟩ := C.weylGroup_apply_mem hS hw ⟨Pi.single i 1, hi1, C.toWeight_single i⟩
  rw [← hi] at hγ'
  exact (hC.toWeight_injective hγ') ▸ hγ

/-- For a datum of finite type, a positive number `ℓ` is at least the Coxeter number exactly
when `⟨ρ, β^∨⟩ < ℓ` for every root `β`: when the weight `0` lies in the interior of the
fundamental alcove at `ℓ`. -/
theorem maxCoxeterNumber_le_iff (hC : C.IsFiniteType) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    C.maxCoxeterNumber ≤ ℓ ↔ ∀ β ∈ C.roots, C.corootPairing β C.rho < ℓ := by
  have hb : BddAbove {n : ℕ | ∃ β ∈ C.roots, (n : ℤ) = C.corootPairing β C.rho} := by
    refine (((finite_roots C hC).image fun β => (C.corootPairing β C.rho).toNat).subset
      ?_).bddAbove
    rintro n ⟨β, hβ, h⟩
    exact ⟨β, hβ, by simp only [← h, Int.toNat_natCast]⟩
  constructor
  · intro h β hβ
    by_contra hcon
    push Not at hcon
    have h1 : (C.corootPairing β C.rho).toNat ≤
        sSup {n : ℕ | ∃ β ∈ C.roots, (n : ℤ) = C.corootPairing β C.rho} :=
      le_csSup hb ⟨β, hβ, by omega⟩
    rw [maxCoxeterNumber] at h
    omega
  · intro h
    rw [maxCoxeterNumber]
    have h1 : sSup {n : ℕ | ∃ β ∈ C.roots, (n : ℤ) = C.corootPairing β C.rho} ≤ ℓ - 1 := by
      refine csSup_le' ?_
      rintro n ⟨β, hβ, hn⟩
      have := h β hβ
      omega
    omega

/-- The link with the Coxeter number of a simple Lie algebra: if the highest short root `φ` is
a root at which `⟨ρ, β^∨⟩` is greatest, as for the indecomposable data of finite type, then the
Coxeter number is `⟨ρ, φ^∨⟩ + 1`, the number `coxeterNumber`. -/
theorem maxCoxeterNumber_eq_coxeterNumber (hφ : C.highestShortRoot ∈ C.roots)
    (h : ∀ β ∈ C.roots,
      C.corootPairing β C.rho ≤ C.corootPairing C.highestShortRoot C.rho) :
    C.maxCoxeterNumber = C.coxeterNumber := by
  rw [maxCoxeterNumber, coxeterNumber]
  congr 1
  by_cases h0 : 0 ≤ C.corootPairing C.highestShortRoot C.rho
  · refine IsGreatest.csSup_eq ⟨⟨_, hφ, by omega⟩, ?_⟩
    rintro n ⟨β, hβ, hn⟩
    have := h β hβ
    omega
  · have he : {n : ℕ | ∃ β ∈ C.roots, (n : ℤ) = C.corootPairing β C.rho} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro n ⟨β, hβ, hn⟩
      have := h β hβ
      omega
    rw [he, csSup_empty]
    simp only [Nat.bot_eq_zero]
    omega

section List

variable {C} {L : List (I → ℤ)}

/-- The Coxeter number of a Cartan datum whose roots are the elements of the list `L`. -/
theorem maxCoxeterNumber_eq_of_forall_mem (hL : ∀ β, β ∈ C.roots ↔ β ∈ L) {m : ℕ}
    (hm : ∃ β ∈ L, (m : ℤ) = C.corootPairing β C.rho)
    (hle : ∀ β ∈ L, C.corootPairing β C.rho ≤ m) : C.maxCoxeterNumber = m + 1 := by
  refine maxCoxeterNumber_eq_of_isGreatest C ⟨?_, ?_⟩
  · obtain ⟨β, hβ, h⟩ := hm
    exact ⟨β, (hL β).2 hβ, h⟩
  · rintro n ⟨β, hβ, h⟩
    have := hle β ((hL β).1 hβ)
    omega

end List

/-! ### The types `A₁`, `A₂`, `B₂`, `G₂` -/

/-- The Coxeter number of type `A₁` is `2`. -/
theorem maxCoxeterNumber_typeA1 : (typeA 1).maxCoxeterNumber = 2 :=
  maxCoxeterNumber_eq_of_forall_mem mem_roots_typeA1 (m := 1) (by decide) (by decide)

/-- The Coxeter number of type `A₂` is `3`. -/
theorem maxCoxeterNumber_typeA2 : (typeA 2).maxCoxeterNumber = 3 :=
  maxCoxeterNumber_eq_of_forall_mem mem_roots_typeA2 (m := 2) (by decide) (by decide)

/-- The Coxeter number of type `B₂` is `4`. -/
theorem maxCoxeterNumber_typeB2 : typeB2.maxCoxeterNumber = 4 :=
  maxCoxeterNumber_eq_of_forall_mem mem_roots_typeB2 (m := 3) (by decide) (by decide)

/-- The Coxeter number of type `G₂` is `6`. -/
theorem maxCoxeterNumber_typeG2 : typeG2.maxCoxeterNumber = 6 :=
  maxCoxeterNumber_eq_of_forall_mem mem_roots_typeG2 (m := 5) (by decide) (by decide)

/-- On the types `A₁`, `A₂`, `B₂` and `G₂` the Coxeter number is the number `⟨ρ, φ^∨⟩ + 1` of
the highest short root `φ`. -/
theorem maxCoxeterNumber_eq_coxeterNumber_small :
    (typeA 1).maxCoxeterNumber = (typeA 1).coxeterNumber ∧
      (typeA 2).maxCoxeterNumber = (typeA 2).coxeterNumber ∧
      typeB2.maxCoxeterNumber = typeB2.coxeterNumber ∧
      typeG2.maxCoxeterNumber = typeG2.coxeterNumber := by
  rw [maxCoxeterNumber_typeA1, maxCoxeterNumber_typeA2, maxCoxeterNumber_typeB2,
    maxCoxeterNumber_typeG2, typeA1_coxeterNumber, typeA2_coxeterNumber, typeB2_coxeterNumber,
    typeG2_coxeterNumber]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Decomposable data -/

/-- The roots of the decomposable type `A₁ × A₁`. -/
theorem mem_roots_typeA1A1 (β : Fin 2 → ℤ) :
    β ∈ Witness.typeA1A1.roots ↔ β ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]] := by
  rw [mem_roots_iff_of_words Witness.typeA1A1
    [([], 0), ([], 1), ([0], 0), ([1], 1)] (by decide) (by decide)]
  have : List.map Witness.typeA1A1.rootOfWord [([], 0), ([], 1), ([0], 0), ([1], 1)]
      = [![1, 0], ![0, 1], ![-1, 0], ![0, -1]] := by decide
  rw [this]

/-- The Coxeter number of the decomposable type `A₁ × A₁` is `2`, that of its two factors. -/
theorem maxCoxeterNumber_typeA1A1 : Witness.typeA1A1.maxCoxeterNumber = 2 :=
  maxCoxeterNumber_eq_of_forall_mem mem_roots_typeA1A1 (m := 1) (by decide) (by decide)

/-- On the decomposable type `A₁ × A₁`, which has no highest short root, the Coxeter number
differs from the number `coxeterNumber` of the indecomposable data. -/
theorem maxCoxeterNumber_typeA1A1_ne :
    Witness.typeA1A1.maxCoxeterNumber ≠ Witness.typeA1A1.coxeterNumber := by
  have h : Witness.typeA1A1.highestShortRoot = 0 := by
    apply greatestRoot_eq_zero
    rintro ⟨φ, hφ, hg⟩
    have h1 : ![1, 0] ∈ Witness.typeA1A1.shortRoots :=
      ⟨(mem_roots_typeA1A1 _).2 (by decide), fun γ hγ => by
        have key : ∀ γ ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]],
            Witness.typeA1A1.rootNorm ![1, 0] ≤ Witness.typeA1A1.rootNorm γ := by decide
        exact key γ ((mem_roots_typeA1A1 γ).1 hγ)⟩
    have h2 : ![0, 1] ∈ Witness.typeA1A1.shortRoots :=
      ⟨(mem_roots_typeA1A1 _).2 (by decide), fun γ hγ => by
        have key : ∀ γ ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]],
            Witness.typeA1A1.rootNorm ![0, 1] ≤ Witness.typeA1A1.rootNorm γ := by decide
        exact key γ ((mem_roots_typeA1A1 γ).1 hγ)⟩
    have key : ∀ φ ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]],
        ¬ ((![1, 0] : Fin 2 → ℤ) 0 ≤ φ 0 ∧ (![0, 1] : Fin 2 → ℤ) 1 ≤ φ 1) := by decide
    exact key φ ((mem_roots_typeA1A1 φ).1 hφ.1) ⟨hg h1 0, hg h2 1⟩
  rw [maxCoxeterNumber_typeA1A1, coxeterNumber, h]
  decide

/-- On every datum with the matrix and the symmetrizers of `A₁ × A₁` the Coxeter number differs
from the number `coxeterNumber` of the indecomposable data. -/
theorem maxCoxeterNumber_ne_coxeterNumber_of_eq {C : CartanDatum (Fin 2)}
    (hA : C.cartan = !![2, 0; 0, 2]) (hd : C.d = fun _ => 1) :
    C.maxCoxeterNumber ≠ C.coxeterNumber := by
  obtain rfl : C = Witness.typeA1A1 := by
    obtain ⟨A, d, _, _, _, _⟩ := C
    subst hA hd
    rfl
  exact maxCoxeterNumber_typeA1A1_ne

/-- The decomposable Cartan datum of type `A₁ × A₂`. -/
def typeA1A2 : CartanDatum (Fin 3) :=
  ofSymm !![2, 0, 0; 0, 2, -1; 0, -1, 2] (by decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
    (by decide)

/-- The eight roots of the decomposable type `A₁ × A₂`. -/
theorem mem_roots_typeA1A2 (β : Fin 3 → ℤ) :
    β ∈ typeA1A2.roots ↔ β ∈ [![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![-1, 0, 0],
      ![0, -1, 0], ![0, 0, -1], ![0, -1, -1]] := by
  rw [mem_roots_iff_of_words typeA1A2
    [([], 0), ([], 1), ([], 2), ([2], 1), ([0], 0), ([1], 1), ([2], 2), ([1, 2], 2)]
    (by decide) (by decide)]
  have : List.map typeA1A2.rootOfWord
      [([], 0), ([], 1), ([], 2), ([2], 1), ([0], 0), ([1], 1), ([2], 2), ([1, 2], 2)]
      = [![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1],
        ![0, -1, -1]] := by
    decide
  rw [this]

/-- The Coxeter number of the decomposable type `A₁ × A₂` is `3`: the greater of the Coxeter
numbers `2` and `3` of its factors, not their least common multiple `6`. -/
theorem maxCoxeterNumber_typeA1A2 : typeA1A2.maxCoxeterNumber = 3 :=
  maxCoxeterNumber_eq_of_forall_mem mem_roots_typeA1A2 (m := 2) (by decide) (by decide)

end QuantumGroup.CartanDatum.MaxCoxeterSanity
