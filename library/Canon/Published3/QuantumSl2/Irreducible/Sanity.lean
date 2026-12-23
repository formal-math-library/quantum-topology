/-
Tests for the irreducible weight modules of quantum `sl₂`.
-/
import Canon.Published3.QuantumSl2.Irreducible
import Canon.QuantumSl2.WeightModule.Sanity
import Canon.Lemmas.QuantumSl2.ClebschGordan
import Canon.Lemmas.QuantumSl2.FourthRootModule

/-!
# Tests

* The dimension, the weights and the action of `E` and `F` in the weight basis.
* `V_0` is the unit module and `V_1` the fundamental one.
* When `q` is not a root of unity, the modules `V_n` are simple, pairwise non-isomorphic, and every
  simple weight module is one of them; the Clebsch–Gordan rule holds.
* At the fourth root of unity `q = i` the module `V_2` is not simple.
-/

namespace Published3.QuantumSl2.IrreducibleSanity

open CategoryTheory MonoidalCategory _root_.QuantumSl2 QuantumGroup

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The module `V_n` has dimension `n + 1`. -/
theorem card_irreducible (n : ℕ) : Fintype.card (irreducibleModule q n).ι = n + 1 :=
  WeightModuleB.card_weylModule q n

/-- The weights of `V_n` are `n`, `n - 2`, …, `-n`. -/
theorem irreducible_wt (n : ℕ) (i : Fin (n + 1)) :
    (irreducibleModule q n).wt i = (n : ℤ) - 2 * (i : ℕ) :=
  rfl

/-- On `V_n`, `F v_i = [i + 1] v_{i + 1}`: the basis consists of the divided powers of `F` on
`v₀`. -/
theorem F_mulVec_single (n : ℕ) (i : Fin n) :
    (irreducibleModule q n).F.mulVec (Pi.single (M := fun _ : Fin (n + 1) => k) i.castSucc 1) =
      Pi.single (M := fun _ : Fin (n + 1) => k) i.succ (qInt q ((i : ℕ) + 1 : ℤ)) := by
  refine (Matrix.mulVec_single_one _ _).trans (funext fun (j : Fin (n + 1)) => ?_)
  change (if (j : ℕ) = (i.castSucc : ℕ) + 1 then qInt q ((i : ℕ) + 1 : ℤ) else 0) = _
  simp [Pi.single_apply, Fin.ext_iff]

/-- On `V_n`, `E v_{i + 1} = [n - i] v_i`. -/
theorem E_mulVec_single (n : ℕ) (i : Fin n) :
    (irreducibleModule q n).E.mulVec (Pi.single (M := fun _ : Fin (n + 1) => k) i.succ 1) =
      Pi.single (M := fun _ : Fin (n + 1) => k) i.castSucc (qInt q ((n : ℤ) - (i : ℕ))) := by
  refine (Matrix.mulVec_single_one _ _).trans (funext fun (j : Fin (n + 1)) => ?_)
  change (if (i.succ : ℕ) = (j : ℕ) + 1 then qInt q ((n : ℤ) - (j : ℕ)) else 0) = _
  by_cases h : (j : ℕ) = i
  · obtain rfl : j = i.castSucc := Fin.ext h
    simp
  · rw [if_neg (by simpa using fun h' => h h'.symm), Pi.single_eq_of_ne]
    exact fun h' => h (by rw [h']; rfl)

/-- `V_0` is the unit module. -/
theorem nonempty_irreducible_zero_iso : Nonempty (irreducibleModule q 0 ≅ 𝟙_ (WeightModuleB q)) :=
  nonempty_weylModule_zero_iso q

/-- `V_1` is the fundamental module, with basis of weights `1` and `-1`. -/
theorem nonempty_irreducible_one_iso : Nonempty (irreducibleModule q 1 ≅ stdModule q) :=
  WeightModuleB.nonempty_weylModule_one_iso q

/-- When `q` is not a root of unity the modules `V_n` are simple. -/
theorem simple_irreducible (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (n : ℕ) :
    Simple (irreducibleModule q n) :=
  WeightModuleB.Sanity.simple_weylModule hq n

/-- When `q` is not a root of unity, every simple weight module is isomorphic to exactly one of the
modules `V_n`. -/
theorem existsUnique_iso_of_simple (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (X : WeightModuleB q)
    [Simple X] : ∃! n : ℕ, Nonempty (X ≅ irreducibleModule q n) := by
  obtain ⟨n, ⟨e⟩⟩ := WeightModuleB.Sanity.exists_iso_weylModule_of_simple hq X
  refine ⟨n, ⟨e⟩, ?_⟩
  rintro m ⟨e'⟩
  by_contra hmn
  have h0 (j : ℕ) (hj : 1 ≤ j) : qInt q (j : ℤ) ≠ 0 :=
    qInt_ne_zero_of_not_isRoot hq j (by omega)
  have h : e'.inv ≫ e.hom = 0 :=
    hom_weylModule_eq_zero hmn (fun j hj _ => h0 j hj) (fun j hj _ => h0 j hj) _
  have hX : e.hom = 0 := by rw [← Category.id_comp e.hom, ← e'.hom_inv_id, Category.assoc, h,
    Limits.comp_zero]
  exact id_nonzero X (by rw [← e.hom_inv_id, hX, Limits.zero_comp])

/-- The Clebsch–Gordan rule: when `q` is not a root of unity, `V_i ⊗ V_j` is the direct sum of the
modules `V_{i + j - 2 l}` with `0 ≤ l ≤ min i j`. -/
theorem exists_clebschGordan (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) (i j : ℕ) :
    ∃ (u : ∀ l : Fin (min i j + 1),
        irreducibleModule q i ⊗ irreducibleModule q j ⟶ irreducibleModule q (i + j - 2 * (l : ℕ)))
      (v : ∀ l : Fin (min i j + 1),
        irreducibleModule q (i + j - 2 * (l : ℕ)) ⟶ irreducibleModule q i ⊗ irreducibleModule q j),
      (∀ l, v l ≫ u l = 𝟙 _) ∧ (∀ l l', l ≠ l' → v l ≫ u l' = 0) ∧ ∑ l, u l ≫ v l = 𝟙 _ :=
  WeightModuleB.exists_clebschGordan_decomposition (qInt_ne_zero_of_not_isRoot hq) i j

/-- At the fourth root of unity `q = i` the module `V_2` is not simple: its basis vector of weight
`0` spans a submodule. -/
theorem not_simple_irreducible_two :
    ¬ Simple (irreducibleModule (Units.mk0 Complex.I Complex.I_ne_zero) 2) := by
  intro hs
  let Y : WeightModuleB (Units.mk0 Complex.I Complex.I_ne_zero) :=
    { ι := Unit
      wt := fun _ => 0
      E := 0
      F := 0
      E_wt := fun _ _ h => absurd rfl h
      F_wt := fun _ _ h => absurd rfl h
      comm := by
        ext i j
        simp [qInt_zero] }
  let M : Matrix (Fin 3) Unit ℂ := Matrix.of fun i _ => ![0, 1, 0] i
  have hM : M ∈ WeightModuleB.homSubmodule Y (irreducibleModule _ 2) := by
    refine ⟨?_, ?_, ?_⟩
    · change M * (0 : Matrix Unit Unit ℂ) = (Matrix.of fun i j : Fin 3 => if (j : ℕ) = i + 1 then
        qInt (Units.mk0 Complex.I Complex.I_ne_zero) (((2 : ℕ) : ℤ) - (i : ℕ)) else 0) * M
      rw [Matrix.mul_zero]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [M, qInt_two]
    · change M * (0 : Matrix Unit Unit ℂ) = (Matrix.of fun i j : Fin 3 => if (i : ℕ) = j + 1 then
        qInt (Units.mk0 Complex.I Complex.I_ne_zero) ((j : ℕ) + 1 : ℤ) else 0) * M
      rw [Matrix.mul_zero]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [M, one_add_one_eq_two, qInt_two]
    · intro (i : Fin 3) _ h
      change ((2 : ℕ) : ℤ) - 2 * (i : ℕ) = 0
      fin_cases i
      · exact absurd rfl h
      · rfl
      · exact absurd rfl h
  let f : Y ⟶ irreducibleModule _ 2 := ⟨M, hM⟩
  have hmono : Mono f := by
    refine ⟨fun {Z} g h hgh => WeightModuleB.hom_ext ?_⟩
    ext i j
    have h2 := congrFun (congrFun (congrArg Subtype.val hgh) (1 : Fin 3)) j
    change (M * g.1) 1 j = (M * h.1) 1 j at h2
    rw [Matrix.mul_apply, Matrix.mul_apply] at h2
    simpa [M, Y] using h2
  have hf : f ≠ 0 := fun h =>
    one_ne_zero (congrFun (congrFun (congrArg Subtype.val h) (1 : Fin 3)) ())
  have hiso := (Simple.mono_isIso_iff_nonzero f).mpr hf
  let g : Matrix Unit (Fin 3) ℂ := (inv f).1
  have h0 : M * g = 1 := congrArg Subtype.val (IsIso.inv_hom_id f)
  have h00 := congrFun (congrFun h0 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
  simp [M] at h00

end Published3.QuantumSl2.IrreducibleSanity
