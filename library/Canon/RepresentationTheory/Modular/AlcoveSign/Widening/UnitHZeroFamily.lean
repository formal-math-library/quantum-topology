import Canon.RepresentationTheory.Modular.AlcoveSign
import Mathlib.Algebra.Field.Rat

namespace AlcoveSignWideUnitH

open RootPairing

/-- The dot product on `ℤ²`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
def c2Pair : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)

/-- The value of `c2Pair`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2Pair_apply (x y : ℤ × ℤ) : c2Pair x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The dot product on `ℤ²` is a perfect pairing.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem isPerfPair_c2Pair : c2Pair.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_bijective _ ⟨fun x y h => ?_, fun f => ?_⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [c2Pair_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(f (1, 0), f (0, 1)), LinearMap.ext fun y => ?_⟩
    have hy : y = y.1 • ((1 : ℤ), (0 : ℤ)) + y.2 • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
    conv_rhs => rw [hy, map_add, map_smul, map_smul]
    rw [c2Pair_apply, smul_eq_mul, smul_eq_mul]; ring

/-- The roots of `C₂`: `2e₁, 2e₂, e₁ + e₂, e₁ - e₂` and their negatives.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
def c2Root : Fin 8 → ℤ × ℤ :=
  ![(2, 0), (0, 2), (1, 1), (1, -1), (-2, 0), (0, -2), (-1, -1), (-1, 1)]

/-- The coroots of `C₂`: `e₁, e₂, e₁ + e₂, e₁ - e₂` and their negatives.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
def c2Coroot : Fin 8 → ℤ × ℤ :=
  ![(1, 0), (0, 1), (1, 1), (1, -1), (-1, 0), (0, -1), (-1, -1), (-1, 1)]

/-- The reflection `s_i` on root indices of `C₂`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
def c2Refl : Fin 8 → Fin 8 → Fin 8 :=
  ![![4, 1, 7, 6, 0, 5, 3, 2], ![0, 5, 3, 2, 4, 1, 7, 6], ![5, 4, 6, 3, 1, 0, 2, 7],
    ![1, 0, 2, 7, 5, 4, 6, 3], ![4, 1, 7, 6, 0, 5, 3, 2], ![0, 5, 3, 2, 4, 1, 7, 6],
    ![5, 4, 6, 3, 1, 0, 2, 7], ![1, 0, 2, 7, 5, 4, 6, 3]]

/-- Each `c2Refl i` is an involution.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2Refl_involutive (i : Fin 8) : Function.Involutive (c2Refl i) := by
  have h : ∀ i j : Fin 8, c2Refl i (c2Refl i j) = j := by decide
  exact h i

/-- The root datum of `C₂ = Sp₄`: `X = Y = ℤ²`, roots `±2eᵢ` with coroots `±eᵢ` and roots
`±e₁ ± e₂` with coroots `±e₁ ± e₂`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
def c2 : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := c2Pair
  isPerfPair_toLinearMap := isPerfPair_c2Pair
  root := ⟨c2Root, by decide⟩
  coroot := ⟨c2Coroot, by decide⟩
  root_coroot_two i := by rw [c2Pair_apply]; revert i; decide
  reflectionPerm i := (c2Refl_involutive i).toPerm
  reflectionPerm_root i j := by
    rw [Function.Embedding.coeFn_mk, c2Pair_apply]; revert i j; decide
  reflectionPerm_coroot i j := by
    rw [Function.Embedding.coeFn_mk, c2Pair_apply]; revert i j; decide

/-- The roots of `c2`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2_root (i : Fin 8) : c2.root i = c2Root i := rfl

/-- The coroots of `c2`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2_coroot (i : Fin 8) : c2.coroot i = c2Coroot i := rfl

/-- The pairing of a weight with a coroot of `c2`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2_coroot' (i : Fin 8) (x : ℤ × ℤ) : c2.coroot' i x = c2Pair x (c2Coroot i) := rfl

/-- The reflections of `c2` on root indices.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2_reflectionPerm (i j : Fin 8) : c2.reflectionPerm i j = c2Refl i j := rfl

/-- The coefficients of the roots of `C₂` on the simple root `e₁ - e₂`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
def c2CoeffA : Fin 8 → ℤ := ![2, 0, 1, 1, -2, 0, -1, -1]

/-- The coefficients of the roots of `C₂` on the simple root `2e₂`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
def c2CoeffB : Fin 8 → ℤ := ![1, 1, 1, 0, -1, -1, -1, 0]

/-- The base `{e₁ - e₂, 2e₂}` of `c2`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
def c2Base : c2.Base where
  support := {3, 1}
  linearIndepOn_root := by
    rw [Finset.coe_pair, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c2_root, c2Root, Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    omega
  linearIndepOn_coroot := by
    rw [Finset.coe_pair, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c2_coroot, c2Coroot, Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    omega
  root_mem_or_neg_mem i := by
    rw [Finset.coe_pair, Set.image_pair, AddSubmonoid.mem_closure_pair,
      AddSubmonoid.mem_closure_pair, c2_root, c2_root, c2_root]
    fin_cases i
    · exact Or.inl ⟨2, 1, rfl⟩
    · exact Or.inl ⟨0, 1, rfl⟩
    · exact Or.inl ⟨1, 1, rfl⟩
    · exact Or.inl ⟨1, 0, rfl⟩
    · exact Or.inr ⟨2, 1, rfl⟩
    · exact Or.inr ⟨0, 1, rfl⟩
    · exact Or.inr ⟨1, 1, rfl⟩
    · exact Or.inr ⟨1, 0, rfl⟩
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_pair, Set.image_pair, AddSubmonoid.mem_closure_pair,
      AddSubmonoid.mem_closure_pair]
    fin_cases i
    · exact Or.inl ⟨1, 1, rfl⟩
    · exact Or.inl ⟨0, 1, rfl⟩
    · exact Or.inl ⟨1, 2, rfl⟩
    · exact Or.inl ⟨1, 0, rfl⟩
    · exact Or.inr ⟨1, 1, rfl⟩
    · exact Or.inr ⟨0, 1, rfl⟩
    · exact Or.inr ⟨1, 2, rfl⟩
    · exact Or.inr ⟨1, 0, rfl⟩

/-- The height of a root of `c2` for `c2Base`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2Base_height (i : Fin 8) : c2Base.height i = c2CoeffA i + c2CoeffB i := by
  have h : ∀ i : Fin 8, c2Root i = c2CoeffA i • c2Root 3 + c2CoeffB i • c2Root 1 := by decide
  rw [Base.height_eq_sum (f := fun j => if j = 3 then c2CoeffA i else c2CoeffB i)]
  · exact Finset.sum_pair (by decide)
  · change c2Root i = ∑ j ∈ ({3, 1} : Finset (Fin 8)), _
    rw [h i, Finset.sum_pair (by decide)]
    rfl

/-- The positive roots of `c2Base` are the indices `0, 1, 2, 3`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2Base_isPos_iff (i : Fin 8) : c2Base.IsPos i ↔ i.val < 4 := by
  rw [Base.isPos_iff, c2Base_height]; revert i; decide

/-- A product over the `α` satisfying `q` equals the product over a finset `F`.

See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem prod_filter_eq' {ι K : Type*} [Fintype ι] [CommMonoid K] (q : ι → Prop)
    {_ : DecidablePred q} (F : Finset ι) (f : ι → K) (hq : ∀ a, q a ↔ a ∈ F) :
    ∏ a ∈ Finset.univ.filter q, f a = ∏ a ∈ F, f a := by
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq]

/-- At `C₂`, `β = e₁ + e₂` (`R(β) = {2e₁, 2e₂}`) and `ω = e₁ - e₂`, for every family `h` in
every field: `h(ω, β) = h_{2e₁}^{⟨ω, e₁⟩} h_{2e₂}^{⟨ω, e₂⟩} = h_{2e₁} h_{2e₂}⁻¹`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2_unitH {K : Type*} [Field K] (h : Fin 8 → K) :
    c2Base.unitH h 2 (1, -1) = h 0 * (h 1)⁻¹ := by
  rw [Base.unitH, prod_filter_eq' _ {0, 1} _ ?_, Finset.prod_pair (by decide), c2_coroot',
    c2_coroot', c2Pair_apply, c2Pair_apply]
  · have e0 : ((1 : ℤ), (-1 : ℤ)).1 * (c2Coroot 0).1 + ((1 : ℤ), (-1 : ℤ)).2 * (c2Coroot 0).2
        = 1 := by decide
    have e1 : ((1 : ℤ), (-1 : ℤ)).1 * (c2Coroot 1).1 + ((1 : ℤ), (-1 : ℤ)).2 * (c2Coroot 1).2
        = -1 := by decide
    rw [e0, e1, zpow_one, zpow_neg_one]
  · intro α
    rw [Base.reflectionInversions, Set.mem_ofPred_eq, c2Base_isPos_iff, c2Base_isPos_iff,
      c2_reflectionPerm]
    revert α; decide

/-- Fact (1): in `ℚ`, at the family `h = 0`, `h(e₁ - e₂, e₁ + e₂) = 0 · 0⁻¹ = 0`, which is no
unit (the source's `h(ω, β)` is a unit).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2_unitH_zero : c2Base.unitH (fun _ => (0 : ℚ)) 2 (1, -1) = 0 ∧
    ¬ IsUnit (c2Base.unitH (fun _ => (0 : ℚ)) 2 (1, -1)) := by
  rw [c2_unitH, zero_mul]
  exact ⟨rfl, not_isUnit_zero⟩

/-- Fact (2): at the same instance the family `h = 0` has `h_{2e₁} = 0`, while the source's
`h_α` generate the ideals `A H_α` with `H_α ≠ 0` in the domain `A`, so are nonzero.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.1, p. 155.
Catalogue: rt-not-unit-h. -/
theorem c2_h_zero : ¬ ∀ α : Fin 8, (fun _ : Fin 8 => (0 : ℚ)) α ≠ 0 :=
  fun h => h 0 rfl

/-- The printed regime given back: in `ℚ`, at the nonzero family `h = 2`,
`h(e₁ - e₂, e₁ + e₂) = 2 · 2⁻¹ = 1`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §13.20, equation (1), p. 173.
Catalogue: rt-not-unit-h. -/
theorem c2_unitH_two : c2Base.unitH (fun _ => (2 : ℚ)) 2 (1, -1) = 1 := by
  rw [c2_unitH]; norm_num

end AlcoveSignWideUnitH
