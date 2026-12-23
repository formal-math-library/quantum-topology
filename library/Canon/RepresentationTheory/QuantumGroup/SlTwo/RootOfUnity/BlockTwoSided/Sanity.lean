import Canon.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity.BlockTwoSided
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

noncomputable section

namespace SlTwoBlockTwoSided.Sanity

open QuantumSl2 QuantumSl2.HalfLetter

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The test field `𝔽₇`, carrying only its field structure. -/
def F7 : Type := ZMod 7

instance : Field F7 := inferInstanceAs (Field (ZMod 7))

instance : DecidableEq F7 := inferInstanceAs (DecidableEq (ZMod 7))

/-- The test value `q = 2` in `F7` (inverse `4`), of order `3`. -/
def q2 : F7ˣ := ⟨2, 4, by decide +kernel, by decide +kernel⟩

/-- The images of the four generators, as a function on `HalfLetter`. -/
def genImage {B : Type*} (e f h hi : B) : HalfLetter → B
  | E => e | F => f | kHalf => h | kHalfInv => hi

/-- The trivial character of `u_q sl₂` at `q = 2`, `N = 3`: `k^{±1/2} ↦ 1`, `E, F ↦ 0`. -/
def counit : SmallUq q2 3 →ₐ[F7] F7 :=
  RingQuot.liftAlgHom F7 ⟨FreeAlgebra.lift F7 (genImage 0 0 1 1), by
    intro x y r
    cases r with
    | half r => cases r <;> simp only [map_mul, map_sub, map_pow, map_smul, map_one,
        FreeAlgebra.lift_ι_apply, genImage] <;> decide +kernel
    | _ =>
      simp only [map_pow, map_zero, map_one, FreeAlgebra.lift_ι_apply, genImage]
      decide +kernel⟩

/-- `((q - q⁻¹)²)⁻¹ = 2` at `q = 2` in `F7`. -/
theorem inv_sq_sub : ((((q2 : F7ˣ) : F7) - ((q2⁻¹ : F7ˣ) : F7)) ^ 2)⁻¹ = 2 :=
  (eq_inv_of_mul_eq_one_left (by decide +kernel)).symm

/-- The trivial character kills `block q2 3 2`: `C` acts on it by `c₀ ≠ c₂`. -/
theorem counit_block_two (a : SmallUq q2 3) (ha : a ∈ block q2 3 2) : counit a = 0 := by
  set c := UqTilde.toSmall q2 3 (UqTilde.casimir q2)
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 ha
  have hsub : LinearMap.mulLeft F7 c - casimirEigenvalue q2 2 • 1 =
      LinearMap.mulLeft F7 (c - algebraMap F7 _ (casimirEigenvalue q2 2)) := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_mul]
    rw [Algebra.smul_def]
  rw [hsub, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply] at hm
  have h := congrArg counit hm
  have hc : counit c = casimirEigenvalue q2 0 := by
    simp only [c, UqTilde.casimir, casimirEigenvalue, map_add, map_mul, map_smul, map_pow,
      UqTilde.toSmall, UqTilde.gen, RingQuot.liftAlgHom_mkAlgHom_apply, counit,
      FreeAlgebra.lift_ι_apply, genImage, div_eq_mul_inv, inv_sq_sub]
    decide +kernel
  have hd : casimirEigenvalue q2 0 - casimirEigenvalue q2 2 ≠ 0 := by
    simp only [casimirEigenvalue, div_eq_mul_inv, inv_sq_sub]; decide +kernel
  simp only [map_mul, map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    hc, map_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hd)

/-- Characterisation: for `q² ≠ 1` the bilateral ideal `blockTwoSided` has the carrier of `block`.
Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem mem_blockTwoSided {k : Type*} [Field k] (q : kˣ) (hq : (q : k) ^ 2 ≠ 1) (N n : ℕ)
    (x : SmallUq q N) : x ∈ blockTwoSided q hq N n ↔ x ∈ block q N n :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- There are a field, a `q` with `q² ≠ 1` and a character of `u_q sl₂` (`N = 3`) that
vanishes on the Steinberg block `B₂` as a bilateral ideal (at `𝔽₇`, `q = 2`: the trivial
character); so `B₂` is a proper ideal.
Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem exists_char_zero_on_blockTwoSided :
    ∃ (k : Type) (_ : Field k) (q : kˣ) (hq : (q : k) ^ 2 ≠ 1) (χ : SmallUq q 3 →ₐ[k] k),
      ∀ x ∈ blockTwoSided q hq 3 2, χ x = 0 :=
  ⟨F7, inferInstance, q2, by decide +kernel, counit,
    fun x hx => counit_block_two x ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).1 hx)⟩

/-- Characterisation: at `𝔽₇`, `q = 2`, `N = 3`, the trivial character vanishes on `a * x` and on
`x * a` for `x` in the Steinberg block `B₂` (uses the closure lemmas in its proof; the statement
itself follows from `map_mul` and `counit_block_two`, so it is no test of the ideal property).
Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem counit_mul_block_two (a x : SmallUq q2 3) (hx : x ∈ block q2 3 2) :
    counit (a * x) = 0 ∧ counit (x * a) = 0 :=
  ⟨counit_block_two _
      (block_mul_left_mem q2 3 2 (toSmall_casimir_central q2 (by decide +kernel) 3) x a hx),
    counit_block_two _ (block_mul_right_mem q2 3 2 x a hx)⟩

/-- Non-instance: without `q² ≠ 1` the image of `C` need not be central: at `𝔽₇`, `q = 1`,
`N = 2`, the representation `E ↦ e₀₁`, `F ↦ e₁₀`, `k^{±1/2} ↦ 1` sends `C E` to `e₀₁` and
`E C` to `0`.
Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem exists_casimir_mul_E_ne_at_sq_eq_one :
    ∃ (k : Type) (_ : Field k) (q : kˣ), (q : k) ^ 2 = 1 ∧
      UqTilde.toSmall q 2 (UqTilde.casimir q) * SmallUq.gen q 2 E ≠
        SmallUq.gen q 2 E * UqTilde.toSmall q 2 (UqTilde.casimir q) := by
  refine ⟨F7, inferInstance, 1, by decide +kernel, fun h => ?_⟩
  let ρ : SmallUq (1 : F7ˣ) 2 →ₐ[F7] Matrix (Fin 2) (Fin 2) F7 :=
    RingQuot.liftAlgHom F7 ⟨FreeAlgebra.lift F7 (genImage !![0, 1; 0, 0] !![0, 0; 1, 0] 1 1), by
      intro x y r
      cases r with
      | half r => cases r <;> simp only [map_mul, map_sub, map_pow, map_smul, map_one,
          FreeAlgebra.lift_ι_apply, genImage] <;> decide +kernel
      | _ =>
        simp only [map_pow, map_zero, map_one, FreeAlgebra.lift_ι_apply, genImage]
        decide +kernel⟩
  have h' := congrArg ρ h
  simp only [ρ, UqTilde.casimir, map_add, map_mul, map_smul, map_pow, UqTilde.toSmall,
    UqTilde.gen, SmallUq.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    genImage] at h'
  revert h'
  decide +kernel

end SlTwoBlockTwoSided.Sanity

end
