import Canon.AlgebraicGeometry.DModule.Quasicoherent
import Mathlib.Algebra.Polynomial.Derivation

noncomputable section

open Polynomial TensorProduct

universe u

namespace RT.Witnesses.AlgebraicGeometry.DModule.Quasicoherent

section RankOne

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- When `Ω_{A/k}` is cyclic, the product of two `1`-forms vanishes. -/
theorem ι_mul_ι_eq_zero {ω₀ : Ω[A⁄k]} (hω : Submodule.span A {ω₀} = ⊤) (m m' : Ω[A⁄k]) :
    ExteriorAlgebra.ι A m * ExteriorAlgebra.ι A m' = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hω ▸ Submodule.mem_top : m ∈ _)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hω ▸ Submodule.mem_top : m' ∈ _)
  rw [map_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    ExteriorAlgebra.ι_sq_zero, smul_zero, smul_zero]

/-- When `Ω_{A/k}` is cyclic, every form is `a + ι m`. -/
theorem exists_eq_algebraMap_add_ι {ω₀ : Ω[A⁄k]} (hω : Submodule.span A {ω₀} = ⊤)
    (x : ExteriorAlgebra A Ω[A⁄k]) :
    ∃ m, x = algebraMap A _ (ExteriorAlgebra.algebraMapInv x) + ExteriorAlgebra.ι A m := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨0, by simp [(ExteriorAlgebra.algebraMap_leftInverse _) r]⟩
  | ι m => exact ⟨m, by simp [ExteriorAlgebra.algebraMapInv]⟩
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [map_add, map_add, map_add]
    exact (congrArg₂ (· + ·) hm hn).trans (by abel)
  | mul x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨ExteriorAlgebra.algebraMapInv x • n + ExteriorAlgebra.algebraMapInv y • m, ?_⟩
    rw [map_mul, map_mul, map_add, map_smul, map_smul]
    refine (congrArg₂ (· * ·) hm hn).trans ?_
    rw [add_mul, mul_add, mul_add, ι_mul_ι_eq_zero hω, Algebra.smul_def, Algebra.smul_def,
      Algebra.commutes (ExteriorAlgebra.algebraMapInv y) (ExteriorAlgebra.ι A m)]
    abel

theorem algebraMapInv_ι (m : Ω[A⁄k]) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι A m) = 0 := by
  simp [ExteriorAlgebra.algebraMapInv]

theorem ι_mem_one (m : Ω[A⁄k]) : ExteriorAlgebra.ι A m ∈ ⋀[A]^1 Ω[A⁄k] := by
  show _ ∈ LinearMap.range _ ^ 1
  rw [pow_one]; exact LinearMap.mem_range_self _ _

/-- Forms of positive degree have no degree-`0` part. -/
theorem algebraMapInv_eq_zero {i : ℕ} {x : ExteriorAlgebra A Ω[A⁄k]}
    (hx : x ∈ ⋀[A]^(i + 1) Ω[A⁄k]) : ExteriorAlgebra.algebraMapInv x = 0 := by
  change x ∈ LinearMap.range (ExteriorAlgebra.ι A) ^ (i + 1) at hx
  rw [pow_succ'] at hx
  refine Submodule.mul_induction_on hx (fun m hm n _ => ?_) (fun a b ha hb => ?_)
  · obtain ⟨m, rfl⟩ := hm
    rw [map_mul, algebraMapInv_ι, zero_mul]
  · rw [map_add, ha, hb, add_zero]

/-- When `Ω_{A/k}` is cyclic, `ι ω ∧ x = ε(x) ι ω`. -/
theorem ι_mul_eq {ω₀ : Ω[A⁄k]} (hω : Submodule.span A {ω₀} = ⊤) (ω : Ω[A⁄k])
    (x : ExteriorAlgebra A Ω[A⁄k]) :
    ExteriorAlgebra.ι A ω * x = ExteriorAlgebra.algebraMapInv x • ExteriorAlgebra.ι A ω := by
  obtain ⟨m, hm⟩ := exists_eq_algebraMap_add_ι hω x
  conv_lhs => rw [hm]
  rw [mul_add, ι_mul_ι_eq_zero hω, add_zero, ← Algebra.commutes, ← Algebra.smul_def]

variable (k A) in
/-- `d x = d(ε x)`, `ε` the degree-`0` part: the de Rham differential when `Ω_{A/k}` is cyclic. -/
def rankOneD : ExteriorAlgebra A Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k] :=
  ((ExteriorAlgebra.ι A).restrictScalars k ∘ₗ (KaehlerDifferential.D k A).toLinearMap) ∘ₗ
    (ExteriorAlgebra.algebraMapInv.toLinearMap.restrictScalars k)

theorem rankOneD_apply (x : ExteriorAlgebra A Ω[A⁄k]) :
    rankOneD k A x =
      ExteriorAlgebra.ι A (KaehlerDifferential.D k A (ExteriorAlgebra.algebraMapInv x)) :=
  rfl

/-- The de Rham differential of an algebra with cyclic `Ω_{A/k}` (a curve with a coordinate). -/
def deRhamOfCyclic {ω₀ : Ω[A⁄k]} (hω : Submodule.span A {ω₀} = ⊤) :
    Algebra.DeRhamDifferential k A where
  d := rankOneD k A
  d_algebraMap a := by
    rw [rankOneD_apply, ExteriorAlgebra.algebraMap_leftInverse]
  d_algebraMap_mul a x := by
    rw [ι_mul_eq hω, rankOneD_apply, rankOneD_apply, map_mul,
      ExteriorAlgebra.algebraMap_leftInverse, Derivation.leibniz, map_add, map_smul, map_smul,
      ← Algebra.smul_def, add_comm]
  d_ι_mul a x := by
    rw [rankOneD_apply, rankOneD_apply, map_mul, algebraMapInv_ι, zero_mul, map_zero, map_zero,
      ι_mul_ι_eq_zero hω, neg_zero]
  mapsTo i x hx := by
    cases i with
    | zero => exact ι_mem_one _
    | succ j => rw [rankOneD_apply, algebraMapInv_eq_zero hx, map_zero, map_zero]; exact zero_mem _
  d_comp_d := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, rankOneD_apply, rankOneD_apply, algebraMapInv_ι, map_zero, map_zero,
      LinearMap.zero_apply]

/-- The graded Leibniz rule `d(x ∧ y) = dx ∧ y + (-1)^p x ∧ dy` for `x ∈ Ωᵖ`. -/
theorem deRhamOfCyclic_d_mul {ω₀ : Ω[A⁄k]} (hω : Submodule.span A {ω₀} = ⊤) (p : ℕ)
    (x : ExteriorAlgebra A Ω[A⁄k]) (hx : x ∈ ⋀[A]^p Ω[A⁄k]) (y : ExteriorAlgebra A Ω[A⁄k]) :
    (deRhamOfCyclic hω).d (x * y) =
      (deRhamOfCyclic hω).d x * y + (-1 : ℤ) ^ p • (x * (deRhamOfCyclic hω).d y) := by
  cases p with
  | zero =>
    change x ∈ LinearMap.range (ExteriorAlgebra.ι A) ^ 0 at hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [(deRhamOfCyclic hω).d_algebraMap_mul, (deRhamOfCyclic hω).d_algebraMap, pow_zero,
      one_zsmul]
  | succ j =>
    obtain ⟨m, hm⟩ := exists_eq_algebraMap_add_ι hω x
    rw [algebraMapInv_eq_zero hx, map_zero, zero_add] at hm
    subst hm
    change rankOneD k A _ = rankOneD k A _ * y + _ • (_ * rankOneD k A y)
    rw [rankOneD_apply, rankOneD_apply, rankOneD_apply, map_mul, algebraMapInv_ι, zero_mul,
      map_zero, map_zero, zero_mul, ι_mul_ι_eq_zero hω, smul_zero, add_zero]

end RankOne

section Line

variable (k : Type u) [Field k]

/-- `Ω_{k[x]/k} = k[x] dx`. -/
theorem span_D_X : Submodule.span k[X] {KaehlerDifferential.D k k[X] X} = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  have h : KaehlerDifferential.D k k[X] p =
      derivative p • KaehlerDifferential.D k k[X] X := by
    rw [← mkDerivation_apply]
    exact DFunLike.congr_fun (derivation_ext (mkDerivation_X k _).symm) p
  rw [SetLike.mem_coe, h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The coordinate system `(x; d/dx)` on the affine line. -/
def coordLine : Algebra.CoordinateSystem k k[X] 1 where
  coord _ := X
  vectorField _ := derivative'
  vectorField_coord i j := by simp [Subsingleton.elim i j]
  eq_sum D := Polynomial.derivation_ext (by simp)

end Line

/-- The algebraic de Rham complex `DR_{𝔸¹}` of the affine line over `ℚ`:
`Ω⁰ = ℚ[x] → Ω¹ = ℚ[x] dx`, `f ↦ f' dx` (Bernstein, §2.5). -/
def deRhamLine : Algebra.DeRhamDifferential ℚ ℚ[X] :=
  deRhamOfCyclic (span_D_X ℚ)

section Structure

variable {k : Type u} [Field k]

local notation "E" => ExteriorAlgebra k[X] Ω[k[X]⁄k]

/-- `Ω^• ⊗_A A ≅ Ω^•` intertwines the action of forms. -/
theorem rid_smul (x : E) (η : E ⊗[k[X]] k[X]) :
    TensorProduct.rid k[X] E (x • η) = x * TensorProduct.rid k[X] E η := by
  induction η using TensorProduct.induction_on with
  | zero => simp
  | tmul y h => rw [smul_tmul', rid_tmul, rid_tmul, smul_eq_mul, mul_smul_comm]
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb, mul_add]

theorem rid_symm_mul (x y : E) :
    (TensorProduct.rid k[X] E).symm (x * y) = x • (TensorProduct.rid k[X] E).symm y := by
  simp [smul_tmul']

variable (k) in
/-- `d` on `Ω^• ⊗_A A`, transported from `Ω^•` along `Ω^• ⊗_A A ≅ Ω^•`. -/
def ridD : E ⊗[k[X]] k[X] →ₗ[k] E ⊗[k[X]] k[X] :=
  ((TensorProduct.rid k[X] E).symm.toLinearMap.restrictScalars k ∘ₗ
    (deRhamOfCyclic (span_D_X k)).d) ∘ₗ (TensorProduct.rid k[X] E).toLinearMap.restrictScalars k

theorem ridD_apply (η : E ⊗[k[X]] k[X]) :
    ridD k η = (TensorProduct.rid k[X] E).symm
      ((deRhamOfCyclic (span_D_X k)).d (TensorProduct.rid k[X] E η)) :=
  rfl

variable (k) in
/-- `DR(O)` on the line: `d(f ⊗ 1) = f' dx ⊗ 1`, with `O = k[x]` a `D`-module through `d/dx`. -/
def deRhamLineStructureSheafOf :
    Algebra.DeRhamDModule (deRhamOfCyclic (span_D_X k)) (coordLine k) k[X] where
  smul_eq a h := rfl
  d := ridD k
  d_one_tmul h := by
    have hD : KaehlerDifferential.D k k[X] h =
        derivative h • KaehlerDifferential.D k k[X] X := by
      rw [← mkDerivation_apply]
      exact DFunLike.congr_fun (derivation_ext (mkDerivation_X k _).symm) h
    rw [ridD_apply, rid_tmul, Algebra.smul_def, mul_one, (deRhamOfCyclic _).d_algebraMap, hD,
      Fin.sum_univ_one, map_smul, rid_symm_apply, smul_tmul, smul_eq_mul, mul_one]
    rfl
  d_smul p x hx η := by
    rw [ridD_apply, ridD_apply, rid_smul, deRhamOfCyclic_d_mul _ p x hx, map_add, map_zsmul,
      rid_symm_mul, rid_symm_mul, LinearEquiv.symm_apply_apply]
  mapsTo i η hη := by
    obtain ⟨ζ, rfl⟩ := hη
    induction ζ using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul y h =>
      refine ⟨⟨_, (deRhamOfCyclic (span_D_X k)).mapsTo i _ (Submodule.smul_mem _ h y.2)⟩ ⊗ₜ 1, ?_⟩
      rw [map_tmul, ridD_apply, map_tmul, rid_tmul]
      rfl
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  d_comp_d := LinearMap.ext fun η => by
    rw [LinearMap.comp_apply, ridD_apply, ridD_apply, LinearEquiv.apply_symm_apply,
      ← LinearMap.comp_apply (deRhamOfCyclic _).d, (deRhamOfCyclic _).d_comp_d,
      LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end Structure

end RT.Witnesses.AlgebraicGeometry.DModule.Quasicoherent
