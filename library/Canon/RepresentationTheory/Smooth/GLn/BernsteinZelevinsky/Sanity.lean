import Canon.RepresentationTheory.Smooth.GLn.BernsteinZelevinsky
import Canon.NumberTheory.Automorphic.FunctionField.GLn
import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Parabolic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.SimpleModule.Rank

noncomputable section

open Matrix Matrix.GeneralLinearGroup CategoryTheory MeasureTheory
open scoped NNReal Pointwise

namespace BernsteinZelevinskySanity

/-- The standard norm of `ℝ` is the absolute value: `d(ux) = |u| dx`. -/
theorem distribHaarChar_real (u : ℝˣ) : (distribHaarChar ℝ u : ℝ) = |(u : ℝ)| := by
  rw [distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume) (s := Set.Icc (0 : ℝ) 1)
    (by simp) (by simp) (r := Real.nnabs u) ?_, Real.coe_nnabs]
  change volume ((u : ℝ) • Set.Icc (0 : ℝ) 1) = _
  rw [Measure.addHaar_smul, Module.finrank_self, pow_one, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_nnabs]

/-- The element `(2)` of `GL(1, ℝ)`. -/
def twoGL : GL (Fin 1) ℝ := mkOfDetNeZero !![2] (by simp)

theorem det_twoGL : (det twoGL : ℝ) = 2 := by
  change Matrix.det (twoGL : Matrix (Fin 1) (Fin 1) ℝ) = 2
  simp [twoGL]

/-- The scalar matrix `2 · 1` of `GL(2, ℝ)`. -/
def twoScalarGL : GL (Fin 2) ℝ := mkOfDetNeZero !![2, 0; 0, 2] (by norm_num [det_fin_two])

theorem det_twoScalarGL : (det twoScalarGL : ℝ) = 4 := by
  change Matrix.det (twoScalarGL : Matrix (Fin 2) (Fin 2) ℝ) = 4
  simp [twoScalarGL, det_fin_two]
  norm_num

/-- The upper unitriangular matrix `(1 1; 0 1)` of `GL(2, ℝ)`. -/
def upperUnitGL : GL (Fin 2) ℝ := mkOfDetNeZero !![1, 1; 0, 1] (by norm_num [det_fin_two])

/-- The lower unitriangular matrix `(1 0; 1 1)` of `GL(2, ℝ)`. -/
def lowerUnitGL : GL (Fin 2) ℝ := mkOfDetNeZero !![1, 0; 1, 1] (by norm_num [det_fin_two])

/-- The element `(3)` of `GL(1, ℝ)`. -/
def threeGL : GL (Fin 1) ℝ := mkOfDetNeZero !![3] (by simp)

/-- The upper triangular matrix `(2 1; 0 3)` of `GL(2, ℝ)`. -/
def upperTwoOneThreeGL : GL (Fin 2) ℝ := mkOfDetNeZero !![2, 1; 0, 3] (by norm_num [det_fin_two])

/-- A quotient of `V ⧸ ⊤` is zero. -/
theorem subsingleton_quotient_quotient {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : Submodule ℂ V) (q : Submodule ℂ (V ⧸ p)) (hp : p = ⊤) :
    Subsingleton ((V ⧸ p) ⧸ q) := by
  subst hp
  infer_instance

/-- `ν((2)) = |2| = 2` on `GL(1, ℝ)`. -/
theorem normDet_twoGL : normDet ℝ (Fin 1) twoGL = 2 := by
  apply NNReal.eq
  rw [normDet, MonoidHom.coe_comp, Function.comp_apply, distribHaarChar_real, det_twoGL]
  norm_num

/-- `ν(2 · 1_{GL(2, ℝ)}) = |det| = |4| = 4`, not `|2|`: `ν` reads the determinant, not an
entry. -/
theorem normDet_twoScalarGL : normDet ℝ (Fin 2) twoScalarGL = 4 := by
  apply NNReal.eq
  rw [normDet, MonoidHom.coe_comp, Function.comp_apply, distribHaarChar_real, det_twoScalarGL]
  norm_num

/-- `ν(2 · 1_{GL(2, ℝ)}) = |2|²` with `|·|` Mathlib's Haar scaling character
`distribHaarChar`. -/
theorem normDet_twoScalarGL_eq_distribHaarChar_sq :
    normDet ℝ (Fin 2) twoScalarGL =
      distribHaarChar ℝ (Units.mk0 (2 : ℝ) two_ne_zero) ^ 2 := by
  apply NNReal.eq
  rw [normDet, MonoidHom.coe_comp, Function.comp_apply, NNReal.coe_pow, distribHaarChar_real,
    distribHaarChar_real, det_twoScalarGL]
  norm_num

/-- `ν(a)^{m/2} ν(d)^{-k/2}` with `k = 1`, `m = 2`, `a = (2)`, `d = 1` is `ν(2) = 2`. -/
theorem blockModulusSqrt_twoGL :
    ((blockModulusSqrt ℝ (MonoidHom.id (GL (Fin 1) ℝ)) (1 : GL (Fin 1) ℝ →* GL (Fin 2) ℝ)
      twoGL : ℂˣ) : ℂ) = 2 := by
  simp only [blockModulusSqrt, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, MonoidHom.id_apply,
    MonoidHom.one_apply, map_one, one_pow, div_one, Fintype.card_fin, normDet_twoGL]
  rw [NNReal.sqrt_sq]
  simp

/-- `ν(a)^{m/2} ν(d)^{-k/2}` with `k = m = 1`, `a = 1`, `d = (2)` is `2^{-1/2}`: the exponent of
`ν(d)` is negative. -/
theorem blockModulusSqrt_dTwoGL :
    ((blockModulusSqrt ℝ (1 : GL (Fin 1) ℝ →* GL (Fin 1) ℝ) (MonoidHom.id (GL (Fin 1) ℝ))
      twoGL : ℂˣ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp only [blockModulusSqrt, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, MonoidHom.id_apply,
    MonoidHom.one_apply, map_one, Fintype.card_fin, pow_one, normDet_twoGL]
  rw [← Complex.ofReal_inv]
  congr 1
  rw [Real.coe_sqrt, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div, Real.sqrt_inv]

/-- `(1 1; 0 1) ∈ Q_b` for `b = (false, true)`: `Q_b` is block upper-triangular. -/
theorem upperUnitGL_mem_boolBlockTriangularSubgroup :
    upperUnitGL ∈ boolBlockTriangularSubgroup ℝ ![false, true] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [upperUnitGL]
  exact absurd h (by decide)

/-- `(1 0; 1 1) ∉ Q_b` for `b = (false, true)`: `Q_b` is not block lower-triangular. -/
theorem lowerUnitGL_not_mem_boolBlockTriangularSubgroup :
    lowerUnitGL ∉ boolBlockTriangularSubgroup ℝ ![false, true] := fun h => by
  have := h (i := 1) (j := 0) (by decide)
  simp [lowerUnitGL] at this

/-- `Q_b` is Canon's block-triangular subgroup `blockTriangularSubgroup b` at the colour order
`false < true` of `Bool`: `g_{ij} = 0` whenever `b j < b i`, with the same orientation. -/
theorem boolBlockTriangularSubgroup_eq_blockTriangularSubgroup {ι F : Type*} [Fintype ι]
    [DecidableEq ι] [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
    (b : ι → Bool) : boolBlockTriangularSubgroup F b = blockTriangularSubgroup (R := F) b :=
  rfl

/-- `(2 1; 0 3)` as an element of `⊤ ∩ Q_b`, `b = (false, true)`. -/
def upperTwoOneThreeH :
    (boolBlockTriangularSubgroup ℝ ![false, true]).subgroupOf (⊤ : Subgroup (GL (Fin 2) ℝ)) :=
  ⟨⟨upperTwoOneThreeGL, Subgroup.mem_top _⟩, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [upperTwoOneThreeGL]
    exact absurd h (by decide)⟩

/-- The Levi blocks of `(2 1; 0 3)` for `b = (false, true)` are `a = (2)` and `d = (3)`. -/
theorem blockDiagonalProjection_upperTwoOneThree :
    blockDiagonalProjection ℝ ⊤ ![false, true] false (fun _ : Fin 1 => (0 : Fin 2))
        (fun _ _ _ => Subsingleton.elim _ _) (by decide) upperTwoOneThreeH = twoGL ∧
      blockDiagonalProjection ℝ ⊤ ![false, true] true (fun _ : Fin 1 => (1 : Fin 2))
        (fun _ _ _ => Subsingleton.elim _ _) (by decide) upperTwoOneThreeH = threeGL := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [blockDiagonalProjection, upperTwoOneThreeH, upperTwoOneThreeGL, twoGL, threeGL]

/-- With one block (`b ≡ true`, `e = id`), the Levi projection is the inclusion
`H ↪ GL(2, ℝ)`, i.e. `MonoidHom.toHomUnits` of the matrix of `h`. -/
theorem blockDiagonalProjection_univ_eq_toHomUnits :
    blockDiagonalProjection ℝ ⊤ (fun _ : Fin 2 => true) true id Function.injective_id
        (fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩) =
      MonoidHom.toHomUnits ((Units.coeHom (Matrix (Fin 2) (Fin 2) ℝ)).comp
        ((⊤ : Subgroup (GL (Fin 2) ℝ)).subtype.comp (Subgroup.subtype _))) := by
  ext g i j
  simp [blockDiagonalProjection]

/-- `b = (false, true)` on `Fin 2`, the block pattern of `glMirabolicProduct 1 0`. -/
abbrev caseIIBlocks : Fin 2 → Bool := fun i => decide (1 ≤ (i : ℕ))

/-- `(2 x; 0 1) ∈ H = P_2 ∩ Q_b`, case (II) with `k = 1`, `p = 0`. -/
def upperTwoH (x : ℝ) :
    (boolBlockTriangularSubgroup ℝ caseIIBlocks).subgroupOf (mirabolic ℝ (Fin.last 1)) :=
  ⟨⟨mkOfDetNeZero !![2, x; 0, 1] (by norm_num [det_fin_two]),
    (mem_mirabolic ℝ).2 (funext fun j => by fin_cases j <;> simp)⟩, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
    exact absurd h (by decide)⟩

/-- Case (II), `k = 1`, `p = 0`: the inducing representation of `glMirabolicProduct 1 0 1 1`
acts on `h = (2 x; 0 1)` by `ν(a)^{m/2} ν(d)^{-k/2} = ν(2)^{1/2} = 2^{1/2}`. -/
theorem blockInducingRep_caseII_upperTwoH (x : ℝ) :
    blockInducingRep (mirabolic ℝ (Fin.last 1)) caseIIBlocks
      (fun y : Fin 1 => (⟨y, by omega⟩ : Fin 2)) (fun y : Fin 1 => (⟨1 + y, by omega⟩ : Fin 2))
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _) (by decide)
      (by decide) ⊤ (mirabolic ℝ (Fin.last 0)) (fun _ => Subgroup.mem_top _)
      (fun h => (mem_mirabolic ℝ).2 <| funext fun j =>
        (congrFun ((mem_mirabolic ℝ).1 h.1.2) _).trans (by simp [Pi.single_apply, Fin.ext_iff]))
      ((Representation.trivial ℂ (GL (Fin 1) ℝ) ℂ).comp (⊤ : Subgroup (GL (Fin 1) ℝ)).subtype)
      (Representation.trivial ℂ (mirabolic ℝ (Fin.last 0)) ℂ) (upperTwoH x) =
      ((Real.sqrt 2 : ℝ) : ℂ) • 1 := by
  have ha : blockDiagonalProjection ℝ (mirabolic ℝ (Fin.last 1)) caseIIBlocks false
      (fun y : Fin 1 => (⟨y, by omega⟩ : Fin 2)) (fun _ _ _ => Subsingleton.elim _ _)
      (by decide) (upperTwoH x) = twoGL := by
    ext i j; fin_cases i; fin_cases j; simp [blockDiagonalProjection, upperTwoH, twoGL]
  have hd : blockDiagonalProjection ℝ (mirabolic ℝ (Fin.last 1)) caseIIBlocks true
      (fun y : Fin 1 => (⟨1 + y, by omega⟩ : Fin 2)) (fun _ _ _ => Subsingleton.elim _ _)
      (by decide) (upperTwoH x) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [blockDiagonalProjection, upperTwoH]
  simp only [blockInducingRep, Representation.twist_apply]
  congr 1
  · simp only [blockModulusSqrt, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, ha, hd,
      map_one, div_one, Fintype.card_fin, pow_one, normDet_twoGL]
    norm_num
  · ext
    simp [Representation.extTensor, Representation.tprod_apply]

/-- Case (II), `k = 1`, `p = 0`: in `i_{U,ε}(1 ⊠ 1) = glMirabolicProduct 1 0 1 1`,
`(h · f)(1) = f(h) = 2^{1/2} f(1)` for `h = (2 x; 0 1) ∈ H`. -/
theorem blockInducedRep_caseII_upperTwoH (x : ℝ) :
    ∀ f : ((boolBlockTriangularSubgroup ℝ caseIIBlocks).subgroupOf
      (mirabolic ℝ (Fin.last 1))).inducedSpace _,
    (blockInducedRep (mirabolic ℝ (Fin.last 1)) caseIIBlocks
      (fun y : Fin 1 => (⟨y, by omega⟩ : Fin 2)) (fun y : Fin 1 => (⟨1 + y, by omega⟩ : Fin 2))
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _) (by decide)
      (by decide) ⊤ (mirabolic ℝ (Fin.last 0)) (fun _ => Subgroup.mem_top _)
      (fun h => (mem_mirabolic ℝ).2 <| funext fun j =>
        (congrFun ((mem_mirabolic ℝ).1 h.1.2) _).trans (by simp [Pi.single_apply, Fin.ext_iff]))
      ((Representation.trivial ℂ (GL (Fin 1) ℝ) ℂ).comp (⊤ : Subgroup (GL (Fin 1) ℝ)).subtype)
      (Representation.trivial ℂ (mirabolic ℝ (Fin.last 0)) ℂ) (upperTwoH x).1 f).1 1 =
      ((Real.sqrt 2 : ℝ) : ℂ) • f.1 1 := by
  intro f
  have := f.2.1 (upperTwoH x) 1
  rw [mul_one] at this
  change f.1 (1 * (upperTwoH x).1) = _
  rw [one_mul, this, blockInducingRep_caseII_upperTwoH]
  rfl

/-- `b = (true, false)` on `Fin 2`, the block pattern of `mirabolicGLProduct 0 1`. -/
abbrev caseIIIBlocks : Fin 2 → Bool := fun i => decide ((i : ℕ) < 1)

/-- `(2 0; 0 1) ∈ H = P_2 ∩ Q_b`, case (III) with `p = 0`, `m = 1`. -/
def diagTwoOneH :
    (boolBlockTriangularSubgroup ℝ caseIIIBlocks).subgroupOf (mirabolic ℝ (Fin.last 1)) :=
  ⟨⟨mkOfDetNeZero !![2, 0; 0, 1] (by norm_num [det_fin_two]),
    (mem_mirabolic ℝ).2 (funext fun j => by fin_cases j <;> simp)⟩, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Case (III), `p = 0`, `m = 1`: the inducing representation of `mirabolicGLProduct 0 1 1 1`
acts on `h = (2 0; 0 1)` (`m₂ = (2) ∈ G_1` upper-left, `m₁ = (1) ∈ P_1`) by
`ν(a)^{m/2} ν(d)^{-k/2} = ν(2)^{-1/2} = 2^{-1/2}`, i.e. `ε(m₁, m₂) = ν(m₂)^{-1/2}`. -/
theorem blockInducingRep_caseIII_diagTwoOneH :
    blockInducingRep (mirabolic ℝ (Fin.last 1)) caseIIIBlocks
      (fun y : Fin 1 => (⟨1 + y, by omega⟩ : Fin 2)) (fun y : Fin 1 => (⟨y, by omega⟩ : Fin 2))
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _) (by decide)
      (by decide) (mirabolic ℝ (Fin.last 0)) ⊤
      (fun h => (mem_mirabolic ℝ).2 <| funext fun j =>
        (congrFun ((mem_mirabolic ℝ).1 h.1.2) _).trans (by simp [Pi.single_apply, Fin.ext_iff]))
      (fun _ => Subgroup.mem_top _) (Representation.trivial ℂ (mirabolic ℝ (Fin.last 0)) ℂ)
      ((Representation.trivial ℂ (GL (Fin 1) ℝ) ℂ).comp (⊤ : Subgroup (GL (Fin 1) ℝ)).subtype)
      diagTwoOneH =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • 1 := by
  have ha : blockDiagonalProjection ℝ (mirabolic ℝ (Fin.last 1)) caseIIIBlocks false
      (fun y : Fin 1 => (⟨1 + y, by omega⟩ : Fin 2)) (fun _ _ _ => Subsingleton.elim _ _)
      (by decide) diagTwoOneH = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [blockDiagonalProjection, diagTwoOneH]
  have hd : blockDiagonalProjection ℝ (mirabolic ℝ (Fin.last 1)) caseIIIBlocks true
      (fun y : Fin 1 => (⟨y, by omega⟩ : Fin 2)) (fun _ _ _ => Subsingleton.elim _ _)
      (by decide) diagTwoOneH = twoGL := by
    ext i j; fin_cases i; fin_cases j; simp [blockDiagonalProjection, diagTwoOneH, twoGL]
  simp only [blockInducingRep, Representation.twist_apply]
  congr 1
  · simp only [blockModulusSqrt, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, ha, hd,
      map_one, Fintype.card_fin, pow_one, normDet_twoGL]
    rw [← Complex.ofReal_inv]
    congr 1
    rw [Real.coe_sqrt, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div, Real.sqrt_inv]
  · ext
    simp [Representation.extTensor, Representation.tprod_apply]

/-- Case (III), `p = 0`, `m = 1`: in `i_{U,ε}(1 ⊠ 1) = mirabolicGLProduct 0 1 1 1`,
`(h · f)(1) = f(h) = 2^{-1/2} f(1)` for `h = (2 0; 0 1) ∈ H`. -/
theorem blockInducedRep_caseIII_diagTwoOneH :
    ∀ f : ((boolBlockTriangularSubgroup ℝ caseIIIBlocks).subgroupOf
      (mirabolic ℝ (Fin.last 1))).inducedSpace _,
    (blockInducedRep (mirabolic ℝ (Fin.last 1)) caseIIIBlocks
      (fun y : Fin 1 => (⟨1 + y, by omega⟩ : Fin 2)) (fun y : Fin 1 => (⟨y, by omega⟩ : Fin 2))
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _) (by decide)
      (by decide) (mirabolic ℝ (Fin.last 0)) ⊤
      (fun h => (mem_mirabolic ℝ).2 <| funext fun j =>
        (congrFun ((mem_mirabolic ℝ).1 h.1.2) _).trans (by simp [Pi.single_apply, Fin.ext_iff]))
      (fun _ => Subgroup.mem_top _) (Representation.trivial ℂ (mirabolic ℝ (Fin.last 0)) ℂ)
      ((Representation.trivial ℂ (GL (Fin 1) ℝ) ℂ).comp (⊤ : Subgroup (GL (Fin 1) ℝ)).subtype)
      diagTwoOneH.1 f).1 1 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • f.1 1 := by
  intro f
  have := f.2.1 diagTwoOneH 1
  rw [mul_one] at this
  change f.1 (1 * diagTwoOneH.1) = _
  rw [one_mul, this, blockInducingRep_caseIII_diagTwoOneH]
  rfl

/-- Case (II), `k = 1`, `p = 0`, through `glMirabolicProduct` itself: in `1 × 1 ∈ Alg P_2`
(`G_1` upper-left, `P_1` lower-right), `(h · f)(1) = f(h) = ν(2)^{1/2} f(1) = 2^{1/2} f(1)` for
`h = (2 x; 0 1)`. -/
theorem glMirabolicProduct_upperTwoH (x : ℝ) :
    ∀ f, (glMirabolicProduct 1 0 (Representation.trivial ℂ (GL (Fin 1) ℝ) ℂ)
      (Representation.trivial ℂ (mirabolic ℝ (Fin.last 0)) ℂ) (upperTwoH x).1 f).1 1 =
      ((Real.sqrt 2 : ℝ) : ℂ) • f.1 1 :=
  blockInducedRep_caseII_upperTwoH x

/-- `ν = 1` on `GL_0 = {1}`: the Levi block of size `0` contributes the factor `1`. -/
theorem normDet_fin_zero (a : GL (Fin 0) ℝ) : normDet ℝ (Fin 0) a = 1 := by
  rw [show a = 1 from Units.ext (Subsingleton.elim _ _), map_one]

/-- Case (II) degenerate, `k = 0`, `p = 1`, through `glMirabolicProduct`: `b ≡ true`, so
`H = P_2`, the character is `ν(a)^{2/2} ν(d)^{-0/2} = 1` (`a ∈ GL_0`), and in `1 × 1 ∈ Alg P_2`
every `h ∈ P_2` gives `(h · f)(1) = f(h) = f(1)`. -/
theorem glMirabolicProduct_zero_one (h : mirabolic ℝ (Fin.last 1)) :
    ∀ f, (glMirabolicProduct 0 1 (Representation.trivial ℂ (GL (Fin 0) ℝ) ℂ)
      (Representation.trivial ℂ (mirabolic ℝ (Fin.last 1)) ℂ) h f).1 1 = f.1 1 := by
  intro f
  have hb : h ∈ (boolBlockTriangularSubgroup ℝ fun i : Fin 2 => decide (0 ≤ (i : ℕ))).subgroupOf
      (mirabolic ℝ (Fin.last 1)) := fun i j hij => absurd hij (by simp)
  have := f.2.1 ⟨h, hb⟩ 1
  rw [mul_one] at this
  change f.1 (1 * h) = _
  rw [one_mul, this]
  simp only [blockInducingRep, Representation.twist_apply, blockModulusSqrt, MonoidHom.coe_mk,
    OneHom.coe_mk, Units.val_mk0, normDet_fin_zero, Fintype.card_fin, pow_zero, one_pow,
    div_one, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one, one_smul]
  induction f.1 1 using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp [Representation.extTensor, Representation.tprod_apply]
  | add v w hv hw => rw [map_add, hv, hw]

/-- Case (III), `p = 0`, `m = 1`, through `mirabolicGLProduct` itself: in `1 × 1 ∈ Alg P_2`
(`G_1` upper-left, `P_1` lower-right), `(h · f)(1) = f(h) = ν(2)^{-1/2} f(1) = 2^{-1/2} f(1)`
for `h = (2 0; 0 1)`. -/
theorem mirabolicGLProduct_diagTwoOneH :
    ∀ f, (mirabolicGLProduct 0 1 (Representation.trivial ℂ (mirabolic ℝ (Fin.last 0)) ℂ)
      (Representation.trivial ℂ (GL (Fin 1) ℝ) ℂ) diagTwoOneH.1 f).1 1 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • f.1 1 :=
  blockInducedRep_caseIII_diagTwoOneH

/-- Case (III) degenerate, `p = 1`, `m = 0`, through `mirabolicGLProduct`: `b ≡ false`, so
`H = P_2`, the character is `ν(a)^{0/2} ν(d)^{-2/2} = 1` (`d ∈ GL_0`), and in `1 × 1 ∈ Alg P_2`
every `h ∈ P_2` gives `(h · f)(1) = f(h) = f(1)`. -/
theorem mirabolicGLProduct_one_zero (h : mirabolic ℝ (Fin.last 1)) :
    ∀ f, (mirabolicGLProduct 1 0 (Representation.trivial ℂ (mirabolic ℝ (Fin.last 1)) ℂ)
      (Representation.trivial ℂ (GL (Fin 0) ℝ) ℂ) h f).1 1 = f.1 1 := by
  intro f
  have hb : h ∈ (boolBlockTriangularSubgroup ℝ fun i : Fin 2 => decide ((i : ℕ) < 0)).subgroupOf
      (mirabolic ℝ (Fin.last 1)) := fun i j hij => absurd hij (by simp)
  have := f.2.1 ⟨h, hb⟩ 1
  rw [mul_one] at this
  change f.1 (1 * h) = _
  rw [one_mul, this]
  simp only [blockInducingRep, Representation.twist_apply, blockModulusSqrt, MonoidHom.coe_mk,
    OneHom.coe_mk, Units.val_mk0, normDet_fin_zero, Fintype.card_fin, pow_zero, one_pow,
    div_one, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one, one_smul]
  induction f.1 1 using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp [Representation.extTensor, Representation.tprod_apply]
  | add v w hv hw => rw [map_add, hv, hw]

section Ring

variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [∀ p, LocallyCompactSpace (mirabolic F (Fin.last p))]

omit [IsTopologicalRing F] [∀ p, LocallyCompactSpace (mirabolic F (Fin.last p))] in
/-- `[π]` is homogeneous of degree `n` for `π ∈ Alg G_n`. -/
theorem classOf_eq_of_degree {n : ℕ} (π : SmoothRep (GL (Fin n) F)) (h : π.obj.ρ.length ≠ ⊤) :
    BernsteinZelevinskyRing.classOf π h =
      DirectSum.of _ n (BernsteinZelevinskyRing.classOf π h n) := by
  simp only [BernsteinZelevinskyRing.classOf, DirectSum.of_eq_same]

/-- `D` is the identity on `R_0`: `D[π] = [π^{(0)}] = [π]` for `π ∈ Alg G_0`. -/
theorem derivative_classOf_of_degree_zero {ψ : AddChar F ℂ}
    (O : BernsteinZelevinskyRing.Operations ψ) (π : SmoothRep (GL (Fin 0) F))
    (h : π.obj.ρ.length ≠ ⊤) :
    O.derivative (BernsteinZelevinskyRing.classOf π h) = BernsteinZelevinskyRing.classOf π h := by
  have := O.derivative_classOf 0 π h (fun k => (Nat.zero_sub k).symm ▸ π)
    (fun k => by obtain rfl : k = 0 := Fin.fin_one_eq_zero k; exact h)
    (fun k => by obtain rfl : k = 0 := Fin.fin_one_eq_zero k; exact ⟨Iso.refl _⟩)
  rw [this, Fin.sum_univ_one]

end Ring

section Nondegenerate

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [∀ p, LocallyCompactSpace (mirabolic F (Fin.last p))] (ψ : AddChar F ℂ)

/-- The trivial representation `ℂ` of `G_0 = {1}` is non-degenerate (`π^{(0)} = π ≠ 0`). -/
theorem isNondegenerate_trivial_zero : Rep.IsNondegenerate ψ (Rep.trivial ℂ (GL (Fin 0) F) ℂ) := by
  change Nontrivial ℂ
  infer_instance

/-- The zero representation of `G_0` is degenerate. -/
theorem not_isNondegenerate_punit_zero :
    ¬ Rep.IsNondegenerate ψ (Rep.trivial ℂ (GL (Fin 0) F) PUnit) := by
  change ¬ Nontrivial PUnit
  exact not_nontrivial PUnit

/-- The trivial representation `ℂ` of `P_1` is non-degenerate: `τ^{(1)} = Ψ⁻τ = ℂ ≠ 0`. -/
theorem isNondegenerateMirabolic_trivial_one :
    Rep.IsNondegenerateMirabolic ψ (p := 0) (Rep.trivial ℂ (mirabolic F (Fin.last 0)) ℂ) := by
  change Nontrivial (ℂ ⧸ Representation.degenerateSubspace
    ((Representation.trivial ℂ (mirabolic F (Fin.last 0)) ℂ).comp (mirabolicUnipotent F 0).subtype))
  have hb : Representation.degenerateSubspace
      ((Representation.trivial ℂ (mirabolic F (Fin.last 0)) ℂ).comp
        (mirabolicUnipotent F 0).subtype) = ⊥ := by
    refine le_bot_iff.1 (iSup_le fun K => Submodule.span_le.2 ?_)
    rintro _ ⟨k, -, v, rfl⟩
    exact (Submodule.mem_bot ℂ).2 (sub_self v)
  exact (Submodule.quotEquivOfEqBot _ hb).toEquiv.nontrivial

/-- For `F` finite (so that `V_2` is a compact open subgroup of itself) and `ψ ≠ 1`, the
trivial representation of `G_2` is degenerate: `Φ⁻` kills it, as
`V(V_2, θ) ∋ (ψ(a)⁻¹ - 1) · 1 ≠ 0`. -/
theorem not_isNondegenerate_trivial_two [Finite F] (hψ : ψ ≠ 1) :
    ¬ Rep.IsNondegenerate ψ (Rep.trivial ℂ (GL (Fin 2) F) ℂ) := by
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hψ
  show ¬ Nontrivial ((_ ⧸ _) ⧸ _)
  rw [not_nontrivial_iff_subsingleton]
  refine subsingleton_quotient_quotient _ _ (eq_top_iff.2 fun x _ => ?_)
  let g : GL (Fin 2) F := mkOfDetNeZero !![1, a; 0, 1] (by simp [det_fin_two])
  have hm : g ∈ mirabolic F (Fin.last 1) :=
    (mem_mirabolic F).2 (funext fun j => by fin_cases j <;> simp [g])
  have hU : mirabolicProjection F 1 ⟨g, hm⟩ = 1 := Units.ext (by
    ext i j; fin_cases i; fin_cases j; simp [mirabolicProjection, g])
  have hθ : (⟨g, hm⟩ : mirabolic F (Fin.last 1)) ∈ mirabolicThetaDomain F 0 := by
    rw [Subgroup.mem_comap, hU]; exact one_mem _
  let k : (mirabolicUnipotent F 1).subgroupOf (mirabolicThetaDomain F 0) :=
    ⟨⟨⟨g, hm⟩, hθ⟩, Subgroup.mem_subgroupOf.2 (MonoidHom.mem_ker.2 hU)⟩
  have hne : ((ψ a)⁻¹ - 1 : ℂ) ≠ 0 := by
    rw [sub_ne_zero, Ne, inv_eq_one]; exact ha
  rw [show x = (x / ((ψ a)⁻¹ - 1)) • ((ψ a)⁻¹ - 1 : ℂ) by
    rw [smul_eq_mul, div_mul_cancel₀ _ hne]]
  refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ⟨⊤, ?_, ?_⟩
    (Submodule.subset_span ⟨k, Subgroup.mem_top _, 1, ?_⟩))
  · exact (Set.toFinite _).isCompact
  · rw [Subgroup.coe_top]; exact isOpen_univ
  · change _ = ((mirabolicThetaExt F ψ 0)⁻¹ ⟨⟨g, hm⟩, hθ⟩ : ℂ) • (1 : ℂ) - 1
    simp [mirabolicThetaExt, g]

/-- For `F` finite and `ψ ≠ 1`, the trivial representation of `P_2` is degenerate:
`τ^{(2)} = Ψ⁻Φ⁻τ = 0`. -/
theorem not_isNondegenerateMirabolic_trivial_two [Finite F] (hψ : ψ ≠ 1) :
    ¬ Rep.IsNondegenerateMirabolic ψ (p := 1)
      (Rep.trivial ℂ (mirabolic F (Fin.last 1)) ℂ) := by
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hψ
  show ¬ Nontrivial ((_ ⧸ _) ⧸ _)
  rw [not_nontrivial_iff_subsingleton]
  refine subsingleton_quotient_quotient _ _ (eq_top_iff.2 fun x _ => ?_)
  let g : GL (Fin 2) F := mkOfDetNeZero !![1, a; 0, 1] (by simp [det_fin_two])
  have hm : g ∈ mirabolic F (Fin.last 1) :=
    (mem_mirabolic F).2 (funext fun j => by fin_cases j <;> simp [g])
  have hU : mirabolicProjection F 1 ⟨g, hm⟩ = 1 := Units.ext (by
    ext i j; fin_cases i; fin_cases j; simp [mirabolicProjection, g])
  have hθ : (⟨g, hm⟩ : mirabolic F (Fin.last 1)) ∈ mirabolicThetaDomain F 0 := by
    rw [Subgroup.mem_comap, hU]; exact one_mem _
  let k : (mirabolicUnipotent F 1).subgroupOf (mirabolicThetaDomain F 0) :=
    ⟨⟨⟨g, hm⟩, hθ⟩, Subgroup.mem_subgroupOf.2 (MonoidHom.mem_ker.2 hU)⟩
  have hne : ((ψ a)⁻¹ - 1 : ℂ) ≠ 0 := by
    rw [sub_ne_zero, Ne, inv_eq_one]; exact ha
  rw [show x = (x / ((ψ a)⁻¹ - 1)) • ((ψ a)⁻¹ - 1 : ℂ) by
    rw [smul_eq_mul, div_mul_cancel₀ _ hne]]
  refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ⟨⊤, ?_, ?_⟩
    (Submodule.subset_span ⟨k, Subgroup.mem_top _, 1, ?_⟩))
  · exact (Set.toFinite _).isCompact
  · rw [Subgroup.coe_top]; exact isOpen_univ
  · change _ = ((mirabolicThetaExt F ψ 0)⁻¹ ⟨⟨g, hm⟩, hθ⟩ : ℂ) • (1 : ℂ) - 1
    simp [mirabolicThetaExt, g]

end Nondegenerate

section Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `[W/W_∅] = W`, since `W_∅ = {1}`. -/
theorem minimalLeftCosetReps_empty : cs.minimalLeftCosetReps ∅ = Set.univ :=
  Set.eq_univ_of_forall fun w u hu => by
    simp_all [CoxeterSystem.parabolicSubgroup, Set.image_empty, Subgroup.closure_empty,
      Subgroup.mem_bot]

/-- `[W/W_Ω]` is the library's `minLeftCosetReps` (Kazhdan–Lusztig, parabolic). -/
theorem minimalLeftCosetReps_eq_minLeftCosetReps (Ω : Set B) :
    cs.minimalLeftCosetReps Ω = cs.minLeftCosetReps Ω :=
  rfl

/-- `1` is the minimal representative of its coset `W_Ω`. -/
theorem one_mem_minimalLeftCosetReps (Ω : Set B) : (1 : W) ∈ cs.minimalLeftCosetReps Ω :=
  fun u _ => by rw [CoxeterSystem.length_one]; exact Nat.zero_le _

/-- `s_i` is not minimal in `s_i W_{i} = W_{i}` (`ℓ(s_i · s_i) = 0 < 1`). -/
theorem simple_not_mem_minimalLeftCosetReps (i : B) :
    cs.simple i ∉ cs.minimalLeftCosetReps {i} := fun h => by
  have := h (cs.simple i) (Subgroup.subset_closure ⟨i, rfl, rfl⟩)
  rw [cs.simple_mul_simple_self, cs.length_one, cs.length_simple] at this
  omega

/-- `1` is the minimal representative of its coset `W_Θ`. -/
theorem one_mem_minimalRightCosetReps (Θ : Set B) : (1 : W) ∈ cs.minRightCosetReps Θ :=
  fun u _ => by rw [CoxeterSystem.length_one]; exact Nat.zero_le _

/-- `1` is the minimal representative of its double coset `W_Θ W_Ω`. -/
theorem one_mem_minimalDoubleCosetReps (Θ Ω : Set B) :
    (1 : W) ∈ cs.minimalDoubleCosetReps Θ Ω :=
  fun u _ v _ => by rw [CoxeterSystem.length_one]; exact Nat.zero_le _

/-- `s_i` is not minimal in `W_{i} s_i`. -/
theorem simple_not_mem_minimalRightCosetReps (i : B) :
    cs.simple i ∉ cs.minRightCosetReps {i} := fun h => by
  have := h (cs.simple i) (Subgroup.subset_closure ⟨i, rfl, rfl⟩)
  rw [cs.simple_mul_simple_self, cs.length_one, cs.length_simple] at this
  omega

/-- `s_i` is not minimal in `W_{i} s_i W_∅`. -/
theorem simple_not_mem_minimalDoubleCosetReps (i : B) :
    cs.simple i ∉ cs.minimalDoubleCosetReps {i} ∅ := fun h => by
  have := h (cs.simple i) (Subgroup.subset_closure ⟨i, rfl, rfl⟩) 1 (one_mem _)
  rw [mul_one, cs.simple_mul_simple_self, cs.length_one, cs.length_simple] at this
  omega

end Coxeter

section IndiscreteModel

/-- `ℚ` with the indiscrete topology: a topological field whose smooth representations are
trivial. -/
def IndQ : Type := ℚ

instance : Field IndQ := inferInstanceAs (Field ℚ)
instance : TopologicalSpace IndQ := ⊤
instance : IndiscreteTopology IndQ := ⟨rfl⟩
instance : IsTopologicalRing IndQ where
  continuous_add := continuous_of_indiscreteTopology
  continuous_mul := continuous_of_indiscreteTopology
  continuous_neg := continuous_of_indiscreteTopology

theorem indiscrete_induced {α β : Type*} [TopologicalSpace β] [IndiscreteTopology β] (f : α → β) :
    @IndiscreteTopology α (TopologicalSpace.induced f ‹_›) :=
  @IndiscreteTopology.mk _ (_) (by rw [IndiscreteTopology.eq_top β, induced_top])

instance (ι : Type*) : IndiscreteTopology (Matrix ι ι IndQ) :=
  inferInstanceAs (IndiscreteTopology (ι → ι → IndQ))

instance (ι : Type*) : IndiscreteTopology (Matrix ι ι IndQ)ᵐᵒᵖ :=
  indiscrete_induced _

instance (ι : Type*) [Fintype ι] [DecidableEq ι] : IndiscreteTopology (GL ι IndQ) :=
  indiscrete_induced _

instance {G : Type*} [Group G] [TopologicalSpace G] [IndiscreteTopology G] (H : Subgroup G) :
    IndiscreteTopology H :=
  indiscrete_induced _

example (p : ℕ) : LocallyCompactSpace (mirabolic IndQ (Fin.last p)) := inferInstance

/-- On a compact group the modular character is trivial. -/
theorem modularCharacter_eq_one {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] (g : G) : Measure.modularCharacter g = 1 := by
  borelize G
  change Measure.modularCharacterFun g = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor Measure.haar g]
  have h := Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure_of_measurableSet
    (Measure.map (· * g) (Measure.haar : Measure G)) Measure.haar MeasurableSet.univ
    (by rw [closure_univ]; exact isCompact_univ)
  rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ] at h
  have h0 : (Measure.haar : Measure G) Set.univ ≠ 0 := 
    isOpen_univ.measure_ne_zero _ Set.univ_nonempty
  have h1 : (Measure.haar : Measure G) Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.smul_def, smul_eq_mul] at h
  have := (ENNReal.mul_eq_right h0 h1).1 h.symm
  exact_mod_cast this

section General

variable {G : Type} [Group G] [TopologicalSpace G] [IndiscreteTopology G]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A smooth representation of a group with the indiscrete topology is trivial. -/
theorem smooth_apply (X : SmoothRep G) (g : G) (v : X.obj.V) : X.obj.ρ g v = v := by
  obtain ⟨K, hK, hv⟩ := X.property v
  rcases (IndiscreteTopology.isOpen_iff _).1 hK with h | h
  · have h1 : (1 : G) ∈ (K : Set G) := K.one_mem
    rw [h] at h1
    exact h1.elim
  · exact hv g (by rw [← SetLike.mem_coe, h]; exact Set.mem_univ g)

/-- For a trivial action, subrepresentations are subspaces. -/
def subrepOrderIsoOfTrivial (ρ : Representation ℂ G V) (hρ : ∀ g v, ρ g v = v) :
    Subrepresentation ρ ≃o Submodule ℂ V where
  toFun W := W.toSubmodule
  invFun W := ⟨W, fun g v hv => by rw [hρ]; exact hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

omit [TopologicalSpace G] [IndiscreteTopology G] in
/-- For a trivial action, the length over `ℂ[G]` is the length over `ℂ`. -/
theorem length_of_trivial (ρ : Representation ℂ G V) (hρ : ∀ g v, ρ g v = v) :
    ρ.length = Module.length ℂ V := by
  rw [Representation.length, Module.length_eq_height, Module.length_eq_height,
    ← Order.height_orderIso
      ((Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm.trans
        (subrepOrderIsoOfTrivial ρ hρ)) ⊤, OrderIso.map_top]

omit [TopologicalSpace G] [IndiscreteTopology G] in
/-- A trivial action on a simple `ℂ`-module is irreducible. -/
theorem isIrreducible_of_trivial (ρ : Representation ℂ G V) (hρ : ∀ g v, ρ g v = v)
    (h : IsSimpleModule ℂ V) : ρ.IsIrreducible :=
  have : IsSimpleOrder (Submodule ℂ V) := (isSimpleModule_iff ..).1 h
  (subrepOrderIsoOfTrivial ρ hρ).isSimpleOrder

theorem finrank_of_irr (Y : SmoothRep.Irr G) : Module.finrank ℂ Y.obj.obj.V = 1 := by
  have : IsSimpleOrder (Submodule ℂ Y.obj.obj.V) :=
    have := Y.property
    (subrepOrderIsoOfTrivial _ (smooth_apply Y.obj)).symm.isSimpleOrder
  exact (isSimpleModule_iff_finrank_eq_one).1 ((isSimpleModule_iff ..).2 this)

instance : Subsingleton (SmoothRep.IrrClasses G) := ⟨fun a b => by
  induction a using Quotient.inductionOn with | h Y₁ => ?_
  induction b using Quotient.inductionOn with | h Y₂ => ?_
  have h₁ := finrank_of_irr Y₁
  have h₂ := finrank_of_irr Y₂
  have := Module.finite_of_finrank_eq_succ h₁
  have := Module.finite_of_finrank_eq_succ h₂
  let e := LinearEquiv.ofFinrankEq _ _ (h₁.trans h₂.symm)
  let i : Y₁.obj.obj ≅ Y₂.obj.obj := Rep.mkIso (Representation.Equiv.mk e fun g =>
    LinearMap.ext fun v => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        smooth_apply Y₁.obj, smooth_apply Y₂.obj])
  exact Quotient.sound ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ i)⟩⟩

/-- The trivial representation `ℂ`, as an element of `Irr G`. -/
def trivialIrr : SmoothRep.Irr G :=
  ⟨⟨Rep.trivial ℂ G ℂ, fun _ => ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun _ _ => rfl⟩⟩,
    isIrreducible_of_trivial _ (fun _ _ => rfl) inferInstance⟩

instance : Nonempty (SmoothRep.IrrClasses G) := ⟨Quotient.mk _ trivialIrr⟩

theorem jordanHolder_sum (X : SmoothRep G) (h : X.obj.ρ.length ≠ ⊤) :
    ((X.jordanHolderMultiset h).map fun ω => Finsupp.single ω (1 : ℤ)).sum =
      (X.obj.ρ.length.toNat : ℤ) • Finsupp.single (Classical.arbitrary _) 1 := by
  let _ : Unique (SmoothRep.IrrClasses G) := uniqueOfSubsingleton (Classical.arbitrary _)
  rw [Multiset.map_congr rfl (g := fun _ => Finsupp.single (Classical.arbitrary _) (1 : ℤ))
      (fun ω _ => by rw [Subsingleton.elim ω (Classical.arbitrary _)]),
    Multiset.map_const', Multiset.sum_replicate, natCast_zsmul]
  congr 1
  have hfin : IsFiniteLength (MonoidAlgebra ℂ G) X.obj.ρ.asModule :=
    Module.length_ne_top_iff.1 h
  obtain ⟨h₁, h₂⟩ := (isFiniteLength_iff_exists_compositionSeries.1 hfin).choose_spec
  rw [Representation.length, ← Module.length_compositionSeries _ h₁ h₂, ENat.toNat_natCast,
    SmoothRep.jordanHolderMultiset, dif_pos hfin, Finsupp.card_toMultiset, Finsupp.sum_unique,
    Finsupp.ofSupportFinite_coe, id]
  set s := (isFiniteLength_iff_exists_compositionSeries.1 hfin).choose
  have hall : ∀ i : Fin s.length, ∃ Y : SmoothRep.Irr G,
      Quotient.mk (isIsomorphicSetoid (SmoothRep.Irr G)) Y = (default : SmoothRep.IrrClasses G) ∧
      Nonempty (Y.obj ≅ X.subquotient (.ofSubmodule' (s i.castSucc))
        (.ofSubmodule' (s i.succ))) := by
    intro i
    let e := (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := X.obj.ρ)).symm.trans
      (subrepOrderIsoOfTrivial _ (smooth_apply X))
    have hcov : e (s i.castSucc) ⋖ e (s i.succ) := (apply_covBy_apply_iff e).2 (s.step i)
    refine ⟨⟨X.subquotient _ _, isIrreducible_of_trivial _ (smooth_apply _)
      ((covBy_iff_quot_is_simple hcov.le).1 hcov)⟩,
      Subsingleton.elim (α := SmoothRep.IrrClasses G) _ _,
      ⟨Iso.refl _⟩⟩
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro _; rfl

end General

section GLn

open Representation

theorem sqrtModularCharacter_eq_one {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [CompactSpace H] (h : H) :
    Measure.sqrtModularCharacter H h = 1 :=
  Units.ext (by simp [Measure.sqrtModularCharacter, modularCharacter_eq_one])

theorem glnDegenerateSubspace_eq_bot {N V : Type*} [Group N] [TopologicalSpace N] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ N V) (hρ : ∀ n v, ρ n v = v) :
    degenerateSubspace ρ = ⊥ :=
  le_bot_iff.1 (iSup_le fun _ => Submodule.span_le.2 (by
    rintro _ ⟨k, -, v, rfl⟩
    exact (Submodule.mem_bot ℂ).2 (by rw [hρ]; exact sub_self v)))

theorem thetaExt_one (p : ℕ) : mirabolicThetaExt IndQ (1 : AddChar IndQ ℂ) p = 1 := by
  ext h
  simp [mirabolicThetaExt]

theorem phiMinus_triv (p : ℕ) (τ : Rep.{0} ℂ (mirabolic IndQ (Fin.last (p + 1))))
    (hτ : ∀ g v, τ.ρ g v = v) :
    (∀ g v, (Rep.of (mirabolicPhiMinus (1 : AddChar IndQ ℂ) p τ.ρ)).ρ g v = v) ∧
      Module.length ℂ (Rep.of (mirabolicPhiMinus (1 : AddChar IndQ ℂ) p τ.ρ)).V =
        Module.length ℂ τ.V := by
  have hbot := glnDegenerateSubspace_eq_bot ((twist (τ.ρ.comp (mirabolicThetaDomain IndQ p).subtype)
    (mirabolicThetaExt IndQ 1 p)⁻¹).comp ((mirabolicUnipotent IndQ (p + 1)).subgroupOf
      (mirabolicThetaDomain IndQ p)).subtype) (fun n v => by
    rw [MonoidHom.comp_apply, twist_apply, thetaExt_one]
    simp [hτ])
  refine ⟨fun g v => ?_, (Submodule.quotEquivOfEqBot _ hbot).length_eq⟩
  induction v using Submodule.Quotient.induction_on with | H v => ?_
  change ((_ : ℂˣ) : ℂ) • Submodule.Quotient.mk (R := ℂ) (((_ : ℂˣ) : ℂ) • τ.ρ _ v) = _
  rw [thetaExt_one, hτ]
  simp [sqrtModularCharacter_eq_one]

theorem psiMinus_triv (p : ℕ) (τ : Rep.{0} ℂ (mirabolic IndQ (Fin.last p)))
    (hτ : ∀ g v, τ.ρ g v = v) :
    (∀ g v, (Rep.of (mirabolicPsiMinus p τ.ρ)).ρ g v = v) ∧
      Module.length ℂ (Rep.of (mirabolicPsiMinus p τ.ρ)).V = Module.length ℂ τ.V := by
  have hbot := glnDegenerateSubspace_eq_bot ((τ.ρ).comp (mirabolicUnipotent IndQ p).subtype)
    (fun n v => hτ _ v)
  refine ⟨fun g v => ?_, (Submodule.quotEquivOfEqBot _ hbot).length_eq⟩
  induction v using Submodule.Quotient.induction_on with | H v => ?_
  change ((_ : ℂˣ) : ℂ) • Submodule.Quotient.mk (R := ℂ) (τ.ρ _ v) = _
  rw [hτ]
  simp [sqrtModularCharacter_eq_one]

theorem phiMinusIter_triv (m : ℕ) : ∀ (j : ℕ) (τ : Rep.{0} ℂ (mirabolic IndQ (Fin.last (m + j)))),
    (∀ g v, τ.ρ g v = v) →
      (∀ g v, (Rep.mirabolicPhiMinusIter (1 : AddChar IndQ ℂ) m j τ).ρ g v = v) ∧
        Module.length ℂ (Rep.mirabolicPhiMinusIter (1 : AddChar IndQ ℂ) m j τ).V =
          Module.length ℂ τ.V
  | 0, _, h => ⟨h, rfl⟩
  | j + 1, τ, h => by
    obtain ⟨h₁, h₂⟩ := phiMinus_triv (m + j) τ h
    obtain ⟨h₃, h₄⟩ := phiMinusIter_triv m j _ h₁
    exact ⟨h₃, h₄.trans h₂⟩

theorem derivativeGL_triv (m : ℕ) : ∀ (k : ℕ) (R : Rep.{0} ℂ (GL (Fin (m + k)) IndQ)),
    (∀ g v, R.ρ g v = v) →
      (∀ g v, (Rep.bernsteinZelevinskyDerivativeGL (1 : AddChar IndQ ℂ) m k R).ρ g v = v) ∧
        Module.length ℂ (Rep.bernsteinZelevinskyDerivativeGL (1 : AddChar IndQ ℂ) m k R).V =
          Module.length ℂ R.V
  | 0, _, h => ⟨h, rfl⟩
  | j + 1, R, h => by
    obtain ⟨h₁, h₂⟩ := phiMinusIter_triv m j (Rep.of (R.ρ.comp (mirabolic IndQ _).subtype))
      (fun g v => h _ v)
    obtain ⟨h₃, h₄⟩ := psiMinus_triv m _ h₁
    exact ⟨h₃, h₄.trans h₂⟩

theorem transport_triv {a b : ℕ} (e : a = b) (R : Rep.{0} ℂ (GL (Fin a) IndQ))
    (h : ∀ g v, R.ρ g v = v) :
    (∀ g v, (e ▸ R).ρ g v = v) ∧ Module.length ℂ (e ▸ R).V = Module.length ℂ R.V := by
  subst e
  exact ⟨h, rfl⟩

end GLn

section Product

open Representation

variable (n : Fin 2 → ℕ) [LocallyCompactSpace (blockUpperParabolic IndQ n)]
  (π : ∀ i, SmoothRep (GL (Fin (n i)) IndQ))

theorem product_const (f : (blockUpperParabolic IndQ n).smoothInductionSpace
    ((blockUpperParabolic IndQ n).normalizedInducingRep (blockLeviProjection IndQ n).ker
      ((externalPiTensor fun i => (π i).obj.ρ).comp
        (QuotientGroup.lift _ (blockLeviProjection IndQ n) le_rfl)))) (g) : f.1 g = f.1 1 := by
  obtain ⟨f, hf⟩ := f
  induction hf using Submodule.iSup_induction' with
  | mem K f hf =>
    have hg : g ∈ K.1 := by
      rcases (IndiscreteTopology.isOpen_iff _).1 K.2.2 with h | h
      · have h1 : (1 : GL (Fin (∑ i, n i)) IndQ) ∈ (K.1 : Set _) := K.1.one_mem
        rw [h] at h1
        exact h1.elim
      · rw [← SetLike.mem_coe, h]; exact Set.mem_univ g
    simpa only [one_mul] using hf.2 1 g hg
  | zero => rfl
  | add f₁ f₂ _ _ h₁ h₂ => exact congrArg₂ (· + ·) h₁ h₂

theorem product_const_mem (u : PiTensorProduct ℂ fun i => (π i).obj.V) :
    (fun _ => u) ∈ (blockUpperParabolic IndQ n).smoothInductionSpace
      ((blockUpperParabolic IndQ n).normalizedInducingRep (blockLeviProjection IndQ n).ker
        ((externalPiTensor fun i => (π i).obj.ρ).comp
          (QuotientGroup.lift _ (blockLeviProjection IndQ n) le_rfl))) := by
  refine Submodule.mem_iSup_of_mem ⟨⊤, ?_, ?_⟩ ⟨fun p g => ?_, fun _ _ _ => rfl⟩
  · rw [Subgroup.coe_top]; exact isCompact_univ
  · rw [Subgroup.coe_top]; exact isOpen_univ
  · have h1 : ∀ x, externalPiTensor (fun i => (π i).obj.ρ) x = 1 := fun x => by
      have : (MonoidHom.pi fun i => ((π i).obj.ρ).comp
          (Pi.evalMonoidHom (fun i => GL (Fin (n i)) IndQ) i)) x = 1 :=
        funext fun i => LinearMap.ext fun v => smooth_apply (π i) _ v
      rw [externalPiTensor, MonoidHom.comp_apply, this, map_one]
    simp [Subgroup.normalizedInducingRep, twist_apply, sqrtModularCharacter_eq_one, h1]

/-- The product space is the space of constant functions. -/
def productEquiv : (Rep.of (bernsteinZelevinskyProduct n fun i => (π i).obj.ρ)).V ≃ₗ[ℂ]
    PiTensorProduct ℂ fun i => (π i).obj.V where
  toFun f := f.1 1
  invFun u := ⟨fun _ => u, product_const_mem n π u⟩
  left_inv f := Subtype.ext (funext fun g => (product_const n π f g).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem product_length (h : ∀ i, (π i).obj.ρ.length ≠ ⊤) :
    (Module.length ℂ (Rep.of (bernsteinZelevinskyProduct n fun i => (π i).obj.ρ)).V).toNat =
      (π 0).obj.ρ.length.toNat * (π 1).obj.ρ.length.toNat := by
  have hfin : ∀ i, Module.Finite ℂ (π i).obj.V := fun i => by
    have := h i
    rw [length_of_trivial _ (smooth_apply (π i)), Module.length_ne_top_iff,
      isFiniteLength_iff_isNoetherian_isArtinian] at this
    have := this.1
    exact Module.IsNoetherian.finite ℂ _
  let b := Basis.piTensorProduct fun i => Module.finBasis ℂ (π i).obj.V
  have : Module.Finite ℂ (PiTensorProduct ℂ fun i => (π i).obj.V) := Module.Finite.of_basis b
  rw [(productEquiv n π).length_eq, length_of_trivial _ (smooth_apply (π 0)),
    length_of_trivial _ (smooth_apply (π 1)), Module.length_eq_finrank, Module.length_eq_finrank,
    Module.length_eq_finrank]
  simp only [ENat.toNat_natCast]
  rw [Module.finrank_eq_card_basis b, Fintype.card_pi, Fin.prod_univ_two, Fintype.card_fin,
    Fintype.card_fin]

end Product

section Ring

open BernsteinZelevinskyRing Representation

/-- The class `[1_{G_m}]` of the trivial representation of `G_m`, a basis of `R_m ≅ ℤ`. -/
def unitAt (m : ℕ) : BernsteinZelevinskyRing IndQ :=
  DirectSum.of _ m (Finsupp.single (Classical.arbitrary _) 1)

/-- The sum of the coefficients, `R_m → ℤ`. -/
def aug (m : ℕ) : (SmoothRep.IrrClasses (GL (Fin m) IndQ) →₀ ℤ) →+ ℤ :=
  Finsupp.applyAddHom (Classical.arbitrary _)

theorem classOf_eq {m : ℕ} (π : SmoothRep (GL (Fin m) IndQ)) (h : π.obj.ρ.length ≠ ⊤) :
    classOf π h = (π.obj.ρ.length.toNat : ℤ) • unitAt m := by
  rw [classOf, jordanHolder_sum, map_zsmul]
  rfl

/-- The trivial representation `ℂ²` of `G`, smooth. -/
def trivialTwo (G : Type) [Group G] [TopologicalSpace G] : SmoothRep G :=
  ⟨Rep.trivial ℂ G (Fin 2 → ℂ), fun _ =>
    ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun _ _ => rfl⟩⟩

theorem length_trivialIrr : (trivialIrr (G := GL (Fin 2) IndQ)).obj.obj.ρ.length = 1 := by
  rw [length_of_trivial _ (smooth_apply _)]
  change Module.length ℂ ℂ = 1
  rw [Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]

theorem length_trivialTwo : (trivialTwo (GL (Fin 2) IndQ)).obj.ρ.length = 2 := by
  rw [length_of_trivial _ (smooth_apply _)]
  change Module.length ℂ (Fin 2 → ℂ) = 2
  rw [Module.length_eq_finrank, Module.finrank_fin_fun]
  rfl

/-- `[ω] = ω ∈ R_2` for the irreducible `ω = 1` of `G_2`: one Jordan–Hölder factor, in
degree `2`, with multiplicity one. -/
theorem classOf_trivialIrr :
    classOf (trivialIrr (G := GL (Fin 2) IndQ)).obj
        (by rw [length_trivialIrr]; exact ENat.one_ne_top) =
      DirectSum.of (fun n => SmoothRep.IrrClasses (GL (Fin n) IndQ) →₀ ℤ) 2
        (Finsupp.single (Quotient.mk _ trivialIrr) 1) := by
  rw [classOf_eq, length_trivialIrr]
  simp only [ENat.toNat_one, Nat.cast_one, one_smul, unitAt]
  congr 2
  exact Subsingleton.elim _ _

/-- `[1 ⊕ 1] = 2 · [1] ∈ R_2`: the factor `1` of `ℂ²` is counted with multiplicity two. -/
theorem classOf_trivialTwo :
    classOf (trivialTwo (GL (Fin 2) IndQ))
        (by rw [length_trivialTwo]; exact ENat.natCast_ne_top 2) =
      DirectSum.of (fun n => SmoothRep.IrrClasses (GL (Fin n) IndQ) →₀ ℤ) 2
        (Finsupp.single (Quotient.mk _ trivialIrr) 2) := by
  rw [classOf_eq, length_trivialTwo, unitAt, ← map_zsmul, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  congr 2
  exact Subsingleton.elim _ _

/-- `x ↦ [1_{G_i}] · x`. -/
def shift (i : ℕ) : BernsteinZelevinskyRing IndQ →+ BernsteinZelevinskyRing IndQ :=
  DirectSum.toAddMonoid fun j => (zmultiplesHom _ (unitAt (i + j))).comp (aug j)

/-- The multiplication `[1_{G_i}] · [1_{G_j}] = [1_{G_{i+j}}]`. -/
def mulHom : BernsteinZelevinskyRing IndQ →+ BernsteinZelevinskyRing IndQ →+
    BernsteinZelevinskyRing IndQ :=
  DirectSum.toAddMonoid fun i => (zmultiplesHom _ (shift i)).comp (aug i)

/-- The operator `D[1_{G_i}] = Σ_{m ≤ i} [1_{G_m}]`. -/
def derivHom : BernsteinZelevinskyRing IndQ →+ BernsteinZelevinskyRing IndQ :=
  DirectSum.toAddMonoid fun i =>
    ∑ m ∈ Finset.range (i + 1), (zmultiplesHom _ (unitAt m)).comp (aug i)

theorem aug_single (m : ℕ) : aug m (Finsupp.single (Classical.arbitrary _) 1) = 1 := by
  simp [aug]

theorem mulHom_unitAt (i j : ℕ) : mulHom (unitAt i) (unitAt j) = unitAt (i + j) := by
  simp [mulHom, shift, unitAt, DirectSum.toAddMonoid_of, aug_single]

theorem derivHom_unitAt (i : ℕ) : derivHom (unitAt i) = ∑ m ∈ Finset.range (i + 1), unitAt m := by
  simp [derivHom, unitAt, DirectSum.toAddMonoid_of, aug_single]

/-- DEGENERATE witness: `BernsteinZelevinskyRing.Operations` for `ℚ` with the indiscrete topology
and `ψ = 1`. Every smooth representation of `GL(n, ℚ)` is then trivial, so `R_n = ℤ·[1_{G_n}]`,
`[π] = dim π · [1_{G_n}]`, `[1_{G_i}]·[1_{G_j}] = [1_{G_{i+j}}]` and
`D[1_{G_i}] = Σ_{m ≤ i} [1_{G_m}]`.
It shows the fields are jointly satisfiable; it is not the source's `F` (a non-archimedean local
field), where the laws are Bernstein–Zelevinsky's finite-length and exactness theorems. -/
def indiscreteOperations : Operations (1 : AddChar IndQ ℂ) where
  mul := mulHom
  derivative := derivHom
  mul_classOf := by
    intro n _ π h X hX ⟨e⟩
    rw [classOf_eq, classOf_eq, classOf_eq]
    simp only [map_zsmul, AddMonoidHom.smul_apply, mulHom_unitAt, smul_smul, Fin.sum_univ_two]
    congr 1
    rw [length_of_trivial _ (smooth_apply X), (equivOfIso e).toLinearEquiv.length_eq,
      product_length n π h]
    push_cast
    ring
  derivative_classOf := by
    intro n π h X hX hiso
    have hk : ∀ k, (X k).obj.ρ.length.toNat = π.obj.ρ.length.toNat := fun k => by
      obtain ⟨e⟩ := hiso k
      have ht := transport_triv (Nat.sub_add_cancel k.is_le).symm π.obj (smooth_apply π)
      rw [length_of_trivial _ (smooth_apply (X k)), (equivOfIso e).toLinearEquiv.length_eq,
        (derivativeGL_triv (n - k) k _ ht.1).2, ht.2, length_of_trivial _ (smooth_apply π)]
    simp_rw [classOf_eq, hk, map_zsmul, derivHom_unitAt, ← Finset.smul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => unitAt (n - k)) (n + 1),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1

/-- `[1_{G_i}] · [1_{G_j}] = [1_{G_{i+j}}]` for EVERY `O : Operations 1` of the indiscrete model:
the law `mul_classOf`, applied to `X = 1_{G_i} × 1_{G_j}` (one line, trivial action), fixes the
product of the basis classes. -/
theorem operations_mul_unitAt (O : Operations (1 : AddChar IndQ ℂ)) (i j : ℕ) :
    O.mul (unitAt i) (unitAt j) = unitAt (i + j) := by
  let π : ∀ k, SmoothRep (GL (Fin (![i, j] k)) IndQ) := fun _ => trivialIrr.obj
  have hlen : ∀ k, (π k).obj.ρ.length = 1 := fun k => by
    rw [length_of_trivial _ (smooth_apply _)]
    change Module.length ℂ ℂ = 1
    rw [Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]
  have hπ : ∀ k, (π k).obj.ρ.length ≠ ⊤ := fun k => by rw [hlen]; exact ENat.one_ne_top
  let X : SmoothRep (GL (Fin (∑ k, ![i, j] k)) IndQ) :=
    ⟨Rep.of (bernsteinZelevinskyProduct ![i, j] fun k => (π k).obj.ρ), fun f =>
      ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun g _ => Subtype.ext (funext fun x =>
        (product_const _ π f (x * g)).trans (product_const _ π f x).symm)⟩⟩
  have hXlen : X.obj.ρ.length.toNat = 1 := by
    have := product_length ![i, j] π hπ
    rw [hlen, hlen] at this
    rw [length_of_trivial _ (smooth_apply X)]
    simpa using this
  have hX : X.obj.ρ.length ≠ ⊤ := fun h => by simp [h] at hXlen
  have h := O.mul_classOf ![i, j] π hπ X hX ⟨Iso.refl _⟩
  rw [classOf_eq, classOf_eq, classOf_eq, hXlen, hlen 0, hlen 1] at h
  simpa [Fin.sum_univ_two] using h

end Ring

end IndiscreteModel

end BernsteinZelevinskySanity
