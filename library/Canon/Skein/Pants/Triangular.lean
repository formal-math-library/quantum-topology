import Canon.Skein.Pants.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Ray


noncomputable section

open Set CurveDiagram
open scoped Manifold ContDiff

def ConeProjectivization (ι : Type*) : Type _ :=
  {r : Module.Ray ℝ (ι → ℝ) // ∃ (v : ι → ℝ) (hv : v ≠ 0), 0 ≤ v ∧ rayOfNeZero ℝ v hv = r}

def ConeProjectivization.mk {ι : Type*} (x : {x : ι → ℝ // 0 ≤ x ∧ x ≠ 0}) :
    ConeProjectivization ι :=
  ⟨rayOfNeZero ℝ x.1 x.2.2, x.1, x.2.2, x.2.1, rfl⟩

instance ConeProjectivization.instTopologicalSpace (ι : Type*) :
    TopologicalSpace (ConeProjectivization ι) :=
  TopologicalSpace.coinduced ConeProjectivization.mk inferInstance

def DehnThurston.cornerShift {ι κ : Type*} [DecidableEq ι] (leg : κ → Fin 3 → ι) (n : ι → ℕ)
    (i : ι) : ℤ :=
  (∑ᶠ p : κ × Fin 3, if leg p.1 p.2 = i then
    ((n (leg p.1 (p.2 + 1)) : ℤ) - n (leg p.1 (p.2 + 2))) else 0) / 2

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace ParametrizedPantsDecomposition

variable {B : Finset F} (P : ParametrizedPantsDecomposition 𝓝 F B)

def pantsDegree (C : ReducedMultiCurve 𝓝 F B) : ℕ := ∑ i, (P.coords C).1 i

def projPantsCoord (C : ReducedMultiCurve 𝓝 F B) (hC : (P.coords C).1 ≠ 0) :
    ConeProjectivization (Fin (P.d + P.s)) :=
  .mk ⟨fun i ↦ ((P.coords C).1 i : ℝ), fun i ↦ Nat.cast_nonneg _,
    fun h ↦ hC (funext fun i ↦ by simpa using congrFun h i)⟩

def IsStrictlyPosTriangular (x : Fin (P.d + P.s) → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ i j k, P.BoundShrunkenPants i j k → x i < x j + x k

def IsStrictlyPosTriangularClass (y : ConeProjectivization (Fin (P.d + P.s))) : Prop :=
  ∃ x, ConeProjectivization.mk x = y ∧ P.IsStrictlyPosTriangular x.1

def admissibleIndex : Set ((Fin (P.d + P.s) → ℕ) × (Fin (P.d + P.s) → ℤ)) :=
  {v | (∀ i j k, P.BoundShrunkenPants i j k → Even (v.1 i + v.1 j + v.1 k)) ∧
    ∀ i, v.1 i = 0 → 0 ≤ v.2 i}

def IsTriangular (n : Fin (P.d + P.s) → ℕ) : Prop :=
  ∀ i j k, P.BoundShrunkenPants i j k → Even (n i + n j + n k) ∧ n i ≤ n j + n k

def triangularIndex : Set ((Fin (P.d + P.s) → ℕ) × (Fin (P.d + P.s) → ℤ)) :=
  {v | v ∈ P.admissibleIndex ∧ P.IsTriangular v.1 ∧ ∀ i, v.1 i = 0 → v.2 i = 0}

def cornerShift (n : Fin (P.d + P.s) → ℕ) : Fin (P.d + P.s) → ℤ :=
  DehnThurston.cornerShift (fun c k ↦ (P.leg c (-k)).1) n

end ParametrizedPantsDecomposition
