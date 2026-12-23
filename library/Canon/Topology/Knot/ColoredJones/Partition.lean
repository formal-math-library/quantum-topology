import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule
import Canon.Topology.Knot.ColoredJones.Habiro
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Matrix.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Span


noncomputable section

open scoped PowerSeries Manifold
open Polynomial QuantumSl2

universe u

namespace QuantumSl2

def habiroPDoublePrime {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n : ℕ) : 𝕜[X] :=
  C (balancedFallingProd v ((2 * n + 1 : ℕ) : ℤ) (2 * n))⁻¹ * habiroP v n

end QuantumSl2















namespace BottomTangle

def endpoint (n k : ℕ) : ℝ × ℝ × ℝ := (((k : ℝ) + 1) / (2 * n + 1), 1 / 2, 0)

structure Embedded (n : ℕ) where
  arc : Fin n → unitInterval → ℝ × ℝ × ℝ
  continuous_arc (i : Fin n) : Continuous (arc i)
  injective : Function.Injective fun p : Fin n × unitInterval => arc p.1 p.2
  mem_interior (i : Fin n) (t : unitInterval) :
    0 < t → t < 1 → arc i t ∈ interior (Set.Icc (0 : ℝ × ℝ × ℝ) 1)
  arc_zero (i : Fin n) : arc i 0 = endpoint n (2 * (i : ℕ) + 1)
  arc_one (i : Fin n) : arc i 1 = endpoint n (2 * (i : ℕ))

def Embedded.IsBoundary {n : ℕ} (T : Embedded n) : Prop :=
  ∃ F : Fin n → Set (ℝ × ℝ × ℝ), Pairwise (Function.onFun Disjoint F) ∧ ∀ i, F i ⊆ Set.Icc 0 1 ∧
    IsCompact (F i) ∧ IsConnected (F i) ∧ ∃ _ : ChartedSpace (EuclideanHalfSpace 2) (F i),
      Subtype.val '' (𝓡∂ 2).boundary (F i) =
        Set.range (T.arc i) ∪ segment ℝ (endpoint n (2 * (i : ℕ))) (endpoint n (2 * (i : ℕ) + 1)) ∧
      ∃ c : F i × Set.Icc (-1 : ℝ) 1 → ℝ × ℝ × ℝ,
        Topology.IsEmbedding c ∧ ∀ x, c (x, ⟨0, by norm_num, by norm_num⟩) = x

end BottomTangle

namespace YoungDiagram

def complete (μ : YoungDiagram) (n : ℕ) (h : μ.cells.card + μ.rowLen 0 ≤ n) : YoungDiagram :=
  ofRowLens ((n - μ.cells.card) :: μ.rowLens) <| List.Pairwise.sortedGE <|
    List.pairwise_cons.2 ⟨fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact (μ.rowLen_anti 0 i i.zero_le).trans (by omega), μ.rowLens_sorted.pairwise⟩

def youngSymmetrizer (μ : YoungDiagram) : MonoidAlgebra ℚ (Equiv.Perm μ.cells) :=
  (∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm μ.cells => ∀ c, (σ c).1.1 = c.1.1,
      MonoidAlgebra.of ℚ _ σ) *
    ∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm μ.cells => ∀ c, (σ c).1.2 = c.1.2,
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • MonoidAlgebra.of ℚ _ σ

def spechtModule (μ : YoungDiagram) : Ideal (MonoidAlgebra ℚ (Equiv.Perm μ.cells)) :=
  Ideal.span {μ.youngSymmetrizer}

def dimensionPolynomial (μ : YoungDiagram) : ℚ[X] :=
  open Classical in
  if h : ∃ p : ℚ[X], ∀ᶠ n : ℕ in Filter.atTop, ∀ hn : μ.cells.card + μ.rowLen 0 ≤ n,
      p.eval (n : ℚ) = Module.finrank ℚ (μ.complete n hn).spechtModule then h.choose else 0

def rectangle (l m : ℕ) : YoungDiagram where
  cells := Finset.range m ×ˢ Finset.range l
  isLowerSet _ _ h hc := by
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hc ⊢
    exact ⟨lt_of_le_of_lt h.1 hc.1, lt_of_le_of_lt h.2 hc.2⟩

end YoungDiagram

namespace LieAlgebra.SpecialUnitary

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : Type*) [Fintype n] [DecidableEq n]

def su : LieSubalgebra ℝ (Matrix n n ℂ) where
  carrier := {A | star A = -A ∧ A.trace = 0}
  add_mem' ha hb := ⟨by rw [star_add, ha.1, hb.1, neg_add], by rw [Matrix.trace_add, ha.2, hb.2,
    add_zero]⟩
  zero_mem' := ⟨by simp only [star_zero, neg_zero], by simp only [Matrix.trace_zero]⟩
  smul_mem' c _ ha := ⟨by rw [star_smul, star_trivial, ha.1, smul_neg], by
    rw [Matrix.trace_smul, ha.2, smul_zero]⟩
  lie_mem' {a b} ha hb := ⟨by
      rw [Ring.lie_def, star_sub, star_mul, star_mul, ha.1, hb.1]; noncomm_ring,
    by rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩

def basicInnerProduct : LinearMap.BilinForm ℝ (su n) :=
  LinearMap.mk₂ ℝ (fun A B => -(((A : Matrix n n ℂ) * B).trace.re / (8 * Real.pi ^ 2)))
    (fun A A' B => by
      change -((((A : Matrix n n ℂ) + A') * B).trace.re / _) = _
      rw [add_mul, Matrix.trace_add, Complex.add_re]; ring)
    (fun c A B => by
      change -(((c • (A : Matrix n n ℂ)) * B).trace.re / _) = _
      rw [smul_mul_assoc, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul]
      ring)
    (fun A B B' => by
      change -(((A : Matrix n n ℂ) * ((B : Matrix n n ℂ) + B')).trace.re / _) = _
      rw [mul_add, Matrix.trace_add, Complex.add_re]; ring)
    (fun c A B => by
      change -(((A : Matrix n n ℂ) * (c • (B : Matrix n n ℂ))).trace.re / _) = _
      rw [mul_smul_comm, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul]
      ring)

end LieAlgebra.SpecialUnitary

namespace LieGroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]

structure AdjointAction where
  toHom : G →* MulAut (Multiplicative (GroupLieAlgebra I G))
  apply_ofAdd (g : G) (A : GroupLieAlgebra I G) : toHom g (Multiplicative.ofAdd A) =
    Multiplicative.ofAdd (show GroupLieAlgebra I G from mfderiv I I (fun x => g * x * g⁻¹) 1 A)

variable {I G} in
abbrev IG (Ad : AdjointAction I G) :=
  Multiplicative (GroupLieAlgebra I G) ⋊[Ad.toHom] G

end LieGroup

@[instance_reducible]
def InnerProductSpace.Core.rescale {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (cd : InnerProductSpace.Core 𝕜 F) (c : ℝ) (hc : 0 < c) : InnerProductSpace.Core 𝕜 F where
  inner x y := (c : 𝕜) * cd.inner x y
  conj_inner_symm x y := by simp only [map_mul, RCLike.conj_ofReal, cd.conj_inner_symm]
  re_inner_nonneg x := by rw [RCLike.re_ofReal_mul]; exact mul_nonneg hc.le (cd.re_inner_nonneg x)
  add_left x y z := by rw [cd.add_left, mul_add]
  smul_left x y r := by rw [cd.smul_left]; ring
  definite x h := cd.definite x ((mul_eq_zero.1 h).resolve_left (by exact_mod_cast hc.ne'))

end
