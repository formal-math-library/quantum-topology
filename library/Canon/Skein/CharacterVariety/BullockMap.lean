import Canon.Skein.Algebra.Stacking
import Canon.Skein.CharacterVariety.Representation
import Canon.Skein.Representation.ClassicalShadow
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric


noncomputable section

open Set Skein
open scoped Manifold ContDiff
open scoped MatrixGroups

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)

def FramedLink.coreLoop {M : Type*} [TopologicalSpace M] (L : FramedLink M) (k : L.ι) :
    C(Circle, M) :=
  (L.toFun k).comp ⟨fun θ => (θ, ½, ½), by fun_prop⟩

namespace Skein

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]

def freeLoopClass (γ : C(Circle, X)) : PathConnectedSpace.FundamentalGroup X :=
  FundamentalGroup.Concat.mk (((PathConnectedSpace.somePath _ (γ 1)).trans
    (Canon.Skein.loopPath γ)).trans (PathConnectedSpace.somePath _ (γ 1)).symm)

variable (π : Type*) [Group π] (G : Subgroup SL(2, ℂ))

def linkTraceFunction (L : FramedLink X) :
    HomConjQuotient (PathConnectedSpace.FundamentalGroup X) G → ℂ :=
  ∏ k, negTraceCharacter _ G (freeLoopClass (L.coreLoop k))

def traceFunctionAlgebra : Subalgebra ℂ (HomConjQuotient π G → ℂ) :=
  (Submodule.span ℂ (range (negTraceCharacter π G))).toSubalgebra
    (by
      have h : (-(1 / 2 : ℂ)) • negTraceCharacter π G 1 = 1 := funext fun x =>
        Quotient.inductionOn x fun ρ => by
          simp only [one_div, negTraceCharacter, Pi.smul_apply, map_one, OneMemClass.coe_one,
            Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin,
            Nat.cast_ofNat, Quotient.lift_mk, smul_eq_mul, mul_neg, neg_mul, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel₀, neg_neg, Pi.one_apply]
      exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    fun x y hx hy => by
      have hxy := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at hxy
      refine Submodule.span_le.2 ?_ hxy
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      have h : negTraceCharacter π G a * negTraceCharacter π G b =
          -negTraceCharacter π G (a * b) - negTraceCharacter π G (a⁻¹ * b) := funext fun x =>
        Quotient.inductionOn x fun ρ => by
          simp only [negTraceCharacter, Pi.mul_apply, Matrix.trace_fin_two, Fin.isValue,
            neg_add_rev, Quotient.lift_mk, Pi.sub_apply, Pi.neg_apply, map_mul, Subgroup.coe_mul,
            Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, neg_neg,
            map_inv, InvMemClass.coe_inv, Matrix.SpecialLinearGroup.coe_inv,
            Matrix.adjugate_fin_two, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
            Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val',
            Matrix.vecMul, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, neg_mul]
          ring
      change negTraceCharacter π G a * negTraceCharacter π G b ∈ _
      rw [h]
      exact sub_mem (neg_mem (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.subset_span ⟨_, rfl⟩)

end Skein

namespace Kauffman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]
  (o : ManifoldOrientation 𝓜 M)

def _root_.SimpleGraph.higherNeighbors {V : Type} (Γ : SimpleGraph V) (r v : V) : Set V :=
  {w | Γ.Adj v w ∧ Γ.dist r v < Γ.dist r w}

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {𝓝 : ModelWithCorners ℝ E' H'}
  (F : Type) [TopologicalSpace F] [ChartedSpace H' F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E' = 2)]
  (o' : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1))

end Kauffman
