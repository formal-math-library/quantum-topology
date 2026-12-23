import Canon.Skein.Cluster.FockGoncharov.ClusterComplex
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Grothendieck
import Mathlib.CategoryTheory.Groupoid
import Mathlib.GroupTheory.GroupAction.OfQuotient
import Mathlib.Order.Preorder.Chain

noncomputable section

open scoped Pointwise
open CategoryTheory

namespace ClusterEnsemble

inductive ComplexLabel
  | a
  | x
  | plain

def rankTwoFiniteType : ℕ → Set (Matrix (Fin 2) (Fin 2) ℚ)
  | 2 => {0}
  | 3 => {!![0, 1; -1, 0], -!![0, 1; -1, 0]}
  | 4 => {!![0, 1; -2, 0], -!![0, 1; -2, 0]}
  | 6 => {!![0, 1; -3, 0], -!![0, 1; -3, 0]}
  | _ => ∅

namespace Seed

variable {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)

def labelStabilizer : ComplexLabel → Subgroup (Equiv.Perm s.Vertex)
  | .a => s.coordinateStabilizerA
  | .x => s.coordinateStabilizerX
  | .plain => s.coordinateStabilizer

def IsFiniteTypeSimplex (l : ComplexLabel)
    (t : Finset (MulAction.orbitRel.Quotient (s.labelStabilizer l) s.Vertex)) : Prop :=
  t ∈ (s.quotientComplex (s.labelStabilizer l)).finiteTypeFaces

def IsFiniteType : Prop := s.clusterComplex.faces.Finite

abbrev SaturatedSet : Type :=
  MulAction.fixedPoints (s.coordinateStabilizer.subgroupOf s.exchangeStabilizer) (Set s.Vertex)

section Orbifold

variable [(s.coordinateStabilizer.subgroupOf s.exchangeStabilizer).Normal]

def orbitPerm :
    s.exchangeStabilizer →* Equiv.Perm (MulAction.orbitRel.Quotient s.coordinateStabilizer s.Vertex)
    where
  toFun γ := Quotient.congr (γ : Equiv.Perm s.Vertex) fun a b => by
    have key : ∀ (g : s.exchangeStabilizer) (a b : s.Vertex),
        MulAction.orbitRel s.coordinateStabilizer s.Vertex a b →
          MulAction.orbitRel s.coordinateStabilizer s.Vertex (g.1 a) (g.1 b) := by
      rintro g a b ⟨δ, rfl⟩
      have hle : s.coordinateStabilizer ≤ s.exchangeStabilizer := inf_le_left.trans inf_le_left
      have hδ : (⟨δ, hle δ.2⟩ : s.exchangeStabilizer) ∈
          s.coordinateStabilizer.subgroupOf s.exchangeStabilizer := δ.2
      refine ⟨⟨_, Subgroup.mem_subgroupOf.1 (Subgroup.Normal.conj_mem inferInstance _ hδ g)⟩, ?_⟩
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.smul_def, Equiv.Perm.smul_def,
        Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨key γ a b, fun h => ?_⟩
    simpa only [InvMemClass.coe_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using key γ⁻¹ _ _ h
  map_one' := Equiv.ext fun q => Quotient.inductionOn' q fun _ => rfl
  map_mul' _ _ := Equiv.ext fun q => Quotient.inductionOn' q fun _ => rfl

end Orbifold

end Seed

end ClusterEnsemble

namespace ClusterAlgebra.Feed

def rankTwo (p q : ℕ+) : Feed (Fin 2) where
  ε := !![0, (p : ℤ); -(q : ℤ), 0]
  d := ![(q : ℤ), (p : ℤ)]
  d_pos a := by
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.natCast_pos, PNat.pos]
  skew a b := by
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, neg_zero, mul_comm, mul_neg, neg_neg]

def rankTwoOfNat (p q : ℕ) (h : p = 0 ↔ q = 0) : Feed (Fin 2) where
  ε := !![0, (p : ℤ); -(q : ℤ), 0]
  d := ![max (q : ℤ) 1, max (p : ℤ) 1]
  d_pos a := by
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, lt_max_iff, zero_lt_one, or_true]
  skew a b := by
    rcases Nat.eq_zero_or_pos p with hp | hp
    · have hq : q = 0 := h.1 hp
      subst hp hq
      fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.cast_zero, zero_mul, neg_zero]
    · have hq : 0 < q := Nat.pos_of_ne_zero fun h0 => hp.ne' (h.2 h0)
      have hp' : max (p : ℤ) 1 = p := max_eq_left (by exact_mod_cast hp)
      have hq' : max (q : ℤ) 1 = q := max_eq_left (by exact_mod_cast hq)
      fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hp', hq'] <;> ring

def rankTwoMutation (p q : ℕ+) :
    (rankTwo p q).ClusterTransformation (((rankTwo p q).mutate 0).relabel (Equiv.swap 0 1)) :=
  (Quiver.Path.nil.cons (ClusterStep.mutate _ 0)).cons (ClusterStep.relabel _ _)

variable (R : Type*) [Ring R] [LinearOrder R]

def tropicalRankTwoMap (p q : ℕ+) : (Fin 2 → R) → Fin 2 → R :=
  (rankTwoMutation p q).tropicalXPullback

def rankTwoOfNatMutation (p q : ℕ) (h : p = 0 ↔ q = 0) :
    (rankTwoOfNat p q h).ClusterTransformation
      (((rankTwoOfNat p q h).mutate 0).relabel (Equiv.swap 0 1)) :=
  (Quiver.Path.nil.cons (ClusterStep.mutate _ 0)).cons (ClusterStep.relabel _ _)

def tropicalRankTwoOfNatMap (p q : ℕ) (h : p = 0 ↔ q = 0) : (Fin 2 → R) → Fin 2 → R :=
  (rankTwoOfNatMutation p q h).tropicalXPullback

def tropicalSector {n : ℕ} [NeZero n] (v : Fin n → Fin 2 → ℤ) (k : Fin n) : Set (Fin 2 → R) :=
  {x | ∃ a b : R, 0 ≤ a ∧ 0 ≤ b ∧ x = fun j => a * v k j + b * v (k + 1) j}

abbrev tropicalA2Map : (Fin 2 → R) → Fin 2 → R := tropicalRankTwoMap R 1 1

def a2Rays : Fin 5 → Fin 2 → ℤ := ![![0, 1], ![1, 0], ![1, -1], ![0, -1], ![-1, 0]]

abbrev tropicalMinusMap (c : ℕ+) : (Fin 2 → R) → Fin 2 → R := tropicalRankTwoMap R c 1

abbrev tropicalPlusMap (c : ℕ+) : (Fin 2 → R) → Fin 2 → R := tropicalRankTwoMap R 1 c

def b2Rays : (Fin 6 → Fin 2 → ℤ) × (Fin 6 → Fin 2 → ℤ) :=
  (![![0, 1], ![1, 0], ![2, -1], ![1, -1], ![0, -1], ![-1, 0]],
    ![![0, 1], ![1, 0], ![1, -1], ![1, -2], ![0, -1], ![-1, 0]])

def g2Rays : (Fin 8 → Fin 2 → ℤ) × (Fin 8 → Fin 2 → ℤ) :=
  (![![0, 1], ![1, 0], ![3, -1], ![2, -1], ![3, -2], ![1, -1], ![0, -1], ![-1, 0]],
    ![![0, 1], ![1, 0], ![1, -1], ![2, -3], ![1, -2], ![1, -3], ![0, -1], ![-1, 0]])

end ClusterAlgebra.Feed
