import Canon.Skein.Hecke.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort

open Finset

structure NormalizedTrace (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    extends A →ₗ[k] k where
  map_mul_comm' : ∀ a b, toFun (a * b) = toFun (b * a)
  map_one' : toFun 1 = 1

section GNS

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

def gnsIdeal (T : A →ₗ[k] k) : Submodule A A where
  carrier := {a | ∀ c, T (c * a) = 0}
  add_mem' {a b} ha hb c := by rw [mul_add, map_add, ha c, hb c, add_zero]
  zero_mem' c := by rw [mul_zero, map_zero]
  smul_mem' b a ha c := by rw [smul_eq_mul, ← mul_assoc]; exact ha (c * b)

def gnsForm (T : A →ₗ[k] k) (s : A ≃+* Aᵐᵒᵖ) (a b : A) : k := T ((s b).unop * a)

end GNS

namespace HeckeAlgebra

variable {k : Type*} [Field k] (x : kˣ) (N : ℕ)

def readingCell (μ : YoungDiagram) (a : Fin μ.cells.card) : ℕ × ℕ :=
  ofLex ((μ.cells.map toLex.toEmbedding).orderIsoOfFin (card_map _) a : Lex (ℕ × ℕ))

def columnReading (μ : YoungDiagram) : Equiv.Perm (Fin μ.cells.card) :=
  Tuple.sort fun a => toLex (readingCell μ a).swap

noncomputable def youngRowSymmetrizer (μ : YoungDiagram) : SlNParam x N μ.cells.card :=
  ((x ^ (-((N * ∑ i ∈ range (μ.colLen 0), (μ.rowLen i).choose 2 : ℕ) : ℤ)) : kˣ) : k) •
    ∑ π ∈ univ.filter fun π => ∀ a, (readingCell μ (π a)).1 = (readingCell μ a).1,
      ((x : k) ^ ((N + 1) * permLength π)) • permBraid x N _ π

noncomputable def youngColumnAntisymmetrizer (μ : YoungDiagram) : SlNParam x N μ.cells.card :=
  permBraid x N _ (columnReading μ) *
    (((x : k) ^ (N * ∑ j ∈ range (μ.rowLen 0), (μ.colLen j).choose 2)) •
      ∑ π ∈ univ.filter fun π => ∀ c, (readingCell μ (columnReading μ (π c))).2 =
          (readingCell μ (columnReading μ c)).2,
        (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ permLength π • permBraid x N _ π) *
    Ring.inverse (permBraid x N _ (columnReading μ))

def hookNumber (μ : YoungDiagram) : k :=
  ∏ c ∈ μ.cells, quantumInt x N (μ.rowLen c.1 - c.2 + μ.colLen c.2 - c.1 - 1)

noncomputable def youngQuasiIdempotent (μ : YoungDiagram) : SlNParam x N μ.cells.card :=
  youngRowSymmetrizer x N μ * youngColumnAntisymmetrizer x N μ

/-- The Young idempotent `y_μ = [hl(μ)]⁻¹ F_μ G_μ` of a Young diagram `μ`, in the Hecke algebra
on `|μ|` strands: `F_μ` is the product of the quantum symmetrisers of the rows and `G_μ` that of
the quantum antisymmetrisers of the columns, each times its quantum factorial, and `[hl(μ)]` is
the product of the quantum hook lengths of the cells.

Convention: `H_λ` is read as the Hecke algebra on `|λ|` strands, the cells in row reading order, the columns gathered by the positive permutation braid of the column reading (a unit, the same for every reduced word); where `[hl(λ)] = 0`, outside the source's domain, the value is `0`. -/
noncomputable def youngIdempotent (μ : YoungDiagram) : SlNParam x N μ.cells.card :=
  (hookNumber x N μ)⁻¹ • youngQuasiIdempotent x N μ

end HeckeAlgebra

namespace YoungDiagram

def admissible (N K : ℕ) : Set YoungDiagram := {μ | μ.rowLen 0 ≤ K ∧ μ.colLen 0 < N}

def wenzlAdmissible (N K : ℕ) : Set YoungDiagram :=
  {μ | μ.colLen 0 ≤ N ∧ μ.rowLen 0 ≤ μ.rowLen (N - 1) + K}

def WenzlTableau (N K : ℕ) (μ : YoungDiagram) (n : ℕ) : Type :=
  {d : Fin (n + 1) → YoungDiagram // d 0 = ⊥ ∧ d (Fin.last n) = μ ∧
    (∀ j : Fin n, d j.castSucc ≤ d j.succ ∧
      (d j.succ).cells.card = (d j.castSucc).cells.card + 1) ∧
    ∀ j, d j ∈ wenzlAdmissible N K}

variable {N K : ℕ} {μ ν : YoungDiagram} {n : ℕ}

def WenzlTableau.content (t : WenzlTableau N K μ n) (j : Fin n) : ℤ :=
  ∑ c ∈ (t.1 j.succ).cells \ (t.1 j.castSucc).cells, ((c.2 : ℤ) - c.1)

def WenzlTableau.extend (t : WenzlTableau N K μ n)
    (h : μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 ∧ ν ∈ wenzlAdmissible N K) :
    WenzlTableau N K ν (n + 1) :=
  ⟨Fin.snoc t.1 ν, by
    refine ⟨(Fin.snoc_castSucc (i := 0) ..).trans t.2.1, Fin.snoc_last .., fun j => ?_,
      fun j => ?_⟩
    · induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, t.2.2.1]; exact ⟨h.1, h.2.1⟩
      | cast j => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact t.2.2.2.1 j
    · induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact h.2.2
      | cast j => rw [Fin.snoc_castSucc]; exact t.2.2.2.2 j⟩

end YoungDiagram

namespace HeckeAlgebra

open YoungDiagram

variable (N K : ℕ)

abbrev wenzlSpace (μ : YoungDiagram) (n : ℕ) : Type := WenzlTableau N K μ n →₀ ℂ

noncomputable def wenzlBasis (μ : YoungDiagram) (n : ℕ) :
    Module.Basis (WenzlTableau N K μ n) ℂ (wenzlSpace N K μ n) :=
  Finsupp.basisSingleOne

noncomputable def wenzlInner (μ : YoungDiagram) (n : ℕ) :
    wenzlSpace N K μ n →ₗ⋆[ℂ] wenzlSpace N K μ n →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w => v.sum fun t a => star a * w t)
    (fun _ _ _ => Finsupp.sum_add_index' (by simp only [star_zero, zero_mul, implies_true])
      fun _ _ _ => by rw [star_add, add_mul])
    (fun c v w => by
      rw [Finsupp.sum_smul_index' (by simp only [star_zero, zero_mul, implies_true]), smul_eq_mul,
        Finsupp.mul_sum]
      exact Finsupp.sum_congr fun _ _ => by
        rw [smul_eq_mul, star_mul', starRingEnd_apply, mul_assoc])
    (fun _ _ _ => by simp only [Finsupp.add_apply, mul_add, Finsupp.sum_add])
    (fun c v w => by
      simp only [Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.mul_sum]
      exact Finsupp.sum_congr fun _ _ => mul_left_comm _ _ _)

open Classical in
noncomputable def wenzlGenerator (μ : YoungDiagram) (n : ℕ) (i : Fin (n - 1)) :
    Module.End ℂ (wenzlSpace N K μ n) :=
  Finsupp.linearCombination ℂ fun t =>
    let x : ℂˣ := andersenUenoParameter N K
    let qi : ℤ → ℂ := fun m =>
      (((x ^ ((N : ℤ) * m) : ℂˣ) : ℂ) - ((x ^ (-((N : ℤ) * m)) : ℂˣ) : ℂ)) /
        (((x ^ N : ℂˣ) : ℂ) - ((x ^ (-(N : ℤ)) : ℂˣ) : ℂ))
    let d := t.content ⟨i + 1, by omega⟩ - t.content ⟨i, by omega⟩
    (qi (d - 1) / (qi 2 * qi d)) • Finsupp.single t 1 +
      if h : ∃ s, s ≠ t ∧ ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → s.1 j = t.1 j then
        ((qi (d - 1) * qi (d + 1)) ^ (1 / 2 : ℂ) / (qi 2 * qi |d|)) • Finsupp.single h.choose 1
      else 0

open Classical in
noncomputable def wenzlBranching (μ ν : YoungDiagram) (n : ℕ) :
    wenzlSpace N K μ n →ₗ[ℂ] wenzlSpace N K ν (n + 1) :=
  if h : μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 ∧ ν ∈ wenzlAdmissible N K then
    Finsupp.lmapDomain ℂ ℂ (WenzlTableau.extend · h) else 0

open Classical in
noncomputable def wenzlBranchingAdjoint (μ ν : YoungDiagram) (n : ℕ) :
    wenzlSpace N K ν (n + 1) →ₗ[ℂ] wenzlSpace N K μ n :=
  if h : μ ≤ ν ∧ ν.cells.card = μ.cells.card + 1 ∧ ν ∈ wenzlAdmissible N K then
    Finsupp.lcomapDomain (WenzlTableau.extend · h) fun a b hab =>
      Subtype.ext (by
        simpa only [WenzlTableau.extend, Function.comp_apply, Fin.init_snoc] using
          congrArg (Fin.init ∘ Subtype.val) hab)
  else 0

noncomputable def pathProjection {μ : YoungDiagram} {n : ℕ} (t : WenzlTableau N K μ n) :
    Module.End ℂ (wenzlSpace N K μ n) :=
  Finsupp.lsingle t ∘ₗ Finsupp.lapply t

noncomputable def wenzlBranchingEnd (n : ℕ) (A : ∀ μ, Module.End ℂ (wenzlSpace N K μ n))
    (ν : YoungDiagram) : Module.End ℂ (wenzlSpace N K ν (n + 1)) :=
  ∑ᶠ μ, wenzlBranching N K μ ν n ∘ₗ A μ ∘ₗ wenzlBranchingAdjoint N K μ ν n

end HeckeAlgebra
