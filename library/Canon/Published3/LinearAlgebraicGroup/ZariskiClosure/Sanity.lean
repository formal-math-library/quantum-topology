/-
Tests for Zariski closures of groups of matrices.
-/
import Canon.Lemmas.AlgebraicSet.MatrixGroup
import Canon.Lemmas.LinearAlgebraicGroup.Connected
import Canon.LinearAlgebraicGroup.Basic.Sanity
import Canon.LinearAlgebraicGroup.LieAlgebra.Sanity
import Canon.Published3.LinearAlgebraicGroup.ZariskiClosure

/-!
# Tests for `Published3.LinearAlgebraicGroup.zariskiClosure`

The elements of the Zariski closure form the closure of the group in the Zariski topology, so the
closure is itself closed, and it is the group exactly when the group is closed.  The powers of the
matrix `!![1, 1; 0, 1]` have as closure the group of all `!![1, a; 0, 1]`, which is not normal.  The
powers of `2` have as closure the group of all complex numbers other than `0`.
-/

namespace Published3.LinearAlgebraicGroup.ZariskiClosureTest

open _root_.LinearAlgebraicGroup AlgebraicSet
open scoped Topology

section Field

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K] [Infinite K]

/-- **The closure as a set.**  The elements of the Zariski closure of a group are the points of its
closure in the Zariski topology: the closure of a subgroup is a subgroup. -/
theorem coe_zariskiClosure (G : Subgroup (GL n K)) :
    (zariskiClosure G : Set (GL n K)) = @closure _ (zariskiTopology n K) G := by
  let := zariskiTopology n K
  have hl : ∀ a : GL n K, Continuous fun g : GL n K => a * g := fun a =>
    AlgebraicSet.continuous_zariskiTopology_of_comp_mem _ _ _ fun f hf =>
      BasicSanity.comp_mul_left_mem_regularFunctions n K a f hf
  have hr : ∀ a : GL n K, Continuous fun g : GL n K => g * a := fun a =>
    AlgebraicSet.continuous_zariskiTopology_of_comp_mem _ _ _ fun f hf =>
      BasicSanity.comp_mul_right_mem_regularFunctions n K a f hf
  have hi : Continuous fun g : GL n K => g⁻¹ :=
    AlgebraicSet.continuous_zariskiTopology_of_comp_mem _ _ _ fun f hf =>
      BasicSanity.comp_inv_mem_regularFunctions n K f hf
  have h1 : ∀ a ∈ G, ∀ b ∈ closure (G : Set (GL n K)), a * b ∈ closure (G : Set (GL n K)) :=
    fun a ha b hb => map_mem_closure (hl a) hb fun c hc => G.mul_mem ha hc
  have h2 : ∀ a ∈ closure (G : Set (GL n K)), ∀ b ∈ closure (G : Set (GL n K)),
      a * b ∈ closure (G : Set (GL n K)) := fun a ha b hb => by
    have h := map_mem_closure (hr b) ha fun c hc => h1 c hc b hb
    rwa [isClosed_closure.closure_eq] at h
  let H : Subgroup (GL n K) :=
    { carrier := closure G
      mul_mem' := fun {a b} ha hb => h2 a ha b hb
      one_mem' := subset_closure G.one_mem
      inv_mem' := fun {a} ha => map_mem_closure hi ha fun c hc => G.inv_mem hc }
  refine Set.Subset.antisymm ?_ ?_
  · exact (sInf_le ⟨isClosed_closure, subset_closure⟩ : zariskiClosure G ≤ H)
  · intro g hg
    exact Subgroup.mem_sInf.2 fun H' hH' => closure_minimal hH'.2 hH'.1 hg

/-- The Zariski closure is an algebraic group: it is Zariski closed. -/
theorem isClosed_zariskiClosure (G : Subgroup (GL n K)) :
    IsClosed[zariskiTopology n K] (zariskiClosure G : Set (GL n K)) := by
  rw [coe_zariskiClosure]
  exact @isClosed_closure _ (zariskiTopology n K) _

/-- A group is its own Zariski closure exactly when it is Zariski closed. -/
theorem zariskiClosure_eq_self_iff (G : Subgroup (GL n K)) :
    zariskiClosure G = G ↔ IsClosed[zariskiTopology n K] (G : Set (GL n K)) := by
  refine ⟨fun h => h ▸ isClosed_zariskiClosure G, fun h => ?_⟩
  exact le_antisymm (sInf_le ⟨h, le_rfl⟩) (le_sInf fun _ hH => hH.2)

end Field

/-- A regular function that vanishes on the powers of `!![1, 1; 0, 1]` vanishes at `!![1, a; 0, 1]`
for every complex number `a`, as it is a polynomial in `a`. -/
theorem eq_zero_of_forall_zpowers {f : GL (Fin 2) ℂ → ℂ} (hf : f ∈ regularFunctions (Fin 2) ℂ)
    (h : ∀ g ∈ Subgroup.zpowers (upperUnipotent 1), f g = 0) (a : ℂ) :
    f (upperUnipotent a) = 0 := by
  obtain ⟨p, hp⟩ := exists_polynomial_of_mem_regularFunctions f hf
  have hU : ∀ b : ℂ, unipotentElement b = upperUnipotent b := fun b => Units.ext rfl
  have hm : ∀ m : ℕ, upperUnipotent 1 ^ m = upperUnipotent m := fun m => by
    induction m with
    | zero => simp [upperUnipotent_zero]
    | succ m ih => rw [pow_succ, ih, upperUnipotent_mul, Nat.cast_succ]
  have h0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_)
    rintro _ ⟨m, rfl⟩
    change p.eval (m : ℂ) = 0
    rw [← hp, hU, ← hm]
    exact h _ ⟨m, zpow_natCast _ m⟩
  rw [← hU, hp, h0, Polynomial.eval_zero]

/-- **Example.**  The powers of the matrix `!![1, 1; 0, 1]` have as Zariski closure the group of the
matrices `!![1, a; 0, 1]` for all complex numbers `a`. -/
theorem zariskiClosure_zpowers_upperUnipotent :
    zariskiClosure (Subgroup.zpowers (upperUnipotent 1)) = upperUnipotentSubgroup := by
  refine le_antisymm (sInf_le ⟨?_, ?_⟩) (le_sInf ?_)
  · exact isClosed_zariskiTopology_setOf_upperUnipotent _ fun i j =>
      entry_mem_regularFunctions ℂ i j
  · exact Subgroup.zpowers_le.2 ((mem_setOf_upperUnipotent_iff _).2 ⟨1, rfl⟩)
  · rintro H ⟨hH, hG⟩ g hg
    obtain ⟨a, rfl⟩ := (mem_setOf_upperUnipotent_iff g).1 hg
    obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff _ _).1 hH
    change upperUnipotent a ∈ (H : Set (GL (Fin 2) ℂ))
    rw [hS]
    exact fun f hf => eq_zero_of_forall_zpowers f.2 (fun g hg => hS.subset (hG hg) f hf) a

/-- **Example.**  An infinite group of complex numbers other than `0`, such as the group of the
powers of `2`, has all these numbers as its Zariski closure. -/
theorem zariskiClosure_eq_top_of_infinite {G : Subgroup (GL (Fin 1) ℂ)}
    (hG : (G : Set (GL (Fin 1) ℂ)).Infinite) : zariskiClosure G = ⊤ := by
  refine le_antisymm le_top (le_sInf fun H hH => ?_)
  by_contra hne
  exact not_isClosed_zariski_of_infinite_one (hG.mono hH.2)
    (fun h => hne (SetLike.coe_injective (h.trans Subgroup.coe_top.symm)).ge) hH.1

end Published3.LinearAlgebraicGroup.ZariskiClosureTest
