import Canon.CombinatorialMap.Homology
import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Lemmas.ToricCode.CodeSpace
import Canon.Lemmas.ToricCode.Torus

/-!
# The square torus as a lattice of chains

The boundary maps and the spaces of boundaries of the combinatorial map of the square lattice on
the torus, written in the coordinates of `Canon.Lemmas.ToricCode.Torus`.
-/

open Finset EdgeTrail TorusChain CombinatorialMapB

namespace ToricCode

variable {L : ℕ}

/-- The edges in the two coordinate systems. -/
def nestEquiv (L : ℕ) : (ZMod L × ZMod L × Fin 2 → ZMod 2) ≃ (Edge L → ZMod 2) where
  toFun z e := z (e.1.1, e.1.2, e.2)
  invFun z e := z ((e.1, e.2.1), e.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A chain in the coordinates of the lattice of chains, on an edge. -/
theorem nestEquiv_apply (z : ZMod L × ZMod L × Fin 2 → ZMod 2) (e : Edge L) :
    nestEquiv L z e = z (e.1.1, e.1.2, e.2) :=
  rfl

/-- Changing coordinates is additive. -/
theorem nestEquiv_add (y z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    nestEquiv L (y + z) = nestEquiv L y + nestEquiv L z :=
  rfl

variable [NeZero L]

omit [NeZero L] in
/-- Changing coordinates commutes with sums. -/
theorem nestEquiv_sum {α : Type*} (s : Finset α) (z : α → ZMod L × ZMod L × Fin 2 → ZMod 2) :
    nestEquiv L (∑ a ∈ s, z a) = ∑ a ∈ s, nestEquiv L (z a) := by
  funext e
  simp [nestEquiv_apply, Finset.sum_apply]

/-- The boundary of the square torus is the boundary of the lattice of chains. -/
theorem squareTorus_boundary_apply (z : ZMod L × ZMod L × Fin 2 → ZMod 2)
    (v : ZMod L × ZMod L) :
    (squareTorus L).boundary z v = EdgeTrail.boundary src tgt (nestEquiv L z) v := by
  rw [boundary_eq]
  change (squareTorus L).star v ⬝ᵥ z = _
  rw [squareTorus_star]
  simp [starVec, add_dotProduct, single_dotProduct, nestEquiv_apply]
  ring

/-- The boundary of the dual of the square torus is the sum over the edges of each face. -/
theorem squareTorus_dual_boundary_apply (z : ZMod L × ZMod L × Fin 2 → ZMod 2)
    (f : ZMod L × ZMod L) :
    (squareTorus L).dual.boundary z f = plaquette (nestEquiv L z) f := by
  change (squareTorus L).dual.star f ⬝ᵥ z = _
  rw [squareTorus_dual_star, faceVec_dotProduct]
  simp [plaquette, nestEquiv_apply]
  ring

/-- The boundary of the dual of the square torus is the boundary of the crossing chain. -/
theorem squareTorus_dual_boundary_eq (z : ZMod L × ZMod L × Fin 2 → ZMod 2)
    (f : ZMod L × ZMod L) :
    (squareTorus L).dual.boundary z f =
      EdgeTrail.boundary src tgt (nestEquiv L z ∘ TorusChain.dual) (-f) := by
  rw [squareTorus_dual_boundary_apply, boundary_comp_dual]

/-- A chain bounds faces of the square torus when it is the boundary of a set of faces. -/
theorem mem_boundaries_iff (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    c ∈ (squareTorus L).boundaries ↔ ∃ y, faceBoundary y = nestEquiv L c := by
  have key : ∀ y : ZMod L × ZMod L → ZMod 2,
      nestEquiv L (∑ p, y p • (squareTorus L).dual.star p) = faceBoundary y := by
    intro y
    funext ⟨⟨i, j⟩, b⟩
    simp only [squareTorus_dual_star, nestEquiv_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    revert b
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [faceVec_apply_zero, faceVec_apply_one, mul_add, sum_add_distrib, faceBoundary]
  rw [CombinatorialMapB.boundaries, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun y => ⟨fun h => by rw [← key, h],
    fun h => (nestEquiv L).injective (by rw [key, h])⟩

/-- The stars of the double dual of the square torus are its stars. -/
theorem squareTorus_dual_dual_star :
    (squareTorus L).dual.dual.star = (squareTorus L).star := by
  classical
  funext v e
  refine congrArg Nat.cast (Finset.card_equiv (squareTorus L).flip fun d => ?_)
  have hedge : (squareTorus L).edge ((squareTorus L).flip d) = (squareTorus L).edge d :=
    ((squareTorus L).edge_eq_iff _ _).2 (Or.inr ((squareTorus L).flip_flip d).symm)
  simp [CombinatorialMapB.dual, hedge]

/-- A chain is a coboundary of the square torus when the crossing chain bounds faces. -/
theorem mem_dual_boundaries_iff (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    c ∈ (squareTorus L).dual.boundaries ↔
      ∃ y, faceBoundary y = nestEquiv L c ∘ TorusChain.dual := by
  have key : ∀ y : ZMod L × ZMod L → ZMod 2,
      nestEquiv L (∑ v, y v • (squareTorus L).star v) ∘ TorusChain.dual =
        faceBoundary fun f => y (-f) := by
    intro y
    funext ⟨⟨i, j⟩, b⟩
    simp only [squareTorus_star, nestEquiv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, TorusChain.dual]
    revert b
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [starVec_apply_zero, starVec_apply_one, mul_add, sum_add_distrib, faceBoundary,
        show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl,
        ← sub_eq_neg_add, neg_sub, add_comm]
  rw [CombinatorialMapB.boundaries, Submodule.mem_span_range_iff_exists_fun,
    squareTorus_dual_dual_star]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (key y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨fun v => y (-v), (nestEquiv L).injective (funext fun e => ?_)⟩
    have hy' : faceBoundary (fun f => y (- -f)) = nestEquiv L c ∘ TorusChain.dual := by
      simpa using hy
    have h := congrFun ((key fun v => y (-v)).trans hy') (TorusChain.dual e)
    simpa [dual_dual] using h

end ToricCode
