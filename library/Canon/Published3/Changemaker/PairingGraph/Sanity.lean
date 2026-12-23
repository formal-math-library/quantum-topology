import Canon.Published3.Changemaker.PairingGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests of the pairing graph

* The pairing graph of the simple roots of `A_n` is a path, that of an orthogonal basis has no
  edges.
* Vectors in different components of the pairing graph are orthogonal.
-/

namespace Published3

variable {ι L : Type*} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}

/-- Property. For a symmetric pairing two vectors are joined exactly when they are different members
of the family and their pairing is not zero. -/
theorem pairingGraph_adj (hB : B.IsSymm) {v : ι → L} {i j : ι} :
    (pairingGraph B v).Adj i j ↔ i ≠ j ∧ B (v i) (v j) ≠ 0 := by
  rw [pairingGraph, SimpleGraph.fromRel_adj, ← hB.eq (v i) (v j)]
  simp

/-- Property. Vectors in different components of the pairing graph are orthogonal. -/
theorem pairing_eq_zero_of_not_reachable {v : ι → L} {i j : ι}
    (h : ¬ (pairingGraph B v).Reachable i j) : B (v i) (v j) = 0 := by
  by_contra h1
  exact h (SimpleGraph.Adj.reachable
    ((SimpleGraph.fromRel_adj _ i j).2 ⟨fun hij => h (hij ▸ .refl i), Or.inl h1⟩))

/-- Example. The pairing graph of the simple roots `e_i - e_{i+1}` of the root lattice `A_n` is a
path. -/
theorem pairingGraph_simpleRoots (n : ℕ) :
    pairingGraph (dotProductBilin ℤ ℤ) (fun i : Fin n =>
      (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (n + 1) → ℤ)) =
        SimpleGraph.pathGraph n := by
  ext i j
  rw [pairingGraph_adj ⟨fun v w => dotProduct_comm v w⟩, SimpleGraph.pathGraph_adj]
  simp only [dotProductBilin_apply_apply, sub_dotProduct, dotProduct_sub, single_dotProduct,
    one_mul, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, ne_eq]
  split_ifs <;> omega

/-- Non-example. The pairing graph of the unit vectors has no edges. -/
theorem pairingGraph_single (n : ℕ) :
    pairingGraph (dotProductBilin ℤ ℤ) (fun i : Fin n => (Pi.single i 1 : Fin n → ℤ)) = ⊥ := by
  ext i j
  rw [pairingGraph_adj ⟨fun v w => dotProduct_comm v w⟩]
  simpa [Pi.single_apply] using Ne.symm

end Published3
