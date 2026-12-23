import Canon.Lemmas.Links3.Soergel.ExternalTensor
import Canon.Published3.Soergel.ExternalTensor
import Canon.Soergel.Homotopy

/-!
# Tests for the external tensor product of complexes of graded bimodules

* `homotopyEquivalent_regular_regular`: the product of the polynomial rings in `m` and in `n`
  variables is the polynomial ring in `m + n` variables.
* `homotopyEquivalent_externalTensor`: the product respects homotopy equivalence.
* `homotopyEquivalent_rouquierEH`: for the complex of a braid, the product with the polynomial ring
  in one variable adds a strand to the braid.
* `tmul_mem_piece`: both degrees are added.
* `d_tmul`: the Leibniz rule, with its sign.
* `xl_castAdd_tmul`, `xl_natAdd_tmul`, `xr_castAdd_tmul`, `xr_natAdd_tmul`: the first variables act
  on the first factor, the last variables on the second.
-/

namespace Published3.ExternalTensorSanity

open _root_.Soergel _root_.Soergel.BimoduleComplex

/-- **The product of two polynomial rings** is the polynomial ring in all variables. -/
theorem homotopyEquivalent_regular_regular (k : Type) [CommRing k] (m n : ℕ) :
    HomotopyEquivalent (externalTensor (regular k m) (regular k n)) (regular k (m + n)) :=
  (ExternalTensor.htpyEquiv_regular_regular k m n).homotopyEquivalent

variable {k : Type} [CommRing k] {m n : ℕ}

/-- The product respects homotopy equivalence in both variables. -/
theorem homotopyEquivalent_externalTensor {M M' : BimoduleComplex k m} {N N' : BimoduleComplex k n}
    (h : M.HomotopyEquivalent M') (h' : N.HomotopyEquivalent N') :
    (externalTensor M N).HomotopyEquivalent (externalTensor M' N') :=
  (ExternalTensor.htpyEquiv_congr (htpyEquiv_iff_homotopyEquivalent.2 h)
    (htpyEquiv_iff_homotopyEquivalent.2 h')).homotopyEquivalent

/-- **Adding a strand.** The product of the complex of a braid on `n` strands with the polynomial
ring in one variable is the complex of the same braid on `n + 1` strands. -/
theorem homotopyEquivalent_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    (externalTensor (rouquierEH k n w) (regular k 1)).HomotopyEquivalent
      (rouquierEH k (n + 1) (w.map fun x => (⟨x.1.val, by omega⟩, x.2))) :=
  ((ExternalTensor.htpyEquiv_regular_succ 0 (rouquierEH k n w)).trans
    ((ExternalTensor.htpyEquiv_regular_zero (rouquierEH k n w)).extend.trans
      (htpyEquiv_rouquierEH_map_extend k n w).symm)).homotopyEquivalent

open TensorProduct in
/-- Both degrees are added. -/
theorem tmul_mem_piece {M : BimoduleComplex k m} {N : BimoduleComplex k n} {a b a' b' : ℤ}
    {x : M.carrier} {y : N.carrier} (hx : x ∈ M.piece a b) (hy : y ∈ N.piece a' b') :
    (x ⊗ₜ[k] y : M.carrier ⊗[k] N.carrier) ∈
      (externalTensor M N).piece (a + a') (b + b') :=
  ExternalTensor.mk_mem hx hy

open TensorProduct in
/-- **The Leibniz rule**: `d (x ⊗ y) = d x ⊗ y + (-1)^b x ⊗ d y` for `x` of homological degree
`b`. -/
theorem d_tmul {M : BimoduleComplex k m} {N : BimoduleComplex k n} {a b : ℤ} {x : M.carrier}
    (hx : x ∈ M.piece a b) (y : N.carrier) :
    (externalTensor M N).d (x ⊗ₜ[k] y : M.carrier ⊗[k] N.carrier) =
      (M.d x ⊗ₜ[k] y + ((b.negOnePow : ℤ) : k) • x ⊗ₜ[k] N.d y : M.carrier ⊗[k] N.carrier) := by
  refine (ExternalTensor.d_mk x y).trans ?_
  rw [M.sign_of_mem hx, map_smul]
  rfl

section Variables

open TensorProduct

variable (M : BimoduleComplex k m) (N : BimoduleComplex k n) (x : M.carrier) (y : N.carrier)

/-- The first variables act on the first factor, from the left. -/
theorem xl_castAdd_tmul (i : Fin m) :
    (externalTensor M N).xl (i.castAdd n) (x ⊗ₜ[k] y : M.carrier ⊗[k] N.carrier) =
      (M.xl i x ⊗ₜ[k] y : M.carrier ⊗[k] N.carrier) :=
  ExternalTensor.xl_castAdd i x y

/-- The last variables act on the second factor, from the left. -/
theorem xl_natAdd_tmul (i : Fin n) :
    (externalTensor M N).xl (i.natAdd m) (x ⊗ₜ[k] y : M.carrier ⊗[k] N.carrier) =
      (x ⊗ₜ[k] N.xl i y : M.carrier ⊗[k] N.carrier) :=
  ExternalTensor.xl_natAdd i x y

/-- The first variables act on the first factor, from the right. -/
theorem xr_castAdd_tmul (i : Fin m) :
    (externalTensor M N).xr (i.castAdd n) (x ⊗ₜ[k] y : M.carrier ⊗[k] N.carrier) =
      (M.xr i x ⊗ₜ[k] y : M.carrier ⊗[k] N.carrier) :=
  ExternalTensor.xr_castAdd i x y

/-- The last variables act on the second factor, from the right. -/
theorem xr_natAdd_tmul (i : Fin n) :
    (externalTensor M N).xr (i.natAdd m) (x ⊗ₜ[k] y : M.carrier ⊗[k] N.carrier) =
      (x ⊗ₜ[k] N.xr i y : M.carrier ⊗[k] N.carrier) :=
  ExternalTensor.xr_natAdd i x y

end Variables

end Published3.ExternalTensorSanity
