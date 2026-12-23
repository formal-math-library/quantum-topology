import Canon.RepresentationTheory.Hecke.TypeA
import Canon.Skein.RingTheory
import Canon.Skein.Curves
import Canon.Skein.HonestTriple
import Canon.Skein.Quantum.Integer
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Skein.Hecke.Basic
import Canon.Topology.Knot.LinkingNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Canon.Combinatorics.Young.Diagram
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
open BraidGroup (sigma sigmaOfNat fullTwist)

namespace YoungDiagram
/-- The column stabiliser `C(λ) ⊆ S_n`, `n = |λ|`: the permutations sending each number to a
number in the same column of `T(λ)`.
See more: aiston-morton-idempotents-hecke, §4, prose (p. 9).
Catalogue: qt-def-young-symmetriser. -/
def columnStabilizer (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {τ | ∀ a, (ofLex (μ.readingEquiv h (τ a) : ℕ ×ₗ ℕ)).2 =
    (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).2}
  one_mem' _ := rfl
  mul_mem' h₁ h₂ a := (h₁ _).trans (h₂ a)
  inv_mem' {τ} hτ a := by
    simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using (hτ (τ⁻¹ a)).symm

open scoped Classical in
/-- The Young symmetriser of `λ` in `k[S_n]`: `(Σ_{ρ ∈ R(λ)} ρ) · (Σ_{τ ∈ C(λ)} sgn(τ) τ)`,
`MonoidAlgebra` product (`ρ τ` is `τ` then `ρ`); `1` for `λ = ∅`.
See more: aiston-morton-idempotents-hecke, §4, prose (p. 9).
Catalogue: qt-def-young-symmetriser. -/
def youngSymmetrizerFin (k : Type*) [CommRing k] (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  (∑ ρ ∈ Finset.univ.filter (· ∈ μ.rowStabilizer h), MonoidAlgebra.of k _ ρ) *
    ∑ τ ∈ Finset.univ.filter (· ∈ μ.columnStabilizer h),
      ((Equiv.Perm.sign τ : ℤ) : k) • MonoidAlgebra.of k _ τ
end YoungDiagram

namespace BraidGroup
/-- The homomorphism `B_n → G` to a commutative group sending every `σ_i` to `u`.
See more: aiston-morton-idempotents-hecke, Lemma 4.3, embedded definition (p. 12).
Catalogue: qt-not-the-scalar-homomorphisms-a-b. -/
def constHom {G : Type*} [CommGroup G] (n : ℕ) (u : G) : BraidGroup n →* G :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => u) <| by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have key (l : List (Fin (n - 1))) :
        FreeGroup.lift (fun _ : Fin (n - 1) => u) (l.map FreeGroup.of).prod = u ^ l.length := by
      induction l with
      | nil => simp only [List.map_nil, List.prod_nil, map_one, List.length_nil, pow_zero]
      | cons a l ih => rw [List.map_cons, List.prod_cons, map_mul, ih, FreeGroup.lift_apply_of,
          List.length_cons, pow_succ, mul_comm]
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv, key,
      CoxeterSystem.braidWord, CoxeterSystem.length_alternatingWord]
    rw [(CoxeterMatrix.A (n - 1)).symmetric j i, mul_inv_cancel]

/-- `j@i` (`i ≤ j`): string `j` crosses over strings `j − 1, …, i` and back,
`σ_{j−1} ⋯ σ_i σ_i ⋯ σ_{j−1}` (0-indexed); `j@j = 1`, and `j@i = 1` for `j < i`.
See more: aiston-morton-idempotents-hecke, p. 23, Fig. 21 (proof of Lemma 5.6).
Catalogue: qt-con-auxiliary-braid-j-i. -/
def windingBraid {n : ℕ} (i j : Fin n) : BraidGroup n :=
  let l := List.range' i (j - i)
  (l.reverse.map sigmaOfNat).prod * (l.map sigmaOfNat).prod

end BraidGroup

namespace HeckeAlgebra
variable {Λ : Type*} [CommRing Λ]
/-- `E_n = Σ_{π ∈ S_n} ω_π ∈ H_n`, the sum of the `n!` positive permutation braids.
See more: aiston-morton-idempotents-hecke, §4, prose (p. 10).
Catalogue: qt-con-e-n-the-sum-of-all-positive-permutation-braids. -/
def permBraidSum (x : Λˣ) (z : Λ) (n : ℕ) : HeckeAlgebra Λ x z n :=
  ∑ π : Equiv.Perm (Fin n), ofBraid (BraidGroup.permBraid π)

/-- `a_n = Σ_π (−a)^{−l(π)} ω_π` (`σ_i ↦ −a⁻¹σ_i` in `E_n`); `(−a)⁻¹ = x⁻¹ s`.
See more: aiston-morton-idempotents-hecke, p. 11, prose.
Catalogue: qt-def-the-elements-an-and-bn. -/
def rowQuasiIdempotent (x s : Λˣ) (n : ℕ) : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n :=
  ∑ π : Equiv.Perm (Fin n), (↑(x⁻¹ * s) : Λ) ^ π.length • ofBraid (BraidGroup.permBraid π)

/-- `b_n = Σ_π (−b)^{−l(π)} ω_π` (`σ_i ↦ −b⁻¹σ_i` in `E_n`); `(−b)⁻¹ = −x⁻¹ s⁻¹`.
See more: aiston-morton-idempotents-hecke, p. 11, prose.
Catalogue: qt-def-the-elements-an-and-bn. -/
def columnQuasiIdempotent (x s : Λˣ) (n : ℕ) : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n :=
  ∑ π : Equiv.Perm (Fin n), (-(↑(x⁻¹ * s⁻¹) : Λ)) ^ π.length • ofBraid (BraidGroup.permBraid π)

/-- The algebra map `H_n(x, z) → Λ`, `σ_i ↦ u`, for a root `u` of `x⁻¹ u − x u⁻¹ = z`.
See more: aiston-morton-idempotents-hecke, Lemma 4.3, embedded definition (p. 12).
Catalogue: qt-not-the-scalar-homomorphisms-a-b. -/
def scalarHom {x : Λˣ} {z : Λ} {n : ℕ} (u : Λˣ) (hu : (↑x⁻¹ : Λ) * u - x * ↑u⁻¹ = z) :
    HeckeAlgebra Λ x z n →ₐ[Λ] Λ :=
  RingQuot.liftAlgHom Λ ⟨MonoidAlgebra.lift Λ Λ (BraidGroup n)
    ((Units.coeHom Λ).comp (BraidGroup.constHom n u)), by
      rintro _ _ ⟨i⟩
      have hσ : BraidGroup.constHom n u (sigma i) = u := PresentedGroup.toGroup.of _
      simp only [map_sub, map_smul, MonoidAlgebra.lift_of, MonoidHom.comp_apply, map_inv, hσ,
        Units.coeHom_apply, AlgHom.commutes, Algebra.algebraMap_self_apply, smul_eq_mul, hu]⟩

/-- `φ_a : H_n → Λ`, `σ_i ↦ a = −x s⁻¹`.
See more: aiston-morton-idempotents-hecke, Lemma 4.3, embedded definition (p. 12).
Catalogue: qt-not-the-scalar-homomorphisms-a-b. -/
def scalarHomA (x s : Λˣ) (n : ℕ) : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n →ₐ[Λ] Λ :=
  scalarHom (-(x * s⁻¹)) (by
    simp only [Units.val_neg, Units.val_mul, inv_neg, mul_inv_rev, inv_inv]
    linear_combination (-(↑s⁻¹ : Λ)) * Units.inv_mul x + (s : Λ) * Units.inv_mul x)

/-- `φ_b : H_n → Λ`, `σ_i ↦ b = x s`.
See more: aiston-morton-idempotents-hecke, Lemma 4.3, embedded definition (p. 12).
Catalogue: qt-not-the-scalar-homomorphisms-a-b. -/
def scalarHomB (x s : Λˣ) (n : ℕ) : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n →ₐ[Λ] Λ :=
  scalarHom (x * s) (by
    simp only [Units.val_mul, mul_inv_rev]
    linear_combination (s : Λ) * Units.inv_mul x - (↑s⁻¹ : Λ) * Units.inv_mul x)

variable (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) (x s : Λˣ)

open scoped Classical in
/-- `E_λ(a)`: `a_{λ_i}` on the strings of row `i` of `T(λ)`, i.e. `Σ_{ρ ∈ R(λ)} (−a)^{−l(ρ)} ω_ρ`.
See more: aiston-morton-idempotents-hecke, p. 12, prose.
Catalogue: qt-con-the-elements-e-a-and-e-b. -/
def youngElementA : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n :=
  ∑ ρ ∈ Finset.univ.filter (· ∈ μ.rowStabilizer h), (↑(x⁻¹ * s) : Λ) ^ ρ.length •
    ofBraid (BraidGroup.permBraid ρ)

open scoped Classical in
/-- `E_λ(b)`: `b_{λ_i}` on the strings of row `i` of `T(λ)`, i.e. `Σ_{ρ ∈ R(λ)} (−b)^{−l(ρ)} ω_ρ`.
See more: aiston-morton-idempotents-hecke, p. 12, prose.
Catalogue: qt-con-the-elements-e-a-and-e-b. -/
def youngElementB : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n :=
  ∑ ρ ∈ Finset.univ.filter (· ∈ μ.rowStabilizer h), (-(↑(x⁻¹ * s⁻¹) : Λ)) ^ ρ.length •
    ofBraid (BraidGroup.permBraid ρ)

/-- `H(λ) ⊆ H_n`, the `Λ`-span of `{ω_ρ : ρ ∈ R(λ)}`.
See more: aiston-morton-idempotents-hecke, p. 12, prose.
Catalogue: qt-def-the-subspace-h. -/
def youngSubspace (z : Λ) : Submodule Λ (HeckeAlgebra Λ x z n) :=
  Submodule.span Λ ((fun ρ => ofBraid (BraidGroup.permBraid ρ)) '' (μ.rowStabilizer h : Set _))

/-- `S(β)(E_λ^O) = ω_{π_λ} E_{λ∨}(b) ω_{π_λ}⁻¹`, the column boxes `b_j` read in `H_n`.
See more: aiston-morton-idempotents-hecke, p. 15, prose.
Catalogue: qt-con-identification-of-e-hq-with-e-a-e-b-and-e-under-s. -/
def youngColumnPart : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n :=
  ofBraid (BraidGroup.permBraid (μ.transposeReading h)) *
    youngElementB μ.transpose ((YoungDiagram.card_cells_transpose μ).trans h) x s *
    ofBraid (BraidGroup.permBraid (μ.transposeReading h))⁻¹

/-- `e_λ = E_λ(a) ω_{π_λ} E_{λ∨}(b) ω_{π_λ}⁻¹ ∈ H_n`.
See more: aiston-morton-idempotents-hecke, p. 12, prose.
Catalogue: qt-def-the-quasi-idempotent-e. -/
def youngQuasiIdempotentHomfly : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n :=
  youngElementA μ h x s * youngColumnPart μ h x s

variable {x} {z : Λ} (v : Λˣ)

/-- The full curl `F_n = (x v⁻¹)^n Δ²`: `Δ²` with one positive curl (`x v⁻¹`) per string.
See more: aiston-morton-idempotents-hecke, p. 18, prose.
Catalogue: qt-con-full-twist. -/
def fullCurl (n : ℕ) : HeckeAlgebra Λ x z n := ((x : Λ) * ↑v⁻¹) ^ n • ofBraid (fullTwist n)

/-- `T_{i+1} ⊗ 1_{n−i−1}`: string `i` winds once around strings `0, …, i − 1` (`i@0`) with
framing `1` (factor `x v⁻¹`).
See more: aiston-morton-idempotents-hecke, p. 18, prose.
Catalogue: qt-con-the-i-string-tangle-ti-and-the-recursive-formula-for-fn. -/
def curlTangle (i : Fin n) : HeckeAlgebra Λ x z n :=
  ((x : Λ) * ↑v⁻¹) • ofBraid (BraidGroup.windingBraid ⟨0, Nat.zero_lt_of_lt i.isLt⟩ i)
end HeckeAlgebra
