/-
Jimbo's quantum Schur–Weyl duality: statements.
-/
import Canon.Hecke.BraidHom
import Canon.Hecke.SpechtSpecialization
import Canon.Hopf.OuterTensorRep
import Canon.Hopf.TensorPowerRep
import Canon.LinearAlgebra.TensorPowerSite
import Canon.QuantumGroup.GlHighestWeight
import Canon.QuantumGroup.GlVector
import Canon.QuantumGroup.JimboRMatrix
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Jimbo's quantum Schur–Weyl duality: statements

On the tensor power `V^{⊗n}` of the vector representation `V = k^N` of `U_q(gl_N)`, Jimbo's
R-matrix in the neighbouring factors gives an action of the Hecke algebra `H_n(q)` that commutes
with the quantum group; the two images are each other's centralisers, and the bimodule is the sum
of the products of the simple modules labelled by the partitions of `n` into at most `N` parts.
-/

open scoped TensorProduct DirectSum

namespace QuantumGroup

/-- **Jimbo's R-matrix satisfies the Hecke relations.** Let `q` be a nonzero element of a field
`k` that is not a root of unity, `N ≥ 1` and `n ≥ 2`, and let `Ř_i` be Jimbo's R-matrix on the
factors `i`, `i + 1` of `V^{⊗n}`, `V = k^N`. The `Ř_i` are invertible, commute for distant
indices, satisfy the braid relation and `(Ř_i - q)(Ř_i + q⁻¹) = 0`; so exactly one homomorphism
`ρ` from the Hecke algebra sends `T_i` to `Ř_i`, and the representation `σ_i ↦ Ř_i` of the braid
group exists and is `ρ` composed with `σ_i ↦ T_i`.

Catalogue: qt-thm-w-jimbo-s-r-matrix-on-v-n-satisfies-the-hecke-rela
First proved or stated (we believe): Jimbo (1986), A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang–Baxter equation. -/
theorem jimboRMatrix_hecke {k : Type*} [Field k] (q : kˣ)
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) :
    (∀ i, IsUnit (TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N))) ∧
    (∀ i j : Fin (n - 1), i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val →
      TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n j (jimboRMatrix q N) =
        TensorPower.adjacentOperator k (Fin N → k) n j (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) ∧
    (∀ i j : Fin (n - 1), i.val + 1 = j.val →
      TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n j (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) =
        TensorPower.adjacentOperator k (Fin N → k) n j (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) *
          TensorPower.adjacentOperator k (Fin N → k) n j (jimboRMatrix q N)) ∧
    (∀ i,
      (TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) - (q : k) • 1) *
        (TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N) +
          ((q⁻¹ : kˣ) : k) • 1) = 0) ∧
    (∃! ρ : HeckeAlgebraB k ((q : k) - ((q⁻¹ : kˣ) : k)) 1 n →ₐ[k]
        Module.End k (⨂[k]^n (Fin N → k)),
      ∀ i, ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) ∧
    (∃ β : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup k (⨂[k]^n (Fin N → k)),
      ∀ i, (β (Braid.BraidGroup.σ i) : Module.End k (⨂[k]^n (Fin N → k))) =
        TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) ∧
    ∀ (ρ : HeckeAlgebraB k ((q : k) - ((q⁻¹ : kˣ) : k)) 1 n →ₐ[k]
        Module.End k (⨂[k]^n (Fin N → k)))
      (β : Braid.BraidGroup n →* LinearMap.GeneralLinearGroup k (⨂[k]^n (Fin N → k))),
      (∀ i, ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) →
      (∀ i, (β (Braid.BraidGroup.σ i) : Module.End k (⨂[k]^n (Fin N → k))) =
        TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) →
      ∀ b, (β b : Module.End k (⨂[k]^n (Fin N → k))) =
        ρ (@HeckeAlgebraB.braidHom _ _ ((q : k) - ((q⁻¹ : kˣ) : k)) 1 invertibleOne n b) := sorry

/-- **The Hecke algebra and `U_q(gl_N)` commute on tensor powers** (Jimbo). For complex `q`,
nonzero and not a root of unity, `T_i ↦ Ř_i` defines a representation of `H_n(q)` on `V^{⊗n}`;
every operator of it commutes with every operator of `U_q(gl_N)` acting through the iterated
coproduct, and in particular each `Ř_i` is an endomorphism of `U_q(gl_N)`-modules.

Catalogue: qt-thm-w-hecke-and-quantum-gl-n-actions-on-tensor-powers
First proved or stated (we believe): Jimbo (1986), A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang–Baxter equation. -/
theorem hecke_gl_commute (q : ℂˣ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    (∃ ρ : HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n →ₐ[ℂ]
        Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)),
      (∀ i, ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) ∧
      ∀ (x : Uq ℂ q (glLattice N)) h,
        Commute (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n x) (ρ h)) ∧
    ∀ i, Hopf.IsRepHom (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n)
      (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n)
      (TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) := sorry

/-- **Jimbo's quantum double centraliser theorem.** For complex `q`, nonzero and not a root of
unity, `K_a` acts on `V^{⊗n}` as `K_a^{⊗n}`, `E_i` as `∑_m 1^{⊗(m-1)} ⊗ E_i ⊗ k_i^{⊗(n-m)}` and
`F_i` as `∑_m (k_i⁻¹)^{⊗(m-1)} ⊗ F_i ⊗ 1^{⊗(n-m)}`, with `k_i = K_i K_(i+1)⁻¹`; the image `A` of
`U_q(gl_N)` is generated by these operators, the image `B` of `H_n(q)` by the `Ř_i`, and `A` and
`B` are each other's centralisers in the endomorphisms of `V^{⊗n}`.

Catalogue: qt-thm-w-jimbo-s-quantum-double-centralizer-theorem-for-u
First proved or stated (we believe): Jimbo (1986), A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang–Baxter equation. -/
theorem hecke_gl_double_centralizer (q : ℂˣ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    (∀ a : Fin N,
      Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n
          (Uq.K ℂ q (glLattice N) (Pi.single a 1)) =
        PiTensorProduct.map fun _ : Fin n =>
          glVectorRep q N (hq 2 two_pos) (Uq.K ℂ q (glLattice N) (Pi.single a 1))) ∧
    (∀ i : Fin (N - 1),
      Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n (Uq.E ℂ q (glLattice N) i) =
        ∑ m : Fin n, PiTensorProduct.map fun j : Fin n =>
          if j < m then LinearMap.id
          else if j = m then glVectorRep q N (hq 2 two_pos) (Uq.E ℂ q (glLattice N) i)
          else glVectorRep q N (hq 2 two_pos)
            (Uq.K ℂ q (glLattice N)
              (Pi.single (Fin.castLE (Nat.sub_le N 1) i) 1 -
                Pi.single (⟨i + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin N) 1))) ∧
    (∀ i : Fin (N - 1),
      Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n (Uq.F ℂ q (glLattice N) i) =
        ∑ m : Fin n, PiTensorProduct.map fun j : Fin n =>
          if j < m then glVectorRep q N (hq 2 two_pos)
            (Uq.K ℂ q (glLattice N)
              (-(Pi.single (Fin.castLE (Nat.sub_le N 1) i) 1 -
                Pi.single (⟨i + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin N) 1)))
          else if j = m then glVectorRep q N (hq 2 two_pos) (Uq.F ℂ q (glLattice N) i)
          else LinearMap.id) ∧
    (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n).range =
      Algebra.adjoin ℂ (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n ''
        (Set.range (fun a : Fin N => Uq.K ℂ q (glLattice N) (Pi.single a 1)) ∪
          Set.range (Uq.E ℂ q (glLattice N)) ∪ Set.range (Uq.F ℂ q (glLattice N)))) ∧
    ∃ ρ : HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n →ₐ[ℂ]
        Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)),
      (∀ i, ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) ∧
      ρ.range = Algebra.adjoin ℂ (Set.range fun i : Fin (n - 1) =>
        TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) ∧
      ρ.range = Subalgebra.centralizer ℂ
        ((Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n).range :
          Set (Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)))) ∧
      (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n).range =
        Subalgebra.centralizer ℂ (ρ.range : Set (Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)))) := sorry

/-- **Jimbo's quantum Schur–Weyl decomposition.** For complex `q`, nonzero and not a root of
unity, the commuting actions of `U = U_q(gl_N)` and `H_n(q)` make `V^{⊗n}` a module over
`U ⊗ H_n(q)`, isomorphic to the sum `⊕_μ V_μ ⊗ S_μ` of outer products over the partitions `μ` of
`n` with at most `N` parts, where `V_μ` is the simple `U`-module of highest weight `μ`
(`QuantumGroup.IsGlHighestWeightModule`), unique up to isomorphism, and `S_μ` is the specialised
Specht module, one-dimensional with every `T_i` acting as `q` when `μ` has one row. The summands
are simple and pairwise non-isomorphic modules over `U ⊗ H_n(q)`, and different diagrams label
non-isomorphic factors on either side.

The source also includes `q² = 1`, where `GL_N(ℂ)` takes the place of `U_q(gl_N)`, whose relations
divide by `q - q⁻¹`; that classical case is left out here.

Catalogue: qt-thm-w-jimbo-s-quantum-schurweyl-decomposition-of-v-n-a
First proved or stated (we believe): Jimbo (1986), A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang–Baxter equation. -/
theorem schurWeyl_decomposition (q : ℂˣ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    ∃ ρ : HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n →ₐ[ℂ]
        Module.End ℂ (⨂[ℂ]^n (Fin N → ℂ)),
      (∀ i, ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator ℂ (Fin N → ℂ) n i (jimboRMatrix q N)) ∧
      ∃ hcomm : ∀ (x : Uq ℂ q (glLattice N)) h,
        Commute (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n x) (ρ h),
      ∃ (L : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
            Hopf.FDRep ℂ (Uq ℂ q (glLattice N)))
        (S : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
            Hopf.FDRep ℂ (HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n)),
        (∀ μ, IsGlHighestWeightModule q (fun j => (μ.1.rowLen j : ℤ)) (L μ) ∧
          ∀ L' : Hopf.FDRep ℂ (Uq ℂ q (glLattice N)),
            IsGlHighestWeightModule q (fun j => (μ.1.rowLen j : ℤ)) L' →
            Nonempty (L' ≅ L μ)) ∧
        (∀ μ, HeckeAlgebraB.IsSpechtSpecialization q μ.1 μ.2.1 (S μ) ∧
          ∀ S', HeckeAlgebraB.IsSpechtSpecialization q μ.1 μ.2.1 S' → Nonempty (S' ≅ S μ)) ∧
        (∀ μ, μ.1.colLen 0 = 1 → Module.finrank ℂ (S μ).V = 1 ∧
          ∀ i, (S μ).ρ (@HeckeAlgebraB.braidHom _ _ _ 1 invertibleOne n (Braid.BraidGroup.σ i)) =
            (q : ℂ) • 1) ∧
        (∀ μ ν, μ ≠ ν → IsEmpty (L μ ≅ L ν) ∧ IsEmpty (S μ ≅ S ν)) ∧
        ∃ P : {μ : YoungDiagram // μ.card = n ∧ μ.colLen 0 ≤ N} →
            Hopf.FDRep ℂ
              (Uq ℂ q (glLattice N) ⊗[ℂ] HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n),
          (∀ μ, Hopf.IsOuterTensorProduct (L μ).ρ (S μ).ρ (P μ).ρ) ∧
          Hopf.IsDirectSumRep
            (Algebra.TensorProduct.lift (Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n)
              ρ hcomm) (fun μ => (P μ).ρ) ∧
          (∀ μ, Hopf.IsIrreducibleRep (P μ).ρ) ∧
          ∀ μ ν, μ ≠ ν → IsEmpty (P μ ≅ P ν) := sorry

end QuantumGroup
