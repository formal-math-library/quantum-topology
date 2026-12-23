import Canon.FurtherTheorems.QuasiKMatrix
import Canon.QuantumGroup.UniversalKMatrix
import Canon.QuantumGroup.SymmetricPair
import Canon.RingTheory.Bialgebra.RightCoideal
import Canon.GroupTheory.Coxeter.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Universal K-matrices of quantum symmetric pairs

The parameter is `q = s ^ D`, with `D` the determinant of the Cartan matrix and `s` transcendental
over `ℚ`.  The coefficient of `T_(w_X) (E_(τ i)) K_i⁻¹` in the generator `B_i` is `c_i`: for a
twisting character `σ`, of which one exists, `B` is the subalgebra with the parameters
`-σ (τ i)⁻¹ c_i`.
-/

universe u

open scoped TensorProduct

open FurtherTheorems.QuasiKMatrix

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [CharZero k] (s : kˣ) [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- **Existence of the universal K-matrix** of a quantum symmetric pair coideal subalgebra, over
an algebraically closed field: `U` embeds in `𝒰`, there is exactly one universal R-matrix and one
opposition involution `τ₀`, the composite `φ = τ τ₀` is an involutive automorphism of the diagram,
and there is an invertible `K` in `𝒰` with `K b = φ (b) K` for `b` in `B` and
`Δ K = (K ⊗ 1) R^φ₂₁ (1 ⊗ K) R`, where `R = R^U₂₁` is the universal R-matrix `R^U` with its legs
interchanged, so `R Δ(u) = Δᵒᵖ(u) R` and `R` begins in `U⁺ ⊗ U⁻`.

Catalogue: qt-thm-w-existence-of-the-universal-k-matrix-for-a-quantu
Convention: the K-matrix intertwines `b` with `φ(b)`, as in the source's definition; an automorphism of the diagram acts on `U` only if it preserves the symmetrizers, as it does for a simple `𝔤`, and this is required of `τ`.
First proved or stated (we believe): Balagović, Kolb (2015), Universal K-matrix for quantum symmetric pairs; Appel, Vlaar (2020), Universal K-matrices for quantum Kac-Moody algebras [without the further parameter conditions]. -/
theorem exists_universalKMatrix [IsAlgClosed k] (hs : Transcendental ℚ (s : k)) (X : Set I)
    (τ : Equiv.Perm I) (hd : ∀ i, C.d (τ i) = C.d i) (hadm : C.IsAdmissiblePair X τ)
    (c t : {i // i ∉ X} → k) (hct : C.IsAdmissibleParameters X τ c t) :
    (∃ σ : I → k, C.IsTwistingCharacter X τ σ) ∧ ∀ σ : {σ : I → k // C.IsTwistingCharacter X τ σ},
    Function.Injective (ofUq C (s ^ C.index)) ∧
      (∃! R : completionTwo C (s ^ C.index), IsUniversalRMatrix R) ∧
      IsUniversalRMatrix (universalRMatrix C s) ∧
      (∃! τ₀, C.IsOppositionInvolution τ₀) ∧
      ∀ τ₀, C.IsOppositionInvolution τ₀ →
        ∃ (hφ : C.IsDiagramAutomorphism (τ₀.trans τ))
          (hd' : ∀ i, C.d ((τ₀.trans τ) i) = C.d i),
          Function.Involutive (τ₀.trans τ) ∧
            ∃ K, IsUniversalKMatrix (Uq.diagramEquiv k (s ^ C.index) (τ₀.trans τ) hφ hd')
              (Uq.symmetricPairSubalgebra k (s ^ C.index) C X τ σ
                (fun i => -(σ.1 (τ i))⁻¹ * c i) t) K := by
  sorry

/-- **The twisted reflection equation** for a universal K-matrix of a quantum symmetric pair: `B`
is a right coideal, and for the universal R-matrix `R = R^U₂₁` with `R Δ(u) = Δᵒᵖ(u) R`, which
followed by the flip is the braiding, every `φ`-universal K-matrix `K` of `B`, `φ = τ τ₀`, satisfies
`R K₁ R^φ₂₁ K₂ = K₂ R^φ K₁ R₂₁` on every `M ⊗ N`; one exists over some finite extension of the
field.

Catalogue: qt-thm-w-twisted-reflection-equation-for-the-universal-k
Convention: `universalRMatrix` is `R^U`, with `Δ(u) R^U = R^U Δᵒᵖ(u)`: it is `R₂₁` for the `R` of the equation; any field of characteristic zero with `s` transcendental replaces `k(q^(1/N))`; `B` over `L` has the same parameters; `τ` preserves the symmetrizers, as it must to act on `U`.
First proved or stated (we believe): Balagović, Kolb (2015), Universal K-matrix for quantum symmetric pairs. -/
theorem universalKMatrix_reflection_equation (hs : Transcendental ℚ (s : k)) (X : Set I)
    (τ : Equiv.Perm I) (hd : ∀ i, C.d (τ i) = C.d i) (hadm : C.IsAdmissiblePair X τ)
    (c t : {i // i ∉ X} → k) (hct : C.IsAdmissibleParameters X τ c t) :
    (∃ σ : I → k, C.IsTwistingCharacter X τ σ) ∧ ∀ σ : {σ : I → k // C.IsTwistingCharacter X τ σ},
      let B := Uq.symmetricPairSubalgebra k (s ^ C.index) C X τ σ
        (fun i => -(σ.1 (τ i))⁻¹ * c i) t
      @Bialgebra.IsRightCoideal k _ _ _
          (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)) B ∧
        Function.Injective (ofUq C (s ^ C.index)) ∧
        (∃! R : completionTwo C (s ^ C.index), IsUniversalRMatrix R) ∧
        IsUniversalRMatrix (universalRMatrix C s) ∧
        (∃! τ₀, C.IsOppositionInvolution τ₀) ∧
        ∃ R : completionTwo C (s ^ C.index), R.1 = flipTwo (universalRMatrix C s).1 ∧ IsUnit R ∧
          (∀ u, R.1 * (comul C _ (ofUq C _ u)).1 = flipTwo (comul C _ (ofUq C _ u)).1 * R.1) ∧
          (∀ M N, (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ R.1 M N = braiding M N) ∧
          ∀ τ₀, C.IsOppositionInvolution τ₀ →
            ∃ (hφ : C.IsDiagramAutomorphism (τ₀.trans τ))
              (hd' : ∀ i, C.d ((τ₀.trans τ) i) = C.d i),
              let φ := Uq.diagramEquiv k (s ^ C.index) (τ₀.trans τ) hφ hd'
              (∀ K, IsUniversalKMatrix φ B K → ∀ M N : OIntRep C (s ^ C.index),
                R.1 M N * (K.1 M).rTensor N.V * flipTwo (twistTwo φ R.1) M N *
                    (K.1 N).lTensor M.V =
                  (K.1 N).lTensor M.V * twistTwo φ R.1 M N * (K.1 M).rTensor N.V *
                    flipTwo R.1 M N) ∧
              ∃ (L : Type u) (_ : Field L) (_ : Algebra k L), FiniteDimensional k L ∧
                ∃ (_ : CharZero L)
                  (_ : Fact (∀ n : ℕ, n ≠ 0 →
                    (Units.map (algebraMap k L : k →* L) s ^ C.index) ^ n ≠ 1)),
                  ∀ σ' : {σ' : I → L // C.IsTwistingCharacter X τ σ'}, ∃ K, IsUniversalKMatrix
                    (Uq.diagramEquiv L (Units.map (algebraMap k L : k →* L) s ^ C.index)
                      (τ₀.trans τ) hφ hd')
                    (Uq.symmetricPairSubalgebra L
                      (Units.map (algebraMap k L : k →* L) s ^ C.index) C X τ σ'
                      (fun i => -(σ'.1 (τ i))⁻¹ * algebraMap k L (c i))
                      (algebraMap k L ∘ t)) K := by
  sorry

/-- **Braid group actions of type B on tensor powers.** When `τ τ₀ = id`, the product
`𝒦 = 𝔛 ξ T_(w_X)⁻¹ T_(w₀)⁻¹`, with `𝔛` the quasi-K-matrix of the coideal subalgebra `B`, is a
universal K-matrix for `B`.  For every universal K-matrix `K` of `B`, every `M` in `O_int` and
every `n ≥ 1`, the operators `K_M ⊗ id` and `id ⊗ c_{M,M} ⊗ id` define a homomorphism of the braid
group of type `B_n` to the automorphisms of `M^{⊗ n}`, whose image commutes with `B`.  For `B` as
for tensor products `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` and `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.

Catalogue: qt-thm-w-type-b-braid-group-actions-on-tensor-powers-comm
Convention: Mathlib's diagram of type `B_n` has its double bond at the last index, so the source's generator `σ_i` is the generator at `n - 1 - i`.
First proved or stated (we believe): tom Dieck, Häring-Oldenburg (1998), Quantum groups and cylinder braiding (passage to type-B braid groups); Balagović, Kolb (2015), Universal K-matrix for quantum symmetric pairs (K-matrix). -/
theorem exists_typeB_braidGroup_action [IsAlgClosed k] (hs : Transcendental ℚ (s : k))
    (X : Set I) (τ : Equiv.Perm I) (hadm : C.IsAdmissiblePair X τ)
    (c t : {i // i ∉ X} → k) (hct : C.IsAdmissibleParameters X τ c t) (τ₀ : Equiv.Perm I)
    (hτ₀ : C.IsOppositionInvolution τ₀) (hττ₀ : τ₀.trans τ = 1) :
    (∀ i, (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)).comul (Uq.E k _ _ i) =
          Uq.E k _ _ i ⊗ₜ 1 + Uq.K k _ _ (.single i 1) ⊗ₜ Uq.E k _ _ i ∧
        (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)).comul (Uq.F k _ _ i) =
          Uq.F k _ _ i ⊗ₜ Uq.K k _ _ (-.single i 1) + 1 ⊗ₜ Uq.F k _ _ i) ∧
    (∀ (M N : OIntRep C (s ^ C.index)) u, (M.tensor N).ρ u =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (TensorProduct.map M.ρ.toLinearMap N.ρ.toLinearMap
          ((Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)).comul u))) ∧
    (∃ σ : I → k, C.IsTwistingCharacter X τ σ) ∧ ∀ σ : {σ : I → k // C.IsTwistingCharacter X τ σ},
      let c' : {i // i ∉ X} → k := fun i => -(σ.1 (τ i))⁻¹ * c i
      let B := Uq.symmetricPairSubalgebra k (s ^ C.index) C X τ σ c' t
      @Bialgebra.IsRightCoideal k _ _ _
          (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)) B ∧
        (∃! R : completionTwo C (s ^ C.index), IsUniversalRMatrix R) ∧
        IsUniversalRMatrix (universalRMatrix C s) ∧
        (∃! 𝔛 : completion C (s ^ C.index), IsQuasiKMatrix X τ σ c' t 𝔛) ∧
        (∃ ξ : completion C (s ^ C.index), IsWeightScalar X τ σ c' ξ) ∧
        (∀ (𝔛 ξ : completion C (s ^ C.index)) (w w₀ : List I), IsQuasiKMatrix X τ σ c' t 𝔛 →
          IsWeightScalar X τ σ c' ξ → C.IsLongestWordIn X w → C.IsLongestWord w₀ →
            IsUniversalKMatrix (BialgEquiv.refl k _) B
              (𝔛 * ξ * ((lusztigElement C _ w)⁻¹).val * ((lusztigElement C _ w₀)⁻¹).val)) ∧
        (∃ K, IsUniversalKMatrix (BialgEquiv.refl k _) B K) ∧
        ∀ K, IsUniversalKMatrix (BialgEquiv.refl k _) B K →
          ∀ (M : OIntRep C (s ^ C.index)) (n : ℕ), 1 ≤ n →
            ∃ f : (CoxeterMatrix.B n).BraidGroup →* (Module.End k (M.tensorPower n).V)ˣ,
              (∀ i : Fin n, (f ((CoxeterMatrix.B n).braidGenerator i.rev) :
                  Module.End k (M.tensorPower n).V) = cylinderGenerator K M n i) ∧
              ∀ g, ∀ b ∈ B, (f g : Module.End k (M.tensorPower n).V) * (M.tensorPower n).ρ b =
                (M.tensorPower n).ρ b * (f g : Module.End k (M.tensorPower n).V) := by
  sorry

end QuantumGroup.OIntRep
