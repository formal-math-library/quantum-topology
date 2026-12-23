import Canon.RingTheory.HopfAlgebra.QuasiHopf
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol

noncomputable section

open scoped TensorProduct Kronecker
open Finset

namespace QuantumGroup

/-- The truncation bound `u(I, J) = min{|I + J|, p - 2 - I - J}` on spins `I, J`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eq. (7.13).
Catalogue: qt-not-the-truncation-bound-u-i-j. -/
def truncationBound (p : ℕ) (I J : ℚ) : ℚ := min |I + J| (p - 2 - I - J)

namespace TruncatedSl2

/-- The generators `E, F, K, K⁻¹` of `U_q(sl₂)`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, p. 37 (PDF p. 38), prose.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
inductive Generator | E | F | K | Kinv
  deriving DecidableEq

/-- The free algebra on `E, F, K, K⁻¹`, of which `U_q(sl₂)` is a quotient.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, p. 37 (PDF p. 38), prose.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
abbrev Words : Type := FreeAlgebra ℂ Generator

/-- The weight basis `e₀, …, eₙ` of `τ^{n/2}`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, p. 37 (PDF p. 38), prose.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
abbrev Idx (n : ℕ) : Type := Fin (n + 1)

/-- The representation `τ^{n/2}` of colour `n` on `ℂ^{n+1}`: `K eⱼ = t^{n-2j} eⱼ`,
`E eⱼ = [n-j+1] e_{j-1}`, `F eⱼ = [j+1] e_{j+1}`, `t = s²`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, p. 37 (PDF p. 38), prose.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
def physicalRep (s : ℂˣ) (n : ℕ) : Words →ₐ[ℂ] Matrix (Idx n) (Idx n) ℂ :=
  FreeAlgebra.lift ℂ fun
    | .E => Matrix.of fun i j => if (i : ℕ) + 1 = j then balancedInt (s ^ 2) ((n : ℤ) - i) else 0
    | .F => Matrix.of fun i j => if (i : ℕ) = j + 1 then balancedInt (s ^ 2) (i : ℤ) else 0
    | .K => Matrix.diagonal fun j => (((s ^ 2) ^ ((n : ℤ) - 2 * (j : ℕ)) : ℂˣ) : ℂ)
    | .Kinv => Matrix.diagonal fun j => (((s ^ 2) ^ (2 * ((j : ℕ) : ℤ) - n) : ℂˣ) : ℂ)

/-- The product of the physical blocks, `∏_{n ≤ p-2} Mat_{n+1}(ℂ)`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, p. 37 (PDF p. 38), prose.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
abbrev PhysicalBlocks (p : ℕ) : Type := ∀ n : Fin (p - 1), Matrix (Idx n) (Idx n) ℂ

/-- `G = U_q^T(sl₂) = U_q(sl₂)/J`, `J` the ideal annihilated by every physical `τ^I`: the image of
`U_q(sl₂)` in `∏_{2I ≤ p-2} End(V_I)`. For `p ≤ 1` there is no physical label and `G = 0`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, p. 37 (PDF p. 38), prose.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
def _root_.QuantumGroup.truncatedSl2 (s : ℂˣ) (p : ℕ) : Subalgebra ℂ (PhysicalBlocks p) :=
  (AlgHom.pi fun n : Fin (p - 1) => physicalRep s n).range

variable (s : ℂˣ) (p : ℕ)

/-- The quotient map `U_q(sl₂) → U_q^T(sl₂)`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, p. 37 (PDF p. 38), prose.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
def mk : Words →ₐ[ℂ] truncatedSl2 s p :=
  (AlgHom.pi fun n : Fin (p - 1) => physicalRep s n).rangeRestrict

/-- The physical representation `τ^{n/2}` of `U_q^T(sl₂)`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, p. 37 (PDF p. 38), prose.
Catalogue: qt-con-truncated-quantum-group-fusion-quotient-of-u-q-sl-2-at-a-roo. -/
def rep (n : Fin (p - 1)) : truncatedSl2 s p →ₐ[ℂ] Matrix (Idx n) (Idx n) ℂ :=
  (Pi.evalAlgHom ℂ _ n).comp (truncatedSl2 s p).val

/-- `a ⊗ b ↦ a ⊗ₖ b`, the matrix of `a ⊗ b` on `ℂ^a ⊗ ℂ^b` in the product basis.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eqs. (7.14)-(7.15).
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
def kron (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Matrix a a ℂ ⊗[ℂ] Matrix b b ℂ →ₐ[ℂ] Matrix (a × b) (a × b) ℂ :=
  (Algebra.TensorProduct.lid ℂ ℂ).toAlgHom.mapMatrix.comp
    (Matrix.kroneckerTMulAlgEquiv a b ℂ ℂ ℂ ℂ).toAlgHom

/-- The coproduct `Δ_q` of `U_q(sl₂)` on generators.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eqs. (7.14)-(7.15).
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
def quantumComul : Words →ₐ[ℂ] Words ⊗[ℂ] Words :=
  FreeAlgebra.lift ℂ fun
    | .E => 1 ⊗ₜ FreeAlgebra.ι ℂ .E + FreeAlgebra.ι ℂ .E ⊗ₜ FreeAlgebra.ι ℂ .K
    | .F => FreeAlgebra.ι ℂ .Kinv ⊗ₜ FreeAlgebra.ι ℂ .F + FreeAlgebra.ι ℂ .F ⊗ₜ 1
    | .K => FreeAlgebra.ι ℂ .K ⊗ₜ FreeAlgebra.ι ℂ .K
    | .Kinv => FreeAlgebra.ι ℂ .Kinv ⊗ₜ FreeAlgebra.ι ℂ .Kinv

/-- `τ^{n/2} ⊗ τ^{m/2}` on `U_q ⊗ U_q`, as matrices on `ℂ^{n+1} ⊗ ℂ^{m+1}`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eqs. (7.14)-(7.15).
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
def tensorRep (n m : ℕ) : Words ⊗[ℂ] Words →ₐ[ℂ] Matrix (Idx n × Idx m) (Idx n × Idx m) ℂ :=
  (kron _ _).comp (Algebra.TensorProduct.map (physicalRep s n) (physicalRep s m))

/-- `τ^{n/2} ⊗ τ^{m/2}` on `G ⊗ G`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eqs. (7.14)-(7.15).
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
def pairRep (n m : Fin (p - 1)) :
    truncatedSl2 s p ⊗[ℂ] truncatedSl2 s p →ₐ[ℂ] Matrix (Idx n × Idx m) (Idx n × Idx m) ℂ :=
  (kron _ _).comp (Algebra.TensorProduct.map (rep s p n) (rep s p m))

/-- The colours `l` of `τ^{l/2} ⊂ τ^{n/2} ⊠ τ^{m/2}`: `|n-m| ≤ l`, `l/2 ≤ u(n/2, m/2)`,
`n+m+l` even.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eqs. (7.14)-(7.15).
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
def fusionChannels (n m : Fin (p - 1)) : Finset (Fin (p - 1)) :=
  univ.filter fun l => (n : ℕ) ≤ m + l ∧ (m : ℕ) ≤ n + l ∧
    ((l : ℕ) : ℚ) / 2 ≤ truncationBound p ((n : ℕ) / 2) ((m : ℕ) / 2) ∧
    ((n : ℕ) + m + l) % 2 = 0

/-- The coproduct `Δ(ξ) = P Δ_q(ξ)` of `U_q^T(sl₂)` (7.14), with the counit of `U_q` and
Clebsch–Gordan data (projections `C(nm|l)`, embeddings of `τ^{l/2}`, intertwining `Δ_q`) such that
`(τ^n ⊗ τ^m)(P) = Σ_l embed · C(nm|l)`, the projector onto the physical channels (7.15). The scale
of every `C(nm|l)` is fixed by `C(nm|l)(e₀ ⊗ e_i) = e₀`, where `2 i = n + m - l`. This is the scale
that belongs to the `6j`-symbols in (7.16). With it `C(0m|m)` and `C(n0|n)` are the canonical
identifications `ℂ ⊗ ℂ^{m+1} = ℂ^{m+1}` and `ℂ^{n+1} ⊗ ℂ = ℂ^{n+1}`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eqs. (7.14)-(7.15).
Catalogue: qt-con-fusion-tensor-product-of-u-q-sl-2-at-a-root-of-unity. -/
structure FusionCoproduct where
  /-- `Δ` -/
  comul : truncatedSl2 s p →ₙₐ[ℂ] truncatedSl2 s p ⊗[ℂ] truncatedSl2 s p
  /-- `ε` -/
  counit : truncatedSl2 s p →ₐ[ℂ] ℂ
  /-- `C(nm|l)` -/
  cgProj (n m l : Fin (p - 1)) : Matrix (Idx l) (Idx n × Idx m) ℂ
  /-- the embedding of `τ^{l/2}` split by `C(nm|l)` -/
  cgEmbed (n m l : Fin (p - 1)) : Matrix (Idx n × Idx m) (Idx l) ℂ
  comul_mk (x : Words) :
    comul (mk s p x) = comul 1 * Algebra.TensorProduct.map (mk s p) (mk s p) (quantumComul x)
  counit_mk (x : Words) : counit (mk s p x) = physicalRep s 0 x 0 0
  cgProj_mul_cgEmbed (n m l : Fin (p - 1)) (h : l ∈ fusionChannels p n m) :
    cgProj n m l * cgEmbed n m l = 1
  cgProj_mul_cgEmbed_of_ne (n m l l' : Fin (p - 1)) (h : l ∈ fusionChannels p n m)
    (h' : l' ∈ fusionChannels p n m) (hne : l ≠ l') : cgProj n m l * cgEmbed n m l' = 0
  cgProj_intertwines (n m l : Fin (p - 1)) (h : l ∈ fusionChannels p n m) (x : Words) :
    cgProj n m l * tensorRep s n m (quantumComul x) = physicalRep s l x * cgProj n m l
  cgEmbed_intertwines (n m l : Fin (p - 1)) (h : l ∈ fusionChannels p n m) (x : Words) :
    tensorRep s n m (quantumComul x) * cgEmbed n m l = cgEmbed n m l * physicalRep s l x
  pairRep_comul_one (n m : Fin (p - 1)) :
    pairRep s p n m (comul 1) = ∑ l ∈ fusionChannels p n m, cgEmbed n m l * cgProj n m l
  cgProj_zero (n m l : Fin (p - 1)) (h : l ∈ fusionChannels p n m) (i : Idx m)
    (hi : 2 * (i : ℕ) + l = n + m) : cgProj n m l 0 (0, i) = 1

/-- `(τ^{n/2} ⊗ τ^{m/2})(R_q) = s^{H⊗H} Σ_k t^{k(k-1)/2} (t - t⁻¹)^k/[k]! E^k ⊗ F^k`, `t = s²`,
the R-element of `U_q(sl₂)` (`E^k = 0` on `ℂ^{n+1}` for `k > n`).
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eq. (7.17).
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
def rMatrixRep (n m : ℕ) : Matrix (Idx n × Idx m) (Idx n × Idx m) ℂ :=
  Matrix.diagonal (fun ab => ((s ^ (((n : ℤ) - 2 * (ab.1 : ℕ)) * ((m : ℤ) - 2 * (ab.2 : ℕ))) :
    ℂˣ) : ℂ)) * ∑ k ∈ range (n + 1), (((s ^ ((k : ℤ) * (k - 1)) : ℂˣ) : ℂ) *
      (((s ^ 2 : ℂˣ) : ℂ) - ((s ^ (-2 : ℤ) : ℂˣ) : ℂ)) ^ k / balancedFactorial (s ^ 2) k) •
        tensorRep s n m ((FreeAlgebra.ι ℂ Generator.E ^ k) ⊗ₜ (FreeAlgebra.ι ℂ Generator.F ^ k))

/-- The antipode `S_q` of `U_q(sl₂)`, an anti-homomorphism: `S_q(K) = K⁻¹`, `S_q(K⁻¹) = K`,
`S_q(E) = -EK⁻¹`, `S_q(F) = -KF` (Kassel's, matched to `Δ_q`).
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eq. (7.17).
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
def quantumAntipode : Words →ₐ[ℂ] Wordsᵐᵒᵖ :=
  FreeAlgebra.lift ℂ fun
    | .E => MulOpposite.op (-(FreeAlgebra.ι ℂ .E * FreeAlgebra.ι ℂ .Kinv))
    | .F => MulOpposite.op (-(FreeAlgebra.ι ℂ .K * FreeAlgebra.ι ℂ .F))
    | .K => MulOpposite.op (FreeAlgebra.ι ℂ .Kinv)
    | .Kinv => MulOpposite.op (FreeAlgebra.ι ℂ .K)

variable {s p} in
/-- `S` is the antipode of `U_q^T(sl₂)`, the same as on `U_q(sl₂)` (7.17): `S(mk x) = mk(S_q x)`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eq. (7.17).
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
def IsAntipode (S : truncatedSl2 s p →ₐ[ℂ] (truncatedSl2 s p)ᵐᵒᵖ) : Prop :=
  ∀ x : Words, S (mk s p x) = MulOpposite.op (mk s p (quantumAntipode x).unop)

variable {s p} in
/-- `R ∈ G ⊗ G` is the R-element `R = R_q Δ(e)` of `U_q^T(sl₂)` (7.17), on every `τ^I ⊗ τ^J`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eq. (7.17).
Catalogue: qt-con-the-r-element-of-u-q-t-sl-2-u-q-t-sl-2. -/
def IsRMatrix (D : FusionCoproduct s p) (R : truncatedSl2 s p ⊗[ℂ] truncatedSl2 s p) : Prop :=
  ∀ n m : Fin (p - 1), pairRep s p n m R = rMatrixRep s n m * pairRep s p n m (D.comul 1)

/-- `τ^I ⊗ τ^J ⊗ τ^K` on `G^{⊗3} = G ⊗ (G ⊗ G)`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eq. (7.16).
Catalogue: qt-con-6j-symbol-realization-of-the-quantum-group-associator. -/
def tripleRep (n m l : Fin (p - 1)) :
    truncatedSl2 s p ⊗[ℂ] (truncatedSl2 s p ⊗[ℂ] truncatedSl2 s p) →ₐ[ℂ]
      Matrix (Idx n × (Idx m × Idx l)) (Idx n × (Idx m × Idx l)) ℂ :=
  (kron _ _).comp (Algebra.TensorProduct.map (rep s p n) (pairRep s p m l))

/-- The `6j`-symbol `{K J P; I L Q}_q` of (7.16) in colours: the coefficient of the `Q`-tree in
the `P`-tree, `Tet · Δ_Q / (θ(I,J,Q) θ(Q,K,L))` (Kauffman–Lins), at `t = s²`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eq. (7.16).
Catalogue: qt-con-6j-symbol-realization-of-the-quantum-group-associator. -/
def recouplingCoeff (I J K L P Q : ℕ) : ℂ :=
  tetrahedralCoefficient (s ^ 2) P J K Q L I * colorWeight (s ^ 2) Q /
    (trihedralCoefficient (s ^ 2) I J Q * trihedralCoefficient (s ^ 2) Q K L)

variable {s p} in
/-- `φ` is the re-associator of `U_q^T(sl₂)`: `φ = (id⊗Δ)Δ(e) φ` and (7.16),
`C(IP|L) C(JK|P)₂₃ φ^{IJK} = Σ_Q {K J P; I L Q}_q C(QK|L) C(IJ|Q)₁₂` over physical `Q`.
See more: alekseev-grosse-schomerus-i, §7.1, unnumbered, eq. (7.16).
Catalogue: qt-con-6j-symbol-realization-of-the-quantum-group-associator. -/
def IsSixJAssociator (D : FusionCoproduct s p)
    (φ : truncatedSl2 s p ⊗[ℂ] (truncatedSl2 s p ⊗[ℂ] truncatedSl2 s p)) : Prop :=
  TensorProduct.map LinearMap.id (D.comul : truncatedSl2 s p →ₗ[ℂ] _) (D.comul 1) * φ = φ ∧
    ∀ I J K L P : Fin (p - 1), P ∈ fusionChannels p J K → L ∈ fusionChannels p I P →
      D.cgProj I P L * ((1 : Matrix (Idx I) (Idx I) ℂ) ⊗ₖ D.cgProj J K P) * tripleRep s p I J K φ =
        ∑ Q ∈ (fusionChannels p I J).filter (L ∈ fusionChannels p · K),
          recouplingCoeff s I J K L P Q • (D.cgProj Q K L * (D.cgProj I J Q ⊗ₖ
            (1 : Matrix (Idx K) (Idx K) ℂ))).submatrix id (Equiv.prodAssoc _ _ _).symm

end TruncatedSl2

end QuantumGroup
