import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Canon.QuantumGroup.RootVector
import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace.Diagonal
import Canon.RingTheory.HopfAlgebra.Nichols.Basic
import Canon.RootSystem.ReducedWord
import Mathlib.Algebra.Free
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

noncomputable section

namespace Matrix

/-- A realization of the Cartan matrix `(aᵢⱼ)` over the abelian group `Γ`: elements `gᵢ ∈ Γ` and
characters `χᵢ ∈ Γ̂ = Hom(Γ, kˣ)` with `χᵢ(gⱼ)χⱼ(gᵢ) = χᵢ(gᵢ)^aᵢⱼ` for all `i, j`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 37, prose, formula (5.1).
Catalogue: rt-not-realization-condition-cartan-matrix-abelian-group. -/
structure CartanRealization {ι : Type*} (a : Matrix ι ι ℤ) (Γ k : Type*) [CommGroup Γ] [Field k] :
    Type _ where
  /-- The group elements `gᵢ`. -/ g : ι → Γ
  /-- The characters `χᵢ`. -/ χ : ι → Γ →* kˣ
  /-- (5.1). -/ realization : ∀ i j, χ i (g j) * χ j (g i) = χ i (g i) ^ a i j

variable {ι k : Type*} [Field k]

/-- The braiding matrix `qᵢⱼ = χⱼ(gᵢ)` of a realization: the Yetter–Drinfeld module over `k[Γ]`
with basis `xᵢ ∈ V_{gᵢ}^{χᵢ}` has braiding `c(xᵢ ⊗ xⱼ) = gᵢ·xⱼ ⊗ xᵢ = qᵢⱼ xⱼ ⊗ xᵢ`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 37, prose, formula (5.1).
Catalogue: rt-not-realization-condition-cartan-matrix-abelian-group. -/
def CartanRealization.braidingMatrix {a : Matrix ι ι ℤ} {Γ : Type*} [CommGroup Γ]
    (D : a.CartanRealization Γ k) : Matrix ι ι k :=
  of fun i j => (D.χ j (D.g i) : k)

/-- `(qᵢⱼ)`, of Cartan type with Cartan matrix `(aᵢⱼ)`, is of DJ type: there are integers `dᵢ > 0`
with `dᵢaᵢⱼ = dⱼaⱼᵢ` and `v ∈ kˣ`, not a root of unity, with `qᵢⱼ = v^(dᵢaᵢⱼ)`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 5.14.
Catalogue: rt-def-drinfeld-jimbo-type-braiding. -/
def IsDrinfeldJimboType (q : Matrix ι ι k) (a : Matrix ι ι ℤ) : Prop :=
  q.IsCartanTypeWith a ∧ ∃ (d : ι → ℕ) (v : kˣ), (∀ i, 0 < d i) ∧
    (∀ i j, d i * a i j = d j * a j i) ∧ ¬IsOfFinOrder v ∧ ∀ i j, q i j = ↑(v ^ (d i * a i j))

/-- `(qᵢⱼ)`, of Cartan type with Cartan matrix `(aᵢⱼ)`, is of FL type: there are `dᵢ > 0` with
`dᵢaᵢⱼ = dⱼaⱼᵢ` and a root of unity `v ∈ kˣ` with `qᵢⱼ = v^(dᵢaᵢⱼ)`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 4.5.
Catalogue: rt-def-frobenius-lusztig-type-braiding. -/
def IsFrobeniusLusztigType (q : Matrix ι ι k) (a : Matrix ι ι ℤ) : Prop :=
  q.IsCartanTypeWith a ∧ ∃ (d : ι → ℕ) (v : kˣ), (∀ i, 0 < d i) ∧
    (∀ i j, d i * a i j = d j * a j i) ∧ IsOfFinOrder v ∧ ∀ i j, q i j = ↑(v ^ (d i * a i j))

/-- `(qᵢⱼ)`, of Cartan type with Cartan matrix `(aᵢⱼ)`, is locally of FL type: every principal
`2 × 2` submatrix (`i ≠ j`) is of FL type.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 4.5.
Catalogue: rt-def-frobenius-lusztig-type-braiding. -/
def IsLocallyFrobeniusLusztigType (q : Matrix ι ι k) (a : Matrix ι ι ℤ) : Prop :=
  q.IsCartanTypeWith a ∧ ∀ i j, i ≠ j →
    (q.submatrix ![i, j] ![i, j]).IsFrobeniusLusztigType (a.submatrix ![i, j] ![i, j])

/-- The bicharacter `χ(β, γ) = ∏ᵢ ∏ⱼ qᵢⱼ^(βᵢγⱼ)` on `ℕ^ι`: for `u, w ∈ T(V)` homogeneous of degrees
`β, γ` and a diagonal braiding, `c(u ⊗ w) = χ(β, γ) w ⊗ u`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 36, prose.
Catalogue: rt-con-root-vectors-tensor-algebra-general-braiding-finite-cartan-t. -/
def diagonalChar [Fintype ι] (q : Matrix ι ι k) (β γ : ι → ℕ) : k :=
  ∏ i, ∏ j, q i j ^ (β i * γ j)

end Matrix

namespace FreeMagma
variable {ι : Type*} [DecidableEq ι]

/-- The degree in `ℕ^ι` of a bracketing of simple root vectors: `deg xᵢ = αᵢ`, additive.
See more: andruskiewitsch-schneider-pointed-hopf, p. 36, prose.
Catalogue: rt-con-root-vectors-tensor-algebra-general-braiding-finite-cartan-t. -/
def degree : FreeMagma ι → ι → ℕ
  | .of i => Pi.single i 1
  | .mul u w => u.degree + w.degree

/-- The iterated braided commutator of a bracketing in `x₁, …, x_θ ∈ A` for the diagonal braiding
`(qᵢⱼ)`: `xᵢ` for a letter and `[u, w]_c = uw − χ(deg u, deg w) wu` for a product.
See more: andruskiewitsch-schneider-pointed-hopf, p. 36, prose.
Catalogue: rt-con-root-vectors-tensor-algebra-general-braiding-finite-cartan-t. -/
def braidedBracket [Fintype ι] {k A : Type*} [Field k] [Ring A] [Algebra k A] (q : Matrix ι ι k)
    (x : ι → A) : FreeMagma ι → A
  | .of i => x i
  | .mul u w => braidedBracket q x u * braidedBracket q x w -
      q.diagonalChar u.degree w.degree • (braidedBracket q x w * braidedBracket q x u)

end FreeMagma

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]

/-- `B̂(V) = T(V)/(ad_c(xᵢ)^(1−aᵢⱼ)(xⱼ), i ≠ j)`, for `V` with basis `xᵢ`, diagonal braiding `(qᵢⱼ)`
and Cartan matrix `(aᵢⱼ)`: the quantum Serre relations (4.6).
See more: andruskiewitsch-schneider-pointed-hopf, p. 36, prose.
Catalogue: rt-con-hopf-algebra-b-hat-subalgebra-k-generated-n-i-th-powers-root. -/
abbrev QuantumSerreAlgebra {V : Type*} [AddCommGroup V] [Module k V] (q : Matrix ι ι k)
    (a : Matrix ι ι ℤ) (x : Module.Basis ι k V) :=
  RingQuot fun u v : TensorAlgebra k V => v = 0 ∧ ∃ i j, i ≠ j ∧
    u = ((FreeMagma.of i * ·)^[(1 - a i j).toNat] (FreeMagma.of j)).braidedBracket q
      fun l => TensorAlgebra.ι k (x l)

variable {J F M N : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M] [AddCommGroup N]
  [Module F N] {P : RootPairing J F M N} [P.IsCrystallographic]

/-- Lusztig's root vectors `X_α`, `α ∈ Φ⁺`, for the braiding `qᵢⱼ = v^(dᵢaᵢⱼ)`, where `v` is not a
root of unity, and for each of them a presentation as an iterated braided commutator in the simple
root vectors, up to a non-zero scalar.

`Φ⁺` is the set of positive roots `{j // b.IsPos j}` of a finite reduced crystallographic root
system with base `b`, simple roots `αᵢ = P.root (e.symm i)` and Cartan matrix
`aᵢⱼ = ⟨αⱼ, αᵢ^∨⟩`; `root α ∈ ℕ^ι` are the coordinates of `α` in the `αᵢ`. A reduced word
`ω₀ = s_{i₁} ⋯ s_{i_P}` of the longest element of the Weyl group is part of the data, and so `α` is
`s_{i₁} ⋯ s_{i_{r-1}} α_{i_r}` for one position `r`. There Lusztig's root vector is
`X_α = T_{i₁} ⋯ T_{i_{r-1}} E_{i_r}`, in the positive part `B(V)` of `U_v(𝔤)`
(`QuantumGroup.Uq.posRootVector`). The bracketing `word α` has degree `root α`, and
`scalar α · [word α]_c = X_α` for its value `[word α]_c` at `Xᵢ = Eᵢ`.
See more: andruskiewitsch-schneider-pointed-hopf, pp. 34-35, prose, [L1, L2].
Catalogue: rt-con-lusztig-root-vectors. -/
structure LusztigRootVectors [Finite J] [P.IsRootSystem] [P.IsReduced] (q : Matrix ι ι k)
    (a : Matrix ι ι ℤ) (b : P.Base) (e : b.support ≃ ι) where
  /-- `aᵢⱼ = ⟨αⱼ, αᵢ^∨⟩`. -/ cartanMatrix_eq : ∀ i j, b.cartanMatrix (e.symm j) (e.symm i) = a i j
  /-- Numbers `dᵢ > 0` with `dᵢaᵢⱼ = dⱼaⱼᵢ`, together with a Cartan matrix, -/
  datum : QuantumGroup.CartanDatum ι
  /-- which is `(aᵢⱼ)`. -/ datum_cartan : datum.cartan = a
  /-- The parameter `v ∈ kˣ` -/ parameter : kˣ
  /-- is not a root of unity, -/ not_isOfFinOrder_parameter : ¬IsOfFinOrder parameter
  /-- and `qᵢⱼ = v^(dᵢaᵢⱼ)`. -/ braiding_eq : ∀ i j, q i j = ↑(parameter ^ datum.pairing i j)
  /-- The coordinates `root α ∈ ℕ^ι` of `α ∈ Φ⁺`. -/ root : {j // b.IsPos j} → ι → ℕ
  /-- `α = ∑ᵢ (root α)ᵢ αᵢ`. -/ root_eq_sum :
    ∀ α, P.root α.1 = ∑ i, root α i • P.root (e.symm i)
  /-- The word `i₁, …, i_P` -/ longestWord : List ι
  /-- is a reduced word of the longest element `ω₀`. -/
  isLongestWord : datum.IsLongestWord longestWord
  /-- The bracketing presenting `X_α`. -/ word : {j // b.IsPos j} → FreeMagma ι
  /-- The scalar `X_α / [word α]_c`. -/ scalar : {j // b.IsPos j} → kˣ
  /-- `deg(word α) = α`. -/ degree_word : ∀ α, (word α).degree = root α
  /-- `scalar α · [word α]_c` is Lusztig's root vector at the position `r` with
  `s_{i₁} ⋯ s_{i_{r-1}} α_{i_r} = α`. -/ smul_braidedBracket_word : ∀ α, ∃ r,
    (∀ i, datum.wordRoot longestWord r i = root α i) ∧ (scalar α : k) • (word α).braidedBracket q
        (QuantumGroup.Uq.E k parameter (QuantumGroup.RootDatum.rootLattice datum)) =
      QuantumGroup.Uq.posRootVector k parameter datum longestWord r

namespace LusztigRootVectors
variable [Finite J] [P.IsRootSystem] [P.IsReduced] {q : Matrix ι ι k} {a : Matrix ι ι ℤ}
  {b : P.Base} {e : b.support ≃ ι}

/-- The braiding is of DJ type. -/
theorem isDrinfeldJimboType (L : LusztigRootVectors q a b e) : q.IsDrinfeldJimboType a := by
  obtain ⟨-, C, rfl, v, hv, hq, -⟩ := L
  have hdiag (i : ι) : q i i = ↑(v ^ (2 * C.d i)) := by
    rw [hq, QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm, ← zpow_natCast]; rfl
  have hfin (i : ι) : ¬IsOfFinOrder (q i i) := by
    rw [hdiag, Units.isOfFinOrder_val]
    exact fun h => hv (h.of_pow (mul_ne_zero two_ne_zero (C.d_pos i).ne'))
  refine ⟨⟨fun i h => hfin i (h ▸ .one), C.cartan_diag, C.cartan_nonpos,
    fun i j _ => .inl (orderOf_eq_zero (hfin i)), fun i j => ?_⟩, C.d, v, C.d_pos, C.symm, hv, hq⟩
  rw [hq, hq, hdiag, ← Units.val_mul, ← zpow_add, ← Units.val_zpow_eq_zpow_val, ← zpow_natCast,
    ← zpow_mul, QuantumGroup.CartanDatum.pairing, QuantumGroup.CartanDatum.pairing, ← C.symm i j]
  congr 2
  push_cast
  ring

/-- The root vector `X_α = scalar α · [word α]_c` in an algebra `A` (`B(V) ≅ U_q⁺(𝔤)`) with simple
root vectors `Xᵢ`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 35, prose, [L1, L2].
Catalogue: rt-con-lusztig-root-vectors. -/
def vector {A : Type*} [Ring A] [Algebra k A] (L : LusztigRootVectors q a b e) (X : ι → A)
    (α : {j // b.IsPos j}) : A :=
  (L.scalar α : k) • (L.word α).braidedBracket q X

/-- The root vector `x_α ∈ T(V)` of a braided vector space with basis `xᵢ` and diagonal braiding
`(q'ᵢⱼ)` of finite Cartan type: the bracketing of Lusztig's `X_α`, in the `xᵢ` and for `q'`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 36, prose.
Catalogue: rt-con-root-vectors-tensor-algebra-general-braiding-finite-cartan-t. -/
def tensorRootVector {V : Type*} [AddCommGroup V] [Module k V] (L : LusztigRootVectors q a b e)
    (q' : Matrix ι ι k) (x : Module.Basis ι k V) (α : {j // b.IsPos j}) : TensorAlgebra k V :=
  (L.word α).braidedBracket q' fun i => TensorAlgebra.ι k (x i)

end LusztigRootVectors

/-- `K(V) ⊆ B̂(V)`: the subalgebra generated by `x_α^(N_α)`, `α ∈ Φ⁺`, for the root vectors
`x_α ∈ T(V)` built from Lusztig's, with `N_α = ord(χ(α, α))`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 36, prose.
Catalogue: rt-con-hopf-algebra-b-hat-subalgebra-k-generated-n-i-th-powers-root. -/
def QuantumSerreAlgebra.rootPowerSubalgebra [Finite J] [P.IsRootSystem] [P.IsReduced] {V : Type*}
    [AddCommGroup V] [Module k V]
    {q₀ : Matrix ι ι k} {a : Matrix ι ι ℤ} {b : P.Base} {e : b.support ≃ ι}
    (L : LusztigRootVectors q₀ a b e) (q : Matrix ι ι k)
    (x : Module.Basis ι k V) : Subalgebra k (QuantumSerreAlgebra q a x) :=
  Algebra.adjoin k (Set.range fun α => RingQuot.mkAlgHom k _ (L.tensorRootVector q x α) ^
    orderOf (q.diagonalChar (L.root α) (L.root α)))

/-- A positive datum of finite Cartan type: a free abelian group `Γ` of finite rank, a
matrix `(aᵢⱼ)` (a generalized Cartan matrix with positive principal minors), a realization
`(gᵢ, χᵢ)` of it with `1 ≠ χᵢ(gᵢ) > 0`, and a linking datum `(λᵢⱼ)`: `λᵢⱼ = 0` unless `i < j`,
`i ≁ j` in the Dynkin diagram, `gᵢgⱼ ≠ 1` and `χᵢχⱼ = ε`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 5.15.
Catalogue: rt-def-positive-datum-finite-cartan-type. -/
structure PositiveDatum {θ : ℕ} (a : Matrix (Fin θ) (Fin θ) ℤ) (Γ k : Type*) [CommGroup Γ] [Field k]
    [PartialOrder k] [IsStrictOrderedRing k] extends a.CartanRealization Γ k where
  /-- `Γ` is free abelian, -/ free : Module.Free ℤ (Additive Γ)
  /-- of finite rank. -/ finite : Module.Finite ℤ (Additive Γ)
  /-- `(aᵢⱼ)` is a generalized Cartan matrix, -/ cartan : a.IsGeneralizedCartan
  /-- Finite type. -/ cartan_det_pos :
    ∀ s : Finset (Fin θ), 0 < (a.submatrix ((↑) : s → Fin θ) (↑)).det
  /-- `χᵢ(gᵢ) ≠ 1`. -/ ne_one : ∀ i, χ i (g i) ≠ 1
  /-- `χᵢ(gᵢ) > 0`. -/ pos : ∀ i, 0 < (χ i (g i) : k)
  /-- The linking datum `λᵢⱼ`. -/ linking : Fin θ → Fin θ → k
  /-- Its support. -/ linking_eq_zero : ∀ i j, ¬(i < j ∧
    ¬(SimpleGraph.fromRel fun i j => a i j ≠ 0).Reachable i j ∧ g i * g j ≠ 1 ∧ χ i * χ j = 1) →
    linking i j = 0

namespace PositiveDatum
variable {θ : ℕ} {a : Matrix (Fin θ) (Fin θ) ℤ} {Γ : Type*} [CommGroup Γ] [PartialOrder k]
  [IsStrictOrderedRing k]

/-- The relations of `U(D)` on the free algebra on `aᵢ` (`Sum.inl i`) and `h ∈ Γ` (`Sum.inr h`):
`h₁ = 1` and `hh' = (hh')` (the `h_l^±`); `haᵢ = χᵢ(h)aᵢh` (5.9); `ad_c(aᵢ)^(1−aᵢⱼ)(aⱼ) = 0` for
`i ≠ j`, `i ∼ j` (5.11); `aᵢaⱼ − χⱼ(gᵢ)aⱼaᵢ = λᵢⱼ(1 − gᵢgⱼ)` for `i < j`, `i ≁ j` (5.14).
See more: andruskiewitsch-schneider-pointed-hopf, p. 45, unnumbered, following Definition 5.15.
Catalogue: rt-con-hopf-algebra-u-attached-positive-datum-d. -/
def Rel (D : PositiveDatum a Γ k) (u v : FreeAlgebra k (Fin θ ⊕ Γ)) : Prop :=
  let A := fun i => FreeAlgebra.ι k (Sum.inl i : Fin θ ⊕ Γ)
  let h := fun g => FreeAlgebra.ι k (Sum.inr g : Fin θ ⊕ Γ)
  let r := (SimpleGraph.fromRel fun i j => a i j ≠ 0).Reachable
  (u = h 1 ∧ v = 1) ∨ (∃ g g', u = h g * h g' ∧ v = h (g * g')) ∨
    (∃ g i, u = h g * A i ∧ v = (D.χ i g : k) • (A i * h g)) ∨
    (∃ i j, i ≠ j ∧ r i j ∧ v = 0 ∧ u = ((FreeMagma.of i * ·)^[(1 - a i j).toNat]
      (FreeMagma.of j)).braidedBracket D.toCartanRealization.braidingMatrix A) ∨
    (∃ i j, i < j ∧ ¬r i j ∧ u = A i * A j - (D.χ j (D.g i) : k) • (A j * A i) ∧
      v = D.linking i j • (1 - h (D.g i * D.g j)))

/-- `U(D)`, generated by `aᵢ` and the group-likes `h ∈ Γ` subject to `Rel`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 45, unnumbered, following Definition 5.15.
Catalogue: rt-con-hopf-algebra-u-attached-positive-datum-d. -/
abbrev Enveloping (D : PositiveDatum a Γ k) := RingQuot D.Rel

end PositiveDatum
