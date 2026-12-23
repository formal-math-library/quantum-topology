/-
The Drinfeld double of the quantum Borel subalgebra of `U_q(sl_(n+1))`, by generators.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The Drinfeld double of a quantum Borel subalgebra of type `A`

The Drinfeld double `D_q(𝔟)` of the quantum Borel subalgebra of `U_q(sl_(n+1))` has generators
`E i`, `F i` and two invertible families `K i`, `K' i`, and `U_q(sl_(n+1))` is its quotient by
`K i K' i = 1`.  The generators are normalised by `[E i, F i] = (q - q⁻¹) (K i - K' i)`.

## Main definitions

* `QuantumGroup.BorelDouble k q n`: the algebra, with its generators.
* `QuantumGroup.UqSlSucc k q n`: `U_q(sl_(n+1))`, with the quotient map
  `QuantumGroup.BorelDouble.toUq`.
* `QuantumGroup.intervalRootVectorE`, `QuantumGroup.intervalRootVectorF`: the root vectors of
  the normal ordering
  `α₁ ≺ α₁ + α₂ ≺ ⋯ ≺ α₁ + ⋯ + α_n ≺ α₂ ≺ ⋯ ≺ α_n`.
-/

namespace QuantumGroup

variable (k : Type*) [Field k] (q : kˣ) (n : ℕ)

/-- The names of the generators of `D_q(𝔟)`: `E i`, `F i`, `K i`, `(K i)⁻¹`, `K' i` and
`(K' i)⁻¹`.

See more: schrader-shapiro-cluster-realization-u p.9
Convention: the `K i` and `K' i` are invertible, as the antipode of p.9 requires, so each inverse has a symbol of its own and the relations say that it is the inverse; the page lists only `E i`, `F i`, `K i`, `K' i`. -/
inductive BorelDouble.Gen : Type
  /-- The generator `E i`. -/
  | E (i : Fin n)
  /-- The generator `F i`. -/
  | F (i : Fin n)
  /-- The generator `K i`. -/
  | K (i : Fin n)
  /-- The inverse of `K i`. -/
  | Kinv (i : Fin n)
  /-- The generator `K' i`. -/
  | K' (i : Fin n)
  /-- The inverse of `K' i`. -/
  | K'inv (i : Fin n)

/-- The defining relations of `D_q(𝔟)`: `Rel k q n a b` says that `a = b` is one of them.

See more: schrader-shapiro-cluster-realization-u p.9
Convention: those of p.9, `[E i, F i] = (q - q⁻¹) (K i - K' i)`, with the two inverse laws for each of `K i`, `K' i` (invertible by the antipode of p.9) and `K' i K' j = K' j K' i`, which holds in the double of a Borel subalgebra and which the page does not print. -/
inductive BorelDouble.Rel :
    FreeAlgebra k (BorelDouble.Gen n) → FreeAlgebra k (BorelDouble.Gen n) → Prop
  /-- `K i * (K i)⁻¹ = 1`. -/
  | K_Kinv (i) : Rel (FreeAlgebra.ι k (.K i) * FreeAlgebra.ι k (.Kinv i)) 1
  /-- `(K i)⁻¹ * K i = 1`. -/
  | Kinv_K (i) : Rel (FreeAlgebra.ι k (.Kinv i) * FreeAlgebra.ι k (.K i)) 1
  /-- `K' i * (K' i)⁻¹ = 1`. -/
  | K'_K'inv (i) : Rel (FreeAlgebra.ι k (.K' i) * FreeAlgebra.ι k (.K'inv i)) 1
  /-- `(K' i)⁻¹ * K' i = 1`. -/
  | K'inv_K' (i) : Rel (FreeAlgebra.ι k (.K'inv i) * FreeAlgebra.ι k (.K' i)) 1
  /-- The `K i` commute. -/
  | K_K (i j) : Rel (FreeAlgebra.ι k (.K i) * FreeAlgebra.ι k (.K j))
      (FreeAlgebra.ι k (.K j) * FreeAlgebra.ι k (.K i))
  /-- The `K' i` commute. -/
  | K'_K' (i j) : Rel (FreeAlgebra.ι k (.K' i) * FreeAlgebra.ι k (.K' j))
      (FreeAlgebra.ι k (.K' j) * FreeAlgebra.ι k (.K' i))
  /-- The `K i` commute with the `K' j`. -/
  | K_K' (i j) : Rel (FreeAlgebra.ι k (.K i) * FreeAlgebra.ι k (.K' j))
      (FreeAlgebra.ι k (.K' j) * FreeAlgebra.ι k (.K i))
  /-- `K i * E j = q ^ a i j * (E j * K i)`. -/
  | K_E (i j) : Rel (FreeAlgebra.ι k (.K i) * FreeAlgebra.ι k (.E j))
      (((q ^ CartanMatrix.A n i j : kˣ) : k) • (FreeAlgebra.ι k (.E j) * FreeAlgebra.ι k (.K i)))
  /-- `K i * F j = q ^ (- a i j) * (F j * K i)`. -/
  | K_F (i j) : Rel (FreeAlgebra.ι k (.K i) * FreeAlgebra.ι k (.F j))
      (((q ^ (-CartanMatrix.A n i j) : kˣ) : k) •
        (FreeAlgebra.ι k (.F j) * FreeAlgebra.ι k (.K i)))
  /-- `K' i * E j = q ^ (- a i j) * (E j * K' i)`. -/
  | K'_E (i j) : Rel (FreeAlgebra.ι k (.K' i) * FreeAlgebra.ι k (.E j))
      (((q ^ (-CartanMatrix.A n i j) : kˣ) : k) •
        (FreeAlgebra.ι k (.E j) * FreeAlgebra.ι k (.K' i)))
  /-- `K' i * F j = q ^ a i j * (F j * K' i)`. -/
  | K'_F (i j) : Rel (FreeAlgebra.ι k (.K' i) * FreeAlgebra.ι k (.F j))
      (((q ^ CartanMatrix.A n i j : kˣ) : k) • (FreeAlgebra.ι k (.F j) * FreeAlgebra.ι k (.K' i)))
  /-- `E i * F i - F i * E i = (q - q⁻¹) * (K i - K' i)`. -/
  | E_F (i) : Rel (FreeAlgebra.ι k (.E i) * FreeAlgebra.ι k (.F i) -
        FreeAlgebra.ι k (.F i) * FreeAlgebra.ι k (.E i))
      (((q : k) - (q⁻¹ : kˣ)) • (FreeAlgebra.ι k (.K i) - FreeAlgebra.ι k (.K' i)))
  /-- `E i * F j = F j * E i` for `i ≠ j`. -/
  | E_F_ne (i j) (h : i ≠ j) : Rel (FreeAlgebra.ι k (.E i) * FreeAlgebra.ι k (.F j))
      (FreeAlgebra.ι k (.F j) * FreeAlgebra.ι k (.E i))
  /-- The quantum Serre relation of the `E`s of two neighbours. -/
  | serre_E (i j) (h : CartanMatrix.A n i j = -1) :
      Rel (FreeAlgebra.ι k (.E i) ^ 2 * FreeAlgebra.ι k (.E j) +
          FreeAlgebra.ι k (.E j) * FreeAlgebra.ι k (.E i) ^ 2)
        (((q : k) + (q⁻¹ : kˣ)) •
          (FreeAlgebra.ι k (.E i) * FreeAlgebra.ι k (.E j) * FreeAlgebra.ι k (.E i)))
  /-- The quantum Serre relation of the `F`s of two neighbours. -/
  | serre_F (i j) (h : CartanMatrix.A n i j = -1) :
      Rel (FreeAlgebra.ι k (.F i) ^ 2 * FreeAlgebra.ι k (.F j) +
          FreeAlgebra.ι k (.F j) * FreeAlgebra.ι k (.F i) ^ 2)
        (((q : k) + (q⁻¹ : kˣ)) •
          (FreeAlgebra.ι k (.F i) * FreeAlgebra.ι k (.F j) * FreeAlgebra.ι k (.F i)))
  /-- The `E`s of two nodes that are not neighbours commute. -/
  | comm_E (i j) (h : CartanMatrix.A n i j = 0) :
      Rel (FreeAlgebra.ι k (.E i) * FreeAlgebra.ι k (.E j))
        (FreeAlgebra.ι k (.E j) * FreeAlgebra.ι k (.E i))
  /-- The `F`s of two nodes that are not neighbours commute. -/
  | comm_F (i j) (h : CartanMatrix.A n i j = 0) :
      Rel (FreeAlgebra.ι k (.F i) * FreeAlgebra.ι k (.F j))
        (FreeAlgebra.ι k (.F j) * FreeAlgebra.ι k (.F i))

/-- The Drinfeld double `D_q(𝔟)` of the quantum Borel subalgebra of `U_q(sl_(n+1))`: the
`k`-algebra with generators `E i`, `F i`, `(K i)^(±1)`, `(K' i)^(±1)` for the nodes `i` of `A_n`,
where all `K`s and `K'`s commute, `K i E j = q^(a i j) E j K i`, `K i F j = q^(-a i j) F j K i`,
`K' i E j = q^(-a i j) E j K' i`, `K' i F j = q^(a i j) F j K' i`,
`[E i, F j] = δ i j (q - q⁻¹) (K i - K' i)`, and the quantum Serre relations hold among the `E`s
and among the `F`s.

See more: schrader-shapiro-cluster-realization-u p.9
Convention: generators and relations of p.9, over any field with a unit `q` in the place of the formal `q`; the `K i`, `K' i` are invertible, as the antipode of p.9 requires, and the `K' i` commute, as in the double of a Borel subalgebra. -/
def BorelDouble : Type _ :=
  RingQuot (BorelDouble.Rel k q n)
deriving Ring, Algebra k

namespace BorelDouble

/-- The quotient map from the free algebra on the generators. -/
noncomputable def mk : FreeAlgebra k (Gen n) →ₐ[k] BorelDouble k q n :=
  RingQuot.mkAlgHom k (Rel k q n)

/-- The generator `E i` of `D_q(𝔟)`, written with a hat on p.13.

See more: schrader-shapiro-cluster-realization-u p.9; schrader-shapiro-cluster-realization-u p.13 -/
noncomputable def E (i : Fin n) : BorelDouble k q n := mk k q n (FreeAlgebra.ι k (.E i))

/-- The generator `F i` of `D_q(𝔟)`, written with a hat on p.13.

See more: schrader-shapiro-cluster-realization-u p.9; schrader-shapiro-cluster-realization-u p.13 -/
noncomputable def F (i : Fin n) : BorelDouble k q n := mk k q n (FreeAlgebra.ι k (.F i))

/-- The generator `K i` of `D_q(𝔟)`.

See more: schrader-shapiro-cluster-realization-u p.9 -/
noncomputable def K (i : Fin n) : BorelDouble k q n := mk k q n (FreeAlgebra.ι k (.K i))

/-- The inverse of the generator `K i` of `D_q(𝔟)`. -/
noncomputable def Kinv (i : Fin n) : BorelDouble k q n := mk k q n (FreeAlgebra.ι k (.Kinv i))

/-- The generator `K' i` of `D_q(𝔟)`.

See more: schrader-shapiro-cluster-realization-u p.9 -/
noncomputable def K' (i : Fin n) : BorelDouble k q n := mk k q n (FreeAlgebra.ι k (.K' i))

/-- The inverse of the generator `K' i` of `D_q(𝔟)`. -/
noncomputable def K'inv (i : Fin n) : BorelDouble k q n := mk k q n (FreeAlgebra.ι k (.K'inv i))

end BorelDouble

noncomputable section

/-- The quantum group `U_q(sl_(n+1))`: the quotient of `D_q(𝔟)` by `K i K' i = 1` for every
node `i`.

See more: schrader-shapiro-cluster-realization-u p.10 -/
def UqSlSucc : Type _ :=
  RingQuot fun a b : BorelDouble k q n =>
    ∃ i, a = BorelDouble.K k q n i * BorelDouble.K' k q n i ∧ b = 1
deriving Ring, Algebra k

/-- The quotient map from `D_q(𝔟)` onto `U_q(sl_(n+1))`.

See more: schrader-shapiro-cluster-realization-u p.10 -/
def BorelDouble.toUq : BorelDouble k q n →ₐ[k] UqSlSucc k q n :=
  RingQuot.mkAlgHom k _

end

variable {k} {A : Type*} [Ring A] [Algebra k A] {n}

/-- The root vector `E_(α_i + ⋯ + α_j)` made from elements `E i, …, E j` of an algebra, for
`i ≤ j`: `E_(α_i) = E i` and `E_(α + α_(l+1)) = (E_α E_(l+1) - q E_(l+1) E_α) / (q - q⁻¹)` for
`α = α_i + ⋯ + α_l`.

See more: schrader-shapiro-cluster-realization-u p.10; schrader-shapiro-cluster-realization-u p.27
Convention: the page's formula along p.27's normal ordering, the last simple root split off (in `D_q(𝔟)` every splitting gives the same element); for `j ≤ i` the value is `E i`; `q - q⁻¹ ≠ 0` as the page's `q` is formal, and by default a division by `0` gives `0`. -/
def intervalRootVectorE (q : kˣ) (E : Fin n → A) (i j : Fin n) : A :=
  (((List.finRange n).filter fun l => i < l ∧ l ≤ j).map E).foldl
    (fun r x => ((q : k) - (q⁻¹ : kˣ))⁻¹ • (r * x - (q : k) • (x * r))) (E i)

/-- The root vector `F_(α_i + ⋯ + α_j)` made from elements `F i, …, F j` of an algebra, for
`i ≤ j`: `F_(α_i) = F i` and `F_(α + α_(l+1)) = (F_(l+1) F_α - q⁻¹ F_α F_(l+1)) / (q - q⁻¹)` for
`α = α_i + ⋯ + α_l`.

See more: schrader-shapiro-cluster-realization-u p.10; schrader-shapiro-cluster-realization-u p.27
Convention: the page's formula along p.27's normal ordering, the last simple root split off (in `D_q(𝔟)` every splitting gives the same element); for `j ≤ i` the value is `F i`; `q - q⁻¹ ≠ 0` as the page's `q` is formal, and by default a division by `0` gives `0`. -/
def intervalRootVectorF (q : kˣ) (F : Fin n → A) (i j : Fin n) : A :=
  (((List.finRange n).filter fun l => i < l ∧ l ≤ j).map F).foldl
    (fun r x => ((q : k) - (q⁻¹ : kˣ))⁻¹ • (x * r - ((q⁻¹ : kˣ) : k) • (r * x))) (F i)

end QuantumGroup
