/-
The Drinfeld–Jimbo relations in an algebra, and the quantum adjoint action on it.
-/
import Canon.QuantumGroup.Basic

/-!
# The quantum adjoint action of Chevalley generators

Let `A` be an algebra over a field `k` and `q` a unit of `k`. Elements `E i`, `F i` and units `K i`
of `A` that satisfy the Drinfeld–Jimbo relations act on `A` by the quantum adjoint action. It is the
action `x ▷ y = ∑ x₁ * y * S x₂` for the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`,
`Δ K = K ⊗ K`, and it is given by formulas in `A` alone.

## Main definitions

* `Published2.QuantumAdjoint.ChevalleyRelations q C E F K`: the relations.
* `Published2.QuantumAdjoint.adE k E K`, `Published2.QuantumAdjoint.adF k F K`: the quantum adjoint
  action of a raising and of a lowering generator.
* `Published2.QuantumAdjoint.weightSpace q R K μ`: the elements of weight `μ` for the adjoint action
  of the units `K i`, which is conjugation.
-/

namespace Published2.QuantumAdjoint

open QuantumGroup

variable {I : Type*} {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- The elements `E i`, `F i` and the units `K i` of an algebra satisfy the *Drinfeld–Jimbo
relations* for the Cartan datum `C` with Cartan matrix `a` and symmetrizers `d`, and for the
parameter `q`, with `q_i = q ^ d i`:

* the `K i` commute;
* `K i * E j * (K i)⁻¹ = q_i ^ a i j • E j` and `K i * F j * (K i)⁻¹ = q_i ^ (-a i j) • F j`;
* `E i * F i - F i * E i = (q_i - q_i⁻¹)⁻¹ • (K i - (K i)⁻¹)`, and `E i` commutes with `F j` for
  `i ≠ j`;
* for `i ≠ j` and `n = 1 - a i j` the quantum Serre relation
  `∑_l (-1) ^ l * [n choose l]_(q_i) • (E i ^ (n - l) * E j * E i ^ l) = 0`, and the same relation
  for `F i` and `F j`.

See more: kolb-quantum-symmetric-kac p.14 ; egno-tensor-categories p.120
Convention: the scalar `(q_i - q_i⁻¹)⁻¹` is `0` if `q_i ^ 2 = 1`, a case that the sources exclude; the quantum Serre relations of Etingof–Gelaki–Nikshych–Ostrik are multiplied by the quantum factorial of `n`, so that their coefficients are Gaussian binomials. -/
structure ChevalleyRelations (q : kˣ) (C : CartanDatum I) (E F : I → A) (K : I → Aˣ) : Prop where
  /-- The `K i` commute. -/
  K_mul_K : ∀ i j, K i * K j = K j * K i
  /-- `E j` has the weight `α_j`. -/
  K_mul_E : ∀ i j, (K i : A) * E j * ↑(K i)⁻¹ = (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) • E j
  /-- `F j` has the weight `-α_j`. -/
  K_mul_F : ∀ i j, (K i : A) * F j * ↑(K i)⁻¹ = (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) • F j
  /-- The commutator of `E i` and `F i`. -/
  E_mul_F_self : ∀ i, E i * F i - F i * E i =
    (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ • ((K i : A) - ↑(K i)⁻¹)
  /-- `E i` and `F j` commute for `i ≠ j`. -/
  E_mul_F : ∀ i j, i ≠ j → E i * F j = F j * E i
  /-- The quantum Serre relations of the `E i`. -/
  qSerre_E : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (E i) (E j) = 0
  /-- The quantum Serre relations of the `F i`. -/
  qSerre_F : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (F i) (F j) = 0

variable (k) in
/-- The *quantum adjoint action* of a raising generator `E` with the group-like element `K` on an
algebra: the linear map `y ↦ (E * y - y * E) * K⁻¹`. In a Hopf algebra with `Δ K = K ⊗ K` and
`Δ E = E ⊗ K + 1 ⊗ E` it is the adjoint action `y ↦ ∑ E₁ * y * S E₂` of `E`.

See more: kolb-quantum-symmetric-kac p.15 ; egno-tensor-categories p.120
Convention: the left adjoint action for the coproduct `Δ E = E ⊗ K + 1 ⊗ E` of Etingof–Gelaki–Nikshych–Ostrik, which is that of the library's `U_q(𝔤)`; for Kolb's coproduct `E ⊗ 1 + K ⊗ E` the formula is `E * y - K * y * K⁻¹ * E`. -/
def adE (E : A) (K : Aˣ) : A →ₗ[k] A where
  toFun y := (E * y - y * E) * ↑K⁻¹
  map_add' y z := by rw [mul_add, add_mul, add_sub_add_comm, add_mul]
  map_smul' c y := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc, RingHom.id_apply]

variable (k) in
/-- The *quantum adjoint action* of a lowering generator `F` with the group-like element `K` on an
algebra: the linear map `y ↦ F * y - K⁻¹ * y * K * F`. In a Hopf algebra with `Δ K = K ⊗ K` and
`Δ F = F ⊗ 1 + K⁻¹ ⊗ F` it is the adjoint action `y ↦ ∑ F₁ * y * S F₂` of `F`.

See more: kolb-quantum-symmetric-kac p.15 ; egno-tensor-categories p.120
Convention: the left adjoint action for the coproduct `Δ F = F ⊗ 1 + K⁻¹ ⊗ F` of Etingof–Gelaki–Nikshych–Ostrik, which is that of the library's `U_q(𝔤)`; for Kolb's coproduct `F ⊗ K⁻¹ + 1 ⊗ F` the formula is `(F * y - y * F) * K`. -/
def adF (F : A) (K : Aˣ) : A →ₗ[k] A where
  toFun y := F * y - ↑K⁻¹ * y * K * F
  map_add' y z := by rw [mul_add, mul_add, add_mul, add_mul, add_sub_add_comm]
  map_smul' c y := by
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← smul_sub, RingHom.id_apply]

/-- The *weight space* of weight `μ` of an algebra for the adjoint action of the units `K i`: the
elements `y` with `K i * y * (K i)⁻¹ = q ^ (α_i, μ) • y` for every `i`. The weight `μ` is an element
of the lattice of `R`, such as the root lattice or the weight lattice, and `(α_i, μ)` is its pairing
with the `i`-th simple root, so that the scalar is `q_i ^ ⟨μ, α_i^∨⟩` for `q_i = q ^ d i`. For the
generators `K i` of a quantum group and `μ` in the root lattice these are the homogeneous parts of
the grading by the root lattice.

See more: kolb-quantum-symmetric-kac p.15 -/
def weightSpace {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (q : kˣ) (R : LatticeDatum C Λ)
    (K : I → Aˣ) (μ : Λ) : Submodule k A where
  carrier := {y | ∀ i, (K i : A) * y * ↑(K i)⁻¹ = ((q ^ R.pairing i μ : kˣ) : k) • y}
  add_mem' hy hz i := by rw [mul_add, add_mul, hy i, hz i, smul_add]
  zero_mem' i := by rw [mul_zero, zero_mul, smul_zero]
  smul_mem' c y hy i := by rw [mul_smul_comm, smul_mul_assoc, hy i, smul_comm]

end Published2.QuantumAdjoint
