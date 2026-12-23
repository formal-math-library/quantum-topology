import Canon.RepresentationTheory.QuantumGroup.SlTwo.Braided
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.PolynomialAlgebra

noncomputable section

open PowerSeries TensorProduct

universe u

namespace QuantumSl2

/-- A finite-dimensional representation of `U_h`: a left `U_h`-module, free of finite rank over
`ℚ[[h]]` (rank `0` allowed).
See more: habiro-unified-wrt, §5.1, p. 18.
Catalogue: qt-def-finite-dimensional-representation-of-a-quantum-group. -/
structure FinRep where
  /-- The underlying type. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModuleH : Module ℚ⟦X⟧ carrier]
  [isModule : Module Uh carrier]
  [isScalarTower : IsScalarTower ℚ⟦X⟧ Uh carrier]
  [isFree : Module.Free ℚ⟦X⟧ carrier]
  [isFinite : Module.Finite ℚ⟦X⟧ carrier]

attribute [instance] FinRep.isAddCommGroup FinRep.isModuleH FinRep.isModule
  FinRep.isScalarTower FinRep.isFree FinRep.isFinite

/-- A finite-dimensional representation coerces to its underlying type.
See more: habiro-unified-wrt, §5.1, p. 18.
Catalogue: qt-def-finite-dimensional-representation-of-a-quantum-group. -/
instance : CoeSort FinRep.{u} (Type u) := ⟨FinRep.carrier⟩

/-- `V` is irreducible: nonzero, and its only `h`-saturated `U_h`-submodules (those `W` with
`V/W` torsion-free) are `0` and `V`. The source uses ⸢irreducible⸣ without defining it; this
reading is chosen, not printed, since `hV` is a proper nonzero submodule of every nonzero `V` and
so no representation is a simple module. Under it members are exhibited at d = 0 and d = 1
(`trivialRep_mem_irreducibleClass_zero`, `exists_mem_irreducibleClass_one_hwv`); existence for
every d and uniqueness are stated results, not proved. Not claimed here: the
equivalence with simplicity of `V/hV`, or of `V ⊗ ℚ((h))` (stated results).
See more: habiro-unified-wrt, §1.4, unnumbered.
Catalogue: qt-def-irreducible-representations-of-u-q-sl2. -/
def FinRep.IsIrreducible (V : FinRep.{u}) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule Uh V, (∀ v : V, (X : ℚ⟦X⟧) • v ∈ W → v ∈ W) → W = ⊥ ∨ W = ⊤

/-- `V_d`: the set of all irreducible representations of rank `d + 1`. Not claimed here: that
the set is non-empty, or that any two of its members are isomorphic (which the source assumes);
that is the classification, a stated result. Regime: the source assumes that there is exactly
one such representation up to isomorphism; here every irreducible representation of rank `d + 1`
is a member; recovered by the classification of irreducible representations
(qt-ex-irreducible-representations-of-uq-sl2), a stated result.
The rank `d + 1` is read from §5.1, p. 18 (`V_n` of rank `n + 1`); p. 5 prints
⸢(n + 1)-dimensional⸣ for `V_d`; we follow p. 18. A check that the index is the highest weight
(a member of `irreducibleClass 1` carrying a highest weight vector of weight `1`) is the lemma
`exists_mem_irreducibleClass_one_hwv`.
See more: habiro-unified-wrt, §1.4, unnumbered.
See more: habiro-unified-wrt, §5.1, p. 18.
Catalogue: qt-def-irreducible-representations-of-u-q-sl2. -/
def irreducibleClass (d : ℕ) : Set FinRep.{u} :=
  {V | V.IsIrreducible ∧ Module.finrank ℚ⟦X⟧ V = d + 1}

/-- A highest weight vector `v₀ⁿ` of weight `n`: `E v₀ = 0`, `H v₀ = n v₀`, `U_h v₀ = V`. Wider
than the source, which takes `V = V_n`: `V` is any representation and `n` any weight. Not asked:
`v₀ ≠ 0`. It follows when `V ≠ 0`; the zero representation has the zero vector at every `n`.
Regime: the source assumes `V = V_n`, the irreducible representation of rank `n + 1`; here `V` is
any representation and `n` any weight; recovered by taking `V ∈ irreducibleClass n`.
See more: habiro-unified-wrt, §5.1, unnumbered (eqs. 5.1-5.3).
Catalogue: qt-con-weight-basis-of-an-irreducible-sl2-representation. -/
structure HighestWeightVector (V : FinRep.{u}) (n : ℕ) where
  /-- The vector `v₀ⁿ`. -/
  vec : V
  E_smul : (gen 0 .E : Uh) • vec = 0
  H_smul : (gen 0 .H : Uh) • vec = (n : ℚ⟦X⟧) • vec
  span_eq : Submodule.span Uh {vec} = ⊤

/-- The weight vectors `vᵢⁿ = F̃^{(i)} v₀ⁿ` for `0 ≤ i ≤ n` and `vᵢⁿ = 0` otherwise (the source's
convention, hence `i : ℤ`). Not claimed here: that `v₀ⁿ, …, vₙⁿ` is a basis of `V`, or the
formulas (5.1)-(5.3); both need `V` in the class `V_n` and are stated results. Regime: the source
assumes `V = V_n`, the irreducible representation of rank `n + 1`; here `v` is a highest weight
vector of any representation `V`; recovered by taking `V ∈ irreducibleClass n`.
See more: habiro-unified-wrt, §5.1, unnumbered (eqs. 5.1-5.3).
Catalogue: qt-con-weight-basis-of-an-irreducible-sl2-representation. -/
def HighestWeightVector.weightVector {V : FinRep.{u}} {n : ℕ} (v : HighestWeightVector V n)
    (i : ℤ) : V :=
  if 0 ≤ i ∧ i ≤ n then (dividedFTilde 0 i.toNat : Uh) • v.vec else 0

/-- The class `[V_n] ∈ R_A = A[V₁]`: `S_n(V₁)`, `S₀ = 1`, `S₁ = X`, `S_{n+2} = X S_{n+1} - S_n`.
`R_A` itself is Mathlib's `Polynomial A`, with `V₁` read as `X`. No
representation enters this formula. Not claimed here: that `FinRep.toRepRing` sends the members
of `irreducibleClass n` to it, or that the product of `Polynomial A` is the one induced by `⊗`
(Clebsch–Gordan); both are stated results.
See more: habiro-unified-wrt, §5.4, unnumbered.
Catalogue: qt-def-representation-ring. -/
def repClass (A : Type*) [CommRing A] (n : ℕ) : Polynomial A :=
  Polynomial.Chebyshev.S A n

/-- The basis `{[V_n]}` of `R_ℤ = ℤ[V₁]` (`S_n` over `ℤ` is monic of degree `n`), by Mathlib's
`Polynomial.Sequence.basis`. It is the case `A = ℤ` from which `repBasis A` is obtained by
base change.
See more: habiro-unified-wrt, §5.4, unnumbered, p. 20.
Catalogue: qt-def-representation-ring. -/
def repBasisInt : Module.Basis ℕ ℤ (Polynomial ℤ) :=
  have h : ∀ n : ℕ, ((Polynomial.Chebyshev.S ℤ n).Monic ∧ (Polynomial.Chebyshev.S ℤ n).degree = n) ∧
      ((Polynomial.Chebyshev.S ℤ (n + 1)).Monic ∧
        (Polynomial.Chebyshev.S ℤ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ)) := by
    intro n
    induction n with
    | zero =>
      simp only [CharP.cast_eq_zero, Polynomial.Chebyshev.S_zero, Polynomial.monic_one,
        Polynomial.degree_one, and_self, zero_add, Polynomial.Chebyshev.S_one, Polynomial.monic_X,
        Polynomial.degree_X, Nat.cast_one]
    | succ n ih =>
      have hX : (Polynomial.X * Polynomial.Chebyshev.S ℤ (n + 1)).Monic ∧
          (Polynomial.X * Polynomial.Chebyshev.S ℤ (n + 1)).degree =
            ((n + 1 + 1 : ℕ) : WithBot ℕ) :=
        ⟨Polynomial.monic_X.mul ih.2.1, by
          rw [Polynomial.degree_mul, Polynomial.degree_X, ih.2.2]
          exact_mod_cast (by omega : 1 + (n + 1) = n + 1 + 1)⟩
      have hlt : (Polynomial.Chebyshev.S ℤ n).degree <
          (Polynomial.X * Polynomial.Chebyshev.S ℤ (n + 1)).degree := by
        rw [hX.2, ih.1.2]; exact_mod_cast (by omega : n < n + 1 + 1)
      have e : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
      have e' : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      refine ⟨e' ▸ ih.2, ?_⟩
      rw [e, Polynomial.Chebyshev.S_add_two]
      exact ⟨hX.1.sub_of_left hlt, (Polynomial.degree_sub_eq_left_of_degree_lt hlt).trans hX.2⟩
  Polynomial.Sequence.basis ⟨fun n => Polynomial.Chebyshev.S ℤ n, fun n => (h n).1.2⟩ fun n =>
    show IsUnit (Polynomial.Chebyshev.S ℤ n).leadingCoeff by
      rw [(h n).1.1.leadingCoeff]; exact isUnit_one

/-- The basis `{[V_n]}` of `R_A`, for every commutative ring `A` with unit: the basis
`repBasisInt` of `R_ℤ` base-changed to `A ⊗[ℤ] ℤ[X]` (`Module.Basis.baseChange`) and carried to
`Polynomial A` by `polyEquivTensor'`. That `repBasis A n = repClass A n` is proved as
`repBasis_apply`.
See more: habiro-unified-wrt, §5.4, unnumbered, p. 20.
Catalogue: qt-def-representation-ring. -/
def repBasis (A : Type*) [CommRing A] : Module.Basis ℕ A (Polynomial A) :=
  (repBasisInt.baseChange A).map (polyEquivTensor' ℤ A).symm.toLinearEquiv


/-- The quantum trace `tr_q^V(x) = tr_V(ρ_V(κ x))`, `κ = K⁻¹`, a `ℚ[[h]]`-linear map. Not
claimed here: that `K⁻¹` is the element `κ` of the ribbon structure
(`HopfStructure.ribbonGrouplike`), or that `tr_q^V` is a map of left `U_h`-modules for the
adjoint action (stated results).
See more: habiro-unified-wrt, §5.3, unnumbered.
Catalogue: qt-def-quantum-trace-6. -/
def quantumTrace (V : FinRep.{u}) : Uh →ₗ[ℚ⟦X⟧] ℚ⟦X⟧ :=
  LinearMap.trace ℚ⟦X⟧ V ∘ₗ (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ V).toLinearMap ∘ₗ
    LinearMap.mulLeft ℚ⟦X⟧ (Kinv 0 : Uh)

/-- `tr_q^y(x) = Σ aₙ tr_q^{Vₙ}(x)` for `y = Σ aₙ [Vₙ] ∈ R_A`, valued in an algebra `B` over `A`
and `ℚ[[h]]` (`B = ℚ[[h]]` for `A = ℤ[v^{±1}]`, `B = ℚ((h))` for `A = ℚ(v)`), for a choice `V`
of representatives of the classes `V_n`. Wider than the source in `A` and `B`: `A` is any
commutative ring and the two algebra structures on `B` are not related. A plain function of `y`
and `x`. Not claimed here: bilinearity, independence of the choice `V`, or that a choice exists
(stated results). Regime: the source assumes `A = B = ℚ[[h]]`, `A = ℤ[v^{±1}]` with
`B = ℚ[[h]]`, or `A = ℚ(v)` with `B = ℚ((h))`; here `A` is any commutative ring and `B` any
commutative ring with unrelated algebra structures over `A` and `ℚ[[h]]`; recovered by
instantiating `A` and `B` at those pairs.
See more: habiro-unified-wrt, §5.4, unnumbered.
Catalogue: qt-def-quantum-trace-extended-to-the-representation-ring. -/
def extendedQuantumTrace {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra ℚ⟦X⟧ B] (V : ∀ n : ℕ, irreducibleClass.{u} n) (y : Polynomial A) (x : Uh) : B :=
  ((repBasis A).repr y).sum fun n a => algebraMap A B a * algebraMap ℚ⟦X⟧ B (quantumTrace (V n).1 x)

/-- `Inv(W) = {w | x w = ε(x) w ∀ x}` for the action map `ρ` of a left `U_h`-module `W`, the
counit `ε = Δ^[0]` of `S`: `w` is invariant when `ρ x w = e • w` for all `x` and all `e` with
`Δ^[0] x` the image of `e` in `U_h^{⊗̂ 0}` (a copy of `ℚ[[h]]`; that the image map is bijective
is not proved here). Wider than the source: `ρ` is any function and no action law is asked; a
module's `ρ` is `Algebra.lsmul`. The source's `Inv(X)` for a subset `X` is not a declaration:
it is the intersection of `Inv(W)` with `X`, as in `invariantSpace`. Regime: the source assumes
`W` is a left `U_h`-module; here `ρ` is any function from `U_h` to `Module.End ℚ⟦X⟧ W`;
recovered by taking for `ρ` the action map of a module, `Algebra.lsmul`.
See more: habiro-unified-wrt, §4.3, p. 16.
Catalogue: qt-def-invariants-of-a-module-over-a-hopf-algebra. -/
def invariants (S : HopfStructure) {W : Type*} [AddCommGroup W] [Module ℚ⟦X⟧ W]
    (ρ : Uh → Module.End ℚ⟦X⟧ W) : Submodule ℚ⟦X⟧ W where
  carrier := {w | ∀ (x : Uh) (e : ℚ⟦X⟧), S.iterComul 0 x = algebraMap ℚ⟦X⟧ _ e → ρ x w = e • w}
  add_mem' ha hb x e he := by rw [map_add, ha x e he, hb x e he, smul_add]
  zero_mem' x e _ := by rw [map_zero, smul_zero]
  smul_mem' c w hw x e he := by rw [map_smul, hw x e he, smul_comm]

/-- The antipode on the generators of the `i`-th factor: `-H`, `-K⁻¹E`, `-FK`, the values of
`HopfStructure.antipode` on generators; no Hopf structure enters.
See more: habiro-unified-wrt, §2.2, unnumbered, p. 8.
See more: habiro-unified-wrt, §4.3, p. 16.
Catalogue: qt-def-adjoint-type-left-uh-module-structure-on-uh-n. -/
def antipodeGen {n : ℕ} (i : Fin n) : Generator → TensorPower n
  | .H => -gen i .H
  | .E => -(Kinv i * gen i .E)
  | .F => -(gen i .F * K i)

/-- The action of `U_h^{⊗̂ 2n}` on `U_h^{⊗̂ n}`, factors `2i, 2i+1` acting on factor `i` by
`a ⊗ b ↦ (y ↦ a y S(b))`, carried as data with its values on generators. Not claimed
here: that such an action exists for `n ≥ 1` (for `n = 1` it is `HopfStructure.bimod`, given a
Hopf structure), or that it is unique.
See more: habiro-unified-wrt, §4.3, p. 16.
Catalogue: qt-def-adjoint-type-left-uh-module-structure-on-uh-n. -/
structure TensorBimodule (n : ℕ) where
  /-- The factorwise action. -/
  act : TensorPower (2 * n) →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ (TensorPower n)
  act_left (i : Fin n) (g : Generator) :
    act (gen ⟨2 * i, by have := i.isLt; omega⟩ g) = LinearMap.mulLeft ℚ⟦X⟧ (gen i g)
  act_right (i : Fin n) (g : Generator) :
    act (gen ⟨2 * i + 1, by have := i.isLt; omega⟩ g) = LinearMap.mulRight ℚ⟦X⟧ (antipodeGen i g)

/-- `y ⊲_n x = Σ (y₍₁₎ ⊲ x₁) ⊗ ⋯ ⊗ (y₍ₙ₎ ⊲ xₙ)`, i.e. `Δ^[2n](y)` acting factorwise; `n = 0`
is the trivial module `ℚ[[h]]`. It depends on the data `S` and `T`; of `S` only `Δ^[2n]` is
read. Not claimed here: the displayed formula on pure tensors (a stated result).
See more: habiro-unified-wrt, §4.3, p. 16.
Catalogue: qt-def-adjoint-type-left-uh-module-structure-on-uh-n. -/
def adjointTensorAction (S : HopfStructure) {n : ℕ} (T : TensorBimodule n) :
    Uh →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ (TensorPower n) :=
  T.act.comp (S.iterComul (2 * n))

/-- `K_n = Inv((Ũ_q^{ev})^{⊗̃ n}) = Inv(U_h^{⊗̂ n}) ∩ (Ũ_q^{ev})^{⊗̃ n}` for the action `⊲_n`, a
`ℤ[q, q⁻¹]`-submodule. The flag `fun _ => true` selects `U_q^{ev}` in every factor
(`integralTensorPower`). It depends on the data `S` and `T`. Not claimed here: the source's
second description of `K_n`, by invariance under `Ũ_q` alone (a stated result).
See more: habiro-unified-wrt, §4.3, unnumbered.
Catalogue: qt-def-the-space-kn-of-invariants-in-q-ev-n. -/
def invariantSpace (S : HopfStructure) {n : ℕ} (T : TensorBimodule n) :
    Submodule laurentRing (TensorPower n) where
  carrier := {x | x ∈ invariants S (adjointTensorAction S T) ∧
    x ∈ completion (integralTensorPower fun _ : Fin n => true)}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' c _ hx := ⟨(invariants S _).smul_mem (c : ℚ⟦X⟧) hx.1, Subalgebra.smul_mem _ hx.2 c⟩

end QuantumSl2

end
