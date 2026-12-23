/-
The incomplete tensor product of the local spaces of a quantum lattice system, and the operators of
the finite volumes on it.
-/
import Canon.Quantum.Lattice.Interaction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The incomplete tensor product of the spaces of infinitely many sites

A quantum lattice system attaches the space `ℂ ^ d x` to each site `x` of a set `V`. A choice `o` of
a basis vector at every site gives a product vector `Ω = ⊗ₓ e_{o x}` of the infinite system. The
products of basis vectors that differ from `Ω` at only finitely many sites form the orthonormal
basis of a Hilbert space, von Neumann's incomplete tensor product, on which the operators of a
finite volume act as `A ⊗ 1`.

## Main definitions

* `Published.QuantumLattice.IncompleteTensorProduct o`: the Hilbert space around `Ω`.
* `Published.QuantumLattice.volumeRep o X`: the representation of the operators of `X` on it.
-/

open scoped lp InnerProductSpace

noncomputable section

namespace Published.QuantumLattice

open Quantum.Lattice

variable {V : Type*} {d : V → ℕ}

/-- The configurations that differ from `o` at only finitely many sites. -/
abbrev Configuration (o : ∀ x, Fin (d x)) : Type _ :=
  {σ : ∀ x, Fin (d x) // {x | σ x ≠ o x}.Finite}

/-- The incomplete tensor product of the spaces `ℂ ^ d x` that contains the product `⊗ₓ e_{o x}` of
basis vectors: the Hilbert space with an orthonormal basis indexed by the configurations that differ
from `o` at only finitely many sites, the configuration `σ` standing for the product `⊗ₓ e_{σ x}`.

See more: standard notion (J. von Neumann, On infinite direct products, Compositio Mathematica 6 (1939), Chapter 4)
Convention: the local spaces are finite-dimensional and given with orthonormal bases, and the vectors of reference are basis vectors, which a change of the local bases always brings about; a vector is written as the square-summable family of its coordinates. -/
abbrev IncompleteTensorProduct (o : ∀ x, Fin (d x)) : Type _ := ℓ²(Configuration o, ℂ)

variable [DecidableEq V]

namespace Configuration

variable {o : ∀ x, Fin (d x)}

/-- The configuration that takes the values `a` on `X` and those of `σ` elsewhere. -/
def replace (σ : Configuration o) (X : Finset V) (a : ∀ x : X, Fin (d x)) : Configuration o :=
  ⟨fun x => if h : x ∈ X then a ⟨x, h⟩ else σ.1 x, (X.finite_toSet.union σ.2).subset fun x hx => by
    by_cases h : x ∈ X
    · exact Or.inl h
    · exact Or.inr (by simpa [h] using hx)⟩

theorem replace_apply (σ : Configuration o) (X : Finset V) (a : ∀ x : X, Fin (d x)) (x : X) :
    (σ.replace X a).1 x = a x := by
  simp [replace]

theorem replace_self (σ : Configuration o) (X : Finset V) : σ.replace X (fun x => σ.1 x) = σ :=
  Subtype.ext (funext fun x => by simp [replace])

theorem replace_replace (σ : Configuration o) (X : Finset V) (a b : ∀ x : X, Fin (d x)) :
    (σ.replace X a).replace X b = σ.replace X b :=
  Subtype.ext (funext fun x => by by_cases h : x ∈ X <;> simp [replace, h])

/-- The configurations that agree with `o` on `X`. -/
abbrev Outside (o : ∀ x, Fin (d x)) (X : Finset V) : Type _ :=
  {σ : Configuration o // ∀ x ∈ X, σ.1 x = o x}

/-- A configuration is a configuration outside `X` together with its values on `X`. -/
def splitEquiv (o : ∀ x, Fin (d x)) (X : Finset V) :
    Outside o X × (∀ x : X, Fin (d x)) ≃ Configuration o where
  toFun p := p.1.1.replace X p.2
  invFun σ := (⟨σ.replace X fun x => o x, fun x hx => replace_apply σ X _ ⟨x, hx⟩⟩, fun x => σ.1 x)
  left_inv p := by
    obtain ⟨⟨τ, hτ⟩, a⟩ := p
    refine Prod.ext (Subtype.ext ?_) (funext fun x => replace_apply τ X a x)
    have h : τ.replace X (fun x => o x) = τ := by
      conv_rhs => rw [← replace_self τ X]
      exact congrArg _ (funext fun x => (hτ x x.2).symm)
    exact (replace_replace τ X a fun x => o x).trans h
  right_inv σ := (replace_replace σ X (fun x => o x) fun x => σ.1 x).trans (replace_self σ X)

end Configuration

open Configuration

variable {o : ∀ x, Fin (d x)}

/-- The coordinates of `ψ` at the configurations that agree with `σ` outside `X`, as a vector of the
space `⊗_{x ∈ X} ℂ ^ d x` of the volume `X`. -/
def fibre (ψ : Configuration o → ℂ) (X : Finset V) (σ : Configuration o) :
    EuclideanSpace ℂ (∀ x : X, Fin (d x)) :=
  WithLp.toLp 2 fun a => ψ (σ.replace X a)

theorem fibre_replace (ψ : Configuration o → ℂ) (X : Finset V) (σ : Configuration o)
    (a : ∀ x : X, Fin (d x)) : fibre ψ X (σ.replace X a) = fibre ψ X σ := by
  ext b
  exact congrArg ψ (replace_replace σ X a b)

/-- The squares of the norms of the fibres of a vector add up to the square of its norm. -/
theorem hasSum_norm_fibre (ψ : IncompleteTensorProduct o) (X : Finset V) :
    HasSum (fun τ : Outside o X => ‖fibre ψ X τ.1‖ ^ 2) (‖ψ‖ ^ 2) := by
  have h : HasSum (fun σ => ‖ψ σ‖ ^ 2) (‖ψ‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) ψ
  refine ((splitEquiv o X).hasSum_iff.2 h).prod_fiberwise fun τ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact hasSum_fintype fun a => ‖ψ (τ.1.replace X a)‖ ^ 2

/-- The inner products of the fibres of two vectors add up to their inner product. -/
theorem hasSum_inner_fibre (φ ψ : IncompleteTensorProduct o) (X : Finset V) :
    HasSum (fun τ : Outside o X => ⟪fibre φ X τ.1, fibre ψ X τ.1⟫_ℂ) ⟪φ, ψ⟫_ℂ := by
  refine ((splitEquiv o X).hasSum_iff.2 (lp.hasSum_inner φ ψ)).prod_fiberwise fun τ => ?_
  rw [PiLp.inner_apply]
  exact hasSum_fintype fun a => ⟪φ (τ.1.replace X a), ψ (τ.1.replace X a)⟫_ℂ

/-- A family whose fibres are bounded by those of a vector is square-summable. -/
theorem memℓp_of_norm_fibre_le {φ : Configuration o → ℂ} {ψ : IncompleteTensorProduct o}
    {X : Finset V} {C : ℝ} (h : ∀ σ, ‖fibre φ X σ‖ ≤ C * ‖fibre ψ X σ‖) : Memℓp φ 2 := by
  have hs : Summable fun τ : Outside o X => ‖fibre φ X τ.1‖ ^ 2 := by
    refine ((hasSum_norm_fibre ψ X).summable.mul_left (C ^ 2)).of_nonneg_of_le
      (fun τ => sq_nonneg _) fun τ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h τ.1) 2
  have hp : Summable fun p : Outside o X × (∀ x : X, Fin (d x)) => ‖φ (splitEquiv o X p)‖ ^ 2 := by
    refine (summable_prod_of_nonneg fun p => sq_nonneg _).2
      ⟨fun τ => .of_finite, hs.congr fun τ => ?_⟩
    rw [EuclideanSpace.norm_sq_eq, tsum_fintype]
    rfl
  have hσ : Summable fun σ => ‖φ σ‖ ^ 2 := (splitEquiv o X).summable_iff.1 hp
  refine memℓp_gen (hσ.congr fun σ => ?_)
  norm_num

/-- The coordinates of `(A ⊗ 1) ψ`: the operator `A` acts on every fibre of `ψ` over `X`. -/
def amplify {X : Finset V} (A : VolumeOp d X) (ψ : Configuration o → ℂ) (σ : Configuration o) : ℂ :=
  A (fibre ψ X σ) fun x => σ.1 x

theorem fibre_amplify {X : Finset V} (A : VolumeOp d X) (ψ : Configuration o → ℂ)
    (σ : Configuration o) : fibre (amplify A ψ) X σ = A (fibre ψ X σ) := by
  ext a
  change A (fibre ψ X (σ.replace X a)) (fun x => (σ.replace X a).1 x) = _
  rw [fibre_replace]
  exact congrArg _ (funext fun x => replace_apply σ X a x)

theorem norm_fibre_amplify_le {X : Finset V} (A : VolumeOp d X) (ψ : Configuration o → ℂ)
    (σ : Configuration o) : ‖fibre (amplify A ψ) X σ‖ ≤ ‖A‖ * ‖fibre ψ X σ‖ := by
  rw [fibre_amplify]
  exact A.le_opNorm _

/-- The operator `A ⊗ 1` on the incomplete tensor product, for an operator `A` of the volume `X`. -/
def volumeOpOn (o : ∀ x, Fin (d x)) {X : Finset V} (A : VolumeOp d X) :
    IncompleteTensorProduct o →L[ℂ] IncompleteTensorProduct o :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨amplify A ψ, memℓp_of_norm_fibre_le (norm_fibre_amplify_le A ψ)⟩
      map_add' := fun φ ψ => by
        ext σ
        exact congrFun (congrArg WithLp.ofLp (map_add A (fibre φ X σ) (fibre ψ X σ))) _
      map_smul' := fun c ψ => by
        ext σ
        exact congrFun (congrArg WithLp.ofLp (map_smul A c (fibre ψ X σ))) _ }
    ‖A‖ fun ψ => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow]
      refine hasSum_le (fun τ => ?_) (hasSum_norm_fibre _ X)
        ((hasSum_norm_fibre ψ X).mul_left (‖A‖ ^ 2))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fibre_amplify_le A ψ τ.1) 2

theorem volumeOpOn_apply {X : Finset V} (A : VolumeOp d X) (ψ : IncompleteTensorProduct o)
    (σ : Configuration o) : volumeOpOn o A ψ σ = A (fibre ψ X σ) fun x => σ.1 x :=
  rfl

theorem fibre_volumeOpOn {X : Finset V} (A : VolumeOp d X) (ψ : IncompleteTensorProduct o)
    (σ : Configuration o) : fibre (volumeOpOn o A ψ) X σ = A (fibre ψ X σ) :=
  fibre_amplify A ψ σ

/-- The representation `A ↦ A ⊗ 1` of the operators of the finite volume `X` on the incomplete
tensor product around the configuration `o`: the coordinate of `(A ⊗ 1) ψ` at `σ` is the sum of the
terms `A (σ|X, a) * ψ σ'` over the configurations `a` on `X`, where `σ'` has the values `a` on `X`
and those of `σ` elsewhere.

Original citation: Bratteli, Robinson, Operator Algebras and Quantum Statistical Mechanics 1.
See more: standard notion (J. von Neumann, On infinite direct products, Compositio Mathematica 6 (1939);
Naaijkens, Quantum Spin Systems on Infinite Lattices, arXiv:1311.2717, §3.2)
Convention: the operators of the volume and of the infinite system are written in the bases of configurations. -/
def volumeRep (o : ∀ x, Fin (d x)) (X : Finset V) :
    VolumeOp d X →⋆ₐ[ℂ] (IncompleteTensorProduct o →L[ℂ] IncompleteTensorProduct o) where
  toFun := volumeOpOn o
  map_one' := by
    ext ψ σ
    exact congrArg ψ (replace_self σ X)
  map_mul' A B := by
    ext ψ σ
    rw [mul_apply_eq_comp, volumeOpOn_apply, volumeOpOn_apply, fibre_volumeOpOn]
    rfl
  map_zero' := by
    ext ψ σ
    rfl
  map_add' A B := by
    ext ψ σ
    rfl
  commutes' c := by
    ext ψ σ
    exact congrArg (c * ·) (congrArg ψ (replace_self σ X))
  map_star' A := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun φ ψ => ?_
    have h : ∀ τ : Outside o X, ⟪fibre (volumeOpOn o (star A) φ) X τ.1, fibre ψ X τ.1⟫_ℂ =
        ⟪fibre φ X τ.1, fibre (volumeOpOn o A ψ) X τ.1⟫_ℂ := fun τ => by
      rw [fibre_volumeOpOn, fibre_volumeOpOn]
      exact ContinuousLinearMap.adjoint_inner_left A _ _
    exact (hasSum_inner_fibre _ ψ X).unique ((funext h) ▸ hasSum_inner_fibre φ _ X)

end Published.QuantumLattice
