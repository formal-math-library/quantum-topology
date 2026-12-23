import Canon.Other.Proofs.QuantumGroup.GenericParameter
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Crystal lattices, crystal bases and balanced triples

The subrings `A_0`, `A_∞` and `ℚ[q, q⁻¹]` of `ℚ(q)`, lattices over `A_0` and their reductions
modulo `q`, crystal bases for given Kashiwara operators, balanced triples and global elements.

## Main definitions

* `Canon.regularAtZero`, `Canon.regularAtInfty`, `Canon.rationalLaurent`
* `Canon.CrystalLattice.IsLattice`, `Canon.CrystalLattice.Reduction`
* `Canon.CrystalLattice.IsCrystalBasis`, `Canon.CrystalLattice.IsWeightCompatible`
* `Canon.CrystalLattice.IsBalanced`, `Canon.CrystalLattice.IsGlobalElement`
-/

noncomputable section

namespace Canon

/-- The ring `A_0` of rational functions in `q` over `ℚ` with no pole at `q = 0`, as a
`ℚ`-subalgebra of `ℚ(q)`.


-/
def regularAtZero : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {x | x.denom.eval 0 ≠ 0}
  mul_mem' {x y} hx hy h := by
    obtain ⟨p, hp⟩ := RatFunc.denom_mul_dvd x y
    have := congrArg (Polynomial.eval 0) hp
    simp only [Polynomial.eval_mul, h, zero_mul] at this
    exact mul_ne_zero hx hy this
  add_mem' {x y} hx hy h := by
    obtain ⟨p, hp⟩ := RatFunc.denom_add_dvd x y
    have := congrArg (Polynomial.eval 0) hp
    simp only [Polynomial.eval_mul, h, zero_mul] at this
    exact mul_ne_zero hx hy this
  algebraMap_mem' c := by
    rw [Set.mem_ofPred_eq, show algebraMap ℚ (RatFunc ℚ) c = RatFunc.C c from
      RingHom.congr_fun (RingHom.ext_rat _ RatFunc.C) c, RatFunc.denom_C]
    simp

/-- The ring `A_∞` of rational functions in `q` over `ℚ` with no pole at `q = ∞`, as a
`ℚ`-subalgebra of `ℚ(q)`.


-/
def regularAtInfty : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {x | x.intDegree ≤ 0}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    rw [RatFunc.intDegree_mul hx0 hy0]
    omega
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rcases eq_or_ne y 0 with rfl | hy0
    · simpa using hx
    rcases eq_or_ne (x + y) 0 with h | h
    · simp [h]
    exact (RatFunc.intDegree_add_le hy0 h).trans (max_le hx hy)
  algebraMap_mem' c := by
    rw [Set.mem_ofPred_eq, show algebraMap ℚ (RatFunc ℚ) c = RatFunc.C c from
      RingHom.congr_fun (RingHom.ext_rat _ RatFunc.C) c, RatFunc.intDegree_C]

/-- The ring `ℚ[q, q⁻¹]` of Laurent polynomials, as a `ℚ`-subalgebra of `ℚ(q)`.

-/
def rationalLaurent : Subalgebra ℚ (RatFunc ℚ) :=
  Algebra.adjoin ℚ {RatFunc.X, RatFunc.X⁻¹}

lemma X_mem_regularAtZero : (RatFunc.X : RatFunc ℚ) ∈ regularAtZero := by
  show (RatFunc.X : RatFunc ℚ).denom.eval 0 ≠ 0
  simp

/-- The element `q` of `A_0`, which generates its maximal ideal.

-/
def qZero : regularAtZero := ⟨RatFunc.X, X_mem_regularAtZero⟩

namespace CrystalLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]

/-- An `A_0`-lattice of a vector space `M` over `ℚ(q)`: a free `A_0`-submodule `L` for which the
natural map from `ℚ(q) ⊗ L` to `M` is an isomorphism.

-/
def IsLattice (L : Submodule regularAtZero M) : Prop :=
  Module.Free regularAtZero L ∧ IsBaseChange (RatFunc ℚ) L.subtype

/-- The reduction `L/qL` of an `A_0`-submodule.

-/
abbrev Reduction (L : Submodule regularAtZero M) : Type _ :=
  L ⧸ (Ideal.span {qZero} • ⊤ : Submodule regularAtZero L)

/-- The class in `L/qL` of an element of `L`.

-/
abbrev reduce {L : Submodule regularAtZero M} (x : L) : Reduction L :=
  Submodule.Quotient.mk x

/-- A set `B ⊆ L/qL` is a basis over `ℚ`: every class is in exactly one way a finite linear
combination of elements of `B` with rational coefficients.

-/
def IsReductionBasis {L : Submodule regularAtZero M} (B : Set (Reduction L)) : Prop :=
  ∀ x : Reduction L, ∃! c : Reduction L →₀ ℚ,
    ↑c.support ⊆ B ∧ (c.sum fun b r => algebraMap ℚ regularAtZero r • b) = x

/-- A `ℚ(q)`-linear map that preserves `L`, as a map of `L` to itself. -/
def restrictMap {L : Submodule regularAtZero M} (φ : M →ₗ[RatFunc ℚ] M)
    (h : ∀ x ∈ L, φ x ∈ L) : L →ₗ[regularAtZero] L :=
  (φ.restrictScalars regularAtZero).restrict h

/-- The map induced on `L/qL` by a linear map that preserves `L`.

-/
def reductionMap {L : Submodule regularAtZero M} (φ : M →ₗ[RatFunc ℚ] M)
    (h : ∀ x ∈ L, φ x ∈ L) : Reduction L →ₗ[regularAtZero] Reduction L :=
  Submodule.mapQ _ _ (restrictMap φ h) <| by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top

@[simp] lemma reductionMap_reduce {L : Submodule regularAtZero M} (φ : M →ₗ[RatFunc ℚ] M)
    (h : ∀ x ∈ L, φ x ∈ L) (x : L) :
    reductionMap φ h (reduce x) = reduce ⟨φ x, h x x.2⟩ := rfl

variable {κ : Type*}

/-- Compatibility of a pair `(L, B)` with weight components `W μ`: the lattice is the direct sum
of its intersections with the `W μ` and every element of `B` is the class of a weight vector.

-/
def IsWeightCompatible (W : κ → Submodule (RatFunc ℚ) M) (L : Submodule regularAtZero M)
    (B : Set (Reduction L)) : Prop :=
  iSupIndep (fun μ => L ⊓ (W μ).restrictScalars regularAtZero) ∧
    ⨆ μ, L ⊓ (W μ).restrictScalars regularAtZero = L ∧
    ∀ b ∈ B, ∃ μ, ∃ x : L, (x : M) ∈ W μ ∧ reduce x = b

variable {ι : Type*}

/-- A crystal basis relative to given operators `e i`, `f i` and subspaces `W μ` of `M`: a
lattice `L` preserved by all the operators and a `ℚ`-basis `B` of `L/qL`, such that the induced
operators send `B` into `B` or zero and `f i b = b'` exactly when `e i b' = b`, for `b, b'` in `B`,
both split along the `W μ`.



-/
structure IsCrystalBasis (W : κ → Submodule (RatFunc ℚ) M) (e f : ι → M →ₗ[RatFunc ℚ] M)
    (L : Submodule regularAtZero M) (B : Set (Reduction L)) : Prop where
  lattice : IsLattice L
  basis : IsReductionBasis B
  weight : IsWeightCompatible W L B
  e_mem : ∀ i, ∀ x ∈ L, e i x ∈ L
  f_mem : ∀ i, ∀ x ∈ L, f i x ∈ L
  e_reduction : ∀ i, ∀ b ∈ B, reductionMap (e i) (e_mem i) b ∈ insert 0 B
  f_reduction : ∀ i, ∀ b ∈ B, reductionMap (f i) (f_mem i) b ∈ insert 0 B
  f_eq_iff : ∀ i, ∀ b ∈ B, ∀ b' ∈ B,
    reductionMap (f i) (f_mem i) b = b' ↔ reductionMap (e i) (e_mem i) b' = b

/-- A triple `(V_A, L, L')`, with `L` an `A_0`-lattice, `L'` an `A_∞`-lattice and `V_A` spanning
over `ℚ(q)`, is balanced when the natural linear map from `V_A ∩ L ∩ L'` to `L/qL` is bijective.


-/
structure IsBalanced (VA : Submodule rationalLaurent M) (L : Submodule regularAtZero M)
    (L' : Set M) : Prop where
  lattice : IsLattice L
  form_span : Submodule.span (RatFunc ℚ) (VA : Set M) = ⊤
  lattice_infty : ∃ N : Submodule regularAtInfty M, (N : Set M) = L' ∧
    Module.Free regularAtInfty N ∧ IsBaseChange (RatFunc ℚ) N.subtype
  bijective : Function.Bijective fun x : {x : L // (x : M) ∈ VA ∧ (x : M) ∈ L'} => reduce x.1

/-- `x` is the global element of `b ∈ L/qL` for a bar involution `bar`, semilinear for
`q ↦ q⁻¹`, and a form `V_A`: the triple of the `ℚ[q, q⁻¹]`-span of `V_A`, the lattice `L` and the
lattice at infinity `bar L` is balanced, and `x` lies in `V_A` and in `L`, is fixed by `bar`, so
lies in `bar L` too, and reduces to `b` modulo `q`. Thus `x` is the one element of
`V_A ∩ L ∩ bar L` over `b`.


-/
def IsGlobalElement (bar : M → M) (VA : Set M)
    (L : Submodule regularAtZero M) (b : Reduction L) (x : M) : Prop :=
  (Function.Involutive bar ∧ ∀ (c : RatFunc ℚ) (u v : M), bar (c • u + v) = barQ c • bar u + bar v) ∧
    IsBalanced (Submodule.span rationalLaurent VA) L (bar '' (L : Set M)) ∧
    x ∈ VA ∧ bar x = x ∧ ∃ h : x ∈ L, reduce (⟨x, h⟩ : L) = b

end CrystalLattice

end Canon
