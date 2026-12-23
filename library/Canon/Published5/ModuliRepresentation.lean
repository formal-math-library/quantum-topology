/-
The ∗-representations of the quantum moduli space of a punctured surface.
-/
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.EntireVectors
import Canon.Lemmas.Published5.QuantumFunctions
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Published5.StarRepresentation
import Canon.QuantumTeichmuller.MappingClassAction
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The ∗-representations of the quantum moduli space of a surface

For `ħ > 0` the functions on the quantum moduli space of a surface act by unbounded operators on the
Hilbert spaces `V T` of quantum Teichmüller theory, in two ways that commute: with `q = exp (π i ħ)`
the coordinate of an edge is `exp (-x e)`, and with `q = exp (π i / ħ)` it is `exp (-x e / ħ)`.
Together they are a representation of the modular double.  It is defined on a dense subspace, the
Schwartz space, that the operators of flips and of mapping classes preserve.

## Main definitions

* `Published5.ModuliRepresentation hW`: the ∗-representations of the quantum moduli space on the
  Hilbert spaces `V T`.
-/

noncomputable section

open FareySet FareySet.IdealTriangulation
open scoped TensorProduct LaurentPolynomial

namespace Published5

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {c : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of the Laurent polynomial `a` in the coordinates of `T`, for `q = exp (π i b)` and the
coordinates `Y e = exp (-s x e)`, at the vector with the entire orbit `F`, the continuation of
`v ↦ exp (i ∑ v e x e)`: the Weyl ordered monomial with the exponents `k` has the value
`F (i s k)`. -/
def laurentValue {T : IdealTriangulation G p c ι} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (b s : ℝ) (a : T.InnerChekhovFock ℤ[T;T⁻¹] formalParameter) (F : (ι → ℂ) → H) : H :=
  ((Skein.QuantumTorus.basis formalParameter T.edgeFormInner).repr a).sum fun k r =>
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (Real.pi * b * Complex.I)) (Complex.exp_ne_zero _)) r •
      F fun i => Complex.I * s * (Function.extend Subtype.val k 0 i : ℤ)

variable {V : NondegenerateTriangulation G p c ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}

/-- The operators of flips and the transports of the generators by mapping classes preserve the
subspaces `D T` of the Hilbert spaces. -/
def ArePreserved (hW : ∀ T : NondegenerateTriangulation G p c ι,
    T.1.IsHeisenbergRepresentation ħ lam (W T)) (D : ∀ T, Submodule ℂ (V T)) : Prop :=
  (∀ {w T T' R}, IsFlipChainOperator hW w T T' R → ∀ z ∈ D T', R z ∈ D T) ∧
    ∀ {T T' : NondegenerateTriangulation G p c ι} {σ : Equiv.Perm ι} {Φ : orderNormalizer G C},
      T'.1 = (T.1.map Φ).reindex σ → ∀ J : V T ≃ₗᵢ[ℂ] V T',
        (∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) →
          ∀ z ∈ D T, J z ∈ D T'

/-- A **∗-representation of the quantum moduli space** on the Hilbert spaces `V T` of quantum
Teichmüller theory: the *Schwartz spaces* are dense subspaces and an equivariant module over the
∗-ring of functions on the modular double, for the unitary operators of flips and mapping classes,
and they cannot be enlarged.  They are the maximal domains of all the functions whenever these carry
a ∗-representation, as the source asserts (`Published5.ModuliRepresentation.schwartzSpace_eq_iff`).
In the library's reading, the assertion fails for the torus with one puncture and `ħ = 1 / 2`
(`Published5.not_isStarRepresentation_puncturedTorus`), where the Schwartz spaces are smaller
(`Published5.ModuliRepresentation.schwartzSpace_ne`).

The modular double is the tensor product of two copies of the ring of functions, the first with
`q = exp (π i ħ)` and the coordinates `exp (-x e)`, the second with `q = exp (π i / ħ)` and the
coordinates `exp (-x e / ħ)`.  The operators of flips, and of the mapping classes that fix the
central character, exist and are a projective unitary representation that preserves the Schwartz
spaces and intertwines the actions.

See more: fock-goncharov-quantum-dilogarithm p.2 ; p.9 ; p.10
Convention: the Schwartz spaces are Fréchet spaces for the norms ‖A x‖ and maximal among the domains that the operators preserve; the groupoid is that of flips and mapping classes that fix the central character; coordinates are inverse to the source's exp (x e). Meant for ħ > 0; 1/ħ is 0 for ħ = 0. In full: A Schwartz space is a dense common domain of the closures with all vectors of entire orbit, not asked to be the largest as on p.9. -/
structure ModuliRepresentation (hW : ∀ T : NondegenerateTriangulation G p c ι,
    T.1.IsHeisenbergRepresentation ħ lam (W T)) where
  /-- The Schwartz spaces. -/
  schwartzSpace (T : NondegenerateTriangulation G p c ι) : Submodule ℂ (V T)
  /-- The action of the modular double. -/
  action (T : NondegenerateTriangulation G p c ι) :
    QuantumFunctions G p c ι ⊗[ℤ] QuantumFunctions G p c ι →+* Module.End ℂ (schwartzSpace T)
  /-- It is a ∗-representation. -/
  isStarRepresentation (T) : IsStarRepresentation (schwartzSpace T) (action T)
  /-- The vectors with an entire orbit belong to the Schwartz spaces, and functions act on them by
  their Laurent polynomials in the exponentials of the generators. -/
  apply_entire (T : NondegenerateTriangulation G p c ι) (A : QuantumFunctions G p c ι)
    (a : T.1.InnerChekhovFock ℤ[T;T⁻¹] formalParameter)
    (ha : Skein.QuantumTorus.toFractionField formalParameter T.1.edgeFormInner a = A.1.1 T.1)
    (x : V T) (F : (ι → ℂ) → V T) (hF : FurtherTheory.WeylOrbit.IsEntireOrbit (W T) x F) :
    ∃ hx : x ∈ schwartzSpace T, (action T (A ⊗ₜ 1) ⟨x, hx⟩ : V T) = laurentValue ħ 1 a F ∧
      (action T (1 ⊗ₜ A) ⟨x, hx⟩ : V T) = laurentValue ħ⁻¹ ħ⁻¹ a F
  /-- There are operators of flips between any two triangulations. -/
  exists_flip (T T') : ∃ w R, IsFlipChainOperator hW w T T' R
  /-- They preserve the Schwartz spaces and the action of the functions. -/
  flip {w T T' R} (hR : IsFlipChainOperator hW w T T' R) (z : schwartzSpace T') :
    ∃ hz : R z ∈ schwartzSpace T, ∀ a, (action T a ⟨R z, hz⟩ : V T) = R (action T' a z)
  /-- They compose up to phases. -/
  flip_comp {w w' w'' T T' T'' R R' R''} (hR : IsFlipChainOperator hW w T T' R)
    (hR' : IsFlipChainOperator hW w' T' T'' R') (hR'' : IsFlipChainOperator hW w'' T T'' R'') :
    ∃ z : Circle, R'' = (z : ℂ) • R ∘L R'
  /-- Every mapping class that preserves the central character has operators. -/
  exists_mappingClass (T) {φ : S ≃ₜ S} {Φ : orderNormalizer G C} (hφ : IsSymmetryOver p c φ Φ)
    (hΦ : ∀ d, lam ((Φ : Equiv.Perm C) d) = lam d) : ∃ u, IsMappingClassIntertwiner hW T φ u
  /-- They preserve the Schwartz spaces and the action of the functions, on which the mapping class
  acts, too. -/
  transport {T T' : NondegenerateTriangulation G p c ι} {σ : Equiv.Perm ι}
    {Φ : orderNormalizer G C} (h : T'.1 = (T.1.map Φ).reindex σ) (J : V T ≃ₗᵢ[ℂ] V T')
    (hJ : ∀ i (t : ℝ) x, J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x))
    (z : schwartzSpace T) :
    ∃ hz : J z ∈ schwartzSpace T', ∀ Ψ, IsMappingClassAction formalParameter Φ Ψ →
      ∀ A A' B B' : QuantumFunctions G p c ι, A'.1 = Ψ A.1 → B'.1 = Ψ B.1 →
        (action T' (A' ⊗ₜ B') ⟨J z, hz⟩ : V T') = J (action T (A ⊗ₜ B) z)
  /-- They are a projective unitary representation. -/
  projective {T φ ψ u v w} (hu : IsMappingClassIntertwiner hW T φ u)
    (hv : IsMappingClassIntertwiner hW T ψ v) (hw : IsMappingClassIntertwiner hW T (φ * ψ) w) :
    u ∈ unitary (V T →L[ℂ] V T) ∧ ∃ z : Circle, w = (z : ℂ) • (u * v)
  /-- The Schwartz spaces are maximal: the ∗-representation has no extension to larger domains that
  the operators preserve. -/
  maximal {D : ∀ T, Submodule ℂ (V T)}
    {ρ : ∀ T, QuantumFunctions G p c ι ⊗[ℤ] QuantumFunctions G p c ι →+* Module.End ℂ (D T)}
    (hρ : ∀ T, IsStarRepresentation (D T) (ρ T)) (hD : ArePreserved hW D)
    (h : ∀ T (z : schwartzSpace T),
      ∃ hz : (z : V T) ∈ D T, ∀ a, (ρ T a ⟨z, hz⟩ : V T) = action T a z) : D = schwartzSpace

end Published5

end
