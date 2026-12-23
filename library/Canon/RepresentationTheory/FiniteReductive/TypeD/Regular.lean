import Canon.RepresentationTheory.FiniteReductive.TypeD.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Reflection
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

noncomputable section

/-- `d_ℓ(q)`: the multiplicative order of `q` modulo `ℓ` if `ℓ ≠ 2`, modulo `4` if `ℓ = 2`; it is
`0` when `q` is not a unit there (e.g. `ℓ ∣ q`), by Mathlib's `orderOf` convention.
See more: cabanes-spath-mckay, §1.D, unnumbered, p. 5.
Catalogue: rt-def-d-order-q-modulo. -/
def Nat.orderModEll (ℓ q : ℕ) : ℕ :=
  if ℓ = 2 then orderOf (q : ZMod 4) else orderOf (q : ZMod ℓ)

namespace Module.End

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `g` is `ζ`-regular: it has an eigenvector `v ≠ 0` of eigenvalue `ζ` lying on no reflecting
hyperplane `ker H_i` (`H_i` the form of the root `i`).
See more: cabanes-spath-mckay, Definition 4.2, p. 27.
Catalogue: rt-def-regular-element-weyl-group. -/
def IsZetaRegular (H : ι → V →ₗ[K] K) (ζ : K) (g : End K V) : Prop :=
  ∃ v, g.HasEigenvector ζ v ∧ ∀ i, H i v ≠ 0

/-- `g` is regular (Springer): it is `ζ`-regular for some `ζ`.
See more: cabanes-spath-mckay, Definition 4.2, p. 27.
Catalogue: rt-def-regular-element-weyl-group. -/
def IsSpringerRegular (H : ι → V →ₗ[K] K) (g : End K V) : Prop :=
  ∃ ζ, IsZetaRegular H ζ g

/-- The regular numbers of a coset `C = Wφ₀`: the `d ≥ 1` such that some `g ∈ C` is `ζ`-regular
for a primitive `d`-th root of unity `ζ`.
See more: cabanes-spath-mckay, Definition 4.2, p. 27.
Catalogue: rt-def-regular-element-weyl-group. -/
def regularNumbers (H : ι → V →ₗ[K] K) (C : Set (End K V)) : Set ℕ :=
  {d | 0 < d ∧ ∃ g ∈ C, ∃ ζ : K, IsPrimitiveRoot ζ d ∧ IsZetaRegular H ζ g}

end Module.End

namespace ChevalleyGroup

variable {K : Type*} [Field K] {l : ℕ}

/-- The reflection `s_α x = x - (2 (x, α) / (α, α)) α` of `K^l`: Mathlib's `Module.preReflection`
of `α` and the form `(2 / (α, α)) (α, ·)`, with `(·, ·)` Mathlib's `dotProductBilin`.
See more: cabanes-spath-mckay, Definition 4.4, p. 28.
Catalogue: rt-def-doubly-regular-integers-d-l-sc. -/
def reflection (α : Fin l → ℤ) : Module.End K (Fin l → K) :=
  Module.preReflection (fun i => (α i : K))
    ((2 / dotProductBilin K K (fun i => (α i : K)) (fun i => (α i : K))) •
      dotProductBilin K K (fun i => (α i : K)))

/-- The Weyl group `W(Ψ) = ⟨s_α | α ∈ Ψ⟩` on `K^l` (a monoid closure: the `s_α` are involutions).
See more: cabanes-spath-mckay, Definition 4.4, p. 28.
Catalogue: rt-def-doubly-regular-integers-d-l-sc. -/
def reflectionMonoid (Ψ : Set (Fin l → ℤ)) : Submonoid (Module.End K (Fin l → K)) :=
  Submonoid.closure (reflection '' Ψ)

/-- The coset `W(Ψ) φ₀`.
See more: cabanes-spath-mckay, Definition 4.4, p. 28.
Catalogue: rt-def-doubly-regular-integers-d-l-sc. -/
def weylCoset (Ψ : Set (Fin l → ℤ)) (φ₀ : Module.End K (Fin l → K)) :
    Set (Module.End K (Fin l → K)) :=
  {g | ∃ w ∈ reflectionMonoid Ψ, g = w * φ₀}

/-- The hyperplane forms `x ↦ (α, x) = ∑ α_i x_i` of `Ψ` (Mathlib's `dotProductBilin`), indexed
by `Ψ`; the kernel of the form of `α` is the reflecting hyperplane of `α`.
See more: cabanes-spath-mckay, Definition 4.4, p. 28.
Catalogue: rt-def-doubly-regular-integers-d-l-sc. -/
abbrev rootForms (Ψ : Set (Fin l → ℤ)) : Ψ → (Fin l → K) →ₗ[K] K :=
  fun α => dotProductBilin K K fun i => (α.1 i : K)

/-- `φ₀` of `D^ε_l`: `1` for `ε = 1`, the graph automorphism `s_{e_1}` (`α_1 ↔ α_2`) for `ε = -1`.
See more: cabanes-spath-mckay, Definition 4.4, p. 28.
Catalogue: rt-def-doubly-regular-integers-d-l-sc. -/
def twistD (l : ℕ) (ε : ℤˣ) : Module.End K (Fin l → K) :=
  if ε = 1 then 1 else reflection (unitVec l 0)

/-- `d ≥ 3` is doubly regular for `D^ε_{l,sc}(q) ≤ B_{l,sc}(q)`: a regular number of both
`(W(D_l)φ₀, ℂ^l)` and `(W(B_l)φ₀, ℂ^l)`, with the same `φ₀` (`F = F̄|_G`).
See more: cabanes-spath-mckay, Definition 4.4, p. 28.
Catalogue: rt-def-doubly-regular-integers-d-l-sc. -/
def IsDoublyRegular (l : ℕ) (ε : ℤˣ) (d : ℕ) : Prop :=
  3 ≤ d ∧
    d ∈ Module.End.regularNumbers (rootForms (K := ℂ) (rootsD l))
      (weylCoset (rootsD l) (twistD l ε)) ∧
    d ∈ Module.End.regularNumbers (rootForms (K := ℂ) (rootsB l))
      (weylCoset (rootsB l) (twistD l ε))

namespace System

variable {F : Type*} [Field F] {G : Type*} [Group G] (S : System F (rootsB l) (simpleRootB l) G)

/-- The Tits group `⟨n_α(1) | α ∈ Ψ⟩`: `V` for `Ψ = Φ = rootsD l`, `V̄` for `Ψ = Φ̄ = rootsB l`.
See more: cabanes-spath-mckay, Notation 4.6, p. 29.
Catalogue: rt-not-distinguished-element-u-groups-v-d-h-d. -/
def titsGroup (Ψ : Set (Fin l → ℤ)) : Subgroup G :=
  Subgroup.closure ((fun α => weylElt S.x α 1) '' Ψ)

/-- `v_B = (n_{e_1}(1) n_{α_2}(1) ⋯ n_{α_l}(1))^{2l/d}` (natural division).
See more: cabanes-spath-mckay, Notation 4.6, p. 29.
Catalogue: rt-not-distinguished-element-u-groups-v-d-h-d. -/
def coxeterPower (d : ℕ) : G :=
  (List.ofFn fun i => weylElt S.x (simpleRootB l i) 1).prod ^ (2 * l / d)

/-- The Frobenius `F` of `D^ε_{l,sc}(q)`: `F_q` (`ε = 1`) or `γ ∘ F_q`, `γ` conjugation by `n°_1`.
See more: cabanes-spath-mckay, Notation 4.6, p. 29.
Catalogue: rt-not-distinguished-element-u-groups-v-d-h-d. -/
def typeDFrobeniusGraphConj {q : ℕ} (φ : S.StandardFrobenius q) (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1})
    (ε : ℤˣ) : G →* G :=
  if ε = 1 then φ.toHom else (MulAut.conj (S.graphWeylElt ϖ)).toMonoidHom.comp φ.toHom

/-- `u = v_B^t` (`ε = 1`) or `v_B^t n_{e_1}(ϖ)⁻¹` (`ε = -1`), where `x^t = t⁻¹ x t`,
`t = h_l(ω)`, `ω² = ϖ`.
See more: cabanes-spath-mckay, Notation 4.6, p. 29.
Catalogue: rt-not-distinguished-element-u-groups-v-d-h-d. -/
def distinguishedElt (d : ℕ) (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (ω : {ω : Fˣ // ω ^ 2 = ϖ.1})
    (ε : ℤˣ) : G :=
  let t := S.torusEltOn Finset.univ ω.1
  if ε = 1 then t⁻¹ * S.coxeterPower d * t else t⁻¹ * S.coxeterPower d * t * (S.graphWeylElt ϖ)⁻¹

/-- `V_d = V ∩ G^{uF}`, `uF = ad(u) ∘ F`.
See more: cabanes-spath-mckay, Notation 4.6, p. 29.
Catalogue: rt-not-distinguished-element-u-groups-v-d-h-d. -/
def twistedTitsGroup (d : ℕ) {q : ℕ} (φ : S.StandardFrobenius q)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (ω : {ω : Fˣ // ω ^ 2 = ϖ.1}) (ε : ℤˣ) : Subgroup G :=
  S.titsGroup (rootsD l) ⊓ (S.typeDSubgroup ⊓ MonoidHom.eqLocus (MonoidHom.id G)
    ((MulAut.conj (S.distinguishedElt d ϖ ω ε)).toMonoidHom.comp (S.typeDFrobeniusGraphConj φ ϖ ε)))

/-- `H_d = V_d ∩ T`.
See more: cabanes-spath-mckay, Notation 4.6, p. 29.
Catalogue: rt-not-distinguished-element-u-groups-v-d-h-d. -/
def twistedTitsTorus (d : ℕ) {q : ℕ} (φ : S.StandardFrobenius q)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (ω : {ω : Fˣ // ω ^ 2 = ϖ.1}) (ε : ℤˣ) : Subgroup G :=
  S.twistedTitsGroup d φ ϖ ω ε ⊓ S.torus

end System

open Polynomial

/-- The polynomial order `P_{(G,F)}(X) = X^{l²-l} (X²-1)(X⁴-1)⋯(X^{2l-2}-1)(X^l - ε)` of
`D^ε_{l,sc}(q)`.
See more: cabanes-spath-mckay, §5.A, unnumbered (paragraph after Lemma 5.7, before Lemma 5.8), p. 40.
Catalogue: rt-not-multiplicity-primitive-d-th-root-unity-polynomial-order. -/
def typeDOrderPolynomial (l : ℕ) (ε : ℤˣ) : ℤ[X] :=
  X ^ (l ^ 2 - l) * (∏ i ∈ Finset.range (l - 1), (X ^ (2 * (i + 1)) - 1)) * (X ^ l - C (ε : ℤ))

/-- `a_{(G,F)}(d)`: the multiplicity of `ζ = exp(2πi/d)` as a root of `P_{(G,F)}` in `ℂ[X]`
(the same for every primitive `d`-th root of unity); `0` for `d = 0`.
See more: cabanes-spath-mckay, §5.A, unnumbered (paragraph after Lemma 5.7, before Lemma 5.8), p. 40.
Catalogue: rt-not-multiplicity-primitive-d-th-root-unity-polynomial-order. -/
def typeDCyclotomicMultiplicity (l : ℕ) (ε : ℤˣ) (d : ℕ) : ℕ :=
  if d = 0 then 0 else ((typeDOrderPolynomial l ε).map (Int.castRingHom ℂ)).rootMultiplicity
    (Complex.exp (2 * Real.pi * Complex.I / d))

end ChevalleyGroup
