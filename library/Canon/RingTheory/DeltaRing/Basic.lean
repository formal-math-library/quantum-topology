import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.WittVector.Defs

open MvPolynomial

universe u v

namespace DeltaStructure

variable (p : ℕ) {R : Type*} [CommRing R]

/-- The integral polynomial `(x^p + y^p - (x+y)^p)/p`, evaluated at `x, y ∈ R`:
`-∑_{0<k<p} (binom(p,k)/p) x^k y^{p-k}`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1.
Catalogue: nt-def-ring. -/
def binomialCorrection (x y : R) : R :=
  -∑ k ∈ Finset.Ioo 0 p, x ^ k * y ^ (p - k) * ((p.choose k / p : ℕ) : R)

end DeltaStructure

/-- A δ-structure on a commutative ring `R` for the prime `p` (also called a `p`-derivation) is a
map of sets `δ : R → R` with `δ(0) = δ(1) = 0`,
`δ(xy) = x^p δ(y) + y^p δ(x) + p δ(x) δ(y)`, and `δ(x+y) = δ(x) + δ(y) + (x^p + y^p - (x+y)^p)/p`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1.
Catalogue: nt-def-ring. -/
structure DeltaStructure (p : ℕ) (R : Type*) [CommRing R] where
  /-- The `p`-derivation `δ`. -/
  delta : R → R
  delta_zero : delta 0 = 0
  delta_one : delta 1 = 0
  delta_mul : ∀ x y, delta (x * y) = x ^ p * delta y + y ^ p * delta x + p * delta x * delta y
  delta_add : ∀ x y, delta (x + y) = delta x + delta y + DeltaStructure.binomialCorrection p x y

namespace DeltaStructure

variable {p : ℕ} {R : Type*} [CommRing R]

/-- A morphism of δ-rings `(R, D) → (S, E)`: a ring homomorphism `g` with `g ∘ δ_D = δ_E ∘ g`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1.
Catalogue: nt-def-ring. -/
structure Hom {S : Type*} [CommRing S] (D : DeltaStructure p R) (E : DeltaStructure p S)
    extends R →+* S where
  map_delta' : ∀ x, toFun (D.delta x) = E.delta (toFun x)

/-- The Frobenius lift `φ(x) = x^p + p δ(x)` of a δ-ring. Remark 2.2 shows that it is a ring
endomorphism lifting the Frobenius of `R/p`; that is a characterisation, not part of the definition.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.2.
Catalogue: nt-con-frobenius-lift-of-a-ring. -/
def frobenius (D : DeltaStructure p R) (x : R) : R :=
  x ^ p + p * D.delta x

/-- An element `x` of a δ-ring has rank 1 if `δ(x) = 0`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.3.
Catalogue: nt-def-rank-1-element-of-a-ring. -/
def IsRankOne (D : DeltaStructure p R) (x : R) : Prop :=
  D.delta x = 0

variable (p) in
/-- The rational Joyal polynomial `J_n ∈ ℚ[X_0, X_1, …]`, where `X_i` stands for `δ^i x`. These are
the Witt coordinates of the ghost vector `(φ^n(X_0))_n`, where `φ(X_i) = X_i^p + p X_{i+1}`.
Equivalently, `φ^n(X_0) = ∑_{i ≤ n} p^i J_i^{p^{n-i}}`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.13.
Catalogue: nt-con-joyal-s-n-operations. -/
noncomputable def joyalPolyRat [Fact p.Prime] (n : ℕ) : MvPolynomial ℕ ℚ :=
  bind₁ (fun i => (⇑(aeval fun j => (X j ^ p + C (p : ℚ) * X (j + 1) : MvPolynomial ℕ ℚ)))^[i]
    (X 0)) (xInTermsOfW p ℚ n)

variable (p) in
/-- The integral Joyal polynomial `J_n ∈ ℤ[X_0, X_1, …]`: the coefficientwise numerator of
`joyalPolyRat p n`. Joyal's lemma says that `joyalPolyRat p n` has integer coefficients, so that
the image of `joyalPoly p n` in `ℚ[X_0, X_1, …]` is `joyalPolyRat p n`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.13.
Catalogue: nt-con-joyal-s-n-operations. -/
noncomputable def joyalPoly [Fact p.Prime] (n : ℕ) : MvPolynomial ℕ ℤ :=
  .ofCoeff <| .mapRange Rat.num (Rat.num_intCast 0) <| AddMonoidAlgebra.coeff <| joyalPolyRat p n

/-- Joyal's operation `δ_n : R → R` on a δ-ring. It is `J_n(x, δx, δ²x, …)`, so `δ_0 = id`,
`δ_1 = δ`, and `φ^n(x) = ∑_{i ≤ n} p^i δ_i(x)^{p^{n-i}}`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.13.
Catalogue: nt-con-joyal-s-n-operations. -/
noncomputable def joyalOp [Fact p.Prime] (D : DeltaStructure p R) (n : ℕ) (x : R) : R :=
  aeval (fun i => D.delta^[i] x) (joyalPoly p n)

/-- The canonical map `w_R : R → W(R)` of a δ-ring into its `p`-typical Witt vectors. In Witt
coordinates it is `x ↦ (δ_0 x, δ_1 x, δ_2 x, …) = (x, δ x, …)`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.7.
Catalogue: nt-con-canonical-map-w-r-r-w-r-for-a-ring-r. -/
noncomputable def toWitt [Fact p.Prime] (D : DeltaStructure p R) (x : R) : WittVector p R :=
  WittVector.mk p fun n => D.joyalOp n x

/-- `(F, D)` is the free δ-ring on `ι : S → F`, written `ℤ{S}`. For every δ-ring `(T, E)` and every
map `f : S → T`, there is a unique δ-map `g : F → T` with `g ∘ ι = f`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Notation 2.8.
Catalogue: nt-not-notation-and-for-free-and-quotient-rings. -/
def IsFree {F : Type u} [CommRing F] (D : DeltaStructure p F) {S : Type*} (ι : S → F) : Prop :=
  ∀ (T : Type u) [CommRing T] (E : DeltaStructure p T) (f : S → T),
    ∃! g : D.Hom E, ⇑g.toRingHom ∘ ι = f

/-- `q : (A, D) → (Q, E)` is the δ-quotient `A/(s)_δ`, the pushout that kills `s` in δ-rings. The
δ-map `q` kills `s`, and every δ-map out of `A` that kills `s` factors uniquely through `q`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Notation 2.8.
Catalogue: nt-not-notation-and-for-free-and-quotient-rings. -/
def IsQuotient {A : Type*} {Q : Type v} [CommRing A] [CommRing Q] {D : DeltaStructure p A}
    {E : DeltaStructure p Q} (q : D.Hom E) (s : Set A) : Prop :=
  (∀ a ∈ s, q.toRingHom a = 0) ∧
    ∀ (T : Type v) [CommRing T] (G : DeltaStructure p T) (g : D.Hom G),
      (∀ a ∈ s, g.toRingHom a = 0) →
        ∃! h : E.Hom G, ∀ a, h.toRingHom (q.toRingHom a) = g.toRingHom a

end DeltaStructure
