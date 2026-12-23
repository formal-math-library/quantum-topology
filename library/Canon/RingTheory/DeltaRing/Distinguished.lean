import Canon.RingTheory.DeltaRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic

open Nat

universe u

namespace DeltaStructure

variable {p : ℕ} {A : Type*} [CommRing A]

/-- An element `d` of a δ-ring `(A, D)` is distinguished if `δ(d)` is a unit of `A`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.3, Definition 2.19.
Catalogue: nt-def-distinguished-element. -/
def IsDistinguished (D : DeltaStructure p A) (d : A) : Prop :=
  IsUnit (D.delta d)

/-- `(A, D, d)` is the universal δ-ring with a distinguished element, `ℤ_(p){d, δ(d)⁻¹}`: `A` is a
`ℤ_(p)`-algebra, `d` is distinguished, and for every `ℤ_(p)`-algebra `T` with a δ-structure `E` and
every distinguished `e ∈ T` there is a unique δ-map `g : A → T` with `g(d) = e`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.3, Example 2.21.
Catalogue: nt-con-universal-ring-equipped-with-a-distinguished-element. -/
def IsUniversalDistinguished {A : Type u} [CommRing A] (D : DeltaStructure p A) (d : A) : Prop :=
  (∀ n : ℕ, n.Coprime p → IsUnit (n : A)) ∧ D.IsDistinguished d ∧
    ∀ (T : Type u) [CommRing T] (E : DeltaStructure p T) (e : T),
      (∀ n : ℕ, n.Coprime p → IsUnit (n : T)) → E.IsDistinguished e →
        ∃! g : D.Hom E, g.toRingHom d = e

/-- A δ-ring `(A, D)` is perfect if its Frobenius lift `D.frobenius` is bijective.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Definition 2.26.
Catalogue: nt-def-perfect-ring. -/
def IsPerfect (D : DeltaStructure p A) : Prop :=
  Function.Bijective D.frobenius

/-- The δ-map `f : (A, D) → (B, E)` exhibits `(B, E)` as the perfection `A^perf = colim_φ A`: `B` is
perfect and every δ-map from `A` to a perfect δ-ring factors uniquely through `f`. This is the
universal property of the unit of the adjunction whose right adjoint is the inclusion of
perfect δ-rings into δ-rings.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Remark 2.27.
Catalogue: nt-con-perfection-of-a-ring. -/
def IsColimitPerfection {B : Type u} [CommRing B] {D : DeltaStructure p A}
    {E : DeltaStructure p B} (f : D.Hom E) : Prop :=
  E.IsPerfect ∧ ∀ (T : Type u) [CommRing T] (G : DeltaStructure p T), G.IsPerfect →
    ∀ g : D.Hom G, ∃! h : E.Hom G, ∀ a, h.toRingHom (f.toRingHom a) = g.toRingHom a

/-- The δ-map `f : (B, E) → (A, D)` exhibits `(B, E)` as the perfection `A_perf = lim_φ A`: `B` is
perfect and every δ-map from a perfect δ-ring to `A` factors uniquely through `f`. This is the
universal property of the counit of the adjunction whose left adjoint is the inclusion of
perfect δ-rings into δ-rings.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.4, Remark 2.27.
Catalogue: nt-con-perfection-of-a-ring. -/
def IsLimitPerfection {B : Type u} [CommRing B] {D : DeltaStructure p A}
    {E : DeltaStructure p B} (f : E.Hom D) : Prop :=
  E.IsPerfect ∧ ∀ (T : Type u) [CommRing T] (G : DeltaStructure p T), G.IsPerfect →
    ∀ g : G.Hom D, ∃! h : G.Hom E, ∀ t, f.toRingHom (h.toRingHom t) = g.toRingHom t

end DeltaStructure

variable (p : ℕ) {A : Type*} [CommRing A]

/-- The `n`-th divided power `γ_n(x) = x^n/n!` of `x ∈ A`, an element of `A[1/p]`. It is
`(n!)⁻¹ x^n` with Mathlib's `Ring.inverse`. When `A` is a `ℤ_(p)`-algebra, `n!` is a unit of `A[1/p]`
and this is the usual divided power. Otherwise `Ring.inverse` gives the junk value `0` whenever `n!`
is not a unit.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.5, unnumbered.
Catalogue: nt-def-divided-power. -/
noncomputable def dividedPower (n : ℕ) (x : A) : Localization.Away (p : A) :=
  Ring.inverse (n ! : Localization.Away (p : A)) * algebraMap A (Localization.Away (p : A)) x ^ n
