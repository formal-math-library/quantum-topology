/-
The twisted character variety of a surface: characters twisted by spin structures.
-/
import Canon.Surface.SpinStructure
import Canon.CharacterVariety.Character
import Canon.Skein.CurveClass
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Twisted characters of a surface

For a connected surface `S`, the group `H¹(S; ℤ/2)` of homomorphisms `π₁(S) →* {1, -1}` acts on the
`SL₂(ℂ)`-characters of `π₁(S)` (multiply the representation by the sign) and on the spin structures
of `S`.  The twisted character variety is the quotient of the product of the set of characters
with the set of spin structures by the diagonal action.  A twisted character has a well-defined
trace on every loop of nonzero tangent vectors, in particular on the tangent lift of a closed
curve on `S`.  A representation of the Kauffman bracket skein algebra of `S` at a root of unity
`A` sends the class of a simple closed curve, threaded by a Chebyshev polynomial, to a scalar
operator; when these scalars are minus the traces of a twisted character on the curves, the
twisted character is the classical shadow of the representation.

## Main definitions

* `Surface.SpinStructureB.twist α ξ`: the action of `α ∈ H¹(S; ℤ/2)`, a homomorphism
  `π₁(S, x₀) →* ℤˣ`, on spin structures.
* `Skein.TwistedCharacter I S v₀`: the twisted characters of the surface `S`.
* `Skein.TwistedCharacter.mk χ ξ`: the twisted character of a character `χ` and a spin
  structure `ξ`.
* `Skein.TwistedCharacter.trace r g`: the trace of the twisted character `r` on a class `g` of
  loops of nonzero tangent vectors.
* `Skein.TwistedCharacter.IsClassicalShadow o A ρ r`: the twisted character `r` is the classical
  shadow of the representation `ρ` of the skein algebra.
-/

open scoped Manifold ContDiff

noncomputable section

open Manifold Manifold.PuncturedTangentBundle

section Variety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S]

variable {I S} in
/-- The action of the first cohomology group `H¹(S; ℤ/2)` on spin structures: a homomorphism
`α : π₁(S, x₀) →* ℤˣ`, where `x₀` is the foot point of `v₀`, sends the spin structure `ξ` to
`g ↦ ξ g * α (p g)`, with `p : π₁(T⁰S, v₀) → π₁(S, x₀)` induced by the bundle projection. -/
def Surface.SpinStructureB.twist {v₀ : PuncturedTangentBundle I S}
    (α : FundamentalGroup S (proj v₀) →* ℤˣ) (ξ : Surface.SpinStructureB I S v₀) :
    Surface.SpinStructureB I S v₀ :=
  ⟨ξ.1 * α.comp (FundamentalGroup.map proj v₀), fun v e h g hg => by
    have h1 : FundamentalGroup.map (proj (I := I) (M := S)) v₀ g = 1 :=
      ((FundamentalGroup.representsLoop_const_iff v.1.1).1 (hg.map proj)).2
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, h1, map_one, mul_one]
    exact ξ.2 v e h g hg, ξ.isOrientable⟩

namespace Skein

open Surface

/-- The relation on pairs (character, spin structure) whose classes are the twisted characters:
`(χ₁, ξ₁)` and `(χ₂, ξ₂)` are related when some `α : π₁(S, x₀) →* {1, -1}` carries the first to
the second, that is `ξ₂ = SpinStructureB.twist α ξ₁` and `χ₂ γ = α γ * χ₁ γ` for all `γ`. -/
def twistedCharacterSetoid (v₀ : PuncturedTangentBundle I S) :
    Setoid (CharacterVariety.characterSet (FundamentalGroup S (proj v₀)) ×
      SpinStructureB I S v₀) where
  r a b := ∃ α : FundamentalGroup S (proj v₀) →* ℤˣ,
    b.2 = a.2.twist α ∧ ∀ γ, b.1.1 γ = (((α γ : ℤˣ) : ℤ) : ℂ) * a.1.1 γ
  iseqv := by
    refine ⟨fun a => ⟨1, ?_, fun γ => ?_⟩, ?_, ?_⟩
    · refine SpinStructureB.ext (MonoidHom.ext fun g => ?_)
      show a.2.1 g = a.2.1 g *
        (1 : FundamentalGroup S (proj v₀) →* ℤˣ) (FundamentalGroup.map proj v₀ g)
      rw [MonoidHom.one_apply, mul_one]
    · rw [MonoidHom.one_apply]
      simp
    · rintro a b ⟨α, h1, h2⟩
      refine ⟨α, ?_, fun γ => ?_⟩
      · rw [h1]
        apply SpinStructureB.ext
        ext g
        simp only [SpinStructureB.twist, MonoidHom.mul_apply, MonoidHom.comp_apply, mul_assoc,
          Int.units_mul_self, mul_one]
      · rw [h2 γ, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
    · rintro a b c ⟨α, h1, h2⟩ ⟨β, h3, h4⟩
      refine ⟨α * β, ?_, fun γ => ?_⟩
      · rw [h3, h1]
        apply SpinStructureB.ext
        ext g
        simp only [SpinStructureB.twist, MonoidHom.mul_apply, MonoidHom.comp_apply, mul_assoc]
      · rw [h4 γ, h2 γ, MonoidHom.mul_apply, Units.val_mul, Int.cast_mul]
        ring

/-- The twisted character variety of the connected surface `S`: the quotient of the set of pairs `(χ, ξ)`,
with `χ` an `SL₂(ℂ)`-character of the fundamental group `π₁(S, x₀)` and `ξ` a spin structure on
`S`, by the action of `H¹(S; ℤ/2)`.  A class `α`, a homomorphism `π₁(S, x₀) →* {1, -1}`, sends
`(χ, ξ)` to `(α · χ, α · ξ)`, where `(α · χ) γ = α γ * χ γ` is the character of the representation
`γ ↦ α γ • r γ` if `χ` is the character of `r`, and `α · ξ = SpinStructureB.twist α ξ`.  Here `x₀`
is the foot point of the nonzero tangent vector `v₀` at which the spin structures are based.  The
group `π₁(S, x₀)` and a spin structure at one base vector see one component only, so the variety
is defined for connected surfaces; it is empty on a non-orientable one, which has no spin
structure.

See more: bonahon-wong-representations-I p.12
See more: bonahon-wong-representations-I p.11
Convention: `S` is connected, as the source's π₁(S) asks; it has none if non-orientable (no spin structure), outside the source; characters are trace functions on π₁ at the foot point of `v₀`, so representations with equal traces give one point. -/
def TwistedCharacter (v₀ : PuncturedTangentBundle I S) : Type _ :=
  Quotient (twistedCharacterSetoid I S v₀)

variable {I S}
variable {v₀ : PuncturedTangentBundle I S}

/-- The twisted character represented by a character `χ` of `π₁(S, x₀)` and a spin structure
`ξ`. -/
def TwistedCharacter.mk (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (ξ : SpinStructureB I S v₀) : TwistedCharacter I S v₀ :=
  Quotient.mk (twistedCharacterSetoid I S v₀) (χ, ξ)

/-- The trace `Tr r(K)` of a twisted character `r` on a closed curve `K`, defined on the loops
of nonzero tangent vectors: for `r` the class of `(χ, ξ)` and `g` an element of the fundamental
group of the bundle of nonzero tangent vectors, it is `-(ξ g * χ (p g))`, where `p g` is the
image of `g` in `π₁(S, x₀)`.  When `g` represents the tangent lift of a closed curve `K` on `S`,
`ξ g = (-1)^σ(K)` is the monodromy of the vertical framing of `K` with respect to the spin
structure and `χ (p g)` is the trace of the character on `K`.  The value is therefore minus the
value `(-1)^σ(K) Tr r̂(K)` on the class of `K` of the trace map `Tr_r = Tr_r̂ ∘ B_σ` of the skein
algebra at `A = 1`, in accordance with the source's identity `Tr_r(K) = -Tr r(K)`.  A
contractible simple closed curve has trace `2`. -/
def TwistedCharacter.trace (r : TwistedCharacter I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) : ℂ :=
  Quotient.liftOn r
    (fun p => -((((p.2.1 g : ℤˣ) : ℤ) : ℂ) * p.1.1 (FundamentalGroup.map proj v₀ g)))
    (by
      rintro a b ⟨α, h1, h2⟩
      have h3 : b.2.1 g = a.2.1 g * α (FundamentalGroup.map proj v₀ g) := by
        rw [h1]
        rfl
      have h4 : ((((α (FundamentalGroup.map proj v₀ g) : ℤˣ) : ℤ) : ℂ)) *
          ((((α (FundamentalGroup.map proj v₀ g) : ℤˣ) : ℤ) : ℂ)) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      show -((((a.2.1 g : ℤˣ) : ℤ) : ℂ) * a.1.1 (FundamentalGroup.map proj v₀ g)) =
        -((((b.2.1 g : ℤˣ) : ℤ) : ℂ) * b.1.1 (FundamentalGroup.map proj v₀ g))
      rw [h2, h3, Units.val_mul, Int.cast_mul]
      linear_combination
        ((((a.2.1 g : ℤˣ) : ℤ) : ℂ) * a.1.1 (FundamentalGroup.map proj v₀ g)) * h4)

end Skein

end Variety

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [ConnectedSpace S]

/-- The twisted character `r` of the oriented surface `S` is the *classical shadow* of the
representation `ρ` of the Kauffman bracket skein algebra of `S` with parameter `A`: for every
simple closed curve `γ` of `S`, the Chebyshev polynomial `T_N` evaluated at the operator `ρ [γ]`
is minus the trace of `r` on `γ` times the identity.  Here `[γ]` is the class of the knot over
`γ` with vertical framing, `T_N` is the Chebyshev polynomial of the first kind normalised by
`T_0 = 2`, `T_1 = x`, `T_n = x T_{n-1} - T_{n-2}`, `N` is the order of `A ^ 2`, and the trace of
`r` on `γ` is its trace on the elements of the fundamental group of the bundle of nonzero
tangent vectors that represent the tangent lift of `γ`, the loop of the velocity vectors of `γ`.

The relation involves `ρ` and `r` alone, and the hypotheses of the theorem of Bonahon and Wong
are not part of it.  When `A ^ 2` is not a root of unity, `N = 0` and `T_0` is the constant `2`.
On the zero space every twisted character satisfies the relation.  As `ρ` is a homomorphism of
algebras, `T_N (ρ [γ])` is also the image under `ρ` of `T_N` evaluated at `[γ]` in the skein
algebra.

See more: bonahon-wong-representations-I p.3
See more: bonahon-wong-representations-I p.13
See more: bonahon-wong-representations-I p.11
Convention: `Tr r(K) = -ξ(g) χ(p g)` for `r` the class of `(χ, ξ)` and all `g` representing the tangent lift of `K`, so the trace map `Tr_r` of p.11 is `-Tr r(K)` on `K` (p.13); `N` is the order of `A ^ 2` (`N = 0`, `T_0 = 2` if infinite); curves are smooth, regular, injective, interior. -/
def TwistedCharacter.IsClassicalShadow [T2Space S] (o : Manifold.Orientation I S) (A : ℂˣ)
    {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    {v₀ : PuncturedTangentBundle I S} (r : TwistedCharacter I S v₀) : Prop :=
  ∀ γ : C(Circle, S), Function.Injective γ →
    ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
      (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
      (∀ z, I.IsInteriorPoint (γ z)) →
      ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
        FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg) →
          Polynomial.aeval (ρ (curveClass o ℂ A (Set.range γ)))
              (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) =
            -(r.trace h) • (1 : Module.End ℂ V)

end Skein
