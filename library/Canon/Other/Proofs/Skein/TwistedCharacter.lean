import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Skein.SpinStructure

/-!
# The twisted character variety

The quotient of pairs of an `SL₂(ℂ)`-character and a spin structure by `H¹(F; ℤ/2)`, and the
trace that a twisted character gives to a closed curve with tangent direction.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- A pair of a character and a spin structure is moved to another by a class `α` in
`H¹(F; ℤ/2)`: the character is multiplied by the signs of `α` and the spin structure twisted. -/
def AreTwistRelated {v₀ : NonzeroTangent I F}
    (p q : CharacterVariety.characterVariety (FundamentalGroup F (NonzeroTangent.proj I F v₀)) ×
      SpinStructure v₀) : Prop :=
  ∃ α : FundamentalGroup F (NonzeroTangent.proj I F v₀) →* ℤˣ,
    (∀ g, q.1.1 g = (((α g : ℤˣ) : ℤ) : ℂ) * p.1.1 g) ∧ q.2 = p.2.twist α

/-- The twisted (spin) `PSL₂(ℂ)` character variety: pairs of an `SL₂(ℂ)`-character of the
fundamental group and a spin structure, up to the simultaneous action of `H¹(F; ℤ/2)`.


-/
def TwistedCharacterVariety (v₀ : NonzeroTangent I F) : Type _ :=
  Quot (AreTwistRelated (v₀ := v₀))

/-- The class of a character and a spin structure. -/
def TwistedCharacterVariety.mk {v₀ : NonzeroTangent I F}
    (χ : CharacterVariety.characterVariety (FundamentalGroup F (NonzeroTangent.proj I F v₀)))
    (σ : SpinStructure v₀) : TwistedCharacterVariety v₀ :=
  Quot.mk _ (χ, σ)

/-- The value `σ(g) χ(ḡ)` at the loop `g` of the class of `(χ, σ)`, with `σ(g) = ±1` and `ḡ` the
loop of feet: for the loop of velocities of a knot `K` it is the value `(-1) ^ σ(K) Tr r(K)` on
`[K]` of the algebra map `S₊₁ → ℂ` that Bonahon and Wong compose from a character and Barrett's
isomorphism, so a small trivial circle has value `-2`. -/
def TwistedCharacterVariety.traceMap {v₀ : NonzeroTangent I F}
    (r : TwistedCharacterVariety v₀) (g : FundamentalGroup (NonzeroTangent I F) v₀) : ℂ :=
  Quot.lift (fun p => (((p.2.sign g : ℤˣ) : ℤ) : ℂ) *
      p.1.1 (FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g)) (fun p q ⟨α, hχ, hσ⟩ => by
    have h1 : ∀ u : ℤˣ, ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := fun u => by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    simp only [hχ, hσ, SpinStructure.twist, MonoidHom.mul_apply, MonoidHom.comp_apply,
      Units.val_mul, Int.cast_mul]
    linear_combination
      (-((((p.2.sign g : ℤˣ) : ℤ) : ℂ) *
        p.1.1 (FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g))) *
        h1 (α (FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g))) r

/-- The trace `Tr r(K)` of a twisted character `r` on a closed curve, with which the classical
shadow is `ρ (T_N [K]) = -Tr r(K)`, read off at the loop `g` of the velocities of `K`: it is
`-(-1) ^ σ(K) Tr χ(K)`, minus the value of `traceMap` on `[K]`.


-/
def TwistedCharacterVariety.twistedTrace {v₀ : NonzeroTangent I F}
    (r : TwistedCharacterVariety v₀) (g : FundamentalGroup (NonzeroTangent I F) v₀) : ℂ :=
  -r.traceMap g

end Canon
