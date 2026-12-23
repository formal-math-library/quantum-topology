import Canon.Skein.CharacterVariety.Shadow
import Canon.Skein.CharacterVariety.Shadow.Sanity

open scoped MatrixGroups

namespace Skein.Shadow.FurtherChecks

section Twist

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

/-- The evaluation `lift ρ` sends the universal entry `x^g_{ik}` to `ρ(g)_{ik}`. -/
theorem lift_universalRep_entry {S : Type*} [CommRing S] [Algebra R S] (ρ : G →* SL(2, S))
    (g : G) (i k : Fin 2) :
    (SLRepRing.lift ρ : SLRepRing R 2 G →ₐ[R] S)
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k) =
      (ρ g : Matrix (Fin 2) (Fin 2) S) i k :=
  MvPolynomial.aeval_X (R := R) _ (g, i, k)

/-- The comorphism form of the sign twist on the representation ring. For every `R`-algebra `S`
and every `ρ : G →* SL(2, S)`, evaluating at `ρ` after the twist `h_{u ∗ j}` is evaluating at
`u ∗ ρ`: `(lift ρ).comp (signTwistRepRing R u) = lift (u ∗ ρ)`. This concerns the comorphism, the
pullback of functions along `ρ ↦ u ∗ ρ`, and not the map on points. -/
theorem lift_comp_signTwistRepRing {S : Type*} [CommRing S] [Algebra R S] (u : G →* ℤˣ)
    (ρ : G →* SL(2, S)) :
    (SLRepRing.lift ρ : SLRepRing R 2 G →ₐ[R] S).comp (signTwistRepRing R u) =
      (SLRepRing.lift (Skein.signTwist u ρ) : SLRepRing R 2 G →ₐ[R] S) :=
  Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun ⟨g, i, k⟩ => by
    change (SLRepRing.lift ρ : SLRepRing R 2 G →ₐ[R] S) (signTwistRepRing R u
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k)) =
      (SLRepRing.lift (Skein.signTwist u ρ) : SLRepRing R 2 G →ₐ[R] S)
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k)
    rw [signTwistRepRing_universalRep, map_mul, map_intCast, lift_universalRep_entry,
      lift_universalRep_entry]
    rfl

/-- The twist on the character ring is the restriction of the twist on the representation ring.
The underlying element of `signTwistCharacterRing R u x` is `signTwistRepRing R u x`. This is the
comorphism of the action of `u`. -/
theorem signTwistCharacterRing_val (u : G →* ℤˣ) (x : characterRing R 2 G) :
    (signTwistCharacterRing R u x).1 = signTwistRepRing R u x.1 :=
  rfl

/-- The comorphism of the action of `u` sends the trace function `t_g` to `u(g) t_g`:
`signTwistCharacterRing R u (tr g) = u(g) · tr g`. -/
theorem signTwistCharacterRing_characterTrace (u : G →* ℤˣ) (g : G) :
    signTwistCharacterRing R u (characterTrace R 2 G g) =
      ((u g : ℤ) : characterRing R 2 G) * characterTrace R 2 G g := by
  apply Subtype.ext
  change signTwistRepRing R u
      (universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)).trace =
    (characterRing R 2 G).val (((u g : ℤ) : characterRing R 2 G) * characterTrace R 2 G g)
  rw [map_mul, map_intCast]
  change _ = _ * (universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)).trace
  rw [Matrix.trace_fin_two, map_add, signTwistRepRing_universalRep,
    signTwistRepRing_universalRep, mul_add]

/-- The product law on the representation ring:
`signTwistRepRing R (u * v) = signTwistRepRing R u ∘ signTwistRepRing R v`. -/
theorem signTwistRepRing_mul (u v : G →* ℤˣ) :
    signTwistRepRing R (u * v) = (signTwistRepRing R u).comp (signTwistRepRing R v) :=
  Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun ⟨g, i, k⟩ => by
    change signTwistRepRing R (u * v)
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k) =
      signTwistRepRing R u (signTwistRepRing R v
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k))
    rw [signTwistRepRing_universalRep, signTwistRepRing_universalRep, map_mul, map_intCast,
      signTwistRepRing_universalRep, MonoidHom.mul_apply, Units.val_mul, Int.cast_mul]
    ring

/-- The product law on the character ring: `σ_{u v}(x) = σ_u(σ_v(x))`. -/
theorem signTwistCharacterRing_mul (u v : G →* ℤˣ) (x : characterRing R 2 G) :
    signTwistCharacterRing R (u * v) x =
      signTwistCharacterRing R u (signTwistCharacterRing R v x) :=
  Subtype.ext (DFunLike.congr_fun (signTwistRepRing_mul R u v) x.1)

/-- The action law for the trivial class: `signTwist 1 = id` on `X(G)`. -/
theorem sl2CharacterVariety_signTwist_one_eq_id :
    sl2CharacterVariety.signTwist (1 : G →* ℤˣ) = id :=
  funext fun x => sl2CharacterVariety.signTwist_one x

/-- The action law for products:
`signTwist (u * v) = signTwist u ∘ signTwist v` on `X(G)`. -/
theorem sl2CharacterVariety_signTwist_mul (u v : G →* ℤˣ) :
    sl2CharacterVariety.signTwist (u * v) =
      sl2CharacterVariety.signTwist u ∘ sl2CharacterVariety.signTwist v := by
  funext x
  refine MaximalSpectrum.ext (Ideal.ext fun z => ?_)
  change signTwistCharacterRing ℂ (u * v) z ∈ x.asIdeal ↔
    signTwistCharacterRing ℂ v (signTwistCharacterRing ℂ u z) ∈ x.asIdeal
  rw [mul_comm u v, signTwistCharacterRing_mul]

end Twist

end Skein.Shadow.FurtherChecks
