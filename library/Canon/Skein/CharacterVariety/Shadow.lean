import Canon.Skein.Algebra.LocalBasis
import Canon.Skein.CharacterVariety.Reduced
import Canon.Skein.Representation.ClassicalShadow

open MvPolynomial Matrix Set MatrixGroups
open scoped Manifold ContDiff

noncomputable section

namespace Skein


def fourthPowerOrder {M : Type*} [Monoid M] (ζ : M) : ℕ := orderOf (ζ ^ 4)

def squareOrder {M : Type*} [Monoid M] (ζ : M) : ℕ := orderOf (ζ ^ 2)

def frobeniusRoot {M : Type*} [Monoid M] (ζ : M) : M := ζ ^ (fourthPowerOrder ζ ^ 2)

variable (G : Type*) [Group G]

abbrev SignCohomology : Type _ := G →* ℤˣ

variable {G} (R : Type*) [CommRing R]

def signTwist {S : Type*} [CommRing S] (u : G →* ℤˣ) (ρ : G →* SL(2, S)) : G →* SL(2, S) :=
  MonoidHom.mk' (fun g => ⟨((u g : ℤ) : S) • (ρ g : Matrix (Fin 2) (Fin 2) S), by
      rw [det_smul, SpecialLinearGroup.det_coe, mul_one, Fintype.card_fin, ← Int.cast_pow,
        ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]⟩)
    fun g h => Subtype.ext <| by
      change ((u (g * h) : ℤ) : S) • (ρ (g * h) : Matrix (Fin 2) (Fin 2) S) =
        ((u g : ℤ) : S) • (ρ g : Matrix _ _ S) * (((u h : ℤ) : S) • (ρ h : Matrix _ _ S))
      rw [map_mul, map_mul, Units.val_mul, Int.cast_mul, SpecialLinearGroup.coe_mul,
        smul_mul_smul_comm]

def signTwistRepRing (u : G →* ℤˣ) : SLRepRing R 2 G →ₐ[R] SLRepRing R 2 G :=
  SLRepRing.lift (signTwist u (universalRep R 2 G))

def signTwistCharacterRing (u : G →* ℤˣ) : characterRing R 2 G ≃ₐ[R] characterRing R 2 G :=
  let t := signTwistRepRing R u
  let j := fun g : G => (universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G))
  let B := fun C : GL (Fin 2) R => (GeneralLinearGroup.map (algebraMap R (SLRepRing R 2 G)) C :
    Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G))
  have ht : ∀ g i k, t (j g i k) = ((u g : ℤ) : SLRepRing R 2 G) * j g i k := fun g i k =>
    aeval_X (R := R) _ (g, i, k)
  have hB : ∀ C i k, t (B C i k) = B C i k := fun C i k => by
    rw [show B C i k = algebraMap R _ ((C : Matrix _ _ R) i k) from rfl]; exact t.commutes _
  have ht2 : t.comp t = AlgHom.id R _ := Ideal.Quotient.algHom_ext R <|
    MvPolynomial.algHom_ext fun ⟨g, i, k⟩ => by
      change t (t (j g i k)) = j g i k
      rw [ht, map_mul, map_intCast, ht, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
  have hc : ∀ C, (conjAction R 2 G C).comp t = t.comp (conjAction R 2 G C) := fun C =>
    Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun ⟨g, i, k⟩ => by
      have hC : ∀ i k, conjAction R 2 G C (j g i k) = (B C⁻¹ * j g * B C) i k := fun i k =>
        aeval_X (R := R) _ (g, i, k)
      change conjAction R 2 G C (t (j g i k)) = t (conjAction R 2 G C (j g i k))
      rw [ht, map_mul, map_intCast, hC]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, ht, hB]
      ring
  let f : characterRing R 2 G →ₐ[R] characterRing R 2 G :=
    (t.comp (characterRing R 2 G).val).codRestrict _ fun x => Algebra.mem_iInf.2 fun C =>
      (AlgHom.mem_equalizer _ _ _).2 <| by
        have hx := (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 x.2 C)
        have h := DFunLike.congr_fun (hc C) x.1
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Subalgebra.coe_val] at hx h ⊢
        rw [h, hx]
  AlgEquiv.ofAlgHom f f (AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun ht2 x.1))
    (AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun ht2 x.1))

def sl2CharacterVariety.signTwist (u : G →* ℤˣ) (x : sl2CharacterVariety G) :
    sl2CharacterVariety G :=
  ⟨x.asIdeal.comap (signTwistCharacterRing ℂ u), by have := x.isMaximal; infer_instance⟩

def twistInvariantCharacterRing (H : Subgroup (G →* ℤˣ)) : Subalgebra R (characterRing R 2 G) :=
  ⨅ u : H, AlgHom.equalizer (signTwistCharacterRing R u.1).toAlgHom (AlgHom.id R _)

end Skein

namespace Kauffman

variable {g : ℕ} {V : Finset (ClosedSurface g)}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (φ : F ≃ₜ FiniteTypeSurface g V)
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1))
  (R : Type*) [CommRing R] (A : Rˣ)

def SkeinAlgebra.peripheralMonomial {n : ℕ} (e : Fin n ≃ V)
    (P : ∀ v : V, {K : FramedLink (F × Ioo (-1 : ℝ) 1) //
      FiniteTypeSurface.IsPunctureLoop v.1 (SurfaceFramedLink.transport φ K)}) (r : V → ℕ) :
    SkeinAlgebra F o R A :=
  (List.ofFn fun i => SkeinAlgebra.of F o R A (P (e i)).1 ^ r (e i)).prod

end Kauffman
