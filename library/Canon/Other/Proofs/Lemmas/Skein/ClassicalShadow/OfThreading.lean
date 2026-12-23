import Canon.Other.Proofs.Lemmas.Manifold.FinitePuncturesGroup
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadingHom
import Canon.Other.Proofs.Lemmas.Skein.ClassicalShadow.OfFrobenius
import Canon.Other.Proofs.Lemmas.Skein.Generation

/-!
# The classical shadow from the threaded crossing relation

For `A²` a primitive root of unity of odd order `N` with `A ^ N = -1`, an irreducible
representation of the skein algebra of a surface of finite type has exactly one classical shadow
as soon as threaded crossings resolve at `-1` and the threaded simple curves are central.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial

namespace Canon

variable {A : ℂˣ} {N : ℕ}

/-- If `A²` is a primitive root of unity of odd order `N`, so is `A⁴`. -/
theorem isPrimitiveRoot_pow_four_of_sq (hN : Odd N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N) :
    IsPrimitiveRoot ((A : ℂ) ^ 4) N := by
  have h := hA.pow_of_coprime 2 hN.coprime_two_left
  rwa [← pow_mul] at h

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [PathConnectedSpace F]
  {o : ManifoldOrientation I F} {x₀ : F}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Classical shadow theorem, reduced to the skein theory.** -/
theorem existsUnique_isClassicalShadow_of_threading (hF : IsFiniteTypeSurface I F) (hN : Odd N)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N) (hAN : (A : ℂ) ^ N = -1)
    (hK : ∀ L LA LB x xA xB, Skein.IsKauffmanTriple (Skein.thickeningOrientation o) L LA LB →
      SkeinModule.IsThreading (Skein.thickeningOrientation o) A (Chebyshev.C ℂ (N : ℤ)) L x →
      SkeinModule.IsThreading (Skein.thickeningOrientation o) A (Chebyshev.C ℂ (N : ℤ)) LA xA →
      SkeinModule.IsThreading (Skein.thickeningOrientation o) A (Chebyshev.C ℂ (N : ℤ)) LB xB →
      x = ((A ^ N ^ 2 : ℂˣ) : ℂ) • xA + (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • xB)
    (hcentral : ∀ γ : SimpleClosedCurve I F,
      Polynomial.aeval (γ.skein o ℂ A) (Chebyshev.C ℂ (N : ℤ)) ∈
        Subalgebra.center ℂ (SkeinAlgebra o ℂ A))
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ V)) :
    ∃! r : CharacterVariety.characterVariety (FundamentalGroup F x₀),
      IsClassicalShadow ρ r := by
  have : T2Space F := hF.t2Space
  have := hF.fundamentalGroup_fg x₀
  have hε := units_pow_sq_eq_neg_one hN hAN
  obtain ⟨Ch, hCh, -⟩ := exists_chebyshevFrobenius_isThreading (o := o) hN.pos
    (isPrimitiveRoot_pow_four_of_sq hN hA) hK
  revert Ch
  rw [hε]
  exact fun Ch hCh => existsUnique_isClassicalShadow_of_chebyshevFrobenius hF.1 hA Ch hCh hcentral
    (adjoin_simpleClosedCurve_eq_top o ℂ (-1) hF.1) ρ hρ

end SkeinAlgebra

end Canon

end
