/-
The classical shadow theorem of Bonahon and Wong for representations of the Kauffman bracket
skein algebra: proofs.
-/
import Canon.Skein.ClassicalShadow.Statements
import Canon.Lemmas.RepresentationTheory.CentralScalar
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShadowCharacter
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShadowUnique
import Canon.Lemmas.Surface.PuncturedType

/-!
# The classical shadow: proof

Let `A ^ 2` be a primitive `N`-th root of unity with `N` odd and `A ^ N = -1`, so that
`A ^ (N ^ 2) = -1`.  The Chebyshev-Frobenius homomorphism from the skein algebra at `-1` to the
skein algebra at `A` has central image, so an irreducible finite-dimensional representation `ρ`
composed with it is a homomorphism of algebras `χ` from the skein algebra at `-1` to `ℂ`, times
the identity.  Such a homomorphism is minus the trace of a character of the fundamental group on
every simple closed curve, and a character is determined by its values on the simple closed
curves: this character is the classical shadow.
-/

open scoped Manifold ContDiff
open Polynomial

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- The classical shadow theorem of Bonahon and Wong, case `A ^ N = -1`; proved.  Every
irreducible representation of the Kauffman bracket skein algebra of an oriented surface of finite
type on a finite-dimensional complex vector space has exactly one classical shadow among the
`SL₂(ℂ)`-characters of the fundamental group of the surface.

Route: the source derives the theorem from its Theorem 16, whose proof cites its Theorem 12 (the
Chebyshev homomorphism from the skein algebra at `ε = A ^ (N ^ 2)` to the skein algebra at `A`), its
Theorem 10 (threading `T_N` gives central elements), Schur's lemma and its Proposition 15 (Helling;
Bullock, Frohman, Kania-Bartoszyńska, Przytycki, Sikora: the homomorphisms from the skein algebra at
`-1` to `ℂ` are the trace maps of the characters). Theorems 12 and 10 are
`Skein.KCF.exists_algHom_isChebyshevFrobenius_center`, with
`Skein.IsChebyshevFrobenius.map_curveClass` for the value on a simple closed curve; Schur's lemma is
`Representation.exists_algHom_eq_smul_one`; the existence half of Proposition 15 is
`Skein.KCF.exists_character_of_algHom`, and its uniqueness half, on simple closed curves only, is
`Skein.KCF.character_eq_of_forall_simple_of_adjoin_eq_top` with
`Skein.KCF.adjoin_curveClass_eq_top`. Departures: Theorems 12 and 10 are not proved with the quantum
trace map of the source but by Lê's skein-theoretic route, the threading of `T_N` satisfying the
skein relations (`Skein.KCF.exists_isChebyshevFrobenius`) and commuting with simple closed curves
(`Skein.KCF.commute_aeval_chebyshev_curveClass`), centrality being deduced from the generation of
the skein algebra by simple closed curves; the source's uniqueness is read off all skeins, here the
shadow relation is asked on simple closed curves only, so uniqueness uses that a character is
determined by its values on the simple closed curves. -/
theorem existsUnique_isClassicalShadow_proved [T2Space S] (o : Manifold.Orientation I S) {g p : ℕ}
    (hS : Surface.IsOfType S g 0 p) (x₀ : S) (A : ℂˣ) {N : ℕ} (hN : Odd N)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N) (hAN : (A : ℂ) ^ N = -1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible
      (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →* Module.End ℂ V)) :
    ∃! r : CharacterVariety.characterSet (FundamentalGroup S x₀), IsClassicalShadow o A ρ r := by
  have := hS.t2Space
  have := hS.connectedSpace
  have := hS.boundarylessManifold I
  have hE : Module.finrank ℝ E = 2 := hS.finrank_eq_two I
  have hV : Nontrivial V := Representation.IsIrreducible.nontrivial_space _ hρ
  have hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N := by
    have h := hA.pow_of_coprime 2 (Nat.coprime_two_left.2 hN)
    rwa [← pow_mul] at h
  have h2N : (A : ℂ) ^ (2 * N) = 1 := by
    rw [mul_comm, pow_mul, hAN]
    norm_num
  have hε : A ^ N ^ 2 = (-1 : ℂˣ) := by
    ext
    rw [Units.val_pow_eq_pow_val, pow_two, pow_mul, hAN, hN.neg_one_pow]
    simp
  obtain ⟨Ch, hCh, hcen⟩ : ∃ Ch : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ A, IsChebyshevFrobenius N Ch.toLinearMap ∧
      ∀ x, Ch x ∈ Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A) := by
    have h := KCF.exists_algHom_isChebyshevFrobenius_center hE o A hN.pos hξ h2N
    rwa [hε] at h
  obtain ⟨χ, hχ⟩ := Representation.exists_algHom_eq_smul_one ρ hρ Ch hcen
  obtain ⟨r, hr, hrχ⟩ := KCF.exists_character_of_algHom hE o x₀ χ
  have hord : orderOf ((A : ℂ) ^ 2) = N := hA.eq_orderOf.symm
  have hex : IsClassicalShadow o A ρ ⟨r, hr⟩ := by
    refine ⟨hE, ChartedSpace.pathConnectedSpace_of_modelWithCorners I S,
      fun γ hinj hsm himm hint g hg => ?_⟩
    have e : Ch (curveClass o ℂ (-1) (Set.range γ)) =
        aeval (curveClass o ℂ A (Set.range γ)) (Chebyshev.C ℂ N) :=
      hCh.map_curveClass γ hinj hsm himm hint
    rw [hord, Polynomial.aeval_algHom_apply, ← e, hχ, hrχ γ hinj hsm himm hint g hg]
  refine ⟨⟨r, hr⟩, hex, ?_⟩
  rintro ⟨r', hr'⟩ h'
  refine Subtype.ext (KCF.character_eq_of_forall_simple_of_adjoin_eq_top hE o x₀
    (KCF.adjoin_curveClass_eq_top hE o ℂ (-1)) hr' hr fun γ hinj hsm himm hint g hg => ?_)
  have h3 : (-(r' g)) • (1 : Module.End ℂ V) = (-(r g)) • (1 : Module.End ℂ V) :=
    (h'.2.2 γ hinj hsm himm hint g hg).symm.trans (hex.2.2 γ hinj hsm himm hint g hg)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h4 : (-(r' g)) • v = (-(r g)) • v := by
    have := congrArg (fun T : Module.End ℂ V => T v) h3
    simpa using this
  exact neg_injective (smul_left_injective ℂ hv h4)

end Skein
