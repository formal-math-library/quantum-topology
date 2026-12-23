/-
The classical shadow theorem of Bonahon and Wong for representations of the Kauffman bracket
skein algebra, in the case where the shadow is a twisted character: proof.
-/
import Canon.Skein.TwistedCharacter.Statements
import Canon.Skein.ClassicalShadow.Proofs
import Canon.Lemmas.Skein.BarrettOfSign
import Canon.Lemmas.Skein.FrameSign.Flip
import Canon.Lemmas.Skein.FrameSign.IsotopyInvariance
import Canon.Lemmas.Skein.FrameSign.Stack
import Canon.Lemmas.Skein.FrameSign.Thickened
import Canon.Lemmas.Skein.FrameSign.TrivialUnion
import Canon.Lemmas.Skein.FrameSign.VerticalSign
import Canon.Lemmas.Skein.TwistedShadow
import Canon.Lemmas.Surface.SpaceImmersion

/-!
# The classical shadow of a representation of the skein algebra: twisted characters, proof

Let `A ^ 2` be a primitive `N`-th root of unity with `N` odd and `A ^ N = 1`, so that
`(-A) ^ N = -1`.  An oriented surface of finite type immerses in three-space; the immersion and
a field of vectors transverse to it give a parallelization of the thickened surface and a spin
structure of the surface.  In a parallelized three-manifold every framed link has a sign, read
off from the closed curves of frames along its bands.  This sign is invariant under isotopy,
changes when a crossing is smoothed, does not change when a trivial knot is added and is
multiplicative for stacking, so multiplying the class of every framed link by its sign is an
isomorphism from the skein algebra at `-A` to the skein algebra at `A`: Barrett's isomorphism.
It multiplies the class of a simple closed curve by minus the value of the spin structure on
the curve.  An irreducible representation of the skein algebra at `A` composed with it is an
irreducible representation of the skein algebra at `-A`, which has exactly one classical shadow
among the characters of the fundamental group; since the polynomial `T_N` is odd, the twisted
character made of this character and of the spin structure is a classical shadow of the
representation, and it is the only one because every twisted character can be written with the
same spin structure.
-/

open scoped Manifold ContDiff

namespace Skein

open FrameSign Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- The classical shadow theorem of Bonahon and Wong, case `A ^ N = 1`; proved.  Every
irreducible representation of the Kauffman bracket skein algebra of an oriented surface of finite
type on a finite-dimensional complex vector space has exactly one classical shadow among the
twisted characters of the surface.

Route: the source derives the theorem from its Theorem 16, whose proof cites its Theorem 12 (the
Chebyshev homomorphism), its Theorem 10 (threading `T_N` gives central elements), Schur's lemma and
its Proposition 15, whose case `ε = +1` cites Helling's Proposition 1 and the isomorphism of Barrett
from the skein algebra at `+1` to the skein algebra at `-1` given by a spin structure. Theorems 12
and 10 (`Skein.KCF.exists_algHom_isChebyshevFrobenius_center`), Schur's lemma
(`Representation.exists_algHom_eq_smul_one`) and Helling's result
(`Skein.KCF.exists_character_of_algHom`, with uniqueness in
`Skein.KCF.character_eq_of_forall_simple_of_adjoin_eq_top`) enter through the case `A ^ N = -1` of
the theorem, `Skein.existsUnique_isClassicalShadow_proved`, applied at `-A`; Barrett's isomorphism
is `Skein.SkeinAlgebra.exists_algHom_surjective_of_sign`, and the passage from characters to twisted
characters is `Skein.existsUnique_twistedCharacter_isClassicalShadow_of_barrett`. Departures:
Barrett's isomorphism is not taken between the skein algebras at `+1` and `-1` but, by the same
formula, between the skein algebras at `-A` and `A`, so that the representation itself is carried to
the parameter `-A` and no homomorphism to `ℂ` at `ε = +1` is formed; the relation for `T_N` is
carried back because `T_N` is odd (`Polynomial.Chebyshev.aeval_C_units_smul`), and uniqueness uses
that every twisted character is the class of a character and the chosen spin structure
(`Skein.TwistedCharacter.exists_eq_mk`). Barrett's sign of a framed link, which the source quotes,
is constructed here: the spin structure is that of an immersion of the surface in three-space
(`Surface.IsOfType.exists_immersion_transverse`, `Skein.FrameSign.immersionSpin`), the sign is the
frame sign `Skein.FramedLink.frameSign` for the parallelization of the thickened surface given by
the immersion (`Skein.FrameSign.isParallelization_thickenedParallelization`), and its properties are
`Skein.FramedLink.IsotopicB.frameSign_eq` (isotopy), `Skein.IsSkeinTriple.frameSign_eq` (smoothing a
crossing), `Skein.IsTrivialUnion.frameSign_eq` (a trivial knot), `Skein.FramedLink.frameSign_stack`
and `Skein.FramedLink.frameSign_empty` (stacking) and
`Skein.FrameSign.frameSign_eq_neg_immersionSpin` (the vertical band over a simple closed curve). -/
theorem existsUnique_twistedCharacter_isClassicalShadow_proved [T2Space S] [ConnectedSpace S]
    (o : Manifold.Orientation I S)
    {g p : ℕ} (hS : Surface.IsOfType S g 0 p) (v₀ : Manifold.PuncturedTangentBundle I S)
    (A : ℂˣ) {N : ℕ} (hN : Odd N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N)
    (hAN : (A : ℂ) ^ N = 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible
      (ρ : SkeinModule (thickenedOrientation o) ℂ A →* Module.End ℂ V)) :
    ∃! r : TwistedCharacter I S v₀, TwistedCharacter.IsClassicalShadow o A ρ r := by
  -- an immersion of the surface in space with a transverse field, and its parallelization
  obtain ⟨j, ν, hj, hν, hinj, htr⟩ := hS.exists_immersion_transverse o
  have hτ := isParallelization_thickenedParallelization hj hν hinj htr
  -- Barrett's isomorphism from the frame sign, for the spin structure of the immersion
  obtain ⟨β, hβs, hβ⟩ := SkeinAlgebra.exists_algHom_surjective_of_sign o ℂ
    (fun L => L.frameSign (I.prod 𝓘(ℝ, ℝ)) (thickenedParallelization I j ν))
    (fun _ _ h => FramedLink.IsotopicB.frameSign_eq hτ h) (fun _ _ _ h => h.frameSign_eq hτ)
    (fun _ _ h => h.frameSign_eq hτ) (FramedLink.frameSign_stack hτ)
    (FramedLink.frameSign_empty hτ) (immersionSpin hj hν hinj htr ⟨o⟩ v₀)
    (fun γ hγi hγ hreg hint K hK h hh => frameSign_eq_neg_immersionSpin hj hν hinj htr ⟨o⟩ hτ
      thickenedParallelization_apply hγi hγ hreg hint hh hK) A
  -- the shadow of the representation carried to the parameter `-A`
  exact existsUnique_twistedCharacter_isClassicalShadow_of_barrett o hS _ A hN hA hAN β hβs hβ ρ
    hρ fun hA' hAN' hρ' =>
      existsUnique_isClassicalShadow_proved o hS (proj v₀) (-A) hN hA' hAN' (ρ.comp β) hρ'

end Skein
