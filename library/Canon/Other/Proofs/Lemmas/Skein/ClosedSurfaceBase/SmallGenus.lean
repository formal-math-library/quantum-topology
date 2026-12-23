import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Surface
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.Skein.Torus.FromSpaceForm
import Canon.Other.Proofs.Lemmas.Skein.Torus.SymmetricPoints
import Canon.Other.Proofs.Lemmas.Skein.Torus.Threaded
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Skein.ChebyshevFrobenius
import Canon.Other.Proofs.Skein.TraceHom
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# Liftable derivations at regular points for the sphere and the torus

The character variety of the sphere is a point, where no derivation is needed. For the torus the
skein algebra at a parameter is the symmetric quantum torus, and the Chebyshev–Frobenius map scales
exponents by `ℓ`, so the twists of the symmetric part lift and span at every regular point.

## Main results

* `Canon.exists_lifts_of_genus_zero`: the sphere;
* `Canon.exists_lifts_of_genus_one`: the torus;
* `Canon.exists_lifts_of_two_le_genus`: reduction of all surfaces to genus at least two.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial

namespace Canon

open CharacterVariety

variable (S : ClosedOrientedManifold 2)

/-- The coordinate ring of the character variety of the trivial group consists of scalars. -/
theorem CharacterVariety.coordinateRing_eq_bot (G : Type*) [Group G] [Subsingleton G] :
    coordinateRing G = ⊥ := by
  refine le_bot_iff.1 (Algebra.adjoin_le ?_)
  rintro _ ⟨g, rfl⟩
  refine Algebra.mem_bot.2 ⟨2, funext fun χ => ?_⟩
  obtain ⟨ρ, hρ⟩ := χ.2
  rw [show traceFunction G g χ = χ.1 g from rfl, ← hρ, Subsingleton.elim g 1, character, map_one]
  simp

/-- A closed surface of genus zero has trivial fundamental group. -/
theorem subsingleton_fundamentalGroup_of_genus_zero (h : IsSurfaceOfType 0 0 S.carrier)
    (x : S.carrier) : Subsingleton (FundamentalGroup S.carrier x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let T : ClosedOrientedManifold 2 :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := ManifoldOrientation.sphere 2 }
  obtain ⟨e₁, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S h
  obtain ⟨e₂, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType T isSurfaceOfType_sphere
  let φ : S.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    e₁.toHomeomorph.trans e₂.toHomeomorph.symm
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have : SimplyConnectedSpace S.carrier := φ.toHomotopyEquiv.simplyConnectedSpace
  infer_instance

/-- At a maximal ideal of the coordinate ring of the sphere the empty family of derivations
spans. -/
theorem exists_lifts_of_genus_zero (x : S.carrier) {ζ : ℂˣ}
    (h : IsSurfaceOfType 0 0 S.carrier)
    (e : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) ≃ₐ[ℂ]
      coordinateRing (FundamentalGroup S.carrier x))
    (Ch : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ)
    (m : MaximalSpectrum (coordinateRing (FundamentalGroup S.carrier x))) :
    ∃ (n : ℕ) (δ : Fin n → Derivation ℤ (coordinateRing (FundamentalGroup S.carrier x))
        (coordinateRing (FundamentalGroup S.carrier x)))
      (D : Fin n → SkeinAlgebra S.orientation ℂ ζ →+ SkeinAlgebra S.orientation ℂ ζ)
      (y : Fin n → coordinateRing (FundamentalGroup S.carrier x)),
      (∀ i b a, D i (Ch (e.symm b) * a) = Ch (e.symm (δ i b)) * a + Ch (e.symm b) * D i a) ∧
      (∀ i a a', D i (a * a') = D i a * a' + a * D i a') ∧
      (∀ i, y i ∈ m.asIdeal) ∧
      ∀ a ∈ m.asIdeal, ∑ i, y i * δ i a - a ∈ m.asIdeal ^ 2 := by
  have := subsingleton_fundamentalGroup_of_genus_zero S h x
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun a ha => ?_⟩
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1
    ((coordinateRing_eq_bot (FundamentalGroup S.carrier x)).le a.2)
  have ha' : a = algebraMap ℂ _ r := Subtype.ext hr.symm
  have hr0 : r = 0 := by_contra fun h0 => m.isMaximal.ne_top <|
    Ideal.eq_top_of_isUnit_mem _ (ha' ▸ ha) ((isUnit_iff_ne_zero.2 h0).map _)
  rw [ha', hr0, map_zero]
  simp

/-- A closed surface of genus one has the skein algebras of the standard torus, by isomorphisms
that carry each curve of the torus to a curve. -/
theorem exists_equiv_torus_of_genus_one (h : IsSurfaceOfType 1 0 S.carrier) :
    ∃ (Φ : ∀ u : ℂˣ,
        SkeinAlgebra S.orientation ℂ u ≃ₐ[ℂ] SkeinAlgebra Skein.Torus.orientation ℂ u)
      (g : S.carrier → Torus), Continuous g ∧
      ∀ γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus,
        ∃ γ' : SimpleClosedCurve (𝓡 2) S.carrier, (∀ t, g (γ' t) = γ t) ∧
        ∀ u : ℂˣ, Φ u (γ'.skein S.orientation ℂ u) =
          SkeinAlgebra.mk Skein.Torus.orientation ℂ u γ.flatLift := by
  obtain ⟨e₁, he₁⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S h
  obtain ⟨e₂, he₂⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType FlatTorus.orientedTorus
    (isSurfaceOfType_circle_prod.of_homeomorph circleProdHomeomorph.symm)
  let t := FlatTorus.torusDiffeomorph
  let f : Torus → S.carrier := fun z => e₁.symm (e₂ (t.symm z))
  let g : S.carrier → Torus := fun z => t (e₂.symm (e₁ z))
  have hf : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ f :=
    e₁.symm.contMDiff.comp (e₂.contMDiff.comp t.symm.contMDiff)
  have hg : ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ g :=
    t.contMDiff.comp (e₂.symm.contMDiff.comp e₁.contMDiff)
  have hgf : ∀ z, g (f z) = z := fun z => by simp [f, g]
  have hfg : ∀ z, f (g z) = z := fun z => by simp [f, g]
  have hfo : IsOrientationPreserving Skein.Torus.orientation S.orientation f :=
    (he₁.of_inverse e₁.contMDiff e₁.symm.contMDiff e₁.apply_symm_apply).comp
      (he₂.comp FlatTorus.isOrientationPreserving_torusDiffeomorph_symm
        (e₂.contMDiff.mdifferentiable (by simp)) (t.symm.contMDiff.mdifferentiable (by simp)))
      (e₁.symm.contMDiff.mdifferentiable (by simp))
      ((e₂.contMDiff.comp t.symm.contMDiff).mdifferentiable (by simp))
  refine ⟨fun u => (SkeinAlgebra.mapEquiv ℂ u hf hg hfo hgf hfg).symm, g, hg.continuous,
    fun γ => ?_⟩
  obtain ⟨γ', hγ'⟩ := SimpleClosedCurve.exists_image hf hg hgf γ
  refine ⟨γ', fun t => by rw [hγ' t, hgf], fun u => (AlgEquiv.symm_apply_eq _).2 ?_⟩
  exact (SkeinAlgebra.map_mk_flatLift ℂ u hf (Function.LeftInverse.injective hgf) hfo γ γ' hγ').symm

/-- For the torus, twists of the symmetric quantum torus lift to the skein algebra at a root of
unity and span the cotangent space at every regular point of the character variety. -/
theorem exists_lifts_of_genus_one (x : S.carrier) {ℓ : ℕ} (hℓ : ℓ ≠ 0) {ζ : ℂˣ}
    (hζ : ζ ^ ℓ = 1) (h : IsSurfaceOfType 1 0 S.carrier)
    (e : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) ≃ₐ[ℂ]
      coordinateRing (FundamentalGroup S.carrier x))
    (Ch : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ)
    (hCh : IsChebyshevThreading ℓ Ch)
    (m : MaximalSpectrum (coordinateRing (FundamentalGroup S.carrier x)))
    (hm : IsRegularLocalRing (Localization.AtPrime m.asIdeal)) :
    ∃ (n : ℕ) (δ : Fin n → Derivation ℤ (coordinateRing (FundamentalGroup S.carrier x))
        (coordinateRing (FundamentalGroup S.carrier x)))
      (D : Fin n → SkeinAlgebra S.orientation ℂ ζ →+ SkeinAlgebra S.orientation ℂ ζ)
      (y : Fin n → coordinateRing (FundamentalGroup S.carrier x)),
      (∀ i b a, D i (Ch (e.symm b) * a) = Ch (e.symm (δ i b)) * a + Ch (e.symm b) * D i a) ∧
      (∀ i a a', D i (a * a') = D i a * a' + a * D i a') ∧
      (∀ i, y i ∈ m.asIdeal) ∧
      ∀ a ∈ m.asIdeal, ∑ i, y i * δ i a - a ∈ m.asIdeal ^ 2 := by
  obtain ⟨Φ, g, -, hΦ⟩ := exists_equiv_torus_of_genus_one S h
  have hsp : ∀ u : ℂˣ, ∃ Υ : SkeinAlgebra Skein.Torus.orientation ℂ u ≃ₐ[ℂ]
      QuantumTorus.symmetricSubalgebra (u ^ 2), ∀ p q : ℤ,
        Υ (Skein.Torus.threaded u p q) = QuantumTorus.symmetricElement u (p, q) := fun u => by
    obtain ⟨Υ, hΥ⟩ := Skein.Torus.exists_algEquiv_symmetricSubalgebra_of_spaceForm u
      (Skein.SpaceBracket.spaceBracket Skein.Torus.laurentVariable)
          (Skein.SpaceBracket.spaceBracket_empty _)
    exact ⟨Υ, fun p q => Subtype.ext (hΥ p q)⟩
  obtain ⟨Υ₁, hΥ₁⟩ := hsp 1
  obtain ⟨Υ, hΥ⟩ := hsp ζ
  let ι : coordinateRing (FundamentalGroup S.carrier x) ≃ₐ[ℂ]
      QuantumTorus.symmetricSubalgebra ((1 : ℂˣ) ^ 2) := e.symm.trans ((Φ 1).trans Υ₁)
  let Ψ : SkeinAlgebra S.orientation ℂ ζ ≃ₐ[ℂ] QuantumTorus.symmetricSubalgebra (ζ ^ 2) :=
    (Φ ζ).trans Υ
  let G : QuantumTorus.symmetricSubalgebra ((1 : ℂˣ) ^ 2) →ₐ[ℂ]
      QuantumTorus.symmetricSubalgebra (ζ ^ 2) :=
    (Ψ.toAlgHom.comp Ch).comp ((Φ 1).trans Υ₁).symm.toAlgHom
  have hG₃ : ∀ z ∈ ({(1, 0), (0, 1), (1, 1)} : Set (ℤ × ℤ)),
      G (QuantumTorus.symmetricElement 1 z) =
        QuantumTorus.symmetricElement ζ ((ℓ : ℤ) • z) := by
    rintro ⟨p, q⟩ hz
    have hpq : IsCoprime p q := by
      rcases hz with hz | hz | hz <;> cases hz
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_left]
    obtain ⟨γ, -, hγ⟩ := hΦ (Skein.Torus.curve 1 p q hpq)
    have h₁ : ((Φ 1).trans Υ₁).symm (QuantumTorus.symmetricElement 1 (p, q)) =
        γ.skein S.orientation ℂ 1 := by
      rw [AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply, hγ,
        ← Skein.Torus.threaded_of_isCoprime 1 p q hpq, hΥ₁]
    show Ψ (Ch (((Φ 1).trans Υ₁).symm (QuantumTorus.symmetricElement 1 (p, q)))) = _
    rw [h₁, hCh γ, ← aeval_algHom_apply, show Ψ (γ.skein S.orientation ℂ ζ) =
      Υ (Skein.Torus.threaded ζ p q) by
        rw [Skein.Torus.threaded_of_isCoprime ζ p q hpq, ← hγ]; rfl,
      aeval_algHom_apply, ← Skein.Torus.threaded_multiple ζ p q hpq ℓ (Nat.pos_of_ne_zero hℓ),
      hΥ]
    simp
  have hG : ∀ z, G (QuantumTorus.symmetricElement 1 z) =
      QuantumTorus.symmetricElement ζ ((ℓ : ℤ) • z) :=
    QuantumTorus.map_symmetricElement_of_three ζ ℓ hζ G hG₃
  have hι : ∀ b, Ψ (Ch (e.symm b)) = G (ι b) := fun b =>
    congrArg (fun z => Ψ (Ch z)) (((Φ 1).trans Υ₁).symm_apply_apply (e.symm b)).symm
  obtain ⟨δ, y, hδ, hy, hspan⟩ :=
    QuantumTorus.exists_spanning_twists_of_regular ι ℓ hℓ m hm
  let T := fun i : Fin 3 =>
    QuantumTorus.symmetricTwist ζ ℓ (![(1, 0), (0, 1), (1, 1)] i : ℤ × ℤ)
  let D : Fin 3 → SkeinAlgebra S.orientation ℂ ζ →+ SkeinAlgebra S.orientation ℂ ζ := fun i =>
    (Ψ.symm.toLinearMap ∘ₗ T i ∘ₗ Ψ.toLinearMap).toAddMonoidHom
  have hD : ∀ i a, Ψ (D i a) = T i (Ψ a) := fun i a => Ψ.apply_symm_apply _
  refine ⟨3, δ, D, y, fun i b a => Ψ.injective ?_, fun i a a' => Ψ.injective ?_, hy, hspan⟩
  · have hGb : G (ι (δ i b)) = T i (G (ι b)) :=
      (congrArg G (hδ i b)).trans (QuantumTorus.symmetricTwist_map ζ ℓ G hG _ _).symm
    rw [hD, map_add Ψ, map_mul Ψ, map_mul Ψ, map_mul Ψ, hD, hι, hι]
    exact (QuantumTorus.symmetricTwist_mul ζ ℓ hζ _ _ _).trans
      (congrArg (fun z => z * Ψ a + G (ι b) * T i (Ψ a)) hGb.symm)
  · rw [hD, map_add Ψ, map_mul Ψ, map_mul Ψ, map_mul Ψ, hD, hD]
    exact QuantumTorus.symmetricTwist_mul ζ ℓ hζ _ _ _

/-- Derivations lift and span at all regular points of a connected closed surface as soon as they
do for surfaces of genus at least two. -/
theorem exists_lifts_of_two_le_genus [ConnectedSpace S.carrier] (x : S.carrier) {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) {ζ : ℂˣ} (hζ : ζ ^ ℓ = 1)
    (e : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) ≃ₐ[ℂ]
      coordinateRing (FundamentalGroup S.carrier x))
    (Ch : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ)
    (hCh : IsChebyshevThreading ℓ Ch)
    (m : MaximalSpectrum (coordinateRing (FundamentalGroup S.carrier x)))
    (hm : IsRegularLocalRing (Localization.AtPrime m.asIdeal))
    (hhigh : ∀ g, 2 ≤ g → IsSurfaceOfType g 0 S.carrier →
      ∃ (n : ℕ) (δ : Fin n → Derivation ℤ (coordinateRing (FundamentalGroup S.carrier x))
          (coordinateRing (FundamentalGroup S.carrier x)))
        (D : Fin n → SkeinAlgebra S.orientation ℂ ζ →+ SkeinAlgebra S.orientation ℂ ζ)
        (y : Fin n → coordinateRing (FundamentalGroup S.carrier x)),
        (∀ i b a, D i (Ch (e.symm b) * a) = Ch (e.symm (δ i b)) * a + Ch (e.symm b) * D i a) ∧
        (∀ i a a', D i (a * a') = D i a * a' + a * D i a') ∧
        (∀ i, y i ∈ m.asIdeal) ∧
        ∀ a ∈ m.asIdeal, ∑ i, y i * δ i a - a ∈ m.asIdeal ^ 2) :
    ∃ (n : ℕ) (δ : Fin n → Derivation ℤ (coordinateRing (FundamentalGroup S.carrier x))
        (coordinateRing (FundamentalGroup S.carrier x)))
      (D : Fin n → SkeinAlgebra S.orientation ℂ ζ →+ SkeinAlgebra S.orientation ℂ ζ)
      (y : Fin n → coordinateRing (FundamentalGroup S.carrier x)),
      (∀ i b a, D i (Ch (e.symm b) * a) = Ch (e.symm (δ i b)) * a + Ch (e.symm b) * D i a) ∧
      (∀ i a a', D i (a * a') = D i a * a' + a * D i a') ∧
      (∀ i, y i ∈ m.asIdeal) ∧
      ∀ a ∈ m.asIdeal, ∑ i, y i * δ i a - a ∈ m.asIdeal ^ 2 := by
  obtain ⟨g, f, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  have h : IsSurfaceOfType g 0 S.carrier :=
    (StandardSurface.isSurfaceOfType g).of_homeomorph f.toHomeomorph.symm
  match g, h with
  | 0, h => exact exists_lifts_of_genus_zero S x h e Ch m
  | 1, h => exact exists_lifts_of_genus_one S x hℓ hζ h e Ch hCh m hm
  | g + 2, h => exact hhigh (g + 2) (Nat.le_add_left 2 g) h

end Canon

end
