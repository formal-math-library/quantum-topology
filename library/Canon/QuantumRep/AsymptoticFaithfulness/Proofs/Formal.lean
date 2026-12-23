/-
The local form of asymptotic faithfulness from the comparison of skein modules.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Local
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Parameters

/-!
# The local form of asymptotic faithfulness

A closed oriented surface over any model is diffeomorphic to a closed oriented surface of the
other part of the library.  A skein moved there at the formal parameter is detected at the roots `-exp(iπ/2k)`
for every large `k`.

## Main results

* `QuantumRep.AsymptoticFaithfulness.eventually_rep_ne_one_of_hom`
-/

open Set Function
open scoped Manifold ContDiff
open Skein.OtherBridge

noncomputable section

namespace QuantumRep.AsymptoticFaithfulness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [CompactSpace S] [T2Space S] [BoundarylessManifold I S]

/-- A diffeomorphism of a closed surface that moves a skein at the formal parameter is seen by
the quantum representation at every large level, given the comparison of the skein modules of
thickened closed surfaces. -/
theorem eventually_rep_ne_one_of_hom
    (hom : ∀ (T : Canon.ClosedOrientedManifold 2) (R : Type) [CommRing R] (A : Rˣ),
      ∃ Ψ : Canon.SkeinModule
          (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)).toOther R A →ₗ[R]
        Skein.SkeinModule
          (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)) R A,
        ∀ L K, linkClass L = Quotient.mk _ K →
          Ψ (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk _ R A K)
    (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (f : Surface.diffeoGroup o (∅ : Set S))
    (hf : ∃ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      (L' : Set (S × ℝ)) = Prod.map (f : S ≃ₜ S) id '' (L : Set (S × ℝ)) ∧
      Skein.SkeinModule.mk (Skein.thickenedOrientation o) (PowerSeries ℂ) Skein.formalParameter L'
        ≠ Skein.SkeinModule.mk (Skein.thickenedOrientation o) (PowerSeries ℂ)
          Skein.formalParameter L) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      rep o ∅ (-(Circle.toUnits (Circle.exp (Real.pi / (2 * k))))) 0 0
        (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ≠ 1 := by
  obtain ⟨T, Φ, hΦ⟩ := o.exists_closedOrientedManifold_other hE
  set g := Surface.diffeoGroupCongr Φ hΦ f
  set φ : Canon.markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier) :=
    Surface.diffeoGroupEquivOther (Manifold.Orientation.ofOther T.orientation) ∅ g
  have hgφ : ∀ x, (φ : T.carrier ≃ₜ T.carrier) (Φ x) = Φ ((f : S ≃ₜ S) x) := fun x => by
    show (g : T.carrier ≃ₜ T.carrier) (Φ x) = _
    rw [Surface.diffeoGroupCongr_apply, Φ.symm_apply_apply]
  -- the moved link, on `T × ℝ`
  set Ψ : (S × ℝ) ≃ₘ^∞⟮I.prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (T.carrier × ℝ) :=
    Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have hΨ : (Skein.thickenedOrientation o).Preserves
      (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)) Ψ :=
    Manifold.Orientation.Preserves.prodMap hΦ (Manifold.Orientation.Preserves.id Manifold3.realLine)
      (Φ.contMDiff.mdifferentiable (by simp)) mdifferentiable_id
  obtain ⟨L, L', hLL', hne⟩ := hf
  have hinjΨ : Injective (Skein.SkeinModule.map (Skein.thickenedOrientation o)
      (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)) (PowerSeries ℂ)
      Skein.formalParameter Ψ) :=
    (Skein.SkeinModule.mapEquiv (R := PowerSeries ℂ) (A := Skein.formalParameter) Ψ hΨ).injective
  have hmoved : ∃ M M' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (T.carrier × ℝ),
      (M' : Set (T.carrier × ℝ)) =
        Prod.map (φ : T.carrier ≃ₜ T.carrier) id '' (M : Set (T.carrier × ℝ)) ∧
      Skein.SkeinModule.mk (Skein.thickenedOrientation (Manifold.Orientation.ofOther
          T.orientation)) (PowerSeries ℂ) Skein.formalParameter M' ≠
        Skein.SkeinModule.mk (Skein.thickenedOrientation (Manifold.Orientation.ofOther
          T.orientation)) (PowerSeries ℂ) Skein.formalParameter M := by
    refine ⟨L.map Ψ, L'.map Ψ, ?_, fun h => hne (hinjΨ ?_)⟩
    · rw [Skein.FramedLink.coe_map Ψ.contMDiff Ψ.injective hΨ,
        Skein.FramedLink.coe_map Ψ.contMDiff Ψ.injective hΨ, hLL', image_image, image_image]
      exact image_congr fun p _ => Prod.ext (hgφ p.1).symm rfl
    · rw [Skein.SkeinModule.map_mk Ψ.contMDiff Ψ.injective hΨ,
        Skein.SkeinModule.map_mk Ψ.contMDiff Ψ.injective hΨ, h]
  obtain ⟨ΨF, hΨF⟩ := hom T (PowerSeries ℂ) Skein.formalParameter
  have hx := exists_inducedMap_ne_of_mk_ne (o := Manifold.Orientation.ofOther T.orientation)
    ΨF hΨF φ.2.1.1 (φ : T.carrier ≃ₜ T.carrier).injective φ.2.2.1 hmoved
  choose homC hhomC using hom T ℂ
  obtain ⟨r₀, hr₀⟩ :=
    exists_forall_rep_ne_one_of_moved homC hhomC Φ hΦ f φ hgφ PowerSeries.C
      Skein.formalParameter hx
  exact ⟨max r₀ 1, fun k hk => hr₀ k ((le_max_left _ _).trans hk) _
    (isPrimitiveRoot_neg_toUnits_exp ((le_max_right _ _).trans hk))⟩

end QuantumRep.AsymptoticFaithfulness
