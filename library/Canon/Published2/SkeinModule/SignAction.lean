import Canon.Lemmas.Links2.Skein.MapSign
import Canon.Skein.Module

/-!
# The sign action on a skein module

A class `ε` in `H¹(M; ℤ/2)` has a value on each component of a framed link `K` of the oriented
3-manifold `M`.  The skein relations relate framed links with the same total value `ε(K)`, so
`[K] ↦ (-1) ^ ε(K) [K]` is an automorphism of the Kauffman bracket skein module.  Here the class may
come from another space `B` along a map `f : M → B`: for an open subset of a connected manifold from
the manifold, for a thickened surface from the surface, or from the circle.

## Main definitions

* `Published2.SkeinModule.signAction o R A f b`: the action of `H¹(B; ℤ/2)` on the skein module.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace Published2.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {B : Type*} [TopologicalSpace B] [T2Space B]
  [PathConnectedSpace B]
  (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) (f : C(M, B)) (b : B)

/-- The linear map that multiplies the class of each framed link by its sign. -/
private def signLinear (ε : FundamentalGroup B b →* ℤˣ) :
    Skein.SkeinModule o R A →ₗ[R] Skein.SkeinModule o R A :=
  Skein.SkeinModule.lift o R A (fun K => K.mapSign f ε • Skein.SkeinModule.mk o R A K)
    (fun K K' h => by
      rw [FramedLink.mapSign_eq_of_isotopic h, Skein.SkeinModule.mk_eq_of_isotopic o R A h])
    (fun K K₀ K₁ h => by
      obtain ⟨h₀, h₁⟩ := FramedLink.mapSign_skeinTriple h f ε
      rw [h₀, h₁, Skein.SkeinModule.mk_skeinTriple o R A h, smul_add, smul_comm,
        smul_comm (_ : ℤˣ)])
    (fun K K' h => by
      rw [FramedLink.mapSign_trivialUnion h, Skein.SkeinModule.mk_trivialUnion o R A h, smul_neg,
        smul_comm])

private theorem signLinear_mk (ε : FundamentalGroup B b →* ℤˣ) (K : FramedLink I M) :
    signLinear o R A f b ε (Skein.SkeinModule.mk o R A K) =
      K.mapSign f ε • Skein.SkeinModule.mk o R A K :=
  Skein.SkeinModule.lift_mk ..

private theorem signLinear_one : signLinear o R A f b 1 = LinearMap.id :=
  Skein.SkeinModule.hom_ext o R A fun K => by
    rw [signLinear_mk, FramedLink.mapSign_one, one_smul, LinearMap.id_apply]

private theorem signLinear_mul (ε ε' : FundamentalGroup B b →* ℤˣ) :
    signLinear o R A f b (ε * ε') = signLinear o R A f b ε ∘ₗ signLinear o R A f b ε' :=
  Skein.SkeinModule.hom_ext o R A fun K => by
    rw [LinearMap.comp_apply, signLinear_mk, signLinear_mk, Units.smul_def (K.mapSign f ε'),
      map_zsmul, ← Units.smul_def, signLinear_mk, smul_smul, FramedLink.mapSign_mul, mul_comm]

private theorem signLinear_comp_self (ε : FundamentalGroup B b →* ℤˣ) :
    signLinear o R A f b ε ∘ₗ signLinear o R A f b ε = LinearMap.id := by
  rw [← signLinear_mul, show ε * ε = 1 from MonoidHom.ext fun g => Int.units_mul_self _,
    signLinear_one]

/-- **The sign action** of the cohomology group `H¹(B; ℤ/2)` on the Kauffman bracket skein module of
the oriented 3-manifold `M`, along a map `f : M → B`.  A class `ε` multiplies the class of each
framed link `K` of `M` by `(-1) ^ ε(K)`, where `ε(K)` is the sum of the values of `ε` on the images
of the components of `K`.

For a connected manifold `M` and the identity map this is the action of `H¹(M; ℤ/2)`; in general it
is the action of the classes `f* ε`.

See more: bonahon-wong-representations-III p.6
Convention: in the source `f` is the projection of a thickened surface to the surface; `H¹(B; ℤ/2)` is written multiplicatively, as the group of the homomorphisms from the fundamental group of `B` at any base point `b` to `{1, -1}`. -/
def signAction : (FundamentalGroup B b →* ℤˣ) →*
    (Skein.SkeinModule o R A ≃ₗ[R] Skein.SkeinModule o R A) where
  toFun ε := LinearEquiv.ofLinearMap (signLinear o R A f b ε) (signLinear o R A f b ε)
    (signLinear_comp_self o R A f b ε) (signLinear_comp_self o R A f b ε)
  map_one' := LinearEquiv.toLinearMap_injective (signLinear_one o R A f b)
  map_mul' ε ε' := LinearEquiv.toLinearMap_injective (signLinear_mul o R A f b ε ε')

variable {b f} in
/-- The class `ε` multiplies the class of a framed link with core curves `c₁, …, cₙ` by the product
of the values of `ε` on elements of the fundamental group that represent the images of these curves
under `f`. -/
theorem signAction_mk (ε : FundamentalGroup B b →* ℤˣ) {K : FramedLink I M} {n : ℕ}
    {c : Fin n → C(Circle, M)} (hc : K.HasCores c) {γ : Fin n → FundamentalGroup B b}
    (hγ : ∀ i, (γ i).RepresentsLoop (f.comp (c i))) :
    signAction o R A f b ε (Skein.SkeinModule.mk o R A K) =
      (∏ i, ε (γ i)) • Skein.SkeinModule.mk o R A K :=
  hc.mapSign_eq hγ ▸ signLinear_mk o R A f b ε K

end Published2.SkeinModule
