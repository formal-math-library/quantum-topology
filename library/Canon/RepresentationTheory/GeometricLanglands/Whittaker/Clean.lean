import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Mathlib.CategoryTheory.Monoidal.Mod

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- Convolution with compact supports `K ⋆! M = act_!(pr_N^*K ⊗ pr_Y^*M)` of a sheaf `K`
on a group `N` with a sheaf `M` on an `N`-space `Y`, `act = γ[N, Y]`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §14.3, prose (p. 92).
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §14.2, prose (p. 91).
Catalogue: rt-con-compactly-supported-n-averaging-functor-f-cn-f-det-2,
rt-con-compactly-supported-whittaker-averaging-functor-e-adjunction. -/
def shriekConvolution (N Y : C) [MonObj N] [ModObj N Y] (K : F.D N) : F.D Y ⥤ F.D Y :=
  F.pull (snd N Y) ⋙ tensorLeft ((F.pull (fst N Y)).obj K) ⋙ F.pushShriek γ[N, Y]

/-- `M ↦ M ⊗ det(n[1])`, for the graded line `det(n[1]) = ℓ[d]` (`ℓ = det n` on the base,
`d = dim n`): `M ↦ (M ⊗ ℓ)[d]`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §14.3, prose (p. 92).
Catalogue: rt-con-compactly-supported-n-averaging-functor-f-cn-f-det-2,
rt-con-n-equivariant-d-module-g-b. -/
def detTwist (ℓ : F.D (𝟙_ C)) (d : ℕ) (Y : C) : F.D Y ⥤ F.D Y :=
  tensorRight ((F.pull (toUnit Y)).obj ℓ) ⋙ shiftFunctor (F.D Y) (d : ℤ)

/-- The compactly supported `N`-averaging functor `M ↦ C_N ⋆! M ⊗ det(n[1])^{⊗2}` on `D(Y)`:
convolution with compact supports with the constant sheaf `C_N` (the unit of `D(N)`), then
`⊗ det(n[1])` twice.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §14.3, prose (p. 92).
Catalogue: rt-con-compactly-supported-n-averaging-functor-f-cn-f-det-2. -/
def compactAveraging (N Y : C) [MonObj N] [ModObj N Y] (ℓ : F.D (𝟙_ C)) (d : ℕ) :
    F.D Y ⥤ F.D Y :=
  F.shriekConvolution N Y (𝟙_ (F.D N)) ⋙ F.detTwist ℓ d Y ⋙ F.detTwist ℓ d Y

/-- The compactly supported Whittaker averaging functor `M ↦ e_ψ ⋆! M = act_!(e_ψ ⊠ M)` on
`D(Y)`, for `Y` carrying an `N⁻`-action, with `e_ψ = ψ^*L` the
pull-back of a nontrivial character sheaf `L` on `𝔾_a` along `ψ : N⁻ → 𝔾_a`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §14.2, prose (p. 91).
Catalogue: rt-con-compactly-supported-whittaker-averaging-functor-e-adjunction. -/
def whittakerConvolution {Nm Ga : C} (Y : C) [MonObj Nm] [ModObj Nm Y] [AddMonObj Ga]
    (ψ : Nm ⟶ Ga) (L : F.NontrivialCharacterSheaf Ga) : F.D Y ⥤ F.D Y :=
  F.shriekConvolution Nm Y ((F.pull ψ).obj L.obj)

/-- The clean distribution `Dist_{G/B}(N⁻,ψ) = e_ψ ⋆! δ_1` on `Y` (`G/B`): Whittaker averaging of
the delta sheaf `δ_1 = 1_!ℚ` at the point `1 : pt → Y` (`1_{G/B}`), i.e. the `!`-push-forward of
`e_ψ` along the orbit map `N⁻ → Y`, `n ↦ n·1`. When the orbit map is an embedding (free orbit) it
is the `!`-extension of `e_ψ` from the orbit `N⁻·1`; otherwise it need not be an extension of `e_ψ`
at all (at a fixed point where `ψ` is nontrivial on the stabiliser it is `0`, as
`CleanSanity.cleanDistribution_fixedPoint` computes). Cleanness, that it is also the source's
`∗`-extension `e_ψ ⋆ δ_1`, is not statable here (the formalism has no `f_*`).
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, proof of Proposition 14.2.2 (p. 91).
Catalogue: rt-con-clean-distribution-distg-b-g-b. -/
def cleanDistribution {Nm Y Ga : C} [MonObj Nm] [ModObj Nm Y] [AddMonObj Ga] (ψ : Nm ⟶ Ga)
    (L : F.NontrivialCharacterSheaf Ga) (o : 𝟙_ C ⟶ Y) : F.D Y :=
  (F.whittakerConvolution Y ψ L).obj ((F.pushShriek o).obj (𝟙_ _))

/-- The `N`-equivariant sheaf `Ξ = C_N ⋆! Dist_{G/B}(N⁻,ψ) ⊗ det(n[1])` on `Y` (`G/B`): the clean
distribution averaged with compact supports along `N`, twisted once by `det(n[1]) = ℓ[d]`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §14.3, prose (p. 92).
Catalogue: rt-con-n-equivariant-d-module-g-b. -/
def bigProjectiveSheaf (N : C) {Nm Y Ga : C} [MonObj N] [ModObj N Y] [MonObj Nm] [ModObj Nm Y]
    [AddMonObj Ga] (ψ : Nm ⟶ Ga) (L : F.NontrivialCharacterSheaf Ga) (o : 𝟙_ C ⟶ Y)
    (ℓ : F.D (𝟙_ C)) (d : ℕ) : F.D Y :=
  (F.detTwist ℓ d Y).obj ((F.shriekConvolution N Y (𝟙_ _)).obj (F.cleanDistribution ψ L o))

/-- `K ⋆! M = act_!(pr_N^*K ⊗ pr_Y^*M)` on objects.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §14.3, prose (p. 92).
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §14.2, prose (p. 91).
Catalogue: rt-con-compactly-supported-n-averaging-functor-f-cn-f-det-2,
rt-con-compactly-supported-whittaker-averaging-functor-e-adjunction. -/
@[simp]
lemma shriekConvolution_obj (N Y : C) [MonObj N] [ModObj N Y] (K : F.D N) (M : F.D Y) :
    (F.shriekConvolution N Y K).obj M =
      (F.pushShriek γ[N, Y]).obj ((F.pull (fst N Y)).obj K ⊗ (F.pull (snd N Y)).obj M) :=
  rfl

end CategoryTheory.ShriekSheafFormalism

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {V : Type u₃} [Category.{v₃} V]

/-- `G : C₂ ⥤ C₁` is the functor dual to `F : C₁ ⥤ C₂` for self-dualities `C₁^∨ ≃ C₁`,
`C₂^∨ ≃ C₂` given by evaluation pairings `ev_{C₁}`, `ev_{C₂}`: a natural isomorphism
`ev_{C₁}(c, G d) ≅ ev_{C₂}(F c, d)`.
See more: Gaitsgory et al., *GLC II: Kac–Moody localization and the FLE*, §12.5.2, unnumbered
  (p. 146).
Catalogue: rt-con-right-adjoint-forgetful-functor-kl-dual-functor. -/
structure PairingTranspose (evC : C₁ ⥤ C₁ ⥤ V) (evD : C₂ ⥤ C₂ ⥤ V) (F : C₁ ⥤ C₂)
    (G : C₂ ⥤ C₁) where
  /-- `ev_{C₁}(c, G d) ≅ ev_{C₂}(F c, d)`, natural in `c` and `d`. -/
  iso : evC ⋙ (Functor.whiskeringLeft C₂ C₁ V).obj G ≅ F ⋙ evD

end CategoryTheory.Functor
