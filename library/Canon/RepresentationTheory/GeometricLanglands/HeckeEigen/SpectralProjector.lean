import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Spectrum.Prime.Topology

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C] {N : Type*} [Category N]
  [MonoidalLeftAction C N] [MonoidalRightAction C N]

/-- A Hecke eigen-object of the `C`-bimodule `N = M ⊗ QCoh(Z)`: an object `m` with a natural
system of isomorphisms `V ⋆ m ≅ m ⊗ F̃(V)` (here `V ⊙ₗ m ≅ m ⊙ᵣ V`) compatible with tensor
products and the unit; `β` is the middle associator `(V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ (n ⊙ᵣ W)`.
See more: agkrrv-restricted-variation, §0.7.8, unnumbered.
Catalogue: rt-def-category-hecke-eigensheaves-parametrized-prestack-z-forgetfu. -/
structure HeckeEigen (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) where
  /-- The underlying object `m ∈ M ⊗ QCoh(Z)`. -/
  obj : N
  /-- The eigen-isomorphism `V ⋆ m ≅ m ⊗ F̃(V)`. -/
  eigen (V : C) : V ⊙ₗ obj ≅ obj ⊙ᵣ V
  eigen_naturality {V W : C} (f : V ⟶ W) :
    f ⊵ₗ obj ≫ (eigen W).hom = (eigen V).hom ≫ obj ⊴ᵣ f
  eigen_tensor (V W : C) : (eigen (V ⊗ W)).hom = (αₗ V W obj).hom ≫ V ⊴ₗ (eigen W).hom ≫
    (β V obj W).inv ≫ (eigen V).hom ⊵ᵣ W ≫ (αᵣ obj V W).inv
  eigen_unit : (eigen (𝟙_ C)).hom = (λₗ obj).hom ≫ (ρᵣ obj).inv

namespace HeckeEigen

variable {β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W}

/-- A morphism of Hecke eigen-objects: a morphism of `M ⊗ QCoh(Z)` commuting with the
eigen-isomorphisms.
See more: agkrrv-restricted-variation, §0.7.8, unnumbered.
Catalogue: rt-def-category-hecke-eigensheaves-parametrized-prestack-z-forgetfu. -/
@[ext]
structure Hom (X Y : HeckeEigen β) where
  /-- The underlying morphism of `M ⊗ QCoh(Z)`. -/
  hom : X.obj ⟶ Y.obj
  comm (V : C) : V ⊴ₗ hom ≫ (Y.eigen V).hom = (X.eigen V).hom ≫ hom ⊵ᵣ V

/-- The category `Hecke(Z, M)` of Hecke eigen-objects.
See more: agkrrv-restricted-variation, §0.7.8, unnumbered.
Catalogue: rt-def-category-hecke-eigensheaves-parametrized-prestack-z-forgetfu. -/
instance category : Category (HeckeEigen β) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun V => by
    simp only [MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      MonoidalRightAction.id_actionHomLeft, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun V => by
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, g.comm, reassoc_of% f.comm,
      MonoidalRightAction.comp_actionHomLeft]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- `oblv_{Hecke,Z} : Hecke(Z, M) → M ⊗ QCoh(Z)`, forgetting the eigen-isomorphisms.
See more: agkrrv-restricted-variation, §0.7.8, unnumbered.
Catalogue: rt-def-category-hecke-eigensheaves-parametrized-prestack-z-forgetfu. -/
def oblv (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) :
    HeckeEigen β ⥤ N where
  obj X := X.obj
  map f := Hom.hom f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Beilinson's spectral projector in families, `P^enh_Z : M → Hecke(Z, M)`: the left adjoint of
the forgetful functor `oblvHecke (oblv β) unitZ : Hecke(Z, M) → M ⊗ QCoh(Z) → M`
(`oblv_{Hecke,Z}`, then the right adjoint of `Id ⊗ O_Z = unitZ`).
See more: agkrrv-restricted-variation, §0.7.8, unnumbered.
Catalogue: rt-def-beilinson-s-spectral-projector-2. -/
def spectralProjector {M : Type*} [Category M]
    (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) (unitZ : M ⥤ N)
    [unitZ.IsLeftAdjoint] [(oblvHecke (oblv β) unitZ).IsRightAdjoint] : M ⥤ HeckeEigen β :=
  (oblvHecke (oblv β) unitZ).leftAdjoint

end HeckeEigen

namespace HeckeEigen

variable {M : Type*} [Category M] [MonoidalLeftAction C M] [MonoidalRightAction C M]

/-- `oblv_{Hecke,σ} : Hecke_σ(M) → M` for a single local system `σ` (`Z = pt`, so
`M ⊗ QCoh(pt) = M`, the right action is `m ⊗ F̃_σ(V)` and `Id ⊗ O_pt = 𝟭 M`): the library's
`oblvHecke` at the point, i.e. induced by `σ_* : Vect → QCoh(LS_Ǧ)`.
See more: glc-i-construction-functor, §6.1.1.
Catalogue: rt-con-forgetful-functor-oblv-hecke. -/
abbrev oblvHeckeAt (β : ∀ (V : C) (n : M) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W) :
    HeckeEigen β ⥤ M :=
  oblvHecke (oblv β) (𝟭 M)

/-- Beilinson's spectral projector `P^enh_σ : Shv(Bun_G) → Hecke_σ(Shv(Bun_G))`: the left adjoint
of `oblv_{Hecke,σ}`.
See more: agkrrv-restricted-variation, §0.7.7, unnumbered.
Catalogue: rt-def-beilinson-s-spectral-projector. -/
def spectralProjectorAt (β : ∀ (V : C) (n : M) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W)
    [(oblvHeckeAt β).IsRightAdjoint] : M ⥤ HeckeEigen β :=
  (oblvHeckeAt β).leftAdjoint

end HeckeEigen

end CategoryTheory

namespace PrimeSpectrum

variable {R : Type*} [CommRing R]

/-- The connected component `LS_α` of `Spec R` indexed by `α ∈ π₀(Spec R)`: the points whose
connected component is `α`.
See more: glc-v-multiplicity-one, §5.1.4.
Catalogue: rt-con-component-ls-structure-idempotent-o-ls. -/
def component (α : ConnectedComponents (PrimeSpectrum R)) : Set (PrimeSpectrum R) :=
  ConnectedComponents.mk ⁻¹' {α}

/-- The idempotent `e_α ∈ R = Γ(Spec R, O)` of a clopen component `LS_α` (`1` on `LS_α`, `0` off
it).
See more: glc-v-multiplicity-one, §5.1.4.
Catalogue: rt-con-component-ls-structure-idempotent-o-ls. -/
def componentIdempotent (α : ConnectedComponents (PrimeSpectrum R))
    (hα : IsClopen (component α)) : R :=
  (isIdempotentElemEquivClopens.symm ⟨component α, hα⟩).1

/-- The idempotent `O_{LS,α} ∈ QCoh(Spec R) = Mod_R`: the structure sheaf of the clopen component
`LS_α` pushed forward, `R ⧸ (1 - e_α) = e_α R`.
See more: glc-v-multiplicity-one, §5.1.4.
Catalogue: rt-con-component-ls-structure-idempotent-o-ls. -/
def componentStructureSheaf (α : ConnectedComponents (PrimeSpectrum R))
    (hα : IsClopen (component α)) : ModuleCat R :=
  ModuleCat.of R (R ⧸ Ideal.span {1 - componentIdempotent α hα})

end PrimeSpectrum
