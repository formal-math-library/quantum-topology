import Canon.RepresentationTheory.GeometricLanglands.Satake
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup
import Canon.RepresentationTheory.Lie.Localization
import Canon.RepresentationTheory.Hecke.Basic
import Canon.CategoryTheory.Monoidal.Hochschild
import Canon.RepresentationTheory.CharacterSheaf.DrinfeldCenter
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.ObjectProperty.Ind
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.SemidirectProduct

universe w w₁ v₁ u₁ u
noncomputable section

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalRightAction CartesianMonoidalCategory

namespace CategoryTheory

/-- A Hecke eigen-object. The motivating case is the category of Hecke eigen-objects in
critically twisted D-modules on `Gr_G`, with `R = Rep(Ǧ)` acting by `F ⋆ F_V` and `ω V = V_Z`.
Such an object consists of `F`, a `k`-linear action of `Z` on `F`, and for each `V` a
`Z`-balanced additive `v ↦ (F → F ⋆ F_V)` (that is, `V_Z ⊗_Z F → F ⋆ F_V`), natural in `V`.
This family sends `u ⊗ v` to `(F → F⋆V → (F⋆U)⋆V ≅ F⋆(U⊗V))` and `1 ∈ 𝟙_Z` to `F ≅ F ⋆ 𝟙`.
The `α_V` need not be invertible. For rigid `R` (the source's `Rep(Ǧ)`), invertibility is
automatic and this is the source's notion. For non-rigid `R`, it is the lax family.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.5, unnumbered (p. 62).
Catalogue: rt-def-hecke-eigen-category-d-hecke-crit-mod. -/
structure HeckeEigenObject (k : Type*) (Z : Type v₁) [CommRing k] [CommRing Z] [Algebra k Z]
    {R : Type*} [Category R] [MonoidalCategory R] (ω : R ⥤ ModuleCat.{v₁} Z) [ω.Monoidal]
    (D : Type*) [Category D] [Preadditive D] [Linear k D] [MonoidalRightAction R D] where
  /-- The object `F`. -/ obj : D
  /-- The action `Z → End F`. -/ zAction : Z →ₐ[k] End obj
  /-- `v ∈ V_Z ↦ (F → F ⋆ F_V)`. -/ eigen (V : R) : ω.obj V → (obj ⟶ obj ⊙ᵣ V)
  eigen_add (V : R) (v v' : ω.obj V) : eigen V (v + v') = eigen V v + eigen V v'
  eigen_smul (V : R) (z : Z) (v : ω.obj V) : eigen V (z • v) = zAction z ≫ eigen V v
  eigen_natural {U V : R} (f : U ⟶ V) (u : ω.obj U) :
    eigen V ((ω.map f).hom u) = eigen U u ≫ obj ⊴ᵣ f
  eigen_tensor (U V : R) (u : ω.obj U) (v : ω.obj V) :
    eigen (U ⊗ V) ((Functor.LaxMonoidal.μ ω U V).hom (u ⊗ₜ v)) =
      eigen V v ≫ eigen U u ⊵ᵣ V ≫ (αᵣ obj U V).inv
  eigen_unit : eigen (𝟙_ R) ((Functor.LaxMonoidal.ε ω).hom (1 : Z)) = (ρᵣ obj).inv

namespace HeckeEigenObject

variable {k : Type*} {Z : Type v₁} [CommRing k] [CommRing Z] [Algebra k Z] {R : Type*} [Category R]
  [MonoidalCategory R] {ω : R ⥤ ModuleCat.{v₁} Z} [ω.Monoidal] {D : Type*} [Category D]
  [Preadditive D] [Linear k D] [MonoidalRightAction R D]

/-- A morphism of Hecke eigen-objects: a morphism `F → F'` commuting with `Z` and with the `α_V`.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.5, unnumbered (p. 62).
Catalogue: rt-def-hecke-eigen-category-d-hecke-crit-mod. -/
@[ext]
structure Hom (M N : HeckeEigenObject k Z ω D) where
  /-- The underlying morphism. -/ hom : M.obj ⟶ N.obj
  comm_zAction (z : Z) : M.zAction z ≫ hom = hom ≫ N.zAction z
  comm_eigen (V : R) (v : ω.obj V) : M.eigen V v ≫ hom ⊵ᵣ V = hom ≫ N.eigen V v

/-- The category of Hecke eigen-objects in `D(Gr_G)`-mod, with morphisms the morphisms of
underlying objects compatible with the `Z`-action and the Hecke structure.
See more: frenkel-gaitsgory-local-geometric-langlands, §8.5, unnumbered (p. 62).
Catalogue: rt-def-hecke-eigen-category-d-hecke-crit-mod. -/
instance : Category (HeckeEigenObject k Z ω D) where
  Hom := Hom
  id M := ⟨𝟙 _, fun _ => by simp only [Category.comp_id, Category.id_comp],
    fun _ _ => by simp only [id_actionHomLeft, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun z => by rw [reassoc_of% f.comm_zAction, g.comm_zAction,
    Category.assoc], fun V v => by rw [comp_actionHomLeft, reassoc_of% f.comm_eigen, g.comm_eigen,
    Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end HeckeEigenObject
end CategoryTheory

/-- `n ↦ (z ↦ q^n z)`: `ℤ` acting on `(ℂ, +)` by powers of `q` (`F M F⁻¹ = qM`).
See more: frenkel-langlands-loop-groups, §10.4.1, prose (p. 338).
Catalogue: rt-def-tamely-ramified-langlands-parameter. -/
def WeilDeligneGroup.scaling (q : ℕ) [NeZero q] : Multiplicative ℤ →* MulAut (Multiplicative ℂ) :=
  (MulAutMultiplicative ℂ).symm.toMonoidHom.comp ((DistribMulAction.toAddAut ℂˣ ℂ).comp
    (zpowersHom ℂˣ (Units.mk0 (q : ℂ) (Nat.cast_ne_zero.mpr (NeZero.ne q)))))

/-- `W_F' = W_F ⋉ ℂ`, `w z w⁻¹ = q^{deg w} z`, for `deg : W_F → ℤ` (`Frob ↦ 1`, kernel `I_F`).
See more: frenkel-langlands-loop-groups, §10.4.1, prose (p. 338).
Catalogue: rt-def-tamely-ramified-langlands-parameter. -/
abbrev WeilDeligneGroup {W : Type*} [Group W] (deg : W →* Multiplicative ℤ) (q : ℕ) [NeZero q] :=
  Multiplicative ℂ ⋊[(WeilDeligneGroup.scaling q).comp deg] W

/-- The quotient `W_F' → ℤ ⋉ ℂ`, `(z, w) ↦ (z, deg w)` (`ℤ ⋉ ℂ` is the case `deg = id`).
See more: frenkel-langlands-loop-groups, §10.4.1, prose (p. 338).
Catalogue: rt-def-tamely-ramified-langlands-parameter. -/
def WeilDeligneGroup.toTame {W : Type*} [Group W] (deg : W →* Multiplicative ℤ) (q : ℕ) [NeZero q] :
    WeilDeligneGroup deg q →* WeilDeligneGroup (MonoidHom.id (Multiplicative ℤ)) q :=
  SemidirectProduct.map (MonoidHom.id _) deg fun _ => rfl

/-- A homomorphism `W_F' → ^LG` is tamely ramified if it factors through `W_F' → ℤ ⋉ ℂ`.
See more: frenkel-langlands-loop-groups, §10.4.1, prose (p. 338).
Catalogue: rt-def-tamely-ramified-langlands-parameter. -/
def WeilDeligneGroup.IsTamelyRamified {W : Type*} [Group W] {deg : W →* Multiplicative ℤ} {q : ℕ}
    [NeZero q] {LG : Type*} [Group LG] (φ : WeilDeligneGroup deg q →* LG) : Prop :=
  ∃ ψ : WeilDeligneGroup (MonoidHom.id (Multiplicative ℤ)) q →* LG, φ = ψ.comp (toTame deg q)
