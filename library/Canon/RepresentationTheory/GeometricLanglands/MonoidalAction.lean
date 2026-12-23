import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Transport

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace CategoryTheory.MonoidalCategory

open MonoidalLeftAction

variable {A : Type*} [Category A] [MonoidalCategory A] {V : Type*} [Category V]
  [MonoidalCategory V] [SymmetricCategory V] {W : Type*} [Category W]
  [MonoidalLeftAction (A × V) W]

/-- An eigenobject with eigenvalue the monoidal functor `σ : A ⥤ V` (`V = Vect_k`, `A` a tensor
category). `A × V` acts on `W`: the `V`-factor tensors objects by vector spaces, and `A` acts
`k`-linearly. The data is `w` with isomorphisms `γ_a : a(w) ≅ σ(a) ⊗ w`, natural in `a`. The
square from `a₁(a₂(w))` to `σ(a₁) ⊗ σ(a₂) ⊗ w` must commute: `γ_{a₁ ⊗ a₂}` after the
associativity on one side, and on the other `γ_{a₂}`, then `a₁` moved past `σ(a₂)`, then
`γ_{a₁}`, then the symmetry of `V`.
See more: gaitsgory-seminar-notes-2009, §1.5, unnumbered.
Catalogue: rt-def-eigenobject-tensor-category-acting-category. -/
structure Eigenobject (σ : A ⥤ V) [σ.Monoidal] (w : W) where
  /-- `γ_a : a(w) ≅ σ(a) ⊗ w`. -/
  iso (a : A) : ((a, 𝟙_ V) : A × V) ⊙ₗ w ≅ ((𝟙_ A, σ.obj a) : A × V) ⊙ₗ w
  naturality {a b : A} (f : a ⟶ b) :
    (show ((a, 𝟙_ V) : A × V) ⟶ (b, 𝟙_ V) from (f, 𝟙 _)) ⊵ₗ w ≫ (iso b).hom =
      (iso a).hom ≫ (show ((𝟙_ A, σ.obj a) : A × V) ⟶ (𝟙_ A, σ.obj b) from (𝟙 _, σ.map f)) ⊵ₗ w
  coherence (a₁ a₂ : A) :
    (αₗ ((a₁, 𝟙_ V) : A × V) (a₂, 𝟙_ V) w).inv ≫
        (Iso.prod (Iso.refl (a₁ ⊗ a₂)) (λ_ (𝟙_ V))).hom ⊵ₗ w ≫ (iso (a₁ ⊗ a₂)).hom ≫
        (Iso.prod (Iso.refl (𝟙_ A)) (Functor.Monoidal.μIso σ a₁ a₂).symm).hom ⊵ₗ w =
      ((a₁, 𝟙_ V) : A × V) ⊴ₗ (iso a₂).hom ≫ (αₗ ((a₁, 𝟙_ V) : A × V) (𝟙_ A, σ.obj a₂) w).inv ≫
        (Iso.prod (ρ_ a₁ ≪≫ (λ_ a₁).symm) (λ_ (σ.obj a₂) ≪≫ (ρ_ (σ.obj a₂)).symm)).hom ⊵ₗ w ≫
        (αₗ ((𝟙_ A, σ.obj a₂) : A × V) (a₁, 𝟙_ V) w).hom ≫
        ((𝟙_ A, σ.obj a₂) : A × V) ⊴ₗ (iso a₁).hom ≫
        (αₗ ((𝟙_ A, σ.obj a₂) : A × V) (𝟙_ A, σ.obj a₁) w).inv ≫
        (Iso.prod (λ_ (𝟙_ A)) (β_ (σ.obj a₂) (σ.obj a₁))).hom ⊵ₗ w

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- The intertwining functor `I_{w₀} = pr_{y!} pr_x^* : D(B̃²) ⥤ D(B̃²)`. Here
`U ⟶ B̃ ⊗ B̃` is the free `G × T`-orbit, and `V = {(x₁, x₂, y₁, y₂) | x₁ = y₁, (x₂, y₂) ∈ U}`
is `B̃ ⊗ U` via `(x₁, (x₂, y₂))`. Then `pr_x = (x₁, x₂)` and `pr_y = (x₁, y₂)`. The inverse
`pr_{y*} pr_x^!` needs `f_*` and `f^!`, which the formalism does not carry.
See more: bezrukavnikov-finkelberg-ostrik-character-dmodules, §3.2, unnumbered.
Related, a different construction not realised here (Milicic's `I_w` on `D(X)` along `Z_w`):
milicic-localization-book, §3, unnumbered (p. 49, prose after Lemma 3.3), and
milicic-localization-book, §3, unnumbered (p. 49, prose after construction of Jw).
Catalogue: rt-def-intertwining-functor. -/
def intertwiningFunctor (B U : C) (u : U ⟶ B ⊗ B) : F.D (B ⊗ B) ⥤ F.D (B ⊗ B) :=
  F.pull (lift (fst B U) (snd B U ≫ u ≫ fst B B)) ⋙
    F.pushShriek (lift (fst B U) (snd B U ≫ u ≫ snd B B))

end CategoryTheory.ShriekSheafFormalism

namespace CategoryTheory

/-- The convolution monoidal structure `⊗→` on `Pro(Vect) = Ind(Vectᵒᵖ)ᵒᵖ`. It is carried
together with `V ↦ Hom(V, -)`, the functor `colim_i Hom(V_i, -)` for `V = lim_i V_i`. This
functor lifts `U ↦ Hom_{Pro}(V, U)` to `Vect` on underlying sets, naturally in `V` and `U`,
and is monoidal from `(Pro(Vect), ⊗→)ᵒᵖ` to `Vect ⥤ Vect` under composition. Thus
`Hom(V ⊗→ W, -) ≅ Hom(W, Hom(V, -))`. The lift is only a bijection of underlying sets: the
`k`-linear structure on `Hom(V, U)` is not tied to `Hom_{Pro}(V, U)` (no `k`-linear pro-Hom
here), so the fields do not force `⊗→` to be the source's `lim_j colim_{W_j^f ⊂ W_j} V ⊗ W_j^f`.
See more: glc-ii-kac-moody-fle, §D.7.5.
Catalogue: rt-con-convolution-tensor-product-pro. -/
structure ProVectConvolution (k : Type u) [Field k] where
  /-- `⊗→` on `Pro(Vect)`. -/
  monoidal : MonoidalCategory (Ind (ModuleCat.{u} k)ᵒᵖ)ᵒᵖ
  /-- `V ↦ Hom(V, -)`. -/
  homFunctor : (Ind (ModuleCat.{u} k)ᵒᵖ)ᵒᵖᵒᵖ ⥤ ModuleCat.{u} k ⥤ ModuleCat.{u} k
  /-- `Hom(V, -)` has underlying sets `Hom_{Pro(Vect)}(V, U)`, naturally in `V` and `U`. -/
  homForget : homFunctor ⋙ (Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{u} k)) ≅
    coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (Ind.yoneda (C := (ModuleCat.{u} k)ᵒᵖ)).rightOp
  /-- `V ↦ Hom(V, -)` is monoidal for `⊗→` and composition. -/
  homMonoidal : letI := monoidal
    letI := endofunctorMonoidalCategory (ModuleCat.{u} k)
    homFunctor.Monoidal

/-- An asymptotic Harish-Chandra bimodule is the same as a `Ǧ`-equivariant `U`-module. Here
`U` is `Uℏ^[]` or `Sym^[](ǧ)`, `HC` carries the tensor product of bimodules, and `E` consists
of equivariant modules. The data is the equivalence `HC ≌ E` and the forgetful functors to
`U`-modules, with `equiv` keeping the underlying left module.
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 7, prose.
Catalogue: rt-con-monoidal-structures-equivariant-u-sym-module-categories. -/
structure HarishChandraTransfer (U : Type u) [Ring U] (HC : Type*) [Category HC]
    [MonoidalCategory HC] (E : Type*) [Category E] where
  /-- `M ↦ M` regarded as a `Ǧ`-equivariant `U`-module. -/
  equiv : HC ≌ E
  /-- The underlying left `U`-module of a bimodule. -/
  forgetRight : HC ⥤ ModuleCat.{v} U
  /-- The underlying `U`-module of an equivariant module. -/
  forgetEquivariance : E ⥤ ModuleCat.{v} U
  /-- `equiv` does not change the underlying left module. -/
  underlying : equiv.functor ⋙ forgetEquivariance ≅ forgetRight

/-- The monoidal structure on `Ǧ`-equivariant `U`-modules, transferred from the tensor product
of Harish-Chandra bimodules: `M ⊗ N = e(e⁻¹M ⊗ e⁻¹N)`.
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 7, prose.
Catalogue: rt-con-monoidal-structures-equivariant-u-sym-module-categories. -/
abbrev HarishChandraTransfer.monoidal {U : Type u} [Ring U] {HC : Type*} [Category HC]
    [MonoidalCategory HC] {E : Type*} [Category E] (T : HarishChandraTransfer.{v} U HC E) :
    MonoidalCategory E :=
  Monoidal.transport T.equiv

end CategoryTheory

namespace DualNumber

variable (k : Type u) [Field k]

/-- The bigrading of `Λ = k[y₋₁] = k[ε]` (Koszul dual to `S^♮`, `≅ H_*(𝔾_m)`), indexed by
(cohomological degree, `G_gr`-weight): `k·1` in `(0, 0)`, `k·ε` in `(-1, 2)`, `0` elsewhere.
See more: ben-zvi-sakellaridis-venkatesh-relative, §A.1.4.
Catalogue: rt-con-koszul-dual-exterior-algebra-modules. -/
def koszulBigrading (d : ℤ × ℤ) : Submodule k k[ε] :=
  if d = (0, 0) then Submodule.span k {1} else if d = (-1, 2) then Submodule.span k {ε} else ⊥

/-- The augmentation `Λ`-module `k`, on which `ε` acts by `0` (via `fst : k[ε] → k`). It is
the skyscraper at the origin of `A¹[-1]`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §A.1.4.
Catalogue: rt-con-koszul-dual-exterior-algebra-modules. -/
def augmentationModule : ModuleCat.{u} k[ε] :=
  letI : Module k[ε] k := Module.compHom k (TrivSqZeroExt.fstHom k k k).toRingHom
  ModuleCat.of k[ε] k

end DualNumber
