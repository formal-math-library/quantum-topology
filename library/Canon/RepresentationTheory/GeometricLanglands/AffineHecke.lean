import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.RingQuot
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.TensorProduct.Basic

universe w v₁ u₁ v u

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory

set_option linter.checkUnivs false in
/-- An abelian pullback formalism on a category `S` of spaces: for each `X` an abelian monoidal
category `Mod(X)` of sheaves on `X` (D-modules, étale or Betti sheaves) whose tensor product is
additive in each variable, and additive monoidal inverse images `f^* : Mod(Y) ⥤ Mod(X)` with
`(𝟙 X)^* ≅ 𝟭` and `(f ≫ g)^* ≅ g^* ⋙ f^*`.
See more: frenkel-langlands-loop-groups, p. 358, unnumbered.
Catalogue: rt-con-categorical-affine-hecke-algebra-h-i. -/
structure AbelianPullbackFormalism (S : Type u) [Category.{v} S] where
  /-- The category `Mod(X)` of sheaves on `X`. -/
  Mod : S → Type u₁
  /-- `Mod(X)` is a category. -/
  [category : ∀ X, Category.{v₁} (Mod X)]
  /-- `Mod(X)` is abelian. -/
  [abelian : ∀ X, Abelian (Mod X)]
  /-- The tensor product on `Mod(X)`. -/
  [monoidal : ∀ X, MonoidalCategory (Mod X)]
  /-- The tensor product on `Mod(X)` is additive in each variable. -/
  [monoidalPreadditive : ∀ X, MonoidalPreadditive (Mod X)]
  /-- The inverse image `f^*`. -/
  pull {X Y : S} (f : X ⟶ Y) : Mod Y ⥤ Mod X
  /-- `f^*` is monoidal. -/
  [pullMonoidal {X Y : S} (f : X ⟶ Y) : (pull f).Monoidal]
  /-- `f^*` is additive. -/
  [pullAdditive {X Y : S} (f : X ⟶ Y) : (pull f).Additive]
  /-- `(𝟙 X)^* ≅ 𝟭`. -/
  pullId (X : S) : pull (𝟙 X) ≅ 𝟭 (Mod X)
  /-- `(f ≫ g)^* ≅ g^* ⋙ f^*`. -/
  pullComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) ≅ pull g ⋙ pull f

attribute [instance] AbelianPullbackFormalism.category AbelianPullbackFormalism.abelian
  AbelianPullbackFormalism.monoidal AbelianPullbackFormalism.monoidalPreadditive
  AbelianPullbackFormalism.pullMonoidal
  AbelianPullbackFormalism.pullAdditive

namespace AbelianPullbackFormalism

variable {S : Type u} [Category.{v} S] [CartesianMonoidalCategory S]
  (F : AbelianPullbackFormalism.{v₁, u₁} S)
  {I X : S}

/-- `M ∈ Mod(X)` satisfies `act^* M ≅ pr₂^* M` on `I × X` for a morphism `act : I ⊗ X ⟶ X`.
No group-object structure on `I` and no unit or associativity law on `act` is required, so
this is `I`-equivariance only when the caller supplies a genuine action.
See more: frenkel-langlands-loop-groups, p. 358, unnumbered.
Catalogue: rt-con-categorical-affine-hecke-algebra-h-i. -/
def IsEquivariant (act : I ⊗ X ⟶ X) (M : F.Mod X) : Prop :=
  Nonempty ((F.pull act).obj M ≅ (F.pull (snd I X)).obj M)

/-- `M ∈ Mod(X)` is `(I, L)`-equivariant for `act : I × X ⟶ X` and a sheaf `L` on `I`:
`act^* M ≅ L ⊠ M = pr₁^* L ⊗ pr₂^* M` (for `L = χ^*L_ψ`, Whittaker equivariance).
See more: amrw-koszul-tilting, §1.5, unnumbered (prose).
Catalogue: rt-con-categorification-antispherical-module-iwahori-whittaker-shea. -/
def IsTwistedEquivariant (act : I ⊗ X ⟶ X) (L : F.Mod I) (M : F.Mod X) : Prop :=
  Nonempty ((F.pull act).obj M ≅ (F.pull (fst I X)).obj L ⊗ (F.pull (snd I X)).obj M)

variable [HasDerivedCategory.{w} (F.Mod X)]

/-- The categorical affine Hecke algebra `H(G((t)), I)`: for a morphism `act : I ⊗ X ⟶ X`
(meant as the action of the Iwahori subgroup `I` on the affine flag variety `X = Fl`; no
group-object structure on `I` and no action laws on `act` are required), the full subcategory
of the derived category
`D(Mod(Fl))` of complexes `K` all of whose cohomology objects `Hⁿ(K)` are `I`-equivariant.
See more: frenkel-langlands-loop-groups, p. 358, unnumbered.
Catalogue: rt-con-categorical-affine-hecke-algebra-h-i. -/
def categoricalAffineHecke (act : I ⊗ X ⟶ X) : ObjectProperty (DerivedCategory (F.Mod X)) :=
  fun K => ∀ n : ℤ, F.IsEquivariant act ((DerivedCategory.homologyFunctor _ n).obj K)

/-- The Iwahori–Whittaker category `D_IW(Fl)`, which categorifies the antispherical module: for the
morphism `act : I ⊗ X ⟶ X` (meant as the action of `I⁺`, the pro-unipotent radical of the
opposite Iwahori, on `X = Fl`), any morphism `χ : I ⟶ G_a` (meant as a generic character) and
any sheaf `L` on `G_a` (meant as the Artin–Schreier sheaf), the complexes `K ∈ D(Mod(Fl))`
all of whose `Hⁿ(K)` are `(I, χ^* L)`-twisted equivariant. No action laws on `act`, no
homomorphism or genericity condition on `χ`, and no multiplicativity or nontriviality of `L`
is required.
See more: amrw-koszul-tilting, §1.5, unnumbered (prose).
Catalogue: rt-con-categorification-antispherical-module-iwahori-whittaker-shea. -/
def iwahoriWhittaker {Ga : S} (act : I ⊗ X ⟶ X) (χ : I ⟶ Ga) (L : F.Mod Ga) :
    ObjectProperty (DerivedCategory (F.Mod X)) :=
  fun K => ∀ n : ℤ,
    F.IsTwistedEquivariant act ((F.pull χ).obj L) ((DerivedCategory.homologyFunctor _ n).obj K)

end AbelianPullbackFormalism

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w₀ : W)
  {FM D : Type*} [Category FM] [Category D] [HasZeroMorphisms FM] [HasShift FM ℤ]

/-- `P̃ = T̃⟨-ℓ(w₀)⟩`: the Tate twist `⟨n⟩` (the shift of `FM`) at `n = -ℓ(w₀)` of `T̃`.
See more: amrw-koszul-tilting, §3.2, unnumbered, opening construction.
Catalogue: rt-con-free-monodromic-lift-p-p-fixed-morphism. -/
def bigFreeMonodromicTilting (T : FM) : FM :=
  (shiftFunctor FM (-(cs.length w₀ : ℤ))).obj T

/-- AMRW's fixed free-monodromic data: in the free-monodromic tilting category `FM` (with Tate twist
`⟨1⟩` the shift) with forgetful `For : FM ⥤ D = D^mix`, lifts `T̃_{w₀}`, `T̃_1` of `T_{w₀}`, `T_1`
and a nonzero `ξ : P̃ = T̃_{w₀}⟨-ℓ(w₀)⟩ ⟶ T̃_1`.
See more: amrw-koszul-tilting, §3.2, unnumbered, opening construction.
Catalogue: rt-con-free-monodromic-lift-p-p-fixed-morphism. -/
structure FreeMonodromicLift (forget : FM ⥤ D) (T₀ T₁ : D) where
  /-- `T̃_{w₀}`. -/
  liftW₀ : FM
  /-- `T̃_1`. -/
  liftOne : FM
  /-- `For(T̃_{w₀}) ≅ T_{w₀}`. -/
  forgetW₀ : forget.obj liftW₀ ≅ T₀
  /-- `For(T̃_1) ≅ T_1`. -/
  forgetOne : forget.obj liftOne ≅ T₁
  /-- The fixed morphism `ξ : P̃ ⟶ T̃_1`. -/
  ξ : bigFreeMonodromicTilting cs w₀ liftW₀ ⟶ liftOne
  /-- `ξ ≠ 0` (it spans the one-dimensional `Hom(P̃, T̃_1)`). -/
  ξ_ne_zero : ξ ≠ 0

variable {cs w₀} in
/-- `ξ' = For(ξ) : P = For(P̃) ⟶ T_1`.
See more: amrw-koszul-tilting, §3.2, unnumbered, opening construction.
Catalogue: rt-con-free-monodromic-lift-p-p-fixed-morphism. -/
def FreeMonodromicLift.ξ' {forget : FM ⥤ D} {T₀ T₁ : D}
    (L : FreeMonodromicLift cs w₀ forget T₀ T₁) :
    forget.obj (bigFreeMonodromicTilting cs w₀ L.liftW₀) ⟶ T₁ :=
  forget.map L.ξ ≫ L.forgetOne.hom

end CategoryTheory

namespace LinearMap.GeneralLinearGroup

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The locus `C_u ⊆ Spec Z = {semisimple classes of ^LG}` (`^LG ⊆ GL(V)`): the classes of the
semisimple `γ ∈ ^LG` with `γ u γ⁻¹ = q u`, for a nilpotent `u ∈ ^L𝔤 ⊆ End(V)`.
See more: frenkel-langlands-loop-groups, p. 353, unnumbered.
Catalogue: rt-con-central-character-locus-c-u-nilpotent-element. -/
def centralCharacterLocus (LG : Subgroup (GeneralLinearGroup k V)) (q : k) (u : Module.End k V) :
    Set (ConjClasses LG) :=
  {c | ∃ γ : LG, ConjClasses.mk γ = c ∧ Module.End.IsSemisimple (γ.1 : Module.End k V) ∧
    (γ.1 : Module.End k V) * u * ↑(γ.1⁻¹) = q • u}

/-- The regular functions on `GL(V) × G_m`: the algebra generated by `(g, t) ↦ φ(g)`, `φ(g⁻¹)`
(`φ ∈ End(V)^*`), `t` and `t⁻¹`.
See more: frenkel-langlands-loop-groups, §10.4.1, unnumbered, p. 342.
Catalogue: rt-con-group-specialized-equivariant-k-theory-springer-fiber. -/
def regularFunctions : Subalgebra k (GeneralLinearGroup k V × kˣ → k) :=
  Algebra.adjoin k (Set.range (fun (φ : Module.Dual k (Module.End k V)) x => φ x.1) ∪
    Set.range (fun (φ : Module.Dual k (Module.End k V)) x => φ ↑x.1⁻¹) ∪
      {fun x => (x.2 : k), fun x => ((x.2⁻¹ : kˣ) : k)})

/-- A subset of `GL(V) × G_m` is Zariski closed: the common zeros of a set of regular functions.
See more: frenkel-langlands-loop-groups, §10.4.1, unnumbered, p. 342.
Catalogue: rt-con-group-specialized-equivariant-k-theory-springer-fiber. -/
def IsZariskiClosed (H : Set (GeneralLinearGroup k V × kˣ)) : Prop :=
  ∃ s ⊆ (regularFunctions (k := k) (V := V) : Set (GeneralLinearGroup k V × kˣ → k)),
    H = {x | ∀ f ∈ s, f x = 0}

/-- `A`: the smallest algebraic (Zariski-closed) subgroup of `GL(V) × G_m` containing `(γ, q)`.
See more: frenkel-langlands-loop-groups, §10.4.1, unnumbered, p. 342.
Catalogue: rt-con-group-specialized-equivariant-k-theory-springer-fiber. -/
def generatedAlgebraicSubgroup (γ : GeneralLinearGroup k V) (q : kˣ) :
    Subgroup (GeneralLinearGroup k V × kˣ) :=
  sInf {H | IsZariskiClosed (H : Set (GeneralLinearGroup k V × kˣ)) ∧ (γ, q) ∈ H}

end LinearMap.GeneralLinearGroup

/-- The specialisation `M_{(γ,q)} = M ⊗_R k_{(γ,q)}` of an `R`-module at a point `R → k` (the
`R`-algebra structure on `k`); for `M = K^A(Sp_u)`, `R = Rep A`, this is `K^A(Sp_u)_{(γ,q)}`.
See more: frenkel-langlands-loop-groups, §10.4.1, unnumbered, p. 342.
Catalogue: rt-con-group-specialized-equivariant-k-theory-springer-fiber. -/
abbrev Module.Specialization (R k M : Type*) [CommRing R] [CommRing k] [Algebra R k]
    [AddCommGroup M] [Module R M] : Type _ :=
  TensorProduct R k M

/-- The specialisation `H_χ = H / (z - χ(z) : z ∈ Z(H))` of a `k`-algebra `H` at a central character
`χ : Z(H) → k`; for `H = H(G(F), I) ≅ K^{^LG × ℂˣ}(St)` and `χ` the point `(γ, q)`, it is
`K^{^LG × ℂˣ}(St)_{(γ,q)}`.
See more: frenkel-langlands-loop-groups, §10.4.1, unnumbered, pp. 341-342.
Catalogue: rt-con-affine-hecke-algebra-specialized-central-character. -/
abbrev Algebra.CentralSpecialization {k H : Type*} [CommRing k] [Ring H] [Algebra k H]
    (χ : Subalgebra.center k H →ₐ[k] k) : Type _ :=
  RingQuot fun x y : H => ∃ z : Subalgebra.center k H, x = z ∧ y = algebraMap k H (χ z)
