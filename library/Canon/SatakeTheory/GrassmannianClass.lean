import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.Comodule.Forgetful
import Canon.ClassicalLanglands.Representation.Weight
import Canon.LanglandsStatement.Satake.Cohomology
import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.SatakeTheory.ClosedSupportClass
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The cohomology of the affine Grassmannian and its primitive classes

In a lattice model the part `Gr^{(n)}` of level `n` of the affine Grassmannian is a closed subset
of the ambient variety of that level. A class on the affine Grassmannian is a family of classes
of these subsets that the Gysin maps from level to level respect. Cup product makes such a class
act on the cohomology of the Satake category; when it acts as a derivation for a monoidal
structure the class is primitive, and a fibre functor sends it to an element of the Lie algebra.

## Main definitions

* `SatakeTheory.grassmannianPart`: `Gr^{(n)}` in the ambient variety of level `n`.
* `SatakeTheory.grassmannianCohomology`: the classes of degree `a` on the affine Grassmannian.
* `SatakeTheory.IsActionOf`: the action of a class on cohomology by cup product.
* `SatakeTheory.IsPrimitiveClass`, `SatakeTheory.IsLieAlgebraImage`: primitive classes and their images
  in a Lie algebra.
-/

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open DerivedGeometry ClassicalLanglands LanglandsStatement
open scoped DirectSum TensorProduct

namespace SatakeTheory

section Germ

variable {R : Type v} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {D : Type*} [Category D] {k : Type v} [CommRing k]
  (G : D ⥤ StableSystemCat R F) {H : ∀ n, C n ⥤ ModuleCat.{v} k}
  (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1))

/-- The germ of an element of a level, read on a composite with the descended functor. -/
def germOfLevel (A : D) {n : ℕ} (hn : StableSystem.start (G.obj A) ≤ n) :
    (H n).obj (StableSystem.obj (G.obj A) n) →ₗ[k]
      (G ⋙ StableSystemCat.descend (R := R) H τ).obj A :=
  StableSystemCat.spreadGerm H τ (G.obj A) hn

end Germ

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The part `Gr^{(n)}` of level `n` of the affine Grassmannian, as a closed subset of the ambient
variety of level `n`, whose points are subspaces of `t⁻ⁿΛ₀ / tⁿΛ₀`: the set spanned by the lattices
`gΛ₀` of the loops `g` with `tⁿΛ₀ ⊆ gΛ₀ ⊆ t⁻ⁿΛ₀`.

See more: ginzburg-perverse-loop-group p.7, zhu-intro-affine-grassmannians p.8
Convention: only the underlying closed set is kept, which is all that cohomology needs; `k` is algebraically closed, so the closure of the `k`-points of the loops is that set (for a connected reductive group these points are its closed points). -/
def grassmannianPart [IsAlgClosed k] (n : ℕ) : Set (ρ.latticeAmbient n k).left :=
  closure (ρ.levelPoints n Set.univ)

/-- The part of level `n` is closed. -/
theorem isClosed_grassmannianPart [IsAlgClosed k] (n : ℕ) : IsClosed (grassmannianPart ρ n) :=
  isClosed_closure

variable [IsAlgClosed k] [CharZero k]

/-- A family with a class of degree `a` on each `Gr^{(n)}`, the ambient of the cohomology of the
affine Grassmannian.

See more: zhu-intro-affine-grassmannians p.71
Convention: no compatibility between levels is asked here, that is `grassmannianCohomology`. -/
abbrev LevelClasses (a : ℕ) : Type (u + 1) :=
  ∀ n, closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

open Classical in
/-- A fundamental class of the inclusion of level `n` into the next, `γ n` itself when it is one. -/
def inclusionClass (n : ℕ) : Σ e : ℕ, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj
      (structureModule (ρ.latticeAmbient n k))) e :=
  if IsFundamentalClass (γ n) then ⟨d n, γ n⟩
  else ⟨_, (ρ.exists_isFundamentalClass_ambientInclusion n).choose_spec.choose⟩

/-- The cohomology `H^a(Gr)` of the affine Grassmannian: the families of classes of degree `a` on
its parts of each level in which each class is the restriction of the next.

See more: zhu-intro-affine-grassmannians p.71, ginzburg-perverse-loop-group p.15
Convention: the limit of the cohomology of the levels in a lattice model. -/
def grassmannianCohomology (a : ℕ) : Submodule k (LevelClasses ρ a) where
  carrier := {x | ∀ n, IsRestriction (inclusionClass ρ γ n).2 (x (n + 1)) (x n)}
  zero_mem' _ := IsRestriction.zero
  add_mem' hx hy n := (hx n).add (hy n)
  smul_mem' c _ hx n := (hx n).smul c

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) {a : ℕ}

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- The class in the cohomology of the Satake category of a class of degree `e` of a level. -/
def levelClass (A : ρ.SatakeCategory P) {n : ℕ} (hn : StableSystem.start A.obj ≤ n) (e : ℤ) :
    (pointPushforward (ρ.latticeAmbient n k) e).obj (StableSystem.obj A.obj n) →ₗ[k]
      (ρ.cohomology P γ).obj A :=
  (germOfLevel (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (H := fun n => totalPointPushforward (ρ.latticeAmbient n k))
    (ρ.IsSatakeSystem P).ι (ρ.levelTransition γ) A hn).comp
    (DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient n k) e).obj
      (StableSystem.obj A.obj n) : Type u)) e)

/-- A natural endomorphism `η` of cohomology is the action of a family `x` of classes by cup
product: at every level at which an object lives in the Satake category, every class `h` has a
cup product with the class of that level, to whose germ `η` sends that of `h`. As germs of levels
fill the cohomology and cup products are unique, there is then only one such `η`.

See more: zhu-intro-affine-grassmannians p.71
Convention: cup products on a level are read through restriction to the part of that level, on which the object lives; exactness of the push-forwards along the inclusions of levels, which the cohomology functor asks, is inherited as a hypothesis and holds for these closed immersions. -/
def IsActionOf (x : LevelClasses ρ a) (η : ρ.cohomology P γ ⟶ ρ.cohomology P γ) : Prop :=
  ∀ (A : ρ.SatakeCategory P) (n : ℕ) (hn : StableSystem.start A.obj ≤ n),
    ρ.IsSatakeModule P n (StableSystem.obj A.obj n) →
    ∀ (e : ℤ) (h : (pointPushforward (ρ.latticeAmbient n k) e).obj (StableSystem.obj A.obj n)),
      ∃ h' : (pointPushforward (ρ.latticeAmbient n k) (e + a)).obj (StableSystem.obj A.obj n),
        IsCupProduct (x n) h h' ∧
          (η.app A).hom (levelClass ρ γ P A hn e h) = levelClass ρ γ P A hn (e + a) h'

/-- The cohomology `H*(Gr)` of the affine Grassmannian, in all degrees. -/
abbrev TotalCohomology : Type (u + 1) :=
  ⨁ a, grassmannianCohomology ρ γ a

variable {ρ γ P} in
/-- The map `y ↦ y ∪ u` from `H*(Gr)` to `H(A)`, for a class `u` in `H(A)`. -/
def cupWith (act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ))
    {A : ρ.SatakeCategory P} (u : (ρ.cohomology P γ).obj A) :
    TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ).obj A where
  toFun y := ((act y).app A).hom u
  map_add' y z := by rw [map_add]; rfl
  map_smul' c y := by rw [map_smul]; rfl

/-- An element `t` of `H*(Gr) ⊗ H*(Gr)` is the coproduct `m^*y` of an element `y` of `H*(Gr)`, for
the convolution map `m`: when `H*(Gr)` acts on cohomology by cup product, `y` acts on
`H(A ⋆ B) = H(A) ⊗ H(B)` as `t`. -/
def IsCoproduct [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]
    (y : TotalCohomology ρ γ) (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ) : Prop :=
  ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
    ∃ act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ),
      (∀ a x, IsActionOf ρ γ P x.1
        (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x))) ∧
      ∀ (A B : ρ.SatakeCategory P) (u : (ρ.cohomology P γ).obj A) (v : (ρ.cohomology P γ).obj B),
        ((act y).app (A ⊗ B)).hom
            ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (u ⊗ₜ[k] v)) =
          (Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom
            (TensorProduct.map (cupWith act u) (cupWith act v) t)

/-- A family `x` is a primitive class of degree `a` on the affine Grassmannian: it is a class of
`H*(Gr)` with coproduct `x ⊗ 1 + 1 ⊗ x`, for the unit `1`, the class that acts as the identity.
Equivalently `m^* x = x ⊗ 1 + 1 ⊗ x` for the multiplication `m` of loops
(`SatakeTheory.isPrimitiveClass_iff_isLoopCoproduct`, `SatakeTheory.isCoproduct_iff_isLoopCoproduct`).

See more: zhu-intro-affine-grassmannians p.71, ginzburg-perverse-loop-group p.46 -/
def IsPrimitiveClass [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]
    (x : LevelClasses ρ a) : Prop :=
  ∃ (y : grassmannianCohomology ρ γ a) (e : grassmannianCohomology ρ γ 0), y.1 = x ∧
    IsActionOf ρ γ P e.1 (𝟙 _) ∧
    let y' := DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a y
    let e' := DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) 0 e
    IsCoproduct ρ γ P y' (y' ⊗ₜ e' + e' ⊗ₜ y')

/-- An element `ξ` of the Lie algebra of `Spec A` is the image of a primitive class `x`, where
`Spec A` is the Tannakian group of the Satake category with the fibre functor `H`: `S` is a
monoidal equivalence from its representations, with a monoidal isomorphism `β` from `H ∘ S` to the
forgetful functor, and cup product by `x`, a derivation of `H`, becomes the action of `ξ`.

See more: zhu-intro-affine-grassmannians p.71, ginzburg-perverse-loop-group p.47 -/
def IsLieAlgebraImage [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]
    {A : Type v} [CommRing A] [HopfAlgebra k A]
    (S : FDComod k A ⥤ ρ.SatakeCategory P) [S.Monoidal]
    (β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule)
    (x : LevelClasses ρ a) (ξ : HopfAlgebra.PointDerivation k A) : Prop :=
  S.IsEquivalence ∧ β.hom.IsMonoidal ∧ IsPrimitiveClass ρ γ P x ∧
    ∃ η, IsActionOf ρ γ P x η ∧ (ρ.cohomology P γ).IsMonoidalDerivation η ∧
      ∀ V : FDComod k A, η.app (S.obj V) ≫ β.hom.app V =
        β.hom.app V ≫ ModuleCat.ofHom (HopfAlgebra.PointDerivation.differential V ξ)

end SatakeTheory

end
