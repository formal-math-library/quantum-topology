import Canon.Topology.Algebra.Ring.FlatCentral.Functor
import Mathlib.Algebra.Module.RingHom
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.EssentialImage

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe w u v u₁ v₁

namespace SSet

/-- `C_{c₀//c₁}`: for an edge `f : c₀ → c₁` of `X`, the simplicial set
`Fun(Δ[2], X) ×_{Fun(Δ[1], X)} {f}` of diagrams `c₀ → c → c₁` whose composite (the edge `0 → 2`,
restriction along `δ 1`) is `f`; its vertices are the 2-simplices with long edge `f`.
See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I, §1.3.7, unnumbered
(p. 21).
Catalogue: rt-con-cc0-c1-diagrams-fixed-composite. -/
noncomputable def factorizations (X : SSet.{u}) (f : Δ[1] ⟶ X) : SSet.{u} :=
  pullback ((MonoidalClosed.pre (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2])).app X)
    (MonoidalClosed.curry (fst Δ[1] Δ[0] ≫ f))

end SSet

namespace CategoryTheory

namespace ModTensorCat

variable {Z : Type u} [CommRing Z] {A : Type v} [Ring A] [Algebra Z A] {C : Type u₁}
  [Category.{v₁} C] [Preadditive C] [Linear Z C]

/-- `A–mod⊗C` is preadditive: sums, negatives, differences and integer multiples of morphisms
are taken in `C` (they again intertwine the actions); the zero morphism is the one of the
`HasZeroMorphisms` instance of `A–mod⊗C`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
instance instPreadditive : Preadditive (ModTensorCat Z A C) where
  homGroup M N :=
    letI : Add (M ⟶ N) := ⟨fun f g => ⟨f.hom + g.hom, fun a => by
      rw [Preadditive.comp_add, Preadditive.add_comp, f.comm, g.comm]⟩⟩
    letI : Neg (M ⟶ N) := ⟨fun f => ⟨-f.hom, fun a => by
      rw [Preadditive.comp_neg, Preadditive.neg_comp, f.comm]⟩⟩
    letI : Sub (M ⟶ N) := ⟨fun f g => ⟨f.hom - g.hom, fun a => by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, f.comm, g.comm]⟩⟩
    letI : SMul ℕ (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, fun a => by
      rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, f.comm]⟩⟩
    letI : SMul ℤ (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, fun a => by
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, f.comm]⟩⟩
    Function.Injective.addCommGroup Hom.hom (fun _ _ h => Hom.ext h) rfl (fun _ _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ _ _ _ := Hom.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (Preadditive.comp_add _ _ _ _ _ _)

end ModTensorCat

namespace Linear

variable (Z : Type u) [CommRing Z] (Z' : Type v) [CommRing Z'] [Algebra Z Z'] (C : Type u₁)
  [Category.{v₁} C] [Preadditive C] [Linear Z C]

/-- The base-changed category `C_{Z'}` for `φ : Z → Z'`: objects of `C` with an action of `Z'`
whose restriction along `φ` is the central `Z`-action (a `Z`-algebra map `Z' → End X`); morphisms
commute with the `Z'`-actions.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
abbrev CentralBaseChange := ModTensorCat Z Z' C

variable {Z Z' C}

/-- `Z'` maps to the centre of `C_{Z'}`: the ring map `Z' →+* CatCenter C_{Z'}` (Mathlib's
centre `End (𝟭 _)`) sending `z'` to its action `M.act z'` on every object `M`, which is a morphism
of `C_{Z'}` as `Z'` is commutative, naturally in `M`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
def CentralBaseChange.centerMap : Z' →+* CatCenter (CentralBaseChange Z Z' C) where
  toFun z' :=
    { app M := (⟨M.act z', fun a => by
        change M.act z' * M.act a = M.act a * M.act z'
        rw [← map_mul, ← map_mul, mul_comm]⟩ : M ⟶ M)
      naturality _ _ f := ModTensorCat.Hom.ext (f.comm z').symm }
  map_one' := NatTrans.ext (funext fun M => ModTensorCat.Hom.ext (map_one M.act))
  map_mul' a b := NatTrans.ext (funext fun M => ModTensorCat.Hom.ext (map_mul M.act a b))
  map_zero' := NatTrans.ext (funext fun M => ModTensorCat.Hom.ext (map_zero M.act))
  map_add' a b := NatTrans.ext (funext fun M => ModTensorCat.Hom.ext (map_add M.act a b))

/-- `C_{Z'}` is `Z'`-linear through its centre map: `z' • f = (M.act z') ≫ f` for `f : M ⟶ N`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
instance CentralBaseChange.instLinear : Linear Z' (CentralBaseChange Z Z' C) :=
  Linear.ofRingMorphism CentralBaseChange.centerMap

/-- The action of `Z'` on `F_Z(X)` for `M = (X, Z' → End X)` in `C_{Z'}`:
`z' ↦ F_Z(M.act z')`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
def CentralBaseChange.actionRingHom (F : C ⥤ ModuleCat.{w} Z) [F.Additive]
    (M : CentralBaseChange Z Z' C) : Z' →+* Module.End Z (F.obj M.obj) where
  toFun z' := (F.map (M.act z')).hom
  map_one' := by
    change (F.map (M.act 1)).hom = 1
    rw [map_one]; exact congrArg ModuleCat.Hom.hom (F.map_id M.obj)
  map_mul' a b := by
    change (F.map (M.act (a * b))).hom = (F.map (M.act a)).hom * (F.map (M.act b)).hom
    rw [map_mul]; exact congrArg ModuleCat.Hom.hom (F.map_comp (M.act b) (M.act a))
  map_zero' := by
    change (F.map (M.act 0)).hom = 0
    rw [map_zero]; exact congrArg ModuleCat.Hom.hom (F.map_zero M.obj M.obj)
  map_add' a b := by
    change (F.map (M.act (a + b))).hom = (F.map (M.act a)).hom + (F.map (M.act b)).hom
    rw [map_add]; exact congrArg ModuleCat.Hom.hom F.map_add

/-- `F_{Z'} : C_{Z'} ⥤ Z'-mod`: `F_Z(X)` with `z'` acting by `F_Z(M.act z')`; followed by
restriction of scalars along `φ` it is `C_{Z'} ⥤ C ⥤ Z-mod` (for `Z`-linear `F_Z`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-base-changed-category-c-z-homomorphism-z-z. -/
def CentralBaseChange.moduleFunctor (F : C ⥤ ModuleCat.{w} Z) [F.Additive] :
    CentralBaseChange Z Z' C ⥤ ModuleCat.{w} Z' where
  obj M := letI := Module.compHom (F.obj M.obj) (actionRingHom F M)
    ModuleCat.of Z' (F.obj M.obj)
  map {M N} f := letI := Module.compHom (F.obj M.obj) (actionRingHom F M)
    letI := Module.compHom (F.obj N.obj) (actionRingHom F N)
    ModuleCat.ofHom
      { toFun := (F.map f.hom).hom
        map_add' := map_add (F.map f.hom).hom
        map_smul' := fun z' m => congrArg (fun g => ModuleCat.Hom.hom g m)
          (by rw [← F.map_comp, ← F.map_comp, f.comm] :
            F.map (M.act z') ≫ F.map f.hom = F.map f.hom ≫ F.map (N.act z')) }
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun m => by
    have := congrArg (fun g : F.obj M.obj ⟶ F.obj M.obj => g.hom m) (F.map_id M.obj)
    exact this)
  map_comp {M _ O} f g := ModuleCat.hom_ext (LinearMap.ext fun m => by
    have := congrArg (fun h : F.obj M.obj ⟶ F.obj O.obj => h.hom m) (F.map_comp f.hom g.hom)
    exact this)

variable (Z C)

/-- The functor `(M, X) ↦ (Y ↦ Hom_Z(M, Hom_C(X, Y)))`, contravariant in `(M, X)`; `M ⊗_Z X`
is the object corepresenting its value.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (opening of the section) (p.148).
Catalogue: rt-con-tensor-product-functor-z-mod-x-c-c-z-mapping-center-c. -/
def tensorHomFunctor : (ModuleCat.{v₁} Z × C)ᵒᵖ ⥤ C ⥤ Type v₁ where
  obj p :=
    { obj Y := p.unop.1 →ₗ[Z] (p.unop.2 ⟶ Y)
      map g := ↾fun φ ↦ Linear.rightComp Z p.unop.2 g ∘ₗ φ }
  map f := { app Y := ↾fun φ ↦ Linear.leftComp Z Y f.unop.2 ∘ₗ φ ∘ₗ f.unop.1.hom }

/-- The tensor product functor `Z-mod × C ⥤ C`, `(M, X) ↦ M ⊗_Z X`, for `Z` mapping to the centre
of `C`: `M ⊗_Z X` corepresents `Y ↦ Hom_Z(M, Hom_C(X, Y))`, functorially in `(M, X)` (by
Yoneda); the corepresenting objects are taken to exist.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (opening of the section) (p.148).
Catalogue: rt-con-tensor-product-functor-z-mod-x-c-c-z-mapping-center-c. -/
noncomputable def tensorFunctor [∀ p, ((tensorHomFunctor Z C).obj p).IsCorepresentable] :
    ModuleCat.{v₁} Z × C ⥤ C :=
  Functor.essImage.liftFunctor (tensorHomFunctor Z C).rightOp coyoneda.rightOp fun p =>
    ⟨_, ⟨((tensorHomFunctor Z C).obj (op p)).coreprW.op.symm⟩⟩

end Linear

namespace ModTensorCat

variable (Z : Type u) [CommRing Z] (A : Type v) [Ring A] [Algebra Z A] (C : Type u₁)
  [Category.{v₁} C] [Preadditive C] [Linear Z C]

/-- `φ^* : C ⥤ C_{Z'}`, `X ↦ Z' ⊗_Z X`: the left adjoint of the forgetful functor
`C_{Z'} = Z'–mod⊗C ⥤ C`, taken to exist (`IsRightAdjoint`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-left-adjoint-phi-forgetful-functor-c-z-c-preservation-flatne. -/
noncomputable abbrev extend [(forget Z A C).IsRightAdjoint] : C ⥤ ModTensorCat Z A C :=
  (forget Z A C).leftAdjoint

end ModTensorCat

end CategoryTheory
