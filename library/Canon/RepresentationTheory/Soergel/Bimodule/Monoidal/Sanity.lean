import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.RepresentationTheory.Soergel.Bimodule.Monoidal
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

universe u

open CategoryTheory MonoidalCategory TensorProduct

attribute [local instance] Bimod.monBicategory

/-- The monoidal unit of `ℚ × ℚ`-bimodules is `R = ℚ × ℚ` itself: it is two-dimensional over
`ℚ`.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
theorem BimodCat.finrank_tensorUnit : Module.finrank ℚ (𝟙_ (BimodCat ℚ (ℚ × ℚ))).X = 2 := by
  show Module.finrank ℚ (ℚ × ℚ) = 2
  simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]

/-- `R ⊗_R R ≅ R`: for `R = ℚ × ℚ` the tensor square of the unit is two-dimensional over `ℚ`
(it would be four-dimensional for `⊗_ℚ`).
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
theorem BimodCat.finrank_tensorUnit_tensorUnit :
    Module.finrank ℚ (𝟙_ (BimodCat ℚ (ℚ × ℚ)) ⊗ 𝟙_ (BimodCat ℚ (ℚ × ℚ))).X = 2 := by
  let i := λ_ (𝟙_ (BimodCat ℚ (ℚ × ℚ)))
  let e : (𝟙_ (BimodCat ℚ (ℚ × ℚ)) ⊗ 𝟙_ (BimodCat ℚ (ℚ × ℚ))).X ≅
      (𝟙_ (BimodCat ℚ (ℚ × ℚ))).X :=
    { hom := Bimod.Hom.hom i.hom
      inv := Bimod.Hom.hom i.inv
      hom_inv_id := congrArg Bimod.Hom.hom i.hom_inv_id
      inv_hom_id := congrArg Bimod.Hom.hom i.inv_hom_id }
  rw [e.toLinearEquiv.finrank_eq]
  show Module.finrank ℚ (ℚ × ℚ) = 2
  simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]

/-- The tensor product is over `R`: in `M ⊗ N` one has `(m r) ⊗ n = m ⊗ (r n)` for `r ∈ R`.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
theorem BimodCat.tensor_balanced (k : Type u) [CommRing k] (R : Type u) [Ring R] [Algebra k R]
    (M N : BimodCat k R) (m : M.X) (r : R) (n : N.X) :
    (Limits.coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft) :
        M.X ⊗ N.X ⟶ (M ⊗ N).X) (M.actRight (m ⊗ₜ[k] r) ⊗ₜ[k] n) =
      (Limits.coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft) :
        M.X ⊗ N.X ⟶ (M ⊗ N).X) (m ⊗ₜ[k] N.actLeft (r ⊗ₜ[k] n)) :=
  ConcreteCategory.congr_hom (Limits.coequalizer.condition (M.actRight ▷ N.X)
    ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft)) ((m ⊗ₜ[k] r) ⊗ₜ[k] n)

/-- Over a field `k`, `BimodCat k R` is Canon's `AlgCat.Bimodules k R` (qt-def-fiber-functor-2,
`Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic`): the same construction, `EndMonoidal R` in
`Bimod.monBicategory`; `BimodCat` is the general declaration (`k` any commutative ring).
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
theorem BimodCat.algCatBimodules_eq (k R : Type u) [Field k] [Ring R] [Algebra k R] :
    AlgCat.Bimodules k R = BimodCat k R :=
  rfl

namespace BimodCat

variable {k : Type u} [CommRing k] {R : Type u} [Ring R] [Algebra k R]

/-- The unit of the comparison: `M ≅ ofModuleCat (toModuleCat M)`, the identity on elements. -/
noncomputable def unitIsoApp (M : BimodCat k R) :
    M ≅ (ofModuleCat k R).obj ((toModuleCat k R).obj M) :=
  Bimod.isoOfIso
    (LinearEquiv.toModuleIso
      ({ toFun := id
         invFun := id
         map_add' := fun _ _ => rfl
         map_smul' := fun c m => by
           change c • m = envAct M (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c) m
           rw [AlgHom.commutes]; rfl
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        M.X ≃ₗ[k] ((ofModuleCat k R).obj ((toModuleCat k R).obj M)).X))
    (ModuleCat.MonoidalCategory.tensor_ext fun (r : R) (m : M.X) => by
      change leftAct M r m = envAct M (r ⊗ₜ[k] 1) m
      rw [envAct, Algebra.TensorProduct.lift_tmul, map_one, mul_one])
    (ModuleCat.MonoidalCategory.tensor_ext fun (m : M.X) (r : R) => by
      change rightAct M (MulOpposite.op r) m = envAct M (1 ⊗ₜ[k] MulOpposite.op r) m
      rw [envAct, Algebra.TensorProduct.lift_tmul, map_one, one_mul])

/-- The counit of the comparison: `toModuleCat (ofModuleCat N) ≅ N`, the identity on
elements. -/
noncomputable def counitIsoApp (N : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) :
    (toModuleCat k R).obj ((ofModuleCat k R).obj N) ≅ N :=
  LinearEquiv.toModuleIso
    ({ toFun := id
       invFun := id
       map_add' := fun _ _ => rfl
       map_smul' := fun x (n : ((ofModuleCat k R).obj N).X) => by
         change envAct ((ofModuleCat k R).obj N) x n = (x • (show N from n) : N)
         induction x using TensorProduct.induction_on with
         | zero =>
           rw [map_zero, LinearMap.zero_apply]
           exact (zero_smul (R ⊗[k] Rᵐᵒᵖ) (show N from n)).symm
         | tmul r s =>
           rw [envAct, Algebra.TensorProduct.lift_tmul]
           change (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • ((1 : R) ⊗ₜ[k] s) • (show N from n) = _
           rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
         | add x y hx hy =>
           rw [map_add, LinearMap.add_apply, hx, hy]; exact (add_smul x y (show N from n)).symm
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
      (toModuleCat k R).obj ((ofModuleCat k R).obj N) ≃ₗ[R ⊗[k] Rᵐᵒᵖ] N)

/-- The comparison functor `BimodCat k R ⥤ ModuleCat (R ⊗[k] Rᵐᵒᵖ)` is an equivalence.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
theorem isEquivalence_toModuleCat : (toModuleCat k R).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (toModuleCat k R) (ofModuleCat k R)
    (NatIso.ofComponents unitIsoApp fun _ => rfl)
    (NatIso.ofComponents counitIsoApp fun _ => rfl)).isEquivalence_functor

/-- The quotient map `M ⊗_k N → M ⊗_R N` (the coequalizer defining `M ⊗ N`). -/
noncomputable abbrev tensorπ (M N : BimodCat k R) : M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  Limits.coequalizer.π (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft)

/-- Every element of `M ⊗ N` is the image of an element of `M ⊗_k N`.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
theorem tensorπ_surjective (M N : BimodCat k R) : Function.Surjective (tensorπ M N).hom :=
  (ModuleCat.epi_iff_surjective (tensorπ M N)).mp (Limits.coequalizer.π_epi (f := M.actRight ▷ N.X)
    (g := (α_ _ _ _).hom ≫ M.X ◁ N.actLeft))

/-- Under the comparison, `M ⊗ N` is balanced over `R`: `π(m r ⊗ n) = π(m ⊗ r n)`, the
actions read in `R ⊗[k] Rᵐᵒᵖ`-module terms.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
theorem toModuleCat_tensor_balanced (M N : BimodCat k R) (r : R) (m : M.X) (n : N.X) :
    (tensorπ M N).hom
        ((((1 : R) ⊗ₜ[k] MulOpposite.op r) • (@id ((toModuleCat k R).obj M) m) : M.X) ⊗ₜ[k] n) =
      (tensorπ M N).hom
        (m ⊗ₜ[k] ((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • (@id ((toModuleCat k R).obj N) n) : N.X)) := by
  have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Limits.coequalizer.condition
    (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft))) ((m ⊗ₜ[k] r) ⊗ₜ[k] n)
  have hM : ((((1 : R) ⊗ₜ[k] MulOpposite.op r) • (@id ((toModuleCat k R).obj M) m) : M.X)) =
      rightAct M (MulOpposite.op r) m := by
    change envAct M _ m = _
    rw [envAct, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  have hN : (((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • (@id ((toModuleCat k R).obj N) n) : N.X)) =
      leftAct N r n := by
    change envAct N _ n = _
    rw [envAct, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rw [hM, hN]
  exact h

/-- Under the comparison, `R ⊗[k] Rᵐᵒᵖ` acts on `M ⊗ N` by the left action of `M` and the right
action of `N`: `(r ⊗ op s) • π(m ⊗ n) = π((r ⊗ 1) • m ⊗ (1 ⊗ op s) • n)`.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
theorem toModuleCat_tensor_smul (M N : BimodCat k R) (r s : R) (m : M.X) (n : N.X) :
    ((r ⊗ₜ[k] MulOpposite.op s) •
        (@id ((toModuleCat k R).obj (M ⊗ N)) ((tensorπ M N).hom (m ⊗ₜ[k] n))) : (M ⊗ N).X) =
      (tensorπ M N).hom
        ((((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • (@id ((toModuleCat k R).obj M) m) : M.X)) ⊗ₜ[k]
          (((1 : R) ⊗ₜ[k] MulOpposite.op s) • (@id ((toModuleCat k R).obj N) n) : N.X)) := by
  have hM : (((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • (@id ((toModuleCat k R).obj M) m) : M.X)) =
      leftAct M r m := by
    change envAct M _ m = _
    rw [envAct, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have hN : ((((1 : R) ⊗ₜ[k] MulOpposite.op s) • (@id ((toModuleCat k R).obj N) n) : N.X)) =
      rightAct N (MulOpposite.op s) n := by
    change envAct N _ n = _
    rw [envAct, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rw [hM, hN]
  change envAct (M ⊗ N) _ _ = _
  rw [envAct, Algebra.TensorProduct.lift_tmul]
  change leftAct (M ⊗ N) r (rightAct (M ⊗ N) (MulOpposite.op s) ((tensorπ M N).hom (m ⊗ₜ[k] n))) = _
  have hr := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (Bimod.TensorBimod.π_tensor_id_actRight M N))
    ((m ⊗ₜ[k] n) ⊗ₜ[k] s)
  have hl := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (Bimod.TensorBimod.whiskerLeft_π_actLeft M N))
    (r ⊗ₜ[k] (m ⊗ₜ[k] rightAct N (MulOpposite.op s) n))
  exact (congrArg (leftAct (M ⊗ N) r) hr).trans hl

end BimodCat

namespace BimodCat

/-- `ℚ` as a `ℚ × ℚ`-bimodule with both actions through the algebra map `φ : ℚ × ℚ → ℚ`. -/
noncomputable def projBimod (φ : (ℚ × ℚ) →ₐ[ℚ] ℚ) : BimodCat ℚ (ℚ × ℚ) :=
  letI : Module ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)ᵐᵒᵖ) ℚ := Module.compHom ℚ
    (Algebra.TensorProduct.lift φ (φ.comp (AlgEquiv.toOpposite ℚ (ℚ × ℚ)).symm.toAlgHom)
      fun _ _ => Commute.all _ _).toRingHom
  (ofModuleCat ℚ (ℚ × ℚ)).obj (ModuleCat.of _ ℚ)

/-- `ℚ` with `ℚ × ℚ` acting through the first projection. -/
noncomputable abbrev fstBimod : BimodCat ℚ (ℚ × ℚ) := projBimod (AlgHom.fst ℚ ℚ ℚ)
/-- `ℚ` with `ℚ × ℚ` acting through the second projection. -/
noncomputable abbrev sndBimod : BimodCat ℚ (ℚ × ℚ) := projBimod (AlgHom.snd ℚ ℚ ℚ)

/-- Two non-unit bimodules: for `R = ℚ × ℚ`, `ℚ` acted on through the first projection tensored
over `R` with `ℚ` acted on through the second is zero (over `k = ℚ` it would be `ℚ`).
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
theorem finrank_tensor_fst_snd : Module.finrank ℚ (fstBimod ⊗ sndBimod).X = 0 := by
  have hπ : tensorπ fstBimod sndBimod = 0 := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun m n => ?_
    have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Limits.coequalizer.condition
      (fstBimod.actRight ▷ sndBimod.X) ((α_ _ _ _).hom ≫ fstBimod.X ◁ sndBimod.actLeft)))
      ((m ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) ⊗ₜ[ℚ] n)
    have h1 : fstBimod.actRight.hom (m ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) = m := by
      change (1 : ℚ) * 1 * (show ℚ from m) = m
      rw [mul_one, one_mul]
    have h0 : sndBimod.actLeft.hom (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] n) = (0 : sndBimod.X) := by
      change (0 : ℚ) * 1 * (show ℚ from n) = (0 : ℚ)
      rw [zero_mul, zero_mul]
    have e : (tensorπ fstBimod sndBimod).hom (m ⊗ₜ[ℚ] n) =
        (tensorπ fstBimod sndBimod).hom (m ⊗ₜ[ℚ] (0 : sndBimod.X)) :=
      (congrArg (fun x : fstBimod.X => (tensorπ fstBimod sndBimod).hom (x ⊗ₜ[ℚ] n)) h1).symm.trans
        (h.trans (congrArg (fun y : sndBimod.X => (tensorπ fstBimod sndBimod).hom (m ⊗ₜ[ℚ] y)) h0))
    exact e.trans ((congrArg (tensorπ fstBimod sndBimod).hom (tmul_zero sndBimod.X m)).trans
      (map_zero _))
  have : Subsingleton (fstBimod ⊗ sndBimod).X := ⟨fun x y => by
    obtain ⟨x, rfl⟩ := tensorπ_surjective fstBimod sndBimod x
    obtain ⟨y, rfl⟩ := tensorπ_surjective fstBimod sndBimod y
    rw [hπ]
    rfl⟩
  exact Module.finrank_zero_of_subsingleton

end BimodCat

namespace CategoryTheory.StringDiagram

/-- The boxes of the test signature (one colour of strand). -/
inductive TestBox : List Unit → List Unit → Type
  | sub : TestBox [(), ()] [()]
  | neg : TestBox [()] [()]
  | dbl : TestBox [()] [()]

/-- Every strand is interpreted as `ℤ` in `Type`. -/
abbrev testObj : Unit → Type := fun _ ↦ ℤ

/-- The test boxes in `Type`: `sub (a, b) = a - b`, `neg a = -a`, `dbl a = 2 a`. -/
def testBox : ∀ {s t : List Unit}, TestBox s t →
    (tensorWord testObj s ⟶ tensorWord testObj t)
  | _, _, .sub =>
    TypeCat.ofHom fun (p : ℤ × ℤ × PUnit.{1}) ↦ ((p.1 - p.2.1, PUnit.unit) : ℤ × PUnit.{1})
  | _, _, .neg => TypeCat.ofHom fun (p : ℤ × PUnit.{1}) ↦ ((-p.1, PUnit.unit) : ℤ × PUnit.{1})
  | _, _, .dbl => TypeCat.ofHom fun (p : ℤ × PUnit.{1}) ↦ ((2 * p.1, PUnit.unit) : ℤ × PUnit.{1})

/-- A box between strands acts on the strands it touches: on three strands `(a, b, c)`, `sub`
on the right pair and then `sub` on the result gives `a - (b - c)`.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
theorem eval_sub_right (a b c : ℤ) :
    eval testObj testBox
      (.layer [()] TestBox.sub [] (.layer [] TestBox.sub [] (.id [()])))
      (a, b, c, PUnit.unit) = (a - (b - c), PUnit.unit) := rfl

/-- Planar isotopy in its easiest instance: boxes on disjoint strands may be slid past each
other; either order of `neg` on the left strand and `dbl` on the right one gives `(-a, 2b)`.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
theorem eval_interchange (a b : ℤ) :
    eval testObj testBox
        (.layer [] TestBox.neg [()] (.layer [()] TestBox.dbl [] (.id [(), ()])))
        (a, b, PUnit.unit) = (-a, 2 * b, PUnit.unit) ∧
      eval testObj testBox
        (.layer [()] TestBox.dbl [] (.layer [] TestBox.neg [()] (.id [(), ()])))
        (a, b, PUnit.unit) = (-a, 2 * b, PUnit.unit) :=
  ⟨rfl, rfl⟩

/-- Vertical gluing of diagrams denotes composition of morphisms.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
theorem eval_comp {ι : Type*} {Box : List ι → List ι → Type*} {C : Type*} [Category C]
    [MonoidalCategory C] (obj : ι → C)
    (box : ∀ {s t : List ι}, Box s t → (tensorWord obj s ⟶ tensorWord obj t))
    {a b c : List ι} (d : StringDiagram Box a b) (e : StringDiagram Box b c) :
    eval obj box (d.comp e) = eval obj box d ≫ eval obj box e := by
  induction d with
  | id => simp only [comp, eval, Category.id_comp]
  | layer l f r rest ih => simp only [comp, eval, ih, Category.assoc]

section General

variable {ι : Type*} {Box : List ι → List ι → Type*} {C : Type*} [Category C] [MonoidalCategory C]
  (obj : ι → C) (box : ∀ {s t : List ι}, Box s t → (tensorWord obj s ⟶ tensorWord obj t))

/-- Transport: a cast diagram evaluates to the `eqToHom`-conjugate of the diagram's value. -/
theorem eval_cast {a b a' b' : List ι} (ha : a = a') (hb : b = b') (d : StringDiagram Box a b) :
    eval obj box (d.cast ha hb) =
      eqToHom (congrArg (tensorWord obj) ha.symm) ≫ eval obj box d ≫
        eqToHom (congrArg (tensorWord obj) hb) := by
  subst ha hb
  simp only [cast, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A layer with one more strand on its left is that strand whiskered on the left. -/
theorem layerHom_cons (x : ι) (l : List ι) {s t : List ι}
    (g : tensorWord obj s ⟶ tensorWord obj t) (r : List ι) :
    layerHom obj (x :: l) g r = obj x ◁ layerHom obj l g r := by
  simp only [layerHom, List.cons_append, tensorWordAppend, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, tensorWord]
  simp only [List.append_eq, comp_whiskerRight, whisker_assoc, Category.assoc, tensor_whiskerLeft,
    MonoidalCategory.whiskerLeft_comp, pentagon_inv, pentagon_assoc, Iso.inv_hom_id_assoc,
    pentagon_inv_hom_hom_hom_inv_assoc, pentagon_inv_hom_hom_hom_hom_assoc]

/-- Adding one strand on the left of a diagram whiskers its value on the left. -/
theorem eval_consLeft (x : ι) {a b : List ι} (d : StringDiagram Box a b) :
    eval obj box (consLeft x d) = obj x ◁ eval obj box d := by
  induction d with
  | id a => simp only [consLeft, eval, tensorWord]; exact (MonoidalCategory.whiskerLeft_id _ _).symm
  | layer l f r rest ih =>
    simp only [consLeft, eval, ih, layerHom_cons, MonoidalCategory.whiskerLeft_comp]
    rfl

/-- Horizontal juxtaposition on the left denotes `◁`: `⟦m ◁ d⟧` is `⟦m⟧ ◁ ⟦d⟧` conjugated by
`tensorWordAppend`.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
theorem eval_whiskerLeft (m : List ι) {a b : List ι} (d : StringDiagram Box a b) :
    eval obj box (whiskerLeft m d) =
      (tensorWordAppend obj m a).hom ≫ (tensorWord obj m ◁ eval obj box d) ≫
        (tensorWordAppend obj m b).inv := by
  induction m with
  | nil =>
    simp only [List.nil_append, whiskerLeft, tensorWord, tensorWordAppend, Iso.symm_hom,
      id_whiskerLeft, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  | cons x m ih =>
    simp only [List.cons_append, tensorWord, whiskerLeft, List.append_eq, eval_consLeft, ih,
      MonoidalCategory.whiskerLeft_comp, tensorWordAppend, Iso.trans_hom, whiskerLeftIso_hom,
      Iso.symm_hom, tensor_whiskerLeft, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      Category.assoc, Iso.inv_hom_id_assoc]

/-- Associativity of `tensorWordAppend` along `List.append_assoc`. -/
theorem tensorWordAppend_append_hom (a b c : List ι) :
    (tensorWordAppend obj a (b ++ c)).hom =
      eqToHom (congrArg (tensorWord obj) (List.append_assoc a b c).symm) ≫
        (tensorWordAppend obj (a ++ b) c).hom ≫ (tensorWordAppend obj a b).hom ▷ _ ≫
          (α_ _ _ _).hom ≫ _ ◁ (tensorWordAppend obj b c).inv := by
  induction a with
  | nil =>
    simp only [List.nil_append, tensorWord, tensorWordAppend, Iso.symm_hom, eqToHom_refl,
      leftUnitor_inv_whiskerRight, id_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, Category.id_comp]
  | cons x a ih =>
    simp only [List.cons_append, tensorWord, tensorWordAppend, List.append_eq, Iso.trans_hom,
      whiskerLeftIso_hom, ih, MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, Iso.symm_hom,
      Category.assoc, comp_whiskerRight, whisker_assoc, tensor_whiskerLeft,
      pentagon_inv_hom_hom_hom_hom_assoc, Iso.inv_hom_id_assoc]

/-- Associativity of `tensorWordAppend` along `List.append_assoc`, inverse form. -/
theorem tensorWordAppend_append_inv (a b c : List ι) :
    (tensorWordAppend obj a (b ++ c)).inv =
      _ ◁ (tensorWordAppend obj b c).hom ≫ (α_ _ _ _).inv ≫ (tensorWordAppend obj a b).inv ▷ _ ≫
        (tensorWordAppend obj (a ++ b) c).inv ≫
          eqToHom (congrArg (tensorWord obj) (List.append_assoc a b c)) := by
  rw [← cancel_epi (tensorWordAppend obj a (b ++ c)).hom, Iso.hom_inv_id,
    tensorWordAppend_append_hom]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc, eqToHom_trans, eqToHom_refl]

/-- A layer with more strands on its right, transported along `List.append_assoc`, is the
layer whiskered on the right. -/
@[reassoc]
theorem layerHom_append (l : List ι) {s t : List ι} (g : tensorWord obj s ⟶ tensorWord obj t)
    (r m : List ι) :
    eqToHom (congrArg (tensorWord obj) (List.append_assoc (l ++ s) r m)) ≫
        layerHom obj l g (r ++ m) ≫
          eqToHom (congrArg (tensorWord obj) (List.append_assoc (l ++ t) r m).symm) =
      (tensorWordAppend obj (l ++ s ++ r) m).hom ≫ layerHom obj l g r ▷ _ ≫
        (tensorWordAppend obj (l ++ t ++ r) m).inv := by
  have key : ∀ {A A' : List ι} (h : tensorWord obj A ⟶ tensorWord obj A'),
      eqToHom (congrArg (tensorWord obj) (List.append_assoc A r m)) ≫
          (tensorWordAppend obj A (r ++ m)).hom ≫ h ▷ _ ≫ (tensorWordAppend obj A' (r ++ m)).inv ≫
            eqToHom (congrArg (tensorWord obj) (List.append_assoc A' r m).symm) =
        (tensorWordAppend obj (A ++ r) m).hom ≫
          ((tensorWordAppend obj A r).hom ≫ h ▷ _ ≫ (tensorWordAppend obj A' r).inv) ▷ _ ≫
            (tensorWordAppend obj (A' ++ r) m).inv := by
    intro A A' h
    rw [tensorWordAppend_append_hom, tensorWordAppend_append_inv]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]
    rw [whisker_exchange_assoc]
    simp only [whiskerRight_tensor, whiskerLeft_inv_hom_assoc, Category.assoc,
      Iso.hom_inv_id_assoc, comp_whiskerRight]
  unfold layerHom
  simpa only [comp_whiskerRight, Category.assoc] using
    key ((tensorWordAppend obj l s).hom ≫ tensorWord obj l ◁ g ≫ (tensorWordAppend obj l t).inv)

/-- Horizontal juxtaposition on the right denotes `▷`: `⟦d ▷ m⟧` is `⟦d⟧ ▷ ⟦m⟧` conjugated by
`tensorWordAppend`.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
theorem eval_whiskerRight {a b : List ι} (d : StringDiagram Box a b) (m : List ι) :
    eval obj box (whiskerRight d m) =
      (tensorWordAppend obj a m).hom ≫ (eval obj box d ▷ tensorWord obj m) ≫
        (tensorWordAppend obj b m).inv := by
  induction d with
  | id a => simp only [whiskerRight, eval, id_whiskerRight, Category.id_comp, Iso.hom_inv_id]
  | layer l f r rest ih =>
    simp only [whiskerRight, eval_cast, eval, ih, Category.assoc, eqToHom_refl, Category.comp_id,
      comp_whiskerRight]
    simp only [layerHom_append_assoc, Iso.inv_hom_id_assoc]

/-- Horizontal juxtaposition of two diagrams denotes `⊗`: `⟦D ⊗ E⟧` is `⟦D⟧ ⊗ ⟦E⟧` conjugated
by `tensorWordAppend`.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
theorem eval_tensor {a b c d : List ι} (D : StringDiagram Box a b) (E : StringDiagram Box c d) :
    eval obj box (tensor D E) =
      (tensorWordAppend obj a c).hom ≫ (eval obj box D ⊗ₘ eval obj box E) ≫
        (tensorWordAppend obj b d).inv := by
  simp only [tensor, eval_comp obj box, eval_whiskerRight, eval_whiskerLeft, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [MonoidalCategory.tensorHom_def, Category.assoc]

end General

/-- One closed box (no strands in or out). -/
inductive ClosedBox : List Unit → List Unit → Type
  | three : ClosedBox [] []

/-- Every strand is interpreted as `ℚ` in `ModuleCat ℚ`. -/
abbrev closedObj : Unit → ModuleCat.{0} ℚ := fun _ ↦ ModuleCat.of ℚ ℚ

/-- The closed box is read as `3 • 𝟙` on the unit. -/
noncomputable def closedBox : ∀ {s t : List Unit}, ClosedBox s t →
    (tensorWord closedObj s ⟶ tensorWord closedObj t)
  | _, _, .three => (3 : ℚ) • 𝟙 (tensorWord closedObj [])

/-- Degenerate case: in `ModuleCat ℚ`, whose unit has non-trivial endomorphisms, a closed box
read as `3 • 𝟙` beside a strand `x` evaluates to `v ↦ 3 • v`.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
theorem eval_closed_beside_strand (v : tensorWord (C := ModuleCat.{0} ℚ) closedObj [()]) :
    (eval closedObj closedBox (.layer [()] ClosedBox.three [] (.id [()]))).hom v = (3 : ℚ) • v := by
  have h : eval closedObj closedBox (.layer [()] ClosedBox.three [] (.id [()])) =
      (3 : ℚ) • 𝟙 (tensorWord closedObj [()]) := by
    simp only [List.cons_append, List.nil_append, eval, layerHom, closedBox, Category.comp_id]
    simp only [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, MonoidalLinear.smul_whiskerRight,
      id_whiskerRight, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      hom_inv_whiskerRight_assoc, Iso.hom_inv_id]
  rw [h]
  rfl

end CategoryTheory.StringDiagram
