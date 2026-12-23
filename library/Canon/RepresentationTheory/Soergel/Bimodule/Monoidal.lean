import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.RingTheory.TensorProduct.Maps

universe u v w

open CategoryTheory MonoidalCategory TensorProduct

/-- The category of `R`-bimodules for a `k`-algebra `R` (central `k`-action), monoidal under the
tensor product over `R`, `B B' := B ⊗_R B'`, with unit the regular bimodule `R`: the monoidal
category of endomorphisms of `R`, as a monoid object of `ModuleCat k`, in the bicategory of
monoids and bimodules of `ModuleCat k`. Here `k` is any commutative ring and `R` any
`k`-algebra, commutative or not; `k` and `R` lie in one universe `u` (Mathlib's monoidal
structure on `ModuleCat.{u} k` needs `k : Type u`) and `BimodCat k R : Type (u + 1)`.
Not claimed: the grading. The source works with finitely generated graded `R`-bimodules and
maps of degree zero, for `R` a polynomial ring; the bimodules here carry no grading and no
finiteness condition. The source's juxtaposition `B B'` is written `B ⊗ B'`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
abbrev BimodCat (k : Type u) [CommRing k] (R : Type u) [Ring R] [Algebra k R] : Type (u + 1) :=
  letI := Bimod.monBicategory (C := ModuleCat.{u} k)
  EndMonoidal (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k R))

namespace BimodCat

attribute [local instance] Bimod.monBicategory

variable (k : Type u) [CommRing k] (R : Type u) [Ring R] [Algebra k R]

/-- `R`-bimodules and bimodule maps form a category (`Bimod.Hom`). This is Mathlib's instance
on `EndMonoidal`, which instance resolution also finds through the `abbrev` `BimodCat`; the two
agree at instance transparency (`with_reducible_and_instances rfl`) and not at reducible
transparency.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
noncomputable instance category : Category (BimodCat k R) :=
  inferInstanceAs (Category (EndMonoidal _))

/-- The monoidal structure on `R`-bimodules: `B ⊗ B' = B ⊗_R B'`, unit `R`. This is Mathlib's
instance on the endomorphisms of an object of a bicategory, which instance resolution also
finds through the `abbrev` `BimodCat`; the two agree at instance transparency
(`with_reducible_and_instances rfl`) and not at reducible transparency. Mathlib's
`simp` lemmas `tensorObj_def` and `tensorUnit_def` apply to it: they rewrite `B ⊗ B'` to
`B ≫ B'` and the unit to `𝟙 _`, the composition and the identity of `Bimod.monBicategory`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
noncomputable instance monoidalCategory : MonoidalCategory (BimodCat k R) :=
  inferInstanceAs (MonoidalCategory (_ ⟶ _))

variable {k R}

/-- The left action of `R` on an `R`-bimodule, `r ↦ (m ↦ r m)`, as a `k`-algebra map to
`k`-linear endomorphisms.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
noncomputable def leftAct (M : BimodCat k R) : R →ₐ[k] Module.End k M.X :=
  have hη (c : k) (m : M.X) : M.actLeft.hom (algebraMap k R c ⊗ₜ[k] m) = c • m :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.one_actLeft) (c ⊗ₜ[k] m)
  { toFun := fun r => M.actLeft.hom.comp (TensorProduct.mk k R M.X r)
    map_one' := LinearMap.ext fun m => by
      have := hη 1 m
      rw [map_one, one_smul] at this
      exact this
    map_mul' := fun r s => LinearMap.ext fun m =>
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.left_assoc) ((r ⊗ₜ[k] s) ⊗ₜ[k] m)
    map_zero' := LinearMap.ext fun m =>
      (congrArg (M.actLeft.hom : R ⊗[k] M.X →ₗ[k] M.X) (zero_tmul R m)).trans (map_zero _)
    map_add' := fun r s => LinearMap.ext fun m =>
      (congrArg (M.actLeft.hom : R ⊗[k] M.X →ₗ[k] M.X) (add_tmul r s m)).trans (map_add _ _ _)
    commutes' := fun c => LinearMap.ext fun m => hη c m }

/-- The right action of `R` on an `R`-bimodule, `op r ↦ (m ↦ m r)`, as a `k`-algebra map from
`Rᵐᵒᵖ` to `k`-linear endomorphisms.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
noncomputable def rightAct (M : BimodCat k R) : Rᵐᵒᵖ →ₐ[k] Module.End k M.X :=
  have hη (c : k) (m : M.X) : M.actRight.hom (m ⊗ₜ[k] algebraMap k R c) = c • m :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.actRight_one) (m ⊗ₜ[k] c)
  { toFun := fun r => M.actRight.hom.comp ((TensorProduct.mk k M.X R).flip r.unop)
    map_one' := LinearMap.ext fun m => by
      have := hη 1 m
      rw [map_one, one_smul] at this
      exact this
    map_mul' := fun r s => LinearMap.ext fun m =>
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.right_assoc) (m ⊗ₜ[k] (s.unop ⊗ₜ[k] r.unop))
    map_zero' := LinearMap.ext fun m =>
      (congrArg (M.actRight.hom : M.X ⊗[k] R →ₗ[k] M.X) (tmul_zero R m)).trans (map_zero _)
    map_add' := fun r s => LinearMap.ext fun m =>
      (congrArg (M.actRight.hom : M.X ⊗[k] R →ₗ[k] M.X) (tmul_add m r.unop s.unop)).trans
        (map_add _ _ _)
    commutes' := fun c => LinearMap.ext fun m => hη c m }

/-- The action of the enveloping algebra `R ⊗[k] Rᵐᵒᵖ` on an `R`-bimodule,
`(a ⊗ op b) • m = a m b`; the two actions commute by `Bimod.middle_assoc`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
noncomputable def envAct (M : BimodCat k R) : R ⊗[k] Rᵐᵒᵖ →ₐ[k] Module.End k M.X :=
  Algebra.TensorProduct.lift (leftAct M) (rightAct M) fun r s =>
    show Commute (leftAct M r) (rightAct M s) from LinearMap.ext fun m =>
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp M.middle_assoc)
      ((r ⊗ₜ[k] m) ⊗ₜ[k] s.unop)).symm

/-- An `R`-bimodule as an `R ⊗[k] Rᵐᵒᵖ`-module (Canon's bimodule carrier), through `envAct`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
noncomputable def toModuleCatObj (M : BimodCat k R) : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  letI := Module.compHom M.X (envAct M).toRingHom
  ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) M.X

variable (k R) in
/-- The comparison functor from `R`-bimodules (bimodule objects over `R` in `ModuleCat k`) to
`R ⊗[k] Rᵐᵒᵖ`-modules, the library's carrier of `R`-bimodules: same underlying module, the two
actions combined; a bimodule map is `R ⊗[k] Rᵐᵒᵖ`-linear.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
noncomputable def toModuleCat : BimodCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) where
  obj := toModuleCatObj
  map {M N} f := ModuleCat.ofHom (X := toModuleCatObj M) (Y := toModuleCatObj N)
    { toFun := f.hom.hom
      map_add' := map_add f.hom.hom
      map_smul' := fun x (m : M.X) => by
        change f.hom.hom (envAct M x m) = envAct N x (f.hom.hom m)
        induction x using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
        | tmul r s =>
          have hl (m : M.X) : f.hom.hom (M.actLeft.hom (r ⊗ₜ[k] m)) =
              N.actLeft.hom (r ⊗ₜ[k] f.hom.hom m) :=
            LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp f.left_act_hom) (r ⊗ₜ[k] m)
          have hr (m : M.X) : f.hom.hom (M.actRight.hom (m ⊗ₜ[k] s.unop)) =
              N.actRight.hom (f.hom.hom m ⊗ₜ[k] s.unop) :=
            LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp f.right_act_hom) (m ⊗ₜ[k] s.unop)
          exact (hl _).trans (congrArg _ (congrArg _ (hr m)))
        | add x y hx hy =>
          rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An `R ⊗[k] Rᵐᵒᵖ`-module as an `R`-bimodule: the `k`-module obtained by restriction along
`k → R ⊗[k] Rᵐᵒᵖ`, with left action `r m = (r ⊗ 1) • m` and right action
`m r = (1 ⊗ op r) • m`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
noncomputable def ofModuleCatObj (N : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) : BimodCat k R :=
  letI : Module k N := Module.compHom N (algebraMap k (R ⊗[k] Rᵐᵒᵖ))
  haveI : IsScalarTower k (R ⊗[k] Rᵐᵒᵖ) N := ⟨fun c x n => by
    change (c • x) • n = algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • (x • n)
    exact (congrArg (· • n) (Algebra.smul_def c x)).trans (mul_smul _ _ _)⟩
  haveI : SMulCommClass (R ⊗[k] Rᵐᵒᵖ) k N := ⟨fun x c n => by
    change x • algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • n = algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • x • n
    rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  { X := ModuleCat.of k N
    actLeft := ModuleCat.ofHom <| TensorProduct.lift <|
      ((Algebra.lsmul k k N (A := R ⊗[k] Rᵐᵒᵖ)).comp
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := Rᵐᵒᵖ))).toLinearMap
    actRight := ModuleCat.ofHom <| TensorProduct.lift <| LinearMap.flip <|
      ((Algebra.lsmul k k N (A := R ⊗[k] Rᵐᵒᵖ)).comp
        (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := Rᵐᵒᵖ))).toLinearMap ∘ₗ
          (MulOpposite.opLinearEquiv k).toLinearMap
    one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun (c : k) (n : N) => by
      change (algebraMap k R c ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • n = algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • n
      rw [Algebra.TensorProduct.algebraMap_apply]
    actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun (n : N) (c : k) => by
      change ((1 : R) ⊗ₜ[k] MulOpposite.op (algebraMap k R c)) • n =
        algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • n
      rw [Algebra.TensorProduct.algebraMap_apply', MulOpposite.algebraMap_apply]
    left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (r s : R) (n : N) => by
      change ((r * s) ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • n =
        (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • (s ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • n
      rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun (n : N) (r s : R) => by
      change ((1 : R) ⊗ₜ[k] MulOpposite.op (r * s)) • n =
        ((1 : R) ⊗ₜ[k] MulOpposite.op s) • ((1 : R) ⊗ₜ[k] MulOpposite.op r) • n
      rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, MulOpposite.op_mul]
    middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (r : R) (n : N) (s : R) => by
      change ((1 : R) ⊗ₜ[k] MulOpposite.op s) • (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • n =
        (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • ((1 : R) ⊗ₜ[k] MulOpposite.op s) • n
      rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, mul_one, mul_one] }

variable (k R) in
/-- The comparison functor from `R ⊗[k] Rᵐᵒᵖ`-modules back to `R`-bimodules (`ofModuleCatObj`);
an `R ⊗[k] Rᵐᵒᵖ`-linear map is a bimodule map.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
noncomputable def ofModuleCat : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) ⥤ BimodCat k R where
  obj := ofModuleCatObj
  map {N N'} g := Bimod.Hom.mk
    (ModuleCat.ofHom (X := (ofModuleCatObj N).X) (Y := (ofModuleCatObj N').X)
      { toFun := g.hom
        map_add' := map_add g.hom
        map_smul' := fun c n =>
          map_smul g.hom (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c) (show N from n) })
    (ModuleCat.MonoidalCategory.tensor_ext fun (r : R) (n : N) =>
      map_smul g.hom (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) n)
    (ModuleCat.MonoidalCategory.tensor_ext fun (n : N) (r : R) =>
      map_smul g.hom ((1 : R) ⊗ₜ[k] MulOpposite.op r) n)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The tensor product of `R`-bimodules is Mathlib's `Bimod.tensorBimod`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
@[simp] lemma tensorObj_eq (B B' : BimodCat k R) : B ⊗ B' = Bimod.tensorBimod B B' := rfl

/-- The unit of the tensor product of `R`-bimodules is the regular bimodule `R`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered, p. 16.
Catalogue: rt-def-monoidal-structure-r-bimodules. -/
@[simp] lemma tensorUnit_eq : 𝟙_ (BimodCat k R) = Bimod.regular _ := rfl

end BimodCat

namespace CategoryTheory

variable {ι : Type u}

/-- A progressive planar string diagram in the strip from the word `a` of labels (points on the
bottom edge, left to right) to the word `b` (top edge), read bottom to top: either the identity
(`a` parallel vertical lines; the empty diagram when `a = []`), or a box `f : Box s t` with the
strands `l` to its left and `r` to its right, followed by a diagram from `l ++ t ++ r`.
The labels form `ι : Type u`, the boxes from `s` to `t` form `Box s t : Type v`, and the
diagrams lie in `Type (max u v)`.
Not claimed: diagrams are syntax, not classes up to planar isotopy (two boxes on disjoint
strands, taken in either order, give two different diagrams with the same `eval`); each layer
holds exactly one box; strands do not turn back, so a cup or a cap is a box of the signature.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
inductive StringDiagram (Box : List ι → List ι → Type v) : List ι → List ι → Type (max u v)
  | id (a : List ι) : StringDiagram Box a a
  | layer (l : List ι) {s t : List ι} (f : Box s t) (r : List ι) {c : List ι}
      (rest : StringDiagram Box (l ++ t ++ r) c) : StringDiagram Box (l ++ s ++ r) c

namespace StringDiagram

variable {Box : List ι → List ι → Type v}

/-- Vertical gluing: `d` below, `e` on top (the top edge of `d` is the bottom edge of `e`).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
def comp : {a b c : List ι} → StringDiagram Box a b → StringDiagram Box b c →
    StringDiagram Box a c
  | _, _, _, .id _, e => e
  | _, _, _, .layer l f r rest .., e => .layer l f r (rest.comp e)

/-- Horizontal juxtaposition with one strand `x` on the left: `x` is added to the left of
every layer (cast-free, since `(x :: l) ++ s ++ r` is `x :: (l ++ s ++ r)` by definition).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
def consLeft (x : ι) : {a b : List ι} → StringDiagram Box a b →
    StringDiagram Box (x :: a) (x :: b)
  | _, _, .id a => .id (x :: a)
  | _, _, .layer l f r rest .. => .layer (x :: l) f r (consLeft x rest)

/-- Horizontal juxtaposition with the identity diagram of the word `m` on the left, `m ◁ d`:
the strands `m` are added to the left of every layer one at a time (`consLeft`), with no cast.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
def whiskerLeft : (m : List ι) → {a b : List ι} → StringDiagram Box a b →
    StringDiagram Box (m ++ a) (m ++ b)
  | [], _, _, d => d
  | x :: m, _, _, d => consLeft x (whiskerLeft m d)

/-- Transport of a diagram along equalities of its boundary words (used for
`List.append_assoc` in `whiskerRight`).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
def cast {a b a' b' : List ι} (ha : a = a') (hb : b = b') (d : StringDiagram Box a b) :
    StringDiagram Box a' b' :=
  ha ▸ hb ▸ d

/-- Horizontal juxtaposition with the identity diagram of the word `m` on the right, `d ▷ m`:
`m` is added to the right of every layer, `(l ++ s ++ r) ++ m = l ++ s ++ (r ++ m)` being
transported by `cast`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
def whiskerRight : {a b : List ι} → StringDiagram Box a b → (m : List ι) →
    StringDiagram Box (a ++ m) (b ++ m)
  | _, _, .id a, m => .id (a ++ m)
  | _, _, .layer l f r rest .., m =>
    (StringDiagram.layer l f (r ++ m)
      ((whiskerRight rest m).cast (List.append_assoc _ r m) rfl)).cast
      (List.append_assoc _ r m).symm rfl

/-- Horizontal juxtaposition of two diagrams, `D ⊗ E`: `D` beside the strands `c`, then the
strands `b` beside `E`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
def tensor {a b c d : List ι} (D : StringDiagram Box a b) (E : StringDiagram Box c d) :
    StringDiagram Box (a ++ c) (b ++ d) :=
  (whiskerRight D c).comp (whiskerLeft b E)

variable {C : Type w} [Category C] [MonoidalCategory C] (obj : ι → C)

/-- The object denoted by a word of labelled points, left to right:
`obj x₁ ⊗ (obj x₂ ⊗ ⋯ ⊗ (obj xₙ ⊗ 𝟙_ C))`; the unmarked line `[]` is read as the unit and a
single point `x` as `obj x ⊗ 𝟙_ C`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
def tensorWord : List ι → C
  | [] => 𝟙_ C
  | x :: a => obj x ⊗ tensorWord a

/-- Horizontal juxtaposition of words denotes the tensor product: `⟦a ++ b⟧ ≅ ⟦a⟧ ⊗ ⟦b⟧`,
built from unitors and associators.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
def tensorWordAppend : (a b : List ι) →
    tensorWord obj (a ++ b) ≅ tensorWord obj a ⊗ tensorWord obj b
  | [], b => (λ_ (tensorWord obj b)).symm
  | x :: a, b => whiskerLeftIso (obj x) (tensorWordAppend a b) ≪≫ (α_ _ _ _).symm

/-- The morphism denoted by one layer, writing `⟦a⟧` for `tensorWord obj a`: `g` tensored with
the identities of the strands `l` on its left and `r` on its right, `(⟦l⟧ ◁ g) ▷ ⟦r⟧`,
composed before and after with the isomorphisms `tensorWordAppend` between `⟦l ++ s ++ r⟧`
and `(⟦l⟧ ⊗ ⟦s⟧) ⊗ ⟦r⟧` and between `(⟦l⟧ ⊗ ⟦t⟧) ⊗ ⟦r⟧` and `⟦l ++ t ++ r⟧`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
def layerHom (l : List ι) {s t : List ι} (g : tensorWord obj s ⟶ tensorWord obj t)
    (r : List ι) : tensorWord obj (l ++ s ++ r) ⟶ tensorWord obj (l ++ t ++ r) :=
  (tensorWordAppend obj (l ++ s) r).hom ≫ (tensorWordAppend obj l s).hom ▷ _ ≫
    (tensorWord obj l ◁ g) ▷ _ ≫ (tensorWordAppend obj l t).inv ▷ _ ≫
    (tensorWordAppend obj (l ++ t) r).inv

/-- The morphism denoted by a string diagram, once each label `x` is interpreted as an object
`obj x` and each box `f : Box s t` as a morphism `box f : ⟦s⟧ ⟶ ⟦t⟧`: the layers, bottom to
top, composed; the identity diagram denotes the identity (of `𝟙_ C` for the empty diagram), a
closed diagram an endomorphism of `𝟙_ C`. Here `C : Type w` is any monoidal category, with
its morphisms in any universe.
Not claimed: that isotopic diagrams have the same value (an assertion made in the source) is a
statement about `eval` and not part of its definition; and a morphism of `C` need not be the
value of a diagram.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.4, prose, p. 13.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered, p. 31.
Catalogue: rt-def-string-diagram-calculus-monoidal-category. -/
def eval (box : ∀ {s t : List ι}, Box s t → (tensorWord obj s ⟶ tensorWord obj t)) :
    {a b : List ι} → StringDiagram Box a b → (tensorWord obj a ⟶ tensorWord obj b)
  | _, _, .id _ => 𝟙 _
  | _, _, .layer l f r rest .. => layerHom obj l (box f) r ≫ eval box rest

end StringDiagram

end CategoryTheory
