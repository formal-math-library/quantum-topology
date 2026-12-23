import Canon.AlgebraicGeometry.DModule.ClosedImmersion
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.PrTensor.RelativeProduct
import Canon.Published3.ModuleCategory.ObjectModuleFunctor
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.Derived
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

universe w v u u' u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (e : L)

/-- `Σ ⊆ 𝔤*`: the image of the Kostant slice `e + z(f)` (`z(f)` the centraliser of `f`) under the
isomorphism `𝔤 ≅ 𝔤*` of the nondegenerate form `B`.
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 4, prose.
Catalogue: rt-con-varieties. -/
def kostantSigma (f : L) : Set (Module.Dual K L) := B.toDual hB '' {x | ⁅f, x - e⁆ = 0}

/-- `Υ ⊆ 𝔤*`: the image of `e + 𝔟⁻` under the isomorphism `𝔤 ≅ 𝔤*` of `B`.
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 4, prose.
Catalogue: rt-con-varieties. -/
def kostantUpsilon (bm : LieSubalgebra K L) : Set (Module.Dual K L) :=
  B.toDual hB '' {x | x - e ∈ bm}

end LieAlgebra

namespace ComplementaryLemmas.StrongSystem

open TensorCat TensorCat.RestrictAlong Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LeftLinear

variable {H' : Type u₁} [Category.{v₁} H'] [MonoidalCategory H'] {H : Type u₂} [Category.{v₂} H]
  [MonoidalCategory H] (π : H' ⥤ H) [π.Monoidal]
  {C : Type u₃} [Category.{v₃} C] [MonoidalLeftAction H C]
  {D : Type u₄} [Category.{v₄} D]

section

attribute [local instance] RestrictAlong.action

/-- A functor that is linear over `H` is linear over `H'`, which acts through `π`.
See more: raskin-w-algebras-whittaker, Definition A.31.1.
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
def restrict [MonoidalLeftAction H D] :
    ModuleFunctor H C D ⥤ ModuleFunctor H' (RestrictAlong π C) (RestrictAlong π D) where
  obj F :=
    { toFunctor := F.toFunctor
      leftLinear :=
        let G : RestrictAlong π C ⥤ RestrictAlong π D := F.toFunctor
        letI : G.LeftLinear H := F.leftLinear
        { μₗ c m := μₗ G (π.obj c) m
          δₗ c m := δₗ G (π.obj c) m
          μₗ_naturality_left f m := μₗ_naturality_left G (π.map f) m
          μₗ_naturality_right c _ _ f := μₗ_naturality_right G (π.obj c) f
          μₗ_associativity c d m := by
            dsimp only [actionAssocIso_hom_eq, actionObj_eq, actionHomRight_eq]
            rw [G.map_comp, ← μₗ_naturality_left_assoc, μₗ_associativity, Category.assoc]
          μₗ_unitality m := by
            dsimp only [actionUnitIso_hom_eq, actionObj_eq]
            rw [G.map_comp, ← μₗ_naturality_left_assoc, ← μₗ_unitality]
          δₗ_naturality_left f m := δₗ_naturality_left G (π.map f) m
          δₗ_naturality_right c _ _ f := δₗ_naturality_right G (π.obj c) f
          δₗ_associativity c d m := by
            dsimp only [actionAssocIso_hom_eq, actionObj_eq, actionHomRight_eq]
            rw [G.map_comp, Category.assoc, ← δₗ_naturality_left_assoc, δₗ_associativity]
          δₗ_unitality_inv m := by
            dsimp only [actionUnitIso_inv_eq, actionObj_eq]
            rw [G.map_comp, Category.assoc, δₗ_naturality_left, ← δₗ_unitality_inv_assoc]
          μₗ_comp_δₗ c m := μₗ_comp_δₗ G (π.obj c) m
          δₗ_comp_μₗ c m := δₗ_comp_μₗ G (π.obj c) m } }
  map α := ⟨α.natTrans, fun c m => α.comm (π.obj c) m⟩

end

/-- Linear functors followed by a linear functor.
See more: raskin-w-algebras-whittaker, Definition A.31.1.
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
def postcomp {M N P : Type*} [Category M] [Category N] [Category P] [MonoidalLeftAction H' M]
    [MonoidalLeftAction H' N] [MonoidalLeftAction H' P] (F : ModuleFunctor H' N P) :
    ModuleFunctor H' M N ⥤ ModuleFunctor H' M P where
  obj G := ⟨G.toFunctor ⋙ F.toFunctor⟩
  map {G G'} α :=
    { natTrans := Functor.whiskerRight α.natTrans F.toFunctor
      comm c m := by
        show F.toFunctor.map _ ≫ F.toFunctor.map _ ≫ δₗ F.toFunctor c _ =
          (F.toFunctor.map _ ≫ δₗ F.toFunctor c _) ≫ c ⊴ₗ F.toFunctor.map _
        rw [← F.toFunctor.map_comp_assoc, α.comm, Category.assoc, ← δₗ_naturality_right,
          F.toFunctor.map_comp_assoc] }

/-- Let `H'` act on an `H`-module `C` through `π : H' → H` and let `F : C → D` be
`H'`-linear. An object `X` of `C` gives the functor `h ↦ F (h ⊙ X)` from `H` to `D`, which is
`H'`-linear. If `H'` and `H` belong to groups `G' → G` with kernel `N`, the `H'`-linear functors from
`H` to `D` are the `N`-invariants of `D`.
See more: raskin-w-algebras-whittaker, Definition A.31.1.
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
def toInvariants [MonoidalLeftAction H' D] (F : ModuleFunctor H' (RestrictAlong π C) D) :
    C ⥤ ModuleFunctor H' (RestrictAlong π H) D :=
  Published3.objectModuleFunctor H C ⋙ restrict π ⋙ postcomp F

end ComplementaryLemmas.StrongSystem

namespace CategoryTheory.MonoidalCategory

section Bifiltration

variable (k : Type u) [Field k] (Q : Type (u + 1)) [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalCategory Q] (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalCategory M] [MonoidalRightAction Q M] (C : Type (u + 1)) [Category.{u} C]
  [Preadditive C] [Linear k C]

/-- A bifiltration of `C`: a module category `BiFil C` over `Q = QCoh(A¹/𝔾ₘ × A¹/𝔾ₘ)` with a linear
equivalence from `M ⊗_Q BiFil C` to `C`, for `M = QCoh((A¹∖0)/𝔾ₘ × (A¹∖0)/𝔾ₘ) = Vect`.  The PBW and
KK filtrations are `M' ⊗_Q BiFil C` for the two partial restrictions `M'`.

The source has DG categories.  Here locally presentable `k`-linear categories stand for them, with
their relative tensor product, in which every object is a colimit of objects `m ⊠ G`.
See more: raskin-w-algebras-whittaker, Definition A.22.1.
Catalogue: rt-def-bifiltration. -/
structure Bifiltration where
  BiFil : Type (u + 1)
  [cat : Category.{u} BiFil]
  [preadditive : Preadditive BiFil]
  [linear : Linear k BiFil]
  [action : MonoidalLeftAction Q BiFil]
  isCocontinuousBilinear : PrTensor.IsCocontinuousBilinear k (curriedAction Q BiFil)
  tensor : PrTensor.RelativeDeligneKellyProduct k Q M BiFil
  equiv : tensor.carrier ≌ C
  linear_equiv : equiv.functor.Linear k

variable {k Q M C}

instance Bifiltration.instCategory (b : Bifiltration k Q M C) : Category.{u} b.BiFil := b.cat

instance Bifiltration.instPreadditive (b : Bifiltration k Q M C) : Preadditive b.BiFil :=
  b.preadditive

instance Bifiltration.instLinear (b : Bifiltration k Q M C) : Linear k b.BiFil := b.linear

instance Bifiltration.instAction (b : Bifiltration k Q M C) : MonoidalLeftAction Q b.BiFil :=
  b.action

/-- Restriction to the generic point: `BiFil C → BiFil C ⊗_Q Vect ≃ C`, `G ↦ k ⊠ G`.
See more: raskin-w-algebras-whittaker, Definition A.22.1.
Catalogue: rt-def-bifiltration. -/
def Bifiltration.generic (b : Bifiltration k Q M C) : b.BiFil ⥤ C :=
  b.tensor.functor.functor.obj (𝟙_ M) ⋙ b.equiv.functor

/-- A bifiltration on `F ∈ C`: an object of `BiFil C` restricting to `F`, with the identification
of its restriction with `F` (an object of the fibre of restriction over `F`).
See more: raskin-w-algebras-whittaker, Definition A.22.1.
Catalogue: rt-def-bifiltration. -/
def Bifiltration.OnObject (b : Bifiltration k Q M C) (F : C) : Type _ :=
  Σ G : b.BiFil, b.generic.obj G ≅ F

end Bifiltration

variable (Q : Type u₁) [Category.{v₁} Q] [MonoidalCategory Q]
  (H : Type u₂) [Category.{v₂} H] [MonoidalCategory H]

/-- A (strong) action of `K` on `Fil C`: for `H = IndCoh(Fil K_dR)`, an algebra in
`Q = QCoh(A¹_ℏ/𝔾ₘ)`-mod via `ι`, an `H`-module structure on the `Q`-module `Fil C` restricting
along `ι` to its `Q`-action: `q ⊙ X ≅ ι(q) ⊙ X` naturally in `q` and `X`, carrying the unitor and
associator of the `Q`-action to those of the `H`-action through `ε` and `μ` of `ι`.
See more: raskin-w-algebras-whittaker, Definition A.17.1.
Catalogue: rt-def-strong-action-group-category. -/
structure StrongFilteredAction (FilC : Type u₃) [Category.{v₃} FilC] [MonoidalLeftAction Q FilC]
    (ι : Q ⥤ H) [ι.Monoidal] where
  [action : MonoidalLeftAction H FilC]
  restrict : curriedAction Q FilC ≅ ι ⋙ curriedAction H FilC
  restrict_unit (X : FilC) :
    ((restrict.hom.app (𝟙_ Q)).app X : 𝟙_ Q ⊙ₗ X ⟶ ι.obj (𝟙_ Q) ⊙ₗ X) =
      (λₗ[Q] X).hom ≫ (λₗ[H] X).inv ≫ Functor.LaxMonoidal.ε ι ⊵ₗ X
  restrict_assoc (q q' : Q) (X : FilC) :
    ((restrict.hom.app (q ⊗ q')).app X : (q ⊗ q') ⊙ₗ X ⟶ ι.obj (q ⊗ q') ⊙ₗ X) =
      (αₗ q q' X).hom ≫ q ⊴ₗ (restrict.hom.app q').app X ≫
        (restrict.hom.app q).app (ι.obj q' ⊙ₗ X) ≫ (αₗ (ι.obj q) (ι.obj q') X).inv ≫
          Functor.LaxMonoidal.μ ι q q' ⊵ₗ X

open ComplementaryLemmas.StrongSystem TensorCat in
/-- A (strong) action of `K = lim K/Kᵢ` on a filtered category: strong actions of the quotients
`K/Kᵢ` on `Fil C_{Kᵢ}` (`H i = IndCoh(Fil(K/Kᵢ)_dR)`), with `oblv : Fil C_{Kᵢ} → Fil C_{Kᵢ₊₁}` an
`H (i+1)`-module functor for `H (i+1)` acting on `Fil C_{Kᵢ}` through `π i : H (i+1) → H i`. Each
step is the invariants of the next one under `Kᵢ/Kᵢ₊₁`: these are the `H (i+1)`-linear functors
from `H i` to `Fil C_{Kᵢ₊₁}`, and `X ↦ (h ↦ oblv(h ⊙ X))` is an equivalence from `Fil C_{Kᵢ}` to
them. The transitions `π i` are maps of algebras in `Q`-mod: `πι i : π i ∘ ι (i+1) ≅ ι i`.

The categories are ordinary ones, with module functors in the ordinary sense, in place of the
source's DG categories, and functors are not asked to preserve colimits.
See more: raskin-w-algebras-whittaker, Definition A.31.1.
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
structure StrongFilteredSystem (H : ℕ → Type u₂) [∀ i, Category.{v₂} (H i)]
    [∀ i, MonoidalCategory (H i)] (ι : ∀ i, Q ⥤ H i) [∀ i, (ι i).Monoidal]
    (π : ∀ i, H (i + 1) ⥤ H i) [∀ i, (π i).Monoidal] (πι : ∀ i, ι (i + 1) ⋙ π i ≅ ι i) where
  fil : ℕ → Type u₃
  [cat : ∀ i, Category.{u₃} (fil i)]
  [qAction : ∀ i, MonoidalLeftAction Q (fil i)]
  strong (i : ℕ) : StrongFilteredAction Q (H i) (fil i) (ι i)
  oblv (i : ℕ) :
    letI := (strong i).action
    letI := (strong (i + 1)).action
    ModuleFunctor (H (i + 1)) (RestrictAlong (π i) (fil i)) (fil (i + 1))
  isEquivalence_toInvariants (i : ℕ) :
    letI := (strong i).action
    letI := (strong (i + 1)).action
    (toInvariants (π i) (oblv i)).IsEquivalence

attribute [instance] StrongFilteredSystem.cat StrongFilteredSystem.qAction

end CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.AffineGroupScheme.WeakAction

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {F : CommAlgCat.{u} k ⥤ Cat.{v, w}} (a : WeakAction k A F)

/-- `Hom_C(X₁, X₂) ∈ Rep(H)` for `X₁, X₂ ∈ C^{w,H}`: the representing object of
`V ↦ Hom_{C^{w,H}}(V ∗ X₁, X₂)`, `act` the action of `R = Rep(H)` on `C^{w,H}`.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.2, unnumbered (paragraph defining
Hom_C(X1,X2) before Lemma 20.2.1).
Catalogue: rt-def-internal-hom-functor-rep-weakly-equivariant-objects. -/
def internalHom {R : Type u'} [Category.{v} R]
    (act : R ⥤ a.WeaklyEquivariant ⥤ a.WeaklyEquivariant) (X₁ X₂ : a.WeaklyEquivariant)
    [(act.actionIHomFunctor X₁ X₂).IsRepresentable] : R :=
  act.actionIHom X₁ X₂

end AlgebraicGeometry.AffineGroupScheme.WeakAction

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] {IA : Type u₂} [Category.{v₂} IA]

/-- `A_deeq`: objects those of `A`, `Hom_deeq(X, Y) = Hom_{Ind(A)}(X, O_H ∗ Y)`, composed through
the algebra `O_H`; `ι : A → Ind(A)` and `T = O_H ∗ -`, a monad on `Ind(A)`.
See more: bezrukavnikov-two-realizations-affine-hecke, §2.2.1, item (3).
Catalogue: rt-def-deequivariantization. -/
abbrev Deequivariantization (ι : A ⥤ IA) (T : Monad IA) : Type u₁ :=
  InducedCategory (Kleisli T) fun X : A => Kleisli.mk T (ι.obj X)

/-- `U(T) = For ∘ Ind`, the monad of `Ind ⊣ For : QC^!(Y) ⇄ T-mod(QC^!(Y))`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 18.1.4.
Catalogue: rt-def-universal-enveloping-algebra. -/
def LieAlgebroid.envelopingMonad {QC : Type u₁} [Category.{v₁} QC] {TMod : Type u₂}
    [Category.{v₂} TMod] {ind : QC ⥤ TMod} {oblv : TMod ⥤ QC} (adj : ind ⊣ oblv) : Monad QC :=
  adj.toMonad

end CategoryTheory

namespace ComplementaryLemmas.KoszulDuality

open ChainDGCategory DerivedGeometry

variable {k : Type w} [CommRing k] {G : Type u₁} [Category.{v₁} G] [Preadditive G] [Linear k G]
  [ChainDGCategory k G]

/-- The differential of the morphisms from `X` to `Y`, multiplied by `(-1)ⁿ` in
degree `n`.
See more: arinkin-gaitsgory-singular-support, §5.1.5, equation (5.3).
Catalogue: rt-con-koszul-duality. -/
def signedD (X Y : G) : (X ⟶ Y) →ₗ[k] (X ⟶ Y) :=
  d X Y ∘ₗ gradedScale (fun n => ((n.negOnePow : ℤ) : k)) X Y

theorem signedD_of_mem {X Y : G} {n : ℤ} {f : X ⟶ Y} (hf : f ∈ homDeg X Y n) :
    signedD X Y f = (n.negOnePow : ℤ) • d X Y f := by
  lift f to homDeg X Y n using hf
  simp only [signedD, gradedScale, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of k,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply,
    Int.cast_smul_eq_zsmul, map_zsmul]

theorem signedD_mem {X Y : G} {n : ℤ} {f : X ⟶ Y} (hf : f ∈ homDeg X Y n) :
    signedD X Y f ∈ homDeg X Y (n - 1) := by
  rw [signedD_of_mem hf]
  exact zsmul_mem (d_mem hf) _

theorem signedD_signedD {X Y : G} (f : X ⟶ Y) : signedD X Y (signedD X Y f) = 0 := by
  induction f using DirectSum.Decomposition.inductionOn (homDeg X Y) with
  | zero => rw [map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | homogeneous f =>
    rw [signedD_of_mem f.2, map_zsmul, signedD_of_mem (d_mem f.2), d_d, smul_zero, smul_zero]

/-- The Leibniz rule, with the sign on the second term given by the degree of the first
morphism. -/
theorem signedD_comp {X Y Z : G} {m : ℤ} {f : X ⟶ Y} (hf : f ∈ homDeg X Y m) (g : Y ⟶ Z) :
    signedD X Z (f ≫ g) = signedD X Y f ≫ g + (m.negOnePow : ℤ) • (f ≫ signedD Y Z g) := by
  induction g using DirectSum.Decomposition.inductionOn (homDeg Y Z) with
  | zero => simp only [Limits.comp_zero, map_zero, smul_zero, add_zero]
  | add g h hg hh =>
    rw [Preadditive.comp_add, map_add, hg, hh, Preadditive.comp_add, map_add, Preadditive.comp_add,
      smul_add]
    abel
  | @homogeneous n g =>
    have hn : (n.negOnePow : ℤ) * n.negOnePow = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [signedD_of_mem (comp_mem hf g.2), signedD_of_mem hf, signedD_of_mem g.2, d_comp f g.2,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Int.negOnePow_add, Units.val_mul, smul_add,
      Units.smul_def, smul_smul, mul_assoc, hn, mul_one, mul_smul, add_comm]

theorem signedD_comp_of_closed {X Y Z : G} (f : X ⟶ Y) {g : Y ⟶ Z} (hg : closedDegZero G g) :
    signedD X Z (f ≫ g) = signedD X Y f ≫ g := by
  induction f using DirectSum.Decomposition.inductionOn (homDeg X Y) with
  | zero => simp only [Limits.zero_comp, map_zero]
  | add f h hf hh => rw [Preadditive.add_comp, map_add, hf, hh, map_add, Preadditive.add_comp]
  | homogeneous f =>
    rw [signedD_comp f.2, signedD_of_mem hg.1, hg.2, smul_zero, Limits.comp_zero, smul_zero,
      add_zero]

/-- The differential graded algebra `End(P)ᵒᵖ`: the endomorphisms of `P` of all degrees
with the product `a · b = a ≫ b`. The differential is `(-1)ⁿ d` in degree `n`; with this choice
the product needs no Koszul sign.
See more: arinkin-gaitsgory-singular-support, §5.1.5, equation (5.3).
Catalogue: rt-con-koszul-duality. -/
def endOp (P : G) : DGAlgCat.{v₁} k where
  carrier := (End P)ᵐᵒᵖ
  deg n := (homDeg P P n).map (MulOpposite.opLinearEquiv k (M := End P)).toLinearMap
  gradedAlgebra :=
    { one_mem := ⟨_, id_mem P, rfl⟩
      mul_mem := by
        rintro m n _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨_, comp_mem hf hg, rfl⟩
      toDecomposition := DirectSum.IsInternal.chooseDecomposition _
        (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
          ((DirectSum.Decomposition.isInternal (homDeg P P)).submodule_iSupIndep.map_orderIso
            (Submodule.orderIsoMapComap (MulOpposite.opLinearEquiv k (M := End P))))
          (by
            rw [← Submodule.map_iSup,
              (DirectSum.Decomposition.isInternal (homDeg P P)).submodule_iSup_eq_top,
              Submodule.map_top, LinearEquiv.range])) }
  d := (MulOpposite.opLinearEquiv k (M := End P)).toLinearMap ∘ₗ signedD P P ∘ₗ
    (MulOpposite.opLinearEquiv k (M := End P)).symm.toLinearMap
  d_mem := by
    rintro n _ ⟨f, hf, rfl⟩
    exact ⟨_, signedD_mem hf, rfl⟩
  d_d x := congrArg MulOpposite.op (signedD_signedD x.unop)
  d_mul := by
    rintro m _ y ⟨f, hf, rfl⟩
    exact congrArg MulOpposite.op (signedD_comp hf y.unop)

/-- The morphisms from `P` to `Y`, of all degrees, as a differential graded module over
`End(P)ᵒᵖ`, which acts by composition; the differential is `(-1)ⁿ d` in degree `n`.
See more: arinkin-gaitsgory-singular-support, §5.1.5, equation (5.3).
Catalogue: rt-con-koszul-duality. -/
def homModule (P Y : G) : DGModule (endOp (k := k) P) where
  carrier := P ⟶ Y
  module := inferInstanceAs (Module (End P)ᵐᵒᵖ (P ⟶ Y))
  deg n := (homDeg P Y n).toAddSubgroup
  isInternal := DirectSum.Decomposition.isInternal (homDeg P Y)
  smul_mem := by
    rintro m n _ y ⟨f, hf, rfl⟩ hy
    exact comp_mem hf hy
  d := (signedD P Y).toAddMonoidHom
  d_mem h := signedD_mem h
  d_d := signedD_signedD
  d_smul := by
    rintro m _ y ⟨f, hf, rfl⟩
    exact signedD_comp hf y

end ComplementaryLemmas.KoszulDuality

namespace CategoryTheory

open ChainDGCategory DerivedGeometry ComplementaryLemmas.KoszulDuality

/-- The Koszul duality functor `KD = Hom(P, -)` of an object `P` of a differential graded category
`G` over `k`. It sends `Y` to the complex of the morphisms `P ⟶ Y` of all degrees, as a
differential graded module over `End(P)ᵒᵖ`, and a closed morphism of degree zero to the
composition with it.

In the source `G` consists of the ind-coherent sheaves on `X ×_V X`, for a smooth map `V → X` with
a section, and `P` is the direct image of `ω_X` under the diagonal (of `k` if `X` is a point);
then `HC(X/V) = End(P)`, and `P` being a compact generator the functor becomes an equivalence once
the quasi-isomorphisms are inverted. That is a property of this `P`: here `G` and `P` are
arbitrary. The functions on `X` are the ring `k`, so `X` is affine; over a stack the morphisms form
a quasi-coherent complex on `X`. The convolution product on both sides is left out.
See more: arinkin-gaitsgory-singular-support, §9.1.2.
See more: arinkin-gaitsgory-singular-support, §5.1.5, equation (5.3).
Catalogue: rt-con-koszul-duality. -/
def koszulDuality {k : Type w} [CommRing k] {G : Type u₁} [Category.{v₁} G] [Preadditive G]
    [Linear k G] [ChainDGCategory k G] (P : G) :
    ZeroCycleCategory G ⥤ DGModule (endOp (k := k) P) where
  obj Y := homModule P Y.obj
  map f :=
    { toLinearMap := ((preadditiveCoyonedaObj P).map f.hom).hom
      map_mem := fun h => by
        have := comp_mem h f.2.1
        rwa [add_zero] at this
      map_d := fun x => (signedD_comp_of_closed x f.2).symm }
  map_id _ := DGModule.hom_ext fun x => Category.comp_id x
  map_comp f g := DGModule.hom_ext fun x => (Category.assoc x f.hom g.hom).symm

end CategoryTheory

namespace ModuleCat

open TensorProduct

variable {R : Type u} {S : Type u} [CommRing R] [Ring S] (f : R →+* S)

/-- `S` as an `(S, R)`-bimodule, `S` acting by left and `R` by right multiplication
through `f` (`r · s = s f(r)`; `R` commutative).
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
def RightVia (_f : R →+* S) : Type u := S

/-- The additive group of `RightVia f` is that of `S`.
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
instance : AddCommGroup (RightVia f) := inferInstanceAs (AddCommGroup S)

/-- `S` acts on `RightVia f` by left multiplication.
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
instance : Module S (RightVia f) := inferInstanceAs (Module S S)

/-- `R` acts on `RightVia f` by right multiplication through `f`, `r · s = s f(r)`.
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
instance : Module R (RightVia f) :=
  (Module.compHom S (f.toOpposite fun x y => by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]) : Module R S)

/-- The left `S`- and right `R`-actions on `RightVia f` commute (a bimodule).
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
instance : SMulCommClass R S (RightVia f) where
  smul_comm r s x := by
    change ((show S from s) * (show S from x)) * f r = (show S from s) * ((show S from x) * f r)
    exact mul_assoc _ _ _

/-- Extension of scalars `M ↦ S ⊗_R M` along `f : R → S`, `S` not necessarily
commutative (Mathlib's `extendScalars` needs both rings commutative).
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
def extendScalarsVia : ModuleCat.{u} R ⥤ ModuleCat.{u} S where
  obj M := ModuleCat.of S (RightVia f ⊗[R] M)
  map {M N} g := ModuleCat.ofHom
    { toFun := LinearMap.lTensor (RightVia f) g.hom
      map_add' := map_add _
      map_smul' := fun s x => by
        induction x using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | tmul a m => simp only [smul_tmul', LinearMap.lTensor_tmul, RingHom.id_apply]
        | add x y hx hy => simp only [smul_add, map_add, hx, hy, RingHom.id_apply] }
  map_id M := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a m => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  map_comp g h := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a m => rfl
    | add x y hx hy => simp only [map_add, hx, hy]

/-- `s ⊗ m ↦ s · ψ(m)`, balanced over `R`.
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
def extendScalarsViaLift {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (ψ : M ⟶ (restrictScalars f).obj N) : RightVia f ⊗[R] M →+ N :=
  TensorProduct.liftAddHom
    ((smulAddHom S N : RightVia f →+ N →+ N).compl₂ (ψ.hom.toAddMonoidHom : M →+ N))
    fun r s m => by
      change ((show S from s) * f r) • (show N from ψ.hom m) =
        (show S from s) • (show N from ψ.hom (r • m))
      rw [map_smul, mul_smul]
      rfl

/-- `Hom_S(S ⊗_R M, N) ≃ Hom_R(M, N)`, `φ ↦ φ(1 ⊗ -)`.
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
def extendRestrictScalarsViaHomEquiv (M : ModuleCat.{u} R) (N : ModuleCat.{u} S) :
    ((extendScalarsVia f).obj M ⟶ N) ≃ (M ⟶ (restrictScalars f).obj N) where
  toFun φ := ModuleCat.ofHom (Y := (restrictScalars f).obj N)
    { toFun m := φ.hom ((show RightVia f from (1 : S)) ⊗ₜ[R] m)
      map_add' m m' := by rw [tmul_add]; exact φ.hom.map_add _ _
      map_smul' r m := by
        change φ.hom ((show RightVia f from (1 : S)) ⊗ₜ[R] (r • m)) =
          f r • φ.hom ((show RightVia f from (1 : S)) ⊗ₜ[R] m)
        rw [← smul_tmul]
        refine (congrArg φ.hom ?_).trans (φ.hom.map_smul (f r) _)
        refine Eq.trans ?_ (smul_tmul' (f r) _ m).symm
        congr 1
        change (1 : S) * f r = f r * 1
        rw [one_mul, mul_one] }
  invFun ψ := ModuleCat.ofHom
    { toFun := extendScalarsViaLift f ψ
      map_add' := map_add _
      map_smul' s x := by
        rw [RingHom.id_apply]
        induction x using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | tmul a m =>
          rw [smul_tmul']
          exact mul_smul (show S from s) (show S from a) _
        | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }
  left_inv φ := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a m =>
      change (show S from a) • φ.hom ((show RightVia f from (1 : S)) ⊗ₜ[R] m) = φ.hom (a ⊗ₜ[R] m)
      refine (φ.hom.map_smul (show S from a) _).symm.trans (congrArg φ.hom ?_)
      refine (smul_tmul' (show S from a) _ m).trans ?_
      congr 1
      exact mul_one (show S from a)
    | add x y hx hy => simp only [map_add, hx, hy]
  right_inv ψ := by
    ext m
    exact one_smul _ _

/-- Extension of scalars along `f` is left adjoint to restriction of scalars.
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
def extendRestrictScalarsViaAdj : extendScalarsVia f ⊣ restrictScalars f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := extendRestrictScalarsViaHomEquiv f
      homEquiv_naturality_left_symm g ψ := by
        ext x
        induction x using TensorProduct.induction_on with
        | zero => exact (map_zero _).trans (map_zero _).symm
        | tmul a m => rfl
        | add x y hx hy =>
          exact (LinearMap.map_add _ x y).trans
            ((congrArg₂ (· + ·) hx hy).trans (LinearMap.map_add _ x y).symm)
      homEquiv_naturality_right φ h := by
        ext m
        rfl }

end ModuleCat

namespace Algebra

/-- `D(f)` for `f : Spec A → Spec B`: Grothendieck's `B`-linear differential operators on `A`.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (18.3).
Catalogue: rt-def-relative-differential-operators-d. -/
abbrev relativeDiffOp (B A : Type*) [CommRing B] [CommRing A] [Algebra B A] :
    Subalgebra B (Module.End B A) :=
  diffOp B A

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- `O_Z → D_Zᵐᵒᵖ`, `a ↦` the order-`0` operator of `a`, through which a right `D_Z`-module is an
`O_Z`-module.
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
def rightDModuleUnit : A →+* (diffOp k A)ᵐᵒᵖ :=
  RingHom.toOpposite (orderZeroMulDiffOp k A).toRingHom fun x y => by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- `¹oblv^D_Z : D(Z) → QCoh(Z)` for affine `Z = Spec A`, right `D`-modules.
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
abbrev RightDModuleCat.oblv : RightDModuleCat.{w} k A ⥤ ModuleCat.{w} A :=
  ModuleCat.restrictScalars (rightDModuleUnit k A)

/-- `¹ind^D_Z : QCoh(Z) → D(Z)` for affine `Z = Spec A`: `M ↦ M ⊗_A D_Z`, `D_Z` a left `A`-module
through the order-`0` operators and a right `D_Z`-module by right multiplication; it is left
adjoint to `¹oblv^D_Z` (`ModuleCat.extendRestrictScalarsViaAdj`).
See more: gaitsgory-contractibility-rational-maps, §4.2.2, unnumbered.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
def RightDModuleCat.ind : ModuleCat.{u} A ⥤ RightDModuleCat.{u} k A :=
  ModuleCat.extendScalarsVia (rightDModuleUnit k A)

end Algebra

namespace MvPolynomial

/-- `F_* : M(R(X)) → M(R(Y))` for a polynomial map `F : kⁿ → kᵐ`: restriction of scalars along
`F̂ : R(Y) → R(X)`, `yⱼ ↦ Fⱼ`.
See more: milicic-d-modules-lectures, §11, unnumbered, opening paragraph.
Catalogue: rt-def-direct-image-functor-modules-rings-regular-functions. -/
def directImage {k : Type*} [CommRing k] {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) k) :
    ModuleCat.{w} (MvPolynomial (Fin n) k) ⥤ ModuleCat.{w} (MvPolynomial (Fin m) k) :=
  ModuleCat.restrictScalars (aeval F).toRingHom

end MvPolynomial
