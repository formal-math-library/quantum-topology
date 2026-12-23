import Canon.ClassicalLanglands.AdjointComodule.Sanity
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CoadjointRestriction
import Canon.RepresentationTheory.GeometricLanglands.BunG.DeterminantLine
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Derivation.Basic

noncomputable section

universe u v w w'

open CategoryTheory Limits Pseudofunctor TensorProduct

attribute [-instance] CoGrothendieck.categoryStruct
attribute [local instance 100] LieRing.ofAssociativeRing

namespace AlgebraicGeometry

section Jouanolou

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A] {n : ℕ}

/-- Every rank-one projector `e` over an `R`-algebra `A` is an `A`-point of `jouanolouDevice R n`:
the ideal vanishes at `e`.
Catalogue: rt-con-jouanolou-s-device. -/
theorem jouanolouIdeal_le_ker_aeval (x : JouanolouPoint n A) :
    jouanolouIdeal R n ≤
      RingHom.ker (MvPolynomial.aeval (R := R) fun ij : Fin (n + 1) × Fin (n + 1) ↦
        x.mat ij.1 ij.2) := by
  unfold jouanolouIdeal
  rw [Ideal.span_le]
  rintro f ((rfl | ⟨ij, rfl⟩) | ⟨q, rfl⟩)
  · have h := x.trace_eq
    simp only [Matrix.trace, Matrix.diag] at h
    simp [Matrix.trace, h]
  · have h := congrFun (congrFun x.idem ij.1) ij.2
    simp only [Matrix.mul_apply] at h
    simp [Matrix.mul_apply, h]
  · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, Matrix.of_apply,
      MvPolynomial.aeval_X]
    rw [x.minor, sub_self]

/-- The device is the affine scheme `Spec R[e_ij]/I` (not all of `Spec R[e_ij]`).
Catalogue: rt-con-jouanolou-s-device. -/
theorem jouanolouDevice_left (R : Type u) [CommRing R] (n : ℕ) :
    (jouanolouDevice R n).left = Spec (CommRingCat.of
      (MvPolynomial (Fin (n + 1) × Fin (n + 1)) R ⧸ jouanolouIdeal R n)) :=
  rfl

/-- `ℙ⁰`: the only point of Jouanolou's device for `n = 0` is the projector `1`.
Catalogue: rt-con-jouanolou-s-device. -/
theorem jouanolouPoint_zero_eq_one (x : JouanolouPoint 0 A) : x.mat = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simpa [Matrix.trace] using x.trace_eq

/-- The identity of `(ZMod 3)⁴` is idempotent with trace `4 = 1`, but it has rank four, so it is not
a point of Jouanolou's device.
Catalogue: rt-con-jouanolou-s-device. -/
theorem not_jouanolouPoint_one_zmod3 : ¬ ∃ x : JouanolouPoint 3 (ZMod 3), x.mat = 1 := by
  rintro ⟨x, hx⟩
  have h := x.minor 0 1 0 1
  rw [hx] at h
  simp at h

/-- The point `[[1, a], [0, 0]]` of the fibre of `U → ℙ¹` over `[1 : 0]`. -/
def jouanolouPointOfEntry (a : A) : JouanolouPoint 1 A where
  mat := !![1, a; 0, 0]
  idem := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  trace_eq := by simp [Matrix.trace_fin_two]
  minor := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [mul_comm]

/-- `n = 1`: every `[[1, a], [0, 0]]` is a point over the line `[1 : 0]`.
Catalogue: rt-con-jouanolou-s-device. -/
theorem jouanolouPoint_one_fibre_mk (a : A) :
    ∃ x : JouanolouPoint 1 A, x.mat = !![1, a; 0, 0] :=
  ⟨jouanolouPointOfEntry a, rfl⟩

/-- `n = 1`: a point with `e e₀ = e₀` is `[[1, a], [0, 0]]`, so the fibre of `U → ℙ¹` over `[1 : 0]`
is the affine line `a ∈ A` (not a point).
Catalogue: rt-con-jouanolou-s-device. -/
theorem jouanolouPoint_one_fibre (x : JouanolouPoint 1 A) (h₀ : x.mat 0 0 = 1)
    (h₁ : x.mat 1 0 = 0) : x.mat = !![1, x.mat 0 1; 0, 0] := by
  have ht := x.trace_eq
  rw [Matrix.trace_fin_two, h₀] at ht
  have h₂ : x.mat 1 1 = 0 := by linear_combination ht
  conv_lhs => rw [Matrix.eta_fin_two x.mat]
  rw [h₀, h₁, h₂]

/-- The point `e = diag(1, 0)` of Jouanolou's device for `n = 1` over `ℤ`: the pair (line `[1 : 0]`,
hyperplane `x₀ = 0`). -/
def jouanolouPointDiag : JouanolouPoint 1 ℤ := jouanolouPointOfEntry 0

/-- The line of `diag(1, 0)` contains `e₀`.
Catalogue: rt-con-jouanolou-s-device. -/
theorem jouanolouPointDiag_single_zero_mem_line :
    Pi.single 0 1 ∈ jouanolouPointDiag.line :=
  LinearMap.mem_range.2 ⟨Pi.single 0 1, by
    ext i; fin_cases i <;>
      simp [jouanolouPointDiag, jouanolouPointOfEntry, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]⟩

/-- The hyperplane of `diag(1, 0)` contains `e₁`.
Catalogue: rt-con-jouanolou-s-device. -/
theorem jouanolouPointDiag_single_one_mem_hyperplane :
    Pi.single 1 1 ∈ jouanolouPointDiag.hyperplane := by
  rw [JouanolouPoint.hyperplane, LinearMap.mem_ker]
  ext i; fin_cases i <;>
    simp [jouanolouPointDiag, jouanolouPointOfEntry, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The line and the hyperplane of a point are complementary: `U` misses the incidence
correspondence `Z`.
Catalogue: rt-con-jouanolou-s-device. -/
theorem JouanolouPoint.isCompl_line_hyperplane (x : JouanolouPoint n A) :
    IsCompl x.line x.hyperplane := by
  refine LinearMap.IsIdempotentElem.isCompl ?_
  show x.mat.mulVecLin * x.mat.mulVecLin = x.mat.mulVecLin
  rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, x.idem]

/-- The fibres of `U → ℙⁿ`: the difference of two projectors with the same line kills the line and
has its image in the line.
Catalogue: rt-con-jouanolou-s-device. -/
theorem JouanolouPoint.sub_mulVec_of_line_eq (x y : JouanolouPoint n A) (h : x.line = y.line) :
    (∀ v ∈ x.line, (y.mat - x.mat).mulVec v = 0) ∧
      ∀ v, (y.mat - x.mat).mulVec v ∈ x.line := by
  have fix (z : JouanolouPoint n A) {v} (hv : v ∈ z.line) : z.mat.mulVec v = v := by
    obtain ⟨w, rfl⟩ := hv
    change z.mat.mulVec (z.mat.mulVec w) = z.mat.mulVec w
    rw [Matrix.mulVec_mulVec, z.idem]
  refine ⟨fun v hv ↦ ?_, fun v ↦ ?_⟩
  · rw [Matrix.sub_mulVec, fix y (h ▸ hv), fix x hv, sub_self]
  · rw [Matrix.sub_mulVec]
    refine Submodule.sub_mem _ ?_ (LinearMap.mem_range_self _ v)
    rw [h]
    exact LinearMap.mem_range_self _ v

end Jouanolou

section Crystals

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢]

/-- `T_red → T` is surjective on points (it is a homeomorphism).
Catalogue: rt-def-d-modules-bun-g. -/
theorem range_reductionOverι (T : Over S) : Set.range (reductionOverι T).left = Set.univ := by
  show Set.range (Scheme.IdealSheafData.subschemeι _) = _
  rw [Scheme.IdealSheafData.range_subschemeι]
  rfl

/-- `T_red → T` is an isomorphism exactly when `T` is reduced (its nilradical vanishes).
Catalogue: rt-def-d-modules-bun-g. -/
theorem isIso_reductionOverι_iff {S : Scheme.{u}} (T : Over S) :
    IsIso (reductionOverι T).left ↔ T.left.nilradical = ⊥ := by
  change IsIso T.left.nilradical.subschemeι ↔ _
  exact Scheme.isIso_subschemeι_iff_eq_bot _

/-- `Bun_𝒢^dR(T) = Bun_𝒢(T_red)` on objects: a de Rham point over `T` is a torsor over `X ×_S
T_red`.
Catalogue: rt-def-d-modules-bun-g. -/
theorem Bun.DeRham.exists_iff (T : Over S) :
    (∃ a : Bun.DeRham p 𝒢, a.base = T) ↔ ∃ b : Bun p 𝒢, b.base = reductionOver T := by
  constructor
  · rintro ⟨⟨_, tor⟩, rfl⟩
    exact ⟨⟨_, tor⟩, rfl⟩
  · rintro ⟨⟨_, tor⟩, rfl⟩
    exact ⟨⟨T, tor⟩, rfl⟩

/-- The map of reductions in a morphism of `Bun_𝒢^dR` is determined by the map of test schemes.
Catalogue: rt-def-d-modules-bun-g. -/
theorem Bun.DeRham.Hom.red_eq {a b : Bun.DeRham p 𝒢} (f g : a ⟶ b) (h : f.base = g.base) :
    f.red = g.red := by
  have e := congrArg CommaMorphism.left ((f.red_comm.trans (by rw [h])).trans g.red_comm.symm)
  have : Mono (reductionOverι b.base).left := by
    show Mono (Scheme.IdealSheafData.subschemeι _); infer_instance
  exact Over.OverMorphism.ext ((cancel_mono (reductionOverι b.base).left).1 e)

/-- The structure functor sends `(T, P)` to the test scheme `T`, not to `T_red`.
Catalogue: rt-def-d-modules-bun-g. -/
theorem Bun.DeRham.toBase_obj (a : Bun.DeRham p 𝒢) :
    (Bun.DeRham.toBase (p := p) (𝒢 := 𝒢)).obj a = a.base :=
  rfl

/-- The transition maps of a crystal on `Bun_𝒢` are isomorphisms `M_{y'} ≅ f^* M_y`.
Catalogue: rt-def-d-modules-bun-g. -/
theorem Bun.Crystal.isIso_fiber (M : Bun.Crystal p 𝒢) {a b : Bun.DeRham p 𝒢} (f : a ⟶ b) :
    IsIso (M.functor.map f).fiber :=
  M.cartesian f

/-- A morphism of crystals whose component at every point of `Bun_𝒢^dR` is an isomorphism is an
isomorphism of crystals: the inverse components are again over the identity of each test scheme.
Catalogue: rt-def-d-modules-bun-g. -/
theorem Bun.Crystal.isIso_of_isIso_app {M N : Bun.Crystal p 𝒢} (f : M ⟶ N)
    (hf : ∀ a, IsIso (f.hom.app a)) : IsIso f := by
  have : IsIso f.hom := NatIso.isIso_of_isIso_app _
  refine ⟨⟨⟨inv f.hom, ?_⟩, Bun.Crystal.Hom.ext (IsIso.hom_inv_id f.hom),
    Bun.Crystal.Hom.ext (IsIso.inv_hom_id f.hom)⟩⟩
  rw [← cancel_epi (Functor.whiskerRight f.hom (CoGrothendieck.forget _)),
    ← Functor.whiskerRight_comp, IsIso.hom_inv_id, Functor.whiskerRight_id', f.over,
    eqToHom_trans, eqToHom_refl]

end Crystals

section Line

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Type*} [Category Y] {π : Y ⥤ Over S}

/-- A constant value identifies every fibre: `M_y ≅ (π y)^* line`.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
theorem CartesianModule.Constant.isIso_fiber {M : CartesianModule π} (c : M.Constant) (y : Y) :
    IsIso (c.toConst.app y).fiber :=
  c.cartesian y

/-- A transformation into the constant functor at `X`, transported along `X = X'`. Stated for an
abstract category, so that the kernel compares `X` and `X'` directly and never unfolds an identity
of a concrete category. -/
def natTransConstOfEq {C J : Type*} [Category C] [Category J] {G : J ⥤ C} {X X' : C}
    (α : G ⟶ (Functor.const J).obj X) (h : X = X') : G ⟶ (Functor.const J).obj X' :=
  h ▸ α

/-- The components of `natTransConstOfEq α h` have every property of those of `α`. -/
theorem natTransConstOfEq_app_mem {C J : Type*} [Category C] [Category J] {G : J ⥤ C}
    {X X' : C} (P : MorphismProperty C) (α : G ⟶ (Functor.const J).obj X) (h : X = X') (y : J)
    (hα : P (α.app y)) : P ((natTransConstOfEq α h).app y) := by
  subst h
  exact hα

/-- Over an empty index every module has every line (here, the line of any constant value of any
module) as a constant value: the line is pinned down only when the index is non-empty.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
theorem CartesianModule.constant_of_isEmpty [IsEmpty Y] (M : CartesianModule π) {Z : Type*}
    [Category Z] {ρ : Z ⥤ Over S} {N : CartesianModule ρ} (d : N.Constant) :
    ∃ c : M.Constant, c.line = d.line :=
  ⟨⟨d.line, (Functor.isEmptyExt _ _).hom, fun y ↦ (IsEmpty.false y).elim⟩, rfl⟩

/-- Two constant values of `M` have isomorphic lines at every point `y`: their pullbacks to the test
scheme `π y` are isomorphic, through the fibre `M_y`.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
theorem CartesianModule.Constant.nonempty_iso_line {M : CartesianModule π} (c d : M.Constant)
    (y : Y) :
    Nonempty (((relativeModules (𝟙 S)).map (c.toConst.app y).base.op.toLoc).toFunctor.obj
        c.line ≅
      ((relativeModules (𝟙 S)).map (c.toConst.app y).base.op.toLoc).toFunctor.obj d.line) := by
  have hc : IsIso (c.toConst.app y).fiber := c.cartesian y
  have hd : IsIso (d.toConst.app y).fiber := d.cartesian y
  have hb : (d.toConst.app y).base = (c.toConst.app y).base :=
    (Over.mkIdTerminal (X := S)).hom_ext _ _
  have ec : (M.functor.obj y).fiber ≅
      ((relativeModules (𝟙 S)).map (c.toConst.app y).base.op.toLoc).toFunctor.obj c.line :=
    @asIso _ _ _ _ (c.toConst.app y).fiber hc
  have ed : (M.functor.obj y).fiber ≅
      ((relativeModules (𝟙 S)).map (d.toConst.app y).base.op.toLoc).toFunctor.obj d.line :=
    @asIso _ _ _ _ (d.toConst.app y).fiber hd
  rw [hb] at ed
  exact ⟨ec.symm ≪≫ ed⟩

section Const

variable {𝒮 : Type*} [Category 𝒮] (F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v, w}) {c : 𝒮}
  (t : 𝟭 𝒮 ⟶ (Functor.const 𝒮).obj c) (N : F.obj ⟨Opposite.op c⟩)

/-- `t` is natural, read in `LocallyDiscrete 𝒮ᵒᵖ`. -/
theorem toLoc_comp_eq {x y : 𝒮} (f : x ⟶ y) :
    (t.app y).op.toLoc ≫ f.op.toLoc = (t.app x).op.toLoc := by
  rw [← Quiver.Hom.comp_toLoc, ← op_comp]
  congr 2
  simpa using t.naturality f

/-- The section `x ↦ (x, t_x^* N)` of `∫ᶜ F`, with the pseudofunctor's comparison isomorphisms
`t_x^* N ≅ f^* t_y^* N` as transition maps. -/
def constSection : 𝒮 ⥤ CoGrothendieck F where
  obj x := ⟨x, (F.map (t.app x).op.toLoc).toFunctor.obj N⟩
  map {x y} f := ⟨f, (F.mapComp' (t.app y).op.toLoc f.op.toLoc (t.app x).op.toLoc
    (toLoc_comp_eq t f)).hom.toNatTrans.app N⟩
  map_id x := by
    ext
    · rfl
    · simp [Pseudofunctor.mapComp'_comp_id_hom_app]
  map_comp f g := by
    ext
    · rfl
    · simp only [CoGrothendieck.categoryStruct_comp_fiber, eqToHom_refl]
      rw [F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc (t.app _).op.toLoc
        g.op.toLoc f.op.toLoc (t.app _).op.toLoc (g.op.toLoc ≫ f.op.toLoc) (t.app _).op.toLoc
        (toLoc_comp_eq t g) rfl (toLoc_comp_eq t f) N]
      simp [Pseudofunctor.mapComp'_eq_mapComp]

/-- The transition maps of `constSection` are isomorphisms. -/
instance isIso_constSection_fiber {x y : 𝒮} (f : x ⟶ y) :
    IsIso ((constSection F t N).map f).fiber :=
  inferInstanceAs (IsIso ((F.mapComp' (t.app y).op.toLoc f.op.toLoc (t.app x).op.toLoc
    (toLoc_comp_eq t f)).hom.toNatTrans.app N))

/-- The map `(x, t_x^* N) → (c, N)` over `t_x`, the identity on fibres. -/
def toVertex (x : 𝒮) : (constSection F t N).obj x ⟶ (⟨c, N⟩ : CoGrothendieck F) :=
  ⟨t.app x, 𝟙 _⟩

instance isIso_toVertex_fiber (x : 𝒮) : IsIso (toVertex F t N x).fiber :=
  inferInstanceAs (IsIso (𝟙 _))

/-- `toVertex` is natural. -/
@[reassoc]
theorem map_toVertex {x y : 𝒮} (f : x ⟶ y) :
    (constSection F t N).map f ≫ toVertex F t N y = toVertex F t N x := by
  ext
  · exact (by simpa using t.naturality f : f ≫ t.app y = t.app x)
  · simp only [constSection, toVertex, Pseudofunctor.mapComp',
      CoGrothendieck.categoryStruct_comp_fiber]
    simp only [Iso.trans_hom, Cat.Hom₂.comp_app, Category.assoc]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Cat.Hom.hom_inv_id_toNatTrans_app]
    simp only [PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
    erw [Category.id_comp]
    simp only [Category.comp_id]
    exact Cat.eqToHom_app _ _ _ N

/-- The maps `toVertex`, natural along any `π : Y ⥤ 𝒮`. -/
def toVertexNat {Y : Type*} [Category Y] (π : Y ⥤ 𝒮) :
    π ⋙ constSection F t N ⟶ (Functor.const Y).obj (⟨c, N⟩ : CoGrothendieck F) where
  app y := toVertex F t N (π.obj y)
  naturality _ _ f := (map_toVertex F t N (π.map f)).trans (Category.comp_id _).symm

end Const

/-- The structure maps `T → S`, a cone over the identity of `Sch/S` with vertex `S`. -/
def toTerminal (S : Scheme.{u}) : 𝟭 (Over S) ⟶ (Functor.const (Over S)).obj (Over.mk (𝟙 S)) where
  app T := Over.homMk T.hom
  naturality _ _ f := by ext; simp

/-- The structure sheaf `𝒪_S` as a module on the fibre over `S`. -/
abbrev unitOnS (S : Scheme.{u}) : (relativeModules (𝟙 S)).obj ⟨Opposite.op (Over.mk (𝟙 S))⟩ :=
  SheafOfModules.unit ((Over.pullback (𝟙 S)).obj (Over.mk (𝟙 S))).left.ringCatSheaf

/-- The module `M_y = (π y → S)^* 𝒪_S` on a category fibred over `Sch/S`. -/
def unitModule {Y : Type*} [Category Y] (π : Y ⥤ Over S) : CartesianModule π where
  functor := π ⋙ constSection (relativeModules (𝟙 S)) (toTerminal S) (unitOnS S)
  functor_forget := rfl
  cartesian f := isIso_constSection_fiber _ _ _ (π.map f)

/-- The structure sheaf `unitModule π` (`M_y = (π y)^* 𝒪_S`) has the constant value `𝒪_S`.
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
theorem CartesianModule.exists_constant_unitModule (π : Y ⥤ Over S) :
    ∃ c : (unitModule π).Constant, c.line = unitOnS S :=
  ⟨{ line := unitOnS S
     toConst := natTransConstOfEq (toVertexNat (relativeModules (𝟙 S)) (toTerminal S) (unitOnS S) π)
       (X' := CartesianModule.constObj (unitOnS S)) rfl
     cartesian y := natTransConstOfEq_app_mem _ _ _ y (isIso_toVertex_fiber _ _ _ (π.obj y)) },
    rfl⟩

namespace DeterminantLineSanity

variable {Z : Scheme.{u}}

/-- `U ↦ f⁻¹ U` is final (`⊤` is terminal among the opens `V` with `U ≤ f⁻¹ V`). -/
instance opensMap_final {Y : Scheme.{u}} (f : Y ⟶ Z) : (TopologicalSpace.Opens.map f.base).Final :=
  ⟨fun _ => isConnected_of_isTerminal _
    (IsTerminal.ofUniqueHom (Y := StructuredArrow.mk (Y := ⊤) (homOfLE le_top))
      (fun _ => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
      (fun _ _ => StructuredArrow.ext _ _ (Subsingleton.elim _ _)))⟩

instance pushforward_isRightAdjoint {Y : Scheme.{u}} (f : Y ⟶ Z) :
    (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint

/-- `𝒪_Y` is quasi-coherent (it is `𝒪_Y^{⊕ 1}`, free). -/
theorem isQuasicoherent_unit (Y : Scheme.{u}) :
    SheafOfModules.IsQuasicoherent (R := Y.ringCatSheaf) (SheafOfModules.unit Y.ringCatSheaf) :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit Y.ringCatSheaf))
    (inferInstanceAs (SheafOfModules.IsQuasicoherent (R := Y.ringCatSheaf)
      (SheafOfModules.free (R := Y.ringCatSheaf) PUnit.{u + 1})))

/-- `f^* 𝒪_Z ⟶ 𝒪_Y`, an isomorphism. -/
def pullbackUnitHom {Y : Scheme.{u}} (f : Y ⟶ Z) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Z.ringCatSheaf) ⟶
      SheafOfModules.unit Y.ringCatSheaf :=
  SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom

instance {Y : Scheme.{u}} (f : Y ⟶ Z) : IsIso (pullbackUnitHom f) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

/-- `f^* 𝒪_Z ≅ 𝒪_Y`. -/
def pullbackUnitIso {Y : Scheme.{u}} (f : Y ⟶ Z) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Z.ringCatSheaf) ≅
      SheafOfModules.unit Y.ringCatSheaf :=
  asIso (pullbackUnitHom f)

/-- The fibre `(T → S)^* 𝒪_S = 𝒪_T` of `unitModule` over `T` is quasi-coherent. -/
theorem isQuasicoherent_unitFibre {S : Scheme.{u}} (T : Over S) :
    SheafOfModules.IsQuasicoherent (R := ((Over.pullback (𝟙 S)).obj T).left.ringCatSheaf)
      (((relativeModules (𝟙 S)).map ((toTerminal S).app T).op.toLoc).toFunctor.obj
        (unitOnS S)) := by
  have e := pullbackUnitIso ((Over.pullback (𝟙 S)).map (Over.homMk T.hom :
    T ⟶ Over.mk (𝟙 S))).left
  exact (SheafOfModules.isQuasicoherent
    ((Over.pullback (𝟙 S)).obj T).left.ringCatSheaf).prop_of_iso e.symm (isQuasicoherent_unit _)

end DeterminantLineSanity

/-- The structure sheaf `(T, P) ↦ 𝒪_T = (T → S)^* 𝒪_S` on `Bun_𝒢^dR`, with transition maps `𝒪_{T'} ≅
f^* 𝒪_T`, is a crystal (the D-module `𝒪_{Bun_G}`).
Catalogue: rt-def-d-modules-bun-g. -/
theorem Bun.Crystal.exists_toCartesianModule_eq_unitModule {𝒢 : Over X} [GrpObj 𝒢] :
    ∃ M : Bun.Crystal p 𝒢, M.toCartesianModule = unitModule Bun.DeRham.toBase :=
  ⟨{ toCartesianModule := unitModule Bun.DeRham.toBase
     isQuasicoherent := fun a ↦ DeterminantLineSanity.isQuasicoherent_unitFibre a.base }, rfl⟩

end Line

end AlgebraicGeometry

section HarishChandra

open LaurentPolynomial

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {𝔤 : Type w} [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- The trivial group `K = Spec k` has `Lie K = 0`.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem HopfAlgebra.epsDerivations_self : HopfAlgebra.epsDerivations k k = ⊥ := by
  ext ξ
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [Submodule.mem_bot] at h; subst h; exact Submodule.zero_mem _⟩
  rw [Submodule.mem_bot]
  have h1 := h 1 1
  simp only [mul_one, Bialgebra.counit_one, one_mul] at h1
  exact LinearMap.ext_ring (by simpa using h1)

/-- `Lie 𝔾ₘ ≠ 0`; the degree map `Tⁿ ↦ n` is an `ε`-derivation of `ℚ[T, T⁻¹]`.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem HopfAlgebra.epsDerivations_laurentPolynomial_ne_bot :
    HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹] ≠ ⊥ := by
  let ξ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun n : ℤ ↦ (n : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have hξ (a : ℚ) (n : ℤ) : ξ (C a * T n) = a * n := by
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    simp [ξ, -LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.linearCombination_single]
  have hmem : ξ ∈ HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹] := by
    intro f g
    induction f using LaurentPolynomial.induction_on' with
    | add f f' hf hf' => simp only [add_mul, map_add, hf, hf']; ring
    | C_mul_T m a =>
      induction g using LaurentPolynomial.induction_on' with
      | add g g' hg hg' => simp only [mul_add, map_add, hg, hg']; ring
      | C_mul_T n b =>
        rw [show C a * T m * (C b * T n) = C (a * b) * T (m + n) by rw [T_add, map_mul]; ring]
        simp only [hξ, counit_C_mul_T]
        simp; ring
  intro h
  have h0 : ξ = 0 := by rw [← Submodule.mem_bot ℚ, ← h]; exact hmem
  have h1 := hξ 1 1
  rw [h0] at h1
  simp at h1

/-- An `ε`-derivation vanishes at `1`. -/
theorem HopfAlgebra.epsDerivations_apply_one {ξ : H →ₗ[k] k}
    (hξ : ξ ∈ HopfAlgebra.epsDerivations k H) : ξ 1 = 0 := by
  have h := hξ 1 1
  simp only [mul_one, Bialgebra.counit_one, one_mul] at h
  linear_combination -h

/-- Agreement with Mathlib: `Lie K` is `Derivation k H k`, `H` acting on `k` through the counit
`Bialgebra.counitAlgHom k H` (a `Module H k` that is not an instance).
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem HopfAlgebra.mem_epsDerivations_iff_exists_derivation (ξ : H →ₗ[k] k) :
    let _ := (Bialgebra.counitAlgHom k H).toRingHom.toModule
    ξ ∈ HopfAlgebra.epsDerivations k H ↔ ∃ D : Derivation k H k, (D : H →ₗ[k] k) = ξ := by
  let _ := (Bialgebra.counitAlgHom k H).toRingHom.toModule
  constructor
  · intro h
    refine ⟨{ toLinearMap := ξ, map_one_eq_zero' := ?_, leibniz' := fun a b ↦ ?_ }, rfl⟩
    · exact HopfAlgebra.epsDerivations_apply_one h
    · change ξ (a * b) = Coalgebra.counit (R := k) a * ξ b + Coalgebra.counit (R := k) b * ξ a
      rw [h a b]; ring
  · rintro ⟨D, rfl⟩ a b
    change D (a * b) = Coalgebra.counit (R := k) a * D b + D a * Coalgebra.counit (R := k) b
    rw [D.leibniz]
    change Coalgebra.counit (R := k) a * D b + Coalgebra.counit (R := k) b * D a = _
    ring

section DerivedAction

open WithConv

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- `v ⊗ a ⊗ b ↦ ξ(a) η(b) v`, applied to `x ⊗ h`, is `η(h)` times `(id ⊗ ξ)(x)`. -/
theorem rid_lTensor_mul'_map_assoc (ξ η : H →ₗ[k] k) (x : V ⊗[k] H) (h : H) :
    TensorProduct.rid k V ((LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η).lTensor V
      (TensorProduct.assoc k V H H (x ⊗ₜ[k] h))) =
      η h • TensorProduct.rid k V (ξ.lTensor V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w a => simp [mul_smul, smul_comm (ξ a) (η h) w]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]

/-- For a right comodule `ρ`, the derived actions `a_ξ = (id ⊗ ξ) ∘ ρ` compose as the convolution:
`a_ξ ∘ a_η = a_{ξ * η}`. -/
theorem RightComodule.rid_lTensor_coact_mul (ρ : RightComodule k H V) (ξ η : H →ₗ[k] k) :
    ((TensorProduct.rid k V : V ⊗[k] k →ₗ[k] V) ∘ₗ ξ.lTensor V ∘ₗ ρ.coact) *
        ((TensorProduct.rid k V : V ⊗[k] k →ₗ[k] V) ∘ₗ η.lTensor V ∘ₗ ρ.coact) =
      (TensorProduct.rid k V : V ⊗[k] k →ₗ[k] V) ∘ₗ (toConv ξ * toConv η).ofConv.lTensor V ∘ₗ
        ρ.coact := by
  let Φ : V ⊗[k] (H ⊗[k] H) →ₗ[k] V :=
    (TensorProduct.rid k V : V ⊗[k] k →ₗ[k] V) ∘ₗ
      (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η).lTensor V
  have hB (y : V ⊗[k] H) : TensorProduct.rid k V (ξ.lTensor V (ρ.coact
      (TensorProduct.rid k V (η.lTensor V y)))) =
      Φ (TensorProduct.assoc k V H H (ρ.coact.rTensor H y)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w h =>
      simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
        rid_lTensor_mul'_map_assoc, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hC (z : V ⊗[k] H) : Φ (Coalgebra.comul.lTensor V z) =
      TensorProduct.rid k V ((toConv ξ * toConv η).ofConv.lTensor V z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul w h => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hco := LinearMap.congr_fun ρ.coassoc
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco
  refine LinearMap.ext fun v ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hB, hco, hC]

end DerivedAction

/-- For every right `H`-comodule `V`, the derived action `ξ ↦ (id ⊗ ξ) ∘ ρ` of `Lie K` on `V` is
a map of Lie algebras `Lie K → End V`. It is faithful for `V = H`, so it catches a zero, reversed
or otherwise wrong bracket on `Lie K`. Catalogue: rt-def-category-harish-chandra-modules. -/
theorem RightComodule.rid_lTensor_coact_lie {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : RightComodule k H V) (ξ η : HopfAlgebra.epsDerivations k H) :
    (TensorProduct.rid k V : V ⊗[k] k →ₗ[k] V) ∘ₗ
        ((⁅ξ, η⁆ : HopfAlgebra.epsDerivations k H) : H →ₗ[k] k).lTensor V ∘ₗ ρ.coact =
      ⁅(TensorProduct.rid k V : V ⊗[k] k →ₗ[k] V) ∘ₗ (ξ : H →ₗ[k] k).lTensor V ∘ₗ ρ.coact,
        (TensorProduct.rid k V : V ⊗[k] k →ₗ[k] V) ∘ₗ (η : H →ₗ[k] k).lTensor V ∘ₗ ρ.coact⁆ := by
  rw [Ring.lie_def, ρ.rid_lTensor_coact_mul, ρ.rid_lTensor_coact_mul]
  change _ ∘ₗ ((WithConv.toConv (ξ : H →ₗ[k] k) * WithConv.toConv (η : H →ₗ[k] k) -
    WithConv.toConv (η : H →ₗ[k] k) * WithConv.toConv (ξ : H →ₗ[k] k)).ofConv).lTensor V ∘ₗ _ = _
  rw [WithConv.ofConv_sub, LinearMap.lTensor_sub, LinearMap.sub_comp, LinearMap.comp_sub]

/-- The trivial right coaction `v ↦ v ⊗ 1`. -/
def trivialCoaction (H : Type u) [CommRing H] [HopfAlgebra k H] (V : Type*) [AddCommGroup V]
    [Module k V] : RightComodule k H V where
  coact := (TensorProduct.mk k V H).flip 1
  coassoc := LinearMap.ext fun v ↦ by simp [Algebra.TensorProduct.one_def]
  coact_counit := LinearMap.ext fun v ↦ by simp

/-- The `𝔤`-action is equivariant for trivial coactions on `𝔤` and `M`.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem RightComodule.isLieEquivariant_trivialCoaction (M : Type*) [AddCommGroup M] [Module k M]
    [LieRingModule 𝔤 M] [LieModule k 𝔤 M] :
    (trivialCoaction (k := k) H 𝔤).IsLieEquivariant (trivialCoaction (k := k) H M) := by
  unfold RightComodule.IsLieEquivariant
  refine TensorProduct.ext' fun x m ↦ ?_
  simp [trivialCoaction, LieModule.toModuleHom_apply]

/-- The pair `(𝔤, 1)` (`K` the trivial group, `Lie K = 0`). -/
def trivialHarishChandraPair (k : Type u) [Field k] (𝔤 : Type w) [LieRing 𝔤] [LieAlgebra k 𝔤] :
    HopfAlgebra.HarishChandraPair k k 𝔤 where
  ad := trivialCoaction k 𝔤
  ad_bracket := RightComodule.isLieEquivariant_trivialCoaction 𝔤
  ι := 0
  bracket_ι ξ x := by simp [trivialCoaction, HopfAlgebra.epsDerivations_apply_one ξ.2]
  isEquivariant _ := (map_zero _).trans (LinearMap.congr_fun (LinearMap.rTensor_zero k) _).symm

/-- For `K` trivial, every `𝔤`-module is a Harish-Chandra module (trivial coaction).
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem nonempty_harishChandraModule_trivialPair (M : Type*) [AddCommGroup M] [Module k M]
    [LieRingModule 𝔤 M] [LieModule k 𝔤 M] :
    Nonempty ((trivialHarishChandraPair k 𝔤).ModuleStr M) :=
  ⟨{ coact := trivialCoaction k M
     equivariant := RightComodule.isLieEquivariant_trivialCoaction M
     act_ι := fun ξ m ↦ by
       simp [trivialHarishChandraPair, trivialCoaction,
         HopfAlgebra.epsDerivations_apply_one ξ.2] }⟩

/-- The bracket of `Lie 𝔾ₘ` vanishes at `T` (`Δ T = T ⊗ T`, so `(ξ * η)(T) = ξ(T)η(T)`). -/
theorem HopfAlgebra.epsDerivations.lie_apply_T (ξ η : HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹]) :
    ((⁅ξ, η⁆ : HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) = 0 := by
  have h := congrArg (fun f : WithConv (ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) ↦ f (T 1))
    ((HopfAlgebra.epsDerivations.toConv_lie ξ η).trans (Ring.lie_def _ _))
  refine h.trans ?_
  rw [show ∀ a b : WithConv (ℚ[T;T⁻¹] →ₗ[ℚ] ℚ), (a - b) (T 1) = a (T 1) - b (T 1) from
    fun _ _ ↦ rfl, LinearMap.convMul_apply, LinearMap.convMul_apply, comul_T]
  simp [mul_comm]

/-- The pair `(𝔤𝔩₁, 𝔾ₘ)` of `U(1)`: `K = Spec ℚ[T, T⁻¹]` acting trivially on `𝔤 = ℚ`, with `Lie K →
𝔤`, `ξ ↦ ξ(T)`. -/
def unitCirclePair : HopfAlgebra.HarishChandraPair ℚ ℚ[T;T⁻¹] ℚ where
  ad := trivialCoaction ℚ[T;T⁻¹] ℚ
  ad_bracket := RightComodule.isLieEquivariant_trivialCoaction ℚ
  ι := { toFun := fun ξ ↦ (ξ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl
         map_lie' := fun {ξ η} ↦ by
           simp [HopfAlgebra.epsDerivations.lie_apply_T, Ring.lie_def, mul_comm] }
  bracket_ι ξ x := by
    simp [trivialCoaction, HopfAlgebra.epsDerivations_apply_one ξ.2, Ring.lie_def, mul_comm]

/-- The trivial character of `U(1)` as a `(𝔤𝔩₁, 𝔾ₘ)`-module (all structure maps trivial; the model
is `unitCircleWeightOneModule`). -/
def unitCircleTrivialModule : unitCirclePair.ModuleStr ℚ where
  coact := trivialCoaction ℚ[T;T⁻¹] ℚ
  equivariant := RightComodule.isLieEquivariant_trivialCoaction ℚ
  act_ι ξ m := by
    simp [unitCirclePair, trivialCoaction, HopfAlgebra.epsDerivations_apply_one ξ.2,
      Ring.lie_def, mul_comm]

/-- The augmentation kills `𝔤`.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem UniversalEnvelopingAlgebra.trivialAugmentation_ι (x : 𝔤) :
    UniversalEnvelopingAlgebra.trivialAugmentation k 𝔤 (UniversalEnvelopingAlgebra.ι k x) = 0 := by
  simp [UniversalEnvelopingAlgebra.trivialAugmentation]

/-- The trivial one-dimensional `𝔤`-module has trivial infinitesimal character.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem LieModule.hasTrivialInfinitesimalCharacter_trivial :
    LieModule.HasTrivialInfinitesimalCharacter k 𝔤 (TrivialLieModule k 𝔤 k) := by
  intro z _
  have : UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k 𝔤 (TrivialLieModule k 𝔤 k)) =
      (Algebra.ofId k _).comp (UniversalEnvelopingAlgebra.trivialAugmentation k 𝔤) := by
    ext x
    simp only [UniversalEnvelopingAlgebra.trivialAugmentation]
    simp
    rfl
  exact DFunLike.congr_fun this z

/-- Trivial infinitesimal character implies generalised trivial infinitesimal character.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem LieModule.HasTrivialInfinitesimalCharacter.generalized {M : Type*} [AddCommGroup M]
    [Module k M] [LieRingModule 𝔤 M] [LieModule k 𝔤 M]
    (h : LieModule.HasTrivialInfinitesimalCharacter k 𝔤 M) :
    LieModule.HasGeneralizedTrivialInfinitesimalCharacter k 𝔤 M := by
  intro m
  refine ⟨1, fun z hz ↦ ?_⟩
  rw [pow_one, RingHom.mem_ker] at hz
  rw [h z z.2]
  simp only [AlgHom.comp_apply, Subalgebra.coe_val] at hz
  simp [hz]

/-- An `ε`-derivation of `ℚ[T, T⁻¹]` takes `Tⁿ` to `n ξ(T)`. -/
theorem HopfAlgebra.epsDerivations_apply_T {ξ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ}
    (hξ : ξ ∈ HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹]) (n : ℤ) : ξ (T n) = n * ξ (T 1) := by
  have step (m : ℤ) : ξ (T (m + 1)) = ξ (T m) + ξ (T 1) := by
    rw [T_add, hξ]; simp [add_comm]
  induction n using Int.induction_on with
  | zero =>
    have h := hξ 1 1
    simp only [mul_one, Bialgebra.counit_one, one_mul] at h
    rw [T_zero]; push_cast; linear_combination -h
  | succ m ih => rw [step, ih]; push_cast; ring
  | pred m ih =>
    have := step (-(m : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    push_cast at this ⊢; linear_combination -this

/-- The weight-`n` character of `𝔾ₘ` on `ℚ`, `𝔤𝔩₁ = ℚ` acting by `x • m = n x m`. -/
def Weight (_n : ℤ) : Type := ℚ

namespace Weight

variable (n : ℤ)

instance : AddCommGroup (Weight n) := inferInstanceAs (AddCommGroup ℚ)
instance : Module ℚ (Weight n) := inferInstanceAs (Module ℚ ℚ)

/-- The underlying rational number. -/
def toRat {n : ℤ} (m : Weight n) : ℚ := m

instance : LieRingModule ℚ (Weight n) where
  bracket x m := show ℚ from (n : ℚ) * x * m.toRat
  add_lie x y m := show (n : ℚ) * (x + y) * m.toRat = (n : ℚ) * x * m.toRat + (n : ℚ) * y * m.toRat
    by ring
  lie_add x m m' :=
    show (n : ℚ) * x * (m.toRat + m'.toRat) = (n : ℚ) * x * m.toRat + (n : ℚ) * x * m'.toRat
    by ring
  leibniz_lie x y m :=
    show (n : ℚ) * x * ((n : ℚ) * y * m.toRat) =
      (n : ℚ) * (x * y - y * x) * m.toRat + (n : ℚ) * y * ((n : ℚ) * x * m.toRat) by ring

instance : LieModule ℚ ℚ (Weight n) where
  smul_lie t x m := show (n : ℚ) * (t * x) * m.toRat = t * ((n : ℚ) * x * m.toRat) by ring
  lie_smul t x m := show (n : ℚ) * x * (t * m.toRat) = t * ((n : ℚ) * x * m.toRat) by ring

/-- The coaction `m ↦ m ⊗ Tⁿ` of the weight-`n` character. -/
def coaction : RightComodule ℚ ℚ[T;T⁻¹] (Weight n) where
  coact := (TensorProduct.mk ℚ (Weight n) ℚ[T;T⁻¹]).flip (T n)
  coassoc := LinearMap.ext fun m ↦ by simp [comul_T]
  coact_counit := LinearMap.ext fun m ↦ by simp

end Weight

/-- The `𝔤𝔩₁`-action on the weight-`n` character is `𝔾ₘ`-equivariant. -/
theorem Weight.isLieEquivariant (n : ℤ) :
    (trivialCoaction (k := ℚ) ℚ[T;T⁻¹] ℚ).IsLieEquivariant (Weight.coaction n) := by
  unfold RightComodule.IsLieEquivariant
  refine TensorProduct.ext' fun x m ↦ ?_
  simp only [trivialCoaction, Weight.coaction, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul,
    LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
    TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply, one_mul]

/-- The weight-`n` character `m ↦ m ⊗ Tⁿ` of `U(1)` as a `(𝔤𝔩₁, 𝔾ₘ)`-module, `𝔤𝔩₁` acting by `n`. -/
def unitCircleCharacter (n : ℤ) : unitCirclePair.ModuleStr (Weight n) where
  coact := Weight.coaction n
  equivariant := Weight.isLieEquivariant n
  act_ι ξ m := by
    simp only [Weight.coaction, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rw [HopfAlgebra.epsDerivations_apply_T ξ.2]
    show (n : ℚ) * (ξ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) * m.toRat =
      (n : ℚ) * (ξ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) * m.toRat
    rfl

/-- The weight-one character of `U(1)`, the model `(𝔤𝔩₁, 𝔾ₘ)`-module. -/
def unitCircleWeightOneModule : unitCirclePair.ModuleStr (Weight 1) :=
  unitCircleCharacter 1

/-- For every `n`, the weight-`n` character `m ↦ m ⊗ Tⁿ` is a Harish-Chandra `(𝔤𝔩₁, 𝔾ₘ)`-module.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem exists_harishChandraModule_weight (n : ℤ) :
    ∃ ρ : unitCirclePair.ModuleStr (Weight n), ρ.coact = Weight.coaction n :=
  ⟨{ coact := Weight.coaction n
     equivariant := Weight.isLieEquivariant n
     act_ι := fun ξ m ↦ by
       simp only [Weight.coaction, LinearMap.flip_apply, TensorProduct.mk_apply,
         LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
       rw [HopfAlgebra.epsDerivations_apply_T ξ.2]
       show (n : ℚ) * (ξ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) * m.toRat =
         (n : ℚ) * (ξ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) * m.toRat
       rfl }, rfl⟩

/-- `ι 1` is central in `U(𝔤𝔩₁)`. -/
theorem UniversalEnvelopingAlgebra.ι_one_mem_center :
    UniversalEnvelopingAlgebra.ι ℚ (1 : ℚ) ∈
      Subalgebra.center ℚ (UniversalEnvelopingAlgebra ℚ ℚ) := by
  set u := UniversalEnvelopingAlgebra.ι ℚ (1 : ℚ)
  set S := Subalgebra.centralizer ℚ ({u} : Set (UniversalEnvelopingAlgebra ℚ ℚ))
  have hS : ∀ x : ℚ, UniversalEnvelopingAlgebra.ι ℚ x ∈ S := by
    intro x
    rw [Subalgebra.mem_centralizer_iff]
    rintro g rfl
    have h := (UniversalEnvelopingAlgebra.ι ℚ).map_lie (1 : ℚ) x
    rw [Ring.lie_def, Ring.lie_def, one_mul, mul_one, sub_self, map_zero] at h
    exact (sub_eq_zero.1 h.symm)
  let f : ℚ →ₗ⁅ℚ⁆ S :=
    { toFun := fun x ↦ ⟨UniversalEnvelopingAlgebra.ι ℚ x, hS x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x)
      map_lie' := by
        intro x y
        apply Subtype.ext
        change UniversalEnvelopingAlgebra.ι ℚ ⁅x, y⁆ = _
        rw [LieHom.map_lie, Ring.lie_def, Ring.lie_def]
        rfl }
  have hid : S.val.comp (UniversalEnvelopingAlgebra.lift ℚ f) = AlgHom.id ℚ _ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun x ↦ ?_
    simp [f]
  rw [Subalgebra.mem_center_iff]
  intro b
  have hb : ((UniversalEnvelopingAlgebra.lift ℚ f b : S) : UniversalEnvelopingAlgebra ℚ ℚ) = b := by
    simpa using DFunLike.congr_fun hid b
  have hbS : b ∈ S := hb ▸ (UniversalEnvelopingAlgebra.lift ℚ f b).2
  rw [Subalgebra.mem_centralizer_iff] at hbS
  exact (hbS u rfl).symm

/-- For `n ≠ 0` the weight-`n` character of `𝔾ₘ` does not have generalised trivial infinitesimal
character (the central element `ι 1` acts by `n`, not nilpotently).
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem LieModule.not_hasGeneralizedTrivialInfinitesimalCharacter_weight {n : ℤ} (hn : n ≠ 0) :
    ¬ LieModule.HasGeneralizedTrivialInfinitesimalCharacter ℚ ℚ (Weight n) := by
  intro h
  obtain ⟨N, hN⟩ := h (show Weight n from (1 : ℚ))
  let z : Subalgebra.center ℚ (UniversalEnvelopingAlgebra ℚ ℚ) :=
    ⟨_, UniversalEnvelopingAlgebra.ι_one_mem_center⟩
  have hz : z ∈ RingHom.ker ((UniversalEnvelopingAlgebra.trivialAugmentation ℚ ℚ).comp
      (Subalgebra.center ℚ (UniversalEnvelopingAlgebra ℚ ℚ)).val) := by
    rw [RingHom.mem_ker]
    simp [z, UniversalEnvelopingAlgebra.trivialAugmentation]
  have h1 := hN (z ^ N) (Ideal.pow_mem_pow hz N)
  have hend : LieModule.toEnd ℚ ℚ (Weight n) 1 = (n : ℚ) • 1 := by
    refine LinearMap.ext fun m ↦ ?_
    rw [LieModule.toEnd_apply_apply]
    show (n : ℚ) * 1 * m.toRat = (n : ℚ) * m.toRat
    ring
  simp only [SubmonoidClass.coe_pow, map_pow, z, UniversalEnvelopingAlgebra.lift_ι_apply,
    hend, smul_pow, one_pow] at h1
  have h2 : (n : ℚ) ^ N * 1 = 0 := h1
  simp [hn] at h2

/-- Non-instance: for `n ≠ 0` the weight-`n` character of `𝔾ₘ` does not have trivial
infinitesimal character. Catalogue: rt-def-category-harish-chandra-modules. -/
theorem LieModule.not_hasTrivialInfinitesimalCharacter_weight {n : ℤ} (hn : n ≠ 0) :
    ¬ LieModule.HasTrivialInfinitesimalCharacter ℚ ℚ (Weight n) :=
  fun h ↦ not_hasGeneralizedTrivialInfinitesimalCharacter_weight hn h.generalized

/-- Non-instance: the weight-one module of `𝔤𝔩₁` does not have generalised trivial
infinitesimal character. Catalogue: rt-def-category-harish-chandra-modules. -/
theorem not_hasGeneralized_weightOne :
    ¬ LieModule.HasGeneralizedTrivialInfinitesimalCharacter ℚ ℚ (Weight 1) :=
  LieModule.not_hasGeneralizedTrivialInfinitesimalCharacter_weight one_ne_zero

/-- Non-instance: the weight-one module of `𝔤𝔩₁` does not have trivial infinitesimal
character. Catalogue: rt-def-category-harish-chandra-modules. -/
theorem not_hasTrivial_weightOne :
    ¬ LieModule.HasTrivialInfinitesimalCharacter ℚ ℚ (Weight 1) :=
  LieModule.not_hasTrivialInfinitesimalCharacter_weight one_ne_zero

/-- The Borel subalgebra `𝔟 = ⟨h, e⟩` of `𝔰𝔩₂`, `⁅h, e⁆ = e`, on `ℚ²`: `⁅(a, b), (c, d)⁆ = (0, a d -
c b)`. -/
def Borel : Type := ℚ × ℚ

namespace Borel

/-- The point `(a, b) = a h + b e`. -/
def mk (a b : ℚ) : Borel := (a, b)

/-- The `h`-coordinate. -/
def hc (x : Borel) : ℚ := Prod.fst (α := ℚ) (β := ℚ) x

/-- The `e`-coordinate. -/
def ec (x : Borel) : ℚ := Prod.snd (α := ℚ) (β := ℚ) x

theorem ext' {x y : Borel} (h₁ : x.hc = y.hc) (h₂ : x.ec = y.ec) : x = y :=
  Prod.ext (α := ℚ) (β := ℚ) h₁ h₂

instance : AddCommGroup Borel := inferInstanceAs (AddCommGroup (ℚ × ℚ))

instance : LieRing Borel :=
  { (inferInstance : AddCommGroup Borel) with
    bracket := fun x y ↦ mk 0 (x.hc * y.ec - y.hc * x.ec)
    add_lie := fun x y z ↦ ext' (show (0 : ℚ) = 0 + 0 by ring)
      (show (x.hc + y.hc) * z.ec - z.hc * (x.ec + y.ec) =
        (x.hc * z.ec - z.hc * x.ec) + (y.hc * z.ec - z.hc * y.ec) by ring)
    lie_add := fun x y z ↦ ext' (show (0 : ℚ) = 0 + 0 by ring)
      (show x.hc * (y.ec + z.ec) - (y.hc + z.hc) * x.ec =
        (x.hc * y.ec - y.hc * x.ec) + (x.hc * z.ec - z.hc * x.ec) by ring)
    lie_self := fun x ↦ ext' rfl (show x.hc * x.ec - x.hc * x.ec = 0 by ring)
    leibniz_lie := fun x y z ↦ ext' (show (0 : ℚ) = 0 + 0 by ring)
      (show x.hc * (y.hc * z.ec - z.hc * y.ec) - 0 * x.ec =
        (0 * z.ec - z.hc * (x.hc * y.ec - y.hc * x.ec)) +
          (y.hc * (x.hc * z.ec - z.hc * x.ec) - 0 * y.ec) by ring) }

instance : Module ℚ Borel := inferInstanceAs (Module ℚ (ℚ × ℚ))

instance : LieAlgebra ℚ Borel where
  lie_smul t x y := ext' (show (0 : ℚ) = t * 0 by ring)
    (show x.hc * (t * y.ec) - (t * y.hc) * x.ec = t * (x.hc * y.ec - y.hc * x.ec) by ring)

/-- The projection `x ↦ (x.hc) h` onto the weight-`0` part. -/
def projH : Borel →ₗ[ℚ] Borel where
  toFun x := mk x.hc 0
  map_add' _ _ := ext' rfl (zero_add (0 : ℚ)).symm
  map_smul' t _ := ext' rfl (smul_zero t).symm

/-- The projection `x ↦ (x.ec) e` onto the weight-`1` part. -/
def projE : Borel →ₗ[ℚ] Borel where
  toFun x := mk 0 x.ec
  map_add' _ _ := ext' (zero_add (0 : ℚ)).symm rfl
  map_smul' t _ := ext' (smul_zero t).symm rfl

theorem projH_projH (x : Borel) : projH (projH x) = projH x := rfl
theorem projE_projE (x : Borel) : projE (projE x) = projE x := rfl
theorem projE_projH (x : Borel) : projE (projH x) = 0 := rfl
theorem projH_projE (x : Borel) : projH (projE x) = 0 := rfl
theorem projH_add_projE (x : Borel) : projH x + projE x = x := ext' (add_zero x.hc) (zero_add x.ec)
theorem projH_lie (x y : Borel) : projH ⁅x, y⁆ = 0 := rfl
theorem projE_lie (x y : Borel) : projE ⁅x, y⁆ = ⁅x, y⁆ := rfl
theorem lie_projH_projH (x y : Borel) : ⁅projH x, projH y⁆ = 0 :=
  ext' rfl (show x.hc * 0 - y.hc * 0 = 0 by ring)
theorem lie_projE_projE (x y : Borel) : ⁅projE x, projE y⁆ = 0 :=
  ext' rfl (show 0 * y.ec - 0 * x.ec = 0 by ring)
theorem lie_projH_projE_add (x y : Borel) : ⁅projH x, projE y⁆ + ⁅projE x, projH y⁆ = ⁅x, y⁆ :=
  ext' (show (0 : ℚ) + 0 = 0 by ring)
    (show (x.hc * y.ec - 0 * 0) + (0 * 0 - y.hc * x.ec) = x.hc * y.ec - y.hc * x.ec by ring)

/-- The element `h = (1, 0)`. -/
def hElt : Borel := mk 1 0

theorem lie_hElt (x : Borel) : ⁅hElt, x⁆ = projE x :=
  ext' rfl (show 1 * x.ec - x.hc * 0 = x.ec by ring)

/-- The coaction of the torus `𝔾ₘ`, `h` of weight `0` and `e` of weight `1`: `x ↦ (x.hc) h ⊗ 1 +
(x.ec) e ⊗ T`. -/
def coaction : RightComodule ℚ ℚ[T;T⁻¹] Borel where
  coact := (TensorProduct.mk ℚ Borel ℚ[T;T⁻¹]).flip 1 ∘ₗ projH +
    (TensorProduct.mk ℚ Borel ℚ[T;T⁻¹]).flip (T 1) ∘ₗ projE
  coassoc := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add,
      LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul,
      TensorProduct.assoc_tmul, LinearEquiv.coe_coe,
      LinearMap.lTensor_tmul, projH_projH, projE_projE, projE_projH, projH_projE,
      TensorProduct.zero_tmul, add_zero, zero_add, Bialgebra.comul_one, comul_T,
      Algebra.TensorProduct.one_def]
  coact_counit := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add,
      LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Bialgebra.counit_one, counit_T, one_smul,
      LinearMap.id_apply]
    exact projH_add_projE x

theorem isLieEquivariant_coaction : coaction.IsLieEquivariant coaction := by
  unfold RightComodule.IsLieEquivariant
  refine TensorProduct.ext' fun x y ↦ ?_
  simp only [coaction, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
    map_add, TensorProduct.map_tmul, LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe, TensorProduct.add_tmul,
    TensorProduct.tmul_add,
    TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply, one_mul, mul_one,
    projH_lie, projE_lie, lie_projH_projH, lie_projE_projE, TensorProduct.zero_tmul, zero_add,
    add_zero]
  rw [← lie_projH_projE_add x y, TensorProduct.add_tmul, add_comm]

end Borel

/-- The pair `(𝔟, 𝔾ₘ)`: the Borel `𝔟 = ⟨h, e⟩` of `𝔰𝔩₂`, `⁅h, e⁆ = e`, with the torus `𝔾ₘ` acting
with weights `0` on `h` and `1` on `e`, and `ι ξ = ξ(T) h`. Non-abelian, `ι ≠ 0`. -/
def borelPair : HopfAlgebra.HarishChandraPair ℚ ℚ[T;T⁻¹] Borel where
  ad := Borel.coaction
  ad_bracket := Borel.isLieEquivariant_coaction
  ι := { toFun := fun ξ ↦ (ξ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) • Borel.hElt
         map_add' := fun _ _ ↦ add_smul _ _ _
         map_smul' := fun _ _ ↦ mul_smul _ _ _
         map_lie' := fun {ξ η} ↦ by
           simp only [HopfAlgebra.epsDerivations.lie_apply_T, zero_smul, smul_lie, lie_smul,
             lie_self, smul_zero] }
  bracket_ι ξ x := by
    simp only [LieHom.coe_mk, smul_lie, Borel.lie_hElt, Borel.coaction,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add,
      LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, HopfAlgebra.epsDerivations_apply_one ξ.2, zero_smul, zero_add]

/-- `(𝔟, 𝔾ₘ)` with `h` of weight `0`, `e` of weight `1` and `ι ξ = ξ(T) h` is a Harish-Chandra pair
(`⁅ι ξ, e⁆ = ξ(T) e`, the differential of the weight).
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem exists_harishChandraPair_borel :
    ∃ P : HopfAlgebra.HarishChandraPair ℚ ℚ[T;T⁻¹] Borel, P.ad = Borel.coaction ∧
      ∀ ξ, P.ι ξ = (ξ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) • Borel.hElt :=
  ⟨{ ad := Borel.coaction
     ad_bracket := Borel.isLieEquivariant_coaction
     ι := { toFun := fun ξ ↦ (ξ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) • Borel.hElt
            map_add' := fun _ _ ↦ add_smul _ _ _
            map_smul' := fun _ _ ↦ mul_smul _ _ _
            map_lie' := fun {ξ η} ↦ by
              simp only [HopfAlgebra.epsDerivations.lie_apply_T, zero_smul, smul_lie, lie_smul,
                lie_self, smul_zero] }
     bracket_ι := fun ξ x ↦ by
       simp only [LieHom.coe_mk, smul_lie, Borel.lie_hElt, Borel.coaction,
         LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add,
         LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.lTensor_tmul,
         TensorProduct.rid_tmul, HopfAlgebra.epsDerivations_apply_one ξ.2, zero_smul, zero_add] },
    rfl, fun _ ↦ rfl⟩

/-- Multiplication by `2` on the weight-`n` character, a map of `𝔤𝔩₁`-modules. -/
def Weight.mulTwo (n : ℤ) : Weight n →ₗ⁅ℚ,ℚ⁆ Weight n where
  toFun m := (2 : ℚ) • m
  map_add' m m' := smul_add _ m m'
  map_smul' t m := smul_comm _ t m
  map_lie' {x m} := (lie_smul (2 : ℚ) x m).symm

/-- The weight-one character `m ↦ m ⊗ T` of `U(1)`, `𝔤𝔩₁` acting by `1`, as an object of the
category of Harish-Chandra `(𝔤𝔩₁, 𝔾ₘ)`-modules. -/
def unitCircleWeightOneCat : HopfAlgebra.HarishChandraModuleCat.{0, 0, 0} unitCirclePair where
  carrier := Weight 1
  str := unitCircleWeightOneModule

/-- The endomorphism ⸢multiplication by `2`⸣ of the weight-one `(𝔤𝔩₁, 𝔾ₘ)`-module: `𝔤𝔩₁`-linear and
`𝔾ₘ`-equivariant (`2m ↦ 2m ⊗ T`). -/
def unitCircleWeightOneMulTwo :
    HopfAlgebra.HarishChandraModuleCat.Hom unitCircleWeightOneCat unitCircleWeightOneCat where
  hom := Weight.mulTwo 1
  comm := LinearMap.ext fun _ ↦ rfl

/-- Multiplication by `2` is not the identity of the weight-one module.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem unitCircleWeightOneMulTwo_ne_id :
    unitCircleWeightOneMulTwo.hom ≠ LieModuleHom.id := by
  intro h
  have h1 := LieModuleHom.congr_fun h (1 : ℚ)
  change (2 : ℚ) * 1 = 1 at h1
  norm_num at h1

/-- A morphism of Harish-Chandra modules whose underlying map is bijective is an isomorphism: the
inverse is again `𝔤`-linear and a comodule map.
Catalogue: rt-def-category-harish-chandra-modules. -/
theorem HopfAlgebra.HarishChandraModuleCat.isIso_of_bijective [Algebra.FiniteType k H]
    {P : HopfAlgebra.HarishChandraPair k H 𝔤}
    {M N : HopfAlgebra.HarishChandraModuleCat.{u, w, w'} P} (f : M ⟶ N)
    (hf : Function.Bijective f.hom) : IsIso f := by
  let e := LinearEquiv.ofBijective (f.hom : M →ₗ[k] N) hf
  have hfe (n : N) : f.hom (e.symm n) = n := e.apply_symm_apply n
  let g : N →ₗ⁅k,𝔤⁆ M :=
    { toLinearMap := e.symm.toLinearMap
      map_lie' := fun {x n} ↦ e.injective (by
        change e (e.symm ⁅x, n⁆) = f.hom ⁅x, e.symm n⁆
        rw [e.apply_symm_apply, LieModuleHom.map_lie, hfe]) }
  have hgf (m : M) : g (f.hom m) = m := e.symm_apply_apply m
  have hfg (n : N) : f.hom (g n) = n := hfe n
  let g' : N ⟶ M := ⟨g, LinearMap.ext fun n ↦ by
    have h := LinearMap.congr_fun f.comm (g n)
    simp only [LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, hfg] at h
    simp only [LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, h,
      ← LinearMap.rTensor_comp_apply]
    conv_lhs => rw [← LinearMap.rTensor_id_apply _ _ (M.str.coact.coact (g n))]
    congr 2
    exact LinearMap.ext fun m ↦ (hgf m).symm⟩
  exact ⟨g', Hom.ext (LieModuleHom.ext hgf), Hom.ext (LieModuleHom.ext hfg)⟩

end HarishChandra

section Equivariance

open HopfAlgebra

/-- The points of `K` act on `𝔤` by automorphisms of the Lie algebra. -/
theorem HopfAlgebra.PreHarishChandraPair.reynolds_lie {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {𝔤 : Type w} [LieRing 𝔤] [LieAlgebra k 𝔤] (P : PreHarishChandraPair k H 𝔤)
    (g : H →ₐ[k] k) (x y : 𝔤) : P.ad.reynolds g.toLinearMap ⁅x, y⁆ =
      ⁅P.ad.reynolds g.toLinearMap x, P.ad.reynolds g.toLinearMap y⁆ :=
  (congrArg (fun z ↦ TensorProduct.rid k 𝔤 (g.toLinearMap.lTensor 𝔤 z))
    (LinearMap.congr_fun P.ad_bracket (x ⊗ₜ y))).trans
    (RightComodule.rid_lTensor_point_map_lift g (LieModule.toEnd k 𝔤 𝔤).toLinearMap _ _)

/-- If `K` is commutative, then it fixes the image of `ι`. -/
theorem HopfAlgebra.HarishChandraPair.coact_ι {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H] {𝔤 : Type w} [LieRing 𝔤] [LieAlgebra k 𝔤]
    (P : HarishChandraPair k H 𝔤) (ξ : epsDerivations k H) : P.ad.coact (P.ι ξ) = P.ι ξ ⊗ₜ 1 :=
  (P.isEquivariant ξ).trans
    (congrArg _ (AdjointComoduleSanity.adjointComodule_cocommutative (k := k) (H := H) _))

/-- The functions on `𝔾ₘ × μ₂`. -/
abbrev SignTorus : Type := AddMonoidAlgebra ℚ (ℤ × ZMod 2)

/-- A tangent vector of `𝔾ₘ × μ₂` at the unit kills the sign character. -/
theorem SignTorus.apply_sign (ξ : epsDerivations ℚ SignTorus) :
    (ξ : SignTorus →ₗ[ℚ] ℚ) (.single (0, 1) 1) = 0 := by
  have h := ξ.2 (.single (0, 1) 1) (.single (0, 1) 1)
  rw [AddMonoidAlgebra.single_mul_single, show ((0, 1) : ℤ × ZMod 2) + (0, 1) = 0 from rfl, one_mul,
    ← AddMonoidAlgebra.one_def, epsDerivations_apply_one ξ.2, AddMonoidAlgebra.counit_single,
    CommSemiring.counit_apply, one_mul, mul_one] at h
  linarith

/-- The group `𝔾ₘ × μ₂` acts on a line through the sign character, and `ι` is an isomorphism. -/
def signPair : PreHarishChandraPair ℚ SignTorus ℚ where
  ad :=
    { coact := (TensorProduct.mk ℚ ℚ SignTorus).flip (.single (0, 1) 1)
      coassoc := LinearMap.ext fun v ↦ by simp
      coact_counit := LinearMap.ext fun v ↦ by simp }
  ad_bracket := TensorProduct.ext' fun x m ↦ by
    simp [LieModule.toModuleHom_apply, Ring.lie_def, mul_comm]
  ι :=
    { toFun := fun ξ ↦ (ξ : SignTorus →ₗ[ℚ] ℚ) (.single (1, 0) 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {ξ η} ↦ by
        have h := congrArg (fun f : WithConv (SignTorus →ₗ[ℚ] ℚ) ↦ f (.single (1, 0) 1))
          ((epsDerivations.toConv_lie ξ η).trans (Ring.lie_def _ _))
        refine h.trans ?_
        rw [show ∀ (a b : WithConv (SignTorus →ₗ[ℚ] ℚ)) x, (a - b) x = a x - b x from
          fun _ _ _ ↦ rfl, LinearMap.convMul_apply, LinearMap.convMul_apply,
          AddMonoidAlgebra.comul_single]
        simp [Ring.lie_def, mul_comm] }
  bracket_ι ξ x := by simp [SignTorus.apply_sign, Ring.lie_def, mul_comm]

/-- There is a tangent vector with `ι ξ = 1`. -/
theorem exists_ι_signPair : ∃ ξ, signPair.ι ξ = 1 := by
  let ξ : SignTorus →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun a : ℤ × ZMod 2 ↦ (a.1 : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have hξ (a : ℤ × ZMod 2) (r : ℚ) : ξ (.single a r) = r * a.1 := by
    simp [ξ, AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
  refine ⟨⟨ξ, fun f g ↦ ?_⟩, (hξ _ _).trans (by simp)⟩
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [add_mul, map_add, hf, hf']; ring
  | single a r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g g' hg hg' => simp only [mul_add, map_add, hg, hg']; ring
    | single b s =>
      rw [AddMonoidAlgebra.single_mul_single, hξ, hξ, hξ]
      simp
      ring

/-- **Equivariance is a condition.** For the disconnected group `𝔾ₘ × μ₂` acting through the sign
character all other properties of a Harish-Chandra pair hold, but `ι` does not commute with `μ₂`. -/
theorem not_isEquivariant_signPair : ¬ signPair.IsEquivariant := by
  intro h
  obtain ⟨ξ, hξ⟩ := exists_ι_signPair
  have h1 := HarishChandraPair.coact_ι ⟨signPair, h⟩ ξ
  change signPair.ι ξ ⊗ₜ[ℚ] (_ : SignTorus) = signPair.ι ξ ⊗ₜ _ at h1
  rw [hξ] at h1
  have h2 := congrArg (TensorProduct.lid ℚ SignTorus) h1
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul] at h2
  exact absurd (AddMonoidAlgebra.single_left_injective one_ne_zero h2) (by decide)

/-- A smooth group acts on a Lie algebra by automorphisms if its points do. -/
theorem RightComodule.isLieEquivariant_of_forall_point {k : Type*} [Field k] [IsAlgClosed k]
    {H : Type*} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {L : Type*} [LieRing L]
    [LieAlgebra k L] {P : RightComodule k H L} (h : ∀ (g : H →ₐ[k] k) (x y : L),
      P.reynolds g.toLinearMap ⁅x, y⁆ = ⁅P.reynolds g.toLinearMap x, P.reynolds g.toLinearMap y⁆) :
    P.IsLieEquivariant P :=
  TensorProduct.ext' fun x y ↦
    RightComodule.coact_bracket_of_forall_point (b := (LieModule.toEnd k L L).toLinearMap) h x y

namespace HopfAlgebra.HarishChandraPair

variable {k : Type u} [Field k] {H B : Type u} [CommRing H] [HopfAlgebra k H] [CommRing B]
  [HopfAlgebra k B] [Algebra.FiniteType k B] (φ : B →ₐc[k] H)

/-- The action of `K` on the Lie algebra of `G` along a homomorphism `K → G`. -/
def adjointAlong : RightComodule k H (PointDerivation k B) :=
  ((adjointComodule k B).restrict φ.toCoalgHom).toRightComodule

/-- A linear form of `K` acts as its image on `G`. -/
theorem reynolds_adjointAlong (f : H →ₗ[k] k) (x : PointDerivation k B) :
    (adjointAlong φ).reynolds f x =
      (adjointComodule k B).toRightComodule.convAction (.toConv (f ∘ₗ φ.toCoalgHom.toLinearMap)) x :=
  congrArg (TensorProduct.rid k (PointDerivation k B))
    (LinearMap.lTensor_comp_apply _ f φ.toCoalgHom.toLinearMap _).symm

/-- A point of `K` acts as its image on `G`. -/
theorem reynolds_adjointAlong_point (g : H →ₐ[k] k) (x : PointDerivation k B) :
    (adjointAlong φ).reynolds g.toLinearMap x =
      PointDerivation.adjoint (g.comp (φ : B →ₐ[k] H)) x := by
  rw [reynolds_adjointAlong, ← convAction_adjointComodule_point]
  rfl

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]

/-- The group `K` acts on the Lie algebra of `G` by automorphisms. -/
theorem isLieEquivariant_adjointAlong : (adjointAlong φ).IsLieEquivariant (adjointAlong φ) :=
  have : Algebra.Smooth k H := smooth_of_charZero
  RightComodule.isLieEquivariant_of_forall_point fun g x y ↦ by
    simp only [reynolds_adjointAlong_point]
    exact PointDerivation.adjoint_bracket _ x y

/-- **The pair of a homomorphism.** For a homomorphism `K → G` of algebraic groups, such as the
inclusion of the fixed points of an involution, `K` and the Lie algebra of `G` are a Harish-Chandra
pair. The group `K` need not be connected. -/
def ofHom : HarishChandraPair k H (PointDerivation k B) where
  ad := adjointAlong φ
  ad_bracket := isLieEquivariant_adjointAlong φ
  ι := (PointDerivation.map φ).comp (epsDerivations.equivPointDerivation k H).toLieHom
  bracket_ι ξ x := (lieAction_adjointComodule _ x).symm.trans (reynolds_adjointAlong φ ξ x).symm
  isEquivariant _ := (LanglandsSpectral.rTensor_map_adjointCoact φ _).symm

end HopfAlgebra.HarishChandraPair

end Equivariance
