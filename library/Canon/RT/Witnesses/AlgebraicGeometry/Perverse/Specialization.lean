import Canon.AlgebraicGeometry.Perverse.Specialization
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Topology.LocallyConstant.Algebra

universe u

open CategoryTheory Limits Pretriangulated Opposite AlgebraicGeometry

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Specialization

variable {X : Scheme.{u}} {A : Type*} [Category A] [Preadditive A] [HasBinaryBiproducts A]

lemma coneMap_eq_id {K L : CochainComplex A ℤ} (φ : K ⟶ L) (a : K ⟶ K) (b : L ⟶ L)
    (comm : φ ≫ b = a ≫ φ) (ha : a = 𝟙 K) (hb : b = 𝟙 L) :
    CochainComplex.mappingCone.map φ φ a b comm = 𝟙 _ := by
  subst ha hb
  exact CochainComplex.mappingCone.map_id φ

lemma coneMap_eq_comp {K₁ L₁ K₂ L₂ K₃ L₃ : CochainComplex A ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (φ₃ : K₃ ⟶ L₃) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (a' : K₂ ⟶ K₃) (b' : L₂ ⟶ L₃) (a'' : K₁ ⟶ K₃)
    (b'' : L₁ ⟶ L₃) (comm : φ₁ ≫ b = a ≫ φ₂) (comm' : φ₂ ≫ b' = a' ≫ φ₃)
    (comm'' : φ₁ ≫ b'' = a'' ≫ φ₃) (ha : a'' = a ≫ a') (hb : b'' = b ≫ b') :
    CochainComplex.mappingCone.map φ₁ φ₃ a'' b'' comm'' =
      CochainComplex.mappingCone.map φ₁ φ₂ a b comm ≫
        CochainComplex.mappingCone.map φ₂ φ₃ a' b' comm' := by
  subst ha hb
  exact CochainComplex.mappingCone.map_comp φ₁ φ₂ φ₃ a b comm a' b' comm'

variable [HasZeroObject A]

omit [HasBinaryBiproducts A] [HasZeroObject A] in
lemma coneComm (F : (Over X)ᵒᵖ ⥤ CochainComplex A ℤ) {P Q : (Arrow (Over X))ᵒᵖ} (f : P ⟶ Q) :
    F.map P.unop.hom.op ≫ F.map f.unop.left.op = F.map f.unop.right.op ≫ F.map Q.unop.hom.op := by
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp]
  exact congrArg (fun g => F.map g.op) f.unop.w

/-- The mapping-cone triangles `F(T'') ⟶ F(T') ⟶ cone ⟶` of the restrictions of a cochain-level
cohomology theory `F`, functorial in maps of pairs `T' ⟶ T''` over `X`. -/
def coneTriangles (F : (Over X)ᵒᵖ ⥤ CochainComplex A ℤ) :
    (Arrow (Over X))ᵒᵖ ⥤ Triangle (CochainComplex A ℤ) where
  obj P := CochainComplex.mappingCone.triangle (F.map P.unop.hom.op)
  map f := CochainComplex.mappingCone.triangleMap _ _ (F.map f.unop.right.op)
    (F.map f.unop.left.op) (coneComm F f)
  map_id P := by
    refine Triangle.hom_ext _ _ (by simp; rfl) (by simp; rfl) ?_
    dsimp only [Pretriangulated.id_hom₃, CochainComplex.mappingCone.triangleMap_hom₃]
    apply coneMap_eq_id <;> simp
  map_comp _ _ := by
    refine Triangle.hom_ext _ _ (by simp; rfl) (by simp; rfl) ?_
    dsimp only [Pretriangulated.comp_hom₃, CochainComplex.mappingCone.triangleMap_hom₃]
    exact coneMap_eq_comp _ _ _ _ _ _ _ _ _ (coneComm F _) (coneComm F _) (coneComm F _)
      (by rw [← F.map_comp, ← op_comp]; rfl) (by rw [← F.map_comp, ← op_comp]; rfl)

/-- The triangles `RΓ(T'' mod T') ⟶ RΓ(T'') ⟶ RΓ(T') ⟶` in the homotopy category: inverse
rotations of the mapping-cone triangles. -/
def relTriangles (F : (Over X)ᵒᵖ ⥤ CochainComplex A ℤ) :
    (Arrow (Over X))ᵒᵖ ⥤ Triangle (HomotopyCategory A (ComplexShape.up ℤ)) :=
  coneTriangles F ⋙ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).mapTriangle ⋙
    Pretriangulated.invRotate _

/-- Relative cohomology (Weil II (4.3.4)) of a cochain-level cohomology theory `F` on schemes
over `X` vanishing on the empty scheme: `RΓ(T'' mod T')` is the mapping cocone of the
restriction `F(T'') ⟶ F(T')`. -/
def ofCochainFunctor (F : (Over X)ᵒᵖ ⥤ CochainComplex A ℤ)
    (hF : ∀ (T : Over X) [IsEmpty T.left], IsZero (F.obj (op T))) :
    X.RelativeCohomology (HomotopyCategory A (ComplexShape.up ℤ)) where
  abs := F ⋙ HomotopyCategory.quotient A (ComplexShape.up ℤ)
  rel := relTriangles F ⋙ Triangle.π₁
  toAbs := Functor.whiskerLeft (relTriangles F) Triangle.π₁Toπ₂
  δ := Functor.whiskerLeft (relTriangles F) Triangle.π₃Toπ₁
  distinguished P := inv_rot_of_distTriang _
    (HomotopyCategory.mappingCone_triangleh_distinguished (F.map P.unop.hom.op))
  isZero_abs T _ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_isZero (hF T)

variable (X) in
/-- Degree-zero cohomology with constant coefficients `ℤ`: `H⁰(T, ℤ)` is the group of locally
constant functions `T → ℤ`, contravariant by pull-back. -/
def h0 : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (LocallyConstant T.unop.left ℤ)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.left.base.hom)

lemma isZero_h0 (T : Over X) [IsEmpty T.left] : IsZero ((h0 X).obj (op T)) :=
  have : Subsingleton (LocallyConstant T.left ℤ) :=
    ⟨fun _ _ => LocallyConstant.ext fun x => isEmptyElim x⟩
  AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (LocallyConstant T.left ℤ))

/-- `H⁰(X, ℤ) ≠ 0` for a nonempty scheme `X`: the constant function `1`. -/
lemma not_isZero_h0 [Nonempty X] : ¬ IsZero ((h0 X).obj (op (Over.mk (𝟙 X)))) := fun h => by
  have := (AddCommGrpCat.isZero_iff_subsingleton.1 h).elim
    (LocallyConstant.const _ (1 : ℤ)) 0
  obtain ⟨x⟩ := ‹Nonempty X›
  exact one_ne_zero (congrArg (fun g : LocallyConstant X ℤ => g x) this)

variable (X) in
/-- Relative cohomology with constant coefficients `ℤ` in degree `0` on schemes over `X`:
`RΓ(T, ℤ) = H⁰(T, ℤ)[0]` in the homotopy category of complexes of abelian groups, and
`RΓ(T'' mod T', ℤ)` the mapping cocone of the restriction `H⁰(T'', ℤ) ⟶ H⁰(T', ℤ)`. -/
def constantH0 : X.RelativeCohomology (HomotopyCategory AddCommGrpCat.{u} (ComplexShape.up ℤ)) :=
  ofCochainFunctor (h0 X ⋙ HomologicalComplex.single _ _ 0) fun T _ =>
    (HomologicalComplex.single _ _ 0).map_isZero (isZero_h0 T)

/-- Deligne's relative cohomology (Weil II (4.3.4)) over `X = Spec ℤ` with constant coefficients
`ℤ` (degree-zero truncation `H⁰(T, ℤ)` of `RΓ(T, ℤ)`), valued in `K(Ab)`.
Catalogue: rt-con-specialization-morphism-relative-cohomology-geometric-point. -/
def relativeCohomologySpecZ :
    (Spec (CommRingCat.of ℤ)).RelativeCohomology
      (HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)) :=
  constantH0 _

end RT.Witnesses.AlgebraicGeometry.Perverse.Specialization
