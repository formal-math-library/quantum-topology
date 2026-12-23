import Canon.Zigzag.Modules
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The twist functors of the zigzag algebra

Tensoring a complex `M` of graded `A_m`-modules with the complex of bimodules
`R_i = (P_i ⊗ₖ ᵢP → A_m)`, with `A_m` in degree zero, gives the mapping cone of the multiplication
`P_i ⊗ₖ e_i M → M`. As `P_i ⊗ₖ e_i -` is exact, this descends to the derived category of finitely
generated graded modules and preserves its bounded objects.

## Main definitions

* `ZigzagAlgebra.twistComplex`: the functor `M ↦ R_i ⊗ M` on complexes.
* `ZigzagAlgebra.BoundedDerived k m`: the bounded derived category `D_m`.
* `ZigzagAlgebra.twist`: the functor `R_i ⊗ -` on `D_m`.
* `ZigzagAlgebra.wordFunctor`: the composite of a family of equivalences along a word.
-/

universe u v w

open CategoryTheory Limits CochainComplex

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

instance : HasDerivedCategory.{u + 1} (ModuleCat k m) :=
  HasDerivedCategory.standard _

/-- The multiplication `P_i ⊗ₖ e_i M → M` on complexes `M`. -/
def complexEvaluation (i : Fin m) :
    (projectiveTensor (k := k) i).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      𝟭 (CochainComplex (ModuleCat k m) ℤ) :=
  NatTrans.mapHomologicalComplex (evaluation i) _ ≫
    (Functor.mapHomologicalComplexIdIso (ModuleCat k m) _).hom

/-- The functor `M ↦ R_i ⊗ M` on complexes: the mapping cone of `P_i ⊗ₖ e_i M → M`, so that `M`
keeps its degrees and `P_i ⊗ₖ e_i M` moves down by one.

See more: khovanov-functor-valued-tangles p.69
See more: khovanov-seidel, Quivers, Floer cohomology, and braid group actions, §2b
Convention: the tensor product of complexes over `A_m` is the total complex, written as a cone. -/
def twistComplex (i : Fin m) :
    CochainComplex (ModuleCat k m) ℤ ⥤ CochainComplex (ModuleCat k m) ℤ where
  obj K := mappingCone ((complexEvaluation i).app K)
  map {K L} f := mappingCone.map _ _
    (((projectiveTensor i).mapHomologicalComplex (ComplexShape.up ℤ)).map f) f
    ((complexEvaluation i).naturality f).symm
  map_id K := by
    simp only [CategoryTheory.Functor.map_id]
    exact mappingCone.map_id _
  map_comp {K L N} f g := by
    simp only [Functor.map_comp]
    exact mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- The twist of a quasi-isomorphism becomes invertible in the derived category. -/
theorem isInvertedBy_twistComplex (i : Fin m) :
    (HomologicalComplex.quasiIso (ModuleCat k m) (ComplexShape.up ℤ)).IsInvertedBy
      (twistComplex (k := k) i ⋙ DerivedCategory.Q) := fun K L f hf => by
  have : QuasiIso f := hf
  have h₁ : IsIso (DerivedCategory.Q.map
      (((projectiveTensor i).mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat k m) _).2 inferInstance
  have h₂ : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat k m) _).2 this
  exact Pretriangulated.isIso₃_of_isIso₁₂
    (DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap ((complexEvaluation i).app K)
      ((complexEvaluation i).app L)
      (((projectiveTensor i).mapHomologicalComplex (ComplexShape.up ℤ)).map f) f
      ((complexEvaluation i).naturality f).symm))
    (DerivedCategory.mappingCone_triangle_distinguished _)
    (DerivedCategory.mappingCone_triangle_distinguished _) h₁ h₂

/-- The functor `R_i ⊗ -` on the derived category. -/
def twistDerived (i : Fin m) :
    DerivedCategory (ModuleCat k m) ⥤ DerivedCategory (ModuleCat k m) :=
  Localization.lift (twistComplex (k := k) i ⋙ DerivedCategory.Q) (isInvertedBy_twistComplex i)
    (DerivedCategory.Q (C := ModuleCat k m))

/-- `R_i ⊗ -` on the derived category is given by `R_i ⊗ -` on complexes. -/
def twistDerivedFactors (i : Fin m) :
    DerivedCategory.Q ⋙ twistDerived (k := k) i ≅ twistComplex i ⋙ DerivedCategory.Q :=
  Localization.fac _ _ _

/-- The twist of a bounded object is bounded. -/
theorem bounded_twistDerived (i : Fin m) (X : DerivedCategory (ModuleCat k m))
    (hX : DerivedCategory.TStructure.t.bounded X) :
    DerivedCategory.TStructure.t.bounded ((twistDerived i).obj X) := by
  obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := hX
  obtain ⟨K, _, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE_of_isLE X a b
  refine ObjectProperty.prop_of_iso _
    ((twistDerived i).mapIso e ≪≫ (twistDerivedFactors i).app K).symm ?_
  have hge : (mappingCone ((complexEvaluation i).app K)).IsStrictlyGE (a - 1) := by
    rw [isStrictlyGE_iff]
    intro n hn
    rw [mappingCone.isZero_X_iff]
    exact ⟨(projectiveTensor i).map_isZero (K.isZero_of_isStrictlyGE a _ (by lia)),
      K.isZero_of_isStrictlyGE a _ (by lia)⟩
  have hle : (mappingCone ((complexEvaluation i).app K)).IsStrictlyLE b := by
    rw [isStrictlyLE_iff]
    intro n hn
    rw [mappingCone.isZero_X_iff]
    exact ⟨(projectiveTensor i).map_isZero (K.isZero_of_isStrictlyLE b _ (by lia)),
      K.isZero_of_isStrictlyLE b _ (by lia)⟩
  exact ⟨⟨a - 1, ⟨⟨_, Iso.refl _, hge⟩⟩⟩, ⟨b, ⟨⟨_, Iso.refl _, hle⟩⟩⟩⟩

variable (k m) in
/-- The bounded derived category `D_m` of finitely generated graded left `A_m`-modules.

See more: khovanov-functor-valued-tangles p.69
Convention: it is the full subcategory of bounded objects of the derived category. -/
abbrev BoundedDerived : Type (u + 1) :=
  DerivedCategory.Bounded (ModuleCat k m)

/-- The object of the derived category underlying an object of `D_m`. -/
def BoundedDerived.toDerived (X : BoundedDerived k m) : DerivedCategory (ModuleCat k m) :=
  X.obj

/-- The functor `R_i ⊗ -` on the bounded derived category `D_m`, where `R_i` is the complex
`P_i ⊗ₖ ᵢP → A_m` with the multiplication as differential and `A_m` in degree zero.

See more: khovanov-functor-valued-tangles p.69
See more: khovanov-seidel, Quivers, Floer cohomology, and braid group actions, §2b
Convention: no derived tensor product is needed, as `R_i` consists of bimodules flat on the right. -/
def twist (i : Fin m) : BoundedDerived k m ⥤ BoundedDerived k m :=
  ObjectProperty.lift _ (DerivedCategory.Bounded.ι ⋙ twistDerived i)
    fun X => bounded_twistDerived i X.obj X.2

/-- The composite of a family of self-equivalences along a word in the letters `0, …, n - 1` and
their inverses: the functor attached to a word in the generators of a group acting on a category.

See more: khovanov-functor-valued-tangles p.69
See more: khovanov-seidel, Quivers, Floer cohomology, and braid group actions, §2b
Convention: the first letter is applied last, so that the concatenation `w ++ w'` acts as `w` after `w'`; the flag `true` marks a letter and `false` its inverse. -/
def wordFunctor {C : Type v} [Category.{w} C] {n : ℕ} (e : Fin n → (C ≌ C)) :
    List (Fin n × Bool) → C ⥤ C
  | [] => 𝟭 C
  | x :: l => wordFunctor e l ⋙ if x.2 then (e x.1).functor else (e x.1).inverse

end ZigzagAlgebra
