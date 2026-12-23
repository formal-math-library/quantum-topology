import Canon.TensorCat.FRS.MoritaEquivalence
import Canon.TensorCat.RightModule.LeftAction
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.CategoryTheory.Monoidal.TensorOver
import Canon.Lemmas.TensorCat.FRS.Bridge
import Canon.Lemmas.TensorCat.FRS.ColumnRow
import Canon.Lemmas.TensorCat.FRS.TwistedProduct
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for Morita equivalence by bimodules

The algebra is the unit for the tensor product over itself and over the unit object the tensor
product is that of the category.  Over a Δ-separable Frobenius algebra it is the image of a
projector.  When `⊗` preserves coequalisers it exists, is unique and is associative, and Morita
equivalent algebras have equivalent module categories.  The equivalence is reflexive, symmetric
and, in that case, transitive; the matrix algebra is equivalent to the ground field, by columns and
rows; the zero algebra and the product of two fields are not.
-/

namespace TensorCat.MoritaEquivalenceSanity

universe v u

open CategoryTheory MonoidalCategory MonObj Limits
open scoped TensorProduct

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B M N X : C} [MonObj A] [MonObj B]

/-- A bimodule is its own tensor product with the algebra over that algebra, by the action. -/
theorem self_isTensorOver (Q : BimoduleStructure A B N) :
    (BimoduleStructure.self A).IsTensorOver Q Q Q.actLeft where
  condition := by
    change μ[A] ▷ N ≫ Q.actLeft = _
    rw [Q.mul_actLeft, Category.assoc]
  isCoequalizer := ⟨Cofork.IsColimit.mk _ (fun s => (λ_ N).inv ≫ η[A] ▷ N ≫ s.π)
    (fun s => by
      have h : μ[A] ▷ N ≫ s.π = ((α_ A A N).hom ≫ A ◁ Q.actLeft) ≫ s.π := s.condition
      change Q.actLeft ≫ (λ_ N).inv ≫ η[A] ▷ N ≫ s.π = s.π
      have h' : A ◁ Q.actLeft ≫ s.π = (α_ A A N).inv ≫ μ[A] ▷ N ≫ s.π := by
        rw [h, Category.assoc, Iso.inv_hom_id_assoc]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, h', whiskerRight_tensor]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, MonObj.one_mul]
      simp)
    (fun s m hm => by
      change Q.actLeft ≫ m = s.π at hm
      rw [← hm, reassoc_of% Q.one_actLeft, Iso.inv_hom_id_assoc])⟩
  left_compat := by
    change A ◁ Q.actLeft ≫ Q.actLeft = (α_ A A N).inv ≫ μ[A] ▷ N ≫ Q.actLeft
    rw [Q.mul_actLeft, Iso.inv_hom_id_assoc]
  right_compat := Q.actLeft_actRight

/-- Every algebra is Morita equivalent to itself. -/
theorem isBimoduleMoritaEquivalent_refl (A : C) [MonObj A] : IsBimoduleMoritaEquivalent A A :=
  ⟨A, A, BimoduleStructure.self A, BimoduleStructure.self A,
    ⟨_, self_isTensorOver (BimoduleStructure.self A)⟩,
    ⟨_, self_isTensorOver (BimoduleStructure.self A)⟩⟩

/-- Morita equivalence is symmetric. -/
theorem isBimoduleMoritaEquivalent_symm (h : IsBimoduleMoritaEquivalent A B) :
    IsBimoduleMoritaEquivalent B A :=
  let ⟨M, N, P, Q, h1, h2⟩ := h
  ⟨N, M, Q, P, h2, h1⟩

/-- Over the unit object the tensor product is the one of the category. -/
theorem isIso_of_isTensorOver_unit (P : BimoduleStructure A (𝟙_ C) M)
    (Q : BimoduleStructure (𝟙_ C) B N) (R : BimoduleStructure A B X) {π : M ⊗ N ⟶ X}
    (h : P.IsTensorOver Q R π) : IsIso π := by
  have h1 := P.actRight_one
  have h2 := Q.one_actLeft
  simp only [MonObj.one_def, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
    Category.id_comp] at h1 h2
  have heq : P.actRight ▷ N = (α_ M (𝟙_ C) N).hom ≫ M ◁ Q.actLeft := by
    rw [h1, h2, MonoidalCategory.triangle]
  obtain ⟨hc⟩ := h.isCoequalizer
  let d : Cofork (P.actRight ▷ N) ((α_ M (𝟙_ C) N).hom ≫ M ◁ Q.actLeft) :=
    Cofork.ofπ (𝟙 _) (by simp [heq])
  exact ⟨Cofork.IsColimit.desc hc d.π d.condition, Cofork.IsColimit.π_desc' hc _ _,
    Cofork.IsColimit.hom_ext hc (by
      rw [Cofork.π_ofπ, ← Category.assoc]
      erw [Cofork.IsColimit.π_desc' hc d.π d.condition]
      simp [d])⟩

/-- A zero algebra is not Morita equivalent to the unit object, unless that is zero. -/
theorem not_isBimoduleMoritaEquivalent_of_isZero [Preadditive C] [MonoidalPreadditive C]
    (hA : IsZero A) (h1 : ¬ IsZero (𝟙_ C)) : ¬ IsBimoduleMoritaEquivalent A (𝟙_ C) := by
  rintro ⟨M, N, P, Q, -, π, hπ⟩
  have hM : 𝟙 M = 0 := by
    have hη : η[A] = 0 := hA.eq_of_tgt _ _
    rw [← cancel_epi (λ_ M).hom, Category.comp_id, ← P.one_actLeft, hη]
    simp
  have hπ0 : π = 0 := by
    rw [← Category.id_comp π, ← MonoidalCategory.whiskerLeft_id, hM]
    simp
  obtain ⟨hc⟩ := hπ.isCoequalizer
  refine h1 ((IsZero.iff_id_eq_zero _).2 (Cofork.IsColimit.hom_ext hc ?_))
  simp [hπ0]

end General

section Relative

open ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B A' M N X : C} [MonObj A]
  [MonObj A']

/-- A bimodule is its own tensor product with the algebra on the right, by the action. -/
theorem isTensorOver_self [MonObj B] (P : BimoduleStructure A B M) :
    P.IsTensorOver (BimoduleStructure.self B) P P.actRight where
  condition := by
    change P.actRight ▷ B ≫ P.actRight = ((α_ M B B).hom ≫ M ◁ μ[B]) ≫ P.actRight
    rw [Category.assoc, P.actRight_mul, Iso.hom_inv_id_assoc]
  isCoequalizer := ⟨Cofork.IsColimit.mk _ (fun s => (ρ_ M).inv ≫ M ◁ η[B] ≫ s.π)
    (fun s => by
      have h : P.actRight ▷ B ≫ s.π = ((α_ M B B).hom ≫ M ◁ μ[B]) ≫ s.π := s.condition
      rw [Category.assoc] at h
      change P.actRight ≫ (ρ_ M).inv ≫ M ◁ η[B] ≫ s.π = s.π
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h,
        associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        MonObj.mul_one]
      simp)
    fun s m hm => by
      change P.actRight ≫ m = s.π at hm
      rw [← hm, reassoc_of% P.actRight_one, Iso.inv_hom_id_assoc]⟩
  left_compat := by
    rw [P.actLeft_actRight, Iso.inv_hom_id_assoc]
  right_compat := by
    change P.actRight ▷ B ≫ P.actRight = (α_ M B B).hom ≫ M ◁ μ[B] ≫ P.actRight
    rw [P.actRight_mul, Iso.hom_inv_id_assoc]

section Projector
variable [FrobeniusObj B]

/-- The map `M ⟶ M ⊗ B` that the copairing `η ≫ Δ` and the right action give. -/
def coact (P : BimoduleStructure A B M) : M ⟶ M ⊗ B :=
  (ρ_ M).inv ≫ M ◁ (η[B] ≫ Δ[B]) ≫ (α_ M B B).inv ≫ P.actRight ▷ B

/-- The idempotent on `M ⊗ N` whose image is the tensor product over a Δ-separable Frobenius
algebra: the copairing of `B`, acting to the left on `N` and to the right on `M`. -/
def projector (P : BimoduleStructure A B M) (Q : BimoduleStructure B A' N) : M ⊗ N ⟶ M ⊗ N :=
  coact P ▷ N ≫ (α_ M B N).hom ≫ M ◁ Q.actLeft

/-- The map to `M ⊗ B` is a section of the action. -/
theorem coact_actRight (P : BimoduleStructure A B M) (hB : Δ[B] ≫ μ[B] = 𝟙 B) :
    coact P ≫ P.actRight = 𝟙 M := by
  calc _ = (ρ_ M).inv ≫ M ◁ (η[B] ≫ Δ[B]) ≫ ((α_ M B B).inv ≫ P.actRight ▷ B ≫ P.actRight) := by
        simp only [coact, Category.assoc]
    _ = _ := by
      rw [← P.actRight_mul, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hB,
        Category.comp_id, P.actRight_one, Iso.inv_hom_id]

/-- The map to `M ⊗ B` is linear for the right actions. -/
theorem actRight_coact (P : BimoduleStructure A B M) :
    P.actRight ≫ coact P = coact P ▷ B ≫ (α_ M B B).hom ≫ M ◁ μ[B] := by
  have h1 : (ρ_ B).inv ≫ B ◁ (η[B] ≫ Δ[B]) ≫ (α_ B B B).inv ≫ μ[B] ▷ B = Δ[B] := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, ← FrobeniusObj.mul_comul',
      ← Category.assoc (B ◁ η[B]), MonObj.mul_one, Iso.inv_hom_id_assoc]
  have h2 : (λ_ B).inv ≫ (η[B] ≫ Δ[B]) ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] = Δ[B] := by
    rw [comp_whiskerRight_assoc, ← FrobeniusObj.mul_comul,
      ← Category.assoc (η[B] ▷ B), MonObj.one_mul, Iso.inv_hom_id_assoc]
  calc _ = M ◁ ((ρ_ B).inv ≫ B ◁ (η[B] ≫ Δ[B]) ≫ (α_ B B B).inv) ≫ (α_ M (B ⊗ B) B).inv ≫
          ((α_ M B B).inv ≫ P.actRight ▷ B ≫ P.actRight) ▷ B := by
        simp only [coact]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
        monoidal
    _ = M ◁ ((ρ_ B).inv ≫ B ◁ (η[B] ≫ Δ[B]) ≫ (α_ B B B).inv ≫ μ[B] ▷ B) ≫
          (α_ M B B).inv ≫ P.actRight ▷ B := by
        rw [← P.actRight_mul]
        monoidal
    _ = M ◁ ((λ_ B).inv ≫ (η[B] ≫ Δ[B]) ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B]) ≫
          (α_ M B B).inv ≫ P.actRight ▷ B := by rw [h1, h2]
    _ = (M ◁ ((λ_ B).inv ≫ (η[B] ≫ Δ[B]) ▷ B ≫ (α_ B B B).hom) ≫
          (α_ M B (B ⊗ B)).inv) ≫ ((M ⊗ B) ◁ μ[B] ≫ P.actRight ▷ B) := by
        monoidal
    _ = (M ◁ ((λ_ B).inv ≫ (η[B] ≫ Δ[B]) ▷ B ≫ (α_ B B B).hom) ≫
          (α_ M B (B ⊗ B)).inv) ≫ (P.actRight ▷ (B ⊗ B) ≫ M ◁ μ[B]) := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [coact]
        monoidal

/-- The projector coequalises the two inner actions. -/
theorem projector_balanced (P : BimoduleStructure A B M) (Q : BimoduleStructure B A' N) :
    P.actRight ▷ N ≫ projector P Q = ((α_ M B N).hom ≫ M ◁ Q.actLeft) ≫ projector P Q := by
  calc _ = (P.actRight ≫ coact P) ▷ N ≫ (α_ M B N).hom ≫ M ◁ Q.actLeft := by
        simp only [projector, comp_whiskerRight, Category.assoc]
    _ = (coact P ▷ B) ▷ N ≫ 𝟙 _ ⊗≫ M ◁ (μ[B] ▷ N ≫ Q.actLeft) := by
        rw [actRight_coact]; monoidal
    _ = 𝟙 _ ⊗≫ (coact P ▷ (B ⊗ N) ≫ (M ⊗ B) ◁ Q.actLeft) ⊗≫ M ◁ Q.actLeft ⊗≫ 𝟙 _ := by
        rw [Q.mul_actLeft]; monoidal
    _ = _ := by
        rw [← whisker_exchange]; simp only [projector]; monoidal

/-- A map that coequalises the inner actions does not see the projector. -/
theorem projector_comp (P : BimoduleStructure A B M) (Q : BimoduleStructure B A' N)
    (hB : Δ[B] ≫ μ[B] = 𝟙 B) {Z : C} (f : M ⊗ N ⟶ Z)
    (hf : P.actRight ▷ N ≫ f = ((α_ M B N).hom ≫ M ◁ Q.actLeft) ≫ f) :
    projector P Q ≫ f = f := by
  simp only [Category.assoc] at hf
  simp only [projector, Category.assoc]
  rw [← hf, ← comp_whiskerRight_assoc, coact_actRight P hB, id_whiskerRight, Category.id_comp]

/-- Over a Δ-separable Frobenius algebra the tensor product is the image of the projector: a
splitting of it, with the outer actions carried along. -/
theorem isTensorOver_iff_projector (P : BimoduleStructure A B M) (Q : BimoduleStructure B A' N)
    (R : BimoduleStructure A A' X) (π : M ⊗ N ⟶ X) (hB : Δ[B] ≫ μ[B] = 𝟙 B) :
    P.IsTensorOver Q R π ↔ (∃ ι : X ⟶ M ⊗ N, π ≫ ι = projector P Q ∧ ι ≫ π = 𝟙 X) ∧
      (A ◁ π ≫ R.actLeft = (α_ A M N).inv ≫ P.actLeft ▷ N ≫ π) ∧
      (π ▷ A' ≫ R.actRight = (α_ M N A').hom ≫ M ◁ Q.actRight ≫ π) := by
  constructor
  · intro h
    obtain ⟨hc⟩ := h.isCoequalizer
    refine ⟨⟨Cofork.IsColimit.desc hc (projector P Q) (projector_balanced P Q),
      Cofork.IsColimit.π_desc' hc _ _, Cofork.IsColimit.hom_ext hc ?_⟩,
      h.left_compat, h.right_compat⟩
    change π ≫ _ ≫ π = π ≫ 𝟙 X
    erw [Cofork.IsColimit.π_desc'_assoc hc, Category.comp_id, projector_comp P Q hB π h.condition]
  · rintro ⟨⟨ι, h1, h2⟩, hl, hr⟩
    have hπ : π = projector P Q ≫ π := by rw [← h1, Category.assoc, h2, Category.comp_id]
    have hcond : P.actRight ▷ N ≫ π = ((α_ M B N).hom ≫ M ◁ Q.actLeft) ≫ π := by
      rw [hπ, ← Category.assoc, projector_balanced]; simp only [Category.assoc]
    refine ⟨hcond,
      ⟨Cofork.IsColimit.mk _ (fun s => ι ≫ s.π) (fun s => ?_) (fun s m hm => ?_)⟩, hl, hr⟩
    · change π ≫ ι ≫ s.π = s.π
      rw [← Category.assoc, h1, projector_comp P Q hB s.π s.condition]
    · change π ≫ m = s.π at hm
      rw [← hm, reassoc_of% h2]

end Projector

/-- The underlying cocone is a tensor product over the middle algebra in the sense of
`MonoidalCategory.TensorOver`. -/
theorem tensorOver_of_isTensorOver [MonObj B] {P : BimoduleStructure A B M}
    {Q : BimoduleStructure B A' N} {R : BimoduleStructure A A' X} {π : M ⊗ N ⟶ X}
    (h : P.IsTensorOver Q R π) :
    ∃ T : MonoidalCategory.TensorOver P.actRight Q.actLeft, ∃ e : T.pt = X,
      T.π ≫ eqToHom e = π := by
  obtain ⟨hc⟩ := h.isCoequalizer
  exact ⟨{ pt := X, π := π, condition := h.condition.trans (Category.assoc _ _ _)
           existsUnique_desc := fun f hf =>
             Cofork.IsColimit.existsUnique hc f (hf.trans (Category.assoc _ _ _).symm) }, rfl,
    Category.comp_id _⟩

/-- Such a cocone with compatible outer actions is a tensor product of bimodules. -/
theorem isTensorOver_of_tensorOver [MonObj B] {P : BimoduleStructure A B M}
    {Q : BimoduleStructure B A' N} (T : MonoidalCategory.TensorOver P.actRight Q.actLeft)
    (R : BimoduleStructure A A' T.pt)
    (hl : A ◁ T.π ≫ R.actLeft = (α_ A M N).inv ≫ P.actLeft ▷ N ≫ T.π)
    (hr : T.π ▷ A' ≫ R.actRight = (α_ M N A').hom ≫ M ◁ Q.actRight ≫ T.π) :
    P.IsTensorOver Q R T.π :=
  ⟨T.condition.trans (Category.assoc _ _ _).symm,
    ⟨Cofork.IsColimit.ofExistsUnique fun s =>
      T.existsUnique_desc s.π (s.condition.trans (Category.assoc _ _ _))⟩, hl, hr⟩


/-- A right module as a bimodule over the unit and the algebra. -/
def toBimodRight (A : C) [MonObj A] : RightMod A ⥤ Bimod (Mon.mk (𝟙_ C)) (Mon.mk A) where
  obj M :=
    { X := M.X
      actLeft := (λ_ M.X).hom
      actRight := M.act
      actRight_one := M.act_one
      right_assoc := M.act_mul
      one_actLeft := by simp
      left_assoc := by simp
      middle_assoc := by
        change (λ_ M.X).hom ▷ A ≫ M.act = (α_ (𝟙_ C) M.X A).hom ≫ 𝟙_ C ◁ M.act ≫ (λ_ M.X).hom
        simp }
  map f := { hom := f.1, left_act_hom := (leftUnitor_naturality f.1).symm, right_act_hom := f.2 }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

/-- A bimodule over the unit and an algebra as a right module. -/
def ofBimodRight (A : C) [MonObj A] : Bimod (Mon.mk (𝟙_ C)) (Mon.mk A) ⥤ RightMod A where
  obj M := { X := M.X, act := M.actRight, act_one := M.actRight_one, act_mul := M.right_assoc }
  map f := ⟨f.hom, f.right_act_hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A bimodule over the unit has only the unitor as left action. -/
def ofBimodRightIso (A : C) [MonObj A] (M : Bimod (Mon.mk (𝟙_ C)) (Mon.mk A)) :
    (toBimodRight A).obj ((ofBimodRight A).obj M) ≅ M :=
  Bimod.isoOfIso (Iso.refl M.X) (by
    have h : 𝟙 (𝟙_ C) ▷ M.X ≫ M.actLeft = (λ_ M.X).hom := M.one_actLeft
    rw [id_whiskerRight, Category.id_comp] at h
    change (λ_ M.X).hom ≫ 𝟙 M.X = 𝟙_ C ◁ 𝟙 M.X ≫ M.actLeft
    rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, h]) (by
    change M.actRight ≫ 𝟙 M.X = 𝟙 M.X ▷ A ≫ M.actRight
    rw [Category.comp_id, id_whiskerRight, Category.id_comp])

/-- That identification is natural. -/
theorem ofBimodRightIso_natural (A : C) [MonObj A] {M N : Bimod (Mon.mk (𝟙_ C)) (Mon.mk A)}
    (f : M ⟶ N) : (toBimodRight A).map ((ofBimodRight A).map f) ≫ (ofBimodRightIso A N).hom =
      (ofBimodRightIso A M).hom ≫ f := by
  refine Bimod.hom_ext _ _ ?_
  exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm

/-- Right modules are the bimodules over the unit and the algebra. -/
def rightModEquiv (A : C) [MonObj A] : RightMod A ≌ Bimod (Mon.mk (𝟙_ C)) (Mon.mk A) :=
  CategoryTheory.Equivalence.mk (toBimodRight A) (ofBimodRight A)
    (NatIso.ofComponents (fun M => Iso.refl M) fun f => by
      exact (Category.comp_id f).trans (Category.id_comp f).symm)
    (NatIso.ofComponents (ofBimodRightIso A) (ofBimodRightIso_natural A))

section Preserved
variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The bimodule structure of a bimodule object. -/
def ofBimod {R S : Mon C} (P : Bimod R S) : BimoduleStructure R.X S.X P.X where
  actLeft := P.actLeft
  actRight := P.actRight
  one_actLeft := P.one_actLeft
  mul_actLeft := P.left_assoc
  actRight_one := P.actRight_one
  actRight_mul := P.right_assoc
  actLeft_actRight := P.middle_assoc

/-- A bimodule isomorphic to Mathlib's tensor product of bimodules is a tensor product. -/
theorem exists_isTensorOver_of_iso [MonObj B] (P : BimoduleStructure A B M)
    (Q : BimoduleStructure B A' N) {R : BimoduleStructure A A' X}
    (e : P.toBimodObj.tensorBimod Q.toBimodObj ≅ R.toBimodObj) :
    ∃ π : M ⊗ N ⟶ X, P.IsTensorOver Q R π := by
  let π₀ : M ⊗ N ⟶ coequalizer (P.actRight ▷ N) ((α_ M B N).hom ≫ M ◁ Q.actLeft) :=
    coequalizer.π _ _
  let f : coequalizer (P.actRight ▷ N) ((α_ M B N).hom ≫ M ◁ Q.actLeft) ≅ X :=
    ⟨e.hom.hom, e.inv.hom, congrArg Bimod.Hom.hom e.hom_inv_id, congrArg Bimod.Hom.hom e.inv_hom_id⟩
  have hcond : P.actRight ▷ N ≫ π₀ = ((α_ M B N).hom ≫ M ◁ Q.actLeft) ≫ π₀ :=
    coequalizer.condition _ _
  have hl : A ◁ f.hom ≫ R.actLeft = (P.toBimodObj.tensorBimod Q.toBimodObj).actLeft ≫ f.hom :=
    e.hom.left_act_hom.symm
  have hr : f.hom ▷ A' ≫ R.actRight = (P.toBimodObj.tensorBimod Q.toBimodObj).actRight ≫ f.hom :=
    e.hom.right_act_hom.symm
  refine ⟨π₀ ≫ f.hom, by simp only [← Category.assoc]; rw [hcond], ⟨?_⟩,
    ?_, ?_⟩
  · exact Cofork.IsColimit.mk _
      (fun s => f.inv ≫ coequalizer.desc s.π s.condition)
      (fun s => by
        change (π₀ ≫ f.hom) ≫ f.inv ≫ coequalizer.desc s.π s.condition = s.π
        rw [Category.assoc, f.hom_inv_id_assoc]
        exact coequalizer.π_desc _ _)
      (fun s m hm => by
        change (π₀ ≫ f.hom) ≫ m = s.π at hm
        rw [Iso.eq_inv_comp]
        refine coequalizer.hom_ext ?_
        rw [coequalizer.π_desc]
        exact (Category.assoc _ _ _).symm.trans hm)
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hl]
    exact Bimod.whiskerLeft_tensorπ_actLeft_assoc P.toBimodObj Q.toBimodObj _
  · rw [comp_whiskerRight_assoc, hr]
    exact Bimod.tensorπ_whiskerRight_actRight_assoc P.toBimodObj Q.toBimodObj _

/-- When `⊗` preserves coequalisers every pair of bimodules has a tensor product. -/
theorem exists_isTensorOver [MonObj B] (P : BimoduleStructure A B M)
    (Q : BimoduleStructure B A' N) :
    ∃ (X : C) (R : BimoduleStructure A A' X) (π : M ⊗ N ⟶ X), P.IsTensorOver Q R π :=
  ⟨_, ofBimod (P.toBimodObj.tensorBimod Q.toBimodObj),
    exists_isTensorOver_of_iso P Q (Iso.refl _)⟩

/-- The bimodules that are tensor products are those isomorphic to Mathlib's one; so the tensor
product is unique up to isomorphism of bimodules. -/
theorem exists_isTensorOver_iff [MonObj B] (P : BimoduleStructure A B M)
    (Q : BimoduleStructure B A' N) (R : BimoduleStructure A A' X) :
    (∃ π : M ⊗ N ⟶ X, P.IsTensorOver Q R π) ↔
      Nonempty (P.toBimodObj.tensorBimod Q.toBimodObj ≅ R.toBimodObj) :=
  ⟨fun ⟨_, h⟩ => BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver h,
    fun ⟨e⟩ => exists_isTensorOver_of_iso P Q e⟩

omit [HasCoequalizers C] in
/-- When `⊗` preserves coequalisers the outer actions are determined by the projection. -/
theorem isTensorOver_actions_unique [MonObj B] {P : BimoduleStructure A B M}
    {Q : BimoduleStructure B A' N} {R R' : BimoduleStructure A A' X} {π : M ⊗ N ⟶ X}
    (h : P.IsTensorOver Q R π) (h' : P.IsTensorOver Q R' π) :
    R.actLeft = R'.actLeft ∧ R.actRight = R'.actRight := by
  obtain ⟨hc⟩ := h.isCoequalizer
  exact ⟨Cofork.IsColimit.hom_ext (isColimitCoforkMapOfIsColimit (tensorLeft A) h.condition hc)
      (h.left_compat.trans h'.left_compat.symm),
    Cofork.IsColimit.hom_ext (isColimitCoforkMapOfIsColimit (tensorRight A') h.condition hc)
      (h.right_compat.trans h'.right_compat.symm)⟩

/-- An isomorphism tensored on the right with a bimodule. -/
noncomputable def whiskerRightIso {R S T : Mon C} {P P' : Bimod R S} (e : P ≅ P') (Q : Bimod S T) :
    P.tensorBimod Q ≅ P'.tensorBimod Q where
  hom := Bimod.whiskerRight e.hom Q
  inv := Bimod.whiskerRight e.inv Q
  hom_inv_id := by rw [← Bimod.comp_whiskerRight_bimod, e.hom_inv_id, Bimod.id_whiskerRight_bimod]
  inv_hom_id := by rw [← Bimod.comp_whiskerRight_bimod, e.inv_hom_id, Bimod.id_whiskerRight_bimod]

/-- An isomorphism tensored on the left with a bimodule. -/
noncomputable def whiskerLeftIso {R S T : Mon C} (P : Bimod R S) {Q Q' : Bimod S T} (e : Q ≅ Q') :
    P.tensorBimod Q ≅ P.tensorBimod Q' where
  hom := Bimod.whiskerLeft P e.hom
  inv := Bimod.whiskerLeft P e.inv
  hom_inv_id := by rw [← Bimod.whiskerLeft_comp_bimod, e.hom_inv_id, Bimod.whiskerLeft_id_bimod]
  inv_hom_id := by rw [← Bimod.whiskerLeft_comp_bimod, e.inv_hom_id, Bimod.whiskerLeft_id_bimod]

/-- The tensor product over algebras is associative. -/
theorem isTensorOver_assoc {D L U V W Z : C} [MonObj B] [MonObj D]
    {P : BimoduleStructure A B M} {Q : BimoduleStructure B A' N} {S : BimoduleStructure A' D L}
    {PQ : BimoduleStructure A A' U} {QS : BimoduleStructure B D V}
    {R₁ : BimoduleStructure A D W} {R₂ : BimoduleStructure A D Z}
    {π₁ : M ⊗ N ⟶ U} {π₂ : N ⊗ L ⟶ V} {π₃ : U ⊗ L ⟶ W} {π₄ : M ⊗ V ⟶ Z}
    (h₁ : P.IsTensorOver Q PQ π₁) (h₂ : Q.IsTensorOver S QS π₂)
    (h₃ : PQ.IsTensorOver S R₁ π₃) (h₄ : P.IsTensorOver QS R₂ π₄) :
    Nonempty (R₁.toBimodObj ≅ R₂.toBimodObj) := by
  obtain ⟨e₁⟩ := BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver h₁
  obtain ⟨e₂⟩ := BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver h₂
  obtain ⟨e₃⟩ := BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver h₃
  obtain ⟨e₄⟩ := BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver h₄
  exact ⟨e₃.symm ≪≫ (whiskerRightIso e₁ _).symm ≪≫ Bimod.associatorBimod _ _ _ ≪≫
    whiskerLeftIso _ e₂ ≪≫ e₄⟩


/-- When `⊗` preserves coequalisers, algebras are Morita equivalent exactly when some bimodule
between them is invertible in the bicategory of algebras and bimodules. -/
theorem isBimoduleMoritaEquivalent_iff [MonObj B] :
    IsBimoduleMoritaEquivalent A B ↔ ∃ (M : Bimod (Mon.mk A) (Mon.mk B))
      (N : Bimod (Mon.mk B) (Mon.mk A)),
      Nonempty (M.tensorBimod N ≅ Bimod.regular (Mon.mk A)) ∧
      Nonempty (N.tensorBimod M ≅ Bimod.regular (Mon.mk B)) := by
  constructor
  · rintro ⟨M, N, P, Q, h1, h2⟩
    exact ⟨P.toBimodObj, Q.toBimodObj, (exists_isTensorOver_iff P Q _).1 h1,
      (exists_isTensorOver_iff Q P _).1 h2⟩
  · rintro ⟨M, N, h1, h2⟩
    exact ⟨M.X, N.X, ofBimod M, ofBimod N, (exists_isTensorOver_iff _ _ _).2 h1,
      (exists_isTensorOver_iff _ _ _).2 h2⟩

/-- Then Morita equivalence is transitive. -/
theorem isBimoduleMoritaEquivalent_trans {D : C} [MonObj B] [MonObj D]
    (h : IsBimoduleMoritaEquivalent A B) (h' : IsBimoduleMoritaEquivalent B D) :
    IsBimoduleMoritaEquivalent A D := by
  obtain ⟨M, N, ⟨e⟩, ⟨f⟩⟩ := isBimoduleMoritaEquivalent_iff.1 h
  obtain ⟨M', N', ⟨e'⟩, ⟨f'⟩⟩ := isBimoduleMoritaEquivalent_iff.1 h'
  exact isBimoduleMoritaEquivalent_iff.2 ⟨M.tensorBimod M', N'.tensorBimod N,
    ⟨Bimod.associatorBimod _ _ _ ≪≫ whiskerLeftIso M ((Bimod.associatorBimod _ _ _).symm ≪≫
      whiskerRightIso e' N ≪≫ Bimod.leftUnitorBimod N) ≪≫ e⟩,
    ⟨Bimod.associatorBimod _ _ _ ≪≫ whiskerLeftIso N' ((Bimod.associatorBimod _ _ _).symm ≪≫
      whiskerRightIso f M' ≪≫ Bimod.leftUnitorBimod M') ≪≫ f'⟩⟩

/-- An object as a bimodule over the unit. -/
def unitStructure (c : C) : BimoduleStructure (𝟙_ C) (𝟙_ C) c where
  actLeft := (λ_ c).hom
  actRight := (ρ_ c).hom
  one_actLeft := by simp
  mul_actLeft := by simp only [MonObj.mul_def]; monoidal
  actRight_one := by simp
  actRight_mul := by simp only [MonObj.mul_def]; monoidal
  actLeft_actRight := by monoidal

/-- Tensoring a right module with an object is the tensor product over the unit with it. -/
theorem nonempty_tensorLeft_iso [MonObj B] (c : C) (W : RightMod B) :
    Nonempty ((unitStructure c).toBimodObj.tensorBimod ((toBimodRight B).obj W) ≅
      (toBimodRight B).obj (RightMod.tensorLeftObj c W)) := by
  have h : (unitStructure c).IsTensorOver (ofBimod ((toBimodRight B).obj W))
      (ofBimod ((toBimodRight B).obj (RightMod.tensorLeftObj c W))) (𝟙 (c ⊗ W.X)) :=
    { condition := by
        change (ρ_ c).hom ▷ W.X ≫ 𝟙 _ = ((α_ c (𝟙_ C) W.X).hom ≫ c ◁ (λ_ W.X).hom) ≫ 𝟙 _
        rw [MonoidalCategory.triangle]
      isCoequalizer := ⟨Cofork.IsColimit.mk _ (fun s => s.π) (fun s => Category.id_comp _)
        fun s m hm => (Category.id_comp m).symm.trans hm⟩
      left_compat := by
        change 𝟙_ C ◁ 𝟙 (c ⊗ W.X) ≫ (λ_ (c ⊗ W.X)).hom =
          (α_ (𝟙_ C) c W.X).inv ≫ (λ_ c).hom ▷ W.X ≫ 𝟙 _
        simp
      right_compat := by
        change 𝟙 (c ⊗ W.X) ▷ B ≫ (α_ c W.X B).hom ≫ c ◁ W.act =
          (α_ c W.X B).hom ≫ c ◁ W.act ≫ 𝟙 _
        simp }
  exact BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver h

/-- Morita equivalent algebras have equivalent categories of right modules, by an equivalence
that commutes with tensoring by objects from the left. -/
theorem exists_equivalence_rightMod [MonObj B] (h : IsBimoduleMoritaEquivalent A B) :
    ∃ G : RightMod A ≌ RightMod B, ∀ (c : C) (W : RightMod A),
      Nonempty (G.functor.obj (RightMod.tensorLeftObj c W) ≅
        RightMod.tensorLeftObj c (G.functor.obj W)) := by
  obtain ⟨M, N, ⟨e⟩, ⟨f⟩⟩ := isBimoduleMoritaEquivalent_iff.1 h
  let _ : Bicategory (Mon C) := Bimod.monBicategory
  let G : Bimod (Mon.mk (𝟙_ C)) (Mon.mk A) ≌ Bimod (Mon.mk (𝟙_ C)) (Mon.mk B) :=
    CategoryTheory.Equivalence.mk (Bicategory.postcomp (B := Mon C) _ M)
      (Bicategory.postcomp (B := Mon C) _ N)
      ((Bicategory.rightUnitorNatIso (B := Mon C) _ _).symm ≪≫
        (Bicategory.postcomposing (B := Mon C) _ _ _).mapIso e.symm ≪≫
        (Bicategory.associatorNatIsoLeft (B := Mon C) _ M N).symm)
      ((Bicategory.associatorNatIsoLeft (B := Mon C) _ N M) ≪≫
        (Bicategory.postcomposing (B := Mon C) _ _ _).mapIso f ≪≫
        Bicategory.rightUnitorNatIso (B := Mon C) _ _)
  refine ⟨(rightModEquiv A).trans (G.trans (rightModEquiv B).symm), fun c W => ?_⟩
  let V : Bimod (Mon.mk (𝟙_ C)) (Mon.mk B) := ((toBimodRight A).obj W).tensorBimod M
  obtain ⟨i₁⟩ := nonempty_tensorLeft_iso c W
  obtain ⟨i₂⟩ := nonempty_tensorLeft_iso c ((ofBimodRight B).obj V)
  exact ⟨(ofBimodRight B).mapIso (whiskerRightIso i₁.symm M ≪≫ Bimod.associatorBimod _ _ _ ≪≫
      whiskerLeftIso _ (ofBimodRightIso B V).symm ≪≫ i₂) ≪≫
    ((rightModEquiv B).unitIso.app _).symm⟩

end Preserved
end Relative

section FiniteDimensional

open FGModuleCat

attribute [local instance] matrixFrobenius

/-- The outer product exhibits the matrices as the tensor product of columns and rows over the
field. -/
theorem column_isTensorOver :
    columnBimodule.IsTensorOver rowBimodule (BimoduleStructure.self mat) outerHom := by
  have hsplit : outerHom ≫ splitHom = 𝟙 _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (TensorProduct.ext' fun c r => by
      change ∑ i, (Pi.single i (1 : ℚ) : Fin 2 → ℚ) ⊗ₜ[ℚ]
        (Matrix.vecMulVec (show Fin 2 → ℚ from c) r) i = c ⊗ₜ[ℚ] r
      calc _ = ∑ i, ((show Fin 2 → ℚ from c) i • Pi.single i (1 : ℚ)) ⊗ₜ[ℚ] r := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [TensorProduct.smul_tmul]; rfl
        _ = _ := by
            rw [← TensorProduct.sum_tmul, ← pi_eq_sum_univ']))
  have hsplit' : splitHom ≫ outerHom = 𝟙 _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext fun E => by
      change outerHom.hom.hom (∑ i, (Pi.single i (1 : ℚ) : Fin 2 → ℚ) ⊗ₜ[ℚ]
        (show Matrix (Fin 2) (Fin 2) ℚ from E) i) = E
      rw [map_sum]
      refine (Finset.sum_congr rfl fun i _ =>
        outerHom_tmul _ ((show Matrix (Fin 2) (Fin 2) ℚ from E) i)).trans ?_
      refine Matrix.ext fun a b => ?_
      rw [Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp [Matrix.vecMulVec]))
  have cond : columnBimodule.actRight ▷ pairs ≫ outerHom =
      ((α_ pairs (𝟙_ _) pairs).hom ≫ pairs ◁ rowBimodule.actLeft) ≫ outerHom := by
    change (ρ_ pairs).hom ▷ pairs ≫ outerHom =
      ((α_ pairs (𝟙_ _) pairs).hom ≫ pairs ◁ (λ_ pairs).hom) ≫ outerHom
    rw [MonoidalCategory.triangle]
  exact
    { condition := cond
      isCoequalizer := ⟨Cofork.IsColimit.mk _ (fun s => splitHom ≫ s.π)
        (fun s => by
          change outerHom ≫ splitHom ≫ s.π = s.π
          rw [reassoc_of% hsplit])
        (fun s m hm => by
          change outerHom ≫ m = s.π at hm
          rw [← hm, reassoc_of% hsplit'])⟩
      left_compat := hom_ext₃' fun a c r =>
        Matrix.mul_vecMulVec (show Matrix (Fin 2) (Fin 2) ℚ from a) c r
      right_compat := hom_ext₃ fun c r a =>
        Matrix.vecMulVec_mul c r (show Matrix (Fin 2) (Fin 2) ℚ from a) }

/-- A map that is balanced over the matrices factors through the dot product. -/
theorem dotHom_secHom_comp {W : FGModuleCat.{0} ℚ}
    (g : (pairs ⊗ pairs : FGModuleCat ℚ) ⟶ W)
    (hg : ∀ (r c : Fin 2 → ℚ) (E : Matrix (Fin 2) (Fin 2) ℚ),
      g.hom.hom (Matrix.vecMul r E ⊗ₜ[ℚ] c) = g.hom.hom (r ⊗ₜ[ℚ] E.mulVec c)) :
    dotHom ≫ secHom ≫ g = g := by
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun r c => ?_))
  let e : Fin 2 → ℚ := Pi.single 0 1
  let E : Matrix (Fin 2) (Fin 2) ℚ := Matrix.vecMulVec e r
  have hl : Matrix.vecMul e E = r := by
    funext j; simp [E, e, Matrix.vecMul, dotProduct, Matrix.vecMulVec]
  have hr : E.mulVec c = dotProduct r c • e := by
    funext i; fin_cases i <;>
      simp [E, e, Matrix.mulVec, dotProduct, Matrix.vecMulVec, Fin.sum_univ_two]
  change g.hom.hom (dotProduct r c • (e ⊗ₜ[ℚ] e)) = g.hom.hom (r ⊗ₜ[ℚ] c)
  conv_rhs => rw [← hl, hg, hr, TensorProduct.tmul_smul]

/-- The chosen section splits the dot product. -/
theorem secHom_comp_dotHom : secHom ≫ dotHom = 𝟙 _ :=
  ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring (by
    change dotHom.hom.hom ((1 : ℚ) • ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ]
      (Pi.single 0 1 : Fin 2 → ℚ))) = (1 : ℚ)
    rw [one_smul, dotHom_tmul]
    simp)))

/-- The dot product is balanced over the matrices. -/
theorem row_condition :
    rowBimodule.actRight ▷ pairs ≫ dotHom =
      ((α_ pairs mat pairs).hom ≫ pairs ◁ columnBimodule.actLeft) ≫ dotHom :=
  hom_ext₃ fun r E c => (Matrix.dotProduct_mulVec r (show Matrix (Fin 2) (Fin 2) ℚ from E) c).symm

/-- The dot product exhibits the field as the tensor product of rows and columns over the
matrices. -/
theorem row_isTensorOver :
    rowBimodule.IsTensorOver columnBimodule
      (BimoduleStructure.self (𝟙_ (FGModuleCat.{0} ℚ))) dotHom where
  condition := row_condition
  isCoequalizer := ⟨Cofork.IsColimit.mk _ (fun s => secHom ≫ s.π)
    (fun s => dotHom_secHom_comp s.π fun r c E =>
      congrArg (fun f => f.hom.hom ((r ⊗ₜ[ℚ] E) ⊗ₜ[ℚ] c)) s.condition)
    (fun s m hm => by
      change dotHom ≫ m = s.π at hm
      rw [← hm, reassoc_of% secHom_comp_dotHom])⟩
  left_compat := by
    change 𝟙_ _ ◁ dotHom ≫ (λ_ (𝟙_ _)).hom =
      (α_ _ pairs pairs).inv ≫ (λ_ pairs).hom ▷ pairs ≫ dotHom
    rw [leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc]
  right_compat := by
    change dotHom ▷ 𝟙_ _ ≫ (λ_ (𝟙_ _)).hom =
      (α_ pairs pairs _).hom ≫ pairs ◁ (ρ_ pairs).hom ≫ dotHom
    rw [unitors_equal, rightUnitor_naturality, rightUnitor_tensor_hom, Category.assoc]

/-- The rational matrices are Morita equivalent to the field, by columns and rows. -/
theorem matrix_isBimoduleMoritaEquivalent :
    IsBimoduleMoritaEquivalent mat (𝟙_ (FGModuleCat.{0} ℚ)) :=
  ⟨pairs, pairs, columnBimodule, rowBimodule, ⟨outerHom, column_isTensorOver⟩,
    dotHom, row_isTensorOver⟩

/-- The equivalence is coarser than isomorphism: the matrices are not isomorphic to the field. -/
theorem matrix_not_iso_unit : IsEmpty (mat ≅ 𝟙_ (FGModuleCat.{0} ℚ)) := by
  refine ⟨fun e => ?_⟩
  have h : Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = Module.finrank ℚ ℚ :=
    (isoToLinearEquiv e).finrank_eq
  simp [Module.finrank_matrix] at h

end FiniteDimensional

section NonExamples

open FGModuleCat

/-- The zero algebra is not Morita equivalent to the field. -/
theorem zero_not_isBimoduleMoritaEquivalent :
    ¬ @IsBimoduleMoritaEquivalent _ _ _ (of ℚ (Fin 0 → ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))
      (weightedFrobenius ℚ (Fin.elim0 : Fin 0 → ℚˣ)).toMonObj _ := by
  refine @not_isBimoduleMoritaEquivalent_of_isZero _ _ _ _ (weightedFrobenius ℚ _).toMonObj _ _
    ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (LinearMap.ext fun x => funext fun i => i.elim0)))) fun h => ?_
  have h1 := congrArg (fun f => f.hom.hom (1 : ℚ)) ((IsZero.iff_id_eq_zero _).1 h)
  exact one_ne_zero (α := ℚ) h1

/-- The field is not Morita equivalent to the zero algebra. -/
theorem unit_not_isBimoduleMoritaEquivalent_zero :
    ¬ @IsBimoduleMoritaEquivalent _ _ _ (𝟙_ (FGModuleCat.{0} ℚ)) (of ℚ (Fin 0 → ℚ)) _
      (weightedFrobenius ℚ (Fin.elim0 : Fin 0 → ℚˣ)).toMonObj :=
  fun h => zero_not_isBimoduleMoritaEquivalent
    (@isBimoduleMoritaEquivalent_symm _ _ _ _ _ _
      (weightedFrobenius ℚ (Fin.elim0 : Fin 0 → ℚˣ)).toMonObj h)

attribute [local instance] productFrobenius

/-- The product of two copies of the field is not Morita equivalent to the field. -/
theorem product_not_isBimoduleMoritaEquivalent :
    ¬ IsBimoduleMoritaEquivalent pairs (𝟙_ (FGModuleCat.{0} ℚ)) := by
  rintro ⟨M, N, P, Q, ⟨π, h⟩, -⟩
  have := isIso_of_isTensorOver_unit P Q _ h
  have hdim : Module.finrank ℚ M.obj * Module.finrank ℚ N.obj = 2 := by
    rw [← Module.finrank_tensorProduct]
    exact (isoToLinearEquiv (asIso π)).finrank_eq.trans (Module.finrank_fin_fun ℚ)
  let e : Fin 2 → ℚ := Pi.single 0 1
  have key : ∀ (c : ℚ) (F : pairs ⟶ pairs), (∀ b : Fin 2 → ℚ, F.hom.hom b = b * e) →
      π ≫ F = c • π → False := by
    intro c F hF hc
    have h1 : F = c • 𝟙 _ := by rw [← cancel_epi π, hc]; simp
    have h2 : (1 : Fin 2 → ℚ) * e = c • (1 : Fin 2 → ℚ) :=
      (hF 1).symm.trans (congrArg (fun f => f.hom.hom (1 : Fin 2 → ℚ)) h1)
    have h3 := congrFun h2 0
    have h4 := congrFun h2 1
    simp [e] at h3 h4
    rw [← h3] at h4
    exact zero_ne_one h4
  let F : pairs ⟶ pairs := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.mulRight ℚ e))
  rcases (Nat.dvd_prime Nat.prime_two).1 (Dvd.intro _ hdim) with hM | hM
  · obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 hM
    obtain ⟨c, hc⟩ := hv (P.actLeft.hom.hom (e ⊗ₜ[ℚ] v))
    refine key c F (fun b => rfl) (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (TensorProduct.ext' fun m n => ?_)))
    obtain ⟨d, rfl⟩ := hv m
    have h1 : (e * (show Fin 2 → ℚ from π.hom.hom ((d • v) ⊗ₜ[ℚ] n)) : Fin 2 → ℚ) =
        π.hom.hom (P.actLeft.hom.hom (e ⊗ₜ[ℚ] (d • v)) ⊗ₜ[ℚ] n) :=
      congrArg (fun f => f.hom.hom (e ⊗ₜ[ℚ] ((d • v) ⊗ₜ[ℚ] n))) h.left_compat
    change (show Fin 2 → ℚ from π.hom.hom ((d • v) ⊗ₜ[ℚ] n)) * e =
      c • π.hom.hom ((d • v) ⊗ₜ[ℚ] n)
    rw [_root_.mul_comm]
    refine h1.trans ?_
    rw [TensorProduct.tmul_smul, map_smul, ← hc, smul_comm, ← TensorProduct.smul_tmul', map_smul]
  · have hN : Module.finrank ℚ N.obj = 1 := by rw [hM] at hdim; omega
    obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 hN
    obtain ⟨c, hc⟩ := hv (Q.actRight.hom.hom (v ⊗ₜ[ℚ] e))
    refine key c F (fun b => rfl) (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (TensorProduct.ext' fun m n => ?_)))
    obtain ⟨d, rfl⟩ := hv n
    have h1 : ((show Fin 2 → ℚ from π.hom.hom (m ⊗ₜ[ℚ] (d • v))) * e : Fin 2 → ℚ) =
        π.hom.hom (m ⊗ₜ[ℚ] Q.actRight.hom.hom ((d • v) ⊗ₜ[ℚ] e)) :=
      congrArg (fun f => f.hom.hom ((m ⊗ₜ[ℚ] (d • v)) ⊗ₜ[ℚ] e)) h.right_compat
    refine h1.trans ?_
    change _ = c • π.hom.hom (m ⊗ₜ[ℚ] (d • v))
    rw [← TensorProduct.smul_tmul', map_smul, ← hc, smul_comm, TensorProduct.tmul_smul, map_smul]

/-- The multiplication commutes with neither twisted action, so it does not exhibit the twisted
bimodules as the tensor square of the algebra over itself. -/
theorem twisted_not_isTensorOver :
    ¬ (BimoduleStructure.self pairs).IsTensorOver (BimoduleStructure.self pairs) twistedLeft
        μ[pairs] ∧
      ¬ (BimoduleStructure.self pairs).IsTensorOver (BimoduleStructure.self pairs) twistedRight
        μ[pairs] := by
  let e : Fin 2 → ℚ := Pi.single 0 1
  constructor <;> intro h
  · have h1 : (e ∘ Equiv.swap 0 1) * (1 * 1) = (e * 1) * 1 :=
      congrArg (fun f => f.hom.hom (e ⊗ₜ[ℚ] ((1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : Fin 2 → ℚ))))
        h.left_compat
    simpa [e] using congrFun h1 0
  · have h1 : (1 * 1) * (e ∘ Equiv.swap 0 1) = 1 * (1 * e) :=
      congrArg (fun f => f.hom.hom (((1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : Fin 2 → ℚ)) ⊗ₜ[ℚ] e))
        h.right_compat
    simpa [e] using congrFun h1 0

end NonExamples

end TensorCat.MoritaEquivalenceSanity
