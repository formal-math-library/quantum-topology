import Canon.Published3.Frobenius.KnowledgeableImage
import Canon.Lemmas.Links3.Frobenius.ComplexMatrix

/-!
# Tests for images of knowledgeable Frobenius algebras

* The ten structure maps of the image; the image under an identity functor and under a composite.
* The image of the rational `2 × 2` matrices under extension of scalars is the algebra of complex
  matrices: products and traces of rational matrices are kept.
-/

namespace Published3.KnowledgeableFrobenius

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v v' v'' u u' u''

section General

variable {X : Type u} [Category.{v} X] [MonoidalCategory X] [SymmetricCategory X]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [SymmetricCategory V]
  {W : Type u''} [Category.{v''} W] [MonoidalCategory W] [SymmetricCategory W]

/-- The Frobenius structure of the open part of the image: the images of the four structure maps,
composed with the coherence isomorphisms of the functor. -/
theorem map_open (F : X ⥤ V) [F.Braided] (P : KnowledgeableFrobenius X) :
    (map F P).frobA.mul = Functor.LaxMonoidal.μ F P.A P.A ≫ F.map μ[P.A] ∧
      (map F P).frobA.one = Functor.LaxMonoidal.ε F ≫ F.map η[P.A] ∧
      (map F P).frobA.comul = F.map Δ[P.A] ≫ Functor.OplaxMonoidal.δ F P.A P.A ∧
      (map F P).frobA.counit = F.map ε[P.A] ≫ Functor.OplaxMonoidal.η F :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The Frobenius structure of the closed part of the image. -/
theorem map_closed (F : X ⥤ V) [F.Braided] (P : KnowledgeableFrobenius X) :
    (map F P).frobC.mul = Functor.LaxMonoidal.μ F P.C P.C ≫ F.map μ[P.C] ∧
      (map F P).frobC.one = Functor.LaxMonoidal.ε F ≫ F.map η[P.C] ∧
      (map F P).frobC.comul = F.map Δ[P.C] ≫ Functor.OplaxMonoidal.δ F P.C P.C ∧
      (map F P).frobC.counit = F.map ε[P.C] ≫ Functor.OplaxMonoidal.η F :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [SymmetricCategory X] in
/-- A Frobenius structure is determined by its four structure maps. -/
theorem frobeniusObj_ext {Y : X} {F G : FrobeniusObj Y} (h₁ : F.one = G.one) (h₂ : F.mul = G.mul)
    (h₃ : F.counit = G.counit) (h₄ : F.comul = G.comul) : F = G := by
  obtain ⟨⟩ := F
  obtain ⟨⟩ := G
  rename_i a b _ _ c d _ _
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  obtain ⟨⟩ := c
  obtain ⟨⟩ := d
  subst h₁ h₂ h₃ h₄
  rfl

/-- A knowledgeable Frobenius algebra is determined by its objects and its ten structure maps. -/
theorem knowledgeable_ext {P Q : KnowledgeableFrobenius X} (a : P.A = Q.A) (c : P.C = Q.C)
    (hA : HEq P.frobA Q.frobA) (hC : HEq P.frobC Q.frobC) (hι : HEq P.ι Q.ι)
    (hι' : HEq P.ιStar Q.ιStar) : P = Q := by
  cases P
  cases Q
  cases a
  cases c
  cases hA
  cases hC
  cases hι
  cases hι'
  rfl

/-- The image under the identity functor is the algebra itself. -/
theorem map_id (P : KnowledgeableFrobenius X) : map (𝟭 X) P = P :=
  knowledgeable_ext rfl rfl
    (heq_of_eq (frobeniusObj_ext (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
      (Category.comp_id _)))
    (heq_of_eq (frobeniusObj_ext (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
      (Category.comp_id _))) HEq.rfl HEq.rfl

/-- The image under a composite functor is the image of the image. -/
theorem map_comp (F : X ⥤ V) (G : V ⥤ W) [F.Braided] [G.Braided] (P : KnowledgeableFrobenius X) :
    map (F ⋙ G) P = map G (map F P) := by
  have h (Y : X) [FrobeniusObj Y] : FrobeniusObj.map (F ⋙ G) Y =
      @FrobeniusObj.map _ _ _ _ _ _ G _ (F.obj Y) (FrobeniusObj.map F Y) := by
    apply frobeniusObj_ext
    · change Functor.LaxMonoidal.ε (F ⋙ G) ≫ (F ⋙ G).map η[Y] =
        Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map η[Y])
      simp
    · change Functor.LaxMonoidal.μ (F ⋙ G) Y Y ≫ (F ⋙ G).map μ[Y] =
        Functor.LaxMonoidal.μ G (F.obj Y) (F.obj Y) ≫
          G.map (Functor.LaxMonoidal.μ F Y Y ≫ F.map μ[Y])
      simp
    · change (F ⋙ G).map ε[Y] ≫ Functor.OplaxMonoidal.η (F ⋙ G) =
        G.map (F.map ε[Y] ≫ Functor.OplaxMonoidal.η F) ≫ Functor.OplaxMonoidal.η G
      simp
    · change (F ⋙ G).map Δ[Y] ≫ Functor.OplaxMonoidal.δ (F ⋙ G) Y Y =
        G.map (F.map Δ[Y] ≫ Functor.OplaxMonoidal.δ F Y Y) ≫
          Functor.OplaxMonoidal.δ G (F.obj Y) (F.obj Y)
      simp
  exact knowledgeable_ext rfl rfl (heq_of_eq (h P.A)) (heq_of_eq (h P.C)) HEq.rfl HEq.rfl

end General

section BaseChange

open scoped TensorProduct

attribute [local instance] complexBraided

/-- The complex `2 × 2` matrices as the image of the rational ones under extension of scalars. -/
noncomputable abbrev complexMatrices : KnowledgeableFrobenius (ModuleCat.{0} ℂ) :=
  map (ModuleCat.extendScalars (algebraMap ℚ ℂ)) matrixObject

/-- The product of rational matrices is kept, with the order of its factors. -/
theorem complexify_mul (a b : Matrix (Fin 2) (Fin 2) ℚ) :
    complexMatrices.frobA.mul.hom (complexify a ⊗ₜ[ℂ] complexify b) = complexify (a * b) :=
  congrArg ((ModuleCat.extendScalars (algebraMap ℚ ℂ)).map (Frobenius.matrixObj ℚ).mul)
    (μ_complexify a b)

/-- The form of a rational matrix is its trace. -/
theorem complexify_counit (a : Matrix (Fin 2) (Fin 2) ℚ) :
    complexMatrices.frobA.counit.hom (complexify a) = (a.trace : ℂ) := by
  have h : complexMatrices.frobA.counit =
      (ModuleCat.extendScalars (algebraMap ℚ ℂ)).map (Frobenius.matrixObj ℚ).counit ≫
        Functor.OplaxMonoidal.η (ModuleCat.extendScalars (algebraMap ℚ ℂ)) := rfl
  rw [h, ModuleCat.extendScalars_η]
  exact mul_one ((a.trace : ℚ) : ℂ)

end BaseChange

end Published3.KnowledgeableFrobenius
