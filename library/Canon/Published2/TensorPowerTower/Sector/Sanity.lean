/-
Tests for the sector of an object on the limit algebra.
-/
import Canon.Lemmas.Links2.TensorPowerTower.Regular
import Canon.Lemmas.Links2.TensorPowerTower.SectorLevel
import Canon.Published2.Sector.Class.Sanity
import Canon.Published2.TensorPowerTower.Sector

/-!
# Tests for the sector of an object on the limit algebra

All frames of an object give the same sector.  The sector of the unit object is that of the
identity.  For the sum of all lines in the graded Hilbert spaces the amplimorphisms of the lines
translate the projections.
-/

namespace Published2.TensorPowerTower.SectorTest

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped Matrix

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A c : C}

/-- The matrix of an endomorphism of the sequence `A^{⊗n} ⊗ c` for two families of morphisms. -/
private def entries {ι κ : Type} (f : ι → (powers A ⟶ (Limit.tensorRight c).obj (powers A)))
    (g : κ → (powers A ⟶ (Limit.tensorRight c).obj (powers A)))
    (y : (Limit.tensorRight c).obj (powers A) ⟶ (Limit.tensorRight c).obj (powers A)) :
    Matrix κ ι (LimitAlgebra A) :=
  Matrix.of fun a b => f b ≫ y ≫ dagger (g a)

private theorem entries_mul {ι κ μ : Type} [Fintype κ]
    (f : ι → (powers A ⟶ (Limit.tensorRight c).obj (powers A)))
    {g : κ → (powers A ⟶ (Limit.tensorRight c).obj (powers A))} (hg : DaggerFrame.IsFrame g)
    (h : μ → (powers A ⟶ (Limit.tensorRight c).obj (powers A)))
    (y z : (Limit.tensorRight c).obj (powers A) ⟶ (Limit.tensorRight c).obj (powers A)) :
    entries g h z * entries f g y = entries f h (y ≫ z) := by
  ext a b
  have e := congrArg (fun r => f b ≫ y ≫ r ≫ z ≫ dagger (h a)) hg
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp, Category.assoc] at e
  change ∑ k, (f b ≫ y ≫ dagger (g k)) ≫ g k ≫ z ≫ dagger (h a) = f b ≫ (y ≫ z) ≫ dagger (h a)
  simpa only [Category.assoc] using e

private theorem conjTranspose_entries {ι κ : Type}
    (f : ι → (powers A ⟶ (Limit.tensorRight c).obj (powers A)))
    (g : κ → (powers A ⟶ (Limit.tensorRight c).obj (powers A))) :
    (entries f g (𝟙 _))ᴴ = entries g f (𝟙 _) := by
  ext a b
  change dagger (f a ≫ 𝟙 _ ≫ dagger (g b)) = g b ≫ 𝟙 _ ≫ dagger (f a)
  rw [Category.id_comp, Category.id_comp, dagger_comp, dagger_dagger]

/-- For two frames of an object the matrix of the inner products is a partial isometry that
intertwines the two amplimorphisms and is invertible on their supports. -/
theorem exists_intertwiner {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → (powers A ⟶ (Limit.tensorRight c).obj (powers A))}
    {g : κ → (powers A ⟶ (Limit.tensorRight c).obj (powers A))}
    (hf : DaggerFrame.IsFrame f) (hg : DaggerFrame.IsFrame g) :
    ∃ w ∈ AmplifiedEnd.intertwiners (⟨ι, frameHom f hf⟩ : AmplifiedEnd ℂ (LimitAlgebra A))
        ⟨κ, frameHom g hg⟩,
      wᴴ * w = frameHom f hf 1 ∧ w * wᴴ = frameHom g hg 1 := by
  have h1 : (Limit.tensorRight c).map (𝟙 (powers A)) = 𝟙 _ := (Limit.tensorRight c).map_id _
  refine ⟨entries f g (𝟙 _), ⟨fun x => ?_, ?_⟩, ?_, ?_⟩
  · refine (entries_mul f hf g _ _).trans (Eq.trans ?_ (entries_mul f hg g _ _).symm)
    rw [Category.comp_id, Category.id_comp]
  · refine (entries_mul f hg g _ _).trans ?_
    rw [Category.id_comp]
    exact congrArg _ h1
  · rw [conjTranspose_entries, entries_mul f hg f, Category.id_comp, ← h1]
    rfl
  · rw [conjTranspose_entries, entries_mul g hf g, Category.id_comp, ← h1]
    rfl

/-- **Independence of the frame.**  All frames of an object give the same sector. -/
theorem sector_eq_sector {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → (powers A ⟶ (Limit.tensorRight c).obj (powers A))}
    {g : κ → (powers A ⟶ (Limit.tensorRight c).obj (powers A))}
    (hf : DaggerFrame.IsFrame f) (hg : DaggerFrame.IsFrame g) : sector f hf = sector g hg :=
  Quot.sound (exists_intertwiner hf hg)

/-- **The unit object.**  For a suitable frame with one member the amplimorphism of the unit object
is the identity. -/
theorem exists_frameHom_unit (A : C) :
    ∃ (f : Unit → (powers A ⟶ (Limit.tensorRight (𝟙_ C)).obj (powers A)))
      (hf : DaggerFrame.IsFrame f), ∀ x, frameHom f hf x = Matrix.of fun _ _ => x := by
  let f : powers A ⟶ (Limit.tensorRight (𝟙_ C)).obj (powers A) :=
    ObjectProperty.homMk (StableSystem.Hom.mk (R := ℂ)
      ⟨fun n => (ρ_ (BraidRep.tensorPow A n)).inv, 0, fun n _ _ _ => by
        change A ◁ (ρ_ _).inv ≫ (α_ A _ (𝟙_ C)).inv ≫ 𝟙 _ ▷ 𝟙_ C = 𝟙 _ ≫ (ρ_ (A ⊗ _)).inv
        simp⟩)
  refine ⟨fun _ => f, ?_, ?_⟩
  · refine (Fintype.sum_unique _).trans (ObjectProperty.hom_ext _ <|
      StableSystem.Hom.mk_eq_mk.2 ⟨0, fun n _ => ?_⟩)
    change dagger (ρ_ _).inv ≫ (ρ_ _).inv = 𝟙 _
    rw [IsUnitaryFusion.dagger_rightUnitor_inv, Iso.hom_inv_id]
  · rintro ⟨⟨x⟩⟩
    ext a b
    refine ObjectProperty.hom_ext _ <| StableSystem.Hom.mk_eq_mk.2 ⟨0, fun n _ => ?_⟩
    change (ρ_ _).inv ≫ x.1 n ▷ 𝟙_ C ≫ dagger (ρ_ _).inv = x.1 n
    rw [IsUnitaryFusion.dagger_rightUnitor_inv]
    simp

/-- The sector of the unit object is that of the identity of the limit algebra. -/
theorem exists_sector_unit (A : C) :
    ∃ (f : Unit → (powers A ⟶ (Limit.tensorRight (𝟙_ C)).obj (powers A)))
      (hf : DaggerFrame.IsFrame f), ∀ (σ : StarAmplifiedEnd (LimitAlgebra A)) [Unique σ.index],
      (∀ x, σ.toHom x default default = x) → sector f hf = Quot.mk _ σ := by
  obtain ⟨f, hf, h⟩ := exists_frameHom_unit A
  refine ⟨f, hf, fun σ _ hσ => Quot.sound ?_⟩
  let ρ : StarAmplifiedEnd (LimitAlgebra A) :=
    { index := Unit
      toHom := (frameHom f hf).toNonUnitalAlgHom
      map_star := map_star (frameHom f hf) }
  have : Unique ρ.index := inferInstanceAs (Unique Unit)
  exact (SectorSanity.equivalent_iff_of_unique (ρ := ρ) (φ := StarAlgHom.id ℂ _)
    (ψ := StarAlgHom.id ℂ _) (fun x => congrFun (congrFun (h x) _) _) hσ).2
    ⟨1, one_mem _, fun x => by simp⟩

end General

/-- **The amplimorphisms of lines.**  In the Hilbert spaces graded by a finite group, on the limit
algebra of the sum of all lines, the line of degree `h` takes the projection onto the line of degree
`g` to the projection onto the line of degree `g * h`. -/
theorem frameHom_line {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (ω : groupCohomology.mulCocycles₃ G ℂˣ) [VecG.IsUnitaryCocycle ω] (g h : G) :
    frameHom _ (isFrame_levelFamily (Regular.isFrame_shift ω h))
        (LimitAlgebra.ofLevel 1 (Regular.proj ω g)) () () =
      LimitAlgebra.ofLevel 1 (Regular.proj ω (g * h)) :=
  (frameHom_ofLevel (Regular.isFrame_shift ω h) _ _ _).trans (congrArg _ (Regular.shift_comp ω g h))

end Published2.TensorPowerTower.SectorTest
