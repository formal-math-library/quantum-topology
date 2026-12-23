/-
Local modules over a commutative algebra as a full monoidal subcategory of its right modules.
-/
import Canon.Published.LocalModule.Inclusion
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.RightModule.Monoidal

/-!
# Local modules as a full monoidal subcategory of right modules

Let `A` be an algebra in a braided monoidal category. The inclusion of the local modules over `A`
into the right modules over `A` is full and faithful. If `A` is commutative and the tensor product
`⊗_A` exists, then `A` itself is a local module, the tensor product over `A` of local modules is
local, and the inclusion is strict monoidal.

* `Published.LocalModule.inclusionFullyFaithful A` gives the inverse bijections on morphisms.
* `Published.LocalModule.inclusionMonoidal A` is the strict monoidal structure: its comparison
  isomorphisms are identities.
-/

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Published.LocalModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The local modules over `A` are a *full subcategory* of the right modules: the inclusion is full
and faithful, because every morphism of right modules between two local modules is a morphism of
local modules.

See more: dmno-witt-group-non p.13
See more: kirillov-ostrik-ade p.8
Convention: `A` is any algebra in a braided monoidal category; the sources take a commutative algebra in a fusion category. -/
def inclusionFullyFaithful (A : C) [MonObj A] : (inclusion A).FullyFaithful where
  preimage f := ⟨f.1, f.2⟩

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {A : C} [MonObj A] [IsCommMonObj A]

/-- The inclusion carries the associator of local modules to that of right modules. -/
theorem inclusion_map_associator (M N K : LocalMod A) :
    (inclusion A).map (α_ M N K).hom =
      (α_ ((inclusion A).obj M) ((inclusion A).obj N) ((inclusion A).obj K)).hom := by
  apply RightMod.hom_ext
  have e : Epi (LocalMod.tensorπ M N ▷ K.X ≫ LocalMod.tensorπ (M ⊗ N) K) := inferInstance
  refine e.left_cancellation _ _ ((Category.assoc _ _ _).trans
    ((LocalMod.tensorπ_associator M N K).trans (Eq.symm ?_)))
  exact (Category.assoc _ _ _).trans (RightMod.tensorπ_associator ((inclusion A).obj M)
    ((inclusion A).obj N) ((inclusion A).obj K))

/-- The inclusion carries the left unitor of local modules to that of right modules. -/
theorem inclusion_map_leftUnitor (M : LocalMod A) :
    (inclusion A).map (λ_ M).hom = (λ_ ((inclusion A).obj M)).hom := by
  apply RightMod.hom_ext
  have e : Epi (LocalMod.tensorπ (𝟙_ (LocalMod A)) M) := inferInstance
  exact e.left_cancellation _ _ ((LocalMod.tensorπ_leftUnitor M).trans
    (RightMod.tensorπ_leftUnitor ((inclusion A).obj M)).symm)

/-- The inclusion carries the right unitor of local modules to that of right modules. -/
theorem inclusion_map_rightUnitor (M : LocalMod A) :
    (inclusion A).map (ρ_ M).hom = (ρ_ ((inclusion A).obj M)).hom := by
  apply RightMod.hom_ext
  have e : Epi (LocalMod.tensorπ M (𝟙_ (LocalMod A))) := inferInstance
  exact e.left_cancellation _ _ ((LocalMod.tensorπ_rightUnitor M).trans
    (RightMod.tensorπ_rightUnitor ((inclusion A).obj M)).symm)

variable (A) in
/-- The local modules over a commutative algebra `A` are a *monoidal subcategory* of the right
modules: the inclusion is strict monoidal. The unit object `A` and the tensor product over `A` of two
local modules are those of the category of right modules, and the comparison isomorphisms are
identities.

See more: dmno-witt-group-non p.13
See more: kirillov-ostrik-ade p.8
Convention: as for the tensor product over `A`, the ambient category has coequalizers and tensoring preserves them; the sources take fusion categories. -/
noncomputable def inclusionMonoidal : (inclusion A).CoreMonoidal where
  εIso := Iso.refl _
  μIso M N := Iso.refl _
  μIso_hom_natural_left f N := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right M f := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity M N K := by
    refine (congrArg (_ ≫ _ ≫ ·) (inclusion_map_associator M N K)).trans ?_
    change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality M := by
    refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) (inclusion_map_leftUnitor M)).symm
    change (λ_ _).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ _).hom
    simp
  right_unitality M := by
    refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) (inclusion_map_rightUnitor M)).symm
    change (ρ_ _).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ _).hom
    simp

end Published.LocalModule
