/-
Local modules for the reversed braiding.
-/
import Canon.Lemmas.Links.LocalModule.LaxLift

/-!
# Local modules for the reversed braiding

Let `A` be a commutative algebra in a braided monoidal category `C`. It is also commutative for the
reversed braiding of `C`, the local modules over it are the same for both braidings, and their
braidings are inverse to each other.

* `Published.LocalModule.RevLocalMod A` is the category of local modules for the reversed braiding.
* `Published.LocalModule.reverse A` is the identification with the local modules of `C`.
* `Published.LocalModule.reverseBraided A` is its braided structure for the reversed braiding of the
  local modules of `C`.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits TensorCat

namespace Published.LocalModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An algebra that is commutative for the braiding is commutative for the reversed braiding. -/
theorem isCommMonObj_reverseBraiding (A : C) [MonObj A] [IsCommMonObj A] :
    @IsCommMonObj C _ _ (reverseBraiding C) A _ := by
  refine @IsCommMonObj.mk C _ _ (reverseBraiding C) A _ ?_
  change (β_ A A).inv ≫ MonObj.mul = MonObj.mul
  rw [← cancel_epi (β_ A A).hom, Iso.hom_inv_id_assoc, IsCommMonObj.mul_comm]

/-- The category of local modules over `A` for the reversed braiding. -/
abbrev RevLocalMod (A : C) [MonObj A] :=
  @LocalMod C _ _ (reverseBraiding C) A _

/-- An action is local for the reversed braiding exactly if it is local. -/
theorem act_local_reverse_iff {A X : C} (act : X ⊗ A ⟶ X) :
    (β_ A X).inv ≫ (β_ X A).inv ≫ act = act ↔ (β_ X A).hom ≫ (β_ A X).hom ≫ act = act := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, eq_comm]

/-- The identification of the local modules over `A` with those for the reversed braiding. -/
def reverse (A : C) [MonObj A] : LocalMod A ⥤ RevLocalMod A where
  obj M := @LocalMod.mk C _ _ (reverseBraiding C) A _ M.X M.act M.act_one M.act_mul
    ((act_local_reverse_iff M.act).2 M.act_local)
  map f := ⟨f.1, f.2⟩

instance isEquivalence_reverse (A : C) [MonObj A] : (reverse A).IsEquivalence where
  faithful := ⟨fun h => LocalMod.hom_ext (congrArg Subtype.val h)⟩
  full := ⟨fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩
  essSurj := ⟨by
    rintro ⟨X, act, act_one, act_mul, act_local⟩
    exact ⟨⟨X, act, act_one, act_mul, (act_local_reverse_iff act).1 act_local⟩, ⟨Iso.refl _⟩⟩⟩

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {A : C} [MonObj A] [IsCommMonObj A]

attribute [local instance] isCommMonObj_reverseBraiding

/-- The underlying object of a local module is lax monoidal for the tensor product of local modules of the
given braiding. -/
noncomputable instance reverseForgetLaxMonoidal :
    (reverse A ⋙ @LocalMod.forget C _ _ (reverseBraiding C) A _).LaxMonoidal :=
  inferInstanceAs (LocalMod.forget A).LaxMonoidal

/-- The projection onto the tensor product over `A` is balanced for the reversed braiding. -/
theorem tensorπ_reverse_condition (M N : LocalMod A) :
    M.act ▷ N.X ≫ LocalMod.tensorπ M N =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ N.X A).inv ≫ N.act) ≫ LocalMod.tensorπ M N := by
  rw [← LocalMod.lact_eq_inv, LocalMod.tensorπ_condition]

/-- The projection onto the tensor product over `A` for the reversed braiding is balanced. -/
theorem reverse_tensorπ_condition (M N : LocalMod A) :
    M.act ▷ N.X ≫ @LocalMod.tensorπ C _ _ (reverseBraiding C) A _ _ _ _ _
        ((reverse A).obj M) ((reverse A).obj N) =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫
        @LocalMod.tensorπ C _ _ (reverseBraiding C) A _ _ _ _ _
          ((reverse A).obj M) ((reverse A).obj N) := by
  rw [LocalMod.lact_eq_inv]
  exact @LocalMod.tensorπ_condition C _ _ (reverseBraiding C) A _ _ _ _ _
    ((reverse A).obj M) ((reverse A).obj N)

/-- The tensor products over `A` for the two braidings agree. -/
theorem isLaxLift_reverse :
    @IsLaxLift C _ _ (reverseBraiding C) A _ _ _ _ _ _ _ _ (reverse A) _ := by
  refine @IsLaxLift.mk C _ _ (reverseBraiding C) A _ _ _ _ _ _ _ _ (reverse A) _
    tensorπ_reverse_condition LocalMod.tensorπ_act (fun M N => ?_) ?_
  · exact @isIso_of_epi C _ _ _ _ _ (LocalMod.tensorπ M N)
      (@LocalMod.epi_tensorπ C _ _ (reverseBraiding C) A _ _ _ _ _ _ _) _ _ _
      (@tensorπ_descTensor C _ _ (reverseBraiding C) A _ _ _ _ _ _ _ _ _ _)
      (LocalMod.tensorπ_desc _ (reverse_tensorπ_condition M N))
  · change IsIso ((λ_ A).inv ≫ MonObj.one ▷ A ≫ MonObj.mul)
    rw [MonObj.one_mul, Iso.inv_hom_id]
    infer_instance

/-- The inverse of the braiding of local modules is induced by the inverse of the braiding. -/
theorem tensorπ_braiding_inv (M N : LocalMod A) :
    LocalMod.tensorπ M N ≫ (β_ N M).inv.1 = (β_ N.X M.X).inv ≫ LocalMod.tensorπ N M := by
  have h : LocalMod.tensorπ N M ≫ (β_ N M).hom.1 = (β_ N.X M.X).hom ≫ LocalMod.tensorπ M N :=
    LocalMod.tensorπ_braiding N M
  have h' : (β_ N M).hom.1 ≫ (β_ N M).inv.1 = 𝟙 (N ⊗ M).X :=
    congrArg Subtype.val (β_ N M).hom_inv_id
  rw [← cancel_epi (β_ N.X M.X).hom, ← reassoc_of% h, h', Category.comp_id,
    Iso.hom_inv_id_assoc]

variable (A) in
/-- The category of local modules over `A` with the reversed braiding is the braided category of local
modules for the reversed braiding of `C`: the identification of the two categories is a braided functor,
whose comparison isomorphisms are compatible with the projections onto the tensor products over `A`.

See more: dmno-witt-group-non p.18
Convention: as for the tensor product over `A`, the ambient category has coequalizers and tensoring preserves them; the source takes a fusion category. -/
@[instance_reducible]
noncomputable def reverseBraided :
    @Functor.Braided (LocalMod A) _ _ (reverseBraiding (LocalMod A)) (RevLocalMod A) _ _ _
      (reverse A) :=
  @IsLaxLift.braided C _ _ (reverseBraiding C) A _ (LocalMod A) _ _ _ _ _ _ (reverse A) _
    (reverseBraiding (LocalMod A)) isLaxLift_reverse tensorπ_braiding_inv

end Published.LocalModule
