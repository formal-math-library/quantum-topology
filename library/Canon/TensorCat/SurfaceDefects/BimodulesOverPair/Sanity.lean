/-
Tests for the monoidal category of bimodules over a pair.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.DoubleBraiding
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.RightModules
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.ToricModels
import Canon.TensorCat.SurfaceDefects.BimodulesOverPair

/-!
# Tests for bimodules over a pair

The comparison of underlying objects is the universal balanced morphism, the outer factors carry
the actions and the unit is `A ⊗ B`; over two copies of the unit the braided category itself comes
back.  In the toric code, over `𝟙 ⊕ e` and `𝟙 ⊕ m`, the product is a proper quotient and is not
balanced for the opposite crossing of `A`.  Bimodules over the pair are the right modules over
`A ⊗ B`; the free bimodule on every object has its universal property; the unit object of the
toric code underlies no bimodule over the two bosons.
-/

namespace DefectTQFT.BimodulesOverPairSanity

open CategoryTheory MonoidalCategory MonObj ComonObj Functor.LaxMonoidal

universe v u

section General

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  (X Y : BimodulesOverPair hA hB)

open BimodulesOverPair

/-- `A` crosses the first factor over. -/
theorem comparison_crossing_left :
    ((bimod hA hB).obj X).actLeft ▷ ((bimod hA hB).obj Y).X ≫
        Functor.LaxMonoidal.μ (underlying hA hB) X Y =
      (β_ A ((bimod hA hB).obj X).X).hom ▷ ((bimod hA hB).obj Y).X ≫
        (α_ _ _ _).hom ≫ ((bimod hA hB).obj X).X ◁ ((bimod hA hB).obj Y).actLeft ≫
          Functor.LaxMonoidal.μ (underlying hA hB) X Y :=
  (cancel_epi (α_ _ _ _).inv).1 <| by
    refine Eq.trans ?_ ((proj_balanced hA hB X Y).1.trans ?_)
    · exact (Category.assoc _ _ _).symm
    · simp only [pairLeftSnd, Category.assoc]
      rfl

/-- `B` crosses the second factor under. -/
theorem comparison_crossing_right :
    ((bimod hA hB).obj X).X ◁ ((bimod hA hB).obj Y).actRight ≫
        Functor.LaxMonoidal.μ (underlying hA hB) X Y =
      ((bimod hA hB).obj X).X ◁ (β_ ((bimod hA hB).obj Y).X B).hom ≫ (α_ _ _ _).inv ≫
        ((bimod hA hB).obj X).actRight ▷ ((bimod hA hB).obj Y).X ≫
          Functor.LaxMonoidal.μ (underlying hA hB) X Y :=
  (cancel_epi (α_ _ _ _).hom).1 <| by
    refine Eq.trans ?_ ((proj_balanced hA hB X Y).2.symm.trans ?_)
    · exact (Category.assoc _ _ _).symm
    · simp only [pairRightFst, Category.assoc]
      rfl

/-- Balanced morphisms factor uniquely through the comparison. -/
theorem comparison_universal {Z : E}
    (h : ((bimod hA hB).obj X).X ⊗ ((bimod hA hB).obj Y).X ⟶ Z)
    (hh : IsBalancedOverPair ((bimod hA hB).obj X) ((bimod hA hB).obj Y) h) :
    ∃! g : (underlying hA hB).obj (X ⊗ Y) ⟶ Z,
      Functor.LaxMonoidal.μ (underlying hA hB) X Y ≫ g = h :=
  existsUnique_of_isBalancedOverPair hA hB _ _ h hh

/-- `A` acts on a product through the first factor. -/
theorem comparison_actLeft :
    A ◁ Functor.LaxMonoidal.μ (underlying hA hB) X Y ≫ ((bimod hA hB).obj (X ⊗ Y)).actLeft =
      ((α_ _ _ _).inv ≫ ((bimod hA hB).obj X).actLeft ▷ ((bimod hA hB).obj Y).X) ≫
        Functor.LaxMonoidal.μ (underlying hA hB) X Y :=
  proj_actLeft hA hB X Y

/-- `B` acts on a product through the second factor. -/
theorem comparison_actRight :
    Functor.LaxMonoidal.μ (underlying hA hB) X Y ▷ B ≫ ((bimod hA hB).obj (X ⊗ Y)).actRight =
      ((α_ _ _ _).hom ≫ ((bimod hA hB).obj X).X ◁ ((bimod hA hB).obj Y).actRight) ≫
        Functor.LaxMonoidal.μ (underlying hA hB) X Y :=
  proj_actRight hA hB X Y

/-- The unit is `A ⊗ B`, acted on from outside, and is pointed by the two units. -/
theorem unit_values :
    (underlying hA hB).obj (𝟙_ (BimodulesOverPair hA hB)) = (A ⊗ B) ∧
      HEq ((bimod hA hB).obj (𝟙_ (BimodulesOverPair hA hB))).actLeft
        ((α_ A A B).inv ≫ μ[A] ▷ B) ∧
      HEq ((bimod hA hB).obj (𝟙_ (BimodulesOverPair hA hB))).actRight
        ((α_ A B B).hom ≫ A ◁ μ[B]) ∧
      HEq (Functor.LaxMonoidal.ε (underlying hA hB))
        ((λ_ (𝟙_ E)).inv ≫ (η[A] ⊗ₘ η[B])) :=
  ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

omit [BraidedCategory E] [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
open Functor in
/-- Sums and scalar multiples of maps of bimodules are those of the underlying maps, and a map
determines and is determined by its underlying map. -/
theorem linear_values [Preadditive E] [MonoidalPreadditive E] {k : Type*} [Semiring k]
    [Linear k E] [MonoidalLinear k E] {X Y : BimodulesOverPair hA hB} (r : k) (f g : X ⟶ Y) :
    (underlying hA hB).map (r • f) = r • (underlying hA hB).map f ∧
      (underlying hA hB).map (f + g) = (underlying hA hB).map f + (underlying hA hB).map g ∧
      ((underlying hA hB).map f = (underlying hA hB).map g ↔ f = g) :=
  ⟨rfl, rfl, ⟨fun h => Bimod.hom_ext _ _ h, fun h => h ▸ rfl⟩⟩

/-- Any two splittings of the idempotent differ by exactly one isomorphism. -/
theorem splitting_unique (X Y : Bimod (Mon.mk A) (Mon.mk B)) {Z : E} (i : Z ⟶ X.X ⊗ Y.X)
    (p : X.X ⊗ Y.X ⟶ Z) (hip : i ≫ p = 𝟙 Z) (hpi : p ≫ i = pairProjector X Y) :
    ∃! e : (tensor hA hB X Y).X ≅ Z, proj hA hB X Y ≫ e.hom = p := by
  refine ⟨⟨incl hA hB X Y ≫ p, i ≫ proj hA hB X Y, ?_, ?_⟩, ?_, fun e he => Iso.ext ?_⟩
  · rw [Category.assoc, reassoc_of% hpi, pairProjector_proj]
    exact incl_proj hA hB X Y
  · rw [Category.assoc, proj_incl_assoc, ← hpi, Category.assoc, hip, Category.comp_id, hip]
  · change proj hA hB X Y ≫ incl hA hB X Y ≫ p = p
    rw [proj_incl_assoc, ← hpi, Category.assoc, hip, Category.comp_id]
  · exact ((incl_proj_assoc hA hB X Y e.hom).symm.trans (congrArg (_ ≫ ·) he))

/-- The left unitor is the action of `A ⊗ B`: `a` acts last, `b` passes under. -/
theorem leftUnitor_value :
    Functor.LaxMonoidal.μ (underlying hA hB) (𝟙_ (BimodulesOverPair hA hB)) X ≫
        (underlying hA hB).map (λ_ X).hom =
      (α_ A B _).hom ≫ A ◁ ((β_ ((bimod hA hB).obj X).X B).inv ≫
        ((bimod hA hB).obj X).actRight) ≫ ((bimod hA hB).obj X).actLeft :=
  proj_leftUnitIso hA hB X

/-- The right unitor is the action of `A ⊗ B`: `a` passes back over, `b` acts last. -/
theorem rightUnitor_value :
    Functor.LaxMonoidal.μ (underlying hA hB) X (𝟙_ (BimodulesOverPair hA hB)) ≫
        (underlying hA hB).map (ρ_ X).hom =
      (α_ ((bimod hA hB).obj X).X A B).inv ≫ ((β_ A ((bimod hA hB).obj X).X).inv ≫
        ((bimod hA hB).obj X).actLeft) ▷ B ≫ ((bimod hA hB).obj X).actRight :=
  proj_rightUnitIso hA hB X

/-- The associator is that of the underlying objects, through the comparisons. -/
theorem associator_value (Z : BimodulesOverPair hA hB) :
    Functor.LaxMonoidal.μ (underlying hA hB) X Y ▷ (underlying hA hB).obj Z ≫
        Functor.LaxMonoidal.μ (underlying hA hB) (X ⊗ Y) Z ≫
          (underlying hA hB).map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫
        (underlying hA hB).obj X ◁ Functor.LaxMonoidal.μ (underlying hA hB) Y Z ≫
          Functor.LaxMonoidal.μ (underlying hA hB) X (Y ⊗ Z) :=
  Functor.LaxMonoidal.associativity (F := underlying hA hB) X Y Z

/-- If the comparison were also balanced for the opposite crossing of `A` on the product of two
units, `A` and `B` would centralize each other. -/
theorem double_braiding_of_opposite_crossing
    (h : (pairUnit A B).actLeft ▷ (A ⊗ B) ≫ proj hA hB (pairUnit A B) (pairUnit A B) =
      (β_ (A ⊗ B) A).inv ▷ (A ⊗ B) ≫ (α_ (A ⊗ B) A (A ⊗ B)).hom ≫
        (A ⊗ B) ◁ (pairUnit A B).actLeft ≫ proj hA hB (pairUnit A B) (pairUnit A B)) :
    (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) :=
  double_braiding_of_both_crossings (proj hA hB (pairUnit A B) (pairUnit A B))
    ((leftUnitIso hA hB (pairUnit A B)).hom.hom)
    (by
      have h₂ : (proj hA hB (pairUnit A B) (pairUnit A B)) ≫
          (leftUnitIso hA hB (pairUnit A B)).hom.hom = actPairUnit (pairUnit A B) := by
        refine Eq.trans ?_ (proj_rightUnitIso hA hB (pairUnit A B))
        exact congrArg (fun f => proj hA hB (pairUnit A B) (pairUnit A B) ≫ Bimod.Hom.hom f)
          (MonoidalCategory.unitors_equal (C := BimodulesOverPair hA hB))
      rw [h₂]
      exact actPairUnit_pairUnitElement (pairUnit A B))
    (comparison_crossing_left hA hB (𝟙_ (BimodulesOverPair hA hB))
      (𝟙_ (BimodulesOverPair hA hB))) h

omit [IsIdempotentComplete E] in
/-- Bimodules over the pair are, with the same underlying objects and morphisms, the right modules
over `A ⊗ B`, in whose product `A` passes over `B`. -/
theorem exists_equivalence_rightMod :
    letI := pairMon A B
    ∃ e : BimodulesOverPair hA hB ≌ TensorCat.RightMod (A ⊗ B),
      Nonempty (e.functor ⋙ TensorCat.RightMod.forget (A ⊗ B) ≅ underlying hA hB) :=
  ⟨rightModuleEquivalence hA hB, ⟨rightModuleEquivalenceForget hA hB⟩⟩

omit [IsIdempotentComplete E] in
/-- Every object `Z` generates a free bimodule, with underlying object `Z ⊗ (A ⊗ B)`: morphisms
out of `Z` to the underlying object of a bimodule extend uniquely. -/
theorem exists_free (Z : E) :
    ∃ (P : BimodulesOverPair hA hB) (j : Z ⟶ (underlying hA hB).obj P),
      Nonempty ((underlying hA hB).obj P ≅ Z ⊗ (A ⊗ B)) ∧
        ∀ (Q : BimodulesOverPair hA hB) (f : Z ⟶ (underlying hA hB).obj Q),
          ∃! g : P ⟶ Q, j ≫ (underlying hA hB).map g = f :=
  ⟨Walls.twist Z (pairUnit A B), Walls.freeGen Z, ⟨Iso.refl _⟩, fun Q f =>
    ⟨Walls.freeLift (N := (bimod hA hB).obj Q) f,
      Walls.freeGen_freeLift (N := (bimod hA hB).obj Q) f, fun g hg => by
        rw [← hg]
        exact (Walls.freeLift_unit (N := (bimod hA hB).obj Q) g).symm⟩⟩

end General

section Units

variable (E : Type u) [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E]

attribute [local instance] FrobeniusObj.instTensorUnit

omit [BraidedCategory E] [IsIdempotentComplete E] in
/-- The unit is Δ-separable. -/
theorem comul_mul_unit : Δ[𝟙_ E] ≫ μ[𝟙_ E] = 𝟙 (𝟙_ E) :=
  Iso.inv_hom_id (λ_ (𝟙_ E))

open BimodulesOverPair

omit [BraidedCategory E] [IsIdempotentComplete E] in
/-- Over two copies of the unit both actions of a bimodule are unitors. -/
theorem units_actions (P : Bimod (Mon.mk (𝟙_ E)) (Mon.mk (𝟙_ E))) :
    P.actLeft = (λ_ P.X).hom ∧ P.actRight = (ρ_ P.X).hom := by
  have hl := bimod_one_actLeft P
  have hr := bimod_actRight_one P
  simp [MonObj.one_def] at hl hr
  exact ⟨hl, hr⟩

omit [IsIdempotentComplete E] in
/-- Over two copies of the unit every morphism is balanced. -/
theorem units_balanced (P Q : Bimod (Mon.mk (𝟙_ E)) (Mon.mk (𝟙_ E))) {Z : E}
    (h : P.X ⊗ Q.X ⟶ Z) : IsBalancedOverPair P Q h := by
  simp [IsBalancedOverPair, pairLeftFst, pairLeftSnd, pairRightFst, pairRightSnd,
    (units_actions E P).1, (units_actions E Q).1, (units_actions E P).2, (units_actions E Q).2,
    braiding_tensorUnit_left, braiding_tensorUnit_right]

/-- Over two copies of the unit both comparisons are invertible. -/
theorem units_isIso (X Y : BimodulesOverPair (comul_mul_unit E) (comul_mul_unit E)) :
    IsIso (Functor.LaxMonoidal.μ (underlying (comul_mul_unit E) (comul_mul_unit E)) X Y) ∧
      IsIso (Functor.LaxMonoidal.ε (underlying (comul_mul_unit E) (comul_mul_unit E))) := by
  refine ⟨⟨incl _ _ X Y, ?_, incl_proj _ _ X Y⟩, ?_⟩
  · exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm.trans
      (proj_incl_comp _ _ X Y (𝟙 _) (units_balanced E _ _ _))
  · change IsIso ((λ_ (𝟙_ E)).inv ≫ (𝟙 (𝟙_ E) ⊗ₘ 𝟙 (𝟙_ E)))
    infer_instance

omit [BraidedCategory E] [IsIdempotentComplete E] in
/-- Over two copies of the unit the category itself comes back. -/
theorem units_isEquivalence :
    (underlying (comul_mul_unit E) (comul_mul_unit E)).IsEquivalence where
  faithful := ⟨fun h => Bimod.hom_ext _ _ h⟩
  full := ⟨fun {P Q} f => ⟨
    { hom := f
      left_act_hom :=
        ((congrArg (· ≫ f) (units_actions E P).1).trans (leftUnitor_naturality f).symm).trans
          (congrArg (_ ≫ ·) (units_actions E Q).1.symm)
      right_act_hom :=
        ((congrArg (· ≫ f) (units_actions E P).2).trans (rightUnitor_naturality f).symm).trans
          (congrArg (_ ≫ ·) (units_actions E Q).2.symm) }, rfl⟩⟩
  essSurj := ⟨fun Z => ⟨(
    { X := Z
      actLeft := (λ_ Z).hom
      actRight := (ρ_ Z).hom
      one_actLeft := by simp
      actRight_one := by simp
      left_assoc := by simp [MonObj.mul_def]
      right_assoc := by simp [MonObj.mul_def]; monoidal
      middle_assoc := by simp } : Bimod (Mon.mk (𝟙_ E)) (Mon.mk (𝟙_ E))), ⟨Iso.refl Z⟩⟩⟩

end Units

section Toric

open TensorCat ToricRep
open scoped TensorProduct

/-- `𝟙 ⊕ e` as a Frobenius algebra. -/
noncomputable local instance chargeFrobenius : FrobeniusObj chargeAlg :=
  permFrobenius _

/-- `𝟙 ⊕ m` as a Frobenius algebra. -/
noncomputable local instance fluxFrobenius : FrobeniusObj fluxAlg :=
  permFrobenius _

/-- `𝟙 ⊕ e` is Δ-separable. -/
theorem comul_mul_charge : Δ[chargeAlg] ≫ μ[chargeAlg] = 𝟙 chargeAlg :=
  comul_mul_chargeAlg

/-- `𝟙 ⊕ m` is Δ-separable. -/
theorem comul_mul_flux : Δ[fluxAlg] ≫ μ[fluxAlg] = 𝟙 fluxAlg :=
  comul_mul_fluxAlg

open BimodulesOverPair

/-- Over the two bosons the product of two units is a proper quotient of their tensor product. -/
theorem toric_comparison_not_iso :
    ¬ IsIso (Functor.LaxMonoidal.μ (underlying comul_mul_charge comul_mul_flux)
      (𝟙_ (BimodulesOverPair comul_mul_charge comul_mul_flux)) (𝟙_ _)) := by
  intro h
  let i : (chargeAlg ⊗ fluxAlg) ⊗ (chargeAlg ⊗ fluxAlg) ≅ chargeAlg ⊗ fluxAlg :=
    @asIso _ _ _ _ (Functor.LaxMonoidal.μ (underlying comul_mul_charge comul_mul_flux)
      (𝟙_ (BimodulesOverPair comul_mul_charge comul_mul_flux)) (𝟙_ _)) h ≪≫
      (underlying comul_mul_charge comul_mul_flux).mapIso (λ_ _)
  let e := ((forget₂ (Rep.{0} ℂ (ℤˣ × ℤˣ)) (ModuleCat.{0} ℂ)).mapIso i).toLinearEquiv
  have he : Module.finrank ℂ (((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) ⊗[ℂ] ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ))) =
      Module.finrank ℂ ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) := e.finrank_eq
  simp [Module.finrank_tensorProduct, Module.finrank_prod] at he

/-- Over two copies of `𝟙 ⊕ e` the product is not the one over the algebra: the product of two
units is the unit again, not `A ⊗ A ⊗ A`, which is `(A ⊗ A) ⊗_A (A ⊗ A)`. -/
theorem toric_same_algebra_product :
    IsEmpty ((underlying comul_mul_charge comul_mul_charge).obj
        (𝟙_ (BimodulesOverPair comul_mul_charge comul_mul_charge) ⊗ 𝟙_ _) ≅
      chargeAlg ⊗ (chargeAlg ⊗ chargeAlg)) := by
  constructor
  intro f
  let i : chargeAlg ⊗ (chargeAlg ⊗ chargeAlg) ≅ chargeAlg ⊗ chargeAlg :=
    f.symm ≪≫ (underlying comul_mul_charge comul_mul_charge).mapIso (λ_ _)
  let e := ((forget₂ (Rep.{0} ℂ (ℤˣ × ℤˣ)) (ModuleCat.{0} ℂ)).mapIso i).toLinearEquiv
  have he : Module.finrank ℂ ((ℂ × ℂ) ⊗[ℂ] ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ))) =
      Module.finrank ℂ ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) := e.finrank_eq
  simp [Module.finrank_tensorProduct, Module.finrank_prod] at he

/-- `A` crosses over in the toric code: the comparison of two units lets `𝟙 ⊕ e` pass over. -/
theorem toric_crossing_over :
    ((bimod comul_mul_charge comul_mul_flux).obj (𝟙_ _)).actLeft ▷ (chargeAlg ⊗ fluxAlg) ≫
        Functor.LaxMonoidal.μ (underlying comul_mul_charge comul_mul_flux)
          (𝟙_ (BimodulesOverPair comul_mul_charge comul_mul_flux)) (𝟙_ _) =
      (β_ chargeAlg (chargeAlg ⊗ fluxAlg)).hom ▷ (chargeAlg ⊗ fluxAlg) ≫
        (α_ (chargeAlg ⊗ fluxAlg) chargeAlg (chargeAlg ⊗ fluxAlg)).hom ≫
          (chargeAlg ⊗ fluxAlg) ◁
            ((bimod comul_mul_charge comul_mul_flux).obj (𝟙_ _)).actLeft ≫
          Functor.LaxMonoidal.μ (underlying comul_mul_charge comul_mul_flux)
            (𝟙_ (BimodulesOverPair comul_mul_charge comul_mul_flux)) (𝟙_ _) :=
  comparison_crossing_left comul_mul_charge comul_mul_flux (𝟙_ _) (𝟙_ _)

/-- Over the two bosons the comparison is not balanced for the opposite crossing. -/
theorem toric_not_opposite_crossing :
    ¬ (pairUnit chargeAlg fluxAlg).actLeft ▷ (chargeAlg ⊗ fluxAlg) ≫
        proj comul_mul_charge comul_mul_flux (pairUnit chargeAlg fluxAlg)
          (pairUnit chargeAlg fluxAlg) =
      (β_ (chargeAlg ⊗ fluxAlg) chargeAlg).inv ▷ (chargeAlg ⊗ fluxAlg) ≫
        (α_ _ _ _).hom ≫ (chargeAlg ⊗ fluxAlg) ◁ (pairUnit chargeAlg fluxAlg).actLeft ≫
          proj comul_mul_charge comul_mul_flux (pairUnit chargeAlg fluxAlg)
            (pairUnit chargeAlg fluxAlg) :=
  fun h => double_braiding_charge_flux_ne
    (double_braiding_of_opposite_crossing comul_mul_charge comul_mul_flux h)

/-- `𝟙 ⊕ e` does not act on the unit object: such an action would send an idempotent to a
half. -/
theorem no_action_on_unit (f : chargeAlg ⊗ 𝟙_ ToricRep ⟶ 𝟙_ ToricRep)
    (h1 : η[chargeAlg] ▷ 𝟙_ ToricRep ≫ f = (λ_ (𝟙_ ToricRep)).hom)
    (h2 : μ[chargeAlg] ▷ 𝟙_ ToricRep ≫ f =
      (α_ chargeAlg chargeAlg (𝟙_ ToricRep)).hom ≫ chargeAlg ◁ f ≫ f) : False := by
  let A₀ : Rep.{0} ℂ (ℤˣ × ℤˣ) := Rep.of (permRep (MonoidHom.fst ℤˣ ℤˣ))
  let F : A₀ ⊗ 𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ 𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) := f
  let ψ : ℂ × ℂ → ℂ := fun u => F.hom (u ⊗ₜ[ℂ] (1 : ℂ))
  have hone : ψ 1 = 1 := by
    have h := congrArg (fun k : (𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) ⊗ 𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ))) ⟶
      𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) => k.hom ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) h1
    have h' : F.hom ((algebraMap ℂ (ℂ × ℂ) 1) ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) • (1 : ℂ) := h
    rw [map_one, smul_eq_mul, _root_.mul_one] at h'
    exact h'
  have hmul : ∀ u v : ℂ × ℂ, ψ (u * v) = ψ u * ψ v := by
    intro u v
    have h := congrArg (fun k : MonoidalCategory.tensorObj (MonoidalCategory.tensorObj A₀ A₀)
      (𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ))) ⟶
      𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) => k.hom ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] (1 : ℂ))) h2
    have h' : ψ (u * v) = F.hom (u ⊗ₜ[ℂ] ψ v) := h
    have hv : u ⊗ₜ[ℂ] (ψ v : ℂ) = (ψ v) • (u ⊗ₜ[ℂ] (1 : ℂ)) := by
      rw [← TensorProduct.tmul_smul, smul_eq_mul, _root_.mul_one]
    rw [h', hv, map_smul, smul_eq_mul, mul_comm]
  have hswap : ψ ((0 : ℂ), 1) = ψ ((1 : ℂ), 0) := by
    have h := (F.hom.isIntertwining' (-1, 1))
    have h' := LinearMap.congr_fun h (((1 : ℂ), (0 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ))
    simp [A₀, permRep_apply] at h'
    exact h'
  have hsum : ψ ((1 : ℂ), 0) + ψ ((0 : ℂ), 1) = 1 := by
    refine Eq.trans ?_ hone
    simp only [ψ]
    rw [← map_add, ← TensorProduct.add_tmul,
      show ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ)) = 1 by ext <;> simp]
  have hidem := hmul ((1 : ℂ), 0) ((1 : ℂ), 0)
  simp at hidem
  rw [hswap] at hsum
  have hhalf : ψ ((1 : ℂ), 0) = 1 / 2 := by linear_combination hsum / 2
  rw [hhalf] at hidem
  norm_num at hidem

/-- Non-example: over the two bosons of the toric code the unit object underlies no bimodule. -/
theorem toric_unit_not_bimodule (P : BimodulesOverPair comul_mul_charge comul_mul_flux) :
    IsEmpty ((underlying comul_mul_charge comul_mul_flux).obj P ≅ 𝟙_ ToricRep) := by
  constructor
  intro e
  let Q := (bimod comul_mul_charge comul_mul_flux).obj P
  let e' : Q.X ≅ 𝟙_ ToricRep := e
  refine no_action_on_unit (chargeAlg ◁ e'.inv ≫ Q.actLeft ≫ e'.hom) ?_ ?_
  · rw [← whisker_exchange_assoc, reassoc_of% (bimod_one_actLeft Q)]
    simp
  · rw [← whisker_exchange_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (bimod_mul_actLeft Q), whiskerLeft_hom_inv_assoc]
    simp

end Toric

end DefectTQFT.BimodulesOverPairSanity
