/-
Tests for realisations of lifts into the braided autoequivalences and their fourth obstruction.
-/
import Canon.TensorCat.Picard.AlphaInduction.Sanity
import Canon.TensorCat.Picard.LiftRealisation
import Canon.Lemmas.SharedLemmasB.UnitsCoefficients
import Canon.Lemmas.FurtherTheory.FluxSectors.Realisation
import Canon.Lemmas.FurtherTheory.FourthInvariant.CyclicLines
import Canon.Lemmas.GroupCohomology.CircleUnits
import Canon.Lemmas.GroupCohomology.SignClasses
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ObstructionClass
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Transport
import Canon.Lemmas.TensorCat.Picard.InversionRealisation
import Canon.Lemmas.TensorCat.Picard.RealisationDoubleBraiding
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for `LiftRealisation` and `IsFourthObstruction`

* The trivial lift is realised by `C` in every degree, with the double braiding and the tensor
  product, and its fourth obstruction is zero and no other class, for the lines of `ℤ/3` and
  the Klein group. Its identifications multiply the objects with trivial isomorphisms.
* The isomorphisms of a sector are monoidal for the right action of `C`. They are monoidal for the
  left action only where the double braidings act trivially; if `C` has a balancing, as modular
  categories have, the same module categories have such isomorphisms.
* For a non-degenerate braided fusion category every lift has a realisation, any two are joined
  by equivalences that carry products to products, and the fourth obstruction is one class.
* The sectors of a realisation are flux sectors of the lift, and all flux sectors of the lift have
  identifications. They correspond to the autoequivalences by alpha-induction, and over a pointed
  category a sector has as many simple objects as its autoequivalence fixes.
* The components of a braided `G`-crossed extension realise its symmetry, with the double braidings
  and the tensor product.
* At the unit of `C` the isomorphism of a sector is the unit of its autoequivalence.
* A lift of inversion on the lines of `ℤ/3` has a realisation, none by the regular module
  category.
* A lift of `(ℤ/3)²` to symmetries of the lines of `ℤ/3` has an obstruction that is not its own
  inverse, so it does not vanish. Its class is computed, with its sign.
* With identities in place of the double braidings `C` realises no degree of the trivial lift, for
  the lines of `ℤ/3`.
* Over a category with transparent objects other than sums of the unit there are no realisations and
  nothing is an obstruction.
* The coefficients are those of the obstructions of graded extensions.  Those of a finite field
  number one fewer than its elements, and the classes of degree one are the homomorphisms to `k^×`.
  For a finite group the classes of positive degree with values in `ℂ^×` are those with values in
  `U(1)`.
-/

noncomputable section

namespace TensorCat.LiftRealisationSanity

open CategoryTheory MonoidalCategory FurtherTheory

open scoped MonoidalLeftAction

universe w v u t t'

variable (k : Type w) [Field k] (C : FinTensorCat.{w, v, u} k) [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] (G : Type t) [Group G]

/-- The trivial monoidal functor to `Aut^br(C)`. -/
abbrev trivialLift : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier) :=
  MonoidalFunctor.trivial _ _

omit [IsSemisimple C.carrier] in
/-- The tensorators of the trivial lift are identities. -/
theorem autTensorator_trivial {g h f : G} (e : g * h = f) (b : C.carrier) :
    autTensorator (trivialLift k C G) e b = 𝟙 b := by
  subst e
  exact (Category.comp_id _).trans rfl

/-- The trivial lift is realised by `C` in every degree, with the double braiding and the tensor
product. -/
def trivialRealisation (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier) :
    LiftRealisation (trivialLift k C G) where
  isNondegenerate := hC
  module _ := SemisimpleModuleCat.self C
  isInvertible _ := (AlphaInductionSanity.regular k C hC).isInvertible
  twist _ := (AlphaInductionSanity.regular k C hC).twist
  twist_naturality _ := (AlphaInductionSanity.regular k C hC).twist_naturality
  twist_action _ := (AlphaInductionSanity.regular k C hC).twist_action
  twist_tensor _ := (AlphaInductionSanity.regular k C hC).twist_tensor
  product _ := @SemisimpleModuleCat.selfComposite k _ C (reverseBraiding C.carrier) _
    (SemisimpleModuleCat.self C)
  product_isModuleComposite _ :=
    @SemisimpleModuleCat.isModuleComposite_selfComposite k _ C (reverseBraiding C.carrier) _
      (SemisimpleModuleCat.self C)
  twist_product {g h f} e (b : C.carrier) (m : C.carrier) (n : C.carrier) := by
    rw [autTensorator_trivial]
    change (β_ b (m ⊗ n)).hom ≫ (β_ (m ⊗ n) b).hom =
      (α_ b m n).inv ≫ ((β_ b m).hom ▷ n ≫ (α_ m b n).hom) ≫
        m ◁ ((β_ b n).hom ≫ (β_ n b).hom) ≫ ((α_ m b n).inv ≫ (β_ b m).inv ▷ n) ≫
          ((β_ b m).hom ≫ (β_ m b).hom) ▷ n ≫ (α_ b m n).hom ≫ 𝟙 b ▷ (m ⊗ n)
    simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]

/-- **The double braidings**: over every non-degenerate braided fusion category they realise the
trivial lift by `C` itself. -/
theorem exists_doubleBraiding (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier)
    (g : G) :
    ∃ R : LiftRealisation (trivialLift k C G), R.module g = SemisimpleModuleCat.self C ∧
      HEq (R.twist g) fun (b : C.carrier) (m : C.carrier) => β_ b m ≪≫ β_ m b :=
  ⟨trivialRealisation k C G hC, rfl, HEq.rfl⟩

/-- The fourth obstruction of the trivial lift is zero. -/
theorem isFourthObstruction_trivial (G : Type (max w t)) [Group G]
    (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier) :
    IsFourthObstruction (trivialLift k C G) (0 : groupCohomology (trivialUnitsModule k G) 4) := by
  refine ⟨trivialRealisation k C G hC,
    fun _ _ _ _ => @SemisimpleModuleCat.selfAssocIso k _ C (reverseBraiding C.carrier) _,
    0, map_zero _, ?_⟩
  intros g h l n gh hl ln ghl hln m p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ b₁ b₂ b₃ b₄
  have hp := MonoidalCategory.pentagon (C := C.carrier) b₁ b₂ b₃ b₄
  rw [map_zero]
  refine Eq.trans hp.symm ?_
  exact (one_smul k _).symm

/-- The coefficients of a finite field are its non-zero scalars, one fewer than its elements. -/
theorem natCard_trivialUnitsModule (k : Type) [Field k] [Finite k] (G : Type) [Group G] :
    Nat.card (trivialUnitsModule.{0, 0} k G) = Nat.card k - 1 :=
  (Nat.card_congr (Equiv.ulift.trans Additive.toMul)).trans (Nat.card_units k)

/-- The group acts trivially: the classes of degree one are the homomorphisms to `k^×`. -/
theorem nonempty_cohomology_one (G : Type (max w t)) [Group G] :
    Nonempty (groupCohomology (trivialUnitsModule.{w, t} k G) 1 ≃+
      (Additive G →+ Additive kˣ)) := by
  have : (trivialUnitsModule.{w, t} k G).IsTrivial := inferInstanceAs (Rep.trivial _ _ _).IsTrivial
  exact ⟨(groupCohomology.H1IsoOfIsTrivial _).toLinearEquiv.toAddEquiv.trans
    AddEquiv.ulift.addMonoidHomCongrRight⟩

/-- **Phases.**  For a finite group the classes of positive degree with values in `ℂ^×` are those
with values in the circle `U(1)`. -/
theorem nonempty_cohomology_circle (G : Type 1) [Group G] [Finite G] {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (groupCohomology (Rep.trivial (ULift.{1} ℤ) G (ULift.{1} (Additive Circle))) n ≅
      groupCohomology (trivialUnitsModule.{0, 1} ℂ G) n) :=
  nonempty_groupCohomology_circle_iso_units G n hn

/-- **A class that is not the fourth obstruction.**  For the lines of `ℤ/3` with their
non-degenerate braiding a non-zero class of the Klein group is not that of the trivial lift. -/
theorem exists_not_isFourthObstruction :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier)
      (_ : IsSemisimple C.carrier) (G : Type) (_ : Group G)
      (x : groupCohomology (trivialUnitsModule.{0, 0} ℂ G) 4),
      (IsFusion ℂ C.carrier ∧ HasTrivialMugerCenter C.carrier) ∧
      ¬ IsFourthObstruction (MonoidalFunctor.trivial (Discrete G)
        (BraidedAutGroupoid ℂ C.carrier)) x := by
  let _ := InversionExample.linesBraided
  have _ := InversionExample.lines_isFusion
  have _ := InversionExample.lines_isSemisimple
  obtain ⟨x, hx⟩ := exists_class_four_ne_zero
  refine ⟨InversionExample.lines, inferInstance, inferInstance, KleinGroup, inferInstance, x,
    ⟨InversionExample.lines_isFusion, InversionExample.lines_hasTrivialMugerCenter⟩,
    fun h => hx ?_⟩
  exact (LiftRealisation.existsUnique_isFourthObstruction _
    InversionExample.lines_hasTrivialMugerCenter).unique h
      (isFourthObstruction_trivial ℂ InversionExample.lines KleinGroup
        ⟨InversionExample.lines_isFusion, InversionExample.lines_hasTrivialMugerCenter⟩)

/-- Outside the non-degenerate case no class is an obstruction. -/
theorem not_isFourthObstruction_of_degenerate (G : Type (max w t)) [Group G]
    (hC : ¬ HasTrivialMugerCenter C.carrier)
    (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier))
    (x : groupCohomology (trivialUnitsModule k G) 4) : ¬ IsFourthObstruction L x :=
  fun ⟨R, _⟩ => hC R.isNondegenerate.2

section Consequences

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {G : Type t} [Group G]

/-- Outside the non-degenerate case there are no realisations. -/
theorem isEmpty_of_degenerate (hC : ¬ HasTrivialMugerCenter C.carrier)
    (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) :
    IsEmpty (LiftRealisation L) :=
  ⟨fun R => hC R.isNondegenerate.2⟩

/-- The identifications multiply the objects at which the isomorphisms of a realisation of the
trivial lift are identities, as the unit of `C` is; so no line of `C` may be put on the products. -/
theorem twist_product_id (R : LiftRealisation (trivialLift k C G)) {g h f : G} (e : g * h = f)
    {m : (R.module g).revBimod.carrier} {n : (R.module h).revBimod.carrier}
    (hm : ∀ b : C.carrier, (R.twist g b m).hom = 𝟙 _)
    (hn : ∀ b : C.carrier, (R.twist h b n).hom = 𝟙 _) (b : C.carrier) :
    (R.twist f b (((R.product e).functor.functor.obj m).obj n)).hom = 𝟙 _ := by
  rw [R.twist_product e b m n, autTensorator_trivial]
  erw [hn b, hm b]
  change μₗ ((R.product e).functor.functor.flip.obj n) b m ≫
      ((R.product e).functor.balancing m b n).hom ≫
        ((R.product e).functor.functor.obj m).map (𝟙 _) ≫
          ((R.product e).functor.balancing m b n).inv ≫
            ((R.product e).functor.functor.map (𝟙 _)).app n ≫
              δₗ ((R.product e).functor.functor.flip.obj n) b m ≫
                𝟙 b ⊵ₗ ((R.product e).functor.functor.obj m).obj n = 𝟙 _
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app,
    MonoidalLeftAction.id_actionHomLeft]
  erw [Category.comp_id, Category.id_comp, Category.id_comp, Iso.hom_inv_id_assoc]
  exact (Functor.LeftLinear.μₗIso ((R.product e).functor.functor.flip.obj n) b m).hom_inv_id

end Consequences

section Monoidal

open BimoduleCategory Functor.LaxMonoidal

open scoped MonoidalRightAction

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {G : Type t} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (R : LiftRealisation L)
  (g : G)

/-- The isomorphisms of a sector, from the right action of `C` to the left one. -/
def rightTwist (b : C.carrier) (m : (R.module g).revBimod.carrier) :
    m ⊙ᵣ b ≅ (autFunctor L g).obj b ⊙ₗ m :=
  R.twist g b m

/-- **They are monoidal**: acting on the right by `b ⊗ b'` is acting by `b` and then by `b'`. -/
theorem rightTwist_tensor (b b' : C.carrier) (m : (R.module g).revBimod.carrier) :
    (rightTwist R g (b ⊗ b') m).hom =
      (αᵣ m b b').hom ≫ (rightTwist R g b m).hom ⊵ᵣ b' ≫
        (middleAssocIso ((autFunctor L g).obj b) m b').hom ≫
          (autFunctor L g).obj b ⊴ₗ (rightTwist R g b' m).hom ≫
            (αₗ ((autFunctor L g).obj b) ((autFunctor L g).obj b') m).inv ≫
              μ (autFunctor L g) b b' ⊵ₗ m :=
  AlphaInductionSanity.rightTwist_tensor ((SectorFamily.ofRealisation R).alpha g) b b' m

/-- They are monoidal for the left action, on which `b ⊗ b'` acts as `b'` and then `b`, only where
the double braidings act trivially. -/
theorem twist_tensor_left_iff (b b' : C.carrier) (m : (R.module g).carrier) :
    (R.twist g (b ⊗ b') m).hom =
        (αₗ b b' m).hom ≫ (R.twist g b (b' ⊙ₗ m)).hom ≫
          (autFunctor L g).obj b ⊴ₗ (R.twist g b' m).hom ≫
            (αₗ ((autFunctor L g).obj b) ((autFunctor L g).obj b') m).inv ≫
              μ (autFunctor L g) b b' ⊵ₗ m ↔
      ((β_ b b').hom ≫ (β_ b' b).hom) ⊵ₗ m = 𝟙 _ := by
  obtain ⟨⟨_, _⟩, -, -⟩ := (L.obj ⟨g⟩).of.property
  rw [R.twist_tensor, R.twist_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← Category.assoc, cancel_mono]
  rw [← cancel_mono ((β_ b' b).hom ⊵ₗ m), ← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id,
    MonoidalLeftAction.id_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft, eq_comm]

end Monoidal

section Sectors

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type t} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- **Flux sectors with identifications of their products**: the sectors of a realisation are flux
sectors of the lift, and any flux sectors of the lift have a realisation. -/
theorem exists_ofRealisation_eq (S : SectorFamily L.toFunctor) :
    ∃ R : LiftRealisation L, SectorFamily.ofRealisation R = S :=
  S.exists_realisation

variable (L) in
/-- **The sectors correspond to the autoequivalences by alpha-induction.** Over a non-degenerate
braided fusion category every lift has a realisation, and the sector of `g` is the invertible module
category that alpha-induction sends to `L_g`. -/
theorem nonempty_and_isEquivalent_iff (hC : HasTrivialMugerCenter C.carrier) :
    Nonempty (LiftRealisation L) ∧
      ∀ (R : LiftRealisation L) (g : G) {M : SemisimpleModuleCat k C},
        @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M →
          (@SemisimpleModuleCat.IsEquivalent k _ C (reverseBraiding C.carrier) (R.module g) M ↔
            Nonempty (InducedAut M (L.obj ⟨g⟩))) :=
  ⟨LiftRealisation.nonempty L hC, fun R g _ hM =>
    ((SectorFamily.ofRealisation R).alpha g).isEquivalent_iff hM⟩

/-- **If `C` has a balancing**, as modular categories have, the sectors are also the invertible
module categories with monoidal isomorphisms of the left action by `b` with that by `L_g(b)`. -/
theorem exists_module_eq_iff_hasMonoidalTwists {θ : 𝟭 C.carrier ≅ 𝟭 C.carrier} (hθ : IsTwist θ)
    (hC : HasTrivialMugerCenter C.carrier) {M : G → SemisimpleModuleCat k C}
    (hM : ∀ g, @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ (M g)) :
    (∃ R : LiftRealisation L, R.module = M) ↔
      ∀ g, AlphaInductionSanity.HasMonoidalTwists (autFunctor L g) (M g) := by
  have e g := AlphaInductionSanity.nonempty_iff_hasMonoidalTwists (F := L.obj ⟨g⟩) hθ
    ⟨inferInstance, hC⟩ (hM g)
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨R, rfl⟩ g
    exact (e g).1 ⟨(SectorFamily.ofRealisation R).alpha g⟩
  · obtain ⟨R, hR⟩ := SectorFamily.exists_realisation
      ⟨⟨inferInstance, hC⟩, M, fun g => ((e g).2 (h g)).some⟩
    exact ⟨R, congrArg (·.module) hR⟩

variable (R : LiftRealisation L) (g : G)

/-- The rank of a sector over a pointed category is the number of simple objects that `g` fixes. -/
theorem rank_module {A : Type t'} [Group A] {x : A → C.carrier} (hx : IsGroupOfSimples x) :
    rank (R.module g).carrier = Nat.card {a // Nonempty ((autFunctor L g).obj (x a) ≅ x a)} :=
  ((SectorFamily.ofRealisation R).alpha g).rank_eq hx

omit [IsAlgClosed k] [CharZero k] in
/-- At the unit of `C` the isomorphism of a sector is the unit of its autoequivalence. -/
theorem twist_unit (m : (R.module g).carrier) :
    (R.twist g (𝟙_ C.carrier) m).hom = Functor.LaxMonoidal.ε (autFunctor L g) ⊵ₗ m :=
  ((SectorFamily.ofRealisation R).alpha g).twist_unit m

end Sectors

section Extension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier) {G : Type t} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (E : LiftedExtension L)

/-- **The components of a braided `G`-crossed extension** realise its symmetry. -/
abbrev components : LiftRealisation L :=
  E.realisation ⟨inferInstance, hC⟩

/-- Their isomorphisms are the double braidings of the objects of `C` with those of degree `g`. -/
theorem components_twist (g : G) (b : C.carrier) (m : ((components hC E).module g).carrier) :
    ((components hC E).twist g b m).hom.hom =
      (E.crossed.trivialBraiding (E.incl.obj b) (E.graded.incl_obj_mem b) m.obj).hom ≫
        (E.crossed.braiding g m.obj m.property (E.incl.obj b)).hom ≫
          ((E.liftIso g).hom.app b).hom ▷ m.obj :=
  AlphaInductionSanity.component_twist E hC g b m

/-- They are multiplied by the tensor product of the extension. -/
theorem components_product {g h f : G} (e : g * h = f)
    (m : ((components hC E).module g).revBimod.carrier)
    (n : ((components hC E).module h).revBimod.carrier) :
    ((((components hC E).product e).functor.functor.obj m).obj n).obj = m.obj ⊗ n.obj :=
  rfl

end Extension

section NonDegenerate

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)
  {G : Type (max w t)} [Group G]
  (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier))

include hC

/-- **The setting of the source.** For a non-degenerate braided fusion category every lift has
a realisation, and any two are joined by equivalences carrying products to products. -/
theorem exists_realisation_unique :
    Nonempty (LiftRealisation L) ∧
      ∀ R R' : LiftRealisation L, ∃ Φ : ∀ g, (R.module g).revBimod ⟶ (R'.module g).revBimod,
        (∀ g, (Φ g).toFunctor.IsEquivalence) ∧
          ∀ {g h f : G} (e : g * h = f),
            (R.product e).IsInduced (R'.product e) (Φ g) (Φ h) (Φ f) :=
  ⟨LiftRealisation.nonempty L hC, LiftRealisation.exists_equivalence_isInduced hC⟩

/-- The fourth obstruction does not depend on the realisation or the associativity isomorphisms:
it is one class. -/
theorem existsUnique_obstruction :
    ∃! x : groupCohomology (trivialUnitsModule.{w, t} k G) 4, IsFourthObstruction L x :=
  LiftRealisation.existsUnique_isFourthObstruction L hC

variable {L} in
/-- The products of the realisation have associativity isomorphisms that satisfy the pentagon. -/
def HasPentagon (R : LiftRealisation L) : Prop :=
  ∃ a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m), BimodClass.AssocIso (R.product p) (R.product p') (R.product q)
        (R.product q'),
    ∀ {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl)
      (p₃ : l * n = ln) (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln)
      (p₇ : h * ln = hln) (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
      (b₁ : (R.module g).revBimod.carrier) (b₂ : (R.module h).revBimod.carrier)
      (b₃ : (R.module l).revBimod.carrier) (b₄ : (R.module n).revBimod.carrier),
      ((a p₄ p₃ p₈ p₉).iso (((R.product p₁).functor.functor.obj b₁).obj b₂) b₃ b₄).hom ≫
          ((a p₁ p₇ p₉ p₁₀).iso b₁ b₂ (((R.product p₃).functor.functor.obj b₃).obj b₄)).hom =
        ((R.product p₈).functor.functor.map ((a p₁ p₂ p₄ p₅).iso b₁ b₂ b₃).hom).app b₄ ≫
          ((a p₅ p₆ p₈ p₁₀).iso b₁ (((R.product p₂).functor.functor.obj b₂).obj b₃) b₄).hom ≫
            ((R.product p₁₀).functor.functor.obj b₁).map ((a p₂ p₃ p₆ p₇).iso b₂ b₃ b₄).hom

/-- The obstruction vanishes exactly when some realisation has associativity isomorphisms that
satisfy the pentagon. -/
theorem obstruction_eq_zero_iff {x : groupCohomology (trivialUnitsModule.{w, t} k G) 4}
    (hx : IsFourthObstruction L x) : x = 0 ↔ ∃ R : LiftRealisation L, HasPentagon R :=
  LiftRealisation.isFourthObstruction_eq_zero_iff hC hx

end NonDegenerate

section Inversion

open InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- **An obstruction that does not vanish**: a symmetry of the lines of `ℤ/3` by `(ℤ/3)²` has an
obstruction `x` that is not its own inverse, so neither `0` nor `-x` is its obstruction. -/
theorem exists_isFourthObstruction_not_neg :
    ∃ (L : MonoidalFunctor (Discrete (Multiplicative (ZMod 3 × ZMod 3)))
        (BraidedAutGroupoid ℂ lines.carrier))
      (x : groupCohomology (trivialUnitsModule.{0, 0} ℂ (Multiplicative (ZMod 3 × ZMod 3))) 4),
      IsFourthObstruction L x ∧ ¬ IsFourthObstruction L 0 ∧ ¬ IsFourthObstruction L (-x) := by
  obtain ⟨z, hz⟩ := FourthInvariant.CyclicLines.exists_unitsOfCocycle₄_eq_phase
  have h := FourthInvariant.CyclicLines.isFourthObstruction_lift hz
  have hne := FourthInvariant.CyclicLines.π_ne_neg hz
  have key := LiftRealisation.existsUnique_isFourthObstruction
    FourthInvariant.CyclicLines.lineCocycle.lift lines_hasTrivialMugerCenter
  exact ⟨_, _, h, fun h₀ => hne (by rw [key.unique h h₀, neg_zero]),
    fun h' => hne (key.unique h h')⟩

open FourthInvariant.CyclicLines in
/-- **The value of an obstruction.** Let the lines of `ℤ/3` be braided by `ζ^(a b)`, and let the
lines of degree `d(g, h)` be a cocycle of `(ℤ/3)²`. The lift that they twist has the class of
`ζ^(-d(g, h) d(l, n))` as its fourth obstruction, and not the inverse class. -/
theorem isFourthObstruction_lineCocycle
    {z : groupCohomology.cocycles (trivialUnitsModule.{0, 0} ℂ Plane) 4}
    (hz : ∀ g h l n : Plane, Additive.toMul (groupCohomology.iCocycles _ 4 z ![g, h, l, n]).down =
      character (-(degree g h * degree l n))) :
    IsFourthObstruction lineCocycle.lift (groupCohomology.π _ 4 z) ∧
      ¬ IsFourthObstruction lineCocycle.lift (-groupCohomology.π _ 4 z) := by
  have hz' : unitsOfCocycle₄ z = phase :=
    funext fun g => funext fun h => funext fun l => funext fun n => hz g h l n
  have h := isFourthObstruction_lift hz'
  exact ⟨h, fun h' => π_ne_neg hz' ((LiftRealisation.existsUnique_isFourthObstruction
    lineCocycle.lift lines_hasTrivialMugerCenter).unique h h')⟩

/-- **A failed realisation**: with identities in place of the double braidings `C` realises no
degree of the trivial lift, for the lines of `ℤ/3`. -/
theorem isEmpty_trivialTwists {G : Type t} [Group G] (g : G) :
    IsEmpty { R : LiftRealisation (trivialLift ℂ lines G) //
      R.module g = SemisimpleModuleCat.self lines ∧
        ∀ (b : lines.carrier) (m : (R.module g).carrier), (R.twist g b m).hom = 𝟙 _ } :=
  InversionExample.isEmpty_trivialTwists g

/-- **A realisation of a lift that is not trivial**: inversion on the lines of `ℤ/3`, realised by
no regular module category, with one obstruction. -/
theorem exists_realisation_inversion :
    ∃ L : MonoidalFunctor (Discrete Two) (BraidedAutGroupoid ℂ lines.carrier),
      Nonempty (LiftRealisation L) ∧
      IsEmpty { R : LiftRealisation L // R.module Two.gen = SemisimpleModuleCat.self lines } ∧
      ∃! x : groupCohomology (trivialUnitsModule.{0, 1} ℂ Two) 4, IsFourthObstruction L x :=
  exists_liftRealisation_inversion

end Inversion

/-- The coefficients are those of the obstructions of graded extensions, in a larger universe. -/
theorem exists_iso_unitsModule (k G : Type w) [Field k] [Group G] :
    ∃ e : trivialUnitsModule.{w, w} k G ≅ unitsModule k G,
      ∀ x : ULift.{w} (Additive kˣ), e.hom.hom x = x.down :=
  SharedLemmasB.UnitsCoefficients.exists_iso k G

end TensorCat.LiftRealisationSanity

end
