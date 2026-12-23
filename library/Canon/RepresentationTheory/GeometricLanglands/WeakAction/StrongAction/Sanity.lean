import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.Forgetful
import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.GroupAlgebra
import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.Exterior
import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.Generator
import Canon.Lemmas.ComplementaryLemmas.StrongSystem.Models.TrivialGroup
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.StrongAction
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Localization.Bifunctor
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

universe w v u u' u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) {h e f : L}

/-- For an `sl₂`-triple `(h, e, f)`, `0 ∉ Σ`: `e + z(f)` misses `0` as `[e, f] = h ≠ 0`.
Catalogue: rt-con-varieties. -/
theorem zero_notMem_kostantSigma (ht : IsSl2Triple h e f) :
    (0 : Module.Dual K L) ∉ kostantSigma B hB e f := by
  rintro ⟨x, hx, h0⟩
  obtain rfl : x = 0 := (B.toDual hB).injective (h0.trans (map_zero _).symm)
  simp only [Set.mem_ofPred_eq, zero_sub, lie_neg, neg_eq_zero] at hx
  exact ht.h_ne_zero (by rw [← ht.lie_e_f, ← lie_skew, hx, neg_zero])

/-- `e + f ∈ Σ`: `f` lies in its own centraliser.
Catalogue: rt-con-varieties. -/
theorem toDual_add_mem_kostantSigma : B.toDual hB (e + f) ∈ kostantSigma B hB e f :=
  ⟨e + f, by simp only [Set.mem_ofPred_eq, add_sub_cancel_left, lie_self], rfl⟩

/-- `0 ∈ Υ` iff `e ∈ 𝔟⁻` (for the principal nilpotent `e ∉ 𝔟⁻`, `0 ∉ Υ`).
Catalogue: rt-con-varieties. -/
theorem zero_mem_kostantUpsilon_iff (bm : LieSubalgebra K L) :
    (0 : Module.Dual K L) ∈ kostantUpsilon B hB e bm ↔ e ∈ bm := by
  constructor
  · rintro ⟨x, hx, h0⟩
    obtain rfl : x = 0 := (B.toDual hB).injective (h0.trans (map_zero _).symm)
    simpa only [Set.mem_ofPred_eq, zero_sub, neg_mem_iff] using hx
  · intro he
    exact ⟨0, by simpa only [Set.mem_ofPred_eq, zero_sub, neg_mem_iff] using he, map_zero _⟩

/-- `e + f ∈ Υ` when `f ∈ 𝔟⁻`.
Catalogue: rt-con-varieties. -/
theorem toDual_add_mem_kostantUpsilon (bm : LieSubalgebra K L) (hf : f ∈ bm) :
    B.toDual hB (e + f) ∈ kostantUpsilon B hB e bm :=
  ⟨e + f, by simpa only [Set.mem_ofPred_eq, add_sub_cancel_left] using hf, rfl⟩

end LieAlgebra

namespace CategoryTheory.MonoidalCategory

section Bifiltration

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalCategory Q] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalCategory M] [MonoidalRightAction Q M]

/-- Restriction to the generic point is `Q`-balanced through `M = Vect`:
`(q ⊙ G)|_gen ≅ ((k ⊙ q) ⊠ G)`.
Catalogue: rt-def-bifiltration. -/
theorem Bifiltration.nonempty_generic_actionObj {C : Type (u + 1)} [Category.{u} C]
    [Preadditive C] [Linear k C] (b : Bifiltration k Q M C) (q : Q) (G : b.BiFil) :
    Nonempty (b.generic.obj (q ⊙ₗ G) ≅
      b.equiv.functor.obj ((b.tensor.functor.functor.obj (𝟙_ M ⊙ᵣ q)).obj G)) :=
  ⟨b.equiv.functor.mapIso (b.tensor.functor.balancing (𝟙_ M) q G).symm⟩

/-- The regular bifiltration of `M`, with `BiFil M = Q` and restriction `q ↦ k ⊙ q`. -/
def regularBifiltration (hQ : PrTensor.IsCocontinuousBilinear k (curriedTensor Q))
    (hM : IsLocallyPresentable.{u} M)
    (h : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction Q M)) :
    Bifiltration k Q M M where
  BiFil := Q
  isCocontinuousBilinear := hQ
  tensor := ⟨M, _, PrTensor.isRelativeDeligneKellyProduct_ofRightAction hM h⟩
  equiv := Equivalence.refl
  linear_equiv := inferInstanceAs ((𝟭 M).Linear k)

section RepresentationBifiltration

variable (k : Type u) [Field k] (G : Type) [Monoid G]

attribute [local instance] endofunctorMonoidalCategory

/-- Representations of `G` act on vector spaces from the right, `V ⊙ W = V ⊗ W`. -/
abbrev bifiltrationRepAction : MonoidalRightAction (Action (ModuleCat.{u} k) G) (ModuleCat.{u} k) :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (Action.forget (ModuleCat.{u} k) G ⋙ tensoringRight (ModuleCat.{u} k))

/-- The regular bifiltration of vector spaces over the representations of `G`. -/
def repBifiltration :
    letI := bifiltrationRepAction k G
    Bifiltration k (Action (ModuleCat.{u} k) G) (ModuleCat.{u} k) (ModuleCat.{u} k) :=
  letI := bifiltrationRepAction k G
  have hV := (PrTensor.isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
  have hF : PrTensor.IsCocontinuousLinear k (Action.forget (ModuleCat.{u} k) G) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  regularBifiltration
    (PrTensorLemmas.isPrTensor_action k G).isCocontinuousBilinear_curriedTensor
    (PrTensorLemmas.isLocallyPresentable_moduleCat k)
    ⟨fun V => hV.2 ((Action.forget _ G).obj V), fun V => hF.comp k (hV.1 V)⟩

/-- Every vector space `V` carries a bifiltration for it, by `G` acting trivially on `V`.
Catalogue: rt-def-bifiltration. -/
theorem repBifiltration_nonempty_onObject (V : ModuleCat.{u} k) :
    letI := bifiltrationRepAction k G
    Nonempty ((repBifiltration k G).OnObject V) :=
  ⟨⟨Action.trivial G V, λ_ V⟩⟩

/-- An object of `BiFil` that restricts to the zero space is zero.
Catalogue: rt-def-bifiltration. -/
theorem repBifiltration_subsingleton_of_onObject
    (W : letI := bifiltrationRepAction k G; (repBifiltration k G).OnObject (ModuleCat.of k PUnit)) :
    Subsingleton (W.1 : Action (ModuleCat.{u} k) G).V :=
  (((λ_ W.1.V).symm ≪≫ W.2).toLinearEquiv).toEquiv.subsingleton

end RepresentationBifiltration

section GradedBifiltration

open ComplementaryLemmas.BalancedAction ComplementaryLemmas.ComoduleAction

attribute [local instance] leftAction rightAction preadditive linear

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- Over the `G`-graded vector spaces, the tensor product of the vector spaces with
themselves is the category of representations of `G`. -/
def gradedBifiltration : Bifiltration k (ComodCat.{u} k (MonoidAlgebra k G)) (ModuleCat.{u} k)
    (ModuleCat.{u} (MonoidAlgebra k G)) where
  BiFil := ModuleCat.{u} k
  isCocontinuousBilinear := isCocontinuousBilinear_curriedAction k (MonoidAlgebra k G)
  tensor := relativeProduct k (MonoidAlgebra k G)
  equiv := Equivalence.refl
  linear_equiv := inferInstanceAs ((𝟭 (ModuleCat.{u} (MonoidAlgebra k G))).Linear k)

/-- The objects of `C` are built from the objects `m ⊠ F` by colimits: for a nontrivial group `G`
the trivial representation is none of them. -/
theorem gradedBifiltration_isEmpty_iso [Nontrivial G] (m F : ModuleCat.{u} k) :
    IsEmpty (ModuleCat.of (MonoidAlgebra k G) (Representation.trivial k G k).asModule ≅
      (gradedBifiltration k G).equiv.functor.obj
        (((gradedBifiltration k G).tensor.functor.functor.obj m).obj F)) :=
  isEmpty_trivial_iso m F

end GradedBifiltration

end Bifiltration

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- Every `Q`-module carries the tautological strong action of `H = Q` (`ι = id`).
Catalogue: rt-def-strong-action-group-category. -/
theorem StrongFilteredAction.nonempty_id (Q : Type u₁) [Category.{v₁} Q] [MonoidalCategory Q]
    (FilC : Type u₃) [Category.{v₃} FilC] [MonoidalLeftAction Q FilC] :
    Nonempty (StrongFilteredAction Q Q FilC (𝟭 Q)) :=
  ⟨{ restrict := Iso.refl _
     restrict_unit := fun X => by
       change 𝟙 (𝟙_ Q ⊙ₗ X) = _
       simp only [Functor.id_obj, Functor.LaxMonoidal.id_ε, MonoidalLeftAction.id_actionHomLeft,
         Category.comp_id, Iso.hom_inv_id]
     restrict_assoc := fun q q' X => by
       change 𝟙 _ = (αₗ q q' X).hom ≫ q ⊴ₗ 𝟙 (q' ⊙ₗ X) ≫ 𝟙 _ ≫ (αₗ q q' X).inv ≫ _
       simp only [MonoidalLeftAction.actionHomRight_id, Functor.LaxMonoidal.id_μ,
         MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.hom_inv_id_assoc,
         Functor.id_obj] }⟩

/-- Non-instance: the regular `ℤ/2`-module has no strong action of an `H` through which `ℤ/2`
acts trivially (`ι` the trivial monoidal functor), as `q ⊗ X ≇ X` for `q ≠ 1`.
Catalogue: rt-def-strong-action-group-category. -/
theorem StrongFilteredAction.isEmpty_trivial :
    IsEmpty (StrongFilteredAction (Discrete Z2) (Discrete Z2) (Discrete Z2)
      (Discrete.monoidalFunctor (1 : Z2 →* Z2))) := by
  refine ⟨fun s => ?_⟩
  have h := Discrete.eq_of_hom (((s.restrict.app (Discrete.mk (Multiplicative.ofAdd 1))).app
    (Discrete.mk 1)) ≪≫ s.action.actionUnitIso _).hom
  change Multiplicative.ofAdd (1 : ZMod 2) * 1 = 1 at h
  exact absurd h (by decide)

/-- If `Q = ℤ/2` acts through `H i = pt`, every level of a strong system has `q ⊙ X ≅ X`.
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
theorem StrongFilteredSystem.nonempty_actionObj_iso_self
    (s : StrongFilteredSystem (Discrete Z2) (fun _ => Discrete PUnit)
      (fun _ => Discrete.monoidalFunctor (1 : Z2 →* PUnit)) (fun _ => 𝟭 _)
      (fun _ => Functor.rightUnitor _))
    (i : ℕ) (q : Discrete Z2) (X : s.fil i) : Nonempty (q ⊙ₗ X ≅ X) :=
  ⟨((s.strong i).restrict.app q).app X ≪≫ (s.strong i).action.actionUnitIso X⟩

section Transitions

open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear

variable {Q : Type u₁} [Category.{v₁} Q] [MonoidalCategory Q] {H : ℕ → Type u₂}
  [∀ i, Category.{v₂} (H i)] [∀ i, MonoidalCategory (H i)] {ι : ∀ i, Q ⥤ H i} [∀ i, (ι i).Monoidal]
  {π : ∀ i, H (i + 1) ⥤ H i} [∀ i, (π i).Monoidal] {πι : ∀ i, ι (i + 1) ⋙ π i ≅ ι i}
  (s : StrongFilteredSystem.{u₁, v₁, u₂, v₂, u₃} Q H ι π πι)

/-- The functor `oblv : Fil C_{Kᵢ} → Fil C_{Kᵢ₊₁}`. -/
def StrongFilteredSystem.transition (i : ℕ) : s.fil i ⥤ s.fil (i + 1) :=
  letI := (s.strong i).action
  letI := (s.strong (i + 1)).action
  (s.oblv i).toFunctor

/-- The structure isomorphism `oblv(π(h) ⊙ X) ≅ h ⊙ oblv(X)`. -/
def StrongFilteredSystem.transitionIso (i : ℕ) (h : H (i + 1)) (X : s.fil i) :
    (s.transition i).obj ((s.strong i).action.actionObj ((π i).obj h) X) ≅
      (s.strong (i + 1)).action.actionObj h ((s.transition i).obj X) :=
  letI := (s.strong i).action
  letI := (s.strong (i + 1)).action
  { hom := δₗ (s.oblv i).toFunctor h X
    inv := μₗ (s.oblv i).toFunctor h X
    hom_inv_id := δₗ_comp_μₗ (s.oblv i).toFunctor h X
    inv_hom_id := μₗ_comp_δₗ (s.oblv i).toFunctor h X }

/-- Compatibility composes: `oblv ∘ oblv` is `H (i+2)`-linear through `π i ∘ π (i+1)`.
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
theorem StrongFilteredSystem.nonempty_oblv_oblv_linear (i : ℕ) (h : H (i + 1 + 1)) (X : s.fil i) :
    Nonempty ((s.transition (i + 1)).obj ((s.transition i).obj
        ((s.strong i).action.actionObj ((π i).obj ((π (i + 1)).obj h)) X)) ≅
      (s.strong (i + 1 + 1)).action.actionObj h
        ((s.transition (i + 1)).obj ((s.transition i).obj X))) :=
  ⟨(s.transition (i + 1)).mapIso (s.transitionIso i ((π (i + 1)).obj h) X) ≪≫
    s.transitionIso (i + 1) h _⟩

/-- The transitions are `Q`-linear: `oblv(q ⊙ X) ≅ q ⊙ oblv X`, through `ι i = π i ∘ ι (i+1)`.
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
theorem StrongFilteredSystem.nonempty_oblv_actionObj_iso (i : ℕ) (q : Q) (X : s.fil i) :
    Nonempty ((s.transition i).obj (q ⊙ₗ X) ≅ q ⊙ₗ (s.transition i).obj X) := by
  let := (s.strong i).action
  let := (s.strong (i + 1)).action
  exact ⟨(s.transition i).mapIso (((s.strong i).restrict.app q).app X ≪≫
      ((curriedAction (H i) (s.fil i)).mapIso ((πι i).app q).symm).app X) ≪≫
    s.transitionIso i ((ι (i + 1)).obj q) X ≪≫
    (((s.strong (i + 1)).restrict.app q).app ((s.transition i).obj X)).symm⟩

/-- If all the quotients `K/Kᵢ` are the same, for example because `K` has one element, then an
action is one category: every transition is an equivalence.
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
theorem StrongFilteredSystem.isEquivalence_transition {H : Type u₂} [Category.{v₂} H]
    [MonoidalCategory H] {ι : Q ⥤ H} [ι.Monoidal] {πι : ℕ → (ι ⋙ 𝟭 H ≅ ι)}
    (s : StrongFilteredSystem.{u₁, v₁, u₂, v₂, u₃} Q (fun _ => H) (fun _ => ι) (fun _ => 𝟭 H) πι)
    (i : ℕ) : (s.transition i).IsEquivalence :=
  letI := (s.strong i).action
  letI := (s.strong (i + 1)).action
  have := s.isEquivalence_toInvariants i
  ComplementaryLemmas.StrongSystem.isEquivalence_of_toInvariants (s.oblv i)

end Transitions

/-- In a category with at most one morphism between any two objects every diagram
commutes, so a functor with isomorphisms `F (h ⊙ X) ≅ h ⊙ F X` is a module functor. -/
def moduleFunctorOfSubsingleton {H : Type u₁} [Category.{v₁} H] [MonoidalCategory H] {C : Type u₃}
    [Category.{v₃} C] [MonoidalLeftAction H C] {D : Type u₄} [Category.{v₄} D]
    [MonoidalLeftAction H D] [∀ X Y : D, Subsingleton (X ⟶ Y)] (F : C ⥤ D)
    (e : ∀ (h : H) (X : C), F.obj (h ⊙ₗ X) ≅ h ⊙ₗ F.obj X) : ModuleFunctor H C D where
  toFunctor := F
  leftLinear :=
    { μₗ := fun h X => (e h X).inv
      δₗ := fun h X => (e h X).hom
      μₗ_naturality_left := fun _ _ => Subsingleton.elim _ _
      μₗ_naturality_right := fun _ _ _ _ => Subsingleton.elim _ _
      μₗ_associativity := fun _ _ _ => Subsingleton.elim _ _
      μₗ_unitality := fun _ => Subsingleton.elim _ _
      δₗ_naturality_left := fun _ _ => Subsingleton.elim _ _
      δₗ_naturality_right := fun _ _ _ _ => Subsingleton.elim _ _
      δₗ_associativity := fun _ _ _ => Subsingleton.elim _ _
      δₗ_unitality_inv := fun _ => Subsingleton.elim _ _
      μₗ_comp_δₗ := fun _ _ => Subsingleton.elim _ _
      δₗ_comp_μₗ := fun _ _ => Subsingleton.elim _ _ }

open ComplementaryLemmas.StrongSystem TensorCat Functor.LeftLinear in
/-- Let every object of `H` come from `H'`, and let an `H'`-linear functor from `C` to `D`
be an equivalence, where `D` has at most one morphism between two objects. Then the `H'`-linear
functors from `H` to `D` are given by the objects of `C`. -/
theorem isEquivalence_toInvariants_of_subsingleton {H' : Type u₁} [Category.{v₁} H']
    [MonoidalCategory H'] {H : Type u₂} [Category.{v₂} H] [MonoidalCategory H] (π : H' ⥤ H)
    [π.Monoidal] [π.EssSurj] {C : Type u₃} [Category.{v₃} C] [MonoidalLeftAction H C]
    {D : Type u₄} [Category.{v₄} D] [MonoidalLeftAction H' D] [∀ X Y : D, Subsingleton (X ⟶ Y)]
    (F : ModuleFunctor H' (RestrictAlong π C) D) [F.toFunctor.IsEquivalence] :
    (toInvariants π F).IsEquivalence :=
  have _ (X Y : C) : Subsingleton (X ⟶ Y) :=
    ⟨fun _ _ => F.toFunctor.map_injective (Subsingleton.elim _ _)⟩
  { faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    full := ⟨fun {X Y} α =>
      ⟨(λₗ[H] X).inv ≫ F.toFunctor.preimage (α.natTrans.app (𝟙_ H)) ≫ (λₗ[H] Y).hom,
        ModuleFunctor.hom_ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩⟩
    essSurj := ⟨fun G =>
      let X : C := F.toFunctor.objPreimage (G.toFunctor.obj (𝟙_ H))
      let e (h : H) : π.obj (π.objPreimage h) ≅ h := π.objObjPreimageIso h
      let e' (h : H) : π.obj (π.objPreimage h) ⊗ 𝟙_ H ≅ h := ρ_ _ ≪≫ e h
      ⟨X, ⟨ModuleFunctor.isoMk
        (NatIso.ofComponents (fun h : H =>
          F.toFunctor.mapIso (((curriedAction H C).mapIso (e h).symm).app X) ≪≫
            (μₗIso F.toFunctor (π.objPreimage h) X).symm ≪≫
            ((curriedAction H' D).obj (π.objPreimage h)).mapIso
              (F.toFunctor.objObjPreimageIso _) ≪≫
            μₗIso G.toFunctor (π.objPreimage h) (𝟙_ H : H) ≪≫ G.toFunctor.mapIso (e' h))
        fun _ => Subsingleton.elim _ _) fun _ _ => Subsingleton.elim _ _⟩⟩⟩ }

section ConstantTower

/-- The grading lattice `ℤ` (characters of `𝔾ₘ`), written multiplicatively. -/
abbrev GrLat : Type := Multiplicative ℤ

/-- `Q`, the Picard groupoid of graded lines (discrete monoidal category on `ℤ`). -/
abbrev QGr : Type := Discrete GrLat

/-- `H = Q × K` for `K = ℤ/2`, discrete monoidal on `ℤ × ℤ/2`. -/
abbrev HGrK : Type := Discrete (GrLat × Z2)

/-- The monoidal inclusion `ι : Q → H = Q × K`, `ℚ(n) ↦ (ℚ(n), 1)` (central: `H` is
discrete on a commutative group). -/
abbrev ιGrK : QGr ⥤ HGrK := Discrete.monoidalFunctor (MonoidHom.inl GrLat Z2)

/-- `Fil C = H` with its regular `H`-action. -/
def FilGrK : Type := HGrK

instance : Category FilGrK := inferInstanceAs (Category HGrK)

/-- `Fil C = H` is discrete: parallel morphisms agree. -/
instance (X Y : FilGrK) : Subsingleton (X ⟶ Y) :=
  inferInstanceAs (Subsingleton ((show HGrK from X) ⟶ (show HGrK from Y)))

/-- The regular left action of `H` on `Fil C = H`. -/
instance filGrKHAction : MonoidalLeftAction HGrK FilGrK :=
  inferInstanceAs (MonoidalLeftAction HGrK HGrK)

/-- `Q` acts on `Fil C` through `ι`. -/
instance filGrKQAction : MonoidalLeftAction QGr FilGrK :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (ιGrK ⋙ MonoidalLeftAction.curriedActionMop HGrK FilGrK)

/-- Inhabitant: the strong action of `K = ℤ/2` on `Fil C = H = Q × K` (the regular module; `Q`
the graded lines, `ι = inl`), restricting along `ι` to the given `Q`-action (Raskin,
*W-algebras and Whittaker categories*, Definition A.17.1).
Catalogue: rt-def-strong-action-group-category. -/
def strongRegularGr : StrongFilteredAction QGr HGrK FilGrK ιGrK where
  action := filGrKHAction
  restrict := NatIso.ofComponents
    (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _))
    (fun _ => NatTrans.ext (funext fun _ => Subsingleton.elim _ _))
  restrict_unit _ := Subsingleton.elim _ _
  restrict_assoc _ _ _ := Subsingleton.elim _ _

/-- The identity of `Fil C`, as a module functor. -/
def constTowerOblv : ModuleFunctor HGrK (TensorCat.RestrictAlong (𝟭 HGrK) FilGrK) FilGrK :=
  moduleFunctorOfSubsingleton (C := TensorCat.RestrictAlong (𝟭 HGrK) FilGrK) (𝟭 FilGrK)
    fun _ _ => Iso.refl _

/-- Degenerate inhabitant: the constant tower on the regular strong action of `K = ℤ/2`
(`Kᵢ = 1` for all `i`, so `K/Kᵢ = ℤ/2`, `H i = Q × ℤ/2`, `π i = 𝟭`, `πι i` the right unitor,
`Fil C_{Kᵢ} = Q × ℤ/2` and `oblv i = 𝟭`): every structure map the system adds to its levels is
an identity (Raskin, *W-algebras and Whittaker categories*, Definition A.31.1). The
nondegenerate model is `strongZ2Tower`.
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
def strongConstTower : StrongFilteredSystem QGr (fun _ => HGrK) (fun _ => ιGrK)
    (fun _ => 𝟭 HGrK) (fun _ => Functor.rightUnitor ιGrK) where
  fil _ := FilGrK
  cat _ := inferInstance
  qAction _ := filGrKQAction
  strong _ := strongRegularGr
  oblv _ := constTowerOblv
  isEquivalence_toInvariants _ :=
    have : constTowerOblv.toFunctor.IsEquivalence := inferInstanceAs (𝟭 FilGrK).IsEquivalence
    isEquivalence_toInvariants_of_subsingleton (𝟭 HGrK) constTowerOblv

end ConstantTower

section Z2Tower

/-- `K/Kᵢ = ℤ/2^(i+1)`, written multiplicatively. -/
abbrev Z2Pow (i : ℕ) : Type := Multiplicative (ZMod (2 ^ (i + 1)))

/-- `H i = Q × K/Kᵢ`, discrete monoidal on `ℤ × ℤ/2^(i+1)`. -/
abbrev HTow (i : ℕ) : Type := Discrete (GrLat × Z2Pow i)

/-- The reduction `ℤ/2^(i+2) → ℤ/2^(i+1)`. -/
def redTow (i : ℕ) : Z2Pow (i + 1) →* Z2Pow i :=
  AddMonoidHom.toMultiplicative
    (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (i + 1))) (ZMod (2 ^ (i + 1)))).toAddMonoidHom

/-- The reduction `ℤ/2^(i+1) → ℤ/2`, through which `K` acts on `Fil C`. -/
def toZ2Tow (i : ℕ) : Z2Pow i →* Z2 :=
  AddMonoidHom.toMultiplicative
    (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero i)) (ZMod 2)).toAddMonoidHom

/-- `ι i = inl : Q → Q × K/Kᵢ`. -/
abbrev ιTow (i : ℕ) : QGr ⥤ HTow i := Discrete.monoidalFunctor (MonoidHom.inl GrLat (Z2Pow i))

/-- `π i = id × reduction : H (i+1) → H i`. -/
abbrev πTow (i : ℕ) : HTow (i + 1) ⥤ HTow i :=
  Discrete.monoidalFunctor ((MonoidHom.id GrLat).prodMap (redTow i))

/-- `π i ∘ ι (i+1) = ι i`. -/
def πιTow (i : ℕ) : ιTow (i + 1) ⋙ πTow i ≅ ιTow i :=
  NatIso.ofComponents (fun q => Discrete.eqToIso (by
    change ((MonoidHom.id GrLat).prodMap (redTow i)) (q.as, 1) = (q.as, 1)
    simp)) (fun _ => Subsingleton.elim _ _)

/-- `H i → Q × ℤ/2`, `id × reduction`. -/
abbrev ρTow (i : ℕ) : HTow i ⥤ HGrK :=
  Discrete.monoidalFunctor ((MonoidHom.id GrLat).prodMap (toZ2Tow i))

/-- `H i` acts on `Fil C = Q × ℤ/2` through `ρTow i`. -/
@[instance_reducible]
def filTowAction (i : ℕ) : MonoidalLeftAction (HTow i) FilGrK :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (ρTow i ⋙ MonoidalLeftAction.curriedActionMop HGrK FilGrK)

/-- The strong action of `K/Kᵢ = ℤ/2^(i+1)` on `Fil C = Q × ℤ/2` (level `i`). -/
def strongTowLevel (i : ℕ) : StrongFilteredAction QGr (HTow i) FilGrK (ιTow i) where
  action := filTowAction i
  restrict := NatIso.ofComponents
    (fun q => NatIso.ofComponents (fun X => eqToIso (by
      change Discrete.mk ((q.as, 1) * _) = Discrete.mk
        (((MonoidHom.id GrLat).prodMap (toZ2Tow i) (q.as, 1)) * _)
      simp)) (fun _ => Subsingleton.elim _ _))
    (fun _ => NatTrans.ext (funext fun _ => Subsingleton.elim _ _))
  restrict_unit _ := Subsingleton.elim _ _
  restrict_assoc _ _ _ := Subsingleton.elim _ _

instance (i : ℕ) : (πTow i).EssSurj where
  mem_essImage h :=
    have ⟨b, hb⟩ := ZMod.ringHom_surjective
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (i + 1))) (ZMod (2 ^ (i + 1))))
      (Multiplicative.toAdd h.as.2)
    ⟨⟨h.as.1, Multiplicative.ofAdd b⟩, ⟨Discrete.eqToIso (Prod.ext rfl
      (congrArg Multiplicative.ofAdd hb))⟩⟩

/-- The identity of `Fil C`, as a functor that is linear over `H (i + 1)`. -/
def towOblv (i : ℕ) :
    letI := filTowAction i
    letI := filTowAction (i + 1)
    ModuleFunctor (HTow (i + 1)) (TensorCat.RestrictAlong (πTow i) FilGrK) FilGrK :=
  letI := filTowAction i
  letI := filTowAction (i + 1)
  moduleFunctorOfSubsingleton (C := TensorCat.RestrictAlong (πTow i) FilGrK) (𝟭 FilGrK)
    fun h X => eqToIso (by
      change Discrete.mk (((MonoidHom.id GrLat).prodMap (toZ2Tow i)
          (((MonoidHom.id GrLat).prodMap (redTow i)) h.as)) * _) =
        Discrete.mk (((MonoidHom.id GrLat).prodMap (toZ2Tow (i + 1)) h.as) * _)
      have hc : (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero i)) (ZMod 2)).comp
          (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (i + 1))) (ZMod (2 ^ (i + 1)))) =
          ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero (i + 1))) (ZMod 2) :=
        Subsingleton.elim _ _
      rw [Discrete.mk.injEq]
      exact congrArg (· * X.as) (Prod.ext rfl
        (congrArg Multiplicative.ofAdd (RingHom.congr_fun hc (Multiplicative.toAdd h.as.2)))))

/-- `2^(i+1) ∈ ℤ/2^(i+2)` reduces to `0` in `ℤ/2^(i+1)`. -/
theorem redTow_ofAdd_two_pow (i : ℕ) :
    redTow i (Multiplicative.ofAdd ((2 ^ (i + 1) : ℕ) : ZMod (2 ^ (i + 1 + 1)))) = 1 := by
  change Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (i + 1)))
    (ZMod (2 ^ (i + 1))) ((2 ^ (i + 1) : ℕ) : ZMod (2 ^ (i + 1 + 1)))) = 1
  rw [map_natCast, ZMod.natCast_self]
  rfl

/-- `2^(i+1) ≠ 0` in `ℤ/2^(i+2)`. -/
theorem ofAdd_two_pow_ne_one (i : ℕ) :
    Multiplicative.ofAdd ((2 ^ (i + 1) : ℕ) : ZMod (2 ^ (i + 1 + 1))) ≠ 1 := by
  intro h
  have h' : ((2 ^ (i + 1) : ℕ) : ZMod (2 ^ (i + 1 + 1))) = 0 := congrArg Multiplicative.toAdd h
  rw [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h'
  omega

/-- Inhabitant: the strong action of `K = ℤ₂ = lim ℤ/2^(i+1)` (`Kᵢ = 2^(i+1) ℤ₂`) on
`Fil C = Q × ℤ/2`, `K` acting through `K → ℤ/2`: `H i = Q × ℤ/2^(i+1)`, `ι i = inl`, the
transitions `π i = id × (ℤ/2^(i+2) → ℤ/2^(i+1))` (not equivalences, `πTow_not_isEquivalence`),
`Fil C_{Kᵢ} = Fil C` as `Kᵢ` acts trivially, `oblv i = 𝟭`, linear as reduction to `ℤ/2`
factors through `π i` (Raskin, *W-algebras and Whittaker categories*, Definition A.31.1).
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
def strongZ2Tower : StrongFilteredSystem QGr HTow ιTow πTow πιTow where
  fil _ := FilGrK
  cat _ := inferInstance
  qAction _ := filGrKQAction
  strong := strongTowLevel
  oblv := towOblv
  isEquivalence_toInvariants i :=
    letI := filTowAction i
    letI := filTowAction (i + 1)
    have : (towOblv i).toFunctor.IsEquivalence := inferInstanceAs (𝟭 FilGrK).IsEquivalence
    isEquivalence_toInvariants_of_subsingleton (πTow i) (towOblv i)

/-- The model is a genuine tower: no transition `π i : ℤ/2^(i+2) → ℤ/2^(i+1)` is an equivalence
(`2^(i+1) ≠ 0` has the image of `0`), unlike the constant tower.
Catalogue: rt-def-strong-action-affine-group-scheme-filtered-category. -/
theorem πTow_not_isEquivalence (i : ℕ) : ¬ (πTow i).IsEquivalence := by
  intro hπ
  have e : (Discrete.mk (1, Multiplicative.ofAdd ((2 ^ (i + 1) : ℕ) : ZMod _)) : HTow (i + 1)) ≅
      Discrete.mk 1 :=
    (πTow i).preimageIso (Discrete.eqToIso (by
      change (((MonoidHom.id GrLat).prodMap (redTow i)) (1, _) : GrLat × Z2Pow i) =
        ((MonoidHom.id GrLat).prodMap (redTow i)) 1
      exact Prod.ext rfl ((redTow_ofAdd_two_pow i).trans (map_one _).symm)))
  exact ofAdd_two_pow_ne_one i (congrArg (fun x => x.2) (Discrete.eq_of_hom e.hom))

end Z2Tower

end CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.AffineGroupScheme.WeakAction

section PointFamily

open Limits ZeroObject CochainComplex.HomComplex

/-- The constant family at the point category `Discrete PUnit` over `k = A = ℚ`. -/
abbrev ptFamily : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (Discrete PUnit))

/-- Any two functors into the point category are isomorphic. -/
def ptIso {C : Type*} [Category C] (G G' : C ⥤ Discrete PUnit.{1}) : G ≅ G' :=
  NatIso.ofComponents (fun _ => eqToIso (Discrete.ext rfl)) (fun _ => Subsingleton.elim _ _)

/-- All parallel morphisms of the point family agree. -/
theorem ptHom_eq {R : CommAlgCat.{0} ℚ} {X Y : ptFamily.obj R} (f g : X ⟶ Y) : f = g := by
  rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl

/-- The (trivial) weak action of the trivial group scheme `Spec ℚ` on the point family. -/
def ptAction : WeakAction ℚ ℚ ptFamily where
  act R := (ptFamily.map (projH ℚ ℚ R)).toFunctor
  baseChange _ := ptIso _ _
  unitIso _ := ptIso _ _
  assocIso _ := ptIso _ _
  baseChange_id _ _ := ptHom_eq _ _
  baseChange_comp _ _ _ := ptHom_eq _ _
  unit_natural _ _ := ptHom_eq _ _
  assoc_natural _ _ := ptHom_eq _ _
  unit_right _ _ := ptHom_eq _ _
  unit_left _ _ := ptHom_eq _ _
  pentagon _ _ := ptHom_eq _ _

instance (X Y : ptAction.WeaklyEquivariant) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => WeaklyEquivariant.Hom.ext (ptHom_eq _ _)⟩

instance (X Y : ptAction.WeaklyEquivariant) : Unique (X ⟶ Y) where
  default := ⟨⟨⟨rfl⟩⟩, ptHom_eq _ _⟩
  uniq _ := Subsingleton.elim _ _

instance : Preadditive ptAction.WeaklyEquivariant where
  homGroup _ _ := (Equiv.equivPUnit.{_, 1} _).addCommGroup
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The unique weakly equivariant object of the point family. -/
def ptObj : ptAction.WeaklyEquivariant :=
  ⟨⟨PUnit.unit⟩, eqToIso (Discrete.ext rfl), ptHom_eq _ _⟩

/-- `C^{w,H}` of the point family is the zero category `Mod(0)`. -/
def ptToZero : ptAction.WeaklyEquivariant ⥤ ModuleCat.{0} PUnit where
  obj _ := ModuleCat.of PUnit PUnit
  map _ := 𝟙 _

instance : ptToZero.IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun _ => ⟨default,
    ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)⟩⟩
  essSurj := ⟨fun M => by
    have : Subsingleton M := Module.subsingleton PUnit M
    exact ⟨ptObj, ⟨(LinearEquiv.ofSubsingleton _ _).toModuleIso⟩⟩⟩

instance : HasFiniteProducts ptAction.WeaklyEquivariant :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence ptToZero⟩

instance : Abelian ptAction.WeaklyEquivariant := abelianOfEquivalence ptToZero

instance (J : Type) : HasColimitsOfShape (Discrete J) ptAction.WeaklyEquivariant :=
  Adjunction.hasColimitsOfShape_of_equivalence ptToZero

/-- The zero bifunctor on the zero category. -/
def ptAct : ptAction.WeaklyEquivariant ⥤ ptAction.WeaklyEquivariant ⥤ ptAction.WeaklyEquivariant :=
  (Functor.const _).obj ((Functor.const _).obj 0)

instance : ptAct.PreservesZeroMorphisms :=
  ⟨fun _ _ => NatTrans.ext (funext fun _ => Subsingleton.elim _ _)⟩

instance (V : ptAction.WeaklyEquivariant) : (ptAct.obj V).PreservesZeroMorphisms :=
  ⟨fun _ _ => Subsingleton.elim _ _⟩

instance (K L : CochainComplex ptAction.WeaklyEquivariant ℤ) :
    HomologicalComplex.HasMapBifunctor K L ptAct (ComplexShape.up ℤ) :=
  inferInstance

/-- Any two bifunctors into the zero category are isomorphic. -/
def ptBifunctorIso {C D : Type*} [Category C] [Category D]
    (G G' : C ⥤ D ⥤ ptAction.WeaklyEquivariant) : G ≅ G' :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents
    (fun _ => ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    (fun _ => Subsingleton.elim _ _))
    (fun _ => NatTrans.ext (funext fun _ => Subsingleton.elim _ _))

/-- Any two complexes of the zero category are isomorphic. -/
def ptComplexIso (K L : CochainComplex ptAction.WeaklyEquivariant ℤ) : K ≅ L where
  hom := 0
  inv := 0
  hom_inv_id := by ext; exact Subsingleton.elim _ _
  inv_hom_id := by ext; exact Subsingleton.elim _ _

end PointFamily

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {F : CommAlgCat.{u} k ⥤ Cat.{v, w}} (a : WeakAction k A F) {R : Type u'} [Category.{v} R]
  (act : R ⥤ a.WeaklyEquivariant ⥤ a.WeaklyEquivariant) (X₁ X₂ : a.WeaklyEquivariant)
  [(act.actionIHomFunctor X₁ X₂).IsRepresentable]

/-- Degenerate case: `Hom_C(X₁, X₂)` is terminal in `Rep(H)` when `X₂` is terminal.
Catalogue: rt-def-internal-hom-functor-rep-weakly-equivariant-objects. -/
theorem isTerminal_internalHom (h : Limits.IsTerminal X₂) :
    Nonempty (Limits.IsTerminal (internalHom a act X₁ X₂)) :=
  ⟨Limits.IsTerminal.ofUniqueHom
    (fun _ => (act.actionIHomRepr X₁ X₂).homEquiv.symm (h.from _))
    (fun _ _ => (act.actionIHomRepr X₁ X₂).homEquiv.injective (h.hom_ext _ _))⟩

/-- `Hom_{Rep H}(V, Hom_C(X₁, X₂)) ≃ Hom_{C^{w,H}}(V ∗ X₁, X₂)`.
Catalogue: rt-def-internal-hom-functor-rep-weakly-equivariant-objects. -/
theorem nonempty_internalHom_homEquiv (V : R) :
    Nonempty ((V ⟶ internalHom a act X₁ X₂) ≃ ((act.obj V).obj X₁ ⟶ X₂)) :=
  ⟨(act.actionIHomRepr X₁ X₂).homEquiv⟩

/-- The identification is natural in `V`.
Catalogue: rt-def-internal-hom-functor-rep-weakly-equivariant-objects. -/
theorem internalHom_homEquiv_comp {V V' : R} (f : V ⟶ V') (g : V' ⟶ internalHom a act X₁ X₂) :
    (act.actionIHomRepr X₁ X₂).homEquiv (f ≫ g) =
      (act.map f).app X₁ ≫ (act.actionIHomRepr X₁ X₂).homEquiv g :=
  (act.actionIHomRepr X₁ X₂).homEquiv_comp f g

end AlgebraicGeometry.AffineGroupScheme.WeakAction

namespace StrongActionMu2

open AlgebraicGeometry AffineGroupScheme

/-- `Vect = Vect_ℚ`. -/
abbrev VectQ : Type 1 := ModuleCat.{0} ℚ

/-- `ℤ/2 = μ₂(ℚ)`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- `O(μ₂) = ℚ[ℤ/2]`, the group algebra with its Hopf structure. -/
abbrev Amu : Type := MonoidAlgebra ℚ Z2

/-- The `ℚ`-points of `Spec R`. -/
abbrev Pts (R : CommAlgCat.{0} ℚ) : Type := R →ₐ[ℚ] ℚ

/-- The family `R ↦ (Spec R)(ℚ) → Vect_ℚ`, pullback by precomposition of points. -/
def muFamily : CommAlgCat.{0} ℚ ⥤ Cat.{0, 1} where
  obj R := Cat.of (Pts R → VectQ)
  map {R R'} f := (Pi.comap (fun _ : Pts R => VectQ) (fun χ : Pts R' => χ.comp f.hom)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pullbacks along equal composites agree. -/
theorem muFamily_comp_eq {R S S' T : CommAlgCat.{0} ℚ} {f : R ⟶ S} {g : S ⟶ T} {f' : R ⟶ S'}
    {g' : S' ⟶ T} (h : f ≫ g = f' ≫ g') :
    (muFamily.map f).toFunctor ⋙ (muFamily.map g).toFunctor =
      (muFamily.map f').toFunctor ⋙ (muFamily.map g').toFunctor := by
  change (muFamily.map (f ≫ g)).toFunctor = (muFamily.map (f' ≫ g')).toFunctor
  rw [h]

/-- Pullback along a composite equal to the identity is the identity. -/
theorem muFamily_comp_eq_id {R S : CommAlgCat.{0} ℚ} {f : R ⟶ S} {g : S ⟶ R}
    (h : f ≫ g = 𝟙 R) : (muFamily.map f).toFunctor ⋙ (muFamily.map g).toFunctor = 𝟭 _ := by
  change (muFamily.map (f ≫ g)).toFunctor = (muFamily.map (𝟙 R)).toFunctor
  rw [h]

/-- The unit section of `H × Spec R → Spec R`. -/
theorem projH_comp_unitSection (R : CommAlgCat.{0} ℚ) :
    projH ℚ Amu R ≫ unitSection ℚ Amu R = 𝟙 R := by
  ext x
  change Algebra.TensorProduct.rid ℚ ℚ R (x ⊗ₜ[ℚ] Bialgebra.counitAlgHom ℚ Amu 1) = x
  simp

/-- Associativity of the projection against the multiplication. -/
theorem projH_comp_projH (R : CommAlgCat.{0} ℚ) :
    projH ℚ Amu R ≫ projH ℚ Amu (prodH ℚ Amu R) = projH ℚ Amu R ≫ multH ℚ Amu R := by
  ext x
  simp [multH, comulH, Algebra.TensorProduct.one_def]

/-- The projection is natural in `R`. -/
theorem comp_projH {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') :
    f ≫ projH ℚ Amu R' = projH ℚ Amu R ≫ prodMapH ℚ Amu f := by
  ext x
  simp [prodMapH]

/-- The weak action of `μ₂` on `Vect_ℚ` (trivial on each fibre: `act R` is pullback along
the projection), every constraint an `eqToIso`. -/
def muAction : WeakAction ℚ Amu muFamily where
  act R := (muFamily.map (projH ℚ Amu R)).toFunctor
  baseChange f := eqToIso (muFamily_comp_eq (comp_projH f))
  unitIso R := eqToIso (muFamily_comp_eq_id (projH_comp_unitSection R))
  assocIso R := eqToIso (muFamily_comp_eq (projH_comp_projH R))
  baseChange_id _ _ := by (dsimp only [eqToIso]; simp only [eqToHom_app])
  baseChange_comp _ _ _ := by
    (dsimp only [eqToIso]; simp only [eqToHom_app, eqToHom_map, eqToHom_trans])
  unit_natural _ _ := by
    (dsimp only [eqToIso]; simp only [eqToHom_app, eqToHom_map, eqToHom_trans])
  assoc_natural _ _ := by
    (dsimp only [eqToIso]; simp only [eqToHom_app, eqToHom_map, eqToHom_trans])
  unit_right _ _ := by
    (dsimp only [eqToIso]; simp only [eqToHom_app, eqToHom_map, eqToHom_trans])
  unit_left _ _ := by
    (dsimp only [eqToIso]; simp only [eqToHom_app, eqToHom_map, eqToHom_trans])
  pentagon _ _ := by
    (dsimp only [eqToIso]; simp only [eqToHom_app, eqToHom_map, eqToHom_trans])

/-- The generator `-1 ∈ μ₂(ℚ)`. -/
abbrev sg : Z2 := Multiplicative.ofAdd 1

theorem z2_cases (g : Z2) : g = 1 ∨ g = sg := by revert g; decide

theorem sg_mul_sg : sg * sg = 1 := by decide

theorem z2_mul_self (g : Z2) : g * g = 1 := by revert g; decide

/-- The character `h ↦ ±1` of `ℤ/2` indexed by `g` (trivial for `g = 1`, sign else). -/
def chr (g : Z2) : Z2 →* ℚ where
  toFun h := if g = 1 ∨ h = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases a with rfl | rfl <;>
      rcases z2_cases b with rfl | rfl <;> simp [sg_mul_sg]

theorem chr_mul (g₁ g₂ h : Z2) : chr (g₁ * g₂) h = chr g₁ h * chr g₂ h := by
  rcases z2_cases g₁ with rfl | rfl <;> rcases z2_cases g₂ with rfl | rfl <;>
    rcases z2_cases h with rfl | rfl <;> simp [chr, sg_mul_sg]

/-- The points of `H`. -/
abbrev Pt1 : Type := Pts (prodH ℚ Amu (pt ℚ))

/-- The points of `H × H`. -/
abbrev Pt2 : Type := Pts (prodH ℚ Amu (prodH ℚ Amu (pt ℚ)))

/-- A point of `H` evaluated at the generator. -/
def sv (ψ : Pt1) : ℚ := ψ ((1 : ℚ) ⊗ₜ[ℚ] (MonoidAlgebra.single sg (1 : ℚ) : Amu))

theorem sv_mul_self (ψ : Pt1) : sv ψ * sv ψ = 1 := by
  rw [sv, ← map_mul]
  change ψ (((1 : ℚ) ⊗ₜ[ℚ] (MonoidAlgebra.single sg (1 : ℚ) : Amu)) *
    ((1 : ℚ) ⊗ₜ[ℚ] (MonoidAlgebra.single sg (1 : ℚ) : Amu))) = 1
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, MonoidAlgebra.single_mul_single, sg_mul_sg,
    one_mul, ← MonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
  exact map_one ψ

theorem sv_cases (ψ : Pt1) : sv ψ = 1 ∨ sv ψ = -1 := mul_self_eq_one_iff.mp (sv_mul_self ψ)

/-- A point of `H` as an element of `ℤ/2`. -/
def dec (ψ : Pt1) : Z2 := if sv ψ = 1 then 1 else sg

/-- An element of `ℤ/2` as a point of `H`. -/
def enc (g : Z2) : Pt1 :=
  (MonoidAlgebra.lift ℚ ℚ Z2 (chr g)).comp (Algebra.TensorProduct.lid ℚ Amu).toAlgHom

theorem sv_enc (g : Z2) : sv (enc g) = chr g sg := by
  simp [sv, enc]

/-- A point of `H` is determined by its value at the generator. -/
theorem pt1_ext {ψ ψ' : Pt1} (h : sv ψ = sv ψ') : ψ = ψ' := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply MonoidAlgebra.algHom_ext
    · intro m
      rcases z2_cases m with rfl | rfl
      · change ψ ((1 : ℚ) ⊗ₜ[ℚ] (MonoidAlgebra.single 1 (1 : ℚ) : Amu)) =
          ψ' ((1 : ℚ) ⊗ₜ[ℚ] (MonoidAlgebra.single 1 (1 : ℚ) : Amu))
        rw [← MonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def, map_one, map_one]
      · exact h
    · exact Subsingleton.elim _ _

theorem dec_enc (g : Z2) : dec (enc g) = g := by
  rcases z2_cases g with rfl | rfl <;> simp [dec, sv_enc, chr]
  norm_num

theorem sv_dec (ψ : Pt1) : chr (dec ψ) sg = sv ψ := by
  rcases sv_cases ψ with h | h <;> simp [dec, h, chr]
  norm_num

theorem enc_dec (ψ : Pt1) : enc (dec ψ) = ψ := pt1_ext (by rw [sv_enc, sv_dec])

theorem dec_of_sv {ψ₁ ψ₂ ψ₃ : Pt1} (h : sv ψ₃ = sv ψ₁ * sv ψ₂) :
    dec ψ₃ = dec ψ₁ * dec ψ₂ := by
  rcases sv_cases ψ₁ with h₁ | h₁ <;> rcases sv_cases ψ₂ with h₂ | h₂ <;>
    simp [dec, h, h₁, h₂, sg_mul_sg]
  norm_num

/-- The multiplication of `H` on points. -/
theorem sv_multH (ψ : Pt2) : sv (ψ.comp (multH ℚ Amu (pt ℚ)).hom) =
    sv (ψ.comp (projH ℚ Amu (prodH ℚ Amu (pt ℚ))).hom) *
      sv (ψ.comp (prodMapH ℚ Amu (projH ℚ Amu (pt ℚ))).hom) := by
  simp only [sv, AlgHom.comp_apply, ← map_mul]
  congr 1
  simp [multH, comulH, prodMapH, Algebra.TensorProduct.tmul_mul_tmul]

/-- A pair of elements of `ℤ/2` as a point of `H × H`. -/
def enc2 (g₁ g₂ : Z2) : Pt2 :=
  Algebra.TensorProduct.lift (enc g₁) (MonoidAlgebra.lift ℚ ℚ Z2 (chr g₂))
    (fun _ _ => Commute.all _ _)

theorem enc2_projH (g₁ g₂ : Z2) :
    (enc2 g₁ g₂).comp (projH ℚ Amu (prodH ℚ Amu (pt ℚ))).hom = enc g₁ :=
  pt1_ext (by simp [sv, enc2])

theorem enc2_prodMapH (g₁ g₂ : Z2) :
    (enc2 g₁ g₂).comp (prodMapH ℚ Amu (projH ℚ Amu (pt ℚ))).hom = enc g₂ :=
  pt1_ext (by simp [sv, enc2, prodMapH, enc])

theorem enc2_multH (g₁ g₂ : Z2) :
    (enc2 g₁ g₂).comp (multH ℚ Amu (pt ℚ)).hom = enc (g₁ * g₂) :=
  pt1_ext (by rw [sv_multH, enc2_projH, enc2_prodMapH, sv_enc, sv_enc, sv_enc, chr_mul])

/-- Families of vector spaces are preadditive. -/
instance piPreadditive {I : Type} : Preadditive (I → VectQ) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f g h := funext fun i => Preadditive.add_comp _ _ _ (f i) (g i) (h i)
  comp_add _ _ _ f g h := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (h i)

instance (R : CommAlgCat.{0} ℚ) : Preadditive (muFamily.obj R) :=
  inferInstanceAs (Preadditive (Pts R → VectQ))

instance {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') : (muFamily.map f).toFunctor.Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

instance : (muAction.act (pt ℚ)).Additive := ⟨fun {_ _ _ _} => rfl⟩

theorem fam_comp_apply {R : CommAlgCat.{0} ℚ} {M N P : muFamily.obj R} (f : M ⟶ N)
    (g : N ⟶ P) (χ : Pts R) : (f ≫ g) χ = f χ ≫ g χ := rfl

theorem fam_eqToHom_apply {R : CommAlgCat.{0} ℚ} {M N : muFamily.obj R} (h : M = N)
    (χ : Pts R) : (eqToHom h : M ⟶ N) χ = eqToHom (congrFun h χ) := by
  subst h
  rfl

theorem fam_map_apply {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') {M N : muFamily.obj R}
    (h : M ⟶ N) (χ : Pts R') : (muFamily.map f).toFunctor.map h χ = h (χ.comp f.hom) := rfl

/-- `C^{w,H}` for `H = μ₂` acting on `Vect_ℚ`. -/
abbrev WE : Type 1 := muAction.WeaklyEquivariant

/-- The equivariant maps, an additive subgroup. -/
def eqSub (X Y : WE) : AddSubgroup (X.obj ⟶ Y.obj) where
  carrier := {h | (muAction.act (pt ℚ)).map h ≫ Y.iso.hom =
    X.iso.hom ≫ (tautological ℚ Amu muFamily (pt ℚ)).map h}
  zero_mem' := by
    change (muAction.act (pt ℚ)).map 0 ≫ Y.iso.hom =
      X.iso.hom ≫ (tautological ℚ Amu muFamily (pt ℚ)).map 0
    simp only [Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
  add_mem' {f g} hf hg := by
    change (muAction.act (pt ℚ)).map f ≫ Y.iso.hom = _ at hf
    change (muAction.act (pt ℚ)).map g ≫ Y.iso.hom = _ at hg
    change (muAction.act (pt ℚ)).map (f + g) ≫ Y.iso.hom =
      X.iso.hom ≫ (tautological ℚ Amu muFamily (pt ℚ)).map (f + g)
    rw [Functor.map_add, Preadditive.add_comp, hf, hg, ← Preadditive.comp_add,
      ← Functor.map_add]
  neg_mem' {f} hf := by
    change (muAction.act (pt ℚ)).map f ≫ Y.iso.hom = _ at hf
    change (muAction.act (pt ℚ)).map (-f) ≫ Y.iso.hom =
      X.iso.hom ≫ (tautological ℚ Amu muFamily (pt ℚ)).map (-f)
    rw [Functor.map_neg, Preadditive.neg_comp, hf, ← Preadditive.comp_neg, ← Functor.map_neg]

/-- Morphisms of `C^{w,H}` are the equivariant maps. -/
def weHomEquiv (X Y : WE) : (X ⟶ Y) ≃ eqSub X Y where
  toFun f := ⟨f.hom, f.comm⟩
  invFun h := ⟨h.1, h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (X Y : WE) : AddCommGroup (X ⟶ Y) := (weHomEquiv X Y).addCommGroup

/-- `C^{w,H}` is preadditive. -/
instance : Preadditive WE where
  add_comp _ _ _ _ _ _ :=
    WeakAction.WeaklyEquivariant.Hom.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ :=
    WeakAction.WeaklyEquivariant.Hom.ext (Preadditive.comp_add _ _ _ _ _ _)

instance : muAction.forget.Additive := ⟨rfl⟩

/-- The base point of `pt`. -/
def χ₀ : Pts (pt ℚ) := AlgHom.id ℚ ℚ

/-- Transport between the (equal) points of `pt`. -/
def tr (M : Pts (pt ℚ) → VectQ) (χ χ' : Pts (pt ℚ)) : M χ ⟶ M χ' :=
  eqToHom (congrArg M (Subsingleton.elim χ χ'))

/-- An endomorphism at a point, conjugated to the base point. -/
def conj (M : Pts (pt ℚ) → VectQ) {χ : Pts (pt ℚ)} (f : M χ ⟶ M χ) : M χ₀ ⟶ M χ₀ :=
  tr M χ₀ χ ≫ f ≫ tr M χ χ₀

theorem tr_self (M : Pts (pt ℚ) → VectQ) (χ : Pts (pt ℚ)) : tr M χ χ = 𝟙 _ := eqToHom_refl _ _

theorem conj_of_eq {M : Pts (pt ℚ) → VectQ} {a b c : Pts (pt ℚ)} (A : M a ⟶ M a)
    (B : M b ⟶ M b) (C : M c ⟶ M c)
    (h : tr M b a ≫ A ≫ tr M a c = B ≫ tr M b c ≫ C) : conj M A = conj M B ≫ conj M C := by
  obtain rfl : a = χ₀ := Subsingleton.elim _ _
  obtain rfl : b = χ₀ := Subsingleton.elim _ _
  obtain rfl : c = χ₀ := Subsingleton.elim _ _
  simpa [conj, tr_self] using h

theorem conj_full {M N : Pts (pt ℚ) → VectQ} {a : Pts (pt ℚ)} (A : M a ⟶ M a)
    (B : N a ⟶ N a) (R : M χ₀ ⟶ N χ₀) (h : conj M A ≫ R = R ≫ conj N B) :
    (tr M a χ₀ ≫ R ≫ tr N χ₀ a) ≫ B = A ≫ tr M a χ₀ ≫ R ≫ tr N χ₀ a := by
  obtain rfl : a = χ₀ := Subsingleton.elim _ _
  simpa [conj, tr_self] using h.symm

/-- The action of a point `ψ` of `H` on the fibre of `X` at the base point. -/
def φ (X : WE) (ψ : Pt1) : X.obj χ₀ ⟶ X.obj χ₀ :=
  conj X.obj (χ := ψ.comp (projH ℚ Amu (pt ℚ)).hom) (X.iso.hom ψ)

def φIso (X : WE) (ψ : Pt1) : X.obj χ₀ ≅ X.obj χ₀ :=
  eqToIso (congrArg X.obj (Subsingleton.elim _ _)) ≪≫
    Pi.isoApp (C := fun _ => VectQ) X.iso ψ ≪≫ eqToIso (congrArg X.obj (Subsingleton.elim _ _))

instance (X : WE) (ψ : Pt1) : IsIso (φ X ψ) := (φIso X ψ).isIso_hom

/-- The cocycle condition at the base point. -/
theorem φ_cocycle (X : WE) (ψ : Pt2) :
    φ X (ψ.comp (multH ℚ Amu (pt ℚ)).hom) =
      φ X (ψ.comp (projH ℚ Amu (prodH ℚ Amu (pt ℚ))).hom) ≫
        φ X (ψ.comp (prodMapH ℚ Amu (projH ℚ Amu (pt ℚ))).hom) := by
  apply conj_of_eq
  have h := congrFun X.cocycle ψ
  dsimp only [muAction, eqToIso] at h
  simp only [fam_comp_apply, eqToHom_app, fam_eqToHom_apply, fam_map_apply] at h
  exact h

theorem φ_enc_mul (X : WE) (g₁ g₂ : Z2) :
    φ X (enc (g₁ * g₂)) = φ X (enc g₁) ≫ φ X (enc g₂) := by
  have := φ_cocycle X (enc2 g₁ g₂)
  rwa [enc2_multH, enc2_projH, enc2_prodMapH] at this

theorem φ_enc_one (X : WE) : φ X (enc 1) = 𝟙 _ := by
  have h := φ_enc_mul X 1 1
  rw [mul_one] at h
  rw [← cancel_epi (φ X (enc 1)), Category.comp_id]
  exact h.symm

theorem conj_nat {M N : Pts (pt ℚ) → VectQ} (f : ∀ χ, M χ ⟶ N χ) {a : Pts (pt ℚ)}
    (A : M a ⟶ M a) (B : N a ⟶ N a) (h : f a ≫ B = A ≫ f a) :
    conj M A ≫ f χ₀ = f χ₀ ≫ conj N B := by
  obtain rfl : a = χ₀ := Subsingleton.elim _ _
  simp [conj, tr_self, h]

theorem φ_nat {X Y : WE} (f : X ⟶ Y) (ψ : Pt1) : φ X ψ ≫ f.hom χ₀ = f.hom χ₀ ≫ φ Y ψ :=
  conj_nat f.hom _ _ (congrFun f.comm ψ)

/-- The representation of `ℤ/2` on the fibre at the base point. -/
def ρX (X : WE) : Representation ℚ Z2 (X.obj χ₀) where
  toFun g := (φ X (enc g)).hom
  map_one' := by rw [φ_enc_one]; rfl
  map_mul' g₁ g₂ := by
    rw [mul_comm g₁ g₂, φ_enc_mul]
    rfl

/-- `Ψ : C^{w,H} → Rep ℚ (ℤ/2)`, the fibre at the base point. -/
def Ψ : WE ⥤ Rep.{0} ℚ Z2 where
  obj X := Rep.of (ρX X)
  map {X Y} f := Rep.ofHom
    { toLinearMap := (f.hom χ₀).hom
      isIntertwining' := fun g => by
        change ((φ X (enc g)) ≫ f.hom χ₀).hom = ((f.hom χ₀) ≫ φ Y (enc g)).hom
        rw [φ_nat] }

instance : Ψ.Additive := ⟨fun {_ _ _ _} => rfl⟩

/-- The constant family. -/
def constObj (N : VectQ) : muFamily.obj (pt ℚ) := fun _ => N

theorem tr_const (N : VectQ) (χ χ' : Pts (pt ℚ)) : tr (constObj N) χ χ' = 𝟙 N :=
  eqToHom_refl _ _

theorem rho_sq (V : Rep.{0} ℚ Z2) (g : Z2) :
    ModuleCat.ofHom (V.ρ g) ≫ ModuleCat.ofHom (V.ρ g) = 𝟙 (ModuleCat.of ℚ V) :=
  ModuleCat.hom_ext (LinearMap.ext fun v => by
    change V.ρ g (V.ρ g v) = v
    rw [← Module.End.mul_apply, ← map_mul, z2_mul_self, map_one, Module.End.one_apply])

/-- A representation of `ℤ/2` as an object of `C^{w,H}`. -/
def ofRep (V : Rep.{0} ℚ Z2) : WE where
  obj := constObj (ModuleCat.of ℚ V)
  iso :=
    { hom := fun ψ => ModuleCat.ofHom (V.ρ (dec ψ))
      inv := fun ψ => ModuleCat.ofHom (V.ρ (dec ψ))
      hom_inv_id := funext fun ψ => rho_sq V (dec ψ)
      inv_hom_id := funext fun ψ => rho_sq V (dec ψ) }
  cocycle := by
    funext ψ
    dsimp only [muAction, eqToIso]
    simp only [fam_comp_apply, eqToHom_app, fam_eqToHom_apply]
    change ModuleCat.ofHom (V.ρ (dec (ψ.comp (multH ℚ Amu (pt ℚ)).hom))) =
      ModuleCat.ofHom (V.ρ (dec (ψ.comp (projH ℚ Amu (prodH ℚ Amu (pt ℚ))).hom))) ≫
        ModuleCat.ofHom (V.ρ (dec (ψ.comp (prodMapH ℚ Amu (projH ℚ Amu (pt ℚ))).hom)))
    rw [dec_of_sv (sv_multH ψ), mul_comm (dec _), map_mul]
    rfl

theorem φ_ofRep (V : Rep.{0} ℚ Z2) (ψ : Pt1) :
    φ (ofRep V) ψ = ModuleCat.ofHom (V.ρ (dec ψ)) := by
  change tr (constObj (ModuleCat.of ℚ V)) _ _ ≫ ModuleCat.ofHom (V.ρ (dec ψ)) ≫
    tr (constObj (ModuleCat.of ℚ V)) _ _ = _
  rw [tr_const, tr_const]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- `Ψ (ofRep V) ≅ V`. -/
def ofRepIso (V : Rep.{0} ℚ Z2) : Ψ.obj (ofRep V) ≅ V :=
  Rep.mkIso (σ := V.ρ)
    { LinearEquiv.refl ℚ V with
      isIntertwining' := fun g => LinearMap.ext fun v => by
        change (φ (ofRep V) (enc g)).hom v = V.ρ g v
        rw [φ_ofRep, dec_enc]
        rfl }

/-- `Ψ` is an equivalence `C^{w,μ₂} ≃ Rep ℚ (ℤ/2)`. -/
instance : Ψ.IsEquivalence where
  faithful := ⟨fun {X Y f g} h => WeakAction.WeaklyEquivariant.Hom.ext (funext fun χ => by
    obtain rfl : χ = χ₀ := Subsingleton.elim _ _
    exact ModuleCat.hom_ext (congrArg (fun r => r.hom.toLinearMap) h))⟩
  full := ⟨fun {X Y} r => by
    refine ⟨⟨fun χ => tr X.obj χ χ₀ ≫ ModuleCat.ofHom r.hom.toLinearMap ≫ tr Y.obj χ₀ χ, ?_⟩,
      ?_⟩
    · funext ψ
      obtain ⟨g, rfl⟩ : ∃ g, ψ = enc g := ⟨dec ψ, (enc_dec ψ).symm⟩
      refine conj_full (X.iso.hom (enc g)) (Y.iso.hom (enc g)) _ ?_
      exact ModuleCat.hom_ext (r.hom.isIntertwining' g)
    · apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      ext v
      rfl⟩
  essSurj := ⟨fun V => ⟨ofRep V, ⟨ofRepIso V⟩⟩⟩

/-- `Ψ` as an equivalence. -/
abbrev E : WE ≌ Rep.{0} ℚ Z2 := Ψ.asEquivalence

instance : E.functor.Additive := inferInstanceAs Ψ.Additive

instance : Limits.HasFiniteProducts WE :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence Ψ⟩

instance (J : Type) : Limits.HasColimitsOfShape (Discrete J) WE :=
  Adjunction.hasColimitsOfShape_of_equivalence Ψ

/-- `C^{w,μ₂}` is abelian, transported from `Rep ℚ (ℤ/2)`. -/
instance : Abelian WE := abelianOfEquivalence Ψ

/-- Every object of `C^{w,μ₂}` is projective (Maschke). -/
instance (X : WE) : Projective X := by
  rw [← E.map_projective_iff, ← Rep.equivalenceModuleMonoidAlgebra.map_projective_iff]
  have := Module.projective_of_isSemisimpleRing (MonoidAlgebra ℚ Z2)
    (Rep.equivalenceModuleMonoidAlgebra.functor.obj (E.functor.obj X))
  exact ModuleCat.projective_of_categoryTheory_projective _

/-- Every object of `C^{w,μ₂}` is injective (Maschke). -/
instance (X : WE) : Injective X := by
  rw [← E.map_injective_iff, ← Rep.equivalenceModuleMonoidAlgebra.map_injective_iff]
  have := Module.injective_of_isSemisimpleRing (MonoidAlgebra ℚ Z2)
    (Rep.equivalenceModuleMonoidAlgebra.functor.obj (E.functor.obj X))
  exact Module.injective_object_of_injective_module (MonoidAlgebra ℚ Z2)
    (Rep.equivalenceModuleMonoidAlgebra.functor.obj (E.functor.obj X))

open Limits HomologicalComplex CochainComplex.HomComplex

section Split

variable {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℤ)

/-- In an acyclic complex, `X^q → Z^p` (`q + 1 = p`) is an epimorphism. -/
theorem epi_toCycles (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) : Epi (K.toCycles q p) := by
  obtain rfl : q = (ComplexShape.up ℤ).prev p := by simp; omega
  exact (hK p).epi_toCycles

variable [∀ X : C, Injective X]

/-- A retraction `X^p → Z^p` of the cycles. -/
def cycR (p : ℤ) : K.X p ⟶ K.cycles p := Injective.factorThru (𝟙 _) (K.iCycles p)

@[reassoc (attr := simp)]
theorem iCycles_cycR (p : ℤ) : K.iCycles p ≫ cycR K p = 𝟙 _ := Injective.comp_factorThru _ _

omit [∀ X : C, Injective X] in
/-- Cycles are killed by the next differential. -/
@[reassoc (attr := simp)]
theorem iCycles_toCycles (q p : ℤ) : K.iCycles q ≫ K.toCycles q p = 0 := by
  rw [← cancel_mono (K.iCycles p)]
  simp

variable [∀ X : C, Projective X]

/-- A section `Z^p → X^q` of `X^q → Z^p` for acyclic `K`. -/
def sec0 (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) : K.cycles p ⟶ K.X q :=
  haveI := epi_toCycles K hK q p h
  Projective.factorThru (𝟙 _) (K.toCycles q p)

omit [∀ X : C, Injective X] in
@[reassoc (attr := simp)]
theorem sec0_toCycles (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) :
    sec0 K hK q p h ≫ K.toCycles q p = 𝟙 _ := by
  have := epi_toCycles K hK q p h
  exact Projective.factorThru_comp _ _

/-- The section corrected to land in the complement `ker(cycR)` of the cycles. -/
def sec (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) : K.cycles p ⟶ K.X q :=
  sec0 K hK q p h ≫ (𝟙 _ - cycR K q ≫ K.iCycles q)

@[reassoc (attr := simp)]
theorem sec_toCycles (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) :
    sec K hK q p h ≫ K.toCycles q p = 𝟙 _ := by
  simp [sec, Preadditive.sub_comp]

/-- `X^q = Z^q ⊕ ker(cycR)`, the second summand mapping isomorphically to `Z^p`. -/
theorem toCycles_sec (hK : K.Acyclic) (q p : ℤ) (h : q + 1 = p) :
    K.toCycles q p ≫ sec K hK q p h = 𝟙 _ - cycR K q ≫ K.iCycles q := by
  have ht : (𝟙 _ - K.toCycles q p ≫ sec0 K hK q p h) ≫ K.d q p = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ← K.toCycles_i q p,
      sec0_toCycles_assoc, sub_self]
  have hl := K.liftCycles_i (𝟙 _ - K.toCycles q p ≫ sec0 K hK q p h) p (by simp; omega) ht
  have h0 : (𝟙 _ - K.toCycles q p ≫ sec0 K hK q p h) ≫ (𝟙 _ - cycR K q ≫ K.iCycles q) = 0 := by
    rw [← hl, Category.assoc, Preadditive.comp_sub, Category.comp_id, iCycles_cycR_assoc,
      sub_self, comp_zero]
  rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at h0
  rw [sec, ← Category.assoc]
  exact h0.symm

/-- The contracting homotopy `h = sec ∘ cycR` of an acyclic complex. -/
def contraction (hK : K.Acyclic) : Homotopy (𝟙 K) 0 :=
  (Cochain.equivHomotopy _ _).symm
    ⟨Cochain.mk (fun p q hpq => cycR K p ≫ sec K hK q p (by omega)), by
      refine Cochain.ext _ _ (fun p q hpq => ?_)
      have e : p = q := by omega
      subst e
      rw [Cochain.add_v, δ_v (-1) 0 (by norm_num) _ p p hpq (p - 1) (p + 1) (by omega) rfl]
      simp only [Cochain.mk_v, Cochain.ofHom_v, HomologicalComplex.id_f, Int.negOnePow_zero,
        one_smul, HomologicalComplex.zero_f, add_zero, Category.assoc]
      rw [← K.toCycles_i (p - 1) p, sec_toCycles_assoc, ← K.toCycles_i p (p + 1),
        Category.assoc, iCycles_cycR_assoc, toCycles_sec]
      simp⟩

/-- Every complex is K-injective. -/
instance isKInjective : K.IsKInjective :=
  ⟨fun {L} f hL => ⟨(Homotopy.ofEq (Category.id_comp f).symm).trans
    (((contraction L hL).compRight f).trans (Homotopy.ofEq (zero_comp)))⟩⟩

/-- A quasi-isomorphism is a homotopy equivalence. -/
theorem exists_homotopyEquiv {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] :
    ∃ e : HomotopyEquiv K L, e.hom = f :=
  (CochainComplex.IsKInjective.quasiIso_iff f).1 inferInstance

end Split

section Bifunctor

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Abelian D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), HasMapBifunctor K₁ K₂ F (.up ℤ)]

/-- A homotopy equivalence in the first variable induces one of total complexes. -/
def map₂HomotopyEquiv₁ {K₁ L₁ : CochainComplex C₁ ℤ} (e : HomotopyEquiv K₁ L₁)
    (K₂ : CochainComplex C₂ ℤ) :
    HomotopyEquiv ((F.map₂CochainComplex.obj K₁).obj K₂)
      ((F.map₂CochainComplex.obj L₁).obj K₂) where
  hom := (F.map₂CochainComplex.map e.hom).app K₂
  inv := (F.map₂CochainComplex.map e.inv).app K₂
  homotopyHomInvId :=
    (Homotopy.ofEq (by rw [← NatTrans.comp_app, ← Functor.map_comp]; rfl)).trans
      ((mapBifunctorMapHomotopy₁ e.homotopyHomInvId (𝟙 K₂) F _).trans
        (Homotopy.ofEq (show (F.map₂CochainComplex.map (𝟙 K₁)).app K₂ = 𝟙 _ by simp)))
  homotopyInvHomId :=
    (Homotopy.ofEq (by rw [← NatTrans.comp_app, ← Functor.map_comp]; rfl)).trans
      ((mapBifunctorMapHomotopy₁ e.homotopyInvHomId (𝟙 K₂) F _).trans
        (Homotopy.ofEq (show (F.map₂CochainComplex.map (𝟙 L₁)).app K₂ = 𝟙 _ by simp)))

/-- A homotopy equivalence in the second variable induces one of total complexes. -/
def map₂HomotopyEquiv₂ (K₁ : CochainComplex C₁ ℤ) {K₂ L₂ : CochainComplex C₂ ℤ}
    (e : HomotopyEquiv K₂ L₂) :
    HomotopyEquiv ((F.map₂CochainComplex.obj K₁).obj K₂)
      ((F.map₂CochainComplex.obj K₁).obj L₂) where
  hom := (F.map₂CochainComplex.obj K₁).map e.hom
  inv := (F.map₂CochainComplex.obj K₁).map e.inv
  homotopyHomInvId := (Homotopy.ofEq (by rw [← Functor.map_comp]; rfl)).trans
    ((mapBifunctorMapHomotopy₂ (𝟙 K₁) e.homotopyHomInvId F _).trans
      (Homotopy.ofEq ((F.map₂CochainComplex.obj K₁).map_id K₂)))
  homotopyInvHomId := (Homotopy.ofEq (by rw [← Functor.map_comp]; rfl)).trans
    ((mapBifunctorMapHomotopy₂ (𝟙 K₁) e.homotopyInvHomId F _).trans
      (Homotopy.ofEq ((F.map₂CochainComplex.obj K₁).map_id L₂)))

end Bifunctor

section Semisimple

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Abelian D]

/-- Over a semisimple category, the total complex preserves quasi-isomorphisms in the
first variable. -/
theorem quasiIso_map₂_map_app [Abelian C₁] [∀ X : C₁, Projective X] [∀ X : C₁, Injective X]
    [Preadditive C₂] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), HasMapBifunctor K₁ K₂ F (.up ℤ)]
    {K₁ L₁ : CochainComplex C₁ ℤ} (f : K₁ ⟶ L₁) [QuasiIso f] (K₂ : CochainComplex C₂ ℤ) :
    QuasiIso ((F.map₂CochainComplex.map f).app K₂) := by
  obtain ⟨e, rfl⟩ := exists_homotopyEquiv f
  exact inferInstanceAs (QuasiIso (map₂HomotopyEquiv₁ F e K₂).hom)

/-- Over a semisimple category, the total complex preserves quasi-isomorphisms in the
second variable. -/
theorem quasiIso_map₂_obj_map [Preadditive C₁] [Abelian C₂] [∀ X : C₂, Projective X]
    [∀ X : C₂, Injective X] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), HasMapBifunctor K₁ K₂ F (.up ℤ)]
    (K₁ : CochainComplex C₁ ℤ) {K₂ L₂ : CochainComplex C₂ ℤ} (g : K₂ ⟶ L₂) [QuasiIso g] :
    QuasiIso ((F.map₂CochainComplex.obj K₁).map g) := by
  obtain ⟨e, rfl⟩ := exists_homotopyEquiv g
  exact inferInstanceAs (QuasiIso (map₂HomotopyEquiv₂ F K₁ e).hom)

end Semisimple

open WeakAction ZeroObject

/-- `act : Rep(H) × C^{w,H} → C^{w,H}`, the tensor product of `Rep ℚ (ℤ/2)` transported
along `Ψ`: `V, X ↦ Ψ⁻¹(Ψ V ⊗ Ψ X)`. -/
def act : WE ⥤ WE ⥤ WE :=
  Ψ ⋙ curriedTensor (Rep.{0} ℚ Z2) ⋙ (Functor.whiskeringLeft _ _ _).obj Ψ ⋙
    (Functor.whiskeringRight _ _ _).obj E.inverse

instance (V : WE) : (act.obj V).Additive :=
  inferInstanceAs ((Ψ ⋙ (curriedTensor (Rep.{0} ℚ Z2)).obj (Ψ.obj V) ⋙ E.inverse).Additive)

instance : act.Additive :=
  ⟨fun {V W f g} => NatTrans.ext (funext fun X => by
    change E.inverse.map (Ψ.map (f + g) ▷ Ψ.obj X) =
      E.inverse.map (Ψ.map f ▷ Ψ.obj X) + E.inverse.map (Ψ.map g ▷ Ψ.obj X)
    rw [Ψ.map_add, MonoidalPreadditive.add_whiskerRight, Functor.map_add])⟩

/-- `C^{w,H}` has the countable coproducts the total complex needs. -/
instance (K L : CochainComplex WE ℤ) : HasMapBifunctor K L act (.up ℤ) := inferInstance

theorem zero_hom_eq {X : WE} (f g : X ⟶ 0) : f = g := (isZero_zero WE).eq_of_tgt f g

instance zeroFunctorAdditive : ((Functor.const WE).obj (0 : WE)).Additive :=
  ⟨fun {_ _ _ _} => (isZero_zero WE).eq_of_src _ _⟩

/-- Two bifunctors into `C^{w,H}` with zero values are isomorphic. -/
def zeroBifunctorIso {C D : Type*} [Category C] [Category D] (G G' : C ⥤ D ⥤ WE)
    (hG : ∀ x y, IsZero ((G.obj x).obj y)) (hG' : ∀ x y, IsZero ((G'.obj x).obj y)) :
    G ≅ G' :=
  NatIso.ofComponents (fun x => NatIso.ofComponents (fun y => (hG x y).iso (hG' x y))
    (fun _ => (hG' x _).eq_of_tgt _ _))
    (fun _ => NatTrans.ext (funext fun _ => (hG' _ _).eq_of_tgt _ _))

/-- The sign representation of `ℤ/2` on `ℚ`. -/
abbrev sgnRep : Rep.{0} ℚ Z2 := Rep.of ((Algebra.lsmul ℚ ℚ ℚ).toMonoidHom.comp (chr sg))

/-- The model is not at the trivial group: in its category `C^{w,μ₂}` the sign line is not
isomorphic to the trivial line (at the trivial group, `C^{w,H} ≃ Vect_ℚ` and they would be).
Catalogue: rt-def-tensor-action-c-c-h. -/
theorem isEmpty_iso_ofRep_sgnRep_trivial :
    IsEmpty (ofRep sgnRep ≅ ofRep (Rep.trivial ℚ Z2 ℚ)) := by
  refine ⟨fun e => ?_⟩
  let e' : sgnRep ≅ Rep.trivial ℚ Z2 ℚ := (ofRepIso sgnRep).symm ≪≫ Ψ.mapIso e ≪≫ ofRepIso _
  have h := LinearMap.congr_fun (e'.hom.hom.isIntertwining' sg) (1 : ℚ)
  have h1 : e'.hom.hom.toLinearMap (-1 : ℚ) = e'.hom.hom.toLinearMap (1 : ℚ) := by
    simpa [sgnRep, chr, Rep.trivial_ρ] using h
  have h2 : e'.hom.hom.toLinearMap (1 : ℚ) = 0 := by
    rw [map_neg] at h1
    linarith
  have h3 : e'.inv.hom.toLinearMap (e'.hom.hom.toLinearMap (1 : ℚ)) = 1 :=
    congrArg (fun f => f.hom.toLinearMap (1 : ℚ)) e'.hom_inv_id
  rw [h2, map_zero] at h3
  exact zero_ne_one h3

end StrongActionMu2

namespace CategoryTheory

/-- `A_deeq` for `A = Ind(A) = Type` and `T = Option` (a nontrivial algebra). -/
abbrev OptionDeeq : Type 1 := Deequivariantization (𝟭 Type) (ofTypeMonad Option)

/-- `Hom_deeq(pt, ∅) ≠ ∅` though `Hom(pt, ∅) = ∅`: maps go into `T ∗ Y`.
Catalogue: rt-def-deequivariantization. -/
theorem deequivariantization_nonempty_hom_punit_pempty :
    Nonempty ((show OptionDeeq from PUnit.{1}) ⟶ (show OptionDeeq from PEmpty.{1})) :=
  ⟨⟨⟨↾fun (_ : PUnit.{1}) => (none : Option PEmpty.{1})⟩⟩⟩

/-- Trivial group (`T = id`), `ι` fully faithful: `Hom_deeq(X, Y) ≃ Hom_A(X, Y)`.
Catalogue: rt-def-deequivariantization. -/
theorem Deequivariantization.nonempty_homEquiv_id {A : Type u₁} [Category.{v₁} A]
    {IA : Type u₂} [Category.{v₂} IA] {ι : A ⥤ IA} (hι : ι.FullyFaithful) (X Y : A) :
    Nonempty (((show Deequivariantization ι (Monad.id IA) from X) ⟶
      (show Deequivariantization ι (Monad.id IA) from Y)) ≃ (X ⟶ Y)) :=
  ⟨{ toFun := fun f => hι.preimage (X := X) (Y := Y) f.hom.of
     invFun := fun g => ⟨⟨ι.map g⟩⟩
     left_inv := fun _ => InducedCategory.hom_ext (Kleisli.hom_ext (hι.map_preimage _))
     right_inv := fun g => hι.preimage_map g }⟩

section KoszulDuality

open ChainDGCategory DerivedGeometry ComplementaryLemmas.KoszulDuality

variable {k : Type*} [CommRing k] {G : Type u₁} [Category.{v₁} G] [Preadditive G] [Linear k G]
  [ChainDGCategory k G]

/-- `End(P)` acts on `KD(Y) = Hom(P, Y)` by precomposition (a right `End(P)`-module).
Catalogue: rt-con-koszul-duality. -/
theorem koszulDuality_smul {P : G} {Y : ZeroCycleCategory G} (r : End P) (g : P ⟶ Y.obj) :
    (show (endOp (k := k) P).carrier from MulOpposite.op r) •
      (show ((koszulDuality (k := k) P).obj Y).carrier from g) = (r ≫ g : P ⟶ Y.obj) :=
  rfl

/-- `KD(P)` is free of rank one on `𝟙_P`: `r · 𝟙_P = 0 ↔ r = 0`.
Catalogue: rt-con-koszul-duality. -/
theorem koszulDuality_smul_id_eq_zero_iff {P : G} (r : End P) :
    (show (endOp (k := k) P).carrier from MulOpposite.op r) •
      (show ((koszulDuality (k := k) P).obj ⟨P⟩).carrier from 𝟙 P) = 0 ↔ r = 0 := by
  change r ≫ 𝟙 P = 0 ↔ r = 0
  rw [Category.comp_id]

/-- The differential of `KD(Y)` is, up to sign, that of the morphisms from `P` to `Y`.
Catalogue: rt-con-koszul-duality. -/
theorem koszulDuality_d_eq_zero_iff {P : G} {Y : ZeroCycleCategory G} {n : ℤ} {g : P ⟶ Y.obj}
    (hg : g ∈ homDeg P Y.obj n) :
    ((koszulDuality (k := k) P).obj Y).d g = 0 ↔ d P Y.obj g = 0 := by
  change signedD P Y.obj g = 0 ↔ _
  rw [signedD_of_mem hg]
  exact (Int.isUnit_iff.2 (by
    rcases Int.units_eq_one_or n.negOnePow with h | h <;> simp [h])).smul_eq_zero

/-- Degenerate case: for `P` a zero object, `KD = Hom(P, -)` is identically zero.
Catalogue: rt-con-koszul-duality. -/
theorem isZero_koszulDuality_obj {P : G} (hP : Limits.IsZero P) (Y : ZeroCycleCategory G) :
    Limits.IsZero ((koszulDuality (k := k) P).obj Y) :=
  (Limits.IsZero.iff_id_eq_zero _).2 (DGModule.hom_ext fun x => hP.eq_of_src (Y := Y.obj) x 0)

/-- For the differential graded modules over `A` and `P = A`, an element `m` of `M` of any degree
is the value at `1` of an element of `KD(M)`.
Catalogue: rt-con-koszul-duality. -/
theorem exists_koszulDuality_self_apply_one {A : DGAlgCat.{u} k} (M : DGModule A) {n : ℤ}
    {m : M.carrier} (hm : m ∈ M.deg n) :
    ∃ f ∈ ((koszulDuality (k := k) (⟨DGModule.self A⟩ : DGModuleCat A)).obj ⟨⟨M⟩⟩).deg n,
      (show homTotal (DGModule.self A) M from f).1 (1 : A.carrier) = m :=
  ⟨⟨rightMul M n m, homPart_le_homTotal _ _ n (rightMul_mem M hm)⟩, rightMul_mem M hm,
    rightMul_one M n m⟩

/-- For the differential graded modules over `A` and `P = A`, `KD(M)` vanishes only if `M` does,
in whatever degrees `M` lies.
Catalogue: rt-con-koszul-duality. -/
theorem not_isZero_koszulDuality_self {k : Type*} [CommRing k] {A : DGAlgCat.{u₁} k}
    (M : DGModule A) [Nontrivial M.carrier] : ¬ Limits.IsZero
      ((koszulDuality (k := k) (⟨DGModule.self A⟩ : DGModuleCat A)).obj ⟨⟨M⟩⟩) := by
  intro h
  obtain ⟨m, hm⟩ := exists_ne (0 : M.carrier)
  refine hm (M.induction_on (C := fun m => m = 0) m rfl (fun n m hm => ?_) fun x y hx hy => by
    rw [hx, hy, add_zero])
  let f : homTotal (DGModule.self A) M :=
    ⟨rightMul M n m, homPart_le_homTotal _ _ n (rightMul_mem M hm)⟩
  have hf : f = 0 := congrArg (fun g => g.toLinearMap f) (h.eq_of_src (𝟙 _) 0)
  rw [← rightMul_one M n m]
  exact DFunLike.congr_fun (congrArg Subtype.val hf) (1 : A.carrier)

/-- For the differential graded modules over `A` and `P = A`, which generates them, `KD` is an
equivalence of categories.
Catalogue: rt-con-koszul-duality. -/
theorem isEquivalence_koszulDuality_self {k : Type*} [CommRing k] (A : DGAlgCat.{u₁} k) :
    (koszulDuality (k := k) (⟨DGModule.self A⟩ : DGModuleCat A)).IsEquivalence :=
  isEquivalence_koszulDuality_free A

/-- The source's own case, for a point and a line `V`: `P` is the resolution of `k` over the
exterior algebra on one generator of degree one. Then `KD(k)` is `k` in each of the degrees
`0, -2, -4, …` and zero in the others, with zero differential.
Catalogue: rt-con-koszul-duality. -/
theorem koszulDuality_exterior (k : Type u) [CommRing k] :
    let K := (koszulDuality (k := k) (resolutionObj k)).obj ⟨groundObj k⟩
    (∀ n : ℕ, Nonempty (K.deg (-(2 * n : ℤ)) ≃+ k)) ∧
      (∀ m, (∀ n : ℕ, m ≠ -(2 * n : ℤ)) → K.deg m = ⊥) ∧ ∀ x, K.d x = 0 := by
  refine ⟨fun n => ⟨valueAt n⟩, fun m h => congrArg Submodule.toAddSubgroup (homDeg_eq_bot h),
    fun x => ((koszulDuality (k := k) (resolutionObj k)).obj ⟨groundObj k⟩).induction_on
      (C := fun x => DGModule.d _ x = 0) x (map_zero _)
      (fun n x hx => ?_) fun x y hx hy => by rw [map_add, hx, hy, add_zero]⟩
  refine (koszulDuality_d_eq_zero_iff hx).2 ((DGModuleCat.differential_of_mem hx).trans ?_)
  exact Subtype.ext (homD_eq_zero hx)

end KoszulDuality

/-- For the free–forgetful adjunction `Type ⇄ ℤ-Mod`, `For ∘ Ind` sends `pt` to `ℤ`, which has
two distinct elements: `U` is not the identity monad.
Catalogue: rt-def-universal-enveloping-algebra. -/
theorem LieAlgebroid.envelopingMonad_free_exists_ne :
    ∃ x y : (LieAlgebroid.envelopingMonad (ModuleCat.adj ℤ)).obj PUnit, x ≠ y :=
  ⟨(Finsupp.single PUnit.unit 1 : PUnit →₀ ℤ), (0 : PUnit →₀ ℤ),
    Finsupp.single_ne_zero.2 one_ne_zero⟩

/-- The zero Lie algebroid (`T-mod = QC`, `Ind = For = id`): `U(0) = id`.
Catalogue: rt-def-universal-enveloping-algebra. -/
theorem LieAlgebroid.envelopingMonad_id (QC : Type u₁) [Category.{v₁} QC] :
    (LieAlgebroid.envelopingMonad (Adjunction.id (C := QC))).toFunctor = 𝟭 QC :=
  rfl

end CategoryTheory

namespace Algebra

/-- `D(id_Y) = O_Y`: the differential operators along the identity are the functions.
Catalogue: rt-def-relative-differential-operators-d. -/
theorem relativeDiffOp_self (A : Type*) [CommRing A] : relativeDiffOp A A = ⊥ := by
  refine eq_bot_iff.2 fun P _ => Algebra.mem_bot.2 ⟨P 1, LinearMap.ext fun a => ?_⟩
  rw [Module.algebraMap_end_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul,
    smul_eq_mul, mul_one]

/-- `d/dx` is a differential operator on `𝔸¹` relative to `pt` (order `< 2`).
Catalogue: rt-def-relative-differential-operators-d. -/
theorem derivative_mem_relativeDiffOp (k : Type*) [CommRing k] :
    (Polynomial.derivative : Module.End k (Polynomial k)) ∈ relativeDiffOp k (Polynomial k) := by
  show _ ∈ diffOpAlong (AlgHom.id k (Polynomial k))
  refine Submodule.mem_iSup_of_mem 2 ((mem_diffOpOrderLT_succ _ _ _).2 fun b =>
    (mem_diffOpOrderLT_succ _ _ _).2 fun c => ?_)
  rw [diffOpOrderLT_zero, Submodule.mem_bot]
  ext x
  simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, Polynomial.derivative_mul, LinearMap.zero_apply]
  ring_nf

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- `¹ind^D_Z = - ⊗_A D_Z` is left adjoint to `¹oblv^D_Z`.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
theorem RightDModuleCat.nonempty_ind_adj :
    Nonempty (RightDModuleCat.ind k A ⊣ RightDModuleCat.oblv k A) :=
  ⟨ModuleCat.extendRestrictScalarsViaAdj _⟩

open _root_.TensorProduct in
/-- `¹ind^D_Z(O_Z) ≅ D_Z`: the induction functor applied to `O_Z` gives the right `D_Z`-module
`D_Z`, free of rank one, via `s ⊗ a ↦ s · a`, with inverse `s ↦ s ⊗ 1`.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
theorem RightDModuleCat.nonempty_ind_obj_self_iso :
    Nonempty ((RightDModuleCat.ind k A).obj (ModuleCat.of A A) ≅
      ModuleCat.of (diffOp k A)ᵐᵒᵖ (diffOp k A)ᵐᵒᵖ) := by
  let g := rightDModuleUnit k A
  let one : ModuleCat.RightVia (S := (diffOp k A)ᵐᵒᵖ) g := (1 : (diffOp k A)ᵐᵒᵖ)
  let e := ModuleCat.extendRestrictScalarsViaHomEquiv g (ModuleCat.of A A)
    (ModuleCat.of (diffOp k A)ᵐᵒᵖ (diffOp k A)ᵐᵒᵖ)
  let φ : ModuleCat.of A A ⟶ (ModuleCat.restrictScalars g).obj
      (ModuleCat.of (diffOp k A)ᵐᵒᵖ (diffOp k A)ᵐᵒᵖ) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g).obj
        (ModuleCat.of (diffOp k A)ᵐᵒᵖ (diffOp k A)ᵐᵒᵖ))
      { toFun := g
        map_add' := g.map_add
        map_smul' := g.map_mul }
  let ψ : ModuleCat.of (diffOp k A)ᵐᵒᵖ (diffOp k A)ᵐᵒᵖ ⟶ (RightDModuleCat.ind k A).obj
      (ModuleCat.of A A) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton _ _
      (one ⊗ₜ[A] (1 : A)))
  refine ⟨⟨e.symm φ, ψ, ?_, ?_⟩⟩
  · ext x
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul s a =>
      change ((show (diffOp k A)ᵐᵒᵖ from s) * g a) • (one ⊗ₜ[A] (1 : A)) = s ⊗ₜ[A] a
      refine (smul_tmul' _ _ _).trans ?_
      refine (congrArg (· ⊗ₜ[A] (1 : A))
        (show _ = a • s from mul_one (M := (diffOp k A)ᵐᵒᵖ) _)).trans ?_
      rw [smul_tmul, smul_eq_mul, mul_one]
    | add x y hx hy =>
      exact (LinearMap.map_add _ x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (LinearMap.map_add _ x y).symm)
  · ext
    change (e.symm φ).hom ((1 : (diffOp k A)ᵐᵒᵖ) • (one ⊗ₜ[A] (1 : A))) = 1
    refine (congrArg (e.symm φ).hom (one_smul _ _)).trans ?_
    change (1 : (diffOp k A)ᵐᵒᵖ) * g 1 = 1
    rw [map_one, mul_one]

open _root_.TensorProduct in
/-- Degenerate case: `¹ind^D_Z(0) = 0`.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
theorem RightDModuleCat.isZero_ind_obj_of_subsingleton (M : ModuleCat.{u} A) [Subsingleton M] :
    Limits.IsZero ((RightDModuleCat.ind k A).obj M) := by
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun x y => ?_⟩
  have h : ∀ z : ModuleCat.RightVia (S := (diffOp k A)ᵐᵒᵖ) (rightDModuleUnit k A) ⊗[A] M,
      z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul s m => rw [Subsingleton.elim m 0, tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact (h x).trans (h y).symm

/-- In the right realisation a function `a` acts on `¹oblv N` as the right action of the
order-`0` operator `a`: `a • n = n · a`.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
theorem RightDModuleCat.oblv_smul (N : RightDModuleCat.{w} k A) (a : A)
    (n : (RightDModuleCat.oblv k A).obj N) :
    a • n = (show N from MulOpposite.op (orderZeroMulDiffOp k A a) • (show N from n)) :=
  rfl

/-- `O_Z → D_Zᵐᵒᵖ` sends `a` to multiplication by `a`.
Catalogue: rt-def-induction-functor-quasi-coherent-sheaves-d-modules. -/
theorem rightDModuleUnit_apply (a x : A) :
    ((rightDModuleUnit k A a).unop : Module.End k A) x = a * x :=
  rfl

end Algebra

namespace MvPolynomial

/-- For `F = id : kⁿ → kⁿ`, `F_*` is the identity functor.
Catalogue: rt-def-direct-image-functor-modules-rings-regular-functions. -/
theorem nonempty_directImage_X_iso (k : Type*) [CommRing k] (n : ℕ) :
    Nonempty (directImage.{w} (X : Fin n → MvPolynomial (Fin n) k) ≅ 𝟭 _) :=
  ⟨ModuleCat.restrictScalarsId' _ (by rw [aeval_X_left]; rfl)⟩

/-- On `F_* M` the coordinate `yⱼ` acts as `Fⱼ`.
Catalogue: rt-def-direct-image-functor-modules-rings-regular-functions. -/
theorem directImage_smul {k : Type*} [CommRing k] {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) k)
    (M : ModuleCat.{w} (MvPolynomial (Fin n) k)) (j : Fin m) (x : (directImage F).obj M) :
    (X j : MvPolynomial (Fin m) k) • x = (show M from F j • (show M from x)) := by
  change aeval F (X j) • (show M from x) = _
  rw [aeval_X]

end MvPolynomial
