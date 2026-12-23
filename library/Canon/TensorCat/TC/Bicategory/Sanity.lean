import Canon.Lemmas.TensorCat.CyclicTwoGenerator
import Canon.Lemmas.TensorCat.DegenerateMonoidal
import Canon.Lemmas.TensorCat.FiniteModules.CyclicQuiver
import Canon.Lemmas.TensorCat.FiniteModules.NoAdjointChain
import Canon.Lemmas.TensorCat.FiniteModules.TensorBimodule
import Canon.Lemmas.TensorCat.FiniteModules.VectCoherence
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.Lemmas.TensorCat.LineatorExt
import Canon.TensorCat.TC.Bicategory
import Canon.TensorCat.TC.Cells.Sanity
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Data.Int.Bitwise

/-!
# Tests for the bicategory of finite bimodule categories

* Identities and composition are the identity functor and composition of functors, and a
  2-morphism is a bimodule transformation.
* The bicategory is strict, as the source says of its 2-category: composition of bimodule
  functors is associative and unital as an equality of bimodule functors, lineators
  included, and the associators and unitors are the isomorphisms that these equalities give
  (`FinBimodCat.strict`).
* The bimodule transformations are not all the natural transformations. A bimodule
  transformation of the identity functor of the identity bimodule category of `C` is
  determined by its component at the unit object (`FinBimodCat.id_regular_hom_ext`); for the
  representations of the group of order two in characteristic two, the action of the
  generator is a natural transformation of the identity functor that is the identity at the
  unit object and not the identity, so it is no bimodule transformation
  (`FinBimodCat.exists_natTrans_forall_val_ne`).
* Over vector spaces nothing is lost, as the source says of bimodule structures over vector
  spaces: every natural transformation between bimodule functors is a bimodule
  transformation, and a bimodule functor is determined by its underlying functor
  (`FinBimodCat.eq_of_toFunctor_eq`).
* An adjunction in the bicategory gives an adjunction between the underlying functors.
* The identity functor of a bimodule category is part of an infinite chain of adjunctions,
  and so is every 2-morphism with an ambidextrous adjoint.
* A 2-morphism is part of an infinite chain of adjunctions exactly when it has successive
  right adjoints of all orders and successive left adjoints of all orders.
* A bimodule functor that is part of an infinite chain of adjunctions has a left and a right
  adjoint functor, so it preserves finite limits: it is exact.
* A real adjunction: over the dual numbers `k[ε]`, extension of scalars along the augmentation,
  the functor `M ↦ M / ε M` from modules to vector spaces, and restriction of scalars are
  2-morphisms between bimodule categories over vector spaces, and the first is left adjoint
  to the second in the bicategory. The adjunction is not ambidextrous, and neither 2-morphism
  is part of an infinite chain of adjunctions: extension of scalars is not left exact.
* A chain that does not consist of identities: over the algebra `k × k`, restriction of scalars
  along the exchange of the two factors is a 2-morphism that is adjoint to itself on both
  sides, so it is part of an infinite chain of adjunctions, and its underlying functor is not
  isomorphic to the identity functor.
* A chain that does not repeat a pair: over the algebra of the cyclic quiver with two vertices
  and radical square zero, the 2-morphism `M ↦ eᵢ M` is part of an infinite chain of
  adjunctions of period four, and none of its right adjoints is also a left adjoint. Being
  part of an infinite chain is weaker than having an ambidextrous adjoint.
* Adjoints on both sides without an infinite chain: the functor that forgets the action of
  `k[x, y] / (x, y)²`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

/-- The identity 1-morphism of the bicategory is the identity functor. -/
theorem id_toFunctor (M : FinBimodCat k C D) : (𝟙 M : M ⟶ M).toFunctor = 𝟭 M.carrier :=
  rfl

/-- Composition in the bicategory is composition of functors, in diagrammatic order. -/
theorem comp_toFunctor {M N P : FinBimodCat k C D} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toFunctor = f.toFunctor ⋙ g.toFunctor :=
  rfl

/-- Composition is written in diagrammatic order: the composite `f ≫ g` of two bimodule
functors applies `f` first. The statement is for bimodule functors from one bimodule
category to itself, where the two orders have the same type. -/
theorem comp_toFunctor_obj_endo {M : FinBimodCat k C D} (f g : M ⟶ M) (m : M.carrier) :
    (f ≫ g).toFunctor.obj m = g.toFunctor.obj (f.toFunctor.obj m) :=
  rfl

/-- A 1-morphism of the bicategory is right exact and linear. -/
theorem isRightExactLinear_toFunctor {M N : FinBimodCat k C D} (f : M ⟶ N) :
    IsRightExactLinear k f.toFunctor :=
  f.isRightExactLinear

/-- A 2-morphism of the bicategory is a natural transformation that commutes with the
lineators of both actions. -/
theorem isBimoduleTransformation_val {M N : FinBimodCat k C D} {f g : M ⟶ N} (η : f ⟶ g) :
    IsBimoduleTransformation C.carrier D.carrier η.1 :=
  η.2

section Strict

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

/-- Composing with the identity bimodule functor on the left changes nothing: the two
bimodule functors are equal, with their lineators. -/
theorem id_comp_eq {M N : FinBimodCat k C D} (f : M ⟶ N) : 𝟙 M ≫ f = f := by
  let := leftLinearId (C := C.carrier) (M := M.carrier)
  let := rightLinearId (C := D.carrier) (M := M.carrier)
  refine BimoduleFunctor.ext_of_δ _ _ rfl (fun c m => heq_of_eq ?_) (fun m d => heq_of_eq ?_)
  · exact (δₗ_leftLinearComp (𝟭 _) f.toFunctor c m).trans (by simp [δₗ_leftLinearId])
  · exact (δᵣ_rightLinearComp (𝟭 _) f.toFunctor m d).trans (by simp [δᵣ_rightLinearId])

/-- Composing with the identity bimodule functor on the right changes nothing. -/
theorem comp_id_eq {M N : FinBimodCat k C D} (f : M ⟶ N) : f ≫ 𝟙 N = f := by
  let := leftLinearId (C := C.carrier) (M := N.carrier)
  let := rightLinearId (C := D.carrier) (M := N.carrier)
  refine BimoduleFunctor.ext_of_δ _ _ rfl (fun c m => heq_of_eq ?_) (fun m d => heq_of_eq ?_)
  · exact (δₗ_leftLinearComp f.toFunctor (𝟭 _) c m).trans (by simp [δₗ_leftLinearId])
  · exact (δᵣ_rightLinearComp f.toFunctor (𝟭 _) m d).trans (by simp [δᵣ_rightLinearId])

/-- Composition of bimodule functors is associative, as an equality of bimodule functors:
the lineators of the two composites of three agree. -/
theorem assoc_eq {M N P Q : FinBimodCat k C D} (f : M ⟶ N) (g : N ⟶ P) (h : P ⟶ Q) :
    (f ≫ g) ≫ h = f ≫ g ≫ h := by
  refine BimoduleFunctor.ext_of_δ _ _ rfl (fun c m => heq_of_eq ?_) (fun m d => heq_of_eq ?_)
  · refine (δₗ_leftLinearComp (f ≫ g).toFunctor h.toFunctor c m).trans ?_
    refine Eq.trans ?_ (δₗ_leftLinearComp f.toFunctor (g ≫ h).toFunctor c m).symm
    rw [show δₗ (f ≫ g).toFunctor c m = _ from δₗ_leftLinearComp f.toFunctor g.toFunctor c m,
      show δₗ (g ≫ h).toFunctor c (f.toFunctor.obj m) = _ from
        δₗ_leftLinearComp g.toFunctor h.toFunctor c _]
    simp [comp_toFunctor]
  · refine (δᵣ_rightLinearComp (f ≫ g).toFunctor h.toFunctor m d).trans ?_
    refine Eq.trans ?_ (δᵣ_rightLinearComp f.toFunctor (g ≫ h).toFunctor m d).symm
    rw [show δᵣ (f ≫ g).toFunctor m d = _ from δᵣ_rightLinearComp f.toFunctor g.toFunctor m d,
      show δᵣ (g ≫ h).toFunctor (f.toFunctor.obj m) d = _ from
        δᵣ_rightLinearComp g.toFunctor h.toFunctor _ d]
    simp [comp_toFunctor]

/-- The bimodule transformation given by an equality of bimodule functors has identity
components. -/
theorem eqToHom_val_app {M N : FinBimodCat k C D} {f g : M ⟶ N} (h : f = g) (m : M.carrier) :
    (eqToHom h).1.app m = eqToHom (by rw [h]) := by
  subst h
  rfl

open Bicategory in
/-- The bicategory of finite bimodule categories is strict: composition of bimodule functors
is unital and associative on the nose, and the unitors and the associator are the
isomorphisms given by these equalities. The source calls it a strict 2-category. -/
theorem strict : Bicategory.Strict (FinBimodCat k C D) where
  id_comp := id_comp_eq
  comp_id := comp_id_eq
  assoc := assoc_eq
  leftUnitor_eqToIso f := by
    ext
    apply BimoduleFunctor.hom_ext
    ext m
    rw [eqToIso.hom, eqToHom_val_app]
    rfl
  rightUnitor_eqToIso f := by
    ext
    apply BimoduleFunctor.hom_ext
    ext m
    rw [eqToIso.hom, eqToHom_val_app]
    rfl
  associator_eqToIso f g h := by
    ext
    apply BimoduleFunctor.hom_ext
    ext m
    rw [eqToIso.hom, eqToHom_val_app]
    rfl

end Strict

section UnitComponent

open MonoidalCategory

/-- A bimodule transformation of the identity functor of the identity bimodule category of
`C` is given at every object `c` by its component at the unit object, whiskered by `c` and
read through the right unitor: this is what commuting with the left lineators says. -/
theorem id_regular_val_app (C : FinTensorCat.{w, v, u} k)
    (η : (𝟙 (regular C) : regular C ⟶ regular C) ⟶ 𝟙 (regular C)) (c : C.carrier) :
    η.1.app c = (ρ_ c).inv ≫ (c ◁ η.1.app (𝟙_ C.carrier)) ≫ (ρ_ c).hom :=
  @app_eq_of_leftLinearId C.carrier C.category C.monoidal η.1 η.2.1 c

/-- Two bimodule transformations of the identity functor of the identity bimodule category
of `C` with the same component at the unit object are equal. -/
theorem id_regular_hom_ext (C : FinTensorCat.{w, v, u} k)
    {η θ : (𝟙 (regular C) : regular C ⟶ regular C) ⟶ 𝟙 (regular C)}
    (h : η.1.app (𝟙_ C.carrier) = θ.1.app (𝟙_ C.carrier)) : η = θ := by
  apply BimoduleFunctor.hom_ext
  ext c
  have h1 := id_regular_val_app C η c
  have h2 := id_regular_val_app C θ c
  rw [h] at h1
  exact h1.trans h2.symm

/-- The 2-endomorphisms of the identity 1-morphism of an identity bimodule category are no
more than the endomorphisms of the unit object: the component at the unit object is an
injective map from the bimodule transformations of the identity functor to them. -/
theorem exists_injective_id_regular {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ φ : ((𝟙 (regular C) : regular C ⟶ regular C) ⟶ 𝟙 (regular C)) →
        (𝟙_ C.carrier ⟶ 𝟙_ C.carrier), Function.Injective φ :=
  ⟨fun η => η.1.app (𝟙_ C.carrier), fun _ _ h => id_regular_hom_ext C h⟩

/-- Over a field of characteristic two, the action of the generator of the group of order
two on its representations is a natural transformation of the identity functor that is no
bimodule transformation of the identity bimodule functor: at the unit object it is the
identity, and at the regular representation it is not. -/
theorem generatorAction_ne_val (K : Type w) [Field K] [CharP K 2]
    (η : (𝟙 (regular (FinTensorCat.repCyclicTwo K)) :
      regular (FinTensorCat.repCyclicTwo K) ⟶ regular (FinTensorCat.repCyclicTwo K)) ⟶
        𝟙 (regular (FinTensorCat.repCyclicTwo K))) :
    η.1 ≠ generatorAction K := by
  intro h
  have h1 : η = 𝟙 _ := by
    apply id_regular_hom_ext
    rw [h]
    exact generatorAction_app_unit K
  have h2 : (generatorAction K).app (swapPlane K) = 𝟙 (swapPlane K) := by
    rw [← h, h1]
    rfl
  exact generatorAction_app_swapPlane_ne K h2

/-- The bimodule transformations, the 2-morphisms of the bicategory, are not all the natural
transformations between the underlying functors: there are a finite tensor category and a
natural transformation of the identity functor of its identity bimodule category that
underlies none. -/
theorem exists_natTrans_forall_val_ne :
    ∃ (C : FinTensorCat.{0, 0, 1} (ZMod 2)) (α : 𝟭 C.carrier ⟶ 𝟭 C.carrier),
      ∀ η : (𝟙 (regular C) : regular C ⟶ regular C) ⟶ 𝟙 (regular C), η.1 ≠ α :=
  ⟨FinTensorCat.repCyclicTwo (ZMod 2), generatorAction (ZMod 2),
    generatorAction_ne_val (ZMod 2)⟩

end UnitComponent

/-- An adjunction in the bicategory of bimodule categories gives an adjunction between the
underlying functors, with the same unit and counit. -/
def adjunctionToFunctor {M N : FinBimodCat k C D} {f : M ⟶ N} {g : N ⟶ M}
    (adj : Bicategory.Adjunction f g) : f.toFunctor ⊣ g.toFunctor :=
  Adjunction.mkOfUnitCounit
    { unit := adj.unit.1
      counit := adj.counit.1
      left_triangle := by
        ext m
        have h := congrArg (fun t => t.1.app m) adj.left_triangle
        simp [-Bicategory.Adjunction.left_triangle, Bicategory.leftZigzag,
          bicategoricalComp] at h
        erw [Category.id_comp, Category.id_comp] at h
        simp
        exact h
      right_triangle := by
        ext n
        have h := congrArg (fun t => t.1.app n) adj.right_triangle
        simp [-Bicategory.Adjunction.right_triangle, Bicategory.rightZigzag,
          bicategoricalComp] at h
        erw [Category.id_comp, Category.id_comp] at h
        simp
        exact h }

/-- The unit of the adjunction of underlying functors is the underlying transformation of
the unit. -/
theorem adjunctionToFunctor_unit {M N : FinBimodCat k C D} {f : M ⟶ N} {g : N ⟶ M}
    (adj : Bicategory.Adjunction f g) : (adjunctionToFunctor adj).unit = adj.unit.1 :=
  rfl

/-- An adjunction in the bicategory of bimodule categories is an adjunction in the same
direction between the underlying functors: the left adjoint 2-morphism is the left adjoint
functor. -/
theorem nonempty_adjunction_toFunctor {M N : FinBimodCat k C D} {f : M ⟶ N} {g : N ⟶ M}
    (adj : Bicategory.Adjunction f g) : Nonempty (f.toFunctor ⊣ g.toFunctor) :=
  ⟨adjunctionToFunctor adj⟩

/-- The identity functor of a bimodule category is part of an infinite chain of
adjunctions, all of whose members are the identity. -/
theorem hasAdjointChain_id (M : FinBimodCat k C D) : HasAdjointChain (𝟙 M) :=
  ⟨fun _ => 𝟙 M, fun _ => 𝟙 M, rfl, fun _ => ⟨⟨Bicategory.Adjunction.id M⟩,
    ⟨Bicategory.Adjunction.id M⟩⟩⟩

/-- A 2-morphism that is part of an infinite chain of adjunctions has a right adjoint. -/
theorem HasAdjointChain.exists_rightAdjoint {M N : FinBimodCat k C D} {f : M ⟶ N}
    (h : HasAdjointChain f) : ∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction f g) := by
  obtain ⟨F, G, rfl, hFG⟩ := h
  exact ⟨G 0, (hFG 0).1⟩

/-- A 2-morphism that is part of an infinite chain of adjunctions has a left adjoint. -/
theorem HasAdjointChain.exists_leftAdjoint {M N : FinBimodCat k C D} {f : M ⟶ N}
    (h : HasAdjointChain f) : ∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction g f) := by
  obtain ⟨F, G, rfl, hFG⟩ := h
  refine ⟨G (-1), ?_⟩
  have := (hFG (-1)).2
  simpa using this

/-- The right adjoint in an infinite chain of adjunctions is again part of one: the chain
can be shifted. -/
theorem HasAdjointChain.exists_rightAdjoint_hasAdjointChain {M N : FinBimodCat k C D}
    {f : M ⟶ N} (h : HasAdjointChain f) :
    ∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction f g) ∧ HasAdjointChain g := by
  obtain ⟨F, G, rfl, hFG⟩ := h
  exact ⟨G 0, (hFG 0).1, G, fun n => F (n + 1), rfl, fun n => ⟨(hFG n).2, (hFG (n + 1)).1⟩⟩

/-- An ambidextrous adjunction gives an infinite chain of adjunctions: when `g` is both right
and left adjoint to `f`, the chain `⋯ ⊣ g ⊣ f ⊣ g ⊣ f ⊣ ⋯` repeats the two 2-morphisms. -/
theorem hasAdjointChain_of_adjunction_of_adjunction {M N : FinBimodCat k C D} {f : M ⟶ N}
    {g : N ⟶ M} (adj₁ : Bicategory.Adjunction f g) (adj₂ : Bicategory.Adjunction g f) :
    HasAdjointChain f :=
  ⟨fun _ => f, fun _ => g, rfl, fun _ => ⟨⟨adj₁⟩, ⟨adj₂⟩⟩⟩

/-- An infinite chain of adjunctions splits into its two halves: a 2-morphism `f` is part of
one exactly when it has successive right adjoints of all orders, `f ⊣ fᴿ ⊣ fᴿᴿ ⊣ ⋯`, and
successive left adjoints of all orders, `⋯ ⊣ fᴸᴸ ⊣ fᴸ ⊣ f`. The adjoint of an adjoint is not
asked to be the 2-morphism one started from. -/
theorem hasAdjointChain_iff {M N : FinBimodCat k C D} (f : M ⟶ N) :
    HasAdjointChain f ↔
      (∃ (F : ℕ → (M ⟶ N)) (G : ℕ → (N ⟶ M)), F 0 = f ∧
        ∀ n : ℕ, Nonempty (Bicategory.Adjunction (F n) (G n)) ∧
          Nonempty (Bicategory.Adjunction (G n) (F (n + 1)))) ∧
      ∃ (F : ℕ → (M ⟶ N)) (G : ℕ → (N ⟶ M)), F 0 = f ∧
        ∀ n : ℕ, Nonempty (Bicategory.Adjunction (G n) (F n)) ∧
          Nonempty (Bicategory.Adjunction (F (n + 1)) (G n)) := by
  constructor
  · rintro ⟨F, G, h0, hFG⟩
    refine ⟨⟨fun n => F n, fun n => G n, h0, fun n => ⟨(hFG n).1, ?_⟩⟩,
      ⟨fun n => F (-(n : ℤ)), fun n => G (-(n : ℤ) - 1), by simpa using h0, fun n => ⟨?_, ?_⟩⟩⟩
    · simpa using (hFG n).2
    · have h := (hFG (-(n : ℤ) - 1)).2
      rwa [sub_add_cancel] at h
    · have h := (hFG (-(n : ℤ) - 1)).1
      have e : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by push_cast; ring
      change Nonempty (Bicategory.Adjunction (F (-((n + 1 : ℕ) : ℤ))) (G (-(n : ℤ) - 1)))
      rwa [e]
  · rintro ⟨⟨F, G, h0, hFG⟩, ⟨F', G', h0', hFG'⟩⟩
    refine ⟨fun n => Int.casesOn n (fun m => F m) (fun m => F' (m + 1)),
      fun n => Int.casesOn n (fun m => G m) (fun m => G' m), h0, ?_⟩
    rintro (m | m)
    · exact ⟨(hFG m).1, (hFG m).2⟩
    · refine ⟨(hFG' m).2, ?_⟩
      rcases m with _ | m
      · have h := (hFG' 0).1
        rw [h0', ← h0] at h
        exact h
      · exact (hFG' (m + 1)).1

/-- A bimodule functor that is part of an infinite chain of adjunctions is exact: besides
being right exact, it preserves finite limits, because its underlying functor is a right
adjoint. -/
theorem HasAdjointChain.preservesFiniteLimits {M N : FinBimodCat k C D} {f : M ⟶ N}
    (h : HasAdjointChain f) : PreservesFiniteLimits f.toFunctor := by
  obtain ⟨g, ⟨adj⟩⟩ := h.exists_leftAdjoint
  have : PreservesLimitsOfSize.{0, 0} f.toFunctor :=
    (adjunctionToFunctor adj).rightAdjoint_preservesLimits
  exact PreservesFiniteLimits.mk fun J _ _ => inferInstance

section Augmentation

variable (k : Type w) [Field k]

attribute [local instance] FiniteModules.finite_dualNumber

/-- Between finite bimodule categories over finite-dimensional vector spaces, every natural
transformation between 2-morphisms is a 3-morphism: it commutes with the lineators. -/
theorem isBimoduleTransformation_of_fgModuleCat
    {M N : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    {f g : M ⟶ N} (η : f.toFunctor ⟶ g.toFunctor) :
    IsBimoduleTransformation (FinTensorCat.fgModuleCat k).carrier
      (FinTensorCat.fgModuleCat k).carrier η := by
  let : MonoidalCategory.MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
  let : MonoidalCategory.MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  let : MonoidalCategory.MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  let : MonoidalCategory.MonoidalRightAction (FGModuleCat.{w} k) N.carrier := N.rightAction
  let : f.toFunctor.LeftLinear (FGModuleCat.{w} k) := f.leftLinear
  let : f.toFunctor.RightLinear (FGModuleCat.{w} k) := f.rightLinear
  let : g.toFunctor.LeftLinear (FGModuleCat.{w} k) := g.leftLinear
  let : g.toFunctor.RightLinear (FGModuleCat.{w} k) := g.rightLinear
  exact FiniteModules.isBimoduleTransformation_of_natTrans M.leftAction_bilinear
    M.rightAction_bilinear f.isRightExactLinear η

/-- Between finite bimodule categories over finite-dimensional vector spaces, a bimodule
functor is determined by its underlying functor: two bimodule functors with the same
functor have the same lineators, because the identity transformation between them commutes
with the lineators. -/
theorem eq_of_toFunctor_eq
    {M N : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    {f g : M ⟶ N} (h : f.toFunctor = g.toFunctor) : f = g := by
  have key := isBimoduleTransformation_of_fgModuleCat k (f := f) (g := g) (eqToHom h)
  cases f with | @mk T l r e mid =>
  cases g with | @mk T' l' r' e' mid' =>
  dsimp only at h
  subst h
  refine BimoduleFunctor.ext_of_δ _ _ rfl (fun c m => heq_of_eq ?_) (fun m d => heq_of_eq ?_)
  · simpa using key.1 c m
  · simpa using key.2 m d

/-- Between finite bimodule categories over finite-dimensional vector spaces, an adjunction
between the underlying functors of two 2-morphisms is an adjunction in the bicategory: its
unit and its counit are bimodule transformations. -/
def adjunctionOfFunctor
    {M N : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    {f : M ⟶ N} {g : N ⟶ M} (adj : f.toFunctor ⊣ g.toFunctor) : Bicategory.Adjunction f g where
  unit := ⟨adj.unit, isBimoduleTransformation_of_fgModuleCat k (f := 𝟙 _) (g := f ≫ g) _⟩
  counit := ⟨adj.counit, isBimoduleTransformation_of_fgModuleCat k (f := g ≫ f) (g := 𝟙 _) _⟩
  left_triangle := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp [Bicategory.leftZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact adj.left_triangle_components m
  right_triangle := by
    apply BimoduleFunctor.hom_ext
    ext n
    simp [Bicategory.rightZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact adj.right_triangle_components n

/-- Over vector spaces, the adjunctions of the bicategory are the adjunctions between the
underlying functors: passing to the bicategory and back gives the same unit. -/
theorem adjunctionToFunctor_adjunctionOfFunctor_unit
    {M N : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k)}
    {f : M ⟶ N} {g : N ⟶ M} (adj : f.toFunctor ⊣ g.toFunctor) :
    (adjunctionToFunctor (adjunctionOfFunctor k adj)).unit = adj.unit :=
  rfl

/-- Extension of scalars along the augmentation `k[ε] → k` of the dual numbers, the functor
`M ↦ M / ε M`, as a 2-morphism from the bimodule category of modules over the dual numbers
to the bimodule category of vector spaces. -/
noncomputable def extendAugmentation :
    fgModuleCat k (DualNumber k) ⟶ fgModuleCat k k :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.extendAugmentation k)
    (FiniteModules.isRightExactLinear_extendAugmentation k)

/-- Restriction of scalars along the augmentation of the dual numbers, which lets `ε` act by
zero on a vector space, as a 2-morphism from the bimodule category of vector spaces to the
bimodule category of modules over the dual numbers. -/
noncomputable def restrictAugmentation :
    fgModuleCat k k ⟶ fgModuleCat k (DualNumber k) :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.restrictAugmentation k)
    (FiniteModules.isRightExactLinear_restrictAugmentation k)

/-- Extension of scalars along the augmentation of the dual numbers is left adjoint to
restriction of scalars in the bicategory of bimodule categories over vector spaces: the unit
and the counit of the adjunction of functors are bimodule transformations. -/
noncomputable def augmentationAdjunction :
    Bicategory.Adjunction (extendAugmentation k) (restrictAugmentation k) :=
  adjunctionOfFunctor k (FiniteModules.augmentationAdjunction k)

/-- The adjunction between extension and restriction of scalars is not ambidextrous:
extension of scalars is not right adjoint to restriction of scalars, because it is not left
exact. Left and right adjoints of a 2-morphism are different conditions. -/
theorem isEmpty_adjunction_restrictAugmentation_extendAugmentation :
    IsEmpty (Bicategory.Adjunction (restrictAugmentation k) (extendAugmentation k)) := by
  refine ⟨fun adj => FiniteModules.not_preservesFiniteLimits_extendAugmentation k ?_⟩
  have : PreservesLimitsOfSize.{0, 0} (extendAugmentation k).toFunctor :=
    (adjunctionToFunctor adj).rightAdjoint_preservesLimits
  have h : PreservesFiniteLimits (extendAugmentation k).toFunctor :=
    PreservesFiniteLimits.mk fun J _ _ => inferInstance
  exact h

/-- A 2-morphism with a right adjoint need not be part of an infinite chain of adjunctions:
extension of scalars along the augmentation of the dual numbers has a right adjoint and no
left adjoint. -/
theorem not_hasAdjointChain_extendAugmentation : ¬ HasAdjointChain (extendAugmentation k) :=
  fun h => FiniteModules.not_preservesFiniteLimits_extendAugmentation k h.preservesFiniteLimits

/-- Restriction of scalars, the right adjoint of extension of scalars, is not part of an
infinite chain of adjunctions either: the left adjoint in such a chain would be extension of
scalars, up to isomorphism of functors, and it has no further left adjoint. -/
theorem not_hasAdjointChain_restrictAugmentation :
    ¬ HasAdjointChain (restrictAugmentation k) := by
  rintro ⟨F, G, h0, hFG⟩
  obtain ⟨adj₁⟩ := (hFG (-1)).2
  obtain ⟨adj₂⟩ := (hFG (-1)).1
  have e : (-1 : ℤ) + 1 = 0 := by norm_num
  rw [e, h0] at adj₁
  have i : (G (-1)).toFunctor ≅ (extendAugmentation k).toFunctor :=
    (adjunctionToFunctor adj₁).leftAdjointUniq (adjunctionToFunctor (augmentationAdjunction k))
  have : PreservesLimitsOfSize.{0, 0} (G (-1)).toFunctor :=
    (adjunctionToFunctor adj₂).rightAdjoint_preservesLimits
  have hG : PreservesFiniteLimits (G (-1)).toFunctor :=
    PreservesFiniteLimits.mk fun J _ _ => inferInstance
  have h : PreservesFiniteLimits (extendAugmentation k).toFunctor :=
    preservesFiniteLimits_of_natIso i
  exact FiniteModules.not_preservesFiniteLimits_extendAugmentation k h

/-- Not every 2-morphism between finite bimodule categories is part of an infinite chain of
adjunctions. -/
theorem exists_not_hasAdjointChain :
    ∃ (M N : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k))
      (f : M ⟶ N), ¬ HasAdjointChain f :=
  ⟨_, _, extendAugmentation k, not_hasAdjointChain_extendAugmentation k⟩

/-- Restriction of scalars along the exchange of the two factors of the algebra `k × k`, as a
2-morphism from the bimodule category of modules over `k × k` to itself. -/
noncomputable def swap : fgModuleCat k (k × k) ⟶ fgModuleCat k (k × k) :=
  FiniteModules.vectBimoduleFunctor k
    (FiniteModules.restrictFunctor k (AlgHom.prod (AlgHom.snd k k k) (AlgHom.fst k k k)))
    (FiniteModules.isRightExactLinear_restrictFunctor k _)

/-- The exchange 2-morphism is adjoint to itself, on both sides: restricting scalars twice
along the exchange of factors gives back the module. -/
noncomputable def swapAdjunction : Bicategory.Adjunction (swap k) (swap k) :=
  adjunctionOfFunctor k
    (CategoryTheory.Equivalence.mk (swap k).toFunctor (swap k).toFunctor
      (FiniteModules.restrictFunctorCompIso k _ _ fun _ => rfl).symm
      (FiniteModules.restrictFunctorCompIso k _ _ fun _ => rfl)).toAdjunction

/-- The exchange 2-morphism is part of an infinite chain of adjunctions, all of whose members
are the exchange 2-morphism. -/
theorem hasAdjointChain_swap : HasAdjointChain (swap k) :=
  ⟨fun _ => swap k, fun _ => swap k, rfl, fun _ => ⟨⟨swapAdjunction k⟩, ⟨swapAdjunction k⟩⟩⟩

/-- The exchange 2-morphism is not the identity, even up to isomorphism of functors: on the
module `k` on which `(a, b)` acts by `a`, the element `(1, 0)` acts by `1`, and on its image
it acts by `0`. -/
theorem isEmpty_iso_swap_toFunctor_id :
    IsEmpty ((swap k).toFunctor ≅ 𝟭 (FGModuleCat.{w} (k × k))) := by
  refine ⟨fun i => ?_⟩
  let : Module (k × k) k := Module.compHom k (RingHom.fst k k)
  have : Module.Finite (k × k) k :=
    Module.Finite.of_surjective
      ({ toFun := Prod.fst
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : (k × k) →ₗ[k × k] k) fun x => ⟨(x, 0), rfl⟩
  let M : FGModuleCat.{w} (k × k) := FGModuleCat.of (k × k) k
  let N := (FiniteModules.restrictFunctor k
      (AlgHom.prod (AlgHom.snd k k k) (AlgHom.fst k k k))).obj M
  have key : ∀ x : N, ((1, 0) : k × k) • x = 0 := by
    intro x
    change ((AlgHom.prod (AlgHom.snd k k k) (AlgHom.fst k k k)) ((1, 0) : k × k)) •
      (show M from x) = 0
    change (RingHom.fst k k) ((0, 1) : k × k) • (show k from x) = (0 : k)
    exact zero_mul _
  have key2 : ∀ x : M, ((1, 0) : k × k) • x = x := by
    intro x
    change (RingHom.fst k k) ((1, 0) : k × k) • (show k from x) = (show k from x)
    exact one_mul _
  let e : N ≅ M := i.app M
  have h₀ : ∀ x : N, e.hom.hom.hom x = 0 := by
    intro x
    have h := e.hom.hom.hom.map_smul ((1, 0) : k × k) x
    rw [key x, map_zero] at h
    exact (key2 _).symm.trans h.symm
  have h₁ : ∀ x : M, e.hom.hom.hom (e.inv.hom.hom x) = x := fun x =>
    congrArg (fun f => f.hom.hom x) e.inv_hom_id
  exact one_ne_zero ((h₁ (1 : k)).symm.trans (h₀ _))

/-- A 2-morphism can be part of an infinite chain of adjunctions without being isomorphic to
an identity. -/
theorem exists_hasAdjointChain_isEmpty_iso_id :
    ∃ (M : FinBimodCat k (FinTensorCat.fgModuleCat k) (FinTensorCat.fgModuleCat k))
      (f : M ⟶ M), HasAdjointChain f ∧ IsEmpty (f.toFunctor ≅ 𝟭 M.carrier) :=
  ⟨_, swap k, hasAdjointChain_swap k, isEmpty_iso_swap_toFunctor_id k⟩

end Augmentation

section CyclicQuiver

variable (k : Type w) [Field k]

/-- The functor `M ↦ eᵢ M` from the modules over the algebra of the cyclic quiver with two
vertices and radical square zero to vector spaces, for the idempotent `eᵢ` of the vertex `i`,
as a 2-morphism between bimodule categories over vector spaces. -/
noncomputable def cornerCell (i : Bool) :
    fgModuleCat k (FiniteModules.CyclicQuiverAlgebra k) ⟶ fgModuleCat k k :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.cornerFunctor k i)
    (FiniteModules.isRightExactLinear_cornerFunctor k i)

/-- The functor `V ↦ P ⊗ V` from vector spaces to the modules over the algebra of the cyclic
quiver, for the projective module `P` generated by the idempotent of the vertex `i`, as a
2-morphism between bimodule categories over vector spaces. -/
noncomputable def inducedCell (i : Bool) :
    fgModuleCat k k ⟶ fgModuleCat k (FiniteModules.CyclicQuiverAlgebra k) :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.inducedFunctor k i)
    (FiniteModules.isRightExactLinear_inducedFunctor k i)

/-- The induced module at a vertex is left adjoint, in the bicategory, to the part fixed by
the idempotent of the same vertex. -/
noncomputable def inducedCornerAdjunction (i : Bool) :
    Bicategory.Adjunction (inducedCell k i) (cornerCell k i) :=
  adjunctionOfFunctor k (FiniteModules.inducedCornerAdjunction k i)

/-- The part fixed by the idempotent of a vertex is left adjoint, in the bicategory, to the
induced module at the other vertex. -/
noncomputable def cornerInducedAdjunction (i : Bool) :
    Bicategory.Adjunction (cornerCell k i) (inducedCell k (!i)) :=
  adjunctionOfFunctor k (FiniteModules.cornerInducedAdjunction k i)

/-- The 2-morphism `M ↦ eᵢ M` is part of an infinite chain of adjunctions, of period four:
`⋯ ⊣ P ⊗ - ⊣ eᵢ ⊣ P' ⊗ - ⊣ eⱼ ⊣ P ⊗ - ⊣ eᵢ ⊣ ⋯`, where `j` is the other vertex and `P`,
`P'` are the projective modules of `i` and of `j`. -/
theorem hasAdjointChain_cornerCell (i : Bool) : HasAdjointChain (cornerCell k i) := by
  refine ⟨fun n => cornerCell k (xor i n.bodd), fun n => inducedCell k (!xor i n.bodd),
    by simp, fun n => ⟨⟨cornerInducedAdjunction k _⟩, ?_⟩⟩
  have e : xor i (n + 1).bodd = !xor i n.bodd := by
    rw [Int.bodd_add, Int.bodd_one]
    cases i <;> cases n.bodd <;> rfl
  change Nonempty (Bicategory.Adjunction (inducedCell k (!xor i n.bodd))
    (cornerCell k (xor i (n + 1).bodd)))
  rw [e]
  exact ⟨inducedCornerAdjunction k _⟩

/-- The chain of `M ↦ eᵢ M` does not repeat a pair: no 2-morphism is both right and left
adjoint to it. Its right adjoint is the induced module at the other vertex, its left adjoint
the induced module at `i`, and these are not isomorphic. -/
theorem isEmpty_adjunction_of_adjunction_cornerCell (i : Bool)
    {g : fgModuleCat k k ⟶ fgModuleCat k (FiniteModules.CyclicQuiverAlgebra k)}
    (adj : Bicategory.Adjunction (cornerCell k i) g) :
    IsEmpty (Bicategory.Adjunction g (cornerCell k i)) :=
  ⟨fun adj' => (FiniteModules.isEmpty_adjunction_of_adjunction_cornerFunctor k i
    (adjunctionToFunctor adj)).false (adjunctionToFunctor adj')⟩

/-- Being part of an infinite chain of adjunctions is weaker than having an ambidextrous
adjoint: some 2-morphism is part of such a chain, and none of its right adjoints is also a
left adjoint. -/
theorem exists_hasAdjointChain_forall_isEmpty_adjunction :
    ∃ (C D : FinTensorCat.{w, w, w + 1} k) (M N : FinBimodCat k C D) (f : M ⟶ N),
      HasAdjointChain f ∧
        ∀ g : N ⟶ M, Nonempty (Bicategory.Adjunction f g) →
          IsEmpty (Bicategory.Adjunction g f) :=
  ⟨_, _, _, _, cornerCell k false, hasAdjointChain_cornerCell k false, fun _ ⟨adj⟩ =>
    isEmpty_adjunction_of_adjunction_cornerCell k false adj⟩

end CyclicQuiver

/-- Having adjoints on both sides is weaker than being part of an infinite chain of adjunctions:
the functor that forgets the action of `k[x, y] / (x, y)²` on a module has both, and its right
adjoint has no right exact right adjoint. -/
theorem exists_adjunctions_not_hasAdjointChain (k : Type w) [Field k] :
    ∃ (C D : FinTensorCat.{w, w, w + 1} k) (M N : FinBimodCat k C D) (f : M ⟶ N) (g h : N ⟶ M),
      Nonempty (Bicategory.Adjunction g f) ∧ Nonempty (Bicategory.Adjunction f h) ∧
        ¬ HasAdjointChain f := by
  have := FiniteModules.finite_trivSqZeroExt k
  obtain ⟨L, R, hL, hR, ⟨a⟩, ⟨b⟩⟩ := FiniteModules.exists_adjunction_restrictFunctor k
  let f : fgModuleCat k (TrivSqZeroExt k (k × k)) ⟶ fgModuleCat k k :=
    FiniteModules.vectBimoduleFunctor k (FiniteModules.restrictFunctor k (Algebra.ofId k _))
      (FiniteModules.isRightExactLinear_restrictFunctor k _)
  refine ⟨_, _, _, _, f, FiniteModules.vectBimoduleFunctor k L hL,
    FiniteModules.vectBimoduleFunctor k R hR, ⟨adjunctionOfFunctor k a⟩,
    ⟨adjunctionOfFunctor k b⟩, ?_⟩
  rintro ⟨F, G, h0, hFG⟩
  obtain ⟨⟨a₀⟩, ⟨a₁⟩⟩ := hFG 0
  rw [h0] at a₀
  exact (FiniteModules.isEmpty_adjunction_of_adjunction_restrictFunctor (adjunctionToFunctor a₀)
    (F (0 + 1)).isRightExactLinear.2.2).false (adjunctionToFunctor a₁)

end FinBimodCat

end TensorCat
