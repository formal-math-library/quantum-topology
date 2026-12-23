import Canon.TangleGeneral.Descent.Proofs.MapSpaceCommute
import Canon.TangleGeneral.Descent.Proofs.Comparison
import Canon.TangleGeneral.Labels.Proofs.LabelTheories.Opens
import Canon.TangleGeneral.Targets.Proofs.Truncation

/-!
# Theories with values in an injectively fibrant diagram are excisive

For an injectively fibrant Segal diagram the theories which are constant at an object on the
empty tangles agree up to weak equivalence, on every open set and compatibly with restriction,
with those in the injective replacement of the diagram.  So they are excisive, and in particular
those in the truncation of the replacement of a Segal space.

## Main definitions

* `TangleGeneral.Descent.postTheories c g`: composition of theories with a map of the values.

## Main results

* `TangleGeneral.Descent.isExcisive_theoriesPresheaf_constAt`.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat TopologicalSpace HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherTangle TangleGeneral.Labels
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ} {Z Z' : Local.Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z) (g : Z ⟶ Z')
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Composition of theories with a map of the values. -/
def postTheories (π : C(X, Planes r e n)) : theories c π ⟶ theories (c ≫ g) π :=
  pullback.map _ _ _ _ (mapSpace.postcomp _ g) (𝟙 _) (mapSpace.postcomp _ g)
    (mapSpace_precomp_postcomp _ g)
    (by rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.postcomp_ofHom])

/-- Composition with a levelwise weak equivalence of injectively fibrant values changes no
theories. -/
theorem isWeakEquivalence_postTheories (hZ : Canon.IsInjectivelyFibrant Z)
    (hZ' : Canon.IsInjectivelyFibrant Z') (hg : ∀ K, HigherCat.IsWeakEquivalence (g.app K))
    (π : C(X, Planes r e n)) : HigherCat.IsWeakEquivalence (postTheories c g π) := by
  have := mapSpace.fibration_precomp (emptyLabelled (pathStart π)) hZ
  have := mapSpace.fibration_precomp (emptyLabelled (pathStart π)) hZ'
  have := mapSpace.kanComplex (X := HigherBord.IntN (e + n)) hZ
  have := mapSpace.kanComplex (X := HigherBord.IntN (e + n)) hZ'
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have hg' : Canon.IsLevelwiseWeakEquivalence g := fun K ↦ (Bridge.isWeakEquivalence_iff _).2 (hg K)
  refine (Bridge.isWeakEquivalence_iff _).1 ?_
  unfold postTheories
  exact Canon.IsWeakEquivalence.pullback_map _ _
    (mapSpace.isWeakEquivalence_postcomp_of_levelwise hg' hZ hZ' _) (.of_isIso (𝟙 _))
    (mapSpace.isWeakEquivalence_postcomp_of_levelwise hg' hZ hZ' _)

/-- Composition commutes with restriction of theories. -/
theorem restrictTheories_postTheories {π : C(X, Planes r e n)} {π' : C(Y, Planes r e n)}
    (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) :
    restrictTheories c f hf ≫ postTheories c g π =
      postTheories c g π' ≫ restrictTheories (c ≫ g) f hf := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [restrictTheories, postTheories, pullback.map, Category.assoc, pullback.lift_fst,
    pullback.lift_fst_assoc]
  rw [mapSpace_precomp_postcomp]

/-- Composition, on the theories over the open sets. -/
def postTheoriesPresheaf (π : C(X, Planes r e n)) :
    theoriesPresheaf π c ⟶ theoriesPresheaf π (c ≫ g) where
  app U := postTheories c g (π.restrict (U.unop : Set X))
  naturality _ _ _ := restrictTheories_postTheories c g _ _

/-- **Theories constant at an object of an injectively fibrant Segal diagram on the empty tangles
are excisive.** -/
theorem isExcisive_theoriesPresheaf_constAt (π : C(X, Planes 0 e n))
    {Z : NUpleSimplicialSpace.{0} (e + n)} (hZ : Canon.IsInjectivelyFibrant Z)
    (hS : IsNUpleSegal Z) (z : Z.Obj) :
    IsExcisive (theoriesPresheaf π (NUpleSimplicialSpace.constAt (HigherBord.IntN (e + n)) z)) := by
  have hK : ∀ d, SSet.KanComplex (Z.obj d) := hZ.kanComplex_obj
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant hK
  have hb : NUpleSimplicialSpace.constAt (HigherBord.IntN (e + n)) z ≫
      Canon.InjectiveReplacement.unit Z = baseMap Z z := by
    refine Canon.mapSpace.ofHom_injective ?_
    refine (congrArg mapSpace.ofHom (constAt_comp _ z)).trans
      (Eq.trans ?_ (mapSpace.ofHom_surjective _).choose_spec.symm)
    exact ((Values.coherentNatIso_hom_ofNatTrans _).trans
      (congrArg mapSpace.ofHom (constAt_comp (Canon.InjectiveReplacement.unit Z) z))).symm
  refine IsExcisive.of_levelwise ?_
    (postTheoriesPresheaf _ (Canon.InjectiveReplacement.unit Z) π)
    (fun U ↦ isWeakEquivalence_postTheories _ _ hZ hR (isWeakEquivalence_unit_app Z) _)
    (fun _ ↦ kanComplex_theories _ _ hZ) fun hUV ↦
      have := mono_map_inclusion π hUV
      fibration_restrictTheories _ hZ _ _
  rw [hb]
  exact isExcisive_theoriesPresheaf z π hK (isExcisive_labelTheories_opens π hK hS z)

/-- **The theories in the truncation of the replacement of a Segal space are excisive.** -/
theorem isExcisive_theoriesPresheaf_truncated (π : C(X, Planes 0 e n))
    {C : NUpleSimplicialSpace.{0} (e + n + 1)} (hC : ∀ K, SSet.KanComplex (C.obj K))
    (hS : IsNFoldSegal C) (x : C.Obj) :
    IsExcisive (theoriesPresheaf π (Z := (appendZeroFunctor (e + n) 1).op ⋙
      Canon.InjectiveReplacement.obj C) (NUpleSimplicialSpace.constAt (HigherBord.IntN (e + n))
      (truncationBase (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x)))) :=
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant hC
  isExcisive_theoriesPresheaf_constAt π
    (Canon.IsInjectivelyFibrant.of_adjunction
      ((appendInitAdjunction (e + n)).whiskerLeft SSet.{0}) hR)
    (isNFoldSegal_truncation (isNFoldSegal_of_isWeakEquivalence (Canon.InjectiveReplacement.unit C)
      (isWeakEquivalence_unit_app C) hS hC hR.kanComplex_obj)).1 _

end TangleGeneral.Descent
