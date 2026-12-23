/-
The modular functor on simple labels of a field theory.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Field
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueComm
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueSwapMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Linked
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Field
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.SphereIso
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.Anomaly

/-!
# The modular functor on simple labels of a field theory

The field theory of the invariant of a modular category gives all the operations of a modular
functor on simple labels.

## Main definitions

* `BordismPresentation.ModularFunctor.HasInvariantValue.labelCore`.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.nonempty_labelCore`.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR DGGPR.Spanning RibbonGraphB
open BordismB BordismB.ParametrizedSurface Metric Set
open scoped TensorProduct DirectSum ContDiff

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [hfin : Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {r : ℂ}
  {Th : GraphTheory C}

/-- The modular functor on simple labels of the theory of the invariant: its spaces, the maps of
its gluing morphisms and the spheres of the balls. -/
def HasInvariantValue.labelCore (h : IsModular ℂ θ)
    (hD : r ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I r Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) :
    LabelCore θ r :=
   { space := Th.space
     map := Th.spaceMap
     map_id := Th.spaceMap_id
     map_comp := Th.spaceMap_comp
     map_addWeight := hT.spaceMap_addWeight (anomaly_ne_zero h hD)
     emptyIso := Th.emptyIso
     emptyIso_map := Th.emptyIso_map
     unionIso := Th.unionIso
     unionIso_map := fun P P' f g k _ _ _ hf hg hk hc _ hw l m hl x =>
       Th.unionIso_map P P' f g k hf hg hk hc hw l m hl x
     unionIso_assoc := fun PX PXD PY PAY hh _ l m n hl x =>
       Th.unionIso_assoc PX PXD PY PAY hh l m n hl x
     unionIso_comm := fun P P' hh _ l m hl x => Th.unionIso_comm P P' hh l m hl x
     unionIso_empty := fun P hh _ l m hl x => Th.unionIso_empty P hh l m hl x
     glue := Th.glueMap
     glue_smul := Th.glueMap_smul hθ
     glue_bijective := fun G l σ c hc => hT.bijective_toModule_glueMap h hD M G l σ c hc
     glue_map := fun G G' _ _ _ _ hf hg hb ha hb' hk hw l p q c hl x =>
       Th.glueMap_natural G G' hf hg hb ha hb' hk hw l p q c hl x
     glue_swap := fun G G' hb hk l p q c hl x =>
       Th.glueMap_swap hθ h.1.2 G G' hb hk l p q c hl x
     glue_comm := fun G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk hf l p q p' q' e e' hl x =>
       Th.glueMap_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk hf l p q p' q' e e' hl x
     glue_union := fun G P P' G' hf hk l m p q c hl x =>
       Th.glueMap_union G P P' G' hf hk l m p q c hl x
     sphereIso := fun P l => hT.sphereEquiv h hD M hθ P l
     sphereIso_map := fun P P' f _ hf hw hg hp l hl x =>
       hT.sphereEquiv_map h hD M hθ P P' f hf hw hg hp l hl x
     twist := fun P A V B f _ hf hw ht l hs htl x =>
       hT.sphereEquiv_twist h hD M hθ P A V B f hf hw ht l hs htl x
     braiding := fun P Q A V W B f _ hf hw ht l hs htl x =>
       hT.sphereEquiv_braiding h hD M hθ P Q A V W B f hf hw ht l hs htl x
     fusion := fun P P' U G Q hlow hupp hl hr l lS lS' p q c A B hlab hS hS' hAB u v =>
       hT.sphereEquiv_fusion h hD M hθ P P' U G Q hlow hupp hl hr l lS lS' p q c A B hlab hS hS'
         hAB u v
     sMove := fun P G ta tb ha hb f hf hw σ d inst l V p hs ht u => by
       obtain rfl : inst = hfin := Subsingleton.elim _ _
       have := h.1.1
       exact hT.sMove h hD M hθ P G ta tb ha hb f hf hw σ d l V p hs ht u }

/-- **The modular functor on simple labels of the theory of the invariant exists.** -/
theorem HasInvariantValue.nonempty_labelCore (h : IsModular ℂ θ)
    (hD : r ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I r Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) :
    Nonempty (LabelCore θ r) :=
  ⟨hT.labelCore h hD M hθ⟩

end BordismPresentation.ModularFunctor

end
