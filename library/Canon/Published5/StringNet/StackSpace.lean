import Canon.Lemmas.Published5.StringNet.StackClass

/-!
# Composition of string nets on the annulus

The class of a stack of two coloured graphs on the annulus depends only on their classes, and it is
bilinear in these. This is the composition of the category of boundary values on the circle.

## Main definitions

* `Published5.StringNet.stackSpace`: the bilinear composition.

## Main results

* `Published5.StringNet.stackSpace_mk`: on classes of graphs it is the class of the stack.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet FurtherTheorems.AnnularNets

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [Linear k C] [PivotalCategoryB C] {V W X : CircleValue C}

/-- A fixed coloured graph on the annulus stacked on top of string nets. -/
noncomputable def stackMap (G₁ : AnnulusGraph V W) : AnnulusSpace k W X →ₗ[k] AnnulusSpace k V X :=
  Submodule.liftQ _ (Finsupp.linearCombination k fun G₂ => SpaceWithLegs.mk k (stackGraph G₁ G₂))
    (Submodule.span_le.2 fun c hc => by
      obtain ⟨n, x, G, M, h, y, hd, hy, ha, h0, rfl⟩ := hc
      simpa using sum_stackGraph_right k G₁ hd hy ha h0)

theorem stackMap_mk (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X) :
    stackMap k G₁ (SpaceWithLegs.mk k G₂) = SpaceWithLegs.mk k (stackGraph G₁ G₂) := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

/-- The composition of string nets on the annulus: the bilinear map that carries the classes of two
coloured graphs to the class of their stack, the first on top of the second.

See more: kirillov-string-net-turaev-viro p.17
See more: kirillov-string-net-turaev-viro p.20 -/
noncomputable def stackSpace :
    AnnulusSpace k V W →ₗ[k] AnnulusSpace k W X →ₗ[k] AnnulusSpace k V X :=
  Submodule.liftQ _ (Finsupp.linearCombination k fun G₁ => stackMap k G₁)
    (Submodule.span_le.2 fun c hc => by
      obtain ⟨n, x, G, M, h, y, hd, hy, ha, h0, rfl⟩ := hc
      refine SpaceWithLegs.hom_ext fun G₂ => ?_
      simpa [stackMap_mk] using sum_stackGraph_left k G₂ hd hy ha h0)

/-- The composite of the classes of two graphs is the class of their stack. -/
theorem stackSpace_mk (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X) :
    stackSpace k (SpaceWithLegs.mk k G₁) (SpaceWithLegs.mk k G₂) =
      SpaceWithLegs.mk k (stackGraph G₁ G₂) := by
  refine (LinearMap.congr_fun (Submodule.liftQ_apply _ _ _) _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul, stackMap_mk]

end Published5.StringNet
