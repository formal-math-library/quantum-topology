import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Extension
import Canon.TangleGeneral.Local.Proofs.Closure

/-!
# Diagrams decorated by smooth families of allowed functions

Let functions be allowed over the simplices of each space of a diagram, so that the maps of the
diagram keep what is allowed.  The simplices with smooth families of allowed functions then form
a diagram, which maps locally to the given one.  A map into that diagram lifts by the function zero
where zero is allowed, and a bijective natural change of the pairs followed by forgetting the
functions is again local.

## Main definitions

* `TangleGeneral.Higher.AllowedDiagram Q X F`: allowed functions kept by the maps of a diagram.
* `TangleGeneral.Higher.AllowedDiagram.decorated`: the pairs, with `proj` and `zeroLift`.
* `TangleGeneral.Higher.AllowedDiagram.pairMap`: a map given on the pairs.

## Main results

* `TangleGeneral.Higher.AllowedDiagram.isLocal_proj`: forgetting is local.
* `TangleGeneral.Higher.AllowedDiagram.isLocal_pairMap_proj`: so is changing and forgetting.
-/

open CategoryTheory Simplicial Opposite HigherBord
open TangleGeneral.Local (Diagram IsLocal)

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ} {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Allowed functions over the spaces of a diagram, kept by its maps. -/
structure AllowedDiagram (Q : Diagram N) (X F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The allowed functions over each space. -/
  allowed : ∀ K, AllowedFunctions (Q.obj K) X F
  /-- The maps of the diagram keep what is allowed. -/
  keep : ∀ ⦃K K' : (Fin N → SimplexCategory)ᵒᵖ⦄ (a : K ⟶ K') ⦃L : SimplexCategoryᵒᵖ⦄
    (x : (Q.obj K).obj L) (s : ExtSimplex L.unop.len) (u : X × ExtSimplex L.unop.len → F),
      (allowed K).Allows x s u → (allowed K').Allows ((Q.map a).app L x) s u

namespace AllowedDiagram

variable {Q Q' P : Diagram N} (D : AllowedDiagram Q X F) (D' : AllowedDiagram Q' X F)

/-- **The decorated diagram**: its maps do not change the functions. -/
def decorated : Diagram N where
  obj K := (D.allowed K).decorated
  map {K K'} a :=
    { app := fun L ↦ ↾fun z ↦
        ⟨((Q.map a).app L z.1.1, z.1.2), z.2.1, fun s ↦ D.keep a _ s _ (z.2.2 s)⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact NatTrans.naturality_apply (Q.map a) f z.1.1 }
  map_id K := by
    ext L z
    exact Subtype.ext
      (Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_id K) L) z.1.1) rfl)
  map_comp a b := by
    ext L z
    exact Subtype.ext
      (Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_comp a b) L) z.1.1) rfl)

/-- The functions are forgotten. -/
def proj : D.decorated ⟶ Q where
  app K := (D.allowed K).proj
  naturality _ _ _ := rfl

/-- **Forgetting the functions is local.** -/
theorem isLocal_proj : IsLocal D.proj :=
  Local.isLocal_of_levelwise fun K ↦ (D.allowed K).isWeakEquivalence_proj

/-- The lift of a map by the function zero, where this is allowed. -/
def zeroLift (φ : P ⟶ Q) (h : ∀ K L (x : (P.obj K).obj L) s,
    (D.allowed K).Allows ((φ.app K).app L x) s 0) : P ⟶ D.decorated where
  app K :=
    { app := fun L ↦ ↾fun x ↦ ⟨((φ.app K).app L x, 0), contDiff_const, h K L x⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact NatTrans.naturality_apply (φ.app K) f x }
  naturality K K' a := by
    ext L x
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality a) L) x

/-- Forgetting the function zero gives back the map. -/
theorem zeroLift_proj (φ : P ⟶ Q) (h : ∀ K L (x : (P.obj K).obj L) s,
    (D.allowed K).Allows ((φ.app K).app L x) s 0) : D.zeroLift φ h ≫ D.proj = φ :=
  rfl

variable
  (f : ∀ ⦃K L⦄, (D.allowed K).decorated.obj L → (D'.allowed K).decorated.obj L)
  (hf : ∀ ⦃K L L'⦄ (φ : L ⟶ L') (z : (D.allowed K).decorated.obj L),
    f ((D.allowed K).decorated.map φ z) = (D'.allowed K).decorated.map φ (f z))
  (hfK : ∀ ⦃K K'⦄ (a : K ⟶ K') ⦃L⦄ (z : (D.decorated.obj K).obj L),
    f ((D.decorated.map a).app L z) = (D'.decorated.map a).app L (f z))

/-- **A map given on the pairs**, natural in the simplices and in the indices. -/
def pairMap : D.decorated ⟶ D'.decorated where
  app K :=
    { app := fun L ↦ ↾fun z ↦ f z
      naturality := fun L L' φ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ hf φ z }
  naturality K K' a := by
    ext L z
    exact hfK a z

/-- **A bijective change of the pairs followed by forgetting is local.** -/
theorem isLocal_pairMap_proj (hbij : ∀ ⦃K L⦄, Function.Bijective (@f K L)) :
    IsLocal (D.pairMap D' f hf hfK ≫ D'.proj) := by
  have : ∀ K, IsIso ((D.pairMap D' f hf hfK).app K) := fun K ↦
    have : ∀ L, IsIso (((D.pairMap D' f hf hfK).app K).app L) := fun L ↦
      (isIso_iff_bijective _).2 (hbij (K := K) (L := L))
    NatIso.isIso_of_isIso_app _
  refine Local.isLocal_of_levelwise fun K ↦ ?_
  exact (Canon.IsWeakEquivalence.of_isIso ((D.pairMap D' f hf hfK).app K)).comp
    (D'.allowed K).isWeakEquivalence_proj

end AllowedDiagram

end TangleGeneral.Higher
