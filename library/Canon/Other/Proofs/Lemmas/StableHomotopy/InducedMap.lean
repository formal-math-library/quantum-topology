import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereYoneda
import Canon.Other.Proofs.StableHomotopy.HomotopyGroup

/-!
# Additivity on stable homotopy

An additive function on stable homotopy is a homomorphism for the sum of classes, and the map
induced on stable homotopy by a morphism of the stable homotopy category is one.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

namespace Spectrum

variable {A : Type} [AddCommGroup A] {E F : Spectrum} {k : ℤ} {χ : E.StableHomotopyGroup k → A}

/-- An additive function takes the sum of classes to the sum of values. -/
theorem IsAdditive.map_add (h : E.IsAdditive k χ) (a b : E.StableHomotopyGroup k) :
    χ (a + b) = χ a + χ b := by
  obtain ⟨-, n, m, hm, f, g, rfl, rfl, -⟩ := exists_concatenation a b
  rw [mk_add_mk]
  exact h n m hm f g

/-- An additive function is a homomorphism of groups. -/
def IsAdditive.toAddMonoidHom (h : E.IsAdditive k χ) : E.StableHomotopyGroup k →+ A :=
  AddMonoidHom.mk' χ h.map_add

/-- The map induced by a morphism of the stable homotopy category is additive. -/
theorem inducedMap_add (u : HomotopyClasses E F) (a b : E.StableHomotopyGroup k) :
    inducedMap u k (a + b) = inducedMap u k a + inducedMap u k b := by
  let P : MorphismProperty stableEquivalences.Localization := fun X Y f =>
    ∀ a b : X.as.obj.StableHomotopyGroup k,
      inducedMap (E := X.as.obj) (F := Y.as.obj) f k (a + b) =
        inducedMap (E := X.as.obj) (F := Y.as.obj) f k a +
          inducedMap (E := X.as.obj) (F := Y.as.obj) f k b
  have : P.IsStableUnderComposition := ⟨fun f g hf hg a b => by
    have e := fun c => ConcreteCategory.congr_hom ((stableHomotopyFunctor k).map_comp f g) c
    refine (e _).trans (((congrArg _ (hf a b)).trans (hg _ _)).trans ?_)
    exact congrArg₂ (· + ·) (e a).symm (e b).symm⟩
  have hP : P = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top P (fun B C φ a b => ?_)
      fun B C w hw a b => ?_
    · exact (inducedMap_Q φ k _).trans ((stableHomotopyMap_add φ a b).trans
        (congrArg₂ (· + ·) (inducedMap_Q φ k a).symm (inducedMap_Q φ k b).symm))
    · obtain ⟨a, rfl⟩ := (hw k).2 a
      obtain ⟨b, rfl⟩ := (hw k).2 b
      have e : ∀ c, inducedMap (Localization.Construction.wInv w hw) k
          (stableHomotopyMap w k c) = c := fun c => by
        rw [← inducedMap_Q w k c]
        exact ConcreteCategory.congr_hom ((stableHomotopyFunctor k).mapIso
          (Localization.Construction.wIso w hw)).hom_inv_id c
      exact (congrArg (inducedMap (Localization.Construction.wInv w hw) k)
        (stableHomotopyMap_add w a b).symm).trans
        ((e _).trans (congrArg₂ (· + ·) (e a).symm (e b).symm))
  exact (hP.symm ▸ trivial : P u) a b

end Spectrum

/-- The map induced by a composite of classes is the composite of the induced maps. -/
theorem inducedMap_comp {A B C : Spectrum} (u : HomotopyClasses A B) (v : HomotopyClasses B C)
    (k : ℤ) (c : A.StableHomotopyGroup k) :
    Spectrum.inducedMap (u ≫ v) k c = Spectrum.inducedMap v k (Spectrum.inducedMap u k c) :=
  ConcreteCategory.congr_hom ((Spectrum.stableHomotopyFunctor k).map_comp u v) c

/-- The map induced by a morphism, as a homomorphism. -/
abbrev inducedHom {A B : Spectrum} (u : HomotopyClasses A B) (k : ℤ) :
    A.StableHomotopyGroup k →+ B.StableHomotopyGroup k :=
  AddMonoidHom.mk' _ (Spectrum.inducedMap_add u)

end StableHomotopy

end Canon

end
