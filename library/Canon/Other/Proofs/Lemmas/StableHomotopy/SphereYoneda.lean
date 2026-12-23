import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereRepresents
import Canon.Other.Proofs.StableHomotopy.AndersonDual

/-!
# Morphisms out of the sphere spectrum

Evaluation at the class of the identity is a bijection from the homotopy classes of maps from the
`k`-fold suspension of the sphere spectrum to a spectrum onto its stable homotopy in degree `k`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum Topology.Homotopy

/-- The map induced by the class of a map of spectra is the map induced by that map. -/
theorem inducedMap_Q {E F : Spectrum} (φ : E ⟶ F) (k : ℤ) (a : E.StableHomotopyGroup k) :
    inducedMap (stableEquivalences.Q.map φ) k a = stableHomotopyMap φ k a :=
  ConcreteCategory.congr_hom (Category.id_comp (↾(stableHomotopyMap φ k))) a

/-- A class of maps induces on degree `k` what composition with it does. -/
theorem sphereMorphism_inducedMap (k : ℕ) {E F : Spectrum} (u : HomotopyClasses E F)
    (c : E.StableHomotopyGroup k) :
    sphereMorphism k F (inducedMap u k c) = sphereMorphism k E c ≫ u := by
  let P : MorphismProperty stableEquivalences.Localization := fun X Y f =>
    ∀ c : X.as.obj.StableHomotopyGroup k,
      sphereMorphism k Y.as.obj (inducedMap (E := X.as.obj) (F := Y.as.obj) f k c) =
        sphereMorphism k X.as.obj c ≫ f
  have : P.IsStableUnderComposition := ⟨fun f g hf hg a => by
    have e := ConcreteCategory.congr_hom ((stableHomotopyFunctor k).map_comp f g) a
    exact ((congrArg (sphereMorphism k _) e).trans (hg _)).trans
      ((congrArg (· ≫ g) (hf a)).trans (Category.assoc _ _ _))⟩
  have hP : P = ⊤ := by
    refine Localization.Construction.morphismProperty_eq_top P (fun A B φ a => ?_)
      fun A B w hw a => ?_
    · exact (congrArg (sphereMorphism k _) (inducedMap_Q φ k a)).trans
        (sphereMorphism_natural k φ a)
    · obtain ⟨b, rfl⟩ := (hw k).2 a
      have e : inducedMap (Localization.Construction.wInv w hw) k (stableHomotopyMap w k b) =
          b := by
        rw [← inducedMap_Q w k b]
        exact ConcreteCategory.congr_hom
          ((stableHomotopyFunctor k).mapIso (Localization.Construction.wIso w hw)).hom_inv_id b
      refine (congrArg (sphereMorphism k A) e).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (sphereMorphism_natural k w b)).symm
      exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
        (Localization.Construction.wIso w hw).hom_inv_id.symm).trans (Category.assoc _ _ _).symm)
  exact (hP.symm ▸ trivial : P u) c

/-- The value at the class of the identity of the morphism given by a class is that class. -/
theorem inducedMap_sphereMorphism (k : ℕ) (E : Spectrum) (c : E.StableHomotopyGroup k) :
    inducedMap (sphereMorphism k E c) k (.mk (shiftRepresentative k 0)) = c := by
  obtain ⟨n, m, h, f⟩ := c
  obtain rfl : m = k + n := by omega
  let π := stableHomotopyFunctor k
  let c₀ : (tailSphere k n).StableHomotopyGroup k := .mk (tailRepresentative k n)
  have h₁ : stableHomotopyMap (tailInclusion k n) k c₀ = .mk (shiftRepresentative k 0) :=
    Eq.trans rfl (mk_shiftRepresentative k n)
  have h₂ : inducedMap (inv (stableEquivalences.Q.map (tailInclusion k n))) k
      (.mk (shiftRepresentative k 0)) = c₀ := by
    rw [← h₁, ← inducedMap_Q]
    exact ConcreteCategory.congr_hom
      (π.mapIso (asIso (stableEquivalences.Q.map (tailInclusion k n)))).hom_inv_id c₀
  refine (ConcreteCategory.congr_hom (π.map_comp
    (inv (stableEquivalences.Q.map (tailInclusion k n)))
    (stableEquivalences.Q.map (realisation f))) _).trans ?_
  refine (congrArg (inducedMap (stableEquivalences.Q.map (realisation f)) k) h₂).trans
    ((inducedMap_Q _ _ _).trans (congrArg StableHomotopyGroup.mk ?_))
  exact congrArg (fun z => (⟨n, k + n, h, z⟩ : E.Representative k))
    (GenLoop.ext _ _ fun p => DFunLike.congr_fun (stageLoop_self f) p)

/-- The suspended sphere spectrum represents stable homotopy: `[Σᵏ S, E]` is `πₖ E`. -/
theorem bijective_inducedMap_shiftRepresentative (k : ℕ) (E : Spectrum) :
    Function.Bijective fun u : HomotopyClasses (sphereSpectrum.shift k) E =>
      inducedMap u k (.mk (shiftRepresentative k 0)) := by
  refine ⟨fun u v huv => ?_,
    fun c => ⟨sphereMorphism k E c, inducedMap_sphereMorphism k E c⟩⟩
  have key : ∀ w : HomotopyClasses (sphereSpectrum.shift k) E,
      sphereMorphism k E (inducedMap w k (.mk (shiftRepresentative k 0))) = w := fun w =>
    (sphereMorphism_inducedMap k w _).trans
      ((congrArg (· ≫ w) (sphereMorphism_shiftRepresentative k)).trans (Category.id_comp w))
  exact (key u).symm.trans ((congrArg _ huv).trans (key v))

/-- The sphere spectrum represents stable homotopy in degree zero: `[S, E]` is `π₀ E`. -/
def sphereClassesEquiv (E : Spectrum) :
    HomotopyClasses sphereSpectrum E ≃ E.StableHomotopyGroup 0 :=
  (Iso.homCongr (stableEquivalences.Q.mapIso (shiftZeroIso sphereSpectrum)).symm
      (Iso.refl _)).trans
    (Equiv.ofBijective _ (bijective_inducedMap_shiftRepresentative 0 E))

end StableHomotopy

end Canon

end
