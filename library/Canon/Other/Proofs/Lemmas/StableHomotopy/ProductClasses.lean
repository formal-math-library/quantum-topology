import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.ProductSpectrum

/-!
# Classes of maps to products of spectra

A stable homotopy class of a product is the sum of the classes from the factors. The product with
a fixed spectrum keeps stable equivalences, and the class of a map to a product with the identity
as first component is determined by the class of the second component.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F G : Spectrum} {k : ℤ}

/-- Classes of a product with equal projections are equal. -/
theorem ext_projections {c d : (E.prod F).StableHomotopyGroup k}
    (h₁ : stableHomotopyMap (prodFst E F) k c = stableHomotopyMap (prodFst E F) k d)
    (h₂ : stableHomotopyMap (prodSnd E F) k c = stableHomotopyMap (prodSnd E F) k d) : c = d :=
  (bijective_prod E F k).1 (Prod.ext h₁ h₂)

/-- A class of a product is the sum of the two classes coming from the factors. -/
theorem inclusion_add_inclusion (c : (E.prod F).StableHomotopyGroup k) :
    stableHomotopyMap (prodLift (𝟙 E) (trivialMap E F)) k (stableHomotopyMap (prodFst E F) k c) +
      stableHomotopyMap (prodLift (trivialMap F E) (𝟙 F)) k
        (stableHomotopyMap (prodSnd E F) k c) = c := by
  have e : ∀ {A B C : Spectrum} (p : B ⟶ C) (q : A ⟶ B) (x : A.StableHomotopyGroup k),
      stableHomotopyMap p k (stableHomotopyMap q k x) = stableHomotopyMap (q ≫ p) k x :=
    fun p q x => (congrFun (stableHomotopyMap_comp q p k) x).symm
  refine ext_projections ?_ ?_
  · refine (stableHomotopyMap_add _ _ _).trans ?_
    rw [e (prodFst E F) (prodLift (𝟙 E) _), e (prodFst E F) (prodLift (trivialMap F E) _),
      prodLift_fst, prodLift_fst, stableHomotopyMap_id, stableHomotopyMap_trivialMap]
    exact add_zero _
  · refine (stableHomotopyMap_add _ _ _).trans ?_
    rw [e (prodSnd E F) (prodLift (𝟙 E) _), e (prodSnd E F) (prodLift (trivialMap F E) _),
      prodLift_snd, prodLift_snd, stableHomotopyMap_id, stableHomotopyMap_trivialMap]
    exact zero_add _

/-- The product with a fixed spectrum, as a functor. -/
def prodFunctor (B : Spectrum) : Spectrum ⥤ Spectrum where
  obj E := B.prod E
  map φ := prodLift (prodFst _ _) (prodSnd _ _ ≫ φ)

/-- The product with a fixed spectrum keeps stable equivalences. -/
theorem prodFunctor_map_mem (B : Spectrum) {φ : E ⟶ F} (h : stableEquivalences φ) :
    stableEquivalences ((prodFunctor B).map φ) := fun k => by
  show Function.Bijective (stableHomotopyMap (prodLift (prodFst B E) (prodSnd B E ≫ φ)) k)
  have e : ∀ {A C D : Spectrum} (p : C ⟶ D) (q : A ⟶ C) (x : A.StableHomotopyGroup k),
      stableHomotopyMap p k (stableHomotopyMap q k x) = stableHomotopyMap (q ≫ p) k x :=
    fun p q x => (congrFun (stableHomotopyMap_comp q p k) x).symm
  have h₁ : ∀ x, stableHomotopyMap (prodFst B F) k
      (stableHomotopyMap (prodLift (prodFst B E) (prodSnd B E ≫ φ)) k x) =
      stableHomotopyMap (prodFst B E) k x := fun x => (e _ _ x).trans rfl
  have h₂ : ∀ x, stableHomotopyMap (prodSnd B F) k
      (stableHomotopyMap (prodLift (prodFst B E) (prodSnd B E ≫ φ)) k x) =
      stableHomotopyMap φ k (stableHomotopyMap (prodSnd B E) k x) := fun x => by
    rw [e, e]; rfl
  refine ⟨fun x y hxy => ext_projections ?_ ((h k).1 ?_), fun z => ?_⟩
  · rw [← h₁ x, ← h₁ y, hxy]
  · rw [← h₂ x, ← h₂ y, hxy]
  · obtain ⟨b, hb⟩ := (h k).2 (stableHomotopyMap (prodSnd B F) k z)
    refine ⟨stableHomotopyMap (prodLift (𝟙 B) (trivialMap B E)) k
        (stableHomotopyMap (prodFst B F) k z) +
      stableHomotopyMap (prodLift (trivialMap E B) (𝟙 E)) k b, ext_projections ?_ ?_⟩
    · rw [h₁, stableHomotopyMap_add, e (prodFst B E) (prodLift (𝟙 B) _),
        e (prodFst B E) (prodLift (trivialMap E B) _), prodLift_fst, prodLift_fst,
        stableHomotopyMap_id, stableHomotopyMap_trivialMap]
      exact add_zero _
    · rw [h₂, stableHomotopyMap_add, e (prodSnd B E) (prodLift (𝟙 B) _),
        e (prodSnd B E) (prodLift (trivialMap E B) _), prodLift_snd, prodLift_snd,
        stableHomotopyMap_id, stableHomotopyMap_trivialMap, id_eq]
      exact (congrArg (stableHomotopyMap φ k) (zero_add b)).trans hb

/-- Maps to a product with the identity as first component are one class when their second
components are. -/
theorem Q_prodLift_id_eq {B : Spectrum} {f g : B ⟶ F}
    (h : stableEquivalences.Q.map f = stableEquivalences.Q.map g) :
    stableEquivalences.Q.map (prodLift (𝟙 B) f) = stableEquivalences.Q.map (prodLift (𝟙 B) g) := by
  let D : ∀ u : B ⟶ F, B.prod B ⟶ B.prod F := fun u => prodLift (prodFst B B) (prodSnd B B ≫ u)
  let P : stableEquivalences.Localization ⥤ stableEquivalences.Localization :=
    Localization.Construction.lift (prodFunctor B ⋙ stableEquivalences.Q)
      fun _ _ _ hφ => MorphismProperty.Q_inverts _ _ (prodFunctor_map_mem B hφ)
  have hP : ∀ u : B ⟶ F, P.map (stableEquivalences.Q.map u) = stableEquivalences.Q.map (D u) :=
    fun u => Category.id_comp _
  have hd : ∀ u : B ⟶ F, stableEquivalences.Q.map (prodLift (𝟙 B) u) =
      stableEquivalences.Q.map (prodLift (𝟙 B) (𝟙 B)) ≫ stableEquivalences.Q.map (D u) :=
    fun u => ((congrArg stableEquivalences.Q.map (show prodLift (𝟙 B) u =
      prodLift (𝟙 B) (𝟙 B) ≫ D u from rfl))).trans (Functor.map_comp _ _ _)
  rw [hd f, hd g, ← hP f, ← hP g, h]

end Spectrum

end StableHomotopy

end Canon

end
