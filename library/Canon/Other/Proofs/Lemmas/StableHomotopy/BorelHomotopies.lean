import Canon.Other.Proofs.Lemmas.StableHomotopy.HomotopicMaps
import Canon.Other.Proofs.Lemmas.StableHomotopy.PointSpectrum
import Canon.Other.Proofs.StableHomotopy.SpherePartition

/-!
# Equivariant homotopies in the Borel homotopy category

An equivariant homotopy identifies its two ends in the Borel homotopy category, and there the
class of the constant map absorbs every class composed with it.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open scoped unitInterval

namespace Spectrum

/-- A map of spectra applied to the paths in the levels. -/
def pathsMap {E F : Spectrum} (φ : E ⟶ F) : E.paths ⟶ F.paths where
  app n := ⟨fun p => ((φ.app n).comp p : C(I, F.space n)),
    ContinuousMap.continuous_postcomp (φ.app n)⟩
  map_base n := ContinuousMap.ext fun _ => φ.map_base n
  comm n t (p : C(I, E.space n)) := ContinuousMap.ext fun s => φ.comm n t (p s)

end Spectrum

/-- The paths in the levels of a Borel spectrum, with the action on the values. -/
def borelPaths {G : Type} [Group G] [Finite G] (X : BorelSpectrum G) : BorelSpectrum G where
  V := X.V.paths
  ρ :=
    { toFun := fun g => Spectrum.pathsMap (X.ρ g)
      map_one' := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext
        fun (p : C(I, X.V.space n)) => ContinuousMap.ext fun s => DFunLike.congr_fun
          (congrArg (fun φ : X.V ⟶ X.V => φ.app n) (map_one X.ρ)) (p s))
      map_mul' := fun g h => Spectrum.Hom.ext (funext fun n => ContinuousMap.ext
        fun (p : C(I, X.V.space n)) => ContinuousMap.ext fun s => DFunLike.congr_fun
          (congrArg (fun φ : X.V ⟶ X.V => φ.app n) (map_mul X.ρ g h)) (p s)) }

/-- An equivariant map commutes with the action at every point. -/
theorem borel_comm_app {G : Type} [Group G] [Finite G] {X Y : BorelSpectrum G} (φ : X ⟶ Y) (g : G)
    (n : ℕ) (x : X.V.space n) :
    φ.hom.app n ((show X.V ⟶ X.V from X.ρ g).app n x) =
      (show Y.V ⟶ Y.V from Y.ρ g).app n (φ.hom.app n x) :=
  DFunLike.congr_fun (congrFun (congrArg Spectrum.Hom.app (φ.comm g)) n) x

/-- The two ends of an equivariant homotopy are one morphism of the Borel homotopy category. -/
theorem borel_Q_map_eq_of_homotopy {G : Type} [Group G] [Finite G] {X Y : BorelSpectrum G}
    {φ ψ : X ⟶ Y} (H : X ⟶ borelPaths Y) (h₀ : H.hom ≫ Y.V.pathsEval 0 = φ.hom)
    (h₁ : H.hom ≫ Y.V.pathsEval 1 = ψ.hom) :
    (borelEquivalences G).Q.map φ = (borelEquivalences G).Q.map ψ := by
  let c : Y ⟶ borelPaths Y :=
    { hom := Y.V.constPaths
      comm := fun g => Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl) }
  let e : I → (borelPaths Y ⟶ Y) := fun s =>
    { hom := Y.V.pathsEval s
      comm := fun g => Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl) }
  have : IsIso ((borelEquivalences G).Q.map c) :=
    MorphismProperty.Q_inverts _ _ (Spectrum.constPaths_mem Y.V)
  have he : (borelEquivalences G).Q.map (e 0) = (borelEquivalences G).Q.map (e 1) :=
    (cancel_epi ((borelEquivalences G).Q.map c)).1 (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)
  rw [show φ = H ≫ e 0 from Action.Hom.ext h₀.symm, show ψ = H ≫ e 1 from Action.Hom.ext h₁.symm,
    Functor.map_comp, Functor.map_comp, he]

/-- In the Borel homotopy category the class of the constant map absorbs every class composed
with it. -/
theorem Q_trivialBorelMap_comp {G : Type} [Group G] [Finite G] {X Y Z : BorelSpectrum G}
    (u : BorelHomotopyClasses Y Z) :
    (borelEquivalences G).Q.map (StableSymmetryType.Splitting.trivialBorelMap X Y) ≫ u =
      (borelEquivalences G).Q.map (StableSymmetryType.Splitting.trivialBorelMap X Z) := by
  let τ : (CategoryTheory.Functor.const (borelEquivalences G).Localization).obj
      ((borelEquivalences G).Q.obj X) ⟶ 𝟭 _ :=
    Localization.Construction.natTransExtension
      { app := fun W => (borelEquivalences G).Q.map
          (StableSymmetryType.Splitting.trivialBorelMap X W)
        naturality := fun V W φ => by
          change 𝟙 _ ≫ _ = (borelEquivalences G).Q.map _ ≫ (borelEquivalences G).Q.map φ
          rw [Category.id_comp, ← Functor.map_comp]
          refine congrArg (borelEquivalences G).Q.map
            (Action.Hom.ext (Spectrum.Hom.ext (funext fun k => ContinuousMap.ext fun _ => ?_)))
          exact (φ.hom.map_base k).symm }
  have e : ∀ W, τ.app ((borelEquivalences G).Q.obj W) = (borelEquivalences G).Q.map
      (StableSymmetryType.Splitting.trivialBorelMap X W) := fun W =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) W
  have h := τ.naturality u
  erw [e, e, Category.id_comp] at h
  exact h.symm

end StableHomotopy

end Canon

end
