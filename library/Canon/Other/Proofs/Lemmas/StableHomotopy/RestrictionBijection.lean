import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelExactness
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreProjectionCone
import Canon.Other.Proofs.Lemmas.StableHomotopy.Orthogonality

/-!
# When restriction is a bijection onto the classes killed on a source

Let `φ : A ⟶ B` be a map of Borel spectra and `l` a map to its fibre. When the cones of `φ` and of
`l` have one class of maps to `T`, composition with `φ` is a bijection from the classes `B ⟶ T`
onto the classes `A ⟶ T` that are trivial on the source of `l`. It is one to one as a difference
killed by `φ` factors through its cone, and onto as a class killed on the fibre factors through
the cone of the fibre, which is the target.

## Main statements

* `Canon.StableHomotopy.exists_comp_eq_of_borelFibreProjection`
* `Canon.StableHomotopy.bijOn_comp_of_subsingleton`
* `Canon.StableHomotopy.bijOn_comp_of_conditions`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open StableSymmetryType.Splitting (trivialBorelMap)

variable {G : Type} [Group G] [Finite G] {A B S X Y T : BorelSpectrum G}

/-- The functor to the Borel homotopy category. -/
private abbrev Q : BorelSpectrum G ⥤ BorelHomotopyCategory G :=
  (borelEquivalences G).Q

/-- The map from the cone of the projection of the fibre to the target, equivariant by
naturality. -/
private def borelCofibreComparison (φ : A ⟶ B) : borelCofibre (borelFibreProjection φ) ⟶ B :=
  borelCofibreDesc (borelFibreProjection φ) φ
    { hom := fibreNullPath φ.hom
      comm := fun _ => Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl) }
    (fibreNullPath_zero φ.hom) (fibreNullPath_one φ.hom)

/-- A class of the source that is trivial on the fibre extends along the map. -/
theorem exists_comp_eq_of_borelFibreProjection (φ : A ⟶ B) (F : BorelHomotopyClasses A T)
    (h : (borelEquivalences G).Q.map (borelFibreProjection φ) ≫ F =
      (borelEquivalences G).Q.map (trivialBorelMap (borelFibre φ) T)) :
    ∃ u : BorelHomotopyClasses B T, (borelEquivalences G).Q.map φ ≫ u = F := by
  obtain ⟨v, hv⟩ := exists_factor_borelCofibreInclusion _ F h
  have : IsIso (Q.map (borelCofibreComparison φ)) :=
    MorphismProperty.Q_inverts _ _ (cofibreFibreDesc_mem φ.hom)
  refine ⟨inv (Q.map (borelCofibreComparison φ)) ≫ v, ?_⟩
  show Q.map φ ≫ _ = F
  conv_lhs => arg 1; rw [show φ = borelCofibreInclusion _ ≫ borelCofibreComparison φ from
    (borelCofibreInclusion_desc _ _ _ _ _).symm, Functor.map_comp]
  rw [Category.assoc, IsIso.hom_inv_id_assoc, hv]

/-- Composition with `φ` is a bijection onto the classes killed on the source of a map to the
fibre, when the cones of both maps have one class of maps to the target. -/
theorem bijOn_comp_of_subsingleton (φ : A ⟶ B) (l : S ⟶ borelFibre φ)
    (hφ : Subsingleton (BorelHomotopyClasses (borelCofibre φ) T))
    (hl : Subsingleton (BorelHomotopyClasses (borelCofibre l) T)) :
    Set.BijOn (fun u : BorelHomotopyClasses B T => (borelEquivalences G).Q.map φ ≫ u) Set.univ
      {F | (borelEquivalences G).Q.map (l ≫ borelFibreProjection φ) ≫ F =
        (borelEquivalences G).Q.map (trivialBorelMap S T)} := by
  refine ⟨fun u _ => ?_, fun u _ v _ (h : Q.map φ ≫ u = Q.map φ ≫ v) => ?_, fun F hF => ?_⟩
  · show Q.map (l ≫ borelFibreProjection φ) ≫ Q.map φ ≫ u = _
    rw [Functor.map_comp, Category.assoc, ← Category.assoc (Q.map (borelFibreProjection φ)),
      ← Functor.map_comp, Q_borelFibreProjection_comp, Q_trivialBorelMap_comp,
      comp_Q_trivialBorelMap]
  · exact injective_comp_of_subsingleton φ hφ h
  · have hp : Q.map (borelFibreProjection φ) ≫ F = Q.map (trivialBorelMap (borelFibre φ) T) := by
      obtain ⟨v, hv⟩ := exists_factor_borelCofibreInclusion l
        (Q.map (borelFibreProjection φ) ≫ F) (by
          rw [← Category.assoc, ← Functor.map_comp]
          exact hF)
      rw [← hv, hl.elim v (Q.map (trivialBorelMap _ _)), comp_Q_trivialBorelMap]
    obtain ⟨u, hu⟩ := exists_comp_eq_of_borelFibreProjection φ F hp
    exact ⟨u, Set.mem_univ _, hu⟩

/-- Composition with `φ` is a bijection onto the classes killed on the source of a map to the
fibre, when the cones of both maps have no stable homotopy below the degree `m` and the target
none above it, and there every equivariant homomorphism from either cone to the target is zero. -/
theorem bijOn_comp_of_conditions (φ : A ⟶ B) (l : S ⟶ borelFibre φ) {m : ℕ}
    (hT : ∀ k > (m : ℤ), Subsingleton (T.V.StableHomotopyGroup k))
    (hφ : ∀ k < (m : ℤ), Subsingleton ((borelCofibre φ).V.StableHomotopyGroup k))
    (hφ₀ : ∀ f : (borelCofibre φ).V.StableHomotopyGroup m →+ T.V.StableHomotopyGroup m,
      (∀ g c, f (stableHomotopyMap (show (borelCofibre φ).V ⟶ _ from (borelCofibre φ).ρ g) m c) =
        stableHomotopyMap (show T.V ⟶ T.V from T.ρ g) m (f c)) → f = 0)
    (hl : ∀ k < (m : ℤ), Subsingleton ((borelCofibre l).V.StableHomotopyGroup k))
    (hl₀ : ∀ f : (borelCofibre l).V.StableHomotopyGroup m →+ T.V.StableHomotopyGroup m,
      (∀ g c, f (stableHomotopyMap (show (borelCofibre l).V ⟶ _ from (borelCofibre l).ρ g) m c) =
        stableHomotopyMap (show T.V ⟶ T.V from T.ρ g) m (f c)) → f = 0) :
    Set.BijOn (fun u : BorelHomotopyClasses B T => (borelEquivalences G).Q.map φ ≫ u) Set.univ
      {F | (borelEquivalences G).Q.map (l ≫ borelFibreProjection φ) ≫ F =
        (borelEquivalences G).Q.map (trivialBorelMap S T)} :=
  bijOn_comp_of_subsingleton φ l (subsingleton_borelClasses_of_hom hφ hT hφ₀)
    (subsingleton_borelClasses_of_hom hl hT hl₀)

end StableHomotopy

end Canon

end
