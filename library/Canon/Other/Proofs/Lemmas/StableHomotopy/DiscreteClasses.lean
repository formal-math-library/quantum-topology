import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelExactness
import Canon.Other.Proofs.StableHomotopy.DiscreteTheory

/-!
# Exactness of the equivariant fibre sequence on classes

A class lifts to the equivariant homotopy fibre of `i` exactly when its composite with `i` is
trivial, so the deformation classes of discrete theories are the kernel of `i`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open CategoryTheory Spectrum

/-- A class lifts to the equivariant homotopy fibre exactly when its composite with `i` is
trivial. -/
theorem exists_borelFibre_lift_iff {G : Type} [Group G] [Finite G] {W X Y : BorelSpectrum G}
    (i : X ⟶ Y) (u : BorelHomotopyClasses W X) :
    (∃ v : BorelHomotopyClasses W (borelFibre i),
        v ≫ (borelEquivalences G).Q.map (borelFibreProjection i) = u) ↔
      u ≫ (borelEquivalences G).Q.map i = (borelEquivalences G).Q.map
        (StableSymmetryType.Splitting.trivialBorelMap W Y) := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [Category.assoc, ← Functor.map_comp, Q_borelFibreProjection_comp, comp_Q_trivialBorelMap]
  intro h
  obtain ⟨W', s, f, hs, hf⟩ := exists_roof u
  have : IsIso ((borelEquivalences G).Q.map s) := MorphismProperty.Q_inverts _ _ hs
  have hn : (borelEquivalences G).Q.map (f ≫ i) = (borelEquivalences G).Q.map
      (StableSymmetryType.Splitting.trivialBorelMap W' Y) := by
    rw [Functor.map_comp, ← hf, Category.assoc, h, ← Functor.map_comp]
    exact congrArg (borelEquivalences G).Q.map (Action.Hom.ext (Spectrum.Hom.ext rfl))
  obtain ⟨W'', t, ht, H, h₀, h₁⟩ := exists_homotopic_of_Q_map_eq hn
  have : IsIso ((borelEquivalences G).Q.map t) := MorphismProperty.Q_inverts _ _ ht
  have e₀ := fun k x => DFunLike.congr_fun (congrFun (congrArg Spectrum.Hom.app h₀) k) x
  have e₁ := fun k x => DFunLike.congr_fun (congrFun (congrArg Spectrum.Hom.app h₁) k) x
  let v : W'' ⟶ borelFibre i :=
    { hom :=
        { app := fun k => ⟨fun x => (⟨((t ≫ f).hom.app k x,
              (pathOf (H.hom.app k x)).comp ⟨σ, unitInterval.continuous_symm⟩),
              (congrArg (pathOf (H.hom.app k x)) unitInterval.symm_zero).trans (e₁ k x),
              (congrArg (pathOf (H.hom.app k x)) unitInterval.symm_one).trans (e₀ k x)⟩ :
              FibreSpace i.hom k),
            ((map_continuous _).prodMk ((ContinuousMap.continuous_precomp _).comp
              (map_continuous _))).subtype_mk _⟩
          map_base := fun k => Subtype.ext (Prod.ext ((t ≫ f).hom.map_base k)
            (ContinuousMap.ext fun a => congrArg (fun p => pathOf p (σ a)) (H.hom.map_base k)))
          comm := fun k a x => Subtype.ext (Prod.ext ((t ≫ f).hom.comm k a x)
            (ContinuousMap.ext fun b => congrArg (fun p => pathOf p (σ b)) (H.hom.comm k a x))) }
      comm := fun g => Spectrum.Hom.ext (funext fun k => ContinuousMap.ext fun x =>
        Subtype.ext (Prod.ext (borel_comm_app (t ≫ f) g k x)
          (ContinuousMap.ext fun b =>
            congrArg (fun p => pathOf p (σ b)) (borel_comm_app H g k x)))) }
  refine ⟨inv ((borelEquivalences G).Q.map s) ≫ inv ((borelEquivalences G).Q.map t) ≫
    (borelEquivalences G).Q.map v, ?_⟩
  rw [Category.assoc, Category.assoc, ← Functor.map_comp,
    show v ≫ borelFibreProjection i = t ≫ f from Action.Hom.ext (Spectrum.Hom.ext rfl),
    Functor.map_comp, IsIso.inv_hom_id_assoc, ← hf, IsIso.inv_hom_id_assoc]

end StableHomotopy

end Canon

end
