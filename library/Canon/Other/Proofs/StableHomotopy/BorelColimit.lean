import Canon.Other.Proofs.StableHomotopy.SequentialColimit
import Canon.Other.Proofs.StableHomotopy.BorelSpectrum

/-!
# Maps out of colimits of sequences and colimits of Borel spectra

The colimit of a sequence of spectra has its universal property and is functorial. A sequence of
equivariant maps of spectra with actions gives a colimit with an action.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open scoped unitInterval

namespace Spectrum

variable (E : ℕ ⥤ Spectrum)

/-- The map out of a colimit of a sequence given by compatible maps of the stages. -/
def colimitDesc (E : ℕ ⥤ Spectrum) (F : Spectrum) (φ : ∀ i, E.obj i ⟶ F)
    (hφ : ∀ i j (h : i ≤ j), E.map (homOfLE h) ≫ φ j = φ i) : sequentialColimit E ⟶ F where
  app q := ⟨Quotient.lift (fun a : Σ i, (E.obj i).space q => (φ a.1).app q a.2)
      (fun a b ⟨k, ha, hb, h⟩ =>
        (congrArg (fun ψ => Spectrum.Hom.app ψ q a.2) (hφ _ k ha)).symm.trans
          ((congrArg ((φ k).app q) h).trans
            (congrArg (fun ψ => Spectrum.Hom.app ψ q b.2) (hφ _ k hb)))),
    Continuous.quotient_lift (continuous_sigma fun i => map_continuous ((φ i).app q)) _⟩
  map_base q := (φ 0).map_base q
  comm q t x := by
    induction x using Quotient.inductionOn with
    | _ a => exact (φ a.1).comm q t a.2

variable {E}

/-- The stage-wise image of a point under a map of sequences. -/
def mapStage {F : ℕ ⥤ Spectrum} (α : E ⟶ F) (q : ℕ) (a : Σ i, (E.obj i).space q) :
    Σ i, (F.obj i).space q :=
  ⟨a.1, (α.app a.1).app q a.2⟩

/-- The map of colimits induced by a map of sequences. -/
def colimitMap {F : ℕ ⥤ Spectrum} (α : E ⟶ F) : sequentialColimit E ⟶ sequentialColimit F where
  app q := ⟨Quotient.map (mapStage α q) fun a b ⟨k, ha, hb, h⟩ => ⟨k, ha, hb, by
      have n : ∀ {i} (hi : i ≤ k) (x : (E.obj i).space q),
          transition F hi q ((α.app i).app q x) = (α.app k).app q (transition E hi q x) :=
        fun hi x => (DFunLike.congr_fun
          (congrArg (fun φ => Spectrum.Hom.app φ q) (α.naturality (homOfLE hi))) x).symm
      exact (n ha a.2).trans ((congrArg ((α.app k).app q) h).trans (n hb b.2).symm)⟩,
    Continuous.quotient_map' (show Continuous (mapStage α q) from continuous_sigma fun i =>
      Continuous.comp (g := Sigma.mk (β := fun j => (F.obj j).space q) i) continuous_sigmaMk
        (map_continuous ((α.app i).app q))) _⟩
  map_base q := congrArg (fun z => (⟦⟨0, z⟩⟧ : ColimitSpace F q)) ((α.app 0).map_base q)
  comm q t x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      exact congrArg (fun z => (⟦⟨a.1, z⟩⟧ : ColimitSpace F (q + 1))) ((α.app a.1).comm q t a.2)

/-- The colimit of sequences, as a functor. -/
def sequentialColimitFunctor : (ℕ ⥤ Spectrum) ⥤ Spectrum where
  obj := sequentialColimit
  map := colimitMap
  map_id E := Hom.ext (funext fun q => ContinuousMap.ext fun x => by
    induction x using Quotient.inductionOn with
    | _ a => rfl)
  map_comp α β := Hom.ext (funext fun q => ContinuousMap.ext fun x => by
    induction x using Quotient.inductionOn with
    | _ a => rfl)

end Spectrum

/-- The colimit of a sequence of Borel spectra and equivariant maps: the colimit of the underlying
spectra with the action of each group element in every stage. -/
def borelColimit {G : Type} [Group G] [Finite G] (E : ℕ ⥤ BorelSpectrum G) : BorelSpectrum G :=
  Spectrum.sequentialColimitFunctor.mapAction G |>.obj
    { V := E ⋙ Action.forget Spectrum G
      ρ :=
        { toFun := fun g => { app := fun i => (E.obj i).ρ g
                              naturality := fun _ _ f => ((E.map f).comm g).symm }
          map_one' := NatTrans.ext (funext fun i => (E.obj i).ρ.map_one)
          map_mul' := fun g h => NatTrans.ext (funext fun i => (E.obj i).ρ.map_mul g h) } }

end StableHomotopy

end Canon

end
