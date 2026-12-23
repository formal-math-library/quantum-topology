/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Topology/Homotopy/Basic.lean
  Copyright (c) 2021 Shing Tak Lam. Authors: Shing Tak Lam
-/
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelHomotopies
import Canon.Other.Proofs.Lemmas.StableHomotopy.Cofibre
import Mathlib.CategoryTheory.Quotient

/-!
# Homotopy of maps of spectra

Homotopy of maps, by homotopies that are maps into the paths of the target, is a congruence on
spectra; so is equivariant homotopy on Borel spectra.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open scoped unitInterval

namespace Spectrum

variable {E F : Spectrum}

/-- Two maps of spectra are joined by a homotopy that commutes with the structure maps. -/
def AreHomotopicMaps (φ ψ : E ⟶ F) : Prop :=
  ∃ H : E ⟶ F.paths, H ≫ F.pathsEval 0 = φ ∧ H ≫ F.pathsEval 1 = ψ

/-- A homotopy run backwards. -/
def pathsSymm (F : Spectrum) : F.paths ⟶ F.paths where
  app n := ⟨fun p => ((pathOf p).comp
      ⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, F.space n)),
    ContinuousMap.continuous_precomp _⟩
  map_base _ := rfl
  comm _ _ _ := rfl

theorem pathsSymm_comp_pathsEval (F : Spectrum) (s : I) :
    F.pathsSymm ≫ F.pathsEval s = F.pathsEval (unitInterval.symm s) :=
  rfl

/-- The first homotopy run on `[0, 1/2]` and the second on `[1/2, 1]`. -/
def pathsTrans (H H' : E ⟶ F.paths) (h : H ≫ F.pathsEval 1 = H' ≫ F.pathsEval 0) :
    E ⟶ F.paths where
  app n :=
    ContinuousMap.curry ⟨fun q : E.space n × I =>
      if (q.2 : ℝ) ≤ 1 / 2 then
        pathOf (H.app n q.1) (Set.projIcc 0 1 zero_le_one (2 * q.2))
      else pathOf (H'.app n q.1) (Set.projIcc 0 1 zero_le_one (2 * q.2 - 1)),
      by
        have ht : Continuous fun q : E.space n × I => (q.2 : ℝ) :=
          continuous_subtype_val.comp continuous_snd
        refine Continuous.if_le ?_ ?_ ht continuous_const fun q hq => ?_
        · exact Continuous.eval (F := C(I, F.space n)) ((H.app n).continuous.comp continuous_fst)
            (continuous_projIcc.comp (continuous_const.mul ht))
        · exact Continuous.eval (F := C(I, F.space n)) ((H'.app n).continuous.comp continuous_fst)
            (continuous_projIcc.comp ((continuous_const.mul ht).sub continuous_const))
        · rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, Set.projIcc_left,
            Set.projIcc_right]
          exact DFunLike.congr_fun (congrArg (fun a : E ⟶ F => a.app n) h) q.1⟩
  map_base n := ContinuousMap.ext fun s => by
    change (if (s : ℝ) ≤ 1 / 2 then pathOf (H.app n (E.base n)) _
      else pathOf (H'.app n (E.base n)) _) = F.base n
    split_ifs
    · exact congrArg (fun p => pathOf p _) (H.map_base n)
    · exact congrArg (fun p => pathOf p _) (H'.map_base n)
  comm n t x := ContinuousMap.ext fun s => by
    change (if (s : ℝ) ≤ 1 / 2 then pathOf (H.app (n + 1) _) _
        else pathOf (H'.app (n + 1) _) _) =
      F.structureMap n (t, if (s : ℝ) ≤ 1 / 2 then _ else _)
    split_ifs
    · exact congrArg (fun p => pathOf p _) (H.comm n t x)
    · exact congrArg (fun p => pathOf p _) (H'.comm n t x)

theorem pathsTrans_apply (H H' : E ⟶ F.paths) (h : H ≫ F.pathsEval 1 = H' ≫ F.pathsEval 0)
    (n : ℕ) (x : E.space n) (s : I) :
    pathOf ((pathsTrans H H' h).app n x) s =
      if (s : ℝ) ≤ 1 / 2 then
        pathOf (H.app n x) (Set.projIcc 0 1 zero_le_one (2 * s))
      else pathOf (H'.app n x) (Set.projIcc 0 1 zero_le_one (2 * s - 1)) :=
  rfl

theorem pathsTrans_zero (H H' : E ⟶ F.paths) (h : H ≫ F.pathsEval 1 = H' ≫ F.pathsEval 0) :
    pathsTrans H H' h ≫ F.pathsEval 0 = H ≫ F.pathsEval 0 :=
  Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    refine (pathsTrans_apply H H' h n x 0).trans ?_
    simp only [Set.Icc.coe_zero, mul_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true,
      Set.projIcc_left]
    rfl)

theorem pathsTrans_one (H H' : E ⟶ F.paths) (h : H ≫ F.pathsEval 1 = H' ≫ F.pathsEval 0) :
    pathsTrans H H' h ≫ F.pathsEval 1 = H' ≫ F.pathsEval 1 :=
  Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    refine (pathsTrans_apply H H' h n x 1).trans ?_
    simp only [Set.Icc.coe_one, mul_one, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false,
      show (2 : ℝ) - 1 = 1 by norm_num, Set.projIcc_right]
    rfl)

theorem AreHomotopicMaps.refl (φ : E ⟶ F) : AreHomotopicMaps φ φ :=
  ⟨φ ≫ F.constPaths, rfl, rfl⟩

theorem AreHomotopicMaps.symm {φ ψ : E ⟶ F} (h : AreHomotopicMaps φ ψ) :
    AreHomotopicMaps ψ φ := by
  obtain ⟨H, h₀, h₁⟩ := h
  refine ⟨H ≫ F.pathsSymm, ?_, ?_⟩ <;> rw [Category.assoc, pathsSymm_comp_pathsEval]
  · rwa [unitInterval.symm_zero]
  · rwa [unitInterval.symm_one]

theorem AreHomotopicMaps.trans {φ ψ χ : E ⟶ F} (h : AreHomotopicMaps φ ψ)
    (h' : AreHomotopicMaps ψ χ) : AreHomotopicMaps φ χ := by
  obtain ⟨H, h₀, h₁⟩ := h
  obtain ⟨H', h₀', h₁'⟩ := h'
  exact ⟨pathsTrans H H' (h₁.trans h₀'.symm), (pathsTrans_zero _ _ _).trans h₀,
    (pathsTrans_one _ _ _).trans h₁'⟩

theorem pathsMap_comp_pathsEval {G : Spectrum} (φ : F ⟶ G) (s : I) :
    pathsMap φ ≫ G.pathsEval s = F.pathsEval s ≫ φ :=
  rfl

/-- Homotopy is kept by precomposition. -/
theorem AreHomotopicMaps.comp_left {D : Spectrum} (f : D ⟶ E) {φ ψ : E ⟶ F}
    (h : AreHomotopicMaps φ ψ) : AreHomotopicMaps (f ≫ φ) (f ≫ ψ) :=
  h.elim fun H hH => ⟨f ≫ H, congrArg (f ≫ ·) hH.1, congrArg (f ≫ ·) hH.2⟩

/-- Homotopy is kept by postcomposition. -/
theorem AreHomotopicMaps.comp_right {G : Spectrum} {φ ψ : E ⟶ F} (g : F ⟶ G)
    (h : AreHomotopicMaps φ ψ) : AreHomotopicMaps (φ ≫ g) (ψ ≫ g) :=
  h.elim fun H hH => ⟨H ≫ pathsMap g, congrArg (· ≫ g) hH.1, congrArg (· ≫ g) hH.2⟩

instance : Congruence (fun ⦃E F : Spectrum⦄ => AreHomotopicMaps (E := E) (F := F)) where
  equivalence := ⟨AreHomotopicMaps.refl, AreHomotopicMaps.symm, AreHomotopicMaps.trans⟩
  comp_left := fun f _ _ h => AreHomotopicMaps.comp_left f h
  comp_right := fun g h => AreHomotopicMaps.comp_right g h

end Spectrum

variable {G : Type} [Group G] [Finite G] {X Y : BorelSpectrum G}

/-- Two equivariant maps are joined by an equivariant homotopy. -/
def AreBorelHomotopic (φ ψ : X ⟶ Y) : Prop :=
  ∃ H : X ⟶ borelPaths Y, H.hom ≫ Y.V.pathsEval 0 = φ.hom ∧ H.hom ≫ Y.V.pathsEval 1 = ψ.hom

theorem AreBorelHomotopic.refl (φ : X ⟶ Y) : AreBorelHomotopic φ φ :=
  ⟨{ hom := φ.hom ≫ Y.V.constPaths
     comm := fun g => Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
      ContinuousMap.ext fun _ =>
        DFunLike.congr_fun (congrArg (fun a : X.V ⟶ Y.V => a.app n) (φ.comm g)) x) }, rfl, rfl⟩

theorem AreBorelHomotopic.symm {φ ψ : X ⟶ Y} (h : AreBorelHomotopic φ ψ) :
    AreBorelHomotopic ψ φ := by
  obtain ⟨H, h₀, h₁⟩ := h
  refine ⟨{ hom := H.hom ≫ Y.V.pathsSymm
            comm := fun g => Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
              ContinuousMap.ext fun s => congrArg (Spectrum.pathOf · (unitInterval.symm s))
                (DFunLike.congr_fun (congrArg (fun a : X.V ⟶ Y.V.paths => a.app n)
                  (H.comm g)) x)) },
    (congrArg (fun t => H.hom ≫ Y.V.pathsEval t) unitInterval.symm_zero).trans h₁,
    (congrArg (fun t => H.hom ≫ Y.V.pathsEval t) unitInterval.symm_one).trans h₀⟩

theorem AreBorelHomotopic.trans {φ ψ χ : X ⟶ Y} (h : AreBorelHomotopic φ ψ)
    (h' : AreBorelHomotopic ψ χ) : AreBorelHomotopic φ χ := by
  obtain ⟨H, h₀, h₁⟩ := h
  obtain ⟨H', h₀', h₁'⟩ := h'
  have w : H.hom ≫ Y.V.pathsEval 1 = H'.hom ≫ Y.V.pathsEval 0 := h₁.trans h₀'.symm
  refine ⟨{ hom := Spectrum.pathsTrans H.hom H'.hom w
            comm := fun g => Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
              ContinuousMap.ext fun s => ?_) },
    (Spectrum.pathsTrans_zero H.hom H'.hom w).trans h₀,
    (Spectrum.pathsTrans_one H.hom H'.hom w).trans h₁'⟩
  refine (Spectrum.pathsTrans_apply _ _ w n ((X.ρ g).app n x) s).trans ?_
  refine Eq.trans ?_ (congrArg ((Y.ρ g).app n)
    (Spectrum.pathsTrans_apply _ _ w n x s)).symm
  split_ifs
  · exact congrArg (Spectrum.pathOf · _)
      (DFunLike.congr_fun (congrArg (fun a : X.V ⟶ Y.V.paths => a.app n) (H.comm g)) x)
  · exact congrArg (Spectrum.pathOf · _)
      (DFunLike.congr_fun (congrArg (fun a : X.V ⟶ Y.V.paths => a.app n) (H'.comm g)) x)

/-- Equivariant homotopy is kept by precomposition. -/
theorem AreBorelHomotopic.comp_left {W : BorelSpectrum G} (f : W ⟶ X) {φ ψ : X ⟶ Y}
    (h : AreBorelHomotopic φ ψ) : AreBorelHomotopic (f ≫ φ) (f ≫ ψ) :=
  h.elim fun H hH => ⟨f ≫ H, congrArg (f.hom ≫ ·) hH.1, congrArg (f.hom ≫ ·) hH.2⟩

/-- An equivariant map applied to the values of equivariant paths. -/
def borelPathsMap (g : X ⟶ Y) : borelPaths X ⟶ borelPaths Y where
  hom := Spectrum.pathsMap g.hom
  comm a := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p =>
    ContinuousMap.ext fun s => DFunLike.congr_fun
      (congrArg (fun b : X.V ⟶ Y.V => b.app n) (g.comm a)) (Spectrum.pathOf p s))

/-- Equivariant homotopy is kept by postcomposition. -/
theorem AreBorelHomotopic.comp_right {Z : BorelSpectrum G} {φ ψ : X ⟶ Y} (g : Y ⟶ Z)
    (h : AreBorelHomotopic φ ψ) : AreBorelHomotopic (φ ≫ g) (ψ ≫ g) :=
  h.elim fun H hH => ⟨H ≫ borelPathsMap g, congrArg (· ≫ g.hom) hH.1, congrArg (· ≫ g.hom) hH.2⟩

instance : Congruence (fun ⦃X Y : BorelSpectrum G⦄ => AreBorelHomotopic (X := X) (Y := Y)) where
  equivalence := ⟨AreBorelHomotopic.refl, AreBorelHomotopic.symm, AreBorelHomotopic.trans⟩
  comp_left := fun f _ _ h => AreBorelHomotopic.comp_left f h
  comp_right := fun g h => AreBorelHomotopic.comp_right g h

end StableHomotopy

end Canon

end
