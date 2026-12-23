import Canon.Other.Proofs.Lemmas.StableHomotopy.MapEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionSpectrum

/-!
# Homotopy invariance of suspension spectra

Based homotopic maps induce one map on the stable homotopy of suspension spectra, so based
homotopy equivalences induce stable equivalences, as do levelwise homeomorphisms of spectra.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory

namespace Spectrum

variable {E F : Spectrum}

/-- A map of spectra with a continuous inverse in each level is a stable equivalence. -/
theorem stableEquivalences_of_levelwiseInverse (φ : E ⟶ F) (ψ : ∀ n, C(F.space n, E.space n))
    (l : ∀ n x, ψ n (φ.app n x) = x) (r : ∀ n y, φ.app n (ψ n y) = y) :
    stableEquivalences φ :=
  stableEquivalences_of_homotopyInverse φ
    { app := ψ
      map_base := fun n => (congrArg (ψ n) (φ.map_base n).symm).trans (l n _)
      comm := fun n t y => by
        have e := congrArg (ψ (n + 1)) (φ.comm n t (ψ n y))
        rw [l, r] at e
        exact e.symm }
    (fun n => ⟨⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun x => (l n x).symm, fun _ => rfl⟩)
    fun n => ⟨⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun y => (r n y).symm, fun _ => rfl⟩

end Spectrum

variable {Z : TopCat.{0}} {z₀ : Z} {Z' : TopCat.{0}} {z₀' : Z'}

/-- A based homotopy of maps gives based homotopies in the levels of the suspension spectra. -/
theorem exists_levelHomotopy_suspensionMap {f g : C(Z, Z')} (hf : f z₀ = z₀') (hg : g z₀ = z₀')
    (h : f.HomotopicRel g {z₀}) (n : ℕ) :
    ∃ H : C(I × SuspensionSpace Z z₀ n, SuspensionSpace Z' z₀' n),
      (∀ x, H (0, x) = suspensionPointMap f hf n x) ∧
        (∀ x, H (1, x) = suspensionPointMap g hg n x) ∧
          ∀ t, H (t, (suspensionSpectrum Z z₀).base n) = (suspensionSpectrum Z' z₀').base n := by
  obtain ⟨K⟩ := h
  have hK : ∀ t, K (t, z₀) = z₀' := fun t => (K.eq_fst t rfl).trans hf
  let H : I × SuspensionSpace Z z₀ n → SuspensionSpace Z' z₀' n := fun q =>
    Quot.map (fun a => (a.1, K (q.1, a.2))) (fun a b hab =>
      ⟨hab.1.imp_right fun e => (congrArg (fun z => K (q.1, z)) e).trans (hK q.1),
        hab.2.imp_right fun e => (congrArg (fun z => K (q.1, z)) e).trans (hK q.1)⟩) q.2
  have hH : Continuous H :=
    isQuotientMap_quot_mk.continuous_lift_prod_right (g := H)
      (continuous_quot_mk.comp ((continuous_fst.comp continuous_snd).prodMk
        (K.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  refine ⟨⟨H, hH⟩, fun x => ?_, fun x => ?_, fun t =>
    congrArg (fun z => (Quot.mk _ (_, z) : SuspensionSpace Z' z₀' n)) (hK t)⟩
  · induction x using Quot.ind with
    | mk a =>
      exact congrArg (fun z => (Quot.mk _ (a.1, z) : SuspensionSpace Z' z₀' n)) (K.apply_zero a.2)
  · induction x using Quot.ind with
    | mk a =>
      exact congrArg (fun z => (Quot.mk _ (a.1, z) : SuspensionSpace Z' z₀' n)) (K.apply_one a.2)

/-- Based homotopic maps induce one map on stable homotopy. -/
theorem stableHomotopyMap_suspensionMap_congr {f g : C(Z, Z')} (hf : f z₀ = z₀')
    (hg : g z₀ = z₀') (h : f.HomotopicRel g {z₀}) (k : ℤ) :
    Spectrum.stableHomotopyMap (suspensionMap f hf) k =
      Spectrum.stableHomotopyMap (suspensionMap g hg) k :=
  Spectrum.stableHomotopyMap_eq_of_homotopy (exists_levelHomotopy_suspensionMap hf hg h) k

/-- The maps on stable homotopy of two based maps in succession. -/
theorem stableHomotopyMap_suspensionMap_comp {Z'' : TopCat.{0}} {z₀'' : Z''} (f : C(Z, Z'))
    (hf : f z₀ = z₀') (g : C(Z', Z'')) (hg : g z₀' = z₀'') (k : ℤ)
    (c : (suspensionSpectrum Z z₀).StableHomotopyGroup k) :
    Spectrum.stableHomotopyMap (suspensionMap g hg) k
        (Spectrum.stableHomotopyMap (suspensionMap f hf) k c) =
      Spectrum.stableHomotopyMap (suspensionMap (g.comp f) ((congrArg g hf).trans hg)) k c := by
  rw [← suspensionMap_comp f hf g hg, Spectrum.stableHomotopyMap_comp]
  rfl

/-- A based homotopy equivalence induces a stable equivalence of suspension spectra. -/
theorem stableEquivalences_suspensionMap (f : C(Z, Z')) (g : C(Z', Z)) (hf : f z₀ = z₀')
    (hg : g z₀' = z₀) (l : (g.comp f).HomotopicRel (ContinuousMap.id Z) {z₀})
    (r : (f.comp g).HomotopicRel (ContinuousMap.id Z') {z₀'}) :
    stableEquivalences (suspensionMap f hf) := by
  refine Spectrum.stableEquivalences_of_homotopyInverse _ (suspensionMap g hg) (fun n => ?_)
    fun n => ?_
  · rw [suspensionMap_comp]
    obtain ⟨H, h₀, h₁, hb⟩ :=
      exists_levelHomotopy_suspensionMap rfl (g := g.comp f) ((congrArg g hf).trans hg) l.symm n
    exact ⟨H, fun x => (h₀ x).trans (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg Spectrum.Hom.app suspensionMap_id) n)) x), h₁, hb⟩
  · rw [suspensionMap_comp]
    obtain ⟨H, h₀, h₁, hb⟩ :=
      exists_levelHomotopy_suspensionMap rfl (g := f.comp g) ((congrArg f hg).trans hf) r.symm n
    exact ⟨H, fun x => (h₀ x).trans (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg Spectrum.Hom.app suspensionMap_id) n)) x), h₁, hb⟩

end StableHomotopy

end Canon

end
