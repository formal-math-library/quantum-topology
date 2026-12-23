import Canon.Other.Proofs.StableHomotopy.Spectrum
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Suspension spectra

The suspension spectrum of a based space has the smash product of the `n`-cube modulo its boundary
with the space in level `n`; a based map of spaces acts on the space coordinate.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable (Z : TopCat.{0}) (z₀ : Z)

/-- The points that the smash product with the `n`-sphere collapses. -/
def IsCollapsed (n : ℕ) (a : (Fin n → I) × Z) : Prop :=
  a.1 ∈ Cube.boundary (Fin n) ∨ a.2 = z₀

/-- The smash product of the `n`-sphere with a based space. -/
abbrev SuspensionSpace (n : ℕ) :=
  Quot fun a b : (Fin n → I) × Z => IsCollapsed Z z₀ n a ∧ IsCollapsed Z z₀ n b

/-- A collapsed point stays collapsed under suspension. -/
theorem isCollapsed_cons {n : ℕ} {a : (Fin n → I) × Z} (h : IsCollapsed Z z₀ n a) (t : I) :
    IsCollapsed Z z₀ (n + 1) (Fin.cons t a.1, a.2) :=
  h.imp (fun ⟨i, hi⟩ => ⟨i.succ, by simpa using hi⟩) id

/-- The suspension coordinate put in front. -/
def suspendPoint (n : ℕ) (q : I × SuspensionSpace Z z₀ n) : SuspensionSpace Z z₀ (n + 1) :=
  Quot.lift (fun a => Quot.mk _ (Fin.cons q.1 a.1, a.2))
    (fun _ _ h => Quot.sound ⟨isCollapsed_cons Z z₀ h.1 q.1, isCollapsed_cons Z z₀ h.2 q.1⟩) q.2

/-- Suspension is continuous. -/
theorem continuous_suspendPoint (n : ℕ) : Continuous (suspendPoint Z z₀ n) :=
  isQuotientMap_quot_mk.continuous_lift_prod_right (g := suspendPoint Z z₀ n)
    (continuous_quot_mk.comp
      ((show Continuous fun p : I × ((Fin n → I) × Z) => (Fin.cons p.1 p.2.1 : Fin (n + 1) → I) from
          Continuous.finCons continuous_fst (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))

/-- The suspension spectrum `Σ^∞ Z` of a based space. -/
def suspensionSpectrum : Spectrum where
  space n := TopCat.of (SuspensionSpace Z z₀ n)
  base n := Quot.mk _ (fun _ => 0, z₀)
  structureMap n := ⟨suspendPoint Z z₀ n, continuous_suspendPoint Z z₀ n⟩
  structureMap_collapse n t x h := by
    induction x using Quot.ind with
    | mk a =>
      rcases h with h | h | h
      · exact Quot.sound ⟨Or.inl ⟨0, Or.inl (by simpa using h)⟩, Or.inr rfl⟩
      · exact Quot.sound ⟨Or.inl ⟨0, Or.inr (by simpa using h)⟩, Or.inr rfl⟩
      · exact (congrArg (fun z => suspendPoint Z z₀ n (t, z)) h).trans
          (Quot.sound ⟨isCollapsed_cons Z z₀ (Or.inr rfl) t, Or.inr rfl⟩)

/-- The collapsed points are exactly those of the class of the base point. -/
theorem mk_eq_base_iff (n : ℕ) (a : (Fin n → I) × Z) :
    (Quot.mk _ a : SuspensionSpace Z z₀ n) = (suspensionSpectrum Z z₀).base n ↔
      IsCollapsed Z z₀ n a :=
  ⟨fun h => (congrArg
      (Quot.lift (IsCollapsed Z z₀ n) fun _ _ h => propext ⟨fun _ => h.2, fun _ => h.1⟩) h).mpr
      (Or.inr rfl),
    fun h => Quot.sound ⟨h, Or.inr rfl⟩⟩

variable {Z z₀} {Z' : TopCat.{0}} {z₀' : Z'} {Z'' : TopCat.{0}} {z₀'' : Z''}

/-- A based map applied to the space coordinate. -/
def suspensionPointMap (f : C(Z, Z')) (hf : f z₀ = z₀') (n : ℕ) :
    C(SuspensionSpace Z z₀ n, SuspensionSpace Z' z₀' n) where
  toFun := Quot.map (fun a => (a.1, f a.2)) fun _ _ h =>
    ⟨h.1.imp_right fun e => (congrArg f e).trans hf, h.2.imp_right fun e => (congrArg f e).trans hf⟩
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd)))

/-- The map of suspension spectra of a based map. -/
def suspensionMap (f : C(Z, Z')) (hf : f z₀ = z₀') :
    suspensionSpectrum Z z₀ ⟶ suspensionSpectrum Z' z₀' where
  app := suspensionPointMap f hf
  map_base _ := congrArg (fun z => (Quot.mk _ (_, z) : SuspensionSpace Z' z₀' _)) hf
  comm n t x := by
    induction x using Quot.ind with
    | mk a => rfl

theorem suspensionMap_id : suspensionMap (ContinuousMap.id Z) (z₀ := z₀) rfl = 𝟙 _ :=
  Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun x => by
    induction x using Quot.ind
    rfl)

theorem suspensionMap_comp (f : C(Z, Z')) (hf : f z₀ = z₀') (g : C(Z', Z''))
    (hg : g z₀' = z₀'') :
    suspensionMap f hf ≫ suspensionMap g hg =
      suspensionMap (g.comp f) ((congrArg g hf).trans hg) :=
  Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun x => by
    induction x using Quot.ind
    rfl)

end StableHomotopy

end Canon

end
