import Canon.Other.Proofs.Lemmas.StableHomotopy.ConvexUnions
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionPlus
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionShift

/-!
# Half smash products with spheres

For `Y` homeomorphic to the collapsed `m`-cube the half smash product `B₊ ∧ Y` is the smash
product of the `m`-sphere with `B` with a point added, naturally in `B`. So its stable homotopy is
that of `B₊` moved up by `m`.

## Main results

* `Canon.StableHomotopy.sphereSmashEquiv_map`
* `Canon.StableHomotopy.halfSmashSphereEquiv`, with `halfSmashSphereEquiv_map`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open CategoryTheory Spectrum LinkHomology

section

variable {Z Z' : TopCat.{0}} {z₀ : Z} {z₀' : Z'}

/-- A based map on the smash products with a sphere. -/
abbrev sphereSmashMap (f : C(Z, Z')) (hf : f z₀ = z₀') (d : ℕ) :
    C(sphereSmash Z z₀ d, sphereSmash Z' z₀' d) :=
  suspensionPointMap f hf d

theorem sphereSmashMap_base (f : C(Z, Z')) (hf : f z₀ = z₀') (d : ℕ) :
    sphereSmashMap f hf d (sphereSmashBase Z z₀ d) = sphereSmashBase Z' z₀' d :=
  (suspensionMap f hf).map_base d

/-- Moving down by the sphere commutes with based maps. -/
theorem sphereSmashEquiv_map (f : C(Z, Z')) (hf : f z₀ = z₀') (d : ℕ) (k : ℤ)
    (c : (suspensionSpectrum (sphereSmash Z z₀ d) (sphereSmashBase Z z₀ d)).StableHomotopyGroup k) :
    sphereSmashEquiv Z' z₀' d k
        (stableHomotopyMap (suspensionMap (sphereSmashMap f hf d) (sphereSmashMap_base f hf d)) k c) =
      stableHomotopyMap (suspensionMap f hf) (k - d) (sphereSmashEquiv Z z₀ d k c) := by
  have e : suspensionMap (sphereSmashMap f hf d) (sphereSmashMap_base f hf d) ≫
      smashShiftMap Z' z₀' d = smashShiftMap Z z₀ d ≫ shiftMap (suspensionMap f hf) d :=
    Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
      induction x using Quot.ind with
      | mk a =>
        obtain ⟨u, a⟩ := a
        induction a using Quot.ind
        rfl)
  show (suspensionSpectrum Z' z₀').ofShift d k
      (stableHomotopyMap (smashShiftMap Z' z₀' d) k (stableHomotopyMap _ k c)) =
    stableHomotopyMap (suspensionMap f hf) (k - d)
      ((suspensionSpectrum Z z₀).ofShift d k (stableHomotopyMap (smashShiftMap Z z₀ d) k c))
  rw [← ofShift_shiftMap]
  exact congrArg _ ((congrFun (stableHomotopyMap_comp _ _ k) c).symm.trans
    ((congrArg (fun φ => stableHomotopyMap φ k c) e).trans
      (congrFun (stableHomotopyMap_comp _ _ k) c)))

end

variable (B : Type) [TopologicalSpace B] {Y : TopCat.{0}} {y₀ : Y} {m : ℕ}
  (θ : SphereWedge m Unit ≃ₜ Y) (hθ : θ SphereWedge.base = y₀)

/-- The half smash product with a sphere as a smash product with the cube. -/
def halfSmashToSphereSmash :
    C(halfSmash B y₀, sphereSmash (plusSpace B) (plusBase B) m) :=
  HalfSmash.lift ((plusCollapse B m).comp ((ContinuousMap.id B).prodMap (θ.symm : C(Y, _))))
    (sphereSmashBase (plusSpace B) (plusBase B) m) fun b => by
      show plusCollapse B m (b, θ.symm y₀) = _
      rw [← hθ, θ.symm_apply_apply]
      rfl

theorem halfSmashToSphereSmash_base :
    halfSmashToSphereSmash B θ hθ (HalfSmash.base B y₀) =
      sphereSmashBase (plusSpace B) (plusBase B) m := rfl

/-- The smash product with the cube as a half smash product with the sphere. -/
def sphereSmashToHalfSmash :
    C(sphereSmash (plusSpace B) (plusBase B) m, halfSmash B y₀) where
  toFun := Quot.lift
    (fun a => Sum.elim (fun p => HalfSmash.mk B y₀ (p.2, θ (SphereWedge.mk () p.1)))
      (fun _ => HalfSmash.base B y₀) (Homeomorph.prodSumDistrib a))
    (fun a b h => by
      have key : ∀ a : (Fin m → I) × plusSpace B, IsCollapsed (plusSpace B) (plusBase B) m a →
          Sum.elim (fun p => HalfSmash.mk B y₀ (p.2, θ (SphereWedge.mk () p.1)))
            (fun _ => HalfSmash.base B y₀) (Homeomorph.prodSumDistrib a) = HalfSmash.base B y₀ := by
        rintro ⟨u, b | ⟨⟨⟩⟩⟩ hc
        · show HalfSmash.mk B y₀ (b, θ (SphereWedge.mk () u)) = _
          rw [SphereWedge.mk_eq_base (hc.resolve_right Sum.inl_ne_inr), hθ, HalfSmash.mk_base]
        · rfl
      exact (key a h.1).trans (key b h.2).symm)
  continuous_toFun := continuous_quot_lift _ ((continuous_sumElim.2
    ⟨(HalfSmash.mk B y₀).continuous.comp (continuous_snd.prodMk (θ.continuous.comp
      ((SphereWedge.continuous_mk ()).comp continuous_fst))), continuous_const⟩).comp
      (Homeomorph.continuous _))

theorem stableEquivalences_halfSmashToSphereSmash :
    stableEquivalences (suspensionMap (halfSmashToSphereSmash B θ hθ)
      (halfSmashToSphereSmash_base B θ hθ)) := by
  refine stableEquivalences_suspensionMap _ (sphereSmashToHalfSmash B θ hθ) _ rfl ?_ ?_
  · rw [show (sphereSmashToHalfSmash B θ hθ).comp (halfSmashToSphereSmash B θ hθ) =
      ContinuousMap.id _ from ContinuousMap.ext fun c => ?_]
    · exact ContinuousMap.HomotopicRel.refl _
    · induction c using HalfSmash.induction with
      | pair p =>
        obtain ⟨b, y⟩ := p
        obtain ⟨w, rfl⟩ := θ.surjective y
        show sphereSmashToHalfSmash B θ hθ (plusCollapse B m (b, θ.symm (θ w))) =
          HalfSmash.mk B y₀ (b, θ w)
        rw [θ.symm_apply_apply]
        induction w using Quot.ind with
        | mk z =>
          rcases z with ⟨⟨⟩, u⟩ | ⟨⟨⟩⟩
          · rfl
          · exact ((congrArg (fun y => HalfSmash.mk B y₀ (b, y)) hθ).trans
              (HalfSmash.mk_base b)).symm
      | point => rfl
  · rw [show (halfSmashToSphereSmash B θ hθ).comp (sphereSmashToHalfSmash B θ hθ) =
      ContinuousMap.id _ from ContinuousMap.ext fun c => ?_]
    · exact ContinuousMap.HomotopicRel.refl _
    · induction c using Quot.ind with
      | mk a =>
        obtain ⟨u, b | ⟨⟨⟩⟩⟩ := a
        · show plusCollapse B m (b, θ.symm (θ (SphereWedge.mk () u))) = _
          rw [θ.symm_apply_apply]
          rfl
        · exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩

/-- The stable homotopy of a half smash product with a sphere is that of the space with a point
added, moved up by the dimension of the sphere. -/
def halfSmashSphereEquiv (k : ℤ) :
    (suspensionSpectrum (halfSmash B y₀) (HalfSmash.base B y₀)).StableHomotopyGroup k ≃+
      (suspensionSpectrum (plusSpace B) (plusBase B)).StableHomotopyGroup (k - m) :=
  (AddEquiv.ofBijective (stableHomotopyHom (suspensionMap (halfSmashToSphereSmash B θ hθ)
    (halfSmashToSphereSmash_base B θ hθ)) k)
      (stableEquivalences_halfSmashToSphereSmash B θ hθ k)).trans
    (sphereSmashEquiv (plusSpace B) (plusBase B) m k)

variable {B} {B' : Type} [TopologicalSpace B']

/-- Moving down by the sphere commutes with maps of the first factor. -/
theorem halfSmashSphereEquiv_map (f : C(B, B')) (k : ℤ)
    (c : (suspensionSpectrum (halfSmash B y₀) (HalfSmash.base B y₀)).StableHomotopyGroup k) :
    halfSmashSphereEquiv B' θ hθ k
        (stableHomotopyMap (suspensionMap (HalfSmash.map y₀ f) (HalfSmash.map_base f)) k c) =
      stableHomotopyMap (suspensionMap (plusMap f) (plusMap_base f)) (k - m)
        (halfSmashSphereEquiv B θ hθ k c) := by
  have e : (halfSmashToSphereSmash B' θ hθ).comp (HalfSmash.map y₀ f) =
      (sphereSmashMap (plusMap f) (plusMap_base f) m).comp (halfSmashToSphereSmash B θ hθ) :=
    ContinuousMap.ext fun c => by
      induction c using HalfSmash.induction with
      | pair p =>
        show plusCollapse B' m (f p.1, θ.symm p.2) =
          sphereSmashMap (plusMap f) (plusMap_base f) m (plusCollapse B m (p.1, θ.symm p.2))
        induction θ.symm p.2 using Quot.ind with
        | mk z => rcases z with ⟨⟨⟩, u⟩ | ⟨⟨⟩⟩ <;> rfl
      | point => rfl
  refine Eq.trans ?_ (sphereSmashEquiv_map (plusMap f) (plusMap_base f) m k _)
  refine congrArg (sphereSmashEquiv (plusSpace B') (plusBase B') m k) ?_
  refine (stableHomotopyMap_suspensionMap_comp _ _ _ _ k c).trans
    (Eq.trans ?_ (stableHomotopyMap_suspensionMap_comp _ _ _ _ k c).symm)
  simp only [e]

end StableHomotopy

end Canon

end
