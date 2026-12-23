/-
The infinite loop spaces of the shifts of a spectrum and of its smash products with spheres.
-/
import Canon.CobordismProgram.InfiniteLoop

/-!
# The suspension isomorphism on infinite loop spaces

The `m`-fold suspension of a spectrum `E` may be formed by shifting the index, which gives the
spaces `E_{m+q}`, or by smashing with the sphere `S^m`, which gives the spaces `E_q ∧ S^m`. The two
have the same homotopy groups: a map `f` from a sphere to a space of `E` goes to `f ∧ S^m`. This
comparison is formed here on infinite loop spaces.

## Main definitions

* `Published2.SphereSuspension.smashLoop E m r`: the map that smashes the loops in the space of
  index `r` of the shift with the sphere.
* `Published2.SphereSuspension.comparison E m`: the map
  `Ω^∞ (Σ^m E) → Ω^∞ (E ∧ S^m)`.
-/

open CategoryTheory Limits CobordismProgram
open scoped unitInterval Topology

noncomputable section

namespace Published2.SphereSuspension

variable (E : SequentialSpectrum.{0}) (m : ℕ)

/-- The smash product `E ∧ S^m` with the sphere, the cube `[0, 1]^m` with its boundary collapsed. -/
abbrev sphereSmash : SequentialSpectrum.{0} :=
  E.smashPair (Fin m → I) (Cube.boundary (Fin m)) 0

/-- The first `r` of `m + r` coordinates. -/
def firstPart {m r : ℕ} (z : Fin (m + r) → I) (i : Fin r) : I :=
  z (i.castLE (Nat.le_add_left r m))

/-- The last `m` of `m + r` coordinates. -/
def lastPart {m r : ℕ} (z : Fin (m + r) → I) (j : Fin m) : I :=
  z (j.addNat r)

/-- The first coordinates depend continuously on the point. -/
theorem continuous_firstPart {m r : ℕ} :
    Continuous (firstPart : (Fin (m + r) → I) → Fin r → I) :=
  continuous_pi fun _ => continuous_apply _

/-- The last coordinates depend continuously on the point. -/
theorem continuous_lastPart {m r : ℕ} :
    Continuous (lastPart : (Fin (m + r) → I) → Fin m → I) :=
  continuous_pi fun _ => continuous_apply _

/-- A point of the boundary has its first or its last coordinates on the boundary. -/
theorem mem_boundary_or {m r : ℕ} {z : Fin (m + r) → I} (hz : z ∈ Cube.boundary (Fin (m + r))) :
    firstPart z ∈ Cube.boundary (Fin r) ∨ lastPart z ∈ Cube.boundary (Fin m) := by
  obtain ⟨i, hi⟩ := hz
  by_cases h : i.1 < r
  · exact .inl ⟨⟨i, h⟩, hi⟩
  · have e : (⟨i - r, by omega⟩ : Fin m).addNat r = i := Fin.ext (Nat.sub_add_cancel (not_lt.1 h))
    exact .inr ⟨_, e.symm ▸ hi⟩

/-- The map `Ω^r E_{m+r} → Ω^{m+r} (E_{m+r} ∧ S^m)` that sends a loop `γ` to `γ ∧ S^m`: the first
`r` coordinates go to the loop and the last `m` ones to the sphere. -/
def smashLoop (r : ℕ) :
    loopStage (spectrumShift E m) r ⟶ loopStage (sphereSmash E m) (m + r) :=
  TopCat.ofHom
    { toFun := fun γ =>
        ⟨⟨fun z => Quot.mk _ (γ.1 (firstPart z), lastPart z), continuous_quot_mk.comp
          ((γ.1.continuous.comp continuous_firstPart).prodMk continuous_lastPart)⟩, fun z hz =>
            E.smashSpace_eq_base 0 ((mem_boundary_or hz).imp (γ.2 _) id)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
        exact continuous_quot_mk.comp
          (f := fun x : loopStage (spectrumShift E m) r × (Fin (m + r) → I) =>
            (x.1.1 (firstPart x.2), lastPart x.2))
          ((continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_firstPart.comp continuous_snd))).prodMk
            (continuous_lastPart.comp continuous_snd)) }

/-- Smashing with the sphere commutes with the suspension of loops. -/
theorem smashLoop_suspend (r : ℕ) :
    loopStageSucc (spectrumShift E m) r ≫ smashLoop E m (r + 1) =
      smashLoop E m r ≫ loopStageSucc (sphereSmash E m) (m + r) := by
  refine TopCat.hom_ext (ContinuousMap.ext fun γ => ?_)
  exact GenLoop.ext _ _ fun _ => rfl

/-- The maps of the loop spaces to the infinite loop space of `E ∧ S^m`, as a cocone. -/
def smashCocone : Cocone (loopSystem (spectrumShift E m)) where
  pt := infiniteLoop.obj (sphereSmash E m)
  ι := NatTrans.ofSequence
    (fun r => TopCat.toSSet.map (smashLoop E m r) ≫
      colimit.ι (loopSystem (sphereSmash E m)) (m + r)) fun r => by
      have h := colimit.w (loopSystem (sphereSmash E m)) (homOfLE (m + r).le_succ)
      have e := (TopCat.toSSet.map_comp _ _).symm.trans
        ((congrArg TopCat.toSSet.map (smashLoop_suspend E m r)).trans (TopCat.toSSet.map_comp _ _))
      simp only [loopSystem, Functor.ofSequence_map_homOfLE_succ] at h ⊢
      refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.comp_id _).symm)
      exact (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h))

/-- The comparison map `ψ : Ω^∞ (Σ^m E) → Ω^∞ (E ∧ S^m)` of the two ways to suspend a spectrum `E`
`m` times, by a shift of the index and by the smash product with a sphere. The shift `Σ^m E` has the
spaces `E_{m+r}`, and the class of a loop `γ` in `Ω^r E_{m+r}` goes to that of the loop `γ ∧ S^m` in
`Ω^{m+r} (E_{m+r} ∧ S^m)`.

See more: standard notion (the suspension of a spectrum by a shift of the index and by the smash product with a sphere)
See more: schwede-global-homotopy-theory p.256
Convention: the analogue of the map of the second source for the trivial group and sequential spectra, on infinite loop spaces (simplicial sets) instead of their homotopy groups; the sphere is the cube with its boundary collapsed, and its coordinates come after those of the loop. -/
def comparison : infiniteLoop.obj (spectrumShift E m) ⟶ infiniteLoop.obj (sphereSmash E m) :=
  colimit.desc _ (smashCocone E m)

end Published2.SphereSuspension
