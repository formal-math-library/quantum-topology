import Canon.Other.Proofs.Lemmas.StableHomotopy.Equator
import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorClasses
import Canon.Other.Proofs.Lemmas.StableHomotopy.SigmaSuspensionBottom
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSourceLoops
import Canon.Other.Proofs.Lemmas.StableHomotopy.StabilisationFibre

/-!
# The equator detects the bottom group of the source of the family of spheres

The equator of `n` coordinates has no stable homotopy below degree `n - 1`, where the element of
order two acts by minus one. So its suspension by the sign representation has none below degree
`n`, with the trivial action there, and the adjoint of the unit of the equator maps that group onto
the bottom group of the source of the family of spheres: one unit vector and the loop coordinate
fill one fibre of the family.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped Topology
open CategoryTheory OnePoint Spectrum

section Equator

variable {κ : Type} [Fintype κ]

/-- The coordinate spectrum of `m + 1` coordinates has no stable homotopy below degree `m`. -/
theorem subsingleton_coordinateSpectrum {m : ℕ} (hκ : Fintype.card κ = m + 1) {k : ℤ}
    (hk : k < m) : Subsingleton ((coordinateSpectrum κ).StableHomotopyGroup k) := by
  obtain ⟨i⟩ := nonempty_coordinateSpectrum_iso hκ
  have := subsingleton_sphereSpectrum_of_neg (k := k - m) (by omega)
  have h : Subsingleton ((stableHomotopyFunctor k).obj
      (stableEquivalences.Q.obj (sphereSpectrum.shift m))) :=
    (sphereSpectrum.shiftHomotopyEquiv m k).subsingleton
  exact (((stableHomotopyFunctor k).mapIso i).toEquiv).symm.subsingleton

/-- When the loops of the equator form a stable equivalence, the equator of `m + 1` coordinates
has no stable homotopy below degree `m`. -/
theorem subsingleton_equatorSpectrum (he : stableEquivalences (equatorLoop κ).hom) {m : ℕ}
    (hκ : Fintype.card κ = m + 1) {k : ℤ} (hk : k < m) :
    Subsingleton ((equatorSpectrum κ).V.StableHomotopyGroup k) := by
  have := subsingleton_coordinateSpectrum hκ hk
  obtain ⟨f, hf⟩ := exists_injective_gammaTwistFunctor (coordinateSpectrum κ) k
  exact (hf.comp (he k).injective).subsingleton

/-- When the loops of the equator form a stable equivalence, the element of order two acts by
minus one on the stable homotopy of the equator. -/
theorem stableHomotopyMap_equatorSpectrum (he : stableEquivalences (equatorLoop κ).hom)
    {g : TwoGroup} (hg : g ≠ 1) {k : ℤ} (c : (equatorSpectrum κ).V.StableHomotopyGroup k) :
    stableHomotopyMap ((equatorSpectrum κ).ρ g) k c = -c := by
  refine (he k).injective ((stableHomotopyMap_hom_ρ (equatorLoop κ) g c).trans ?_)
  exact (stableHomotopyMap_gammaTwist_trivialBorel (coordinateSpectrum κ) hg _).trans
    ((AddMonoidHom.mk' _ (stableHomotopyMap_add (equatorLoop κ).hom (k := k))).map_neg c).symm

/-- The shear along a unit vector, with its inverse. -/
def equatorShearHomeomorph {k : ℕ} (v : UnitVector k) :
    Ambient κ (k + 1) ≃ₜ Ambient κ (1 + k) where
  toFun := equatorShear v
  invFun p :=
    let f : Fin (k + 1) → ℝ := fun i => p (Sum.inr (Fin.cast (Nat.add_comm k 1) i))
    Sum.elim (p ∘ Sum.inl) (Fin.cons (Fin.init f ⬝ᵥ v.1)
      (Fin.init f - (Fin.init f ⬝ᵥ v.1 - f (Fin.last k)) • v.1))
  left_inv w := by
    obtain ⟨z, c, rfl⟩ : ∃ z c, Sum.elim z c = w := ⟨_, _, Sum.elim_comp_inl_inr w⟩
    obtain ⟨a, y, rfl⟩ : ∃ a y, Fin.cons a y = c := ⟨_, _, Fin.cons_self_tail c⟩
    funext i
    rcases i with i | i
    · rfl
    · simp only [equatorShear, Sum.elim_comp_inr, Sum.elim_inr, Fin.tail_cons, Fin.cons_zero,
        Fin.cast_cast, Fin.cast_refl, id, Fin.init_snoc, Fin.snoc_last]
      induction i using Fin.cases <;> simp [v.2]
  right_inv p := by
    funext i
    rcases i with i | i
    · rfl
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (k + 1), Fin.cast (Nat.add_comm k 1) j = i :=
        ⟨Fin.cast (Nat.add_comm 1 k) i, rfl⟩
      simp only [equatorShear, Sum.elim_comp_inr, Sum.elim_inr, Fin.tail_cons, Fin.cons_zero,
        Fin.cast_cast, Fin.cast_refl, id]
      induction j using Fin.lastCases <;> simp [v.2, Fin.init]
  continuous_toFun := continuous_equatorShear.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    rcases i with i | i
    · exact continuous_apply (Sum.inl i)
    · induction i using Fin.cases <;>
        simp only [Sum.elim_inr, Fin.cons_zero, Fin.cons_succ, dotProduct, Fin.init, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] <;> fun_prop

end Equator

namespace StableSymmetryType.Splitting

variable {P : StableSymmetryType} {n : ℕ} (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

include hn in
/-- The equator has one coordinate fewer than the sphere. -/
theorem card_equatorCoords : Fintype.card (equatorCoords n) = n - 1 + 1 := by
  rw [Fintype.card_coe, Finset.card_erase_of_mem (last_mem_stageCoords hn 1),
    ← Fintype.card_coe, card_stageCoords]
  omega

/-- The unit of the equator maps onto the bottom group of the twisted loops of the source. -/
theorem surjective_equatorUnit :
    Function.Surjective (stableHomotopyMap (σ.equatorUnit hn).hom ((n : ℤ) - 1)) := by
  have hι : Fintype.card (sphereCoords n) = n + 1 := card_stageCoords n 1
  have hκ := card_equatorCoords hn
  refine (P.sphereFibration n hn).surjective_of_fills_fibre (σ.equatorUnitHom hn)
    (by rw [hι]; push_cast; ring) fun q hq => ?_
  let v : UnitVector q := ⟨Pi.single ⟨0, by omega⟩ 1, by simp⟩
  let M := Fintype.card (equatorCoords n ⊕ Fin q)
  let e : (Fin M → ℝ) ≃ₜ Ambient (equatorCoords n) q :=
    Homeomorph.piCongrLeft (Y := fun _ => ℝ) (Fintype.equivFin (equatorCoords n ⊕ Fin q)).symm
  refine ⟨M, (UniversalSpace.map (σ.signHom (last_mem_stageCoords hn 1)) (signJoin v),
      lineFrame (equatorAxis hn) v),
    ⟨fun y => pairPoint (v, e.onePointCongr y),
      continuous_pairPoint.comp (continuous_const.prodMk e.onePointCongr.continuous)⟩,
    (((Homeomorph.prodComm _ _).trans ((Homeomorph.refl ℝ).prodCongr e)).trans
      (splitFirst q).symm).trans
      ((equatorShearHomeomorph v).trans (σ.equatorReindex hn q)),
    by simp only [M, Fintype.card_sum, Fintype.card_fin]; omega, rfl, fun u a => ?_⟩
  show Quotient.mk _ (_, _, (σ.equatorReindex hn q).onePointCongr (equatorLoopPoint
    ((v, ((e u : Ambient (equatorCoords n) q) : OnePoint (Ambient (equatorCoords n) q))),
      intervalChart a))) = _
  rw [equatorLoopPoint, suspendVector_chart]
  rfl

include hn in
/-- When the loops of the equator form a stable equivalence, the suspension of the equator by the
sign representation has no stable homotopy below degree `n`. -/
theorem subsingleton_sigmaSuspension_equator
    (he : stableEquivalences (equatorLoop (equatorCoords n)).hom) {k : ℤ} (hk : k < n) :
    Subsingleton ((sigmaSuspension (equatorSpectrum (equatorCoords n))).V.StableHomotopyGroup k)
    := by
  have h := subsingleton_equatorSpectrum he (card_equatorCoords hn) (k := k - 1)
    (by omega)
  have := subsingleton_sigmaSuspension _ h
  rwa [sub_add_cancel] at this

/-- The adjoint of the unit of the equator maps onto the bottom group of the source. -/
theorem surjective_equatorAdjoint :
    Function.Surjective (stableHomotopyMap
      ((sigmaAdjunction.homEquiv _ _).symm (σ.equatorUnit hn)).hom n) := by
  rw [show (sigmaAdjunction.homEquiv _ _).symm (σ.equatorUnit hn) =
    sigmaSuspensionMap (σ.equatorUnit hn) ≫ sigmaCounit _ from
      Adjunction.homEquiv_counit _ _ _ _]
  have h := surjective_sigmaAdjoint _ (σ.surjective_equatorUnit hn)
  rw [sub_add_cancel] at h
  exact h

/-- When the loops of the equator form a stable equivalence, the action on the bottom group of the
suspension of the equator by the sign representation is trivial. -/
theorem stableHomotopyMap_sigmaSuspension_equator
    (he : stableEquivalences (equatorLoop (equatorCoords n)).hom) (g : TwoGroup)
    (c : (sigmaSuspension (equatorSpectrum (equatorCoords n))).V.StableHomotopyGroup n) :
    stableHomotopyMap (show (sigmaSuspension (equatorSpectrum (equatorCoords n))).V ⟶
      (sigmaSuspension (equatorSpectrum (equatorCoords n))).V from
        (sigmaSuspension (equatorSpectrum (equatorCoords n))).ρ g) n c = c := by
  have h := stableHomotopyMap_sigmaSuspension_of_neg (X := equatorSpectrum (equatorCoords n))
    (k := (n : ℤ) - 1) fun _ hg x => stableHomotopyMap_equatorSpectrum he hg x
  rw [sub_add_cancel] at h
  exact h g c

end StableSymmetryType.Splitting

end StableHomotopy

end Canon

end
