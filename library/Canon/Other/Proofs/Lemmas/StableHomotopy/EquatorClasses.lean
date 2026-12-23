import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorModel
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereLevels
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSourceGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistClasses
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistCofibre

/-!
# Classes of maps from the equator

The coordinate spectrum of `k + 1` coordinates is the `k`-fold suspended sphere spectrum in the
stable homotopy category. So when the loops of the equator form a stable equivalence, the equator
has one class of maps to a spectrum without stable homotopy in degree `k`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy OnePoint Spectrum LinkHomology

variable {κ : Type} [Fintype κ]

/-- The structure maps of the coordinate spectrum from level one on are collapses. -/
theorem isCollapseStep_coordinateSpectrum {n : ℕ} (hn : 1 ≤ n) :
    (coordinateSpectrum κ).IsCollapseStep n := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hinj := (isOpenEmbedding_suspensionChart (ι := κ) q).injective
  have hcases : ∀ (t : I) (x : OnePoint (Ambient κ q)),
      (suspendVector q (t, x) = ∞ ∧ (t = 0 ∨ t = 1 ∨ x = ∞)) ∨
        ∃ w : Ambient κ (q + 1), suspendVector q (t, x) = (w : OnePoint (Ambient κ (q + 1))) ∧
          suspensionChart q w = (t, x) := fun t x => by
    induction x using OnePoint.rec with
    | infty => exact Or.inl ⟨suspendVector_collapse q t ∞ (.inr (.inr rfl)), .inr (.inr rfl)⟩
    | coe x =>
      rcases intervalChart_cases t with rfl | rfl | ⟨a, rfl⟩
      · exact Or.inl ⟨suspendVector_collapse q 0 _ (.inl rfl), .inl rfl⟩
      · exact Or.inl ⟨suspendVector_collapse q 1 _ (.inr (.inl rfl)), .inr (.inl rfl)⟩
      · refine Or.inr ⟨(splitFirst q).symm (a, x), suspendVector_chart a x, ?_⟩
        simp [suspensionChart]
  refine ⟨fun z hz => ?_, fun t x t' x' h hne => ?_, fun t x h => ?_⟩
  · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1
      (show (z : OnePoint (Ambient κ (q + 1))) ≠ ∞ from hz)
    exact ⟨(suspensionChart q w).1, (suspensionChart q w).2,
      (hinj.extend_apply _ _ w : collapseMap (suspensionChart q) (suspensionChart q w) =
        (w : OnePoint (Ambient κ (q + 1))))⟩
  · rcases hcases t x with ⟨e, -⟩ | ⟨w, e, hw⟩
    · exact absurd e hne
    · rcases hcases t' x' with ⟨e', -⟩ | ⟨w', e', hw'⟩
      · exact absurd ((e.symm.trans (h.trans e'))) (coe_ne_infty w)
      · obtain rfl := OnePoint.coe_injective (e.symm.trans (h.trans e'))
        exact Prod.mk.inj (hw.symm.trans hw')
  · rcases hcases t x with ⟨-, h'⟩ | ⟨w, e, -⟩
    · exact h'
    · exact absurd (e.symm.trans h) (coe_ne_infty w)

/-- The coordinate spectrum of `k + 1` coordinates is the `k`-fold suspended sphere spectrum in the
stable homotopy category. -/
theorem nonempty_coordinateSpectrum_iso {k : ℕ} (hκ : Fintype.card κ = k + 1) :
    Nonempty (stableEquivalences.Q.obj (sphereSpectrum.shift k) ≅
      stableEquivalences.Q.obj (coordinateSpectrum κ)) := by
  let r : Fin (Fintype.card (κ ⊕ Fin 0)) ≃ Fin (k + 1) := finCongr (by simp [hκ])
  let f : Ω^ (Fin (k + 1)) ((coordinateSpectrum κ).space 1) ((coordinateSpectrum κ).base 1) :=
    ⟨⟨fun y => coordinateSphere κ 0 (SphereWedge.mk () fun i => y (r i)),
      (coordinateSphere κ 0).continuous.comp ((SphereWedge.continuous_mk ()).comp
        (continuous_pi fun i => continuous_apply (r i)))⟩,
      fun y ⟨i, hi⟩ => (congrArg (coordinateSphere κ 0) (SphereWedge.mk_eq_base
        ⟨r.symm i, by simpa using hi⟩)).trans (coordinateSphere_base κ 0)⟩
  have hb : ∀ y, f y = (coordinateSpectrum κ).base 1 → ∃ i, y i = 0 ∨ y i = 1 := fun y hy => by
    obtain ⟨i, hi⟩ := SphereWedge.mk_eq_base_iff.1 ((coordinateSphere κ 0).injective
      (hy.trans (coordinateSphere_base κ 0).symm))
    exact ⟨r i, hi⟩
  refine nonempty_sphereSpectrum_iso (n₀ := 1) (f := f) ⟨fun z hz => ?_, fun y y' h hne => ?_, hb⟩
    (fun n hn => isCollapseStep_coordinateSpectrum hn) fun n hn => ?_
  · obtain ⟨w, rfl⟩ := (coordinateSphere κ 0).surjective z
    rcases SphereWedge.exists_mk_or_eq_base w with rfl | ⟨_, p, rfl⟩
    · exact absurd (coordinateSphere_base κ 0) hz
    · exact ⟨fun i => p (r.symm i),
        congrArg (fun p => coordinateSphere κ 0 (SphereWedge.mk () p)) (funext fun i => by simp)⟩
  · have h' := (coordinateSphere κ 0).injective h
    obtain ⟨-, e⟩ := SphereWedge.eq_of_mk_eq h' fun hm =>
      hne ((congrArg (coordinateSphere κ 0) hm).trans (coordinateSphere_base κ 0))
    exact funext fun i => by simpa using congrFun e (r.symm i)
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact inferInstanceAs (T2Space (OnePoint (Ambient κ q)))

/-- When the loops of the equator form a stable equivalence, the equator of `k + 1` coordinates
has one class of maps to a spectrum without stable homotopy in degree `k`. -/
theorem subsingleton_classes_equatorSpectrum (he : stableEquivalences (equatorLoop κ).hom)
    {k : ℕ} (hκ : Fintype.card κ = k + 1) {F : Spectrum}
    [Subsingleton (F.StableHomotopyGroup k)] :
    Subsingleton (HomotopyClasses (equatorSpectrum κ).V F) := by
  obtain ⟨i⟩ := nonempty_coordinateSpectrum_iso hκ
  exact subsingleton_classes_of_sphere_iso (i ≪≫
    (forgetTwistIso.app (stableEquivalences.Q.obj (coordinateSpectrum κ))).symm ≪≫
    (Localization.Construction.wIso (W := stableEquivalences) (equatorLoop κ).hom he).symm)

/-- The loops of the twist `Σ^(n+1) IZ(1)^γ` have no stable homotopy in degree `n - 1`. -/
theorem IsAndersonDual.subsingleton_loop_twist {J : Spectrum} (hJ : IsAndersonDual J) {n k : ℕ}
    (hk : n = k + 1) :
    Subsingleton ((gammaTwistFunctor.obj (J.shift (n + 1))).V.loop.StableHomotopyGroup k) := by
  have := hJ.subsingleton_shift n
  obtain ⟨f, hf⟩ := exists_injective_gammaTwistFunctor (J.shift (n + 1)) n
  have e : ((k : ℤ) + 1) = n := by omega
  have : Subsingleton ((gammaTwistFunctor.obj (J.shift (n + 1))).V.StableHomotopyGroup
      ((k : ℤ) + 1)) := e ▸ hf.subsingleton
  exact ((gammaTwistFunctor.obj (J.shift (n + 1))).V.loopHomotopyEquiv k).subsingleton

end StableHomotopy

end Canon

end
