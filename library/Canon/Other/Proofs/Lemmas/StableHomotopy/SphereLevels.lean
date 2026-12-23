import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SphereWedgeTopology
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereYoneda

/-!
# Spectra whose levels are spheres

A loop in a level is a collapse when it is bijective off the boundary of the cube onto the
complement of the base point and only the boundary goes to the base point. If the structure maps
from that level on have the same property, the suspensions of a collapse are collapses, so the map
from the sphere beginning there is a homeomorphism in each later level: the spectrum is a suspended
sphere spectrum in the stable homotopy category, and its classes of maps are stable homotopy.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy Spectrum LinkHomology

namespace Spectrum

variable {E : Spectrum}

/-- A loop is bijective from the interior of the cube onto the complement of the base point, and
only the boundary goes to the base point. -/
def IsCollapseLoop {m : ℕ} {X : Type} [TopologicalSpace X] {x₀ : X} (f : Ω^ (Fin m) X x₀) : Prop :=
  (∀ z, z ≠ x₀ → ∃ y, f y = z) ∧ (∀ y y', f y = f y' → f y ≠ x₀ → y = y') ∧
    ∀ y, f y = x₀ → ∃ i, y i = 0 ∨ y i = 1

/-- The structure map from a level is a collapse. -/
def IsCollapseStep (E : Spectrum) (n : ℕ) : Prop :=
  (∀ z, z ≠ E.base (n + 1) → ∃ t x, E.structureMap n (t, x) = z) ∧
    (∀ t x t' x', E.structureMap n (t, x) = E.structureMap n (t', x') →
      E.structureMap n (t, x) ≠ E.base (n + 1) → t = t' ∧ x = x') ∧
    ∀ t x, E.structureMap n (t, x) = E.base (n + 1) → t = 0 ∨ t = 1 ∨ x = E.base n

/-- The suspension of a collapse along a collapse is one. -/
theorem IsCollapseLoop.suspendLoop {n m : ℕ} {f : Ω^ (Fin m) (E.space n) (E.base n)}
    (hf : IsCollapseLoop f) (hE : E.IsCollapseStep n) : IsCollapseLoop (E.suspendLoop f) := by
  have hstep : ∀ y, E.suspendLoop f y = E.structureMap n (y 0, f (Fin.tail y)) := fun _ => rfl
  refine ⟨fun z hz => ?_, fun y y' h hy => ?_, fun y hy => ?_⟩
  · obtain ⟨t, x, rfl⟩ := hE.1 z hz
    obtain ⟨p, rfl⟩ := hf.1 x fun hx => hz (E.structureMap_collapse n t x (Or.inr (Or.inr hx)))
    exact ⟨Fin.cons t p, by rw [hstep, Fin.cons_zero, Fin.tail_cons]⟩
  · rw [hstep] at h hy
    rw [hstep] at h
    obtain ⟨h0, h1⟩ := hE.2.1 _ _ _ _ h hy
    have h2 := hf.2.1 _ _ h1 fun hx => hy (E.structureMap_collapse n _ _ (Or.inr (Or.inr hx)))
    rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail y', h0, h2]
  · rw [hstep] at hy
    rcases hE.2.2 _ _ hy with h | h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · obtain ⟨i, hi⟩ := hf.2.2 _ h
      exact ⟨i.succ, hi⟩

variable {k n₀ : ℕ} {f : Ω^ (Fin (k + n₀)) (E.space n₀) (E.base n₀)}

theorem IsCollapseLoop.stageLoop (hf : IsCollapseLoop f) (hE : ∀ n ≥ n₀, E.IsCollapseStep n)
    {n : ℕ} (h : n₀ ≤ n) : IsCollapseLoop (stageLoop f n h) := by
  induction n, h using Nat.le_induction with
  | base => rwa [stageLoop_self]
  | succ n hn ih =>
    rw [stageLoop_succ f hn]
    exact ih.suspendLoop (hE n hn)

/-- The map from the sphere given by a collapse is bijective from that level on. -/
theorem bijective_realisation (hf : IsCollapseLoop f) (hE : ∀ n ≥ n₀, E.IsCollapseStep n)
    {n : ℕ} (h : n₀ ≤ n) : Function.Bijective ((realisation f).app n) := by
  have hc := hf.stageLoop hE h
  have hmk : ∀ p, (realisation f).app n (SphereWedge.mk ⟨h⟩ p) = stageLoop f n h p := fun _ => rfl
  refine ⟨fun a b e => ?_, fun z => ?_⟩
  · rcases SphereWedge.exists_mk_or_eq_base a with rfl | ⟨⟨h'⟩, p, rfl⟩ <;>
      rcases SphereWedge.exists_mk_or_eq_base b with rfl | ⟨⟨h''⟩, p', rfl⟩
    · rfl
    · exact (SphereWedge.mk_eq_base (hc.2.2 p' (e.symm.trans ((realisation f).map_base n)))).symm
    · exact SphereWedge.mk_eq_base (hc.2.2 p (e.trans ((realisation f).map_base n)))
    · by_cases hp : stageLoop f n h p = E.base n
      · exact (SphereWedge.mk_eq_base (hc.2.2 p hp)).trans
          (SphereWedge.mk_eq_base (hc.2.2 p' (e.symm.trans hp))).symm
      · rw [hc.2.1 p p' e hp]
  · by_cases hz : z = E.base n
    · exact ⟨SphereWedge.base, hz ▸ (realisation f).map_base n⟩
    · obtain ⟨p, rfl⟩ := hc.1 z hz
      exact ⟨_, hmk p⟩

/-- A spectrum whose later levels are collapses of one loop is a suspended sphere spectrum in the
stable homotopy category. -/
theorem nonempty_sphereSpectrum_iso (hf : IsCollapseLoop f) (hE : ∀ n ≥ n₀, E.IsCollapseStep n)
    (hT : ∀ n ≥ n₀, T2Space (E.space n)) :
    Nonempty (stableEquivalences.Q.obj (sphereSpectrum.shift k) ≅ stableEquivalences.Q.obj E) := by
  have key : ∀ n (h : n₀ ≤ n), ∃ ψ : C(E.space n, (tailSphere k n₀).space n),
      (∀ y, (realisation f).app n (ψ y) = y) ∧ ∀ x, ψ ((realisation f).app n x) = x := fun n h => by
    have := hT n h
    have : CompactSpace ((tailSphere k n₀).space n) :=
      inferInstanceAs (CompactSpace (SphereWedge (k + n) (PLift (n₀ ≤ n))))
    let e := Equiv.ofBijective _ (bijective_realisation hf hE h)
    let H := Continuous.homeoOfEquivCompactToT2 (f := e) ((realisation f).app n).continuous
    exact ⟨⟨H.symm, H.symm.continuous⟩, H.apply_symm_apply, H.symm_apply_apply⟩
  choose ψ hψ hφ using key
  have hm : stableEquivalences (realisation f) :=
    stableEquivalences_of_eventually_inverse _ n₀ ψ hψ hφ
  exact ⟨(asIso (stableEquivalences.Q.map (tailInclusion k n₀))).symm ≪≫
    Localization.Construction.wIso (realisation f) hm⟩

/-- A spectrum without stable homotopy in degree `k` has one class of maps from a spectrum that is
the `k`-fold suspended sphere spectrum in the stable homotopy category. -/
theorem subsingleton_classes_of_sphere_iso {A F : Spectrum} {k : ℕ}
    (i : stableEquivalences.Q.obj (sphereSpectrum.shift k) ≅ stableEquivalences.Q.obj A)
    [Subsingleton (F.StableHomotopyGroup k)] : Subsingleton (HomotopyClasses A F) :=
  ⟨fun u v => (cancel_epi i.hom).1 ((bijective_inducedMap_shiftRepresentative k F).injective
    (Subsingleton.elim (inducedMap (i.hom ≫ u) (k : ℤ) _) (inducedMap (i.hom ≫ v) (k : ℤ) _)))⟩

end Spectrum

end StableHomotopy

end Canon

end
