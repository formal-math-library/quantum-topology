import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.CutSide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap

/-!
# Families of curves that contain a maximal cut system

Both families of curves of an overfull diagram cut the surface into planar pieces, as they contain
maximal cut systems up to the choice of parameters.

## Main definitions

* `Canon.ContainsCutSystem a`: some members of the family `a` have the points of a maximal cut
  system.

## Main results

* `Canon.ContainsCutSystem.of_image`: larger families and images under diffeomorphisms;
* `Canon.ContainsCutSystem.parallel`: parallels in disjoint bands;
* `Canon.ContainsCutSystem.comp_succAbove`: a member bounding a disc may be left out.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {m m' : ℕ}
  {a : Fin m → SimpleClosedCurve (𝓡 2) F}

/-- The points of the curves of a maximal cut system are those of some members of the family. -/
def ContainsCutSystem (a : Fin m → SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ (g : ℕ) (x : CutVertex g F), ∀ i, ∃ j, (a j).range = (x.curve i).range

/-- A system contains itself. -/
theorem CutVertex.containsCutSystem {g : ℕ} (x : CutVertex g F) : ContainsCutSystem x.curve :=
  ⟨g, x, fun i => ⟨i, rfl⟩⟩

/-- A family having the curves of a system among its members contains it. -/
theorem CutVertex.containsCutSystem_of_eq {g : ℕ} (x : CutVertex g F) {e : Fin g → Fin m}
    (h : ∀ i, a (e i) = x.curve i) : ContainsCutSystem a :=
  ⟨g, x, fun i => ⟨e i, by rw [h]⟩⟩

/-- A family having the points of all members of another one. -/
theorem ContainsCutSystem.of_range_eq (h : ContainsCutSystem a)
    {a' : Fin m' → SimpleClosedCurve (𝓡 2) F} (ha : ∀ i, ∃ j, (a' j).range = (a i).range) :
    ContainsCutSystem a' := by
  obtain ⟨g, x, hx⟩ := h
  refine ⟨g, x, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hx i
  obtain ⟨j', hj'⟩ := ha j
  exact ⟨j', hj'.trans hj⟩

/-- The image of a family under a diffeomorphism, or a family containing it. -/
theorem ContainsCutSystem.of_image [IsManifold (𝓡 2) ∞ F] {G : Type} [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] [IsManifold (𝓡 2) ∞ G] (h : ContainsCutSystem a)
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ G) {a' : Fin m' → SimpleClosedCurve (𝓡 2) G}
    (ha : ∀ i, ∃ j, (a' j).range = φ '' (a i).range) : ContainsCutSystem a' := by
  obtain ⟨g, x, hx⟩ := h
  refine ⟨g, x.map φ, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hx i
  obtain ⟨j', hj'⟩ := ha j
  exact ⟨j', by rw [hj', hj, CutVertex.range_map_curve]⟩

/-- Parallels of the members in disjoint bands contain a system as well. -/
theorem ContainsCutSystem.parallel [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) {e : Fin m → ℝ × ℝ → F}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (h : ContainsCutSystem fun i => (he i).parallel 0) (r : Fin m → ℝ) :
    ContainsCutSystem fun i => (he i).parallel (r i) := by
  classical
  suffices ∀ s : Finset (Fin m),
      ContainsCutSystem fun i => (he i).parallel (if i ∈ s then r i else 0) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert j s hj ih =>
    obtain ⟨ψ, hψ, hmove⟩ := exists_isIsotopicToIdIn_parallel o
      (he j).isLocalDiffeomorph.isOpen_range (he j) subset_rfl 0 (r j)
    obtain ⟨Φ, -, -, -, hΦ, -⟩ := id hψ
    refine ih.of_image (Φ 1) fun i => ⟨i, ?_⟩
    rw [hΦ]
    show _ = ψ '' range _
    rw [← range_comp]
    refine congrArg range (funext fun t => ?_)
    rcases eq_or_ne i j with rfl | hij
    · simp only [if_neg hj, Finset.mem_insert, true_or, if_true]
      exact (hmove t).symm
    · simp only [Finset.mem_insert, hij, false_or]
      exact (hψ.apply_of_notMem fun hmem =>
        disjoint_left.1 (hd hij) ⟨(t, _), rfl⟩ hmem).symm

/-- A member bounding a disc is no curve of the system. -/
theorem ContainsCutSystem.comp_succAbove [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) {a : Fin (m + 1) → SimpleClosedCurve (𝓡 2) F}
    (h : ContainsCutSystem a) {j : Fin (m + 1)} (hd : (a j).BoundsDisc) :
    ContainsCutSystem (a ∘ j.succAbove) := by
  obtain ⟨g, x, hx⟩ := h
  refine ⟨g, x, fun i => ?_⟩
  obtain ⟨j', hj'⟩ := hx i
  obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq (x := j') (y := j) fun he => by
    subst he
    obtain ⟨f, hf, hfr⟩ := hd
    exact IsCutSystem.not_boundsDisc o x.isCutSystem i ⟨f, hf, hfr.trans hj'⟩
  exact ⟨q, hj'⟩

end Canon

end
