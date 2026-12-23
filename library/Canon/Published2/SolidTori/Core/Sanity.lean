/-
Tests for the core circles of solid tori and the complement of the cores.
-/
import Canon.Published2.SolidTori.Core
import Canon.Knot.Complement
import Canon.Knot.Peripheral
import Canon.Knot.Tube
import Canon.Lemmas.Links2.SolidTori.Revolution
import Canon.Manifold3.SolidTorusCore

/-!
# Tests for cores of solid tori

The example is a pair of solid tori of revolution in three-space, one above the other: the
complement of their cores is the complement of two circles.  The definitions agree with the
library's tubular neighbourhoods: the core of a tube of a knot is the knot, and the complement of
the cores of a tube of a smooth link is the complement of the link.
-/

namespace Published2.SolidTori.CoreSanity

open Metric Topology
open scoped Manifold ContDiff

/-- The core of the solid torus of revolution is the circle of radius `2` about the axis at its
height. -/
theorem core_revolution (s : ℝ) : core (revolution s) = {y | ‖y.1‖ = 2 ∧ y.2 = s} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [norm_revolution_fst]
      simp
    · simp [revolution]
  · rintro ⟨h1, h2⟩
    have h0 : ‖y.1 / 2‖ = 1 := by
      rw [norm_div, h1]
      norm_num
    refine ⟨⟨y.1 / 2, mem_sphere_zero_iff_norm.2 h0⟩, Prod.ext ?_ ?_⟩
    · simp [revolution, mul_div_cancel₀]
    · simp [revolution, h2]

/-- The complement of the cores of the two solid tori of revolution is the complement of two
circles. -/
theorem mem_coresComplement_pair (y : ℂ × ℝ) :
    y ∈ coresComplement revolutionPair ↔ ¬ (‖y.1‖ = 2 ∧ (y.2 = 0 ∨ y.2 = 3)) := by
  rw [coresComplement, Set.mem_compl_iff, Set.mem_iUnion, Bool.exists_bool]
  simp only [revolutionPair, core_revolution, Set.mem_ofPred_eq]
  simp
  tauto

/-- A point of an embedded solid torus lies on the core exactly when its disc coordinate is zero. -/
theorem mem_core_iff {X : Type*} {f : Circle × closedBall (0 : ℂ) 1 → X}
    (hf : Function.Injective f) (p : Circle × closedBall (0 : ℂ) 1) : f p ∈ core f ↔ p.2 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    exact (congrArg Prod.snd (hf hz)).symm
  · intro h
    exact ⟨p.1, congrArg f (Prod.ext rfl h.symm)⟩

/-- An embedded solid torus is not its own core. -/
theorem core_ne_range {X : Type*} {f : Circle × closedBall (0 : ℂ) 1 → X}
    (hf : Function.Injective f) : core f ≠ Set.range f := fun h =>
  one_ne_zero (α := ℂ) (congrArg Subtype.val ((mem_core_iff hf (1, 1)).1 (h ▸ ⟨_, rfl⟩)))

/-- The core of an embedded solid torus is a core of its image in the library's sense. -/
theorem isSolidTorusCore_core {X : Type*} [TopologicalSpace X]
    {f : Circle × closedBall (0 : ℂ) 1 → X} (hf : IsEmbedding f) :
    Manifold3.IsSolidTorusCore (Set.range f) (core f) := by
  refine ⟨hf.toHomeomorph.symm.trans (Homeomorph.prodComm _ _), ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨hf.toHomeomorph (z, 0), ?_, rfl⟩
    simp
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, rfl⟩ := hf.toHomeomorph.surjective y
    exact (mem_core_iff hf.injective p).2 (Subtype.ext (by simpa using hy))

/-- The core of a tube of a knot `K`, in the library's sense, is `K`, and the complement of the core
is the complement of the knot. -/
theorem core_of_isTube {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (h : Knot.IsTube K ν) :
    core ν = K ∧ coresComplement (fun _ : Unit => ν) = Kᶜ := by
  have hK : core ν = K := by
    rw [← h.2.1]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (mem_core_iff h.1.injective p).2 (Subtype.ext hp)
  refine ⟨hK, ?_⟩
  rw [coresComplement, Set.iUnion_const, hK]

/-- For a tube of a smooth link, read as a family of maps of solid tori, the complement of the cores
is the complement of the link. -/
theorem coresComplement_tube {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) :
    coresComplement (fun i (p : Circle × closedBall (0 : ℂ) 1) => T i (Complex.arg p.1, p.2)) =
      (L.complement : Set M) := by
  ext x
  rw [SetLike.mem_coe, L.mem_complement, coresComplement, Set.mem_compl_iff, Set.mem_iUnion]
  simp only [core, Set.mem_range, not_exists]
  refine forall_congr' fun i => ⟨fun h t ht => h (Circle.exp t) ?_, fun h z hz => ?_⟩
  · rw [← ht]
    show T i (Complex.arg (Circle.exp t), 0) = L i t
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [T.core, hm]
    exact (L.periodic i).int_mul m t
  · exact h _ ((T.core i _).symm.trans hz)

/-- The complement of the cores of finitely many solid tori in a Hausdorff space is open. -/
theorem isOpen_coresComplement {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    {ν : ι → Circle × closedBall (0 : ℂ) 1 → X} (h : ∀ i, Continuous (ν i)) :
    IsOpen (coresComplement ν) := by
  refine (isClosed_iUnion_of_finite fun i => ?_).isOpen_compl
  exact (isCompact_range ((h i).comp (by fun_prop))).isClosed

end Published2.SolidTori.CoreSanity
