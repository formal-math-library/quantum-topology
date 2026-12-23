import Canon.Lemmas.Links2.ManifoldSpace.Planes
import Canon.Published2.ManifoldSpace.Planes
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Tests for affine planes with constant structure

* The points of an affine plane form the affine subspace through `v` with the direction `ξ y`, the
  preimage of a point of the quotient by `ξ y`. So the planes are the points of the bundle of these
  quotients.
* Planes that depend continuously on their direction and a point on them form a continuous family,
  and a plane may move off to infinity and vanish.
* The line of height one and the empty manifold belong to the affine planes, a parabola and a line
  with two values of the structure do not.
-/

namespace Published2.ManifoldSpace.PlanesSanity

open CategoryTheory Opposite Set Filter HigherBord
open scoped Topology

section Algebra

variable {V Y : Type*} [AddCommGroup V] [Module ℝ V] (ξ : Y → Submodule ℝ V)

/-- The underlying manifold is the affine subspace through `v` with the direction `ξ y`. -/
theorem image_fst_affinePlane (y : Y) (v : V) :
    Prod.fst '' affinePlane ξ y v = AffineSubspace.mk' v (ξ y) := by
  ext x
  simp [affinePlane, AffineSubspace.mem_mk']

/-- The plane is the preimage of the class of `v` in the quotient by `ξ y`. -/
theorem affinePlane_eq (y : Y) (v : V) :
    affinePlane ξ y v = ((ξ y).mkQ ⁻¹' {(ξ y).mkQ v}) ×ˢ {y} := by
  ext z
  simp [affinePlane, Submodule.Quotient.eq]

/-- Two planes agree exactly when they belong to the same point of the bundle of quotients. -/
theorem affinePlane_eq_affinePlane_iff {y y' : Y} {v v' : V} :
    affinePlane ξ y v = affinePlane ξ y' v' ↔ y = y' ∧ v - v' ∈ ξ y := by
  constructor
  · intro h
    obtain ⟨h1, rfl⟩ : (v, y) ∈ affinePlane ξ y' v' := h ▸ ⟨by simp, rfl⟩
    exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h⟩
    ext z
    have h1 : z.1 - v' = z.1 - v + (v - v') := by abel
    simp only [affinePlane, mem_ofPred_eq, h1, (ξ y).add_mem_iff_left h]

end Algebra

section Topology

variable {V Y : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace Y] {d : ℕ}

/-- All affine planes together are a continuous family over the pairs of a direction, which comes
from a point `y`, and a point of the plane. -/
theorem exists_member_eq {g : Y → RealGrassmannian d V} (hg : Continuous g) (n : ℕ∞) :
    ∃ W ∈ (subspace n d univ (fun y => (g y).toSubmodule)
      (affinePlanes fun y => (g y).toSubmodule)).obj (op (TopCat.of (Y × V))),
        ∀ p, StructuredFamily.member W p = affinePlane (fun y => (g y).toSubmodule) p.1 p.2 := by
  have h := isStructuredFamily_affinePlane (v := fun p : Y × V => p.2) hg isOpen_univ
    continuousOn_fst continuousOn_snd (by simp) n
  simp only [mem_univ, true_and, ofPred_mem_eq] at h
  exact ⟨⟨_, h⟩, fun p => .inr ⟨p, rfl⟩, fun _ => rfl⟩

/-- A plane may move off to infinity, where it vanishes. -/
theorem exists_member_zero_eq_empty (R : RealGrassmannian d V) {e : V} (he : e ∉ R.toSubmodule)
    (n : ℕ∞) : ∃ W ∈ (subspace n d univ (fun _ : Unit => R.toSubmodule)
      (affinePlanes fun _ => R.toSubmodule)).obj (op (TopCat.of ℝ)),
        StructuredFamily.member W (0 : ℝ) = ∅ ∧ ∀ t : ℝ, t ≠ 0 →
          StructuredFamily.member W t = affinePlane (fun _ => R.toSubmodule) () (t⁻¹ • e) := by
  have h := isStructuredFamily_affinePlane (g := fun _ : Unit => R) (y := fun _ => ())
    (v := fun t : ℝ => t⁻¹ • e) continuous_const (isOpen_compl_singleton (x := 0))
      continuousOn_const (continuousOn_inv₀.smul continuousOn_const) ?_ n
  · refine ⟨⟨_, h⟩, fun t : ℝ => ?_, by simp, fun t ht => by simp [ht]⟩
    obtain rfl | ht := eq_or_ne t 0
    · exact .inl (by simp)
    · exact .inr ⟨((), t⁻¹ • e), by simp [ht]⟩
  · intro t ht
    obtain rfl : t = 0 := by simpa using ht
    simp only [map_smul, norm_smul]
    exact tendsto_norm_inv_nhdsNE_zero_atTop.atTop_mul_const
      (norm_pos_iff.2 fun h => he ((mem_toSubmodule_iff R).2 h))

end Topology

/-- The line of height one is an affine plane. -/
theorem line_mem_affinePlanes : {z : (ℝ × ℝ) × Unit | z.1.2 = 1} ∈
    affinePlanes fun _ => (LinearMap.snd ℝ ℝ ℝ).ker := by
  refine .inr ⟨((), (0, 1)), ?_⟩
  ext z
  simp [affinePlane, sub_eq_zero]

/-- The empty manifold belongs to the affine planes. -/
theorem empty_mem_affinePlanes : ∅ ∈ affinePlanes fun _ : Unit => (⊤ : Submodule ℝ ℝ) :=
  .inl rfl

/-- A parabola is no affine plane. -/
theorem parabola_notMem_affinePlanes (ξ : Unit → Submodule ℝ (ℝ × ℝ)) :
    {z : (ℝ × ℝ) × Unit | z.1.2 = z.1.1 ^ 2} ∉ affinePlanes ξ := by
  rintro (h | ⟨⟨_, v⟩, h⟩)
  · exact (h ▸ (by simp : ((0, 0), ()) ∈ {z : (ℝ × ℝ) × Unit | z.1.2 = z.1.1 ^ 2}) :
      ((0, 0), ()) ∈ (∅ : Set ((ℝ × ℝ) × Unit)))
  · have h1 (x y : ℝ) : (x, y) - v ∈ ξ () ↔ y = x ^ 2 := by
      simpa [affinePlane] using Set.ext_iff.1 h ((x, y), ())
    have h2 := (ξ ()).sub_mem ((ξ ()).add_mem ((h1 1 1).2 (by simp)) ((h1 (-1) 1).2 (by simp)))
      ((h1 0 0).2 (by simp))
    have h3 : (1, 1) - v + ((-1, 1) - v) - ((0, 0) - v) = (0, 2) - v := by
      ext <;> simp <;> ring
    rw [h3, h1] at h2
    norm_num at h2

/-- A line with two values of the structure is no affine plane with constant structure. -/
theorem graph_notMem_affinePlanes (ξ : Bool → Submodule ℝ ℝ) :
    {z : ℝ × Bool | z.2 = decide (0 < z.1)} ∉ affinePlanes ξ := by
  have h1 : (0, false) ∈ {z : ℝ × Bool | z.2 = decide (0 < z.1)} := by simp
  have h2 : (1, true) ∈ {z : ℝ × Bool | z.2 = decide (0 < z.1)} := by simp
  rintro (h | ⟨p, h⟩)
  · rw [h] at h1
    exact h1
  · rw [← h] at h1 h2
    exact Bool.false_ne_true (h1.2.trans h2.2.symm)

end Published2.ManifoldSpace.PlanesSanity
