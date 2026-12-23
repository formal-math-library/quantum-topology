import Canon.Topology.VectorBundle.Constructions
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# The affine charts of projective space

The points of `n`-dimensional projective space with a nonzero `i`-th homogeneous coordinate form an
open set that is a copy of `Kⁿ`. These `n + 1` copies cover the space. Over the real or the complex
numbers they are the standard charts of the manifold.

## Main definitions

* `Published3.affineChart i`: the `i`-th affine chart.
-/

open Topology
open scoped LinearAlgebra.Projectivization

namespace Published3

variable {K : Type*} [DivisionRing K] {n : ℕ}

/-- A vector with an entry `1` is not zero. -/
theorem insertNth_one_ne_zero (i : Fin (n + 1)) (y : Fin n → K) :
    (i.insertNth 1 y : Fin (n + 1) → K) ≠ 0 := fun h =>
  one_ne_zero (α := K) (by simpa using congrFun h i)

/-- The homogeneous coordinates `Projectivization.rep` of a point are proportional to the given
ones. -/
theorem exists_rep_mk_eq {x : Fin (n + 1) → K} (hx : x ≠ 0) :
    ∃ a ≠ 0, ∀ k, (Projectivization.mk K x hx).rep k = a * x k := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  exact ⟨a, a.ne_zero, fun k => (congrFun ha k).symm⟩

/-- Whether a homogeneous coordinate of a point is zero does not depend on their choice. -/
theorem rep_mk_ne_zero_iff {x : Fin (n + 1) → K} (hx : x ≠ 0) {i : Fin (n + 1)} :
    (Projectivization.mk K x hx).rep i ≠ 0 ↔ x i ≠ 0 := by
  obtain ⟨a, ha, h⟩ := exists_rep_mk_eq hx
  simp [h, ha]

variable [TopologicalSpace K]

/-- Projective space is a quotient of the space of nonzero vectors. -/
theorem isQuotientMap_projectivization_mk : IsQuotientMap fun x : {x : Fin (n + 1) → K // x ≠ 0} =>
    Projectivization.mk K x.1 x.2 :=
  isQuotientMap_quotient_mk'

/-- The points whose `i`-th homogeneous coordinate is not zero form an open set. -/
theorem isOpen_rep_ne_zero [T1Space K] (i : Fin (n + 1)) :
    IsOpen {p : ℙ K (Fin (n + 1) → K) | p.rep i ≠ 0} := by
  refine isQuotientMap_projectivization_mk.isOpen_preimage.1 ?_
  simp only [Set.preimage_ofPred_eq, rep_mk_ne_zero_iff]
  exact isOpen_compl_singleton.preimage ((continuous_apply i).comp continuous_subtype_val)

/-- The **`i`-th standard affine chart** of the `n`-dimensional projective space over `K`. Its
domain is the open set of the points `[x₀ : … : xₙ]` with `xᵢ ≠ 0`, which it maps homeomorphically
onto `Kⁿ`. The coordinates of such a point are the `n` quotients `xᵢ⁻¹ xₖ` with `k ≠ i`, in the
order of the indices `k`. The inverse map sends a vector `y` of `Kⁿ` to the point
`[y₀ : … : yᵢ₋₁ : 1 : yᵢ : … : yₙ₋₁]`.

See more: standard notion (Nicolaescu, Lectures on the Geometry of Manifolds (version of 24 May 2025), Examples
1.2.18 and 1.2.19; Poonen, Lectures on rational points on curves)
Convention: scalars act on the left if `K` is not commutative. -/
noncomputable def affineChart [IsTopologicalDivisionRing K] [T1Space K] (i : Fin (n + 1)) :
    OpenPartialHomeomorph (ℙ K (Fin (n + 1) → K)) (Fin n → K) where
  toFun p k := (p.rep i)⁻¹ * p.rep (i.succAbove k)
  invFun y := .mk K (i.insertNth 1 y) (insertNth_one_ne_zero i y)
  source := {p | p.rep i ≠ 0}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' y _ := (rep_mk_ne_zero_iff _).2 (by simp)
  left_inv' p hp := by
    refine ((Projectivization.mk_eq_mk_iff' K _ _ _ p.rep_nonzero).2
      ⟨(p.rep i)⁻¹, funext fun k => ?_⟩).trans p.mk_rep
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simpa using inv_mul_cancel₀ hp
    · simp
  right_inv' y _ := by
    obtain ⟨a, ha, h⟩ := exists_rep_mk_eq (insertNth_one_ne_zero i y)
    ext k
    simp [h, ha]
  open_source := isOpen_rep_ne_zero i
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (isQuotientMap_projectivization_mk.continuousOn_isOpen_iff (isOpen_rep_ne_zero i)).2
      (continuousOn_pi.2 fun k => ?_)
    have h (j : Fin (n + 1)) : Continuous fun x : {x : Fin (n + 1) → K // x ≠ 0} => x.1 j :=
      (continuous_apply j).comp continuous_subtype_val
    refine (((h i).continuousOn.inv₀ fun x hx => (rep_mk_ne_zero_iff x.2).1 hx).mul
      (h (i.succAbove k)).continuousOn).congr fun x _ => ?_
    obtain ⟨a, ha, h⟩ := exists_rep_mk_eq x.2
    simp [h, ha, mul_assoc]
  continuousOn_invFun := (isQuotientMap_projectivization_mk.continuous.comp
    ((continuous_const.finInsertNth i continuous_id).subtype_mk
      (insertNth_one_ne_zero i))).continuousOn

end Published3
