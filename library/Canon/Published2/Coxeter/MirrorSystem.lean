import Canon.Lemmas.Links2.Coxeter.ReflectionOrder

/-!
# Mirrors that meet at submultiples of `π`

Let `V` be a real vector space with a symmetric bilinear form `B`, for instance a Euclidean space or
Minkowski space.  A vector `e` with `B(e, e) = 1` is a unit normal of the mirror `e^⊥`, and defines
the reflection `v ↦ v - 2 B(e, v) e` in it.  A Coxeter polyhedron is bounded by mirrors that meet at
angles `π/m`, or do not meet; the reflections in them define a representation of a Coxeter group.

## Main definitions

* `Published2.Coxeter.openChamber B e`: the open chamber of the mirrors with normals `e_s`.
* `Published2.Coxeter.IsMirrorSystem B M e`: the mirrors with normals `e_s` meet at the angles that
  a Coxeter matrix `M` prescribes.
* `Published2.Coxeter.IsMirrorSystem.reflectionRepresentation`: the representation of the Coxeter
  group of `M` by the reflections in the mirrors.
-/

namespace Published2.Coxeter

open LinearMap (BilinForm)

variable {V S : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **open chamber** of a family of mirrors `e_s^⊥`, `s ∈ S`: the set of the vectors `v` on the
positive side of every mirror, that is with `B(e_s, v) > 0` for all `s`.

See more: standard textbooks -/
def openChamber (B : BilinForm ℝ V) (e : S → V) : Set V := {v | ∀ s, 0 < B (e s) v}

/-- The vectors `e_s`, `s ∈ S`, have the **Gram matrix of a Coxeter polyhedron** with Coxeter matrix
`(m_st)`, for a symmetric bilinear form `B`: the mirrors of `s` and `t` meet at the angle `π/m_st`,
that is `B(e_s, e_t) = -cos(π/m_st)`, if `m_st` is finite, and are parallel or ultraparallel, that
is `B(e_s, e_t) ≤ -1`, if `m_st` is infinite.  As `m_ss = 1`, the `e_s` are unit vectors.

See more: standard textbooks
Convention: an infinite `m_st` is the entry `0` of the Coxeter matrix; the chamber of the mirrors may be empty, that of a polyhedron is not. -/
structure IsMirrorSystem (B : BilinForm ℝ V) (M : CoxeterMatrix S) (e : S → V) : Prop where
  isSymm : B.IsSymm
  apply_of_finite (s t : S) : M s t ≠ 0 → B (e s) (e t) = -Real.cos (Real.pi / M s t)
  apply_of_infinite (s t : S) : M s t = 0 → B (e s) (e t) ≤ -1

namespace IsMirrorSystem

variable {B : BilinForm ℝ V} {M : CoxeterMatrix S} {e : S → V} {W : Type*} [Group W]

/-- The reflections in the mirrors of a Coxeter polyhedron satisfy the Coxeter relations. -/
private theorem isLiftable (h : IsMirrorSystem B M e) :
    M.IsLiftable fun s => Module.preReflection (e s) ((2 : ℝ) • B (e s)) := by
  have h1 (s : S) : ((2 : ℝ) • B (e s)) (e s) = 2 := by simp [h.apply_of_finite s s]
  intro s t
  rcases eq_or_ne s t with rfl | hst
  · rw [M.diagonal, pow_one]
    exact LinearMap.ext (Module.involutive_preReflection (h1 s))
  rcases eq_or_ne (M s t) 0 with h0 | h0
  · rw [h0, pow_zero]
  · refine preReflection_mul_preReflection_pow h0 hst (h1 s) (h1 t) ?_ ?_
    · simp [h.apply_of_finite s t h0]
    · simp [h.apply_of_finite t s (M.symmetric s t ▸ h0), M.symmetric t s]

/-- The **reflection representation** of the Coxeter group of a Coxeter polyhedron: the generator
`s` acts as the reflection `v ↦ v - 2 B(e_s, v) e_s` in the mirror `e_s^⊥`.

See more: standard textbooks -/
def reflectionRepresentation (h : IsMirrorSystem B M e) (cs : CoxeterSystem M W) :
    Representation ℝ W V :=
  cs.lift ⟨fun s => Module.preReflection (e s) ((2 : ℝ) • B (e s)), h.isLiftable⟩

end IsMirrorSystem

end Published2.Coxeter
