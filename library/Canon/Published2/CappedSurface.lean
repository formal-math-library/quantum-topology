import Mathlib.Analysis.Complex.Circle

/-!
# Capping the boundary circles of a surface

A surface `Σ` whose boundary circles are parametrised by the unit circle is closed up by gluing a
disc to each of them. This file defines the surface so obtained and the inclusion of `Σ` in it.

## Main definitions

* `Published2.CappedSurface ψ`: the surface with a disc glued on along each circle `ψ a`.
* `Published2.CappedSurface.inclusion ψ`: the inclusion of the surface in the capped one.
-/

namespace Published2

open Metric

variable {A S : Type*} [TopologicalSpace S]

/-- The points that are identified in a capped surface: the point `ψ a z` of the surface and the
point `z` of the boundary of the disc with the label `a`. -/
abbrev CappedSurface.Rel (ψ : A → C(Circle, S)) (x y : S ⊕ (_ : A) × closedBall (0 : ℂ) 1) : Prop :=
  ∃ a z, x = .inl (ψ a z) ∧ y = .inr ⟨a, z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩

/-- The **capped surface** `Σ̂` of a surface `Σ` (the space `S`) with boundary circles parametrised
by the maps `ψ a : S¹ → Σ`: for each of these circles a copy of the closed unit disc `D` of the
complex plane is glued to `Σ`. It is the quotient of the disjoint union of `Σ` and the discs in
which the point `z` of the boundary of the disc with the label `a` is identified with `ψ a z`.

See more: kirillov-string-net-turaev-viro p.20
Convention: the source's parametrisation of a boundary circle by `S¹` is the inverse of `ψ a`; the construction makes sense for every space and every family of loops in it. -/
def CappedSurface (ψ : A → C(Circle, S)) : Type _ :=
  Quot (CappedSurface.Rel ψ)

namespace CappedSurface

variable (ψ : A → C(Circle, S))

instance : TopologicalSpace (CappedSurface ψ) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The **inclusion** of the surface `Σ` in its capped surface `Σ̂`, a continuous map.

See more: kirillov-string-net-turaev-viro p.20 -/
def inclusion : C(S, CappedSurface ψ) where
  toFun x := Quot.mk (Rel ψ) (.inl x)
  continuous_toFun := continuous_quot_mk.comp continuous_inl

end CappedSurface

end Published2
