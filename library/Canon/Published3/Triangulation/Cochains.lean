import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Algebra.Module.Submodule.Map

/-!
# Cochains of a triangulation by glued tetrahedra

The tetrahedra of a triangulation are glued along their faces, so that a vertex or an edge of the
triangulation is a class of vertices or edges of the tetrahedra.  A cochain is therefore a function
on the vertices or edges of the tetrahedra that has the same value on glued ones.

## Main definitions

* `Published3.vertexCochains R A g`: the functions on the vertices.
* `Published3.edgeCocycles R A g`: the 1-cocycles, functions on the oriented edges.
* `Published3.vertexCoboundary R A g`: the coboundary of a function on the vertices.
-/

namespace Published3

variable (R A : Type*) [Ring R] [AddCommGroup A] [Module R A] {τ : Type*}
  (g : TetrahedralGluing τ)

/-- The **0-cochains** of a triangulation with coefficients in `A`: the functions on its vertices.
The value at the vertex `a` of the tetrahedron `t` is `c t a`, and glued vertices have the same
value.

See more: gpt-modified-6j-symbols p.27
Convention: the coefficients are a module over a ring `R`; for the integers, any abelian group. -/
def vertexCochains : Submodule R (τ → Fin 4 → A) where
  carrier := {c | ∀ (f : τ × Fin 4) (a : Fin 4), a ≠ f.2 →
    c (g.partner f).1 (g.vertexMap f a) = c f.1 a}
  zero_mem' _ _ _ := rfl
  add_mem' hc hd f a ha := congrArg₂ (· + ·) (hc f a ha) (hd f a ha)
  smul_mem' r _ hc f a ha := congrArg (r • ·) (hc f a ha)

/-- The **1-cocycles** of a triangulation with coefficients in `A`.  A 1-cocycle has a value
`z t a b` on the edge of the tetrahedron `t` that is oriented from its vertex `a` to its vertex `b`.
Opposite orientations have opposite values, the values around each face add up to zero, and glued
edges have the same value.

See more: gpt-modified-6j-symbols p.26
Convention: the coefficients are a module over a ring `R`, for the integers any abelian group; the law `z t a b + z t b c = z t a c` is asked of equal vertices too, and then `z t a a = 0`. -/
def edgeCocycles : Submodule R (τ → Fin 4 → Fin 4 → A) where
  carrier := {z | (∀ t a b c, z t a b + z t b c = z t a c) ∧
    ∀ (f : τ × Fin 4) (a b : Fin 4), a ≠ f.2 → b ≠ f.2 →
      z (g.partner f).1 (g.vertexMap f a) (g.vertexMap f b) = z f.1 a b}
  zero_mem' := ⟨fun _ _ _ _ => add_zero 0, fun _ _ _ _ _ => rfl⟩
  add_mem' hz hw := ⟨fun t a b c => (add_add_add_comm _ _ _ _).trans
      (congrArg₂ (· + ·) (hz.1 t a b c) (hw.1 t a b c)),
    fun f a b ha hb => congrArg₂ (· + ·) (hz.2 f a b ha hb) (hw.2 f a b ha hb)⟩
  smul_mem' r _ hz := ⟨fun t a b c => (smul_add r _ _).symm.trans (congrArg (r • ·) (hz.1 t a b c)),
    fun f a b ha hb => congrArg (r • ·) (hz.2 f a b ha hb)⟩

/-- The **coboundary** of a 0-cochain `c`: the 1-cocycle with the value `c w - c v` on the edge from
the vertex `v` to the vertex `w`.

See more: gpt-modified-6j-symbols p.27 -/
def vertexCoboundary : vertexCochains R A g →ₗ[R] edgeCocycles R A g where
  toFun c := ⟨fun t a b => c.1 t b - c.1 t a, fun _ _ _ _ => sub_add_sub_cancel' _ _ _,
    fun f a b ha hb => congrArg₂ (· - ·) (c.2 f b hb) (c.2 f a ha)⟩
  map_add' _ _ := Subtype.ext (funext₃ fun _ _ _ => add_sub_add_comm _ _ _ _)
  map_smul' r _ := Subtype.ext (funext₃ fun _ _ _ => (smul_sub r _ _).symm)

end Published3
