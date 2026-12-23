/-
Labellings of the edges of a lattice with boundary by simple objects.
-/
import Canon.TensorCat.Simples

/-!
# Labellings of the edges of a lattice with boundary

In the Levin–Wen model with a gapped boundary the edges in the bulk carry the simple objects of a
fusion category `C`, and the edges of the boundary those of a `C`-module category `M`.

## Main definitions

* `Published3.EdgeLabelling C M E W`: the labellings of the bulk edges `E` and the boundary edges
  `W`.
-/

namespace Published3

open CategoryTheory CategoryTheory.Limits TensorCat

universe v u v₂ u₂

/-- The **labellings of the edges** of a lattice with boundary: a simple object of `C` on every bulk
edge, and a simple object of the module category `M` on every boundary edge, both up to isomorphism.

See more: kitaev-kong-models-gapped-boundaries p.7; kitaev-kong-models-gapped-boundaries p.10
Convention: `E` and `W` are the sets of bulk and of boundary edges, and the vectors at the vertices are no part of a labelling. `C` and `M` are any categories with zero morphisms. -/
abbrev EdgeLabelling (C : Type u) [Category.{v} C] [HasZeroMorphisms C] (M : Type u₂)
    [Category.{v₂} M] [HasZeroMorphisms M] (E W : Type*) : Type _ :=
  (E → SimpleClass C) × (W → SimpleClass M)

end Published3
