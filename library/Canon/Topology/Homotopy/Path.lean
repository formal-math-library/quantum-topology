import Mathlib.Topology.Homotopy.Path
import Canon.Topology.Homotopy.Basic

universe u

open unitInterval

namespace Path

variable {X : Type u} [TopologicalSpace X]

/-- A path in `X` in Hatcher's sense, a continuous map `f : I → X` with no endpoints named, seen
as a path from its starting point `f 0` to its ending point `f 1`.

See more: Friedl, Algebraic topology I-VI, §14.1, first Definition; Etingof, Lie groups and Lie
algebras, arXiv:2201.09397.
Catalogue: ht-def-path. -/
def ofMap (f : C(I, X)) : Path (f 0) (f 1) where
  toContinuousMap := f
  source' := rfl
  target' := rfl

@[simp]
lemma coe_ofMap (f : C(I, X)) : ⇑(ofMap f) = f := rfl

@[simp]
lemma ofMap_toContinuousMap (f : C(I, X)) : (ofMap f).toContinuousMap = f := rfl

variable {x y : X}

/-- The path `g` is a *reparametrization* of the path `f`: `g = f ∘ φ` for some continuous map
`φ : I → I` with `φ 0 = 0` and `φ 1 = 1`. No monotonicity of `φ` is required.

See more: Friedl, Algebraic Topology I–VI, §14.1, Definition before Lemma 14.4.
Catalogue: ht-def-reparametrization-of-a-path. -/
def IsReparamOf (g f : Path x y) : Prop :=
  ∃ (φ : I → I) (hφ : Continuous φ) (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1), g = f.reparam φ hφ hφ₀ hφ₁

end Path
