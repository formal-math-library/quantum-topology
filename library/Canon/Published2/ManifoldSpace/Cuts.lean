import Canon.Published2.ManifoldSpace.Space
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Spaces of submanifolds with cuts

A submanifold that is long in one direction of a euclidean space can be cut at the regular levels of
the height in this direction. The submanifolds with a chain of such levels form a simplicial space,
the nerve of the topological poset of the submanifolds with a regular level. It stands between the
space of long submanifolds and the classifying space of the cobordism category. The smooth families
over extended simplices are in `Published2.LongManifold.longCuts`.

## Main definitions

* `Published2.ManifoldSpace.regularAt d U ξ h B`: the submanifolds for which the levels in `B` of
  the height `h` are regular.
* `Published2.ManifoldSpace.CutFamily G h p P`: the continuous families over `P` of submanifolds
  with `p + 1` cuts.
* `Published2.ManifoldSpace.cuts G h`: the simplicial space of submanifolds with cuts.
-/

universe u v

namespace Published2.ManifoldSpace

open CategoryTheory Opposite Set HigherBord

variable {V : Type u} {Y : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y]
  {n : ℕ∞} {d : ℕ} {U : Set V} {ξ : Y → Submodule ℝ V}

/-- The `d`-dimensional submanifolds of `U` with a `ξ`-structure, closed in `U`, for which all
levels in the set `B` are **regular levels** of the height `h`, a linear function: at each point of
the manifold whose height belongs to `B`, the height maps the tangent space onto the line. A level
that is not attained is regular.

For the first coordinate `h` of `ℝ^N` the part `confined n d 1 ξ ⊓ subspace n d univ ξ S` of the
space of submanifolds, with `S = regularAt d univ ξ h B`, is the space of the long manifolds with
the regular levels `B`.

See more: schommer-pries-invertible-tft p.48
Convention: a manifold with its structure is the graph of the structure; the levels form a set B, in place of the single level of the source, whose subspaces are intersected. -/
def regularAt (d : ℕ) (U : Set V) (ξ : Y → Submodule ℝ V) (h : V →ₗ[ℝ] ℝ) (B : Set ℝ) :
    Set (Set (V × Y)) :=
  {W | IsStructuredFamily ⊤ d U ξ (fun _ : Unit => W) ∧
    ∀ z ∈ W, h z.1 ∈ B → IsSubmersiveOnAt d (Prod.fst '' W) h ⊤ z.1}

/-- A **continuous family of submanifolds with `p + 1` cuts**: a continuous family of submanifolds
of `U` with structure, which belongs to the subspace `G`, with continuous functions
`cut 0 ≤ ⋯ ≤ cut p` of the parameter whose values are regular levels of the height `h` on the member
at the parameter. Any two of the functions agree on an open set of parameters.

See more: gmtw-homotopy-type-cobordism p.16
Convention: these are the chains of p + 1 elements in the source's poset of families with a regular level; the source's families are smooth, over manifolds and without structure, these are continuous, over any space; its manifolds are proper over the height, as those of `confined n d 1 ξ` are. -/
@[ext]
structure CutFamily (G : Subfunctor (structuredFamilies n d U ξ)) (h : V →ₗ[ℝ] ℝ) (p : ℕ) (P : Type)
    [TopologicalSpace P] extends StructuredFamily n d U ξ P where
  /-- The members belong to the subspace. -/
  mem : toStructuredFamily ∈ G.obj (op (TopCat.of P))
  /-- The levels of the cuts. -/
  cut : Fin (p + 1) → P → ℝ
  /-- The levels vary continuously. -/
  continuous_cut (i : Fin (p + 1)) : Continuous (cut i)
  /-- The levels are ordered. -/
  monotone_cut : Monotone cut
  /-- Two levels agree on an open set of parameters. -/
  isOpen_cut_eq (i j : Fin (p + 1)) : IsOpen {s | cut i s = cut j s}
  /-- The levels are regular. -/
  mem_regularAt (s : P) : member s ∈ regularAt d U ξ h (range fun i => cut i s)

/-- The **simplicial space of submanifolds with cuts**, for the submanifolds in a subspace `G`: its
`p`-th space consists of the submanifolds with `p + 1` cuts, and its simplicial operators select
cuts. It is the nerve of the poset of the submanifolds with a regular level.

See more: gmtw-homotopy-type-cobordism p.16
Convention: a space is the presheaf of its continuous families. -/
def cuts (G : Subfunctor (structuredFamilies n d U ξ)) (h : V →ₗ[ℝ] ℝ) :
    SimplicialObject (TopCat.{0}ᵒᵖ ⥤ Type (max u v)) where
  obj p :=
    { obj := fun P => CutFamily G h p.unop.len P.unop
      map := fun f => ↾fun W =>
        { (structuredFamilies n d U ξ).map f W.toStructuredFamily with
          mem := G.map f W.mem
          cut := fun i s => W.cut i (f.unop s)
          continuous_cut := fun i => (W.continuous_cut i).comp f.unop.hom.continuous
          monotone_cut := fun _ _ hij s => W.monotone_cut hij (f.unop s)
          isOpen_cut_eq := fun i j => (W.isOpen_cut_eq i j).preimage f.unop.hom.continuous
          mem_regularAt := fun s => W.mem_regularAt (f.unop s) } }
  map g :=
    { app := fun P => ↾fun W =>
        { W with
          cut := fun i => W.cut (g.unop.toOrderHom i)
          continuous_cut := fun i => W.continuous_cut (g.unop.toOrderHom i)
          monotone_cut := W.monotone_cut.comp g.unop.toOrderHom.monotone
          isOpen_cut_eq := fun i j => W.isOpen_cut_eq (g.unop.toOrderHom i) (g.unop.toOrderHom j)
          mem_regularAt := fun s => ⟨(W.mem_regularAt s).1, fun z hz ⟨i, hi⟩ =>
            (W.mem_regularAt s).2 z hz ⟨_, hi⟩⟩ } }

end Published2.ManifoldSpace
