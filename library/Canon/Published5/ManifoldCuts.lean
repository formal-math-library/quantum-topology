import Canon.CobordismProgram.Realisation
import Canon.Published5.ManifoldStabilisation
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Long manifolds with cuts

A long manifold, closed in `ℝ × (-1, 1)^q`, is cut into bordisms by the levels of its first
coordinate that are no critical values. The long manifolds with `p + 1` such levels form the
space of `p`-simplices of a simplicial space, the nerve of a topological poset, which is a model
of the nerve of the cobordism category: two consecutive levels bound a bordism.

## Main definitions

* `Published5.CutManifold F E d q p`: the long manifolds in `ℝ × (-1, 1)^q` with `p + 1` cuts.
* `Published5.cutSets F E d q`: the simplicial space that they form.
* `Published5.cutsSeq F E d`: the realisations of these simplicial spaces, as a sequence under
  stabilisation.
-/

open Bundle CategoryTheory CobordismProgram HigherBord Set

noncomputable section

namespace Published5

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ}

/-- The level `a` is no critical value of the first coordinate on the long manifold `M`: at each
point of `M` with first coordinate `a` some tangent vector has a first coordinate other than
zero. -/
def IsRegularLevel {q : ℕ} (M : longManifolds F E d (1 + q) 1) (a : ℝ) : Prop :=
  ∀ x ∈ M.1.manifold.1, x 0 = a → ∃ v ∈ tangentSpace M.1.manifold.1 x, v 0 ≠ 0

/-- Regular levels stay regular under stabilisation. -/
theorem IsRegularLevel.stabiliseLong {q : ℕ} {M : longManifolds F E d (1 + q) 1} {a : ℝ}
    (h : IsRegularLevel M a) :
    IsRegularLevel (q := q + 1) (stabiliseLong F E d (1 + q) 1 M) a := by
  have h0 (x : EuclideanSpace ℝ (Fin (1 + q))) : addLast (1 + q) x 0 = x 0 :=
    addLast_castSucc (1 + q) x 0
  rintro _ ⟨x, hx, rfl⟩ hxa
  obtain ⟨v, hv, hv0⟩ := h x hx ((h0 x).symm.trans hxa)
  refine ⟨addLast (1 + q) v, ?_, (h0 v).trans_ne hv0⟩
  exact (tangentSpace_image M.1.manifold.2.2.2 _ (dropLast_addLast _).injective hx).ge
    (Submodule.mem_map_of_mem hv)

variable (F E d)

/-- The **long manifolds with `p + 1` cuts**: a long manifold with an `E`-structure, closed in
`ℝ × (-1, 1)^q`, and real numbers `a_0 ≤ ⋯ ≤ a_p`, none of them a critical value of the first
coordinate on the manifold.

See more: bokstedt-madsen-cobordism-category-waldhausen p.3
See more: bokstedt-madsen-cobordism-category-waldhausen p.9
Convention: one direction of cutting, k = 1 in the source; the manifolds carry a bundle map to E; a point of the manifold is critical when all tangent vectors there have first coordinate zero. -/
@[ext]
structure CutManifold (q p : ℕ) where
  /-- The long manifold. -/
  manifold : longManifolds F E d (1 + q) 1
  /-- The levels of the first coordinate at which it is cut. -/
  level : Fin (p + 1) → ℝ
  /-- The levels increase weakly. -/
  monotone_level : Monotone level
  /-- No level is a critical value. -/
  isRegularLevel_level (i : Fin (p + 1)) : IsRegularLevel manifold (level i)

variable {F E d}

namespace CutManifold

variable {q p m : ℕ}

/-- The topology of a subspace of `ψ_E(1+q, 1) × ℝ^(p+1)`. -/
instance : TopologicalSpace (CutManifold F E d q p) :=
  .induced (fun x => (x.manifold, x.level)) inferInstance

theorem continuous_manifold_level :
    Continuous fun x : CutManifold F E d q p => (x.manifold, x.level) :=
  continuous_induced_dom

theorem continuous_manifold : Continuous (manifold : CutManifold F E d q p → _) :=
  continuous_manifold_level.fst

theorem continuous_level : Continuous (level : CutManifold F E d q p → _) :=
  continuous_manifold_level.snd

/-- The same long manifold with the levels composed with a monotone map. -/
def reindex (f : Fin (p + 1) →o Fin (m + 1)) (x : CutManifold F E d q m) :
    CutManifold F E d q p where
  manifold := x.manifold
  level := x.level ∘ f
  monotone_level := x.monotone_level.comp f.monotone
  isRegularLevel_level _ := x.isRegularLevel_level _

theorem continuous_reindex (f : Fin (p + 1) →o Fin (m + 1)) :
    Continuous (reindex f : CutManifold F E d q m → CutManifold F E d q p) :=
  continuous_induced_rng.2 (continuous_manifold.prodMk
    ((Pi.continuous_precomp (f : Fin (p + 1) → Fin (m + 1))).comp continuous_level))

/-- The long manifold in one more dimension, with the same cuts. -/
def stabilise (x : CutManifold F E d q p) : CutManifold F E d (q + 1) p where
  manifold := stabiliseLong F E d (1 + q) 1 x.manifold
  level := x.level
  monotone_level := x.monotone_level
  isRegularLevel_level i := (x.isRegularLevel_level i).stabiliseLong

theorem continuous_stabilise :
    Continuous (stabilise : CutManifold F E d q p → CutManifold F E d (q + 1) p) :=
  continuous_induced_rng.2
    (((stabiliseLong F E d (1 + q) 1).continuous.comp continuous_manifold).prodMk continuous_level)

end CutManifold

variable (F E d)

/-- The **simplicial space of long manifolds with cuts**. Its `p`-simplices are the long manifolds
with `p + 1` cuts; simplicial operators reindex the cuts and keep the manifold.

See more: bokstedt-madsen-cobordism-category-waldhausen p.3
See more: bokstedt-madsen-cobordism-category-waldhausen p.9
See more: schommer-pries-invertible-tft p.47
Convention: the nerve of the topological poset of the pairs of a long manifold and one cut, ordered by the cut for each manifold; k = 1 in the first source; the last takes the manifolds without a bound and further data along. -/
def cutSets (q : ℕ) : SimplicialObject TopCat.{0} where
  obj p := TopCat.of (CutManifold F E d q p.unop.len)
  map f := TopCat.ofHom ⟨_, CutManifold.continuous_reindex f.unop.toOrderHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Stabilisation of the long manifolds with cuts. -/
def stabiliseCuts (q : ℕ) : cutSets F E d q ⟶ cutSets F E d (q + 1) where
  app _ := TopCat.ofHom ⟨_, CutManifold.continuous_stabilise⟩
  naturality _ _ _ := rfl

/-- The realisation of a simplicial topological space, in simplicial sets: the diagonal of the
bisimplicial set of the singular simplices of its levels. -/
def singularRealisation : SimplicialObject TopCat.{0} ⥤ SSet.{0} :=
  (SimplicialObject.whiskering _ _).obj TopCat.toSSet ⋙
    (Functor.whiskeringLeft _ _ _).obj (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
      realisation 1

/-- The **sequence of the spaces of long manifolds with cuts**, under stabilisation: in the place
`q` the realisation of the simplicial space of the long manifolds in `ℝ × (-1, 1)^q` with cuts.

See more: bokstedt-madsen-cobordism-category-waldhausen p.10
Convention: k = 1 in the source, in all dimensions 1+q of the surrounding space at once; the realisation of a simplicial space is taken in simplicial sets, where it is a diagonal. -/
def cutsSeq : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence fun q => singularRealisation.map (stabiliseCuts F E d q)

end Published5
