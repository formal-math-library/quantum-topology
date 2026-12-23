import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.LoopSpaces
import Canon.Published5.ManifoldSpectrum

/-!
# The Γ-space of loops of manifolds

The submanifolds of `ℝ^N` that are closed as subsets have a sum that is defined for disjoint
manifolds alone, their union. It makes the loop spaces `Ω^q Ψ_E(ℝ^(k+q))`, in the limit over `q`, an
infinite loop space. In Segal's form this is a functor of the finite pointed sets `⟨m⟩`. Its value
at `⟨m⟩` is formed with the `m`-tuples of pairwise disjoint manifolds in place of the manifolds, and
a map of pointed sets acts on the tuples by unions.

## Main definitions

* `Published5.ManifoldSpace.IsDisjointUnion M N P`: `P` is the union of the disjoint structured
  manifolds `M` and `N`.
* `Published5.DisjointManifolds F E d V A`: the space of tuples of pairwise disjoint manifolds with
  indices in a finite set `A`.
* `Published5.tupleSpectra F E d`: the spectra of the tuples in the spaces `ℝ^N`, as a functor of
  `⟨m⟩`.
* `Published5.manifoldGamma F E d k`: the Γ-space of the loops of manifolds.
-/

open Bundle CategoryTheory CobordismProgram Function HigherBord HigherCat Set
open scoped unitInterval

noncomputable section

namespace Published5

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace ManifoldSpace

/-- The graph of the bundle map of a structured manifold: the triples of a point, a tangent vector
and its image. -/
def graph (M : ManifoldSpace F E d V) : Set ((V × V) × TotalSpace F E) :=
  range fun q => (q.1, M.toFun q)

/-- The structured manifold `P` is the union of the disjoint structured manifolds `M` and `N`: its
points are theirs, and its bundle map restricts to theirs. -/
def IsDisjointUnion (M N P : ManifoldSpace F E d V) : Prop :=
  Disjoint M.manifold.1 N.manifold.1 ∧ P.graph = M.graph ∪ N.graph

/-- A structured manifold is determined by the graph of its bundle map. -/
theorem graph_injective : Function.Injective (graph : ManifoldSpace F E d V → _) := by
  have key {M N : ManifoldSpace F E d V} (h : M.graph ⊆ N.graph) (q) (hM) :
      ∃ hN, N.toFun ⟨q, hN⟩ = M.toFun ⟨q, hM⟩ := by
    obtain ⟨⟨q', hN⟩, h'⟩ := h ⟨⟨q, hM⟩, rfl⟩
    obtain rfl : q' = q := congrArg Prod.fst h'
    exact ⟨hN, congrArg Prod.snd h'⟩
  have key' {M N : ManifoldSpace F E d V} (h : M.graph ⊆ N.graph) :
      M.manifold.1 ⊆ N.manifold.1 := fun x hx => (key h (x, 0) ⟨hx, zero_mem _⟩).choose.1
  exact fun M N h => ManifoldSpace.ext (Subset.antisymm (key' h.le) (key' h.ge)) fun q hM hN =>
    (key h.le q hM).choose_spec.symm

/-- The graph of the empty manifold is empty. -/
theorem graph_empty : (empty : ManifoldSpace F E d V).graph = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨q, _⟩ => q.2.1

/-- The empty manifold may be added on the right. -/
theorem isDisjointUnion_empty_right (M : ManifoldSpace F E d V) : IsDisjointUnion M empty M :=
  ⟨disjoint_bot_right, by rw [graph_empty, union_empty]⟩

/-- The empty manifold may be added on the left. -/
theorem isDisjointUnion_empty_left (M : ManifoldSpace F E d V) : IsDisjointUnion empty M M :=
  ⟨disjoint_bot_left, by rw [graph_empty, empty_union]⟩

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {M N P : ManifoldSpace F E d V}

/-- The graph of a translate. -/
theorem graph_translate (v : V) (M : ManifoldSpace F E d V) :
    (M.translate v).graph = (fun q => ((q.1.1 + v, q.1.2), q.2)) '' M.graph := by
  rw [graph, graph, ← range_comp]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨-, h, h'⟩ := mem_tangentVectors_of_translate hq
    exact ⟨⟨_, h⟩, Prod.ext (Prod.ext (sub_add_cancel _ _) rfl) h'.symm⟩
  · rintro _ ⟨⟨⟨x, u⟩, hx, hu⟩, rfl⟩
    have hx' : x + v - v = x := add_sub_cancel_right x v
    have hxv : x + v - v ∈ M.manifold.1 := hx'.symm ▸ hx
    refine ⟨⟨(x + v, u), hxv, ?_⟩, Prod.ext rfl (congrArg M.toFun (Subtype.ext (Prod.ext hx' rfl)))⟩
    exact (tangentSpace_shift M.manifold.2.2.2 hxv).ge (hx'.symm ▸ hu)

/-- The graph of the image of a manifold under a linear embedding. -/
theorem graph_push (A : V →L[ℝ] W) (R : W →L[ℝ] V) (hR : LeftInverse R A)
    (M : ManifoldSpace F E d V) :
    (push A R hR M).graph = (fun q => ((A q.1.1, A q.1.2), q.2)) '' M.graph := by
  rw [graph, graph, ← range_comp]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨h, h1, h2⟩ := mem_tangentVectors_of_push hR M.manifold hq
    exact ⟨⟨_, h⟩, Prod.ext (Prod.ext h1 h2) rfl⟩
  · rintro _ ⟨⟨⟨x, u⟩, hx, hu⟩, rfl⟩
    refine ⟨⟨(A x, A u), ⟨x, hx, rfl⟩, ?_⟩,
      Prod.ext rfl (congrArg M.toFun (Subtype.ext (Prod.ext (hR x) (hR u))))⟩
    exact (tangentSpace_image M.manifold.2.2.2 A hR.injective hx).ge ⟨u, hu, rfl⟩

/-- Translation respects disjoint unions. -/
theorem IsDisjointUnion.translate (h : IsDisjointUnion M N P) (a : OnePoint V) :
    IsDisjointUnion (M.translate a) (N.translate a) (P.translate a) := by
  cases a with
  | infty => exact isDisjointUnion_empty_left _
  | coe v =>
    exact ⟨h.1.preimage _, by
      rw [graph_translate, graph_translate, graph_translate, h.2, image_union]⟩

/-- Linear embeddings respect disjoint unions. -/
theorem IsDisjointUnion.push (h : IsDisjointUnion M N P) (A : V →L[ℝ] W) (R : W →L[ℝ] V)
    (hR : LeftInverse R A) : IsDisjointUnion (push A R hR M) (push A R hR N) (push A R hR P) :=
  ⟨(disjoint_image_iff hR.injective).2 h.1, by
    rw [graph_push, graph_push, graph_push, h.2, image_union]⟩

end ManifoldSpace

variable (F E d V) in
/-- The **space of tuples of pairwise disjoint manifolds** in a real vector space `V`, with an
`E`-structure and with indices in a finite set `A`. The manifolds are those of `ManifoldSpace`: they
have no boundary and are closed as subsets of `V`, compact or not. A tuple is recorded by the unions
of its entries over the subsets of `A`; the entry of `a` is the one for `{a}`. Two tuples are near
one another when all these unions are.

See more: H. K. Nguyen, On the infinite loop space structure of the cobordism category, tuples of disjoint manifolds
Convention: a tuple is given by the unions of its entries over all subsets of A, which the entries determine; A is meant to be finite. -/
@[ext]
structure DisjointManifolds (A : Type) where
  /-- The union of the manifolds whose index lies in a subset of `A`. -/
  part : Set A → ManifoldSpace F E d V
  /-- Disjoint unions of subsets go to disjoint unions of manifolds. -/
  isDisjointUnion (S T : Set A) (h : Disjoint S T) :
    (part S).IsDisjointUnion (part T) (part (S ∪ T))

namespace DisjointManifolds

instance (A : Type) : TopologicalSpace (DisjointManifolds F E d V A) :=
  .induced part inferInstance

/-- The union over a subset depends continuously on the tuple. -/
theorem continuous_part {A : Type} (S : Set A) :
    Continuous fun M : DisjointManifolds F E d V A => M.part S :=
  (continuous_apply S).comp continuous_induced_dom

/-- A map into the space of tuples is continuous when all unions are. -/
theorem continuous_of_part {P : Type*} [TopologicalSpace P] {A : Type}
    {f : P → DisjointManifolds F E d V A}
    (h : ∀ S, Continuous fun p => (f p).part S) : Continuous f :=
  continuous_induced_rng.2 (continuous_pi h)

/-- The tuple of the translates by a vector, which is empty for `∞`. -/
def translate [FiniteDimensional ℝ V] {A : Type} (a : OnePoint V)
    (M : DisjointManifolds F E d V A) : DisjointManifolds F E d V A :=
  ⟨fun S => (M.part S).translate a, fun S T h => (M.isDisjointUnion S T h).translate a⟩

variable {m m' m'' : ℕ}

/-- The elements of `⟨m⟩` other than the base point that a map `f` sends into a set `S` of such
elements. -/
def pointedPreimage (f : Fin (m + 1) → Fin (m' + 1)) (S : Set (Fin m')) : Set (Fin m) :=
  {β | f β.succ ∈ Fin.succ '' S}

/-- The preimage under the identity. -/
theorem pointedPreimage_id (S : Set (Fin m)) : pointedPreimage id S = S :=
  preimage_image_eq S (Fin.succ_injective m)

/-- The preimage under a composite. -/
theorem pointedPreimage_comp (f : Fin (m + 1) → Fin (m' + 1)) (g : Fin (m' + 1) → Fin (m'' + 1))
    (hg : g 0 = 0) (S : Set (Fin m'')) :
    pointedPreimage (g ∘ f) S = pointedPreimage f (pointedPreimage g S) := by
  ext β
  constructor
  · intro (h : g (f β.succ) ∈ Fin.succ '' S)
    obtain ⟨j, hj⟩ : ∃ j : Fin m', j.succ = f β.succ := Fin.exists_succ_eq.2 fun h0 => by
      obtain ⟨i, -, hi⟩ := h
      rw [h0, hg] at hi
      exact Fin.succ_ne_zero i hi
    rw [← hj] at h
    exact ⟨j, h, hj⟩
  · rintro ⟨j, hj, hjβ⟩
    change g (f β.succ) ∈ Fin.succ '' S
    rwa [← hjβ]

/-- The preimage of a union. -/
theorem pointedPreimage_union (f : Fin (m + 1) → Fin (m' + 1)) (S T : Set (Fin m')) :
    pointedPreimage f (S ∪ T) = pointedPreimage f S ∪ pointedPreimage f T := by
  simp only [pointedPreimage, image_union, mem_union, ofPred_or]

/-- Disjoint sets have disjoint preimages. -/
theorem disjoint_pointedPreimage (f : Fin (m + 1) → Fin (m' + 1)) {S T : Set (Fin m')}
    (h : Disjoint S T) : Disjoint (pointedPreimage f S) (pointedPreimage f T) :=
  ((disjoint_image_iff (Fin.succ_injective m')).2 h).preimage fun β : Fin m => f β.succ

/-- The action of a pointed map `⟨m⟩ → ⟨m'⟩` on tuples of disjoint manifolds: the entry of `j` is
the union of the entries with indices over `j`. -/
def map (f : Fin (m + 1) → Fin (m' + 1)) :
    C(DisjointManifolds F E d V (Fin m), DisjointManifolds F E d V (Fin m')) where
  toFun M :=
    { part := fun S => M.part (pointedPreimage f S)
      isDisjointUnion := fun S T h => by
        rw [pointedPreimage_union]
        exact M.isDisjointUnion _ _ (disjoint_pointedPreimage f h) }
  continuous_toFun := continuous_of_part fun _ => continuous_part _

end DisjointManifolds

open DisjointManifolds

variable (F E d)

/-- The spectrum of the spaces of `m`-tuples of pairwise disjoint manifolds in `ℝ^N`. Its structure
maps are those of the spectrum of manifolds, applied to all entries. -/
def tupleSpectrum (m : ℕ) : SequentialSpectrum.{0} where
  space N := DisjointManifolds F E d (EuclideanSpace ℝ (Fin N)) (Fin m)
  base _ := ⟨fun _ => .empty, fun _ _ _ => ManifoldSpace.isDisjointUnion_empty_left _⟩
  structMap N := ⟨fun p => ⟨fun S => suspendManifold F E d N (p.1, p.2.part S), fun S T h =>
      ((p.2.isDisjointUnion S T h).push _ _ (dropLast_addLast N)).translate _⟩,
    continuous_of_part fun S => (suspendManifold F E d N).continuous.comp
      (continuous_fst.prodMk ((continuous_part S).comp continuous_snd))⟩
  structMap_zero N _ := DisjointManifolds.ext
    (funext fun _ => (manifoldSpectrum F E d).structMap_zero N _)
  structMap_one N _ := DisjointManifolds.ext
    (funext fun _ => (manifoldSpectrum F E d).structMap_one N _)
  structMap_base N t := DisjointManifolds.ext
    (funext fun _ => (manifoldSpectrum F E d).structMap_base N t)

/-- The spectra of `m`-tuples of pairwise disjoint manifolds, as a functor of `⟨m⟩`: a pointed map
acts by unions. -/
def tupleSpectra : SegalGamma ⥤ SequentialSpectrum.{0} where
  obj m := tupleSpectrum F E d m
  map f :=
    { app := fun _ => DisjointManifolds.map f.hom.toFun
      app_base := fun _ => rfl
      app_structMap := fun _ _ _ => rfl }
  map_id _ := SequentialSpectrum.hom_ext fun _ M =>
    DisjointManifolds.ext (funext fun S => congrArg M.part (pointedPreimage_id S))
  map_comp f g := SequentialSpectrum.hom_ext fun _ M =>
    DisjointManifolds.ext (funext fun S => congrArg M.part
      (pointedPreimage_comp f.hom.toFun g.hom.toFun g.hom.map_point S))

/-- The shift `Σ^k` of spectra as a functor. -/
def shiftFunctor (k : ℕ) : SequentialSpectrum.{0} ⥤ SequentialSpectrum.{0} where
  obj E := spectrumShift E k
  map f := spectrumShiftMap f k

/-- The **Γ-space of the loops of manifolds** with an `E`-structure. Its value at `⟨m⟩` is the
colimit over `q` of the spaces of `q`-fold loops in the space of `m`-tuples of pairwise disjoint
`d`-manifolds in `ℝ^(k+q)`, which have no boundary and are closed as subsets, compact or not. A map
of pointed sets acts on the tuples by unions. At `⟨1⟩` this is the colimit of the loop spaces
`Ω^q Ψ_E(ℝ^(k+q))`.

See more: H. K. Nguyen, On the infinite loop space structure of the cobordism category, the Γ-space of loops of manifolds
Convention: k is any number, the source's is 1; the spaces of loops are given by their singular simplices. -/
def manifoldGamma (k : ℕ) : SegalGamma ⥤ SSet.{0} :=
  tupleSpectra F E d ⋙ shiftFunctor k ⋙ infiniteLoop

end Published5
