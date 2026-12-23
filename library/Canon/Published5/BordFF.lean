/-
The bordism categories with framed functions, after Lurie, On the classification of topological
field theories, §3.4.
-/
import Canon.Bordism.Higher.Stable
import Canon.Lemmas.Published5.CutHeight
import Canon.Lemmas.Published5.FramedStabilize
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# The bordism category with framed functions and its index filtration

The `(n+1)`-uple simplicial space `HigherBord.PBord (n + 1) (n + 1)` presents the `(∞,n+1)`-category
of `(n+1)`-dimensional bordisms.  It has a variant in which the bordisms carry framed functions.
Only the morphisms of the top dimension are changed by this, since over the intervals of every
direction, where bordisms are cut, the function is the height.  The index of the critical points
filters it.

## Main definitions

* `Published5.FramedBordSimplex r m d K k l`: the smooth families of bordisms in `ℝ^r × ℝ^(d+1)`
  with framed functions of the class `K`.
* `Published5.FramedBordV r m d K`: the multi-simplicial space of these families.
* `Published5.FramedBord n K`: the colimit of these spaces for growing `r`, for `m = d + 1 = n + 1`.
* `Published5.BordFF n`: the bordisms with framed functions.
* `Published5.BordFF.forget n`: the map to the bordisms.
* `Published5.TypicalBord n k`: the bordisms with `k`-typical framed functions.
-/

open Set Filter Topology Manifold CategoryTheory Limits Opposite
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

section Restrict

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ} {S U : Set V}

/-- Near a point of an open set the part of a manifold in that open set is the whole manifold. -/
theorem IsFramedCoordinateSystem.inter (hU : IsOpen U) {f : S → ℝ} {b : V} (hb : b ∈ S ∩ U)
    {v : ℕ → V} {φ : EuclideanSpace ℝ (Fin m) → V}
    {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}
    (h : IsFramedCoordinateSystem f ⟨b, hb.1⟩ v φ G) :
    IsFramedCoordinateSystem (fun b : ↑(S ∩ U) => f ⟨b, b.2.1⟩) ⟨b, hb⟩ v φ G := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, ?_, fun x hx => h4 x hx.1, h5⟩
  filter_upwards [h3, hU.mem_nhds hb.2] with u hu hu'
  rw [← hu]
  exact ⟨fun h => h.1, fun h => ⟨h, hu'⟩⟩

namespace FramedFunctionOn

/-- The restriction of a framed function to the part of the manifold in an open set. -/
def restrict (hU : IsOpen U) (F : FramedFunctionOn m S) :
    FramedFunctionOn m (S ∩ U) where
  toFun b := F.toFun ⟨b, b.2.1⟩
  frame b := F.frame ⟨b, b.2.1⟩
  exists_framedFunction b := by
    obtain ⟨φ, G, h⟩ := F.exists_framedFunction ⟨b, b.2.1⟩
    exact ⟨φ, G, h.inter hU b.2⟩

/-- The class of a framed function is kept by restriction to open sets. -/
theorem IsOfClass.restrict {K : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))}
    {F : FramedFunctionOn m S} (h : F.IsOfClass K) (hU : IsOpen U) :
    (F.restrict hU).IsOfClass K := by
  intro b
  obtain ⟨φ, G, hG, h₁⟩ := h ⟨b, b.2.1⟩
  exact ⟨φ, G, hG, h₁.inter hU b.2⟩

end FramedFunctionOn

namespace HasCompatibleFrames

variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T'] {S : T → Set V}
  {F : ∀ t, FramedFunctionOn m (S t)}

/-- Compatible framings are pulled back along continuous maps of parameter spaces. -/
theorem comp (h : HasCompatibleFrames F) {g : T' → T} (hg : Continuous g) :
    HasCompatibleFrames fun t => F (g t) := by
  let g' (p : {p : T' × V // p.2 ∈ S (g p.1)}) : {p : T × V // p.2 ∈ S p.1} :=
    ⟨(g p.1.1, p.1.2), p.2⟩
  have hg' : Continuous g' := by fun_prop
  refine ⟨fun i => (h.1 i).comp hg'.continuousOn fun _ hp => hp, fun t b => ?_⟩
  obtain ⟨φ, G, h₁, h₂⟩ := h.2 (g t) b
  refine ⟨φ, G, h₁, fun j hj => ?_⟩
  obtain ⟨w, c, hw, hc, ht⟩ := h₂ j hj
  exact ⟨w, c ∘ g', hw, fun _ => hc _,
    ht.comp (hg'.continuousWithinAt.tendsto_nhdsWithin fun _ hp => hp)⟩

/-- Compatible framings are restricted to open parts of the members. -/
theorem restrict (h : HasCompatibleFrames F) {U : T → Set V} (hU : ∀ t, IsOpen (U t)) :
    HasCompatibleFrames fun t => (F t).restrict (hU t) := by
  let g (p : {p : T × V // p.2 ∈ S p.1 ∩ U p.1}) : {p : T × V // p.2 ∈ S p.1} := ⟨p.1, p.2.1⟩
  have hg : Continuous g := by fun_prop
  refine ⟨fun i => (h.1 i).comp hg.continuousOn fun _ hp => hp, fun t b => ?_⟩
  obtain ⟨φ, G, h₁, h₂⟩ := h.2 t ⟨b, b.2.1⟩
  refine ⟨φ, G, h₁.inter (hU t) b.2, fun j hj => ?_⟩
  obtain ⟨w, c, hw, hc, ht⟩ := h₂ j hj
  exact ⟨w, c ∘ g, hw, fun _ => hc _,
    ht.comp (hg.continuousWithinAt.tendsto_nhdsWithin fun _ hp => hp)⟩

end HasCompatibleFrames

end Restrict

variable {r m d l l' : ℕ} {k k' : Fin (d + 1) → ℕ} {σ : PBordSimplex r m (d + 1) k l}

/-- A framed function on the member over `|f| s` is one on the member over `s` of the family that is
pulled back along `|f|`. -/
def BordFramedFunction.spatial (f : Fin (l' + 1) → Fin (l + 1)) {s : ExtSimplex l'}
    (F : BordFramedFunction σ (ExtSimplex.map f s)) : BordFramedFunction (σ.spatial f) s :=
  ⟨F.toFramedFunctionOn, F.lt_iff_lt, F.eq_height, F.exists_isRegularPoint⟩

/-- A function that can be cut over the intervals can be cut over some of them. -/
theorem IsCut.reindex {s : ExtSimplex l} {f : fibre σ.M s → ℝ} (h : IsCut σ s f)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    IsCut (σ.reindex g) s fun b => f ⟨b, b.2.1⟩ :=
  ⟨fun b j => h.1 ⟨b, b.2.1⟩ (g _ j), fun b i j => h.2 ⟨b, b.2.1⟩ i (g _ j)⟩

/-- The restriction of a framed function that can be cut to the part of the bordism in the box
spanned by some of the intervals. -/
def BordFramedFunction.reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) {s : ExtSimplex l}
    (F : BordFramedFunction σ s) (hF : IsCut σ s F.toFun) : BordFramedFunction (σ.reindex g) s :=
  .ofIsCut (F.toFramedFunctionOn.restrict
    (isOpen_setOf_mem_boxFamily r (fun i => (σ.I i).reindex (g i)) s)) (hF.reindex g)

/-- Smooth families of framed functions are pulled back along the maps of extended simplices. -/
theorem IsFramedFamily.spatial {F : ∀ s, BordFramedFunction σ s} (h : IsFramedFamily F)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    IsFramedFamily fun s => (F (ExtSimplex.map f s)).spatial f := by
  refine ⟨fun p => ?_, h.2.comp (ExtSimplex.continuous_map f)⟩
  obtain ⟨g, hg, h1⟩ := h.1 ⟨(ExtSimplex.map f p.1.1, p.1.2), p.2⟩
  refine ⟨fun q => g (ExtSimplex.pushforward f q.1, q.2), hg.comp
    (((ExtSimplex.pushforward f).contDiff.comp contDiff_fst).prodMk contDiff_snd), ?_⟩
  have hq : Continuous fun q : {p : ExtSimplex l' × EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) //
      p.2 ∈ fibre (σ.spatial f).M p.1} => (⟨(ExtSimplex.map f q.1.1, q.1.2), q.2⟩ :
        {p : ExtSimplex l × EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) // p.2 ∈ fibre σ.M p.1}) :=
    (((ExtSimplex.continuous_map f).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  exact hq.continuousAt.eventually h1

/-- Smooth families of framed functions are restricted to the box spanned by some of the
intervals. -/
theorem IsFramedFamily.reindex {F : ∀ s, BordFramedFunction σ s} (h : IsFramedFamily F)
    (hF : ∀ s, IsCut σ s (F s).toFun) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    IsFramedFamily fun s => (F s).reindex g (hF s) := by
  refine ⟨fun p => ?_, h.2.restrict
    (isOpen_setOf_mem_boxFamily r fun i => (σ.I i).reindex (g i))⟩
  obtain ⟨g', hg, h1⟩ := h.1 ⟨p.1, p.2.1⟩
  refine ⟨g', hg, ?_⟩
  have hq : Continuous fun q : {p : ExtSimplex l × EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) //
      p.2 ∈ fibre (σ.reindex g).M p.1} => (⟨q.1, q.2.1⟩ :
        {p : ExtSimplex l × EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) // p.2 ∈ fibre σ.M p.1}) :=
    continuous_subtype_val.subtype_mk _
  exact hq.continuousAt.eventually h1

variable {K K' : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))}

/-- An `l`-simplex of the level `k` of the space of `m`-dimensional bordisms in `ℝ^r × ℝ^(d+1)` with
framed functions of the class `K`: a smooth family of bordisms with a smooth family of framed
functions of this class on its members, which are cut wherever the bordisms are. -/
def FramedBordSimplex (r m d : ℕ) (K : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))))
    (k : Fin (d + 1) → ℕ) (l : ℕ) : Type :=
  Σ σ : PBordSimplex r m (d + 1) k l,
    {F : ∀ s, BordFramedFunction σ s //
      (∀ s, IsCut σ s (F s).toFun) ∧ IsFramedFamily F ∧ ∀ s, (F s).IsOfClass K}

namespace FramedBordSimplex

/-- The family of bordisms. -/
abbrev toPBordSimplex (σ : FramedBordSimplex r m d K k l) : PBordSimplex r m (d + 1) k l := σ.1

/-- The framed functions on the members. -/
abbrev framedFunction (σ : FramedBordSimplex r m d K k l) (s : ExtSimplex l) :
    BordFramedFunction σ.toPBordSimplex s :=
  σ.2.1 s

theorem isCut (σ : FramedBordSimplex r m d K k l) (s : ExtSimplex l) :
    IsCut σ.toPBordSimplex s (σ.framedFunction s).toFun :=
  σ.2.2.1 s

theorem isFramedFamily (σ : FramedBordSimplex r m d K k l) : IsFramedFamily σ.framedFunction :=
  σ.2.2.2.1

theorem isOfClass (σ : FramedBordSimplex r m d K k l) (s : ExtSimplex l) :
    (σ.framedFunction s).IsOfClass K :=
  σ.2.2.2.2 s

/-- Two simplices are equal when the underlying families of bordisms, the functions and the framing
vectors are. -/
theorem ext_frame {σ τ : FramedBordSimplex r m d K k l} (h : σ.toPBordSimplex = τ.toPBordSimplex)
    (hf : ∀ s b hb hb', (σ.framedFunction s).toFun ⟨b, hb⟩ = (τ.framedFunction s).toFun ⟨b, hb'⟩)
    (hv : ∀ s b hb hb' i,
      (σ.framedFunction s).frame ⟨b, hb⟩ i = (τ.framedFunction s).frame ⟨b, hb'⟩ i) : σ = τ := by
  obtain ⟨σ, F, hF, hK⟩ := σ
  obtain ⟨τ, G, hG, hK'⟩ := τ
  obtain rfl : σ = τ := h
  have h1 : F = G := funext fun s => by
    have h2 : (F s).toFun = (G s).toFun := funext fun b => hf s b b.2 b.2
    have h3 : (F s).frame = (G s).frame := funext fun b => funext fun i => hv s b b.2 b.2 i
    cases hF' : F s with
    | mk F' _ _ _ =>
      cases hG' : G s with
      | mk G' _ _ _ =>
        cases F'
        cases G'
        simp_all only
  subst h1
  rfl

/-- The spatial structure map induced by a map `f` of vertex sets: the family is pulled back along
the map of extended simplices. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) (σ : FramedBordSimplex r m d K k l) :
    FramedBordSimplex r m d K k l' :=
  ⟨σ.toPBordSimplex.spatial f, fun s => (σ.framedFunction (ExtSimplex.map f s)).spatial f,
    fun s => σ.isCut (ExtSimplex.map f s), σ.isFramedFamily.spatial f,
    fun s => σ.isOfClass (ExtSimplex.map f s)⟩

/-- The simplicial structure map induced by monotone maps `g i` of the index sets of the intervals:
the bordisms are cut down to the box spanned by the selected intervals. -/
def reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (σ : FramedBordSimplex r m d K k l) :
    FramedBordSimplex r m d K k' l :=
  ⟨σ.toPBordSimplex.reindex g, fun s => (σ.framedFunction s).reindex g (σ.isCut s),
    fun s => (σ.isCut s).reindex g, σ.isFramedFamily.reindex σ.isCut g,
    fun s => (σ.isOfClass s).restrict
      (isOpen_setOf_mem_boxFamily r (fun i => (σ.toPBordSimplex.I i).reindex (g i)) s)⟩

/-- The bordisms with framed functions, regarded as embedded in one more dimension. -/
def stabilize (σ : FramedBordSimplex r m d K k l) : FramedBordSimplex (r + 1) m d K k l :=
  ⟨σ.toPBordSimplex.stabilize, fun s => (σ.framedFunction s).stabilize,
    fun s => (σ.isCut s).stabilize, σ.isFramedFamily.stabilize, fun s => (σ.isOfClass s).stabilize⟩

/-- The bordisms with framed functions of the class `K`, regarded as bordisms with framed functions
of a greater class. -/
def ofSubset (h : K ⊆ K') (σ : FramedBordSimplex r m d K k l) : FramedBordSimplex r m d K' k l :=
  ⟨σ.toPBordSimplex, σ.framedFunction, σ.isCut, σ.isFramedFamily, fun s b => by
    obtain ⟨φ, G, hG, h'⟩ := σ.isOfClass s b
    exact ⟨φ, G, h hG, h'⟩⟩

theorem toFun_congr (σ : FramedBordSimplex r m d K k l) {s s' : ExtSimplex l} (hs : s = s')
    {b : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))} (hb : b ∈ fibre σ.toPBordSimplex.M s)
    (hb' : b ∈ fibre σ.toPBordSimplex.M s') :
    (σ.framedFunction s).toFun ⟨b, hb⟩ = (σ.framedFunction s').toFun ⟨b, hb'⟩ := by
  subst hs
  rfl

theorem frame_congr (σ : FramedBordSimplex r m d K k l) {s s' : ExtSimplex l} (hs : s = s')
    {b : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))} (hb : b ∈ fibre σ.toPBordSimplex.M s)
    (hb' : b ∈ fibre σ.toPBordSimplex.M s')
    (i : ℕ) : (σ.framedFunction s).frame ⟨b, hb⟩ i = (σ.framedFunction s').frame ⟨b, hb'⟩ i := by
  subst hs
  rfl

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (σ : FramedBordSimplex r m d K k l) : σ.spatial id = σ :=
  ext_frame (PBordSimplex.spatial_id _) (fun s _ _ _ => σ.toFun_congr (ExtSimplex.map_id s) _ _)
    fun s _ _ _ => σ.frame_congr (ExtSimplex.map_id s) _ _

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp {n : ℕ} (f : Fin (n + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (σ : FramedBordSimplex r m d K k l') : σ.spatial (g ∘ f) = (σ.spatial g).spatial f :=
  ext_frame (PBordSimplex.spatial_comp f g _)
    (fun s _ _ _ => σ.toFun_congr (ExtSimplex.map_comp f g s) _ _)
    fun s _ _ _ => σ.frame_congr (ExtSimplex.map_comp f g s) _ _

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (σ : FramedBordSimplex r m d K k l) : σ.reindex (fun _ => OrderHom.id) = σ :=
  ext_frame (PBordSimplex.reindex_id _) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin (d + 1) → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (σ : FramedBordSimplex r m d K k l) :
    (σ.reindex g).reindex h = σ.reindex fun i => (g i).comp (h i) :=
  ext_frame (PBordSimplex.reindex_comp g h _) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (l' + 1) → Fin (l + 1)) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : FramedBordSimplex r m d K k l) : (σ.reindex g).spatial f = (σ.spatial f).reindex g :=
  ext_frame (PBordSimplex.spatial_reindex f g _) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl

/-- Adding a coordinate commutes with the simplicial structure maps. -/
theorem stabilize_reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : FramedBordSimplex r m d K k l) : (σ.reindex g).stabilize = σ.stabilize.reindex g := by
  refine ext_frame (PBordSimplex.ext rfl ?_) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl
  ext x
  change (x.dropLast ∈ σ.1.M ∧ _) ∧ _ ↔ (x.dropLast ∈ σ.1.M ∧ _) ∧ _
  tauto

end FramedBordSimplex

/-- The multi-simplicial space of `m`-dimensional bordisms in `ℝ^r × ℝ^(d+1)` with framed functions
of the class `K`.  The structure maps pull back the family with its framed functions and restrict
them to smaller boxes. -/
def FramedBordV (r m d : ℕ) (K : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))) :
    (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj X :=
    { obj := fun L => FramedBordSimplex r m d K (fun i => (X.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (FramedBordSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext σ : 3
        exact FramedBordSimplex.spatial_id σ
      map_comp := fun f g => by
        ext σ : 3
        exact FramedBordSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom σ }
  map g :=
    { app := fun L => TypeCat.ofHom (FramedBordSimplex.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext σ : 3
        exact (FramedBordSimplex.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) σ).symm }
  map_id X := by
    ext L σ : 4
    exact FramedBordSimplex.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact (FramedBordSimplex.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) σ).symm

/-- The inclusion of `ℝ^r` in `ℝ^(r+1)` regards bordisms in `ℝ^r × ℝ^(d+1)` as bordisms in
`ℝ^(r+1) × ℝ^(d+1)`. -/
def FramedBordV.stabilisation (r m d : ℕ)
    (K : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))) :
    FramedBordV r m d K ⟶ FramedBordV (r + 1) m d K where
  app X := { app := fun L => TypeCat.ofHom FramedBordSimplex.stabilize }
  naturality X Y g := by
    ext L σ : 4
    exact FramedBordSimplex.stabilize_reindex (fun i => (g.unop i).toOrderHom) σ

/-- The inclusion of the bordisms with framed functions of the class `K` in those with framed
functions of a greater class. -/
def FramedBordV.ofSubset (r d : ℕ) (h : K ⊆ K') : FramedBordV r m d K ⟶ FramedBordV r m d K' where
  app X := { app := fun L => TypeCat.ofHom (FramedBordSimplex.ofSubset h) }

/-- The bordisms in `ℝ^∞ × ℝ^(d+1)` that underlie the bordisms in `ℝ^r × ℝ^(d+1)` with framed
functions. -/
def FramedBordV.forget (r m d : ℕ) (K : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))) :
    FramedBordV r m d K ⟶ PBord m (d + 1) where
  app X :=
    { app := fun L => TypeCat.ofHom fun σ =>
        ⟨(σ.1.I, Total.toInf '' σ.1.M), r, σ.1, rfl, rfl⟩
      naturality := fun L L' f => by
        ext σ : 3
        exact Subtype.ext (Prod.ext rfl (Total.toInf_image_preimage_map f.unop.toOrderHom σ.1.M)) }
  naturality X Y g := by
    ext L σ : 4
    exact Subtype.ext (Prod.ext rfl (Total.toInf_image_inter σ.1.M _))

variable {n : ℕ} {K K' : Set (FramedFunction (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))))}

/-- The `(n+1)`-uple simplicial space of `(n+1)`-dimensional bordisms with framed functions of the
class `K`: the colimit for growing `r` of the spaces of bordisms in `ℝ^r × ℝ^(n+1)`. -/
def FramedBord (n : ℕ) (K : Set (FramedFunction (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))))) :
    (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  colimit (Functor.ofSequence (X := fun r => FramedBordV r (n + 1) n K) fun r =>
    FramedBordV.stabilisation r (n + 1) n K)

/-- The inclusion of the bordisms with framed functions of the class `K` in those with framed
functions of a greater class. -/
def FramedBord.ofSubset (h : K ⊆ K') : FramedBord n K ⟶ FramedBord n K' :=
  colimMap (NatTrans.ofSequence (fun r => FramedBordV.ofSubset r n h) fun r => by
    simp only [Functor.ofSequence_map_homOfLE_succ]
    rfl)

/-- The `(n+1)`-uple simplicial space of `(n+1)`-dimensional **bordisms with framed functions**.  An
`l`-simplex of the level `(k_1, …, k_(n+1))` is a smooth family over the extended simplex of
bordisms with `k_i + 1` intervals in the `i`-th direction, as in `HigherBord.PBord (n + 1) (n + 1)`,
with a smooth family of framed functions.

Over the intervals of every direction the functions are the height.  So the morphisms below the top
dimension are those of the bordism category, and an `(n+1)`-morphism is a bordism `B` with a framed
function on `B`.

See more: lurie-classification-tft-cobordism-hypothesis p.73
Convention: the source's `n` is `n + 1`; a multi-simplicial space presents the higher category, not completed and without its symmetric monoidal structure, as for `HigherBord.PBord`; the bordisms lie in `ℝ^r × ℝ^(n+1)`; over the intervals, where bordisms are cut, the functions are the height. -/
def BordFF (n : ℕ) : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} := FramedBord n univ

/-- The **forgetful functor** from the bordisms with framed functions to the bordisms.

See more: lurie-classification-tft-cobordism-hypothesis p.73
Convention: the source's `n` is `n + 1`; a map of the multi-simplicial spaces that present the higher categories. -/
def BordFF.forget (n : ℕ) : BordFF n ⟶ PBord (n + 1) (n + 1) :=
  colimit.desc _
    { pt := PBord (n + 1) (n + 1)
      ι := NatTrans.ofSequence (fun r => FramedBordV.forget r (n + 1) n univ) fun r => by
        rw [Functor.ofSequence_map_homOfLE_succ]
        ext X L σ : 6
        exact Subtype.ext (Prod.ext rfl (PBordSimplex.toInf_image_stabilize σ.toPBordSimplex)) }

/-- The `k`-th step of the **index filtration** of the bordisms with framed functions: the bordisms
with `k`-typical framed functions.  For `k < 0` the functions have no critical points, and for
`k > n` the step is the whole space.

See more: lurie-classification-tft-cobordism-hypothesis p.74
Convention: the source's `n` is `n + 1`; the higher category is presented as in `BordFF`. -/
def TypicalBord (n : ℕ) (k : ℤ) : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  FramedBord n {G | G.IsKTypical k}

/-- The `k`-typical framed functions are `k'`-typical for `k ≤ k'`. -/
def TypicalBord.ofLE {k k' : ℤ} (h : k ≤ k') : TypicalBord n k ⟶ TypicalBord n k' :=
  FramedBord.ofSubset fun _ hG b hb => (hG b hb).imp (fun h1 => ⟨h1.1, h1.2.trans h⟩)
    fun ⟨j, h1, h2⟩ => ⟨j, h1.trans_le h, h2⟩

/-- The inclusion of a step of the index filtration. -/
def TypicalBord.inclusion (n : ℕ) (k : ℤ) : TypicalBord n k ⟶ BordFF n :=
  FramedBord.ofSubset (subset_univ _)

end Published5
