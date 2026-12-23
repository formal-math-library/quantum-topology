import Canon.Topology.Knot.Khovanov.Functor.Quantum
import Canon.Topology.Knot.Khovanov.Cobordism.Movie
import Canon.Topology.Knot.Khovanov.ArcAlgebra.Module
import Canon.Topology.Knot.Khovanov.BarNatan.Bracket
import Canon.Topology.Knot.Khovanov.TraceGroup
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Data.Set.Card

noncomputable section

open Set Topology CategoryTheory Limits Manifold Function ClosedOrientedManifold
open scoped ContDiff TensorProduct

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace Khovanov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near `p`, `S` is the zero set of a smooth `g` with `dg_p ≠ 0`.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
def IsSmoothHypersurfaceAt (S : Set E) (p : E) : Prop :=
  ∃ V ∈ 𝓝 p, ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧ S ∩ V = {x ∈ V | g x = 0}

/-- The points of `Ω \ K` whose component in `Ω \ K` is bounded (separated from `∞` by `K`).
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered, Figure 3.
Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
def insideIn (Ω K : Set E) : Set E :=
  {x ∈ Ω \ K | Bornology.IsBounded (connectedComponentIn (Ω \ K) x)}

/-- The number of components of `S` separating `p` from `∞` in `Ω`.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered, Figure 3.
Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
def nestingDepth (Ω S : Set E) (p : E) : ℕ :=
  {K | ∃ q ∈ S, K = connectedComponentIn S q ∧ p ∈ insideIn Ω K}.ncard

/-- `n` with `p + εn` inside, `p - εn` outside `p`'s component at even depth, reversed if odd.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered, Figure 3.
Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
def positiveNormals (Ω S : Set E) (p : E) : Set E :=
  let P := insideIn Ω (connectedComponentIn S p)
  let N := Ω \ (connectedComponentIn S p ∪ P)
  {n | (∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • n ∈ if Even (nestingDepth Ω S p) then P else N) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), p - ε • n ∈ if Even (nestingDepth Ω S p) then N else P}

/-- An object of `ES`: a closed `1`-manifold smoothly embedded in `ℝ²`, as its image (`∅` allowed).
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
structure PlaneCurve where
  carrier : Set (ℝ × ℝ)
  isCompact : IsCompact carrier
  isSmooth : ∀ p ∈ carrier, IsSmoothHypersurfaceAt carrier p

/-- The natural orientation at `p`: the tangents `v` whose left normal `(-v₂, v₁)` is positive.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered, Figure 3.
Catalogue: qt-def-natural-orientation-of-an-object-of-es. -/
def PlaneCurve.naturalOrientation (C : PlaneCurve) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {v | (-v.2, v.1) ∈ positiveNormals univ C.carrier p}

/-- A slim surface `C₀ → C₁`: compact in the slab, smooth inside, `Cᵢ × [·]` near the ends.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
structure SlimSurface (C₀ C₁ : PlaneCurve) where
  carrier : Set ((ℝ × ℝ) × ℝ)
  isCompact : IsCompact carrier
  subset : carrier ⊆ {p | p.2 ∈ Icc 0 1}
  isSmooth : ∀ p ∈ carrier, p.2 ∈ Ioo 0 1 → IsSmoothHypersurfaceAt carrier p
  collar : ∃ δ > 0, ∀ p : (ℝ × ℝ) × ℝ, (p.2 ∈ Icc 0 δ → (p ∈ carrier ↔ p.1 ∈ C₀.carrier)) ∧
    (p.2 ∈ Icc (1 - δ) 1 → (p ∈ carrier ↔ p.1 ∈ C₁.carrier))

namespace SlimSurface
variable {C₀ C₁ C₂ : PlaneCurve}

/-- Isotopy rel boundary: continuous `Φₜ`, diffeomorphisms of `ℝ³` preserving the slab, fixing
`ℝ² × {0, 1}`, `Φ₀ = id`, `Φ₁(S) = S'`.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
def IsotopicRelBoundary (S S' : SlimSurface C₀ C₁) : Prop :=
  ∃ Φ : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, Continuous (uncurry Φ) ∧ Φ 0 = id ∧
    Φ 1 '' S.carrier = S'.carrier ∧ ∀ t, ContDiff ℝ ∞ (Φ t) ∧
      (∃ Ψ, ContDiff ℝ ∞ Ψ ∧ LeftInverse Ψ (Φ t) ∧ RightInverse Ψ (Φ t)) ∧
      (∀ p, (Φ t p).2 ∈ Icc 0 1 ↔ p.2 ∈ Icc 0 1) ∧ ∀ p, (p.2 = 0 ∨ p.2 = 1) → Φ t p = p

/-- A morphism `C₀ ⟶ C₁` of `ES`: a slim surface up to isotopy rel boundary.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
def Class (C₀ C₁ : PlaneCurve) : Type := Quot (IsotopicRelBoundary (C₀ := C₀) (C₁ := C₁))

/-- `S` is `S₁` then `S₂`: `S₁` squeezed into heights `[0, 1/2]`, `S₂` into `[1/2, 1]`.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
def IsConcatenation (A : SlimSurface C₀ C₁) (B : SlimSurface C₁ C₂) (S : SlimSurface C₀ C₂) :
    Prop :=
  S.carrier = Prod.map id (· / 2) '' A.carrier ∪ Prod.map id (fun t => (t + 1) / 2) '' B.carrier

/-- The natural orientation of `S` at `p`, as the vectors `n` with `p + εn` outside and `p - εn`
inside `p`'s component at even depth in the slab, reversed if odd (`M`: outward normal last).
The set may contain tangent vectors (at an inflection); `(v₁, v₂)` is positive iff
`det(v₁, v₂, n) > 0` for SOME `n` in it, equivalently for every transversal one.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-def-natural-orientation-of-a-slim-surface. -/
def naturalOrientation (S : SlimSurface C₀ C₁) (p : (ℝ × ℝ) × ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {n | -n ∈ positiveNormals {q | q.2 ∈ Icc 0 1} S.carrier p}

end SlimSurface

/-- `ES`: composites are classes of concatenations, identities those of cylinders `C × [0, 1]`.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
structure EmbeddedSurfaceCategory where
  id : ∀ C, SlimSurface.Class C C
  comp : ∀ {C₀ C₁ C₂}, SlimSurface.Class C₀ C₁ → SlimSurface.Class C₁ C₂ → SlimSurface.Class C₀ C₂
  id_eq : ∀ C (S : SlimSurface C C), S.carrier = {p | p.1 ∈ C.carrier ∧ p.2 ∈ Icc 0 1} →
    id C = Quot.mk _ S
  comp_eq : ∀ {C₀ C₁ C₂} (S₁ : SlimSurface C₀ C₁) (S₂ : SlimSurface C₁ C₂) (S : SlimSurface C₀ C₂),
    S₁.IsConcatenation S₂ S → comp (Quot.mk _ S₁) (Quot.mk _ S₂) = Quot.mk _ S
  id_comp : ∀ {C₀ C₁} (f : SlimSurface.Class C₀ C₁), comp (id C₀) f = f
  comp_id : ∀ {C₀ C₁} (f : SlimSurface.Class C₀ C₁), comp f (id C₁) = f
  assoc : ∀ {C₀ C₁ C₂ C₃} (f : SlimSurface.Class C₀ C₁) (g : SlimSurface.Class C₁ C₂)
    (h : SlimSurface.Class C₂ C₃), comp (comp f g) h = comp f (comp g h)

/-- The objects of `ES`. See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
def EmbeddedSurfaceCategory.Obj (_ : EmbeddedSurfaceCategory) : Type := PlaneCurve

/-- The category `ES`. See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-def-the-category-es-of-surfaces-embedded-in-r-2-x-0-1. -/
instance (ES : EmbeddedSurfaceCategory) : Category ES.Obj :=
  { Hom := SlimSurface.Class, id := ES.id, comp := ES.comp, id_comp := ES.id_comp,
    comp_id := ES.comp_id, assoc := ES.assoc }

variable (ES : EmbeddedSurfaceCategory) {M : OrientedBordismCategory.{0} 1}
  (S : DisjointUnionMonoidal M)

/-- `ES → M`, forgetting embeddings: `C`, `[S]` go to a manifold, the class of a cobordism,
embedded onto `C`, `S` with the natural orientations, agreeing at the ends (a basis `b` of the
cobordism is positive iff `det(db₀, db₁, n) > 0` for some `n` in the natural orientation).
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-con-forgetful-functor-from-es-to-m. -/
structure ForgetfulFunctor where
  toFunctor : ES.Obj ⥤ S.Cob
  emb : ∀ X : ES.Obj, (@id (ClosedOrientedManifold 1) (toFunctor.obj X)).carrier → ℝ × ℝ
  isSmoothEmbedding_emb : ∀ X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ × ℝ) ∞ (emb X)
  range_emb : ∀ X : ES.Obj, range (emb X) = PlaneCurve.carrier X
  orientation_emb : ∀ (X : ES.Obj) y (b : Module.Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)),
    b.orientation = (@id (ClosedOrientedManifold 1) (toFunctor.obj X)).orientation.toFun y ↔
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ × ℝ) (emb X) y (b 0) ∈ PlaneCurve.naturalOrientation X (emb X y)
  map_mk : ∀ {X₀ X₁ : ES.Obj} (T : SlimSurface X₀ X₁), ∃ W : Cobordism (toFunctor.obj X₀)
    (toFunctor.obj X₁), toFunctor.map (Quot.mk _ T) = W.toClass ∧ ∃ e : W.W → (ℝ × ℝ) × ℝ,
      IsSmoothEmbedding (𝓑 1) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ e ∧ range e = T.carrier ∧
      (∀ y, e (W.inclIn y) = (emb X₀ y, 0)) ∧ (∀ y, e (W.inclOut y) = (emb X₁ y, 1)) ∧
      ∀ x (b : Module.Basis (Fin (1 + 1)) ℝ (TangentSpace (𝓑 1) x)),
        b.orientation = W.orientation.toFun x ↔ ∃ n ∈ T.naturalOrientation (e x),
          let d := mfderiv (𝓑 1) 𝓘(ℝ, (ℝ × ℝ) × ℝ) e x
          0 < Matrix.det !![(d (b 0)).1.1, (d (b 0)).1.2, (d (b 0)).2;
            (d (b 1)).1.1, (d (b 1)).1.2, (d (b 1)).2; n.1.1, n.1.2, n.2]

variable {ES S} in
/-- `F` on `ES`: `ES → M`, then the TQFT `M → ℤ-mod` of `A = ℤ[X]/(X²)`, `ε(1) = 0`, `ε(X) = 1`.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-con-composite-functor-f-on-es. -/
def ForgetfulFunctor.tqft (Φ : ForgetfulFunctor ES S)
    (Z : FrobeniusTQFT ℤ (DualNumber ℤ) (comul ℤ) (counit ℤ) S) : ES.Obj ⥤ ModuleCat.{0} ℤ :=
  Φ.toFunctor ⋙ Z.toFunctor

variable {ES S} in
/-- The grading of `F` on `ES`: `F(C) ≅ A^{⊗π₀(C)}`, one factor per component of `C`, graded by
`tangleGrading` (`deg 1 = -1`, `deg X = 1`: degree `j` is degree `-j` of `tensorGrading`), and
every `F([T])` homogeneous of degree `-χ(T)`.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-con-composite-functor-f-on-es. -/
structure ForgetfulFunctor.GradedTQFT (Φ : ForgetfulFunctor ES S)
    (Z : FrobeniusTQFT ℤ (DualNumber ℤ) (comul ℤ) (counit ℤ) S) where
  /-- The identification `F(C) ≅ A^{⊗π₀(C)}`. -/
  equiv : ∀ X : ES.Obj, (Φ.tqft Z).obj X ≃ₗ[ℤ]
    ⨂[ℤ] _ : Fin (Nat.card (_root_.ConnectedComponents (PlaneCurve.carrier X))), DualNumber ℤ
  map_mem : ∀ {X₀ X₁ : ES.Obj} (T : SlimSurface X₀ X₁) (j : ℤ) (v : (Φ.tqft Z).obj X₀),
    equiv X₀ v ∈ tensorGrading ℤ _ (-j) → equiv X₁ (((Φ.tqft Z).map (Quot.mk _ T)).hom v) ∈
      tensorGrading ℤ _ (-(j - FlatTangle.Cobordism.eulerChar T.carrier))

variable {ES S} in
/-- The degree-`j` part of `F(C)`: the preimage of `⊗ tangleGrading` in degree `j`.
See more: Khovanov, A functor-valued invariant of tangles, §2.1, unnumbered.
Catalogue: qt-con-composite-functor-f-on-es. -/
def ForgetfulFunctor.GradedTQFT.grading {Φ : ForgetfulFunctor ES S}
    {Z : FrobeniusTQFT ℤ (DualNumber ℤ) (comul ℤ) (counit ℤ) S} (G : Φ.GradedTQFT Z)
    (X : ES.Obj) (j : ℤ) : Submodule ℤ ((Φ.tqft Z).obj X) :=
  (tensorGrading ℤ _ (-j)).comap (G.equiv X).toLinearMap

namespace ArcBimodule

variable {m n : ℕ}

/-- The morphisms of `(m, n)`-bimodules: the grading-preserving `(Hᵐ, Hⁿ)`-bimodule maps.
See more: Khovanov, A functor-valued invariant of tangles, §2.6.a, unnumbered.
Catalogue: qt-con-the-complex-f-d-of-bimodules-associated-to-a-tangle-diagram. -/
def homSubgroup (M N : ArcBimodule m n) : AddSubgroup (M.carrier →ₗ[ℤ] N.carrier) where
  carrier := {f | (∀ x v, f (M.actLeft x v) = N.actLeft x (f v)) ∧
    (∀ v y, f (M.actRight v y) = N.actRight (f v) y) ∧ ∀ j, ∀ v ∈ M.grading j, f v ∈ N.grading j}
  add_mem' hf hg := ⟨fun x v => by simp only [LinearMap.add_apply, hf.1, hg.1, map_add],
    fun v y => by simp only [LinearMap.add_apply, hf.2.1, hg.2.1, map_add],
    fun j v hv => add_mem (hf.2.2 j v hv) (hg.2.2 j v hv)⟩
  zero_mem' := ⟨fun x v => by simp only [LinearMap.zero_apply, map_zero],
    fun v y => by simp only [LinearMap.zero_apply, map_zero], fun _ _ _ => zero_mem _⟩
  neg_mem' hf := ⟨fun x v => by simp only [LinearMap.neg_apply, hf.1, map_neg],
    fun v y => by simp only [LinearMap.neg_apply, hf.2.1, map_neg],
    fun j v hv => neg_mem (hf.2.2 j v hv)⟩

/-- The category of `(m, n)`-bimodules.
See more: Khovanov, A functor-valued invariant of tangles, §2.6.a, unnumbered.
Catalogue: qt-con-the-complex-f-d-of-bimodules-associated-to-a-tangle-diagram. -/
instance : Category (ArcBimodule m n) where
  Hom M N := homSubgroup M N
  id _ := ⟨LinearMap.id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ hv => hv⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun x v => by simp only [LinearMap.comp_apply, f.2.1, g.2.1],
    fun v y => by simp only [LinearMap.comp_apply, f.2.2.1, g.2.2.1],
    fun j v hv => g.2.2.2 j _ (f.2.2.2 j v hv)⟩
  id_comp _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  comp_id _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

/-- The category of `(m, n)`-bimodules is preadditive: morphisms are added pointwise.
See more: Khovanov, A functor-valued invariant of tangles, §2.6.a, unnumbered.
Catalogue: qt-con-the-complex-f-d-of-bimodules-associated-to-a-tangle-diagram. -/
instance : Preadditive (ArcBimodule m n) where
  homGroup M N := inferInstanceAs (AddCommGroup (homSubgroup M N))
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.ext fun v => map_add g.1 (f.1 v) (f'.1 v))
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

/-- The grading shift `{k}` of `(m, n)`-bimodules: `M{k}_j = M_{j-k}`, every degree moves up by
`k`; a morphism is sent to the same map.
See more: Khovanov, A functor-valued invariant of tangles, §2.6.a, unnumbered.
Catalogue: qt-con-the-complex-f-d-of-bimodules-associated-to-a-tangle-diagram. -/
def shift (k : ℤ) : ArcBimodule m n ⥤ ArcBimodule m n where
  obj M :=
    { carrier := M.carrier
      grading := fun j => M.grading (j - k)
      isInternal := by
        have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
        refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
          ⟨h.1.comp (Equiv.subRight k).injective, ?_⟩
        rw [← h.2]
        exact (Equiv.subRight k).iSup_comp (g := M.grading)
      actLeft_mem := fun i j x v hx hv => by
        have h := M.actLeft_mem i (j - k) x v hx hv
        rwa [← add_sub_assoc] at h
      actRight_mem := fun i j v y hv hy => by
        have h := M.actRight_mem (i - k) j v y hv hy
        rwa [sub_add_eq_add_sub] at h
      actLeft := M.actLeft
      actRight := M.actRight
      actLeft_mul := M.actLeft_mul
      actLeft_one := M.actLeft_one
      actRight_mul := M.actRight_mul
      actRight_one := M.actRight_one
      act_comm := M.act_comm }
  map f := ⟨f.1, f.2.1, f.2.2.1, fun j v hv => f.2.2.2 (j - k) v hv⟩
  map_id _ := rfl
  map_comp _ _ := by
    apply Subtype.ext
    rfl

end ArcBimodule

namespace DiagramBimodule

variable {m n : ℕ}

/-- See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-con-the-complex-f-d-of-bimodules-associated-to-a-tangle-diagram. -/
structure IsArcBimodule (a : FlatTangle m n) : Prop where
  isInternal : DirectSum.IsInternal (grading a)
  actLeft_mul : ∀ x y v,
    actLeft a (ArcAlgebra.mul (comul ℤ) x y) v = actLeft a x (actLeft a y v)
  actLeft_one : ∀ v, actLeft a (ArcAlgebra.one ℤ (DualNumber ℤ) m) v = v
  actRight_mul : ∀ v x y,
    actRight a v (ArcAlgebra.mul (comul ℤ) x y) = actRight a (actRight a v x) y
  actRight_one : ∀ v, actRight a v (ArcAlgebra.one ℤ (DualNumber ℤ) n) = v
  act_comm : ∀ x v y, actLeft a x (actRight a v y) = actRight a (actLeft a x v) y
  actLeft_mem : ∀ i j x v, x ∈ arcRingGrading m i → v ∈ grading a j →
    actLeft a x v ∈ grading a (i + j)
  actRight_mem : ∀ i j v y, v ∈ grading a i → y ∈ arcRingGrading n j →
    actRight a v y ∈ grading a (i + j)

/-- `F(a)` as an `(m, n)`-bimodule: the group `DiagramBimodule a` with its grading and actions.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-con-the-complex-f-d-of-bimodules-associated-to-a-tangle-diagram. -/
def toArcBimodule (a : FlatTangle m n) (h : IsArcBimodule a) : ArcBimodule m n where
  carrier := DiagramBimodule a
  grading := grading a
  isInternal := by convert h.isInternal
  actLeft := actLeft a
  actRight := actRight a
  actLeft_mul := h.actLeft_mul
  actLeft_one := h.actLeft_one
  actRight_mul := h.actRight_mul
  actRight_one := h.actRight_one
  act_comm := h.act_comm
  actLeft_mem := h.actLeft_mem
  actRight_mem := h.actRight_mem

end DiagramBimodule

end Khovanov
