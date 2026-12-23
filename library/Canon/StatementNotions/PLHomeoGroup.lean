/-
Singular chains on the space of homeomorphisms between two piecewise-linear manifolds.
-/
import Canon.Geometry.Manifold.Topological.Germ
import Canon.Lemmas.StatementNotions.ChainPairing.Shuffle
import Canon.Lemmas.StatementNotions.PLManifold.Descent
import Canon.StatementNotions.PLManifold
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# Chains on the space of homeomorphisms

A family `f t : P → Q` of maps between polyhedra, with parameter `t` in a polyhedron `T`, is
piecewise linear when `(t, x) ↦ f t x` is piecewise linear on `T × P`.  The piecewise-linear
families of homeomorphisms between two manifolds over the standard simplices are singular simplices
of the space of homeomorphisms.  They generate the chains on this space.

## Main definitions

* `PLBlob.IsPLFamily f`: the family `f` of maps is piecewise linear.
* `PLBlob.homeoChains K X Y φ`: the singular chains on the space of homeomorphisms from `X` to `Y`
  that extend the homeomorphism `φ` of the boundaries.
-/

open CategoryTheory Function Opposite Set StatementNotions.ChainPairing Topology

universe w

noncomputable section

namespace PLBlob

variable {U U' V W W' : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The piecewise-linear homeomorphisms from a set to itself form a group. -/
instance (P : Set V) : Group (PLHomeo P P) where
  mul e e' := e'.trans e
  one := .refl P
  inv := .symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel e := PLHomeo.ext e.symm_apply_apply

instance (P : Set V) : MulAction (PLHomeo P P) P where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- A family of maps `f t : P → Q`, with parameter `t` in `T`, is **piecewise linear** if the map
`(t, x) ↦ f t x` on `T × P` is piecewise linear. -/
def IsPLFamily {T : Set U} {P : Set V} {Q : Set W} (f : T → P → Q) : Prop :=
  IsPL fun z : (T ×ˢ P : Set (U × V)) => f ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩

/-- A constant family. -/
theorem IsPL.isPLFamily {T : Set U} {P : Set V} {Q : Set W} {f : P → Q} (hf : IsPL f) :
    IsPLFamily fun _ : T => f :=
  hf.comp isPL_prod_snd

/-- The composites of two families. -/
theorem IsPLFamily.comp {T : Set U} {P : Set V} {Q : Set W} {R : Set W'} {g : T → Q → R}
    {f : T → P → Q} (hg : IsPLFamily g) (hf : IsPLFamily f) : IsPLFamily fun t => g t ∘ f t :=
  IsPL.comp hg (isPL_prod_fst.prodMk hf)

/-- The family obtained by a change of parameter. -/
theorem IsPLFamily.comp_param {T : Set U} {T' : Set U'} {P : Set V} {Q : Set W} {f : T → P → Q}
    (hf : IsPLFamily f) {θ : T' → T} (hθ : IsPL θ) : IsPLFamily fun t => f (θ t) :=
  IsPL.comp hf ((hθ.comp isPL_prod_fst).prodMk isPL_prod_snd)

/-- A piecewise-linear family is continuous in parameter and point together. -/
theorem IsPLFamily.continuous_uncurry {T : Set U} {P : Set V} {Q : Set W} {f : T → P → Q}
    (hf : IsPLFamily f) : Continuous (uncurry f) :=
  (IsPL.continuous hf).comp
    (by fun_prop : Continuous fun z : T × P => (⟨(z.1, z.2), z.1.2, z.2.2⟩ : (T ×ˢ P : Set _)))

/-- The map of standard simplices given by a map of their vertices. -/
theorem isPL_stdSimplex_map {m n : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) :
    IsPL (stdSimplex.map (S := ℝ) θ) :=
  isPL_of_affine (stdSimplex.continuous_map θ) (FunOnFinite.linearMap ℝ ℝ θ).toAffineMap
    fun _ => rfl

variable {k : ℕ} (X Y : Manifold (k + 1))

/-- The singular simplices `σ` of the space of homeomorphisms from `X` to `Y` that extend the
homeomorphism `φ` of the boundaries and are piecewise linear: `σ t x` is piecewise linear in `t` and
`x` together. -/
def homeoSimplices (φ : PLHomeo X.boundary.carrier Y.boundary.carrier) :
    (TopCat.toSSet.obj (.of (HomeomorphSpace X Y))).Subcomplex where
  obj j := {σ | IsPLFamily (fun t => ⇑(TopCat.toSSetObjEquiv _ j σ t).1.1) ∧
    ∀ t x, (TopCat.toSSetObjEquiv _ j σ t).1.1 (X.incl x) = Y.incl (φ x)}
  map _ _ hσ := ⟨hσ.1.comp_param (isPL_stdSimplex_map _), fun _ => hσ.2 _⟩

/-- The complex `C_*(Homeo(X → Y))` of **singular chains on the space of homeomorphisms** from `X`
to `Y`.  All its chains extend a fixed homeomorphism `φ` of the boundaries.  Manifolds are piecewise
linear, and so are their homeomorphisms and the families of these.

See more: morrison-walker-blob-complex p.34 ; morrison-walker-blob-complex p.40 ; morrison-walker-blob-complex p.5
Convention: all is piecewise linear (p.5), so the space of homeomorphisms is, as usual, given by its piecewise-linear families (p.105): the singular simplices that are piecewise linear jointly in parameter and point; simplices only, as p.40 permits further cells just for convenience; dimension ≥ 1. -/
def homeoChains (K : Type w) [CommRing K] (X Y : Manifold (k + 1))
    (φ : PLHomeo X.boundary.carrier Y.boundary.carrier) : ChainComplex (ModuleCat.{w} K) ℕ :=
  (SSet.uliftFunctor.{w}.obj (homeoSimplices X Y φ)).chainComplex (ModuleCat.of K K)

namespace homeoSimplices

variable {X Y} {φ : PLHomeo X.boundary.carrier Y.boundary.carrier} {j : SimplexCategoryᵒᵖ}

/-- The homeomorphism at the parameter `t`, as a map. -/
def eval (σ : (homeoSimplices X Y φ).obj j) (t : stdSimplex ℝ (Fin (j.unop.len + 1))) : X → Y :=
  (TopCat.toSSetObjEquiv _ j σ.1 t).1.1

theorem isPLFamily_eval (σ : (homeoSimplices X Y φ).obj j) : IsPLFamily (eval σ) := σ.2.1

theorem bijective_eval (σ : (homeoSimplices X Y φ).obj j) (t) : Bijective (eval σ t) :=
  ⟨(TopCat.toSSetObjEquiv _ j σ.1 t).1.2.injective, (TopCat.toSSetObjEquiv _ j σ.1 t).2⟩

theorem eval_incl (σ : (homeoSimplices X Y φ).obj j) (t) (x : X.boundary) :
    eval σ t (X.incl x) = Y.incl (φ x) := σ.2.2 t x

theorem ext {σ τ : (homeoSimplices X Y φ).obj j} (h : eval σ = eval τ) : σ = τ :=
  Subtype.ext <| (TopCat.toSSetObjEquiv _ j).injective <| ContinuousMap.ext fun t =>
    Subtype.ext <| Subtype.ext <| DFunLike.coe_injective (congrFun h t)

/-- The simplex given by a piecewise-linear family of bijections. -/
def mk (f : stdSimplex ℝ (Fin (j.unop.len + 1)) → X → Y) (hf : IsPLFamily f)
    (hb : ∀ t, Bijective (f t)) (hφ : ∀ t x, f t (X.incl x) = Y.incl (φ x)) :
    (homeoSimplices X Y φ).obj j :=
  have := isCompact_iff_compactSpace.1 X.isCompact
  have hc (t) : Continuous (f t) := hf.continuous_uncurry.comp (.prodMk_right t)
  ⟨(TopCat.toSSetObjEquiv _ j).symm
    ⟨fun t => ⟨⟨⟨f t, hc t⟩, (Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ (hb t))
        (hc t)).isOpenEmbedding⟩, (hb t).2⟩,
      .subtype_mk (.subtype_mk
        (ContinuousMap.continuous_of_continuous_uncurry _ hf.continuous_uncurry) _) _⟩,
    by simpa using hf, by simpa using hφ⟩

end homeoSimplices

variable {X Y} in
/-- The `0`-simplex of the space of homeomorphisms that is given by `f`, as a chain.

See more: morrison-walker-blob-complex p.40 -/
def homeoChains.single (K : Type w) [CommRing K]
    {φ : PLHomeo X.boundary.carrier Y.boundary.carrier} (f : PLHomeo X.carrier Y.carrier)
    (hf : ∀ x, f (X.incl x) = Y.incl (φ x)) : (homeoChains K X Y φ).X 0 :=
  simplexChain K (K := SSet.uliftFunctor.{w}.obj (homeoSimplices X Y φ)) (n := 0)
    ⟨homeoSimplices.mk (fun _ => f) f.isPL.isPLFamily (fun _ => EquivLike.bijective f) fun _ => hf⟩

variable {X} in
/-- A homeomorphism that fixes the boundary points extends the identity of the boundary. -/
theorem Manifold.apply_incl_of_fixes {f : PLHomeo X.carrier X.carrier}
    (hf : f ∈ fixingSubgroup (PLHomeo X.carrier X.carrier)
      (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier))
    (x : X.boundary) : f (X.incl x) = X.incl ((1 : PLHomeo X.boundary.carrier _) x) :=
  hf ⟨X.incl x, x.2⟩

end PLBlob

end
