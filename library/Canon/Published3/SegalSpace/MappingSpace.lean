import Canon.AlgebraicTopology.SimplicialSpace.Rezk.MappingSpace
import Canon.HigherCat.HomSpace

/-!
# Mapping spaces of a Segal space as strict fibres

For objects `x_0, …, x_a` of a Segal space `W` the mapping space `map_W(x_0, …, x_a)` is the
fibre over `(x_0, …, x_a)` of the map `W_a ⟶ W_0 × ⋯ × W_0` that takes the vertices of a simplex.
For two objects it is the space of arrows from `x_0` to `x_1`. The same formula, level by level,
gives the mapping objects of a Segal space of several indices: for an (n+1)-uple simplicial space
`X` they are n-uple simplicial spaces. The fibres here are strict; the homotopy fibres are in
`Canon.HigherCat.ArrowSpace`.

## Main definitions

* `Published3.SegalSpace.chainSpace X x`: the chains of `X` through the objects `x`, with its
  inclusion `chainSpace.ι`, the restrictions `chainSpace.restrict` along maps of ordinals and the
  maps `chainSpace.map` induced by maps of `X`.
* `Published3.SegalSpace.mappingSpace X x y`: the arrows from `x` to `y`.
* `Published3.SegalSpace.mappingSpace.id X x`: the identity arrow of `x`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Published3.SegalSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The point of the level `(0, k)` of `X` that is the degenerate image of an object `x`. -/
abbrev objectImage (x : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ((X.curry _⦋0⦌).obj k) _⦋0⦌ :=
  (X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x

/-- The structure maps of `X` carry the degenerate images of an object to each other. -/
theorem map_objectImage (x : X.Obj) {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    ((X.curry _⦋0⦌).map f).app (op ⦋0⦌) (objectImage X x k) = objectImage X x k' := by
  have h : toZero ((consFunctor n).obj (⦋0⦌, k'.unop)) =
      (consFunctor n).map ((𝟙 ⦋0⦌, f.unop) :
        ((⦋0⦌, k'.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋0⦌, k.unop)) ≫
      toZero ((consFunctor n).obj (⦋0⦌, k.unop)) := hom_zeroIndex_ext _ _
  refine Eq.trans ?_ (congrArg (fun t => (X.map t.op).app (op ⦋0⦌) x) h.symm)
  rw [op_comp, X.map_comp]
  rfl

/-- The simplices of the level `(a, k)` of `X` whose `i`-th vertex, in the first direction, is the
degenerate image of the object `x i`, for every vertex `i` of `⦋a⦌`. -/
def chainSpace.level {a : ℕ} (x : Fin (a + 1) → X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ((X.curry _⦋a⦌).obj k).Subcomplex :=
  SimplicialObject.iteratedMappingSpace (X.curry.flip.obj k) fun i => objectImage X (x i) k

variable {X}

/-- A map between two levels sends simplices with the vertices `x` to simplices with the vertices
`y` when it is compatible with a map between the levels of objects, the vertex `i` being read off
from the vertex `θ i`, and that map sends the image of `x (θ i)` to the image of `y i`. -/
theorem chainSpace.range_le {Y : NUpleSimplicialSpace.{u} (n + 1)} {a b : ℕ}
    {x : Fin (a + 1) → X.Obj} {y : Fin (b + 1) → Y.Obj} {k k' : (Fin n → SimplexCategory)ᵒᵖ}
    (g : (X.curry _⦋a⦌).obj k ⟶ (Y.curry _⦋b⦌).obj k')
    (g₀ : (X.curry _⦋0⦌).obj k ⟶ (Y.curry _⦋0⦌).obj k') (θ : Fin (b + 1) → Fin (a + 1))
    (hg : ∀ i, g ≫ (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ i).op).app k' =
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (θ i)).op).app k ≫ g₀)
    (h₀ : ∀ i, g₀.app (op ⦋0⦌) (objectImage X (x (θ i)) k) = objectImage Y (y i) k') :
    SSet.Subcomplex.range ((chainSpace.level X x k).ι ≫ g) ≤ chainSpace.level Y y k' := by
  rintro m _ ⟨⟨s, hs⟩, rfl⟩
  simp only [chainSpace.level, SimplicialObject.iteratedMappingSpace, Subfunctor.iInf_obj,
    Set.mem_iInter] at hs ⊢
  intro i
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 (hs (θ i))
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, ?_⟩
  rw [← h₀]
  exact (NatTrans.naturality_apply g₀ f.op _).symm.trans ((congrArg (g₀.app m) hf).trans
    (congrArg (fun t => t.app m s) (hg i)).symm)

variable (X) in
/-- The mapping space `map_X(x_0, …, x_a)` of an (n+1)-uple simplicial space `X` through `a + 1`
objects, the space of chains with these vertices: the n-uple simplicial space whose level `k` is
the fibre, over the degenerate images of `x_0, …, x_a`, of the map
`X_{a, k} ⟶ X_{0, k} × ⋯ × X_{0, k}` taking the vertices of a simplex in the first direction.

See more: rezk-model-homotopy-theory p.12
Convention: stated for every (n+1)-uple simplicial space, level by level in its last n indices; the source's Segal spaces are the case n = 0 with Reedy fibrant `X`, where the strict fibre is also the homotopy fibre. -/
def chainSpace {a : ℕ} (x : Fin (a + 1) → X.Obj) : NUpleSimplicialSpace.{u} n where
  obj k := (chainSpace.level X x k : SSet.{u})
  map f := SSet.Subcomplex.lift ((chainSpace.level X x _).ι ≫ (X.curry _⦋a⦌).map f)
    (chainSpace.range_le _ ((X.curry _⦋0⦌).map f) id
      (fun i => (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op).naturality f)
      fun i => map_objectImage X (x i) f)
  map_id k := by
    ext m s
    apply Subtype.ext
    exact congrArg (fun α => α.app m s.1) ((X.curry _⦋a⦌).map_id k)
  map_comp f g := by
    ext m s
    apply Subtype.ext
    exact congrArg (fun α => α.app m s.1) ((X.curry _⦋a⦌).map_comp f g)

/-- The inclusion of the space of chains through given objects into the level `X_{a, •}` of all
simplices of the first direction.

See more: rezk-model-homotopy-theory p.12 -/
def chainSpace.ι {a : ℕ} (x : Fin (a + 1) → X.Obj) : chainSpace X x ⟶ X.curry _⦋a⦌ where
  app k := (chainSpace.level X x k).ι

/-- The restriction of chains along a map `θ : ⦋b⦌ ⟶ ⦋a⦌` of ordinals: a chain through the objects
`x_0, …, x_a` goes to the chain through the objects `y_i = x_{θ i}` that `X` assigns to it.

See more: rezk-model-homotopy-theory p.12 -/
def chainSpace.restrict {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) {x : Fin (a + 1) → X.Obj}
    {y : Fin (b + 1) → X.Obj} (h : ∀ i, x (θ.toOrderHom i) = y i) :
    chainSpace X x ⟶ chainSpace X y where
  app k := SSet.Subcomplex.lift ((chainSpace.level X x k).ι ≫ (X.curry.map θ.op).app k)
    (chainSpace.range_le _ (𝟙 _) θ.toOrderHom
      (fun i => by
        rw [← NatTrans.comp_app, ← X.curry.map_comp, ← op_comp, SimplexCategory.const_comp,
          Category.comp_id])
      fun i => congrArg (fun z => objectImage X z k) (h i))
  naturality k k' f := by
    ext m s
    apply Subtype.ext
    exact congrArg (fun α => α.app m s.1) ((X.curry.map θ.op).naturality f)

/-- The map of spaces of chains induced by a map `F : X ⟶ Y` that sends the objects `x_0, …, x_a`
to the objects `y_0, …, y_a`.

See more: rezk-model-homotopy-theory p.16 -/
def chainSpace.map {Y : NUpleSimplicialSpace.{u} (n + 1)} (F : X ⟶ Y) {a : ℕ}
    {x : Fin (a + 1) → X.Obj} {y : Fin (a + 1) → Y.Obj} (h : ∀ i, objMap F (x i) = y i) :
    chainSpace X x ⟶ chainSpace Y y where
  app k := SSet.Subcomplex.lift ((chainSpace.level X x k).ι ≫ ((curryMap F).app (op ⦋a⦌)).app k)
    (chainSpace.range_le _ (((curryMap F).app (op ⦋0⦌)).app k) id
      (fun i => by
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, (curryMap F).naturality]
        rfl)
      fun i => (congrArg (fun t => t.app (op ⦋0⦌) (x i))
        (F.naturality (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op)).trans
        (congrArg (fun z => objectImage Y z k) (h i)))
  naturality k k' f := by
    ext m s
    apply Subtype.ext
    exact congrArg (fun α => α.app m s.1) (((curryMap F).app (op ⦋a⦌)).naturality f)

variable (X)

/-- The mapping space `map_X(x, y)` of an (n+1)-uple simplicial space `X` between two objects: the
n-uple simplicial space whose level `k` is the fibre, over the degenerate images of `x` and `y`, of
the map `(d_1, d_0) : X_{1, k} ⟶ X_{0, k} × X_{0, k}` sending an arrow of the first direction to
its source and target.

See more: rezk-model-homotopy-theory p.11
Convention: stated for every (n+1)-uple simplicial space, level by level in its last n indices; the source's Segal spaces are the case n = 0 with Reedy fibrant `X`, where the strict fibre is also the homotopy fibre. -/
def mappingSpace (x y : X.Obj) : NUpleSimplicialSpace.{u} n :=
  chainSpace X ![x, y]

/-- The degenerate arrow `s_0 x` of the first direction is an arrow from `x` to `x`. -/
theorem chainSpace.degenerate_mem (x : X.Obj) :
    ((X.curry.σ (0 : Fin 1)).app (op (zeroIndex n))).app (op ⦋0⦌)
      (objectImage X x (op (zeroIndex n))) ∈
        (chainSpace.level X ![x, x] (op (zeroIndex n))).obj (op ⦋0⦌) := by
  rw [chainSpace.level, SimplicialObject.iteratedMappingSpace, Subfunctor.iInf_obj,
    Set.mem_iInter]
  intro i
  have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ :=
    Subsingleton.elim _ _
  have h' : X.curry.σ (0 : Fin 1) ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op = 𝟙 _ := by
    rw [SimplicialObject.σ, ← X.curry.map_comp, ← op_comp, h]
    exact X.curry.map_id _
  have hx : ![x, x] i = x := by fin_cases i <;> rfl
  rw [hx]
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, Eq.trans ?_ (congrArg (fun α =>
    (α.app (op (zeroIndex n))).app (op ⦋0⦌) (objectImage X x (op (zeroIndex n)))) h').symm⟩
  simp

/-- The identity map `id_x` of an object `x`, as an object of the mapping space from `x` to `x`:
the degenerate arrow `s_0 x` of the first direction.

See more: rezk-model-homotopy-theory p.11 -/
def mappingSpace.id (x : X.Obj) : (mappingSpace X x x).Obj :=
  ⟨((X.curry.σ (0 : Fin 1)).app (op (zeroIndex n))).app (op ⦋0⦌)
    (objectImage X x (op (zeroIndex n))), chainSpace.degenerate_mem X x⟩

end Published3.SegalSpace
