/-
Functors over a base that preserve coCartesian edges, and families of such functors.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Functors over a base that preserve coCartesian edges

For two maps `p : X ⟶ S` and `q : Y ⟶ S` of simplicial sets, such as the projections of two relative
nerves to the nerve of their index category, the maps `X ⟶ Y` over `S` that carry coCartesian edges
to coCartesian edges are the vertices of a simplicial set. Its mapping property says that a map
from `K` into it is the same as a family of such functors with parameters in `K`.

## Main definitions

* `Published.InfinityCat.coCartesianFunctors p q`: the simplicial set of these functors.
* `Published.InfinityCat.IsFunctorFamily p q h`: `h : X ⊗ K ⟶ Y` is a family of these functors.
* `Published.InfinityCat.curryFamily`: the families with parameters in `K` are the maps from `K` to
  the simplicial set of these functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace Published.InfinityCat

open _root_.InfinityCat

variable {X Y S K : SSet.{u}}

/-- The simplicial set of functors from `p : X ⟶ S` to `q : Y ⟶ S` that preserve coCartesian edges:
in the simplicial set of maps from `X` to `Y`, the simplices that lie over the vertex `p` of the
maps from `X` to `S` and all of whose vertices carry `p`-coCartesian edges to `q`-coCartesian edges.

See more: lurie-htt p.172
Convention: the coCartesian dual of the source's simplicial set of marked maps over `S`, with the coCartesian edges marked; `p` and `q` may be any maps. -/
noncomputable def coCartesianFunctors (p : X ⟶ S) (q : Y ⟶ S) : ((ihom X).obj Y).Subcomplex :=
  fibre ((ihom X).map q) (homVertexEquiv X S p) ⊓
    fullSubcomplex ((ihom X).obj Y)
      {F | ∀ e : X _⦋1⦌, IsCoCartesianEdge p e →
        IsCoCartesianEdge q (((homVertexEquiv X Y).symm F).app _ e)}

/-- A map `h : X ⊗ K ⟶ Y` is a family of functors from `p : X ⟶ S` to `q : Y ⟶ S` that preserve
coCartesian edges if it lies over `S` and, for every vertex `k` of `K`, the map `h (-, k)` carries
`p`-coCartesian edges to `q`-coCartesian edges. -/
def IsFunctorFamily (p : X ⟶ S) (q : Y ⟶ S) (h : X ⊗ K ⟶ Y) : Prop :=
  h ≫ q = fst X K ≫ p ∧ ∀ (k : K _⦋0⦌) (e : X _⦋1⦌), IsCoCartesianEdge p e →
    IsCoCartesianEdge q ((lift (𝟙 X) (SSet.const k) ≫ h).app _ e)

/-- The functor that the curried map of `h : X ⊗ K ⟶ Y` takes at a vertex `k` is `h (-, k)`. -/
theorem homVertexEquiv_symm_curry_app (h : X ⊗ K ⟶ Y) (k : K _⦋0⦌) :
    (homVertexEquiv X Y).symm ((MonoidalClosed.curry h).app _ k) =
      lift (𝟙 X) (SSet.const k) ≫ h :=
  rfl

/-- The constant family at `p` curries to the constant map at `p`. -/
theorem curry_fst_comp (p : X ⟶ S) :
    MonoidalClosed.curry (fst X K ≫ p) = SSet.const (homVertexEquiv X S p) := by
  apply SSet.hom_ext
  intro ⟨⟨k⟩⟩
  rfl

/-- The curried map of a family of functors that preserve coCartesian edges takes values in these
functors. -/
theorem range_curry_le {p : X ⟶ S} {q : Y ⟶ S} {h : X ⊗ K ⟶ Y} (hh : IsFunctorFamily p q h) :
    Subcomplex.range (MonoidalClosed.curry h) ≤ coCartesianFunctors p q := by
  refine le_inf (range_le_fibre _ _ _ ?_) ?_
  · rw [← MonoidalClosed.curry_natural_right, hh.1, curry_fst_comp]
  · rintro Δ _ ⟨k, rfl⟩ v e he
    rw [← NatTrans.naturality_apply, homVertexEquiv_symm_curry_app]
    exact hh.2 _ e he

/-- A map into the functors that preserve coCartesian edges comes from a family of them. -/
theorem isFunctorFamily_uncurry {p : X ⟶ S} {q : Y ⟶ S} (F : K ⟶ coCartesianFunctors p q) :
    IsFunctorFamily p q (MonoidalClosed.uncurry (F ≫ (coCartesianFunctors p q).ι)) := by
  have hc := MonoidalClosed.curry_uncurry (F ≫ (coCartesianFunctors p q).ι)
  constructor
  · have hF : (coCartesianFunctors p q).ι ≫ (ihom X).map q = SSet.const (homVertexEquiv X S p) := by
      rw [← Subcomplex.homOfLE_ι (show coCartesianFunctors p q ≤ _ from inf_le_left),
        Category.assoc, fibre_ι_comp, comp_const]
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_natural_right, hc, Category.assoc, hF, comp_const, curry_fst_comp]
  · intro k e he
    rw [← homVertexEquiv_symm_curry_app, hc]
    simpa using (F.app _ k).2.2 (𝟙 _) e he

/-- The **mapping property** of the simplicial set of functors that preserve coCartesian edges: a
family `h` of such functors with parameters in `K` is the same as a map from `K` to it, which sends
a vertex `k` to the functor `h (-, k)`.

See more: lurie-htt p.172
Convention: the source's mapping property in its coCartesian dual; of the edges of `K` only the degenerate ones are marked. -/
noncomputable def curryFamily {p : X ⟶ S} {q : Y ⟶ S} :
    {h : X ⊗ K ⟶ Y // IsFunctorFamily p q h} ≃ (K ⟶ coCartesianFunctors p q) where
  toFun h := Subcomplex.lift (MonoidalClosed.curry h.1) (range_curry_le h.2)
  invFun F := ⟨_, isFunctorFamily_uncurry F⟩
  left_inv _ := Subtype.ext <|
    (congrArg MonoidalClosed.uncurry (Subcomplex.lift_ι _ _)).trans (MonoidalClosed.uncurry_curry _)
  right_inv _ := (cancel_mono (coCartesianFunctors p q).ι).1 <|
    (Subcomplex.lift_ι _ _).trans (MonoidalClosed.curry_uncurry _)

/-- The map that belongs to a family is the curried map. -/
theorem curryFamily_comp_ι {p : X ⟶ S} {q : Y ⟶ S} (h : {h : X ⊗ K ⟶ Y // IsFunctorFamily p q h}) :
    curryFamily h ≫ (coCartesianFunctors p q).ι = MonoidalClosed.curry h.1 :=
  Subcomplex.lift_ι _ (range_curry_le h.2)

end Published.InfinityCat
