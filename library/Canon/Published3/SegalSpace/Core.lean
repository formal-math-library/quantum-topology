import Canon.HigherCat.CompleteSegalSpace
import Canon.HigherCat.GroupoidAbove
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Invertible morphisms and maximal subspaces of Segal spaces

An n-fold Segal space contains the groupoid above its `k`-morphisms, what is left when the higher
morphisms that are not invertible are discarded, and an n-uple Segal space has an underlying n-fold
Segal space. This file has the maps that come with these constructions, and a second description of
the invertible arrows of a Segal space `W`, as points of `W_3` that present inverses of an arrow on
both sides.

## Main definitions

* `Published3.SegalSpace.groupoidι`, `Published3.SegalSpace.groupoidLift`,
  `Published3.SegalSpace.groupoidMap`: the inclusion of the groupoid above the `k`-morphisms, its
  universal property and its functoriality.
* `Published3.SegalSpace.underlyingι`: the map from the underlying n-fold Segal space.
* `Published3.SegalSpace.inverseData`, `Published3.SegalSpace.toInverseData`: arrows with an inverse
  on each side, and the map from objects to them.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Published3.SegalSpace

section Groupoid

variable {n : ℕ} (k : ℕ) {X Y : NUpleSimplicialSpace.{u} n}

variable (X) in
/-- The inclusion in an n-fold Segal space of the groupoid above its `k`-morphisms; for `k = 0` this
is the inclusion of the underlying ∞-groupoid.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: stated for every n-uple simplicial space and every `k`; the source has `k = 0`. -/
def groupoidι : groupoidAbove k X ⟶ X :=
  groupoidAbove.inclusion k X

/-- A point of a level is cut out of itself by the identities. -/
theorem part_id (X : NUpleSimplicialSpace.{u} n) (i : Fin n → SimplexCategory)
    (s : (X.obj (op i)) _⦋0⦌) : groupoidAbove.part X (m := op i) (𝟙 i) (𝟙 ⦋0⦌) s = s :=
  (congrArg (fun α => α.app (op ⦋0⦌) ((X.obj (op i)).map (𝟙 _) s)) (X.map_id (op i))).trans
    (ConcreteCategory.congr_hom ((X.obj (op i)).map_id (op ⦋0⦌)) s)

/-- Maps of n-uple simplicial spaces commute with cutting points out of simplices. -/
theorem part_app (f : Y ⟶ X) {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ}
    {i : Fin n → SimplexCategory} (g : i ⟶ m.unop) (v : ⦋0⦌ ⟶ Δ.unop) (s : (Y.obj m).obj Δ) :
    groupoidAbove.part X g v ((f.app m).app Δ s) =
      (f.app (op i)).app (op ⦋0⦌) (groupoidAbove.part Y g v s) := by
  have h₁ : (X.obj m).map v.op ((f.app m).app Δ s) =
      (f.app m).app (op ⦋0⦌) ((Y.obj m).map v.op s) :=
    (NatTrans.naturality_apply (f.app m) v.op s).symm
  exact (congrArg ((X.map g.op).app (op ⦋0⦌)) h₁).trans
    (congrArg (fun α => α.app (op ⦋0⦌) ((Y.obj m).map v.op s)) (f.naturality g.op)).symm

/-- A map that sends the `j`-morphisms to invertible `j`-morphisms for all `j > k` has its values in
the groupoid above the `k`-morphisms. -/
theorem range_app_le (f : Y ⟶ X) (hf : ∀ j : ℕ, k < j → j ≤ n →
    ∀ e : (Y.obj (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
      IsInvertible (X.cellLine j) ((f.app _).app (op ⦋0⦌) e)) (m : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range (f.app m) ≤ groupoidAbove.level k X m := by
  rintro Δ _ ⟨s, rfl⟩ v j hkj hjn g
  rw [part_app]
  exact hf j hkj hjn _

/-- The factorization through the groupoid above the `k`-morphisms of `X` of a map `f` from `Y` to
`X` that sends the `j`-morphisms of `Y` to invertible `j`-morphisms for all `j > k`.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: for a strict map `f`, and for every `k`; in the source `k = 0` and every morphism of `Y` is invertible. -/
def groupoidLift (f : Y ⟶ X) (hf : ∀ j : ℕ, k < j → j ≤ n →
    ∀ e : (Y.obj (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
      IsInvertible (X.cellLine j) ((f.app _).app (op ⦋0⦌) e)) : Y ⟶ groupoidAbove k X where
  app m := SSet.Subcomplex.lift (f.app m) (range_app_le k f hf m)
  naturality m m' h := by
    ext Δ s
    exact Subtype.ext (congrArg (fun α => α.app Δ s) (f.naturality h))

/-- The map of groupoids above the `k`-morphisms induced by a map `f`, which sends invertible
morphisms to invertible morphisms.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: the functoriality that the universal property of the source gives; for strict maps, and for every `k`. -/
def groupoidMap (f : Y ⟶ X) : groupoidAbove k Y ⟶ groupoidAbove k X where
  app m := SSet.Subcomplex.lift ((groupoidAbove.level k Y m).ι ≫ f.app m)
    (range_app_le k (groupoidAbove.inclusion k Y ≫ f) (fun j hkj hjn e =>
      IsInvertible.map (X := Y.cellLine j) (X' := X.cellLine j)
        { app := fun a => f.app (op ((cellIndexFunctor j n).obj (a.unop, ⦋0⦌)))
          naturality := fun _ _ _ => f.naturality _ }
        ((congrArg (IsInvertible (Y.cellLine j)) (part_id Y _ e.1)).mp
          (e.2 (𝟙 _) j hkj hjn (𝟙 _)))) m)
  naturality m m' h := by
    ext Δ s
    exact Subtype.ext (congrArg (fun α => α.app Δ s.1) (f.naturality h))

end Groupoid

/-- The map from the underlying n-fold Segal space of an n-uple Segal space `X` to `X`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.18
Convention: stated for every n-uple simplicial space; it is the counit of the source's adjunction between n-fold and n-uple Segal spaces. -/
noncomputable def underlyingι {n : ℕ} (X : NUpleSimplicialSpace.{u} n) :
    (underlyingSegal n).obj X ⟶ X :=
  (underlyingSegalCounit n).app X

variable (W : SimplicialObject SSet.{u})

/-- The arrows `g` of a Segal space `W` together with an inverse on each side: the simplices `H` of
`W_3` whose edge from the vertex `0` to the vertex `2` is the identity of the target of `g` and
whose edge from the vertex `1` to the vertex `3` is the identity of the source of `g`, where `g` is
the edge of `H` from the vertex `1` to the vertex `2`.

See more: rezk-model-homotopy-theory p.13
Convention: the source's lifts `H` of the points `(s_0 d_1 g, g, s_0 d_0 g)` along the map from `W_3` to the space of zigzags; stated for every simplicial space. -/
def inverseData : (W _⦋3⦌).Subcomplex where
  obj m := {H |
    (W.map (SimplexCategory.mkOfLe 0 2 (by decide)).op).app m H =
      (W.map (SimplexCategory.mkOfLe 1 2 (by decide)).op ≫ W.δ 0 ≫ W.σ 0).app m H ∧
    (W.map (SimplexCategory.mkOfLe 1 3 (by decide)).op).app m H =
      (W.map (SimplexCategory.mkOfLe 1 2 (by decide)).op ≫ W.δ 1 ≫ W.σ 0).app m H}
  map f H h := by
    have key {K L : SSet.{u}} {α β : K ⟶ L} {x : K.obj _} (h : α.app _ x = β.app _ x) :
        α.app _ (K.map f x) = β.app _ (K.map f x) :=
      (NatTrans.naturality_apply α f x).trans ((congrArg (L.map f) h).trans
        (NatTrans.naturality_apply β f x).symm)
    exact ⟨key h.1, key h.2⟩

/-- The canonical map from the objects of a Segal space `W` to the arrows with an inverse on each
side, which sends an object to its identity arrow, its own inverse: the totally degenerate simplex
of `W_3`. A Reedy fibrant Segal space is complete exactly when this map is a weak equivalence.

See more: rezk-model-homotopy-theory p.13
See more: schommer-pries-invertible-tft p.32
Convention: stated for every simplicial space. -/
def toInverseData : W _⦋0⦌ ⟶ (inverseData W : SSet.{u}) :=
  SSet.Subcomplex.lift (W.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op) (by
    have h (θ : ⦋1⦌ ⟶ ⦋3⦌) (i : Fin 2) :
        W.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op ≫ W.map θ.op =
          W.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op ≫
            W.map (SimplexCategory.mkOfLe 1 2 (by decide)).op ≫ W.δ i ≫ W.σ 0 := by
      simp only [SimplicialObject.δ, SimplicialObject.σ, ← W.map_comp, ← op_comp]
      exact congrArg (fun t => W.map (Quiver.Hom.op t)) (Subsingleton.elim _ _)
    rintro m _ ⟨x, rfl⟩
    exact ⟨congrArg (fun α => α.app m x) (h _ _), congrArg (fun α => α.app m x) (h _ _)⟩)

end Published3.SegalSpace
