import Canon.AlgebraicTopology.Quasicategory.JoinSlice.Sanity
import Canon.InfinityFoundations.KanExtension.Sanity
import Canon.Published2.InfinityCat.SliceOverVertexCone

/-!
# Tests for the tautological cone on an overcategory

* `ι₀_sliceOverVertexCone`, `ι₁_sliceOverVertexCone`: the cone goes from the projection to the
  constant functor at the object.
* `sliceOverVertexCone_app`: its values on all simplices; `sliceOverVertexCone_edge`: its component
  at an object of the overcategory.
* `exists_sliceOverVertexCone_edge_eq`: the components are all morphisms that end at the object.
* `exists_sliceOverVertexCone_nerve`: the components in the nerve of a category.
-/

namespace Published2.InfinityCat.SliceOverVertexConeSanity

open CategoryTheory MonoidalCategory Simplicial Opposite SSet.JoinSliceSanity
open AugmentedSimplexCategory (inclusion inl' inr')

universe u

variable {C : SSet.{u}}

/-- The cone starts at the projection of the overcategory. -/
theorem ι₀_sliceOverVertexCone (x : C _⦋0⦌) :
    SSet.ι₀ ≫ sliceOverVertexCone x = Export.sliceOverVertexForget x :=
  InfinityFoundations.KanExtensionSanity.ι₀_sliceOverCone x

/-- The cone ends at the constant functor at the object. -/
theorem ι₁_sliceOverVertexCone (x : C _⦋0⦌) :
    SSet.ι₁ ≫ sliceOverVertexCone x = SSet.const x :=
  InfinityFoundations.KanExtensionSanity.ι₁_sliceOverCone x

/-- The simplex of `Δ[n] ⋆ Δ[0] = Δ[n + 1]` with vertices `i` at time `0` and the cone point at
time `1`. -/
def toCone {n : ℕ} (t : ⦋n⦌ ⟶ ⦋1⦌) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom
    { toFun i := if t.toOrderHom i = 0 then i.castSucc else Fin.last (n + 1)
      monotone' i j hij := by
        have ht := t.toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact Fin.castSucc_le_castSucc_iff.2 hij
        · exact Fin.le_last _
        · exact absurd (le_antisymm (hj ▸ ht) (Fin.zero_le _)) hi
        · exact le_rfl }

/-- The cone on an `n`-simplex of the overcategory, which is an `(n + 1)`-simplex of `C` with last
vertex `x`, is this `(n + 1)`-simplex with its last vertex spread over the end `1`. -/
theorem sliceOverVertexCone_app (x : C _⦋0⦌) {n : ℕ} (v : (SSet.sliceOverVertex x) _⦋n⦌)
    (t : ⦋n⦌ ⟶ ⦋1⦌) :
    (sliceOverVertexCone x).app (op ⦋n⦌) ((v, SSet.stdSimplex.objEquiv.symm t) :
        (SSet.sliceOverVertex x ⊗ Δ[1]) _⦋n⦌) =
      C.map (toCone t).op (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : C _⦋n + 1⦌) := by
  change C.map _ (InfinityFoundations.coneOver v) = _
  refine congrArg (fun g ↦ C.map (Quiver.Hom.op g) (InfinityFoundations.coneOver v))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  change (if t.toOrderHom i = 0 then (inl' ⦋n⦌ ⦋0⦌).toOrderHom i
      else (inr' ⦋n⦌ ⦋0⦌).toOrderHom 0) =
    if t.toOrderHom i = 0 then i.castSucc else Fin.last (n + 1)
  rw [AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval]
  rfl

/-- The component of the cone at an object of the overcategory, which is a morphism that ends at
`x`, is that morphism. -/
theorem sliceOverVertexCone_edge (x : C _⦋0⦌) (v : (SSet.sliceOverVertex x) _⦋0⦌) :
    (sliceOverVertexCone x).app (op ⦋1⦌) (((SSet.sliceOverVertex x).σ 0 v,
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (SSet.sliceOverVertex x ⊗ Δ[1]) _⦋1⦌) =
      (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : C _⦋1⦌) := by
  refine (sliceOverVertexCone_app x ((SSet.sliceOverVertex x).σ 0 v) (𝟙 ⦋1⦌)).trans ?_
  let g : ⦋1 + 1⦌ ⟶ ⦋0 + 1⦌ :=
    WithInitial.down (inclusion.map (SimplexCategory.σ (0 : Fin 1)) ▷ WithInitial.of ⦋0⦌)
  have h : toCone (𝟙 ⦋1⦌) ≫ g = 𝟙 ⦋1⦌ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    fin_cases i <;> rfl
  have key (y : C _⦋1⦌) : C.map (toCone (𝟙 ⦋1⦌)).op (C.map g.op y) = y := by
    rw [← Functor.map_comp_apply, ← op_comp, h, op_id, Functor.map_id_apply]
  exact key (v.1.app (op (WithInitial.of ⦋0⦌)) pt0)

/-- The components of the cone are exactly the morphisms that end at `x`. -/
theorem exists_sliceOverVertexCone_edge_eq (x : C _⦋0⦌) (e : C _⦋1⦌) :
    (∃ v : (SSet.sliceOverVertex x) _⦋0⦌,
      (sliceOverVertexCone x).app (op ⦋1⦌) (((SSet.sliceOverVertex x).σ 0 v,
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (SSet.sliceOverVertex x ⊗ Δ[1]) _⦋1⦌) = e) ↔
      C.δ 0 e = x := by
  simp_rw [sliceOverVertexCone_edge]
  exact SSet.sliceOverVertex_vertex_iff x e

/-- In the nerve of a category every morphism `f : a ⟶ b` is the component of the cone over `b` at
an object of the overcategory. -/
theorem exists_sliceOverVertexCone_nerve {D : Type u} [Category.{u} D] {a b : D} (f : a ⟶ b) :
    ∃ v : (SSet.sliceOverVertex (C := nerve D) (ComposableArrows.mk₀ b)) _⦋0⦌,
      (sliceOverVertexCone (C := nerve D) (ComposableArrows.mk₀ b)).app (op ⦋1⦌)
        ((((SSet.sliceOverVertex (C := nerve D) (ComposableArrows.mk₀ b)).σ 0 v,
          SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) :
            (SSet.sliceOverVertex (C := nerve D) (ComposableArrows.mk₀ b) ⊗ Δ[1]) _⦋1⦌)) =
        ComposableArrows.mk₁ f :=
  (exists_sliceOverVertexCone_edge_eq _ _).2 (ComposableArrows.ext₀ rfl)

end Published2.InfinityCat.SliceOverVertexConeSanity
