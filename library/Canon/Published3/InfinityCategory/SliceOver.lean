import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Canon.InfinityCat.FullSubcomplex

/-!
# Projection, restriction and identity objects of the slice over a diagram

An `n`-simplex of the slice `C_{/p}` over a diagram `p : L ⟶ C` is a map `Δ[n] ⋆ L ⟶ C` that
restricts to `p` on `L`.  Restricting it to `Δ[n]` gives the projection `C_{/p} ⟶ C`, and
restricting it to `Δ[n] ⋆ K` along a map `i : K ⟶ L` gives a map to the slice over `i ≫ p`.  For a
full subcategory `C⁰` of `C` the fibre product `C⁰_{/p}` of `C_{/p}` and `C⁰` over `C` consists of
the objects of `C⁰` over `p`; restriction along `i` maps it to `C⁰_{/ip}`.

## Main definitions

* `SliceOver.forget p`: the projection `C_{/p} ⟶ C`.
* `SliceOver.restrict i p`: the restriction `C_{/p} ⟶ C_{/ip}`.
* `SliceOver.full P p`: the fibre product `C⁰_{/p}`, for `C⁰` the full subcategory on `P`.
* `SliceOver.fullRestrict P i p`: the restriction `C⁰_{/p} ⟶ C⁰_{/ip}`.
* `SliceOver.identity x`: the identity of `x`, as an object of the slice `C_{/x}`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inr)

namespace Published3.SliceOver

variable {K L C : SSet.{u}}

/-- The projection `C_{/p} ⟶ C` from the slice over a diagram `p : L ⟶ C`: a simplex, given by a
map `Δ[n] ⋆ L ⟶ C` that restricts to `p` on `L`, goes to its restriction to `Δ[n]`, which is its
component at the empty simplex of `L`.

Original citation: Riehl (2014), Categorical homotopy theory, p.251.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition 1.2.9.2; Proposition 2.1.2.1 (map
X_{/p} → X_{/p_0}) ; lurie-htt p.289 -/
noncomputable def forget (p : L ⟶ C) : SSet.sliceOver p ⟶ C where
  app n := ↾fun η ↦
    (equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj C)).map (ρ_ (inclusion.obj n.unop)).inv.op
        (η.1.app (op WithInitial.star) (Limits.Types.terminalIso.inv PUnit.unit))
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun η ↦ ?_
    let C' := equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj C)
    let y : C'.obj (op (inclusion.obj n.unop ⊗ WithInitial.star)) :=
      η.1.app (op WithInitial.star) (Limits.Types.terminalIso.inv PUnit.unit)
    change C'.map (ρ_ (inclusion.obj m.unop)).inv.op
        (C'.map (inclusion.map θ.unop ▷ WithInitial.star).op y) =
      C'.map (inclusion.map θ.unop).op (C'.map (ρ_ (inclusion.obj n.unop)).inv.op y)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    exact congrArg (fun g ↦ C'.map g.op y)
      (MonoidalCategory.rightUnitor_inv_naturality (inclusion.map θ.unop)).symm

/-- The restriction `C_{/p} ⟶ C_{/ip}` of the slice over a diagram `p : L ⟶ C` along a map
`i : K ⟶ L`: a simplex, given by a map `Δ[n] ⋆ L ⟶ C`, goes to its composite with `Δ[n] ⋆ i`.

Original citation: Riehl (2014), Categorical homotopy theory, p.251.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition 1.2.9.2; Proposition 2.1.2.1 (map
X_{/p} → X_{/p_0}) ; lurie-htt p.78 -/
noncomputable def restrict (i : K ⟶ L) (p : L ⟶ C) :
    SSet.sliceOver p ⟶ SSet.sliceOver (i ≫ p) where
  app n := ↾fun η ↦ ⟨equivAugmentedSimplicialObject.inverse.map
    ((SimplicialObject.trivAugmentation _).map i) ≫ η.1, fun b σ ↦ by
      rw [Functor.map_comp, Functor.map_comp]
      exact η.2 b _⟩

/-- The slice `C⁰_{/p}` over a diagram `p : L ⟶ C` of the objects in a full subcategory `C⁰` of
`C`, the one on a set `P` of objects: the fibre product of `C_{/p}` and `C⁰` over `C`.  Its
simplices are the maps `Δ[n] ⋆ L ⟶ C` that restrict to `p` on `L` and send the vertices of `Δ[n]`
to elements of `P`.

See more: lurie-htt p.289
Convention: defined for every simplicial set `C`, with `C⁰` its full simplicial subset on `P`. -/
noncomputable def full (P : Set (C _⦋0⦌)) (p : L ⟶ C) : (SSet.sliceOver p).Subcomplex :=
  (InfinityCat.fullSubcomplex C P).preimage (forget p)

/-- Restriction along `i` does not change the restriction to `Δ[n]`. -/
lemma restrict_forget (i : K ⟶ L) (p : L ⟶ C) :
    restrict i p ≫ forget (i ≫ p) = forget p := by
  ext n η
  refine congrArg ((equivAugmentedSimplicialObject.inverse.obj
      ((SimplicialObject.trivAugmentation _).obj C)).map (ρ_ (inclusion.obj n.unop)).inv.op)
    (congrArg (η.1.app (op WithInitial.star)) ?_)
  exact Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)

/-- The restriction `C⁰_{/p} ⟶ C⁰_{/ip}` along a map `i : K ⟶ L`, for a diagram `p : L ⟶ C` and
the full subcategory `C⁰` of `C` on a set `P` of objects.

Original citation: Riehl (2014), Categorical homotopy theory, p.251.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition 1.2.9.2; Proposition 2.1.2.1 (map
X_{/p} → X_{/p_0}) ; lurie-htt p.289 -/
noncomputable def fullRestrict (P : Set (C _⦋0⦌)) (i : K ⟶ L) (p : L ⟶ C) :
    (full P p : SSet.{u}) ⟶ full P (i ≫ p) :=
  SSet.Subcomplex.lift ((full P p).ι ≫ restrict i p) (by
    rintro n _ ⟨⟨x, hx⟩, rfl⟩
    rw [full, ← restrict_forget i p] at hx
    exact hx)

/-- The operator from a finite ordinal, possibly empty, to `[0]`. -/
def toPoint (b : AugmentedSimplexCategory) : b ⟶ .of ⦋0⦌ :=
  match b with
  | .of k => (SimplexCategory.const k ⦋0⦌ 0 : k ⟶ ⦋0⦌)
  | .star => WithInitial.starInitial.to _

/-- There is one operator from a finite ordinal to `[0]`. -/
lemma eq_toPoint {b : AugmentedSimplexCategory} (f : b ⟶ .of ⦋0⦌) : f = toPoint b := by
  cases b with
  | of k => exact Subsingleton.elim (α := k ⟶ ⦋0⦌) f _
  | star => exact WithInitial.starInitial.hom_ext f _

/-- The identity of a vertex `x`, as an object of the slice `C_{/x}`: the degenerate edge at `x`,
that is the map `Δ[1] = Δ[0] ⋆ Δ[0] ⟶ C` constant at `x`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.166.
See more: Lurie, Kerodon, Notation 4.3.5.6; Proposition 4.6.7.22 (tag 02J2) -/
noncomputable def identity (x : C _⦋0⦌) : (SSet.sliceOverVertex x) _⦋0⦌ :=
  let C' := equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation _).obj C)
  let x' : C'.obj (op (.of ⦋0⦌)) := x
  ⟨{ app b := ↾fun _ ↦ C'.map (toPoint (.of ⦋0⦌ ⊗ b.unop)).op x'
     naturality a b f := ConcreteCategory.hom_ext _ _ fun _ ↦
      (congrArg (fun g ↦ C'.map g.op x') (eq_toPoint _).symm).trans
        (Functor.map_comp_apply C' _ (.of ⦋0⦌ ◁ f.unop).op x') }, by
    rintro ⟨b⟩ y
    refine (Functor.map_comp_apply C' _ (inr (.of ⦋0⦌) b).op x').symm.trans ?_
    refine (congrArg (fun g ↦ C'.map g.op x') (eq_toPoint _)).trans ?_
    cases b with
    | of k => rfl
    | star => exact Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)⟩

end Published3.SliceOver
