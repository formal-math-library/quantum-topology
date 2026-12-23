/-
Finite tensor categories and finite bimodule categories as algebras in the 2-category of finitely
cocomplete linear categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.StringsBase
import Canon.Lemmas.HigherFusion.GappedBoundary.FiniteEssentiallySmall
import Canon.Published3.TensorCat.BimoduleCollage
import Canon.TensorCat.TC.Cells

/-!
# Finite tensor categories as algebras in `Rex_k`

An associative algebra in a symmetric monoidal infinity-category is a functor on the opposite of the
simplex category, over the category of pointed finite sets, that preserves inert maps: its value at
`[n]` is the family of `n` copies of the algebra, and a monotone map multiplies.  A bimodule is such
a functor on the ordinals over `[1]`.  In the 2-category `Rex_k` of finitely cocomplete linear
categories these are the monoidal categories and the bimodule categories with tensor products and
actions that are right exact and linear in each variable.

More generally let `x 0, …, x N` be objects of a bicategory such that, for `i ≤ j`, the 1-cells from
`x i` to `x j` form an object of `Rex_k` and their composition is right exact and linear in each
variable.  Then the strings of 1-cells are an algebra of shape `[N]`.  A bimodule category is the
case of its collage, a bicategory with two objects.  A tensor category is the case of one object of
the collage of its regular bimodule category: the 1-cells from this object to itself.

## Main definitions

* `ComparisonTheorems.TCPresentation.RexAlgebra k J`: the algebras of shape `J` in `Rex_k`.
* `ComparisonTheorems.TCPresentation.tensorAlgebra C`: a finite tensor category as an algebra.
* `ComparisonTheorems.TCPresentation.bimoduleAlgebra M`: a finite bimodule category as a bimodule.
-/

universe w u

open CategoryTheory Limits Opposite Simplicial SSet

namespace ComparisonTheorems.TCPresentation

open InfinityCat Published2.DuskinNerve TensorCat

/-! ### Algebras in `Rex_k` -/

section Algebras

variable (k : Type w) [CommRing k]

/-- The projection of the infinity-category `Rex_k`, of finite families of finitely cocomplete
`k`-linear categories and functors of several variables, to the nerve of the category of pointed
finite sets.  A family of `n` categories lies over `{*, 1, …, n}`. -/
def rexBase : duskinNerve (RexOp.{w} k) ⟶ NFin.{w + 2} :=
  firstRow (RexOp.{w} k) ≫ (rowsProj (RexOp.proj k)).app (op fun _ => ⦋0⦌)

/-- The *algebras of shape* `J` in `Rex_k`, for an ordinal `J`.  The monoidal infinity-category
`Rex_k` is the pullback of the infinity-category `Rex_k` along the cut functor, which sends an
ordinal `[n]` to the pointed set of its `n` steps.  An algebra of shape `J` is the map to `Rex_k`
under an algebra `A` in this monoidal infinity-category: a map from the nerve of the opposite of the
category of ordinals over `J` that lies over the nerve of the opposite of the simplex category and
preserves inert edges.  This map determines `A`
(`ComparisonTheorems.TCPresentation.exists_equiv_rexAlgebra`).  The algebras of shape `[0]` are the
associative algebras, and those of shape `[1]` are the bimodules.

See more: gepner-haugseng-enriched p.16
See more: gepner-haugseng-enriched p.79
Convention: only for the monoidal infinity-category `Rex_k` and for the simplices of the ordinal `J`, where the source has any two generalised operads; an algebra `A` is given by its map to `Rex_k`, which determines it. -/
structure RexAlgebra (J : Fin 1 → SimplexCategory) where
  /-- The map to `Rex_k` under the algebra. -/
  toHom : NDelta.over.{w + 2} J ⟶ duskinNerve (RexOp.{w} k)
  exists_algebra : ∃ A : NDelta.over.{w + 2} J ⟶ pullback (rexBase.{w} k) (NDelta.cut 1),
    A ≫ pullback.fst _ _ = toHom ∧ IsDeltaAlg (NDelta.overProj J) (pullback.snd _ _) A

variable {k}

/-- The projection `rexBase` sends the edge that a functor `f` of several variables gives to the map
of pointed finite sets over which `f` lies. -/
theorem rexBase_cellEdge {X Y : RexOp.{w} k} (f : X ⟶ Y) :
    (rexBase k).app _ (cellEdge f) = ComposableArrows.mk₁ f.index :=
  ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

variable {E : Type u} [Bicategory.{w, w + 1} E] [∀ x y : E, Preadditive (x ⟶ y)]
  [∀ x y : E, Linear k (x ⟶ y)] {I : Fin 1 → SimplexCategory} {x : Fin ((I 0).len + 1) → E}

/-- The strings of 1-cells along objects of a bicategory with right exact composition, as an
algebra in `Rex_k`. -/
noncomputable def HasRightExactComposition.algebra (hx : HasRightExactComposition k x) :
    RexAlgebra.{w} k I :=
  ⟨hx.strings.toHom, hx.exists_isDeltaAlg rexBase_cellEdge (.of_hasPullback _ _)⟩

end Algebras

/-! ### Tensor categories and bimodule categories -/

open MonoidalCategory

variable {k : Type w} [Field k]

section Collage

variable {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D)

/-- The bicategory with two objects that is glued from a finite bimodule category and the two finite
tensor categories that act on it. -/
abbrev collage : Bicat.{w, w + 1, 0} :=
  Published3.BimoduleCollage C.carrier D.carrier M.carrier

/-- The categories of 1-cells of the collage of a finite bimodule category are preadditive. -/
abbrev preadditiveCollageHom : ∀ x y : collage M, Preadditive (x ⟶ y)
  | false, false => C.preadditive
  | false, true => M.preadditive
  | true, false => @Preadditive.mk _ (_) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)
  | true, true => D.preadditive

attribute [local instance] preadditiveCollageHom

/-- The categories of 1-cells of the collage of a finite bimodule category are linear. -/
abbrev linearCollageHom : ∀ x y : collage M, Linear k (x ⟶ y)
  | false, false => C.linear
  | false, true => M.linear
  | true, false => @Linear.mk _ _ _ (_) (_) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)
  | true, true => D.linear

end Collage

attribute [local instance] preadditiveCollageHom linearCollageHom

/-- In the collage of a finite tensor category `C`, as a bimodule category over itself, the category
`C` of 1-cells from the first object to itself has right exact composition. -/
theorem hasRightExactComposition_single (C : FinTensorCat.{w, w, w + 1} k) :
    HasRightExactComposition (E := collage (.regular C)) k fun _ : Fin 1 => false :=
  ⟨fun _ _ _ => ⟨HigherFusion.hasFiniteColimits_of_isFiniteAbelian k C.carrier,
      HigherFusion.essentiallySmall_of_isFiniteAbelian k C.carrier⟩,
    fun _ _ _ _ _ => C.tensor_bilinear⟩

/-- A finite tensor category `C` as an associative algebra in the symmetric monoidal
`(∞, 2)`-category `Rex_k` of finitely cocomplete linear categories.  Its product is the tensor
product of `C`, with the unit object and the associator of `C`
(`ComparisonTheorems.TCPresentation.tensorAlgebra_product`).  Over the ordinal `[n]` lies the family of
`n` copies of `C`.  A monotone map `γ` from `[m]` to `[n]` gives the functor that sends
`(c 1, …, c n)` to the `m` tensor products `c (γ (s - 1) + 1) ⊗ ⋯ ⊗ c (γ s)`, for `s` from `1` to
`m`, where an empty product is the unit object
(`ComparisonTheorems.TCPresentation.TensorAlgebraSanity.functor_obj`).  The 2-cells are made of the
associators and the unitors of `C`.

See more: dsps-dualizable-tensor-categories p.43
See more: gepner-haugseng-enriched p.13
Convention: an associative algebra is given as a functor on the opposite of the simplex category, as in Haugseng's model of Morita categories; a tensor product of several objects is bracketed from the left. -/
noncomputable def tensorAlgebra (C : FinTensorCat.{w, w, w + 1} k) :
    RexAlgebra.{w} k fun _ => ⦋0⦌ :=
  (hasRightExactComposition_single C).algebra

/-- The collage of a finite bimodule category has right exact composition. -/
theorem hasRightExactComposition_collage {C D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C D) :
    HasRightExactComposition (E := collage M) k ![false, true] := by
  refine ⟨fun i j h => ?_, fun i j l h h' => ?_⟩
  · match i, j, h with
    | 0, 0, _ => exact ⟨HigherFusion.hasFiniteColimits_of_isFiniteAbelian k C.carrier,
      HigherFusion.essentiallySmall_of_isFiniteAbelian k C.carrier⟩
    | 0, 1, _ => exact ⟨HigherFusion.hasFiniteColimits_of_isFiniteAbelian k M.carrier,
      HigherFusion.essentiallySmall_of_isFiniteAbelian k M.carrier⟩
    | 1, 1, _ => exact ⟨HigherFusion.hasFiniteColimits_of_isFiniteAbelian k D.carrier,
      HigherFusion.essentiallySmall_of_isFiniteAbelian k D.carrier⟩
  · match i, j, l, h, h' with
    | 0, 0, 0, _, _ => exact C.tensor_bilinear
    | 0, 0, 1, _, _ => exact M.leftAction_bilinear
    | 0, 1, 1, _, _ => exact ⟨M.rightAction_bilinear.2, M.rightAction_bilinear.1⟩
    | 1, 1, 1, _, _ => exact D.tensor_bilinear

/-- A finite `C`–`D`-bimodule category `M` as a bimodule in the symmetric monoidal `(∞, 2)`-category
`Rex_k` of finitely cocomplete linear categories.  An ordinal `[n]` over `[1]` is a sequence of `n`
steps, of which some first ones stay at `0`, one may lead from `0` to `1`, and the others stay at
`1`; over it lies the family of `n` categories `C, …, C, M, D, …, D`.  A monotone map gives the
functor that multiplies the objects of such a family over intervals, by the tensor products of `C`
and `D` and by their actions on `M`; for the actions this is
`ComparisonTheorems.TCPresentation.bimoduleAlgebra_actions`.  The 2-cells are made of the associators and
the unitors of the bimodule category.  Restricted to the two ends of `[1]` it is the algebra of `C`
and the algebra of `D` (`ComparisonTheorems.TCPresentation.endpoint_zero_comp_bimoduleAlgebra`,
`ComparisonTheorems.TCPresentation.endpoint_one_comp_bimoduleAlgebra`), and over a perfect field these
bimodules are exactly the 1-morphisms of the 3-category of finite tensor categories in the Morita
category of `Rex_k` (`ComparisonTheorems.TCPresentation.exists_morphism_iff`).

Convention: a bimodule is given as a functor on the opposite of the category of ordinals over [1], as in Haugseng's model of Morita categories; a product of several objects is bracketed from the left. The bimodules of p.79 in the monoidal infinity-category `Rex_k` are the algebras `RexAlgebra` of shape [1]; this one is the bimodule that a finite bimodule category of p.43 is there, made from its two actions.

See more: dsps-dualizable-tensor-categories p.43
See more: gepner-haugseng-enriched p.79 -/
noncomputable def bimoduleAlgebra {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D) :
    RexAlgebra.{w} k fun _ => ⦋1⦌ :=
  (hasRightExactComposition_collage M).algebra

end ComparisonTheorems.TCPresentation
