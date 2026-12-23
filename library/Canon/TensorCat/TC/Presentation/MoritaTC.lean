/-
The 3-category of finite tensor categories, inside the Morita category of finitely cocomplete
linear categories.
-/
import Canon.HigherCat.PointedMorita
import Canon.TensorCat.TC.Presentation.CellPart
import Canon.TensorCat.TC.Presentation.ChainRows
import Canon.TensorCat.TC.Presentation.TensorAlgebra

/-!
# The 3-category of finite tensor categories

The finitely cocomplete linear categories over a field `k`, with the right exact linear functors
and the natural transformations, form a symmetric monoidal `(∞, 2)`-category `Rex_k`.  The algebras
in `Rex_k`, with their bimodules, the morphisms of bimodules up to coherent isomorphism and the
transformations between these, form a symmetric monoidal `(∞, 3)`-category.  The finite tensor
categories and the finite bimodule categories between them, with all the higher morphisms, are a
part of it: the 3-category `TC`.

## Main definitions

* `ComparisonTheorems.TCPresentation.rexProj k`: the rows of the symmetric monoidal `(∞, 2)`-category
  `Rex_k`.
* `ComparisonTheorems.TCPresentation.IsAlgStrongRex k ι i`: the maps `ι` and `i` exhibit the target of
  `i` as the symmetric monoidal `(∞, 3)`-category of algebras, bimodules and strong morphisms in
  `Rex_k`.
* `ComparisonTheorems.TCPresentation.IsTC k A`: the functor `A` from Segal's category `Γ` to 3-uple
  simplicial spaces is the symmetric monoidal 3-category of finite tensor categories over `k`.
-/

universe v u v' u' w' w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComparisonTheorems.TCPresentation

open HigherCat InfinityCat Published2.DuskinNerve TensorCat

/-! ### Composite algebras in rows, with their embedding -/

section Rows

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{v}}

/-- A map `ι` from a functor `Y` on Segal's category `Γ` to the `Γ`-object of all maps into the
powers of the rows `𝒱` *embeds `Y` as the `Γ`-object of composite algebras in the rows* `π` if it is
injective at every level and its image at `⟨k⟩` and at a multi-index `(I, [j], l)` is the space of
chains of `j` composable maps, in the `k`-th power of the row `l`, between composite algebras of
shape `I` of the row at `(0, …, 0)`.  So `HigherCat.IsAlgRows π n Y` says that there is such a map
`ι`. -/
def IsAlgRowsEmbedding (π : 𝒱 ⟶ (Functor.const _).obj NFin.{v})
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + m)} (ι : Y ⟶ rowsAmbient 𝒱 n) : Prop :=
  ∀ (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory),
    Mono ((ι.app k).app (op K)) ∧
      Subcomplex.range ((ι.app k).app (op K)) =
        (rowAlgLevel π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
          ((dropFunctor (n + 1) m).obj K) ((takeFunctor (n + 1) m).obj K (Fin.last n))).image
          (((algAmbient n).map
            (deltaPower (π.app (op ((dropFunctor (n + 1) m).obj K))) n k).ι).app
              (op ((takeFunctor (n + 1) m).obj K)))

/-- The first algebra of a chain of algebras in a row.  A point, at `⟨1⟩` and at the multi-index
`(I, [j], l)`, of the `Γ`-object of all maps into the powers of the rows `𝒱` is a chain of `j`
composable maps between maps from the nerve of the opposite of `Δⁿ_{/I}` to the first power of the
row `l`; the first of these, followed by the evaluation of the power at the identity of `⟨1⟩`, is a
map to the row `l`. -/
noncomputable def firstAlgebra {K : Fin (n + 1 + m) → SimplexCategory}
    (y : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    NDelta.over.{v} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⟶
      𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) :=
  CartesianMonoidalCategory.lift
      (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{v}.obj (1 : ℕ)))))) (𝟙 _) ≫
    MonoidalClosed.uncurry ((homVertexEquiv _
      ((ihom (gammaUnder.{v}.obj (op ((1 : ℕ) : SegalGamma)))).obj
        (𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) ⊗ NDelta.{v} n)).symm
      (((homVertexEquiv _ _).symm y).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) ≫ fst _ _)

end Rows

section Chains

variable {B : Type u} [Bicategory.{w', v} B] {l : SimplexCategory}

/-- The diagram of 1-cells that a diagram of chains of 2-cells has at the start of the chains. -/
def Chains.first {K : SSet.{u'}} (X : Diagram K (Chains B l)) : Diagram K B where
  obj x := (X.obj x).as
  map e := (X.map e).obj 0
  comp t := (X.comp t).app 0
  map_id x := congrArg (fun F => F.obj 0) (X.map_id x)
  comp_idComp e := by
    refine (congrArg (fun η => η.app 0) (X.comp_idComp e)).trans ?_
    rw [NatTrans.comp_app, eqToHom_app]
    rfl
  comp_compId e := by
    refine (congrArg (fun η => η.app 0) (X.comp_compId e)).trans ?_
    rw [NatTrans.comp_app, eqToHom_app]
    rfl
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ :=
    congrArg (fun η => η.app 0) (X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)

variable (B l) in
/-- The map from a row of a bicategory to its Duskin nerve that sends a chain of 2-cells to the
1-cell at which it starts. -/
def firstNerve : duskinNerve (Chains B l) ⟶ duskinNerve B where
  app _ := ↾Chains.first

end Chains

/-! ### The Morita category of finitely cocomplete linear categories -/

section Algebras

variable (k : Type w) [CommRing k]

/-- The symmetric monoidal `(∞, 2)`-category `Rex_k` of finitely cocomplete `k`-linear categories,
right exact `k`-linear functors and natural transformations, given by its rows: for every ordinal
`[l]` the infinity-category of finite families of such categories, with the chains of `l`
composable 2-cells between the functors of several variables as morphisms, and its projection to
the nerve of the category of pointed finite sets. -/
def rexProj : rows (RexOp.{w} k) ⟶ (Functor.const _).obj NFin.{w + 2} :=
  rowsProj (RexOp.proj k)

variable {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1)

/-- The map `i` from the 3-fold Segal spaces underlying `Y` to `B` *exhibits `B` as the symmetric
monoidal `(∞, 3)`-category* `Alg₁(Rex_k)` *of algebras and strong morphisms* in the symmetric
monoidal `(∞, 2)`-category `Rex_k` of finitely cocomplete linear categories over the commutative
ring `k`, where `ι` describes the cells of `Y`.  It is the `(∞, 3)`-category underlying the
completion of the double category of algebras in the categories of strong arrows of `Rex_k`
(`ComparisonTheorems.TCPresentation.IsAlgStrongRex.areWeaklyEquivalent_strongAlgebras`).  In terms of its
rows this says:

* `ι` embeds `Y` as the `Γ`-object of composite algebras in the rows of `Rex_k`, so that `Y⟨1⟩` has
  at the multi-index `(i, j, l)` the strings of `i` composable bimodules between algebras in
  `Rex_k`, composed by relative tensor products, with the chains of `j` maps and of `l`
  transformations between such strings;
* `i` is a completion at every object `⟨m⟩` of `Γ`.

So the `(∞, 3)`-category is `B⟨1⟩`: its objects are the algebras in `Rex_k`, its 1-morphisms are the
bimodules, its 2-morphisms are the right exact functors that commute with the actions up to coherent
isomorphism, and its 3-morphisms are the natural transformations compatible with the actions.  The
other values of the functor `B` on Segal's category are the symmetric monoidal structure.

Algebras in the categories of strong arrows, completed before taking the underlying 3-fold Segal
spaces, give an equivalent result: `RefinedNotions.exists_span_of_isAlgStrongRex`.

See more: johnson-freyd-scheimbauer-oplax-transformations p.71
See more: johnson-freyd-scheimbauer-oplax-transformations p.73
See more: johnson-freyd-scheimbauer-oplax-transformations p.68
Convention: symmetric monoidal as on p.68: `B` is a functor on Γ, and `B⟨1⟩` is the source's (∞,3)-category. The double category (k; l) is taken row by row: chains of maps between algebras in place of algebras in chains. The underlying 3-fold Segal space is taken before the completion, an equivalent result. -/
def IsAlgStrongRex (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B) : Prop :=
  IsAlgRowsEmbedding (rexProj k) ι ∧ ∀ m, IsCompletion (i.app m)

end Algebras

/-! ### The part on finite tensor categories -/

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1)

/-- A point `y` of `Y⟨1⟩`, which `ι` sends to an algebra in `Rex_k` of some shape, is *equivalent
to the algebra* `a` of shape `J` if a path joins it to a point whose algebra is `a`, up to an
isomorphism of the two shapes. -/
def IsEquivalentToAlgebra {K : Fin (1 + 1 + 1) → SimplexCategory}
    (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) {J : Fin 1 → SimplexCategory}
    (a : RexAlgebra.{w} k J) : Prop :=
  ∃ (y' : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (g : (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K) ≅ J), SSet.π₀.mk y = SSet.π₀.mk y' ∧
      firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y') ≫ firstNerve _ _ =
        (NDelta.overFunctor 1).map g.hom ≫ a.toHom

/-- The part of `Y` on the finite tensor categories and the finite bimodule categories: the
simplices all of whose objects are equivalent to the algebra of a finite tensor category and all of
whose 1-morphisms are equivalent to the bimodule of a finite bimodule category between finite
tensor categories. -/
def tensorPart : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1) :=
  cellPart Y
    (fun y => ∃ C : FinTensorCat.{w, w, w + 1} k, IsEquivalentToAlgebra ι y (tensorAlgebra C))
    fun y => ∃ (C D : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k C D),
      IsEquivalentToAlgebra ι y (bimoduleAlgebra M)

/-- The inclusion of the part on the finite tensor categories and the finite bimodule categories. -/
def tensorPart.inclusion : tensorPart ι ⟶ Y :=
  cellPart.inclusion Y _ _

/-- A functor `A` from Segal's category `Γ` to 3-uple simplicial spaces, with Kan complexes as its
spaces, *is the symmetric monoidal 3-category* `TC` *of finite tensor categories* over `k` if it is
equivalent, by a weak homotopy equivalence at every level, to the completion `C` of the part of
`Alg₁(Rex_k)` on the finite tensor categories and the finite bimodule categories.  Over a perfect
field `f`, the functor from `C` to `B = Alg₁(Rex_k)` that extends the inclusion, makes `C⟨1⟩` a
sub-3-category of `B⟨1⟩`: its objects are the finite tensor categories
(`ComparisonTheorems.TCPresentation.exists_object_iff`), its 1-morphisms the finite bimodule categories
(`ComparisonTheorems.TCPresentation.exists_morphism_iff`), and it has all the higher morphisms between
these (`ComparisonTheorems.TCPresentation.isDwyerKanEquivalence_twoMorphisms`).  In characteristic zero
the category of vector spaces graded by a finite group is, as an object of `A`, the value at the
point of a homotopy fixed point of `SO(3)` in the space of 3-framed field theories with values in
`A`: `ComparisonTheorems.TCPresentation.exists_homotopyFixedPoint_isObjectOf`.

Convention: the part is cut out before the completion, on algebras up to equivalence of algebras, then completed; `A` is compared with it after lifting to a higher universe. The source takes k perfect; over other fields products of finite tensor categories need not be rigid, nor `A` symmetric monoidal.

So the 2-morphisms of `C⟨1⟩` are the right exact bimodule functors and its 3-morphisms are the
bimodule transformations.  `Alg₁(Rex_k)` consists of categories of a higher universe than that of
`k`, so that `A`, in the universe of `k`, is compared with it after lifting.

See more: dsps-dualizable-tensor-categories p.42 ; dsps-dualizable-tensor-categories p.43
See more: johnson-freyd-scheimbauer-oplax-transformations p.73 -/
def IsTC (k : Type w) [Field k] (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) : Prop :=
  (∀ m K, KanComplex ((A.obj m).obj K)) ∧
    ∃ (Y B C : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
      (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1) (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B)
      (j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C) (f : C ⟶ B)
      (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C),
      IsAlgStrongRex k ι i ∧ (∀ m, IsCompletion (j.app m)) ∧
        j ≫ f = Functor.whiskerRight (tensorPart.inclusion ι) (underlyingSegal (1 + 1 + 1)) ≫ i ∧
          ∀ m K, IsWeakEquivalence ((a.app m).app K)

end ComparisonTheorems.TCPresentation
