import Canon.InfinityCat.OverSlice
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Published3.FactorizationHomology.RectilinearDiscs
import Canon.Published3.InfinityCat.ActivePart

/-!
# The discs over a framed manifold

The finite disjoint unions of open unit discs of `ℝⁿ` and their rectilinear embeddings form an
∞-category. A framed manifold `M` gives a functor on it, the space of framed embeddings in `M`, and
its Grothendieck construction is the ∞-category of the discs over `M`.

## Main definitions

* `Published3.discsToFramed n`: the discs as framed manifolds.
* `Published3.littleDiscsOver M`: the ∞-category of disjoint unions of discs embedded in `M`.
* `Published3.littleDiscsOver.forget M`: its functor to the disjoint unions of discs.
-/

noncomputable section

namespace Published3

open CategoryTheory Simplicial Limits FactorizationHomology _root_.InfinityCat

variable {n : ℕ}

/-- The simplicial functor that sends rectilinear embeddings of discs to framed embeddings. -/
def discsFunctor (n : ℕ) : EnrichedFunctor SSet.{0} (LittleDiscs n) (FrFam.{1} n) where
  obj := (rectilinearToFramed n).obj
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_rectilinearToFramed X Y⟩)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    exact (rectilinearToFramed n).map_id X
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact (rectilinearToFramed n).map_comp p.1 p.2

/-- The discs as framed manifolds: the map from the ∞-operad of little `n`-discs to the ∞-operad of
framed `n`-manifolds and framed embeddings. -/
def discsToFramed (n : ℕ) : littleDiscsOperad n ⟶ FrOp.{1} n :=
  CoherentNerve.mapOfEnriched (discsFunctor n)

theorem underlying_discsFunctor_map {X Y : LittleDiscs n} (f : X ⟶ Y) :
    (CoherentNerve.underlying (discsFunctor n)).map f = (rectilinearToFramed n).map f := by
  rw [CoherentNerve.underlying_map, OperadicNerve.Fam.homEquiv'_eq]
  exact (FrFam.homEquiv'_symm_eq _).trans rfl

theorem index_rectilinearToFramed {X Y : LittleDiscs n} (f : X ⟶ Y) :
    FrFam.Hom.index ((rectilinearToFramed.{1} n).map f) = OperadicNerve.Fam.Hom.index f := by
  funext i
  change (framedSlot (f.1 i)).index = Sum.elim _ _ (f.1 i)
  rcases f.1 i with c | ⟨j, d⟩ <;> rfl

/-- The map from discs to framed manifolds is a map over the nerve of pointed finite sets. -/
theorem discsToFramed_comp_proj (n : ℕ) :
    discsToFramed n ≫ FrOp.proj.{1} n = littleDiscsProj n := by
  ext m T
  change CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor n) m.unop.len
    (EnrichedFunctor.comp SSet T (discsFunctor n)) = CoherentNerve.toNerveApp
      (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) m.unop.len T
  unfold CoherentNerve.toNerveApp
  refine congrArg (CoherentNerve.up m.unop.len ⋙ ·)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_)
  exact (congrArg (FrFam.indexFunctor n).map ((CoherentNerve.underlying_comp_map T
    (discsFunctor n) _).trans (underlying_discsFunctor_map _))).trans (index_rectilinearToFramed _)

/-- The discs as framed manifolds, for the active morphisms: rectilinear embeddings of disjoint
unions of discs are framed embeddings. -/
def activeDiscsToFramed (n : ℕ) : (activePart (littleDiscsProj n) : SSet.{1}) ⟶
    (activePart (FrOp.proj.{1} n) : SSet.{1}) :=
  SSet.Subcomplex.lift ((activePart (littleDiscsProj n)).ι ≫ discsToFramed n) <| by
    rintro d _ ⟨σ, rfl⟩
    exact Eq.mpr (congrArg (fun x : NFin.{1}.obj d => ∀ (i j : Fin (d.unop.len + 1)) (h : i ≤ j) a,
      (x : ComposableArrows FinPtd.{1} d.unop.len).map (homOfLE h) a ≠ none)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (discsToFramed_comp_proj n) d) σ.1)) σ.2

/-- The framed manifold `M` as an object of the ∞-category of framed manifolds and framed
embeddings. -/
def manifoldVertex (M : FramedManifold n) : (activePart (FrOp.proj.{1} n) : SSet.{1}) _⦋0⦌ :=
  ⟨FrOp.vertex (FrFam.single (Sum.inr M)), fun i j h a => by
    obtain rfl := Subsingleton.elim (α := Fin 1) i j
    have := congrFun (((FrOp.proj.{1} n).app _ (FrOp.vertex (FrFam.single (Sum.inr M)))).map_id i) a
    exact fun e => Option.some_ne_none a (this.symm.trans e)⟩

/-- The **∞-category of discs over `M`**, for a framed manifold `M`: an object is a finite disjoint
union of open unit discs with a framed embedding in `M`, and a morphism is a rectilinear embedding
of discs with a homotopy between the two framed embeddings in `M`. It is the pullback to the discs
of the slice over `M` of the ∞-category of framed manifolds.

See more: lurie-classification-tft-cobordism-hypothesis p.90
Convention: the Grothendieck construction of the functor of framed embeddings in `M` is given as this pullback, in which the slice is the fat slice. -/
def littleDiscsOver (M : FramedManifold n) : SSet.{1} :=
  pullback (activeDiscsToFramed n)
    (altSliceOver.forget (SSet.yonedaEquiv.symm (manifoldVertex M)))

/-- The **forgetful functor** from the discs over `M` to the discs, which forgets the embedding in
`M`.

See more: lurie-classification-tft-cobordism-hypothesis p.90 -/
def littleDiscsOver.forget (M : FramedManifold n) :
    littleDiscsOver M ⟶ (activePart (littleDiscsProj n) : SSet.{1}) :=
  pullback.fst _ _

end Published3
