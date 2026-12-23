/-
Reindexing of homotopy coherent transformations.
-/
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Reindexing of homotopy coherent transformations

Coherent transformations restrict along functors of the indexing categories, and the
restrictions along two functors joined by a natural transformation differ by the action of that
transformation up to a homotopy.

## Main definitions and results

* `BraidedDualizability.FFTEngine.reindex`
* `BraidedDualizability.FFTEngine.nonempty_edge_reindex`
-/

universe v

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory HigherCat

namespace BraidedDualizability.FFTEngine

variable {D D' : Type} [SmallCategory D] [SmallCategory D']

/-- A coherent family restricted along a functor. -/
def reindexFamily (P : D' ⥤ D) {F G : D ⥤ SSet.{v}} {K : SSet.{v}} (φ : CoherentFamily F G K) :
    CoherentFamily (P ⋙ F) (P ⋙ G) K :=
  fun k σ => φ k (σ ⋙ P)

theorem isCoherent_reindexFamily (P : D' ⥤ D) {F G : D ⥤ SSet.{v}} {K : SSet.{v}}
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) : (reindexFamily P φ).IsCoherent :=
  fun k l θ σ => h k l θ (σ ⋙ P)

/-- Restriction along a functor, as a map of simplicial sets of coherent transformations. -/
def reindex (P : D' ⥤ D) (F G : D ⥤ SSet.{v}) :
    coherentNat F G ⟶ coherentNat (P ⋙ F) (P ⋙ G) where
  app q := ↾fun φ => ⟨reindexFamily P φ.1, isCoherent_reindexFamily P φ.2⟩
  naturality _ _ _ := rfl

theorem congr_family {F G : D ⥤ SSet.{v}} {K : SSet.{v}} (φ : CoherentFamily F G K) {k : ℕ}
    {σ σ' : ComposableArrows D k} (e : σ = σ') : HEq (φ k σ) (φ k σ') := by
  subst e; rfl

/-- Restriction commutes with evaluation. -/
theorem reindex_evalAt (P : D' ⥤ D) {F G : D ⥤ SSet.{v}} (d : D')
    (x : (P ⋙ F).obj d _⦋0⦌) :
    reindex P F G ≫ coherentNat.evalAt d x =
      coherentNat.evalAt (F := F) (G := G) (P.obj d) x := by
  ext q φ
  change SSet.yonedaEquiv (_ ≫ φ.1 0 (ComposableArrows.mk₀ d ⋙ P)) =
    SSet.yonedaEquiv (_ ≫ φ.1 0 (ComposableArrows.mk₀ (P.obj d)))
  have e : ComposableArrows.mk₀ d ⋙ P = ComposableArrows.mk₀ (P.obj d) :=
    ComposableArrows.ext₀ rfl
  exact congrArg (fun g => SSet.yonedaEquiv
    (lift (SSet.const x) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) ≫ g))
    (eq_of_heq (congr_family φ.1 e))

section Homotopy

variable {P₀ P₁ : D' ⥤ D} (t : P₀ ⟶ P₁) {F G : D ⥤ SSet.{v}}

/-- The two functors and the transformation between them, as one functor. -/
def cylinder : Fin 2 × D' ⥤ D :=
  Functor.uncurry.obj (ComposableArrows.mk₁ t)

theorem cylinder_map_zero {d d' : D'} (f : d ⟶ d') :
    (cylinder t).map (Prod.mkHom (𝟙 (0 : Fin 2)) f) = P₀.map f :=
  Category.id_comp _

theorem cylinder_map_one {d d' : D'} (f : d ⟶ d') :
    (cylinder t).map (Prod.mkHom (𝟙 (1 : Fin 2)) f) = P₁.map f :=
  Category.id_comp _

theorem cylinder_map_step (d : D') :
    (cylinder t).map (Prod.mkHom (homOfLE (Fin.zero_le (1 : Fin 2))) (𝟙 d)) = t.app d :=
  (congrArg (t.app d ≫ ·) (P₁.map_id d)).trans (Category.comp_id _)

/-- The chain of a simplex of a prism over a chain. -/
def prismChain {k : ℕ} (σ : ComposableArrows D' k) {q : SimplexCategory}
    (a : q ⟶ ⦋k⦌) (b : q ⟶ ⦋1⦌) : ComposableArrows D q.len :=
  Functor.prod' b.toOrderHom.monotone.functor (a.toOrderHom.monotone.functor ⋙ σ) ⋙ cylinder t

/-- The arrow from the start of a prism to the start of one of its simplices. -/
def prismSource {k : ℕ} (σ : ComposableArrows D' k) {q : SimplexCategory}
    (a : q ⟶ ⦋k⦌) (b : q ⟶ ⦋1⦌) : P₀.obj σ.left ⟶ (prismChain t σ a b).left :=
  (cylinder t).map (Prod.mkHom (homOfLE (Fin.zero_le (b.toOrderHom 0)))
    (σ.map (homOfLE (Fin.zero_le (a.toOrderHom 0)))))

/-- The arrow from the end of a simplex of a prism to the end of the prism. -/
def prismTarget {k : ℕ} (σ : ComposableArrows D' k) {q : SimplexCategory}
    (a : q ⟶ ⦋k⦌) (b : q ⟶ ⦋1⦌) : (prismChain t σ a b).right ⟶ P₁.obj σ.right :=
  (cylinder t).map (Prod.mkHom (homOfLE (Fin.le_last (b.toOrderHom (Fin.last _))))
    (σ.map (homOfLE (Fin.le_last (a.toOrderHom (Fin.last _))))))

/-- The simplices of the standard simplices that are given by maps of ordinals. -/
abbrev simplexHom {a : SimplexCategory} {q : SimplexCategoryᵒᵖ}
    (s : (SSet.stdSimplex.obj a : SSet.{v}).obj q) : q.unop ⟶ a :=
  SSet.stdSimplex.objEquiv s

/-- The value of the homotopy on a simplex. -/
def prismValue (φ : CoherentFamily F G (Δ[0] : SSet.{v})) {k : ℕ} (σ : ComposableArrows D' k)
    (q : SimplexCategoryᵒᵖ) (x : (F.obj (P₀.obj σ.left)).obj q) (a : q.unop ⟶ ⦋k⦌)
    (b : q.unop ⟶ ⦋1⦌) : (G.obj (P₁.obj σ.right)).obj q :=
  (G.map (prismTarget t σ a b)).app q ((φ q.unop.len (prismChain t σ a b)).app q
    ⟨(F.map (prismSource t σ a b)).app q x, SSet.stdSimplex.objEquiv.symm (𝟙 _),
      SSet.stdSimplex.objEquiv.symm (q.unop.const ⦋0⦌ 0)⟩)

theorem point_subsingleton (q : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{v}).obj q) :=
  ⟨fun a b => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

theorem map_map_apply {H : D ⥤ SSet.{v}} {x y z : D} (f : x ⟶ y) (g : y ⟶ z)
    {q : SimplexCategoryᵒᵖ} (a : (H.obj x).obj q) :
    (H.map g).app q ((H.map f).app q a) = (H.map (f ≫ g)).app q a :=
  (congrArg (fun h => h.app q a) (H.map_comp f g)).symm

theorem prism_naturality {φ : CoherentFamily F G (Δ[0] : SSet.{v})} (hφ : φ.IsCoherent) {k : ℕ}
    (σ : ComposableArrows D' k) {q q' : SimplexCategoryᵒᵖ} (g : q ⟶ q')
    (x : (F.obj (P₀.obj σ.left)).obj q) (a : q.unop ⟶ ⦋k⦌) (b : q.unop ⟶ ⦋1⦌) :
    prismValue t φ σ q' ((F.obj _).map g x) (g.unop ≫ a) (g.unop ≫ b) =
      (G.obj _).map g (prismValue t φ σ q x a b) := by
  obtain ⟨g, rfl⟩ : ∃ g' : q'.unop ⟶ q.unop, g'.op = g := ⟨g.unop, rfl⟩
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (hφ q'.unop.len q.unop.len g (prismChain t σ a b)) q')
    ⟨(F.obj _).map g.op ((F.map (prismSource t σ a b)).app q x),
      SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.stdSimplex.objEquiv.symm (q'.unop.const ⦋0⦌ 0)⟩
  have hn := NatTrans.naturality_apply (φ q.unop.len (prismChain t σ a b)) g.op
    ⟨(F.map (prismSource t σ a b)).app q x, SSet.stdSimplex.objEquiv.symm (𝟙 _),
      SSet.stdSimplex.objEquiv.symm (q.unop.const ⦋0⦌ 0)⟩
  unfold prismValue
  rw [← NatTrans.naturality_apply (G.map (prismTarget t σ a b)) g.op]
  refine Eq.trans ?_ (congrArg ((G.map (prismTarget t σ a b)).app q') (h.trans (Eq.trans ?_ hn)))
  · refine Eq.trans ?_ (map_map_apply _ _ _).symm
    have eG : (prismChain t σ a b).map (homOfLE (Fin.le_last (g.toOrderHom (Fin.last _)))) ≫
        prismTarget t σ a b = prismTarget t σ (g ≫ a) (g ≫ b) := by
      refine ((cylinder t).map_comp _ _).symm.trans (congrArg (cylinder t).map ?_)
      exact Prod.ext (Subsingleton.elim _ _)
        ((σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _)))
    have eF : prismSource t σ a b ≫
        (prismChain t σ a b).map (homOfLE (Fin.zero_le (g.toOrderHom 0))) =
          prismSource t σ (g ≫ a) (g ≫ b) := by
      refine ((cylinder t).map_comp _ _).symm.trans (congrArg (cylinder t).map ?_)
      exact Prod.ext (Subsingleton.elim _ _)
        ((σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _)))
    refine congr (congrArg (fun f => ⇑(ConcreteCategory.hom ((G.map f).app q'))) eG.symm)
      (congrArg ((φ q'.unop.len (prismChain t σ (g ≫ a) (g ≫ b))).app q')
        (Prod.ext ?_ (Prod.ext rfl rfl)))
    refine ((NatTrans.naturality_apply (F.map _) g.op x)).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (F.map _) g.op _).symm
    refine congrArg ((F.obj _).map g.op) ?_
    exact Eq.trans (congrArg (fun f => (F.map f).app q x) eF.symm) (map_map_apply _ _ _).symm
  · refine congrArg ((φ q.unop.len (prismChain t σ a b)).app q') ?_
    refine Prod.ext rfl (Prod.ext ?_ ((point_subsingleton q').elim _ _))
    apply SSet.stdSimplex.objEquiv.injective
    exact (Category.id_comp g).trans (Category.comp_id g).symm

/-- The homotopy between the two restrictions. -/
def prismFamily (φ : CoherentFamily F G (Δ[0] : SSet.{v})) (hφ : φ.IsCoherent) :
    CoherentFamily (P₀ ⋙ F) (P₁ ⋙ G) (Δ[1] : SSet.{v}) := fun k σ =>
  { app := fun q => ↾fun y => prismValue t φ σ q y.1 (simplexHom y.2.1) (simplexHom y.2.2)
    naturality := fun q q' g => ConcreteCategory.hom_ext _ _ fun y =>
      prism_naturality t hφ σ g y.1 (simplexHom y.2.1) (simplexHom y.2.2) }

theorem isCoherent_prismFamily (φ : CoherentFamily F G (Δ[0] : SSet.{v})) (hφ : φ.IsCoherent) :
    (prismFamily t φ hφ).IsCoherent := by
  intro k l θ σ
  ext q y
  change (G.map (P₁.map (σ.map _))).app q (prismValue t φ ((nerve D').map θ.op σ) q
      ((F.map (P₀.map (σ.map _))).app q y.1) (simplexHom y.2.1) (simplexHom y.2.2)) =
    prismValue t φ σ q y.1 (simplexHom y.2.1 ≫ θ) (simplexHom y.2.2)
  unfold prismValue
  have eG : prismTarget t ((nerve D').map θ.op σ) (simplexHom y.2.1) (simplexHom y.2.2) ≫
      P₁.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))) =
        prismTarget t σ (simplexHom y.2.1 ≫ θ) (simplexHom y.2.2) := by
    refine (congrArg (_ ≫ ·) (cylinder_map_one t _).symm).trans
      (((cylinder t).map_comp _ _).symm.trans (congrArg (cylinder t).map ?_))
    exact Prod.ext (Subsingleton.elim _ _)
      ((σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _)))
  have eF : P₀.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ≫
      prismSource t ((nerve D').map θ.op σ) (simplexHom y.2.1) (simplexHom y.2.2) =
        prismSource t σ (simplexHom y.2.1 ≫ θ) (simplexHom y.2.2) := by
    refine (congrArg (· ≫ _) (cylinder_map_zero t _).symm).trans
      (((cylinder t).map_comp _ _).symm.trans (congrArg (cylinder t).map ?_))
    exact Prod.ext (Subsingleton.elim _ _)
      ((σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _)))
  refine (map_map_apply _ _ _).trans ?_
  refine congr (congrArg (fun f => ⇑(ConcreteCategory.hom ((G.map f).app q))) eG)
    (congrArg ((φ q.unop.len (prismChain t σ (simplexHom y.2.1 ≫ θ) (simplexHom y.2.2))).app q)
      (Prod.ext ?_ (Prod.ext rfl rfl)))
  exact (map_map_apply _ _ _).trans (congrArg (fun f => (F.map f).app q y.1) eF)

/-- An end of a prism is the restriction along the functor at that end, composed with the
actions of the transformation. -/
theorem prismValue_const {φ : CoherentFamily F G (Δ[0] : SSet.{v})} (hφ : φ.IsCoherent) {k : ℕ}
    (σ : ComposableArrows D' k) (q : SimplexCategoryᵒᵖ) (i : Fin 2)
    (x : (F.obj (P₀.obj σ.left)).obj q) (s : (Δ[k] : SSet.{v}).obj q) (p : (Δ[0] : SSet.{v}).obj q) :
    prismValue t φ σ q x (simplexHom s) (q.unop.const ⦋1⦌ i) =
      (G.map ((cylinder t).map (Prod.mkHom (homOfLE (Fin.le_last i)) (𝟙 σ.right)))).app q
        ((φ k (σ ⋙ Prod.sectR i D' ⋙ cylinder t)).app q
          ⟨(F.map ((cylinder t).map (Prod.mkHom (homOfLE (Fin.zero_le i)) (𝟙 σ.left)))).app q x,
            s, p⟩) := by
  let σ' : ComposableArrows D k := σ ⋙ Prod.sectR i D' ⋙ cylinder t
  let a := simplexHom s
  have e : ((nerve D).map a.op σ' : ComposableArrows D q.unop.len) =
      prismChain t σ a (q.unop.const ⦋1⦌ i) := by
    refine CategoryTheory.Functor.ext (fun j => rfl) fun j j' f => ?_
    refine Eq.trans ?_ (show _ = eqToHom _ ≫ _ ≫ eqToHom _ from
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact congrArg (cylinder t).map (Prod.ext (Subsingleton.elim _ _) rfl)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hφ q.unop.len k a σ') q)
    ⟨(F.map ((cylinder t).map (Prod.mkHom (homOfLE (Fin.zero_le i)) (𝟙 σ.left)))).app q x,
      SSet.stdSimplex.objEquiv.symm (𝟙 _), p⟩
  have hs : (SSet.stdSimplex.map a).app q (SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)) = s :=
    SSet.stdSimplex.objEquiv.injective (Category.id_comp a)
  refine Eq.trans ?_ (congrArg ((G.map _).app q) (h.trans
    (congrArg ((φ k σ').app q) (Prod.ext rfl (Prod.ext hs rfl)))))
  unfold prismValue
  rw [(point_subsingleton q).elim (SSet.stdSimplex.objEquiv.symm (q.unop.const ⦋0⦌ 0)) p,
    ← eq_of_heq (congr_family φ e)]
  refine Eq.trans ?_ (map_map_apply _ _ _).symm
  refine congr (congrArg (fun f => ⇑((ConcreteCategory.hom ((G.map f).app q)))) ?_)
    (congrArg (fun y => (φ q.unop.len _).app q ⟨y, _, _⟩) ((map_map_apply _ _ _).trans
      (congrArg (fun f => (F.map f).app q x) ?_)).symm)
  · exact Eq.trans (congrArg (cylinder t).map (Prod.ext (Subsingleton.elim _ _)
      ((Category.comp_id _).symm))) ((cylinder t).map_comp _ _)
  · exact ((cylinder t).map_comp _ _).symm.trans (congrArg (cylinder t).map
      (Prod.ext (Subsingleton.elim _ _) (Category.id_comp _)))

/-- The restrictions along two functors joined by a natural transformation agree up to a
homotopy, after the actions of the transformation. -/
theorem nonempty_edge_reindex (φ : (coherentNat F G) _⦋0⦌) :
    Nonempty (SSet.Edge
      ((coherentNat.postcomp (P₀ ⋙ F) (Functor.whiskerRight t G)).app _
        ((reindex P₀ F G).app _ φ))
      ((coherentNat.precomp (Functor.whiskerRight t F) (P₁ ⋙ G)).app _
        ((reindex P₁ F G).app _ φ))) := by
  have hend : ∀ (i : Fin 2) (k : ℕ) (σ : ComposableArrows D' k) (q : SimplexCategoryᵒᵖ)
      (y : ((P₀ ⋙ F).obj σ.left ⊗ Δ[k] ⊗ (Δ[0] : SSet.{v})).obj q),
      prismValue t φ.1 σ q y.1 (simplexHom y.2.1) (q.unop.const ⦋1⦌ i) = _ :=
    fun i k σ q y => prismValue_const t φ.2 σ q i y.1 y.2.1 y.2.2
  have hchain₀ : ∀ {k : ℕ} (σ : ComposableArrows D' k),
      σ ⋙ Prod.sectR (0 : Fin 2) D' ⋙ cylinder t = σ ⋙ P₀ := fun σ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => (cylinder_map_zero t _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hchain₁ : ∀ {k : ℕ} (σ : ComposableArrows D' k),
      σ ⋙ Prod.sectR (1 : Fin 2) D' ⋙ cylinder t = σ ⋙ P₁ := fun σ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => (cylinder_map_one t _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨SSet.Edge.mk ⟨prismFamily t φ.1 φ.2, isCoherent_prismFamily t φ.1 φ.2⟩ ?_ ?_⟩
  · refine Subtype.ext (funext fun k => funext fun σ => ?_)
    ext q y
    refine Eq.trans ?_ ((hend 0 k σ q y).trans ?_)
    · exact congrArg (prismValue t φ.1 σ q y.1 (simplexHom y.2.1))
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun z =>
        (congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom
          (Subsingleton.elim (α := Fin 1) ((simplexHom y.2.2).toOrderHom z) 0)).trans rfl)))
    · refine congr (congrArg (fun f => ⇑(ConcreteCategory.hom ((G.map f).app q)))
        (cylinder_map_step t σ.right)) ?_
      have e : φ.1 k (σ ⋙ Prod.sectR (0 : Fin 2) D' ⋙ cylinder t) = φ.1 k (σ ⋙ P₀) :=
        eq_of_heq (congr_family φ.1 (hchain₀ σ))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app e q) _).trans
        (congrArg ((φ.1 k (σ ⋙ P₀)).app q) (Prod.ext ?_ rfl))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        ((congrArg F.map ((cylinder t).map_id ((0 : Fin 2), σ.left))).trans (F.map_id _)) q) y.1
  · refine Subtype.ext (funext fun k => funext fun σ => ?_)
    ext q y
    refine Eq.trans ?_ ((hend 1 k σ q y).trans ?_)
    · exact congrArg (prismValue t φ.1 σ q y.1 (simplexHom y.2.1))
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun z =>
        (congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
          (Subsingleton.elim (α := Fin 1) ((simplexHom y.2.2).toOrderHom z) 0)).trans rfl)))
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((congrArg G.map ((cylinder t).map_id ((1 : Fin 2), σ.right))).trans (G.map_id _)) q)
          _).trans ?_
      have e : φ.1 k (σ ⋙ Prod.sectR (1 : Fin 2) D' ⋙ cylinder t) = φ.1 k (σ ⋙ P₁) :=
        eq_of_heq (congr_family φ.1 (hchain₁ σ))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app e q) _).trans
        (congrArg ((φ.1 k (σ ⋙ P₁)).app q) (Prod.ext ?_ rfl))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg F.map (cylinder_map_step t σ.left)) q) y.1

end Homotopy

end BraidedDualizability.FFTEngine
