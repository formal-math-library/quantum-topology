import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PrismSimplex
import Canon.TangleGeneral.Local.Proofs.PointedTensor
import Canon.TangleGeneral.Local.Proofs.Singular

/-!
# Families over the simplices

The products of a diagram `A` with the simplices form a cosimplicial diagram, the maps out of
which are the mapping space out of `A`.  A cosimplicial diagram `D` with a map `β` from these
products gives the families `D m × Δ[m]`, and the maps out of them restrict to the mapping space
out of `A` along the graph of `β`.  When `β` is local and its graph a monomorphism in every degree
and the faces of `D` meet as those of a simplex do, this restriction is a trivial fibration.

## Main definitions

* `TangleGeneral.Local.prism A`, `prismed D`, `graph β`: products with the simplices, and the
  graph of a map from them.

## Main results

* `TangleGeneral.Local.rlp_singMap_graph`: restriction along the graph is a trivial fibration.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplexCategory

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ}

/-- The products of a diagram with the standard simplices. -/
def prism (A : Diagram N) : SimplexCategory ⥤ Diagram N :=
  SSet.stdSimplex ⋙ tensoringRight SSet.{0} ⋙ (Functor.whiskeringLeft _ _ SSet.{0}).obj A

/-- The degrees of a cosimplicial diagram times the simplices of the same dimension. -/
def prismed (D : SimplexCategory ⥤ Diagram N) : SimplexCategory ⥤ Diagram N where
  obj m := D.obj m ⋙ tensorRight (SSet.stdSimplex.obj m)
  map f := Functor.whiskerRight (D.map f) _ ≫
    Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map f))
  map_id m := by
    ext K l ⟨z, t⟩
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (D.map_id m) K) l) z
    · exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv t))
  map_comp {a b c} f g := by
    ext K l ⟨z, t⟩
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (D.map_comp f g) K) l) z
    · exact SSet.stdSimplex.objEquiv.injective
        (Category.assoc (SSet.stdSimplex.objEquiv t) f g).symm

variable {A : Diagram N} {D : SimplexCategory ⥤ Diagram N}

/-- The graph of a map out of the product with one simplex. -/
def graphApp {m : SimplexCategory} {X : Diagram N} (f : (prism A).obj m ⟶ X) :
    (prism A).obj m ⟶ X ⋙ tensorRight (SSet.stdSimplex.obj m) where
  app K := lift (f.app K) (snd (A.obj K) (SSet.stdSimplex.obj m))
  naturality K K' a := by
    ext l x
    refine Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality a) l) x

/-- Graphs commute with the maps of the simplices. -/
theorem map_comp_graphApp {m n : SimplexCategory} (g : m ⟶ n) {f : (prism A).obj m ⟶ D.obj m}
    {f' : (prism A).obj n ⟶ D.obj n} (h : (prism A).map g ≫ f' = f ≫ D.map g) :
    (prism A).map g ≫ graphApp f' = graphApp f ≫ (prismed D).map g := by
  ext K l x
  refine Prod.ext ?_ rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h K) l) x

/-- The graph of a map from the products with the simplices. -/
def graph (β : prism A ⟶ D) : prism A ⟶ prismed D where
  app m := graphApp (β.app m)
  naturality _ _ g := map_comp_graphApp g (β.naturality g)

/-- Projection off a simplex is local. -/
theorem isLocal_tensorFst (X : Diagram N) (m : ℕ) : IsLocal (tensorFst X (Δ[m] : SSet.{0})) := by
  refine isLocal_of_levelwise fun K ↦ ?_
  have : IsIso (fst (X.obj K) (Δ[0] : SSet.{0})) :=
    ⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _), CartesianMonoidalCategory.hom_ext _ _
      (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), lift_fst _ _⟩
  change Canon.IsWeakEquivalence (fst (X.obj K) (Δ[m] : SSet.{0}))
  rw [← whiskerLeft_fst (X.obj K) (SSet.stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{0}))]
  exact ((Canon.isWeakEquivalence_from_stdSimplex m).whiskerLeft _).comp
    (Canon.IsWeakEquivalence.of_isIso _)

/-- The graph of a local map is local. -/
theorem isLocal_graph (β : prism A ⟶ D) (h : ∀ m, IsLocal (β.app m)) (m : SimplexCategory) :
    IsLocal ((graph β).app m) := by
  induction m using SimplexCategory.rec with
  | _ n =>
    refine IsLocal.of_comp_right (isLocal_tensorFst (D.obj ⦋n⦌) n) ?_
    exact (show (graph β).app ⦋n⦌ ≫ tensorFst (D.obj ⦋n⦌) Δ[n] = β.app ⦋n⦌ from rfl) ▸ h ⦋n⦌

/-- The faces of the families meet over the graph as those of a simplex do. -/
theorem facesMeetOver_graph (β : prism A ⟶ D) [∀ m, Mono ((graph β).app m)]
    (hδ : ∀ n (i : Fin (n + 2)), Mono (D.map (δ i)))
    (hface : ∀ n (i j : Fin (n + 2)), i ≤ j →
      ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
        (y y' : ((D.obj ⦋n + 1⦌).obj K).obj l),
        ((D.map (δ i.castSucc)).app K).app l y = ((D.map (δ j.succ)).app K).app l y' →
          ∃ z, ((D.map (δ j)).app K).app l z = y ∧ ((D.map (δ i)).app K).app l z = y') :
    FacesMeetOver (graph β) where
  mono m := inferInstance
  mono_δ n i :=
    (NatTrans.mono_iff_mono_app _).2 fun K ↦ (NatTrans.mono_iff_mono_app _).2 fun l ↦
      (mono_iff_injective _).2 fun x y e ↦ by
        have := hδ n i
        refine Prod.ext (injective_app_of_mono (D.map (δ i)) K l (congrArg Prod.fst e :)) ?_
        refine SSet.stdSimplex.objEquiv.injective ((cancel_mono (δ i)).1 ?_)
        exact congrArg SSet.stdSimplex.objEquiv (congrArg Prod.snd e :)
  mem_range n i K l := fun ⟨z, t⟩ ⟨⟨a, s⟩, e⟩ ↦ by
    have := hδ n i
    obtain rfl : s = (SSet.stdSimplex.map (δ i)).app l t := (congrArg Prod.snd e :)
    refine ⟨(a, t), Prod.ext ?_ rfl⟩
    refine injective_app_of_mono (D.map (δ i)) K l (Eq.trans ?_ (congrArg Prod.fst e :))
    let x : (((prism A).obj ⦋n⦌).obj K).obj l := (a, t)
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (β.naturality (δ i)) K) l) x).symm
  exists_face n i j hij K l := fun ⟨z, t⟩ ⟨z', t'⟩ e ↦ by
    obtain ⟨w, hw, hw'⟩ := hface n i j hij z z' (congrArg Prod.fst e :)
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    obtain ⟨t', rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t'
    have e₂ : t ≫ δ i.castSucc = t' ≫ δ j.succ :=
      congrArg SSet.stdSimplex.objEquiv (congrArg Prod.snd e :)
    obtain ⟨s, rfl⟩ := eq_comp_δ_of_not_surjective' t j fun x hx ↦
      Fin.succAbove_ne j.succ (t'.toOrderHom x) (by
        have := congrArg (fun f ↦ f.toOrderHom x) e₂
        refine this.symm.trans (show i.castSucc.succAbove (t.toOrderHom x) = j.succ from ?_)
        rw [hx, Fin.succAbove_castSucc_of_le _ _ hij])
    rw [Category.assoc, ← δ_comp_δ hij, ← Category.assoc, cancel_mono] at e₂
    subst e₂
    exact ⟨(w, SSet.stdSimplex.objEquiv.symm s), Prod.ext hw rfl, Prod.ext hw' rfl⟩
  mem_range_zero {K l} := fun ⟨z, t⟩ ⟨z', t'⟩ e ↦ by
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    obtain ⟨t', rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t'
    have e₂ : t ≫ δ (0 : Fin 2) = t' ≫ δ (1 : Fin 2) :=
      congrArg SSet.stdSimplex.objEquiv (congrArg Prod.snd e :)
    have h : (0 : Fin 2).succAbove (t.toOrderHom 0) = (1 : Fin 2).succAbove (t'.toOrderHom 0) :=
      congrArg (fun f ↦ f.toOrderHom 0) e₂
    rw [show t.toOrderHom 0 = (0 : Fin 1) from Fin.eq_zero _,
      show t'.toOrderHom 0 = (0 : Fin 1) from Fin.eq_zero _] at h
    exact absurd h (by decide)

/-- **Restriction along the graph is a trivial fibration.** -/
theorem rlp_singMap_graph (β : prism A ⟶ D) [∀ m, Mono ((graph β).app m)]
    (hδ : ∀ n (i : Fin (n + 2)), Mono (D.map (δ i)))
    (hface : ∀ n (i j : Fin (n + 2)), i ≤ j →
      ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
        (y y' : ((D.obj ⦋n + 1⦌).obj K).obj l),
        ((D.map (δ i.castSucc)).app K).app l y = ((D.map (δ j.succ)).app K).app l y' →
          ∃ z, ((D.map (δ j)).app K).app l z = y ∧ ((D.map (δ i)).app K).app l z = y')
    (hloc : ∀ m, IsLocal (β.app m)) {Z : Diagram N} (hZ : IsTarget Z) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (singMap (graph β) Z : sing (prismed D) Z ⟶ Canon.mapSpace A Z) :=
  (facesMeetOver_graph β hδ hface).rlp_singMap (isLocal_graph β hloc) hZ

end TangleGeneral.Local
