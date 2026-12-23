import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CorePullback
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.InvertibleVertices
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringTransfer

/-!
# Equivalences of the vertices of an edge lift in a fibrant replacement

In a fibrant diagram receiving a levelwise weak equivalence from the spaces of strings, over one
point every edge in the direction of lengths of strings starting at a vertex of an edge of the
first direction lifts to an equivalence starting at that edge.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace TensorMoritaDiagram

open MultiSimplicialSpace

variable {P : TensorMoritaDiagram.{w}}

/-- The constant chain at an object, as a point of the space of strings. -/
abbrev stringVertex {m a b : ℕ} (f : P.cat m a b) (c : SimplexCategoryᵒᵖ) :
    (coreNerve.{w}.obj (P.cat m a b, c)) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨(Functor.const _).obj f⟩ : Core
      (ComposableArrows (P.cat m a b) c.unop.len))

/-- Points over isomorphic objects lie in one component, also after a map of spaces of strings. -/
theorem π₀_mk_map_stringVertex {m a b m' a' b' : ℕ} (G : P.cat m a b ⥤ P.cat m' a' b')
    {f : P.cat m a b} {g : P.cat m' a' b'} (u : G.obj f ≅ g) (c : SimplexCategoryᵒᵖ) :
    SSet.π₀.mk ((coreNerve.{w}.map (X := (P.cat m a b, c)) (Y := (P.cat m' a' b', c))
      (G.toCatHom, 𝟙 c)).app _ (stringVertex f c)) = SSet.π₀.mk (stringVertex g c) :=
  (π₀_mk_eq_iff_nonempty_iso _ _).2 ⟨Core.isoMk (NatIso.ofComponents (fun _ ↦ u) fun _ ↦
    (congrArg (· ≫ u.hom) (G.map_id f)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))⟩

variable {X : GammaSpace.{w} 3} {η : P.stringSpace ⟶ X}

variable (η) in
/-- The comparison with the spaces of strings of all lengths. -/
def columnComparison (m a : ℕ) (c : SimplexCategory) :
    (P.stringSpace.level m).direction 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3) ⟶
      (X.directionFamily 1).obj (cellIndex m a c) where
  app b := η.app (SegalGamma.mk m,
    op ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).obj b.unop))
  naturality x y u := η.naturality
    (X := (SegalGamma.mk m, op ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).obj x.unop)))
    (Y := (SegalGamma.mk m, op ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).obj y.unop)))
    (𝟙 _, ((directionFunctor 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)).map u.unop).op)

/-- Along the direction of lengths of strings the fibrant diagram is a Segal space. -/
theorem isSegalSpace_cell (h : P.IsStringDiagram) (hX : IsInjectivelyFibrant X)
    (hη : IsLevelwiseWeakEquivalence η) (m a : ℕ) (c : SimplexCategory) :
    SimplicialSpace.IsSegalSpace ((X.directionFamily 1).obj (cellIndex m a c)) :=
  (h.isSegalSpace_direction m _).of_levelwise (F := columnComparison η m a c) (fun _ ↦ hη _)
    fun _ ↦ hX.kanComplex_obj _

/-- An invertible string gives an invertible edge of the fibrant diagram. -/
theorem isInvertibleEdge_columnUnit {m a : ℕ} (c : SimplexCategory) {f : P.cat m a 1}
    (hf : IsInvertibleString (P.column (SegalGamma.mk m) (op ⦋a⦌)) f) :
    SimplicialSpace.IsInvertibleEdge ((X.directionFamily 1).obj (cellIndex m a c))
      ((P.columnUnit c η m a 1).app _ (stringVertex f (op c))) := by
  let Z := (P.stringSpace.level m).direction 1 (![⦋a⦌, ⦋0⦌, c] : MultiSimplex 3)
  obtain ⟨⟨s, z, ⟨es⟩, ⟨ez⟩⟩, t, z', ⟨et⟩, ⟨ez'⟩⟩ := hf
  refine SimplicialSpace.IsInvertibleEdge.map (columnComparison η m a c) (X := Z)
      (f := stringVertex f (op c)) ?_
  have h₁ : ∀ (i : Fin 3) {u : P.cat m a 2} {v : P.cat m a 1}
      (_ : (P.restrB m a (SimplexCategory.δ i)).obj u ≅ v),
      SSet.π₀.mk ((Z.δ i).app _ (stringVertex u (op c))) =
        SSet.π₀.mk (stringVertex v (op c)) := fun i {u v} e ↦
    π₀_mk_map_stringVertex (P.restrB m a (SimplexCategory.δ i)) e (op c)
  have h₂ : ∀ u : P.cat m a 0, SSet.π₀.mk ((Z.σ 0).app _ (stringVertex u (op c))) =
      SSet.π₀.mk (stringVertex ((P.restrB m a (SimplexCategory.σ 0)).obj u) (op c)) := fun u ↦
    π₀_mk_map_stringVertex (P.restrB m a (SimplexCategory.σ 0)) (Iso.refl _) (op c)
  exact ⟨⟨stringVertex s (op c), stringVertex z (op c), h₁ 2 es, (h₁ 1 ez).trans (h₂ z).symm⟩,
    stringVertex t (op c), stringVertex z' (op c), h₁ 0 et, (h₁ 1 ez').trans (h₂ z').symm⟩

variable (P) in
theorem edgeTuple_comm (c : SimplexCategoryᵒᵖ) (j : Fin 2) :
    coreNerve.{w}.map (X := (P.cat 1 1 1, c)) (Y := (P.cat 1 0 1, c))
        ((P.restrA 1 (SimplexCategory.δ j) 1).toCatHom, 𝟙 c) ≫
      coreNerve.{w}.map (X := (P.cat 1 0 1, c)) (Y := (P.cat 1 0 0, c))
        ((P.restrB 1 0 (SimplexCategory.δ (1 : Fin 2))).toCatHom, 𝟙 c) =
    P.endMap c 1 1 1 ≫ coreNerve.{w}.map (X := (P.cat 1 1 0, c)) (Y := (P.cat 1 0 0, c))
        ((P.restrA 1 (SimplexCategory.δ j) 0).toCatHom, 𝟙 c) :=
  congrArg (fun G ↦ nerveMap (Functor.mapComposableArrows G c.unop.len).core)
    (P.restrB_restrA (SimplexCategory.δ j) (SimplexCategory.δ (1 : Fin 2))).symm

variable (P) in
/-- The space of strings of length `1` on an edge over that of pairs of a string on a vertex and
a start on the edge which agree up to a path. -/
noncomputable abbrev edgeTuple (c : SimplexCategoryᵒᵖ) (j : Fin 2) :
    coreNerve.{w}.obj (P.cat 1 1 1, c) ⟶
      haveI := kanComplex_coreNerve (P.cat 1 0 0, c)
      homotopyFiberProduct
        (coreNerve.{w}.map (X := (P.cat 1 0 1, c)) (Y := (P.cat 1 0 0, c))
          ((P.restrB 1 0 (SimplexCategory.δ (1 : Fin 2))).toCatHom, 𝟙 _))
        (coreNerve.{w}.map (X := (P.cat 1 1 0, c)) (Y := (P.cat 1 0 0, c))
          ((P.restrA 1 (SimplexCategory.δ j) 0).toCatHom, 𝟙 _)) :=
  haveI := kanComplex_coreNerve (P.cat 1 0 0, c)
  homotopyFiberProduct.lift _ _ (P.edgeTuple_comm c j)

/-- Every string on a vertex and start on the edge over it come, up to a path, from an invertible
string on the edge. -/
theorem IsSegalDiagram.exists_invertibleString_edgeTuple (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) (j : Fin 2)
    (y : SSet.π₀ (haveI := kanComplex_coreNerve (P.cat 1 0 0, op ⦋0⦌)
      homotopyFiberProduct
        (coreNerve.{w}.map (X := (P.cat 1 0 1, op ⦋0⦌)) (Y := (P.cat 1 0 0, op ⦋0⦌))
          ((P.restrB 1 0 (SimplexCategory.δ (1 : Fin 2))).toCatHom, 𝟙 _))
        (coreNerve.{w}.map (X := (P.cat 1 1 0, op ⦋0⦌)) (Y := (P.cat 1 0 0, op ⦋0⦌))
          ((P.restrA 1 (SimplexCategory.δ j) 0).toCatHom, 𝟙 _)))) :
    ∃ f : P.cat 1 1 1, IsInvertibleString (P.column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
      SSet.mapπ₀ (P.edgeTuple (op ⦋0⦌) j) (SSet.π₀.mk (stringVertex f (op ⦋0⦌))) = y := by
  have := kanComplex_coreNerve (P.cat 1 0 0, op ⦋0⦌)
  have := kanComplex_nerve (Core (ComposableArrows (P.cat 1 0 0) 0))
  have := h.isThin_core 1 0 0
  let G := P.restrB 1 0 (SimplexCategory.δ (1 : Fin 2))
  let G' := P.restrA 1 (SimplexCategory.δ j) 0
  obtain ⟨r, rfl⟩ := (isWeakEquivalence_coreNervePullback G G' 0).bijective_mapπ₀.2 y
  induction r with
  | mk r =>
    let r₀ : ComposableArrows (Core (ComposableArrows (CategoricalPullback G G') 0)) 0 := r
    let r' : CategoricalPullback G G' := (r₀.obj 0).of.obj 0
    have hid : P.restrB 1 0 (SimplexCategory.σ (0 : Fin 1)) ⋙
        P.restrB 1 0 (SimplexCategory.δ (1 : Fin 2)) = 𝟭 (P.cat 1 0 0) :=
      congrArg Cat.Hom.toFunctor ((P.map_comp _ _).symm.trans ((congrArg P.map
        (Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _)
          (congrArg Quiver.Hom.op (Subsingleton.elim
            (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ 0) (𝟙 _)))))).trans (P.map_id _)))
    let ends : Fin 2 → P.cat 1 0 1 := fun i ↦ if i = j then r'.fst else
      (P.restrB 1 0 (SimplexCategory.σ 0)).obj ((P.restrA 1 (SimplexCategory.δ i) 0).obj r'.snd)
    obtain ⟨f, hf, ⟨u⟩, hv⟩ := hs.exists_lift_invertible r'.snd ends fun i ↦ by
      dsimp only [ends]
      split_ifs with hi
      · subst hi
        exact ⟨r'.iso⟩
      · exact ⟨eqToIso (Functor.congr_obj hid _)⟩
    obtain ⟨v⟩ : Nonempty ((P.restrA 1 (SimplexCategory.δ j) 1).obj f ≅ r'.fst) := by
      simpa [ends] using hv j
    refine ⟨f, hf, ?_⟩
    let T : P.cat 1 1 1 ⥤ CategoricalPullback G G' :=
      (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback G G' _).obj
        ⟨P.restrA 1 (SimplexCategory.δ j) 1, P.restrB 1 1 (SimplexCategory.δ (1 : Fin 2)),
          eqToIso (P.restrB_restrA (SimplexCategory.δ j) (SimplexCategory.δ (1 : Fin 2))).symm⟩
    let w : ComposableArrows (Core (ComposableArrows (P.cat 1 1 1) 0)) 0 :=
      ComposableArrows.mk₀ ⟨(Functor.const _).obj f⟩
    let t : ComposableArrows (Core (ComposableArrows (CategoricalPullback G G') 0)) 0 :=
      w ⋙ (T.mapComposableArrows 0).core
    have ht : SSet.π₀.mk (X := nerve (Core (ComposableArrows (CategoricalPullback G G') 0))) t =
        SSet.π₀.mk r₀ := by
      refine (π₀_mk_eq_iff_nonempty_iso _ _).2 ⟨Core.isoMk (NatIso.ofComponents
        (fun i ↦ CategoricalPullback.mkIso v u ((h.isThin 1 0 _ _).allEq _ _) ≪≫
          eqToIso (congrArg _ (Subsingleton.elim (α := Fin 1) 0 i)))
        fun {a b} g ↦ by
          obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
          obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
          obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
          simp)⟩
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (congrArg (SSet.mapπ₀ _) ht))
    refine Eq.trans (congrArg SSet.π₀.mk ?_) (SSet.mapπ₀_mk _ _).symm
    exact homotopyFiberProduct_ext_of_isThin
      (Z := Core (ComposableArrows (P.cat 1 0 0) 0)) _ _ rfl rfl

variable (hs : P.IsSegalDiagram) (h : P.IsStringDiagram) (hX : IsInjectivelyFibrant X)
  (hη : IsLevelwiseWeakEquivalence η)

include hs h hX hη in
/-- Over one point edges starting at a vertex of an edge lift to equivalences starting at it. -/
theorem hasLiftingProperty_invertibleArrowsOver_ends (j : Fin 2) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{w}).Subcomplex).ι
      (SSet.invertibleArrowsOver (SimplicialSpace.levelVerticesMap ((X.directionFamily 1).map
        (indexMap (𝟙 (SegalGamma.mk 1)) (SimplexCategory.δ j) ⦋0⦌)))) := by
  have hk := fun a b ↦ kanComplex_cell hX 1 a ⦋0⦌ b
  have := hk 0 0
  have := hk 0 1
  have := hk 1 0
  have := kanComplex_coreNerve (P.cat 1 0 0, op ⦋0⦌)
  have := kanComplex_coreNerve (P.cat 1 0 1, op ⦋0⦌)
  have := kanComplex_coreNerve (P.cat 1 1 0, op ⦋0⦌)
  refine hasLiftingProperty_invertibleArrowsOver_of_π₀
    (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
      (GammaSpace.isInjectiveFibration_map hX _ (injective_restrictIndex_indexMap ⦋0⦌ _ _)))
    (isDiscretelyFibrant_direction (hX.gammaLevel _) 1 _)
    (isDiscretelyFibrant_direction (hX.gammaLevel _) 1 _)
    (isSegalSpace_cell h hX hη 1 1 ⦋0⦌) fun y ↦ ?_
  have hn₁ : coreNerve.{w}.map (X := (P.cat 1 0 1, op ⦋0⦌)) (Y := (P.cat 1 0 0, op ⦋0⦌))
      ((P.restrB 1 0 (SimplexCategory.δ (1 : Fin 2))).toCatHom, 𝟙 _) ≫
        P.columnUnit ⦋0⦌ η 1 0 0 = P.columnUnit ⦋0⦌ η 1 0 1 ≫
          ((X.directionFamily 1).obj (cellIndex 1 0 ⦋0⦌)).map (SimplexCategory.δ (1 : Fin 2)).op :=
    P.columnUnit_endMap ⦋0⦌ η 1
  have hn₂ := P.columnUnit_natural ⦋0⦌ η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.δ j) 0
  have hξ := isWeakEquivalence_hofibMap hn₁ hn₂ (hη _) (hη _) (hη _)
  obtain ⟨r, hr⟩ := hξ.bijective_mapπ₀.2 y
  obtain ⟨f, hf, hfr⟩ := hs.exists_invertibleString_edgeTuple h j r
  refine ⟨_, isInvertibleEdge_columnUnit (η := η) ⦋0⦌ hf, ?_⟩
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (hofibMap hn₁ hn₂)) hfr).trans hr)
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans (congrArg SSet.π₀.mk ?_)
    ((congrArg (SSet.mapπ₀ (hofibMap hn₁ hn₂)) (SSet.mapπ₀_mk _ _)).trans
      (SSet.mapπ₀_mk _ _)).symm)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((homotopyFiberProduct.lift_hofibMap (P.edgeTuple_comm (op ⦋0⦌) j) hn₁ hn₂).trans
      ((homotopyFiberProduct.lift_congr (P.columnUnit_natural ⦋0⦌ η (𝟙 (SegalGamma.mk 1))
          (SimplexCategory.δ j) 1)
        (P.columnUnit_endMap ⦋0⦌ η 1)).trans
          (homotopyFiberProduct.comp_lift (P.columnUnit ⦋0⦌ η 1 1 1)
            (NatTrans.naturality _ _).symm).symm)) (op ⦋0⦌))
    (stringVertex f (op ⦋0⦌))).symm

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
