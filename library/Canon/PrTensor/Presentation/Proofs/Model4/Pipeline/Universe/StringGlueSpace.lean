import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CorePullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Product
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringGlue
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringPoints

/-!
# The space of glued strings

Over one point the spaces of diagrams on `[a + 1]` meet every component of the homotopy fibre
product of those on `[a]` and on `[1]`, and for strings of length `1` they are this homotopy fibre
product over the spaces of their ends.
-/

universe w

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel.Universe

open Canon

/-- A commutative square of functors gives one of spaces of strings. -/
theorem coreNerve_map_comp_eq {X Y Y' Z : Cat.{w, w}} (c : SimplexCategoryᵒᵖ) {F : X ⥤ Y}
    {G : Y ⥤ Z} {F' : X ⥤ Y'} {G' : Y' ⥤ Z} (h : F ⋙ G = F' ⋙ G') :
    coreNerve.{w}.map (X := (X, c)) (Y := (Y, c)) (F.toCatHom, 𝟙 c) ≫
        coreNerve.{w}.map (X := (Y, c)) (Y := (Z, c)) (G.toCatHom, 𝟙 c) =
      coreNerve.{w}.map (X := (X, c)) (Y := (Y', c)) (F'.toCatHom, 𝟙 c) ≫
        coreNerve.{w}.map (X := (Y', c)) (Y := (Z, c)) (G'.toCatHom, 𝟙 c) :=
  congrArg (fun K ↦ nerveMap (Functor.mapComposableArrows K c.unop.len).core) h

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w}) (c : SimplexCategoryᵒᵖ) (a b : ℕ)

/-- The map of spaces of strings of the front. -/
abbrev frontMap : coreNerve.{w}.obj (P.cat 1 (a + 1) b, c) ⟶ coreNerve.{w}.obj (P.cat 1 a b, c) :=
  coreNerve.{w}.map (X := (P.cat 1 (a + 1) b, c)) (Y := (P.cat 1 a b, c))
    ((P.restrFront 1 a b).toCatHom, 𝟙 c)

/-- The map of spaces of strings of the last edge. -/
abbrev backMap : coreNerve.{w}.obj (P.cat 1 (a + 1) b, c) ⟶ coreNerve.{w}.obj (P.cat 1 1 b, c) :=
  coreNerve.{w}.map (X := (P.cat 1 (a + 1) b, c)) (Y := (P.cat 1 1 b, c))
    ((P.restrBack 1 a b).toCatHom, 𝟙 c)

/-- The map of spaces of strings of the last vertex. -/
abbrev lastMap : coreNerve.{w}.obj (P.cat 1 a b, c) ⟶ coreNerve.{w}.obj (P.cat 1 0 b, c) :=
  coreNerve.{w}.map (X := (P.cat 1 a b, c)) (Y := (P.cat 1 0 b, c))
    ((P.restrLast 1 a b).toCatHom, 𝟙 c)

/-- The map of spaces of strings of the first vertex of an edge. -/
abbrev firstMap : coreNerve.{w}.obj (P.cat 1 1 b, c) ⟶ coreNerve.{w}.obj (P.cat 1 0 b, c) :=
  coreNerve.{w}.map (X := (P.cat 1 1 b, c)) (Y := (P.cat 1 0 b, c))
    ((P.restrFirst 1 b).toCatHom, 𝟙 c)

/-- The target of gluing: the homotopy fibre product of the spaces on `[a]` and on `[1]`. -/
noncomputable abbrev gluingSpace : SSet.{w} :=
  haveI := kanComplex_coreNerve (P.cat 1 0 b, c)
  homotopyFiberProduct (P.lastMap c a b) (P.firstMap c b)

theorem frontMap_lastMap :
    P.frontMap c a b ≫ P.lastMap c a b = P.backMap c a b ≫ P.firstMap c b :=
  coreNerve_map_comp_eq c
    (P.restrFront_restrLast 1 a b)

/-- The comparison of the spaces on `[a + 1]` with the homotopy fibre product. -/
noncomputable abbrev glueMap : coreNerve.{w}.obj (P.cat 1 (a + 1) b, c) ⟶ P.gluingSpace c a b :=
  haveI := kanComplex_coreNerve (P.cat 1 0 b, c)
  homotopyFiberProduct.lift (P.frontMap c a b) (P.backMap c a b) (P.frontMap_lastMap c a b)

theorem lastMap_endMap (i : Fin 2) :
    P.lastMap c a 1 ≫ P.endMap c 1 0 i = P.endMap c 1 a i ≫ P.lastMap c a 0 :=
  coreNerve_map_comp_eq c
    (P.restrB_restrA (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)) (SimplexCategory.δ i)).symm

theorem firstMap_endMap (i : Fin 2) :
    P.firstMap c 1 ≫ P.endMap c 1 0 i = P.endMap c 1 1 i ≫ P.firstMap c 0 :=
  coreNerve_map_comp_eq c
    (P.restrB_restrA (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.δ i)).symm

/-- The ends of a point of the homotopy fibre product. -/
noncomputable def gluingEndMap (i : Fin 2) : P.gluingSpace c a 1 ⟶ P.gluingSpace c a 0 :=
  haveI := kanComplex_coreNerve (P.cat 1 0 0, c)
  haveI := kanComplex_coreNerve (P.cat 1 0 1, c)
  hofibMap (P.lastMap_endMap c a i) (P.firstMap_endMap c i)

variable {P} {a b}

/-- The groupoid of chains of points is thin. -/
theorem IsStringDiagram.isThin_core (h : P.IsStringDiagram) (m a n : ℕ) :
    Quiver.IsThin (Core (ComposableArrows (P.cat m a 0) n)) := fun _ _ ↦
  ⟨fun _ _ ↦ Core.hom_ext (NatTrans.ext (funext fun _ ↦ (h.isThin m a _ _).allEq _ _))⟩

/-- Every component of the homotopy fibre product of diagrams comes from a diagram. -/
theorem IsSegalDiagram.surjective_mapπ₀_glueMap (hs : P.IsSegalDiagram) (h : P.IsStringDiagram)
    (a : ℕ) : Function.Surjective (SSet.mapπ₀ (P.glueMap c a 0)) := by
  have := kanComplex_coreNerve (P.cat 1 0 0, c)
  have := h.isThin_core 1 0 c.unop.len
  have := kanComplex_nerve (Core (ComposableArrows (P.cat 1 0 0) c.unop.len))
  intro y
  obtain ⟨q, rfl⟩ := (isWeakEquivalence_coreNervePullback (P.restrLast 1 a 0)
    (P.restrFirst 1 0) c.unop.len).bijective_mapπ₀.2 y
  induction q with
  | mk q =>
    let q' : ComposableArrows (Core (ComposableArrows (P.GluingData a 0) c.unop.len)) 0 := q
    have := h.isThin 1 a
    have := h.isThin 1 1
    obtain ⟨z, ⟨e⟩⟩ := (hs.essSurj_glueFunctor h a).mem_essImage ((q'.obj 0).of.obj 0)
    let w : ComposableArrows (Core (ComposableArrows (P.cat 1 (a + 1) 0) c.unop.len)) 0 :=
      ComposableArrows.mk₀ ⟨(Functor.const _).obj z⟩
    refine ⟨SSet.π₀.mk w, ?_⟩
    let w' : ComposableArrows (Core (ComposableArrows (P.GluingData a 0) c.unop.len)) 0 :=
      w ⋙ ((P.glueFunctor a 0).mapComposableArrows c.unop.len).core
    have hw : SSet.π₀.mk (X := nerve (Core (ComposableArrows (P.GluingData a 0) c.unop.len))) w' =
        SSet.π₀.mk q' := by
      have ha := h.isGroupoid_zero 1 a
      have h1 := h.isGroupoid_zero 1 1
      have thin : ∀ {x y : P.GluingData a 0} (u v : x ⟶ y), u = v := fun u v ↦
        CategoricalPullback.Hom.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      refine (π₀_mk_eq_iff_nonempty_iso _ _).2 ⟨Core.isoMk (NatIso.ofComponents
        (fun i ↦ e ≪≫ CategoricalPullback.mkIso
          (@asIso _ _ _ _ _ (IsGroupoid.all_isIso
              ((q'.obj 0).of.map (homOfLE (Fin.zero_le i))).fst))
          (@asIso _ _ _ _ _ (IsGroupoid.all_isIso
              ((q'.obj 0).of.map (homOfLE (Fin.zero_le i))).snd))
          ((h.isThin 1 0 _ _).allEq _ _))
        fun _ ↦ thin _ _)⟩
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ _) hw)
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans (congrArg SSet.π₀.mk ?_) (SSet.mapπ₀_mk _ _).symm)
    exact homotopyFiberProduct_ext_of_isThin
      (Z := Core (ComposableArrows (P.cat 1 0 0) c.unop.len)) _ _ rfl rfl

variable (P) in
theorem endsGlueSquare_comm (h : P.IsStringDiagram) (a : ℕ) :
    (Pi.lift fun i : Fin 2 ↦ P.endMap c 1 (a + 1) i) ≫
        Pi.lift (fun i : Fin 2 ↦ Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat 1 (a + 1) 0, c)) i ≫
          P.glueMap c a 0) =
      P.glueMap c a 1 ≫ Pi.lift (fun i : Fin 2 ↦ P.gluingEndMap c a i) := by
  have := kanComplex_coreNerve (P.cat 1 0 0, c)
  have := h.isThin_core 1 0 c.unop.len
  have := kanComplex_nerve (Core (ComposableArrows (P.cat 1 0 0) c.unop.len))
  refine Pi.hom_ext _ _ fun i ↦ ?_
  simp only [Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    homotopyFiberProduct_ext_of_isThin
      (Z := Core (ComposableArrows (P.cat 1 0 0) c.unop.len)) _ _ ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun G ↦
      nerveMap (Functor.mapComposableArrows G c.unop.len).core)
        (P.restrB_restrA (m := 1) (SimplicialSpace.frontIncl a 1) (SimplexCategory.δ i))) l) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun G ↦
      nerveMap (Functor.mapComposableArrows G c.unop.len).core)
        (P.restrB_restrA (m := 1) (SimplicialSpace.backIncl a 1) (SimplexCategory.δ i))) l) x

/-- A component of a composite with a map into a product. -/
private theorem comp_lift_π {J : Type} {S T : SSet.{w}} {K : J → SSet.{w}} (α : S ⟶ T)
    (β : ∀ j, T ⟶ K j) (j : J) : (α ≫ Pi.lift β) ≫ Pi.π K j = α ≫ β j := by
  rw [Category.assoc, Pi.lift_π]

/-- Over their ends, the spaces of strings of length `1` on `[a + 1]` are the homotopy fibre
products: the square is a homotopy pullback. -/
theorem IsSegalDiagram.isHomotopyPullback_glue (hs : P.IsSegalDiagram) (h : P.IsStringDiagram)
    (a : ℕ) :
    haveI := kanComplex_coreNerve (P.cat 1 0 0, c)
    haveI := kanComplex_pi (K := fun _ : Fin 2 ↦ P.gluingSpace c a 0) fun _ ↦
      @kanComplex_homotopyFiberProduct _ _ _ (kanComplex_coreNerve _) (kanComplex_coreNerve _)
        (kanComplex_coreNerve _) _ _
    IsHomotopyPullback
      (f := Pi.lift fun i : Fin 2 ↦ Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat 1
          (a + 1) 0, c)) i ≫
        P.glueMap c a 0)
      (g := Pi.lift fun i : Fin 2 ↦ P.gluingEndMap c a i)
      (Pi.lift fun i : Fin 2 ↦ P.endMap c 1 (a + 1) i) (P.glueMap c a 1)
      (P.endsGlueSquare_comm c h a) := by
  have := kanComplex_coreNerve (P.cat 1 0 0, c)
  have := kanComplex_coreNerve (P.cat 1 0 1, c)
  have := kanComplex_coreNerve (P.cat 1 a 0, c)
  have := kanComplex_coreNerve (P.cat 1 a 1, c)
  have := kanComplex_coreNerve (P.cat 1 1 0, c)
  have := kanComplex_coreNerve (P.cat 1 1 1, c)
  have := kanComplex_coreNerve (Cat.of (∀ _ : Fin 2, P.cat 1 (a + 1) 0), c)
  have := kanComplex_pi (K := fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat 1 (a + 1) 0, c))
    fun _ ↦ kanComplex_coreNerve _
  have := kanComplex_homotopyFiberProduct (P.lastMap c a 0) (P.firstMap c 0)
  have := kanComplex_homotopyFiberProduct (P.lastMap c a 1) (P.firstMap c 1)
  have := kanComplex_nerve (Core (ComposableArrows (∀ _ : Fin 2, P.GluingData a 0) c.unop.len))
  have := kanComplex_nerve (Core (ComposableArrows (P.GluingData a 1) c.unop.len))
  have := h.isThin_core 1 0 c.unop.len
  have := kanComplex_nerve (Core (ComposableArrows (P.cat 1 0 0) c.unop.len))
  let sq := ((hs.isCategoricalPullback_glue h a).chains c.unop.len).core
  have := kanComplex_pi (K := fun _ : Fin 2 ↦
    homotopyFiberProduct (nerveMap ((P.restrLast 1 a 0).mapComposableArrows c.unop.len).core)
      (nerveMap ((P.restrFirst 1 0).mapComposableArrows c.unop.len).core))
    fun _ ↦ inferInstanceAs (SSet.KanComplex (P.gluingSpace c a 0))
  have := kanComplex_nerve (Core (ComposableArrows (P.cat 1 0 1) c.unop.len))
  have : SSet.KanComplex
      (homotopyFiberProduct (nerveMap ((P.restrLast 1 a 1).mapComposableArrows c.unop.len).core)
        (nerveMap ((P.restrFirst 1 1).mapComposableArrows c.unop.len).core)) :=
    inferInstanceAs (SSet.KanComplex (P.gluingSpace c a 1))
  have hZ := isWeakEquivalence_piLift_coreNervePullback (P.restrLast 1 a 0) (P.restrFirst 1 0)
    (Fin 2) c.unop.len
  have hX := isWeakEquivalence_coreNerve_pi (fun _ : Fin 2 ↦ P.cat 1 (a + 1) 0) c
  have hY := isWeakEquivalence_coreNervePullback (P.restrLast 1 a 1) (P.restrFirst 1 1) c.unop.len
  have hW : IsWeakEquivalence (𝟙 (coreNerve.{w}.obj (P.cat 1 (a + 1) 1, c))) :=
    IsWeakEquivalence.of_isIso _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence ?_ ?_ ?_ ?_ hW hX hY hZ).1
    (isHomotopyPullback_nerveMap sq)
  · refine Pi.hom_ext _ _ fun i ↦ ?_
    rw [Category.id_comp, Pi.lift_π]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ i))).trans
      (congrArg (fun G : P.cat 1 (a + 1) 1 ⥤ P.cat 1 (a + 1) 0 ↦
        nerveMap (G.mapComposableArrows c.unop.len).core)
        (Functor.pi'_eval (fun i ↦ P.restrB 1 (a + 1) (SimplexCategory.δ i)) i))
  · refine Eq.trans ?_ (Category.id_comp _).symm
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · rfl
    · rfl
    refine Eq.trans ?_ (GroupoidNerve.path_eqToHom
      (congrArg (fun G ↦ x ⋙ (Functor.mapComposableArrows G c.unop.len).core)
        (P.restrFront_restrLast 1 a 1)))
    refine congrArg GroupoidNerve.path (NatTrans.ext (funext fun j ↦
      Core.hom_ext (NatTrans.ext (funext fun k ↦ ?_))))
    simp [eqToHom_app, IsCategoricalPullback.core_hom_eqToHom]
    rfl
  · refine Pi.hom_ext _ _ fun i ↦ ?_
    refine ((comp_lift_π _ _ i).trans ?_).trans
      ((comp_lift_π (K := fun _ : Fin 2 ↦ P.gluingSpace c a 0)
        (Pi.lift fun j : Fin 2 ↦ coreNerve.{w}.map
          (X := (Cat.of (∀ _ : Fin 2, P.cat 1 (a + 1) 0), c)) (Y := (P.cat 1 (a + 1) 0, c))
          ((Pi.eval (fun _ : Fin 2 ↦ (P.cat 1 (a + 1) 0 : Type w)) j).toCatHom, 𝟙 c))
        (fun i ↦ Pi.π (fun _ : Fin 2 ↦ coreNerve.{w}.obj (P.cat 1
            (a + 1) 0, c)) i ≫ P.glueMap c a 0)
        i).trans (Pi.lift_π_assoc _ i _)).symm
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine homotopyFiberProduct_ext_of_isThin
      (Z := Core (ComposableArrows (P.cat 1 0 0) c.unop.len)) _ _ ?_ ?_
    · rfl
    · rfl
  · refine Pi.hom_ext _ _ fun i ↦ ?_
    refine ((comp_lift_π _ _ i).trans ?_).trans
      (comp_lift_π (K := fun _ : Fin 2 ↦ P.gluingSpace c a 0)
        (coreNervePullback (P.restrLast 1 a 1) (P.restrFirst 1 1) c.unop.len)
        (fun i ↦ P.gluingEndMap c a i) i).symm
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine homotopyFiberProduct_ext_of_isThin
      (Z := Core (ComposableArrows (P.cat 1 0 0) c.unop.len)) _ _ ?_ ?_
    · rfl
    · rfl

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
