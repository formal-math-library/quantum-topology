import Canon.StandardForms.SkeinBaseChange.Recolour
import Canon.RibbonGraph.InManifold.Sanity
import Canon.Lemmas.FurtherNotions.Recolour.Barbell
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Lemmas.StandardForms.SkeinBaseChange.LegColours

/-!
# Tests for the change of colours of ribbon graphs along a monoidal functor

* Every graph has a recolouring, in a Hausdorff manifold exactly one, whichever drawing is used,
  and in any manifold exactly one if it has no coupons; it has the same points, and its ribbons are those of the graph
  with each colour replaced by its image; the empty graph has the empty one only.
* The comparison of duals carries the dual evaluation to the image of the evaluation, and the
  comparison of two upward legs is the tensor comparison of the functor.
* The identity functor changes nothing, coupons included.
* A coupon without legs coloured `f` gets the colour `ε ≫ F f ≫ η`, and a coupon coloured by
  the evaluation of `X` the evaluation of `F X`.
* The unknot coloured `X` goes to the unknot coloured `F X`, and to no unknot of another colour.
* Coupons with legs: in the barbell of the 3-sphere the evaluation of `R` followed by `a` goes to
  the evaluation of `F R` followed by `F a`, and `b` followed by a coevaluation likewise.
* Recolouring along `F ⋙ G` is recolouring along `F` and then along `G`.
-/

namespace StandardForms.SkeinBaseChange.RecolourTests

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

universe v u v' u' v'' u''

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Monoidal]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- Every graph has a recolouring. -/
theorem exists_isRecolouring (T : InManifold C o) : ∃ T', IsRecolouring F T T' := by
  obtain ⟨hc, -, -⟩ | ⟨P, h1, h2⟩ := T.exists_drawing
  · exact ⟨⟨∅, ∅, ∅, Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inl ⟨hc, rfl⟩⟩
  · refine ⟨(mapDrawing F P).graph, Or.inr ⟨P, ?_, rfl⟩⟩
    cases T
    simp only [Prod.ext_iff] at h2
    obtain ⟨h2a, h2b⟩ := h2
    simp only [InManifold.Drawing.graph, InManifold.mk.injEq]
    exact ⟨h1, h2a, h2b⟩

/-- The points of a graph are kept. -/
theorem carrier_eq (T : InManifold C o) (T' : InManifold D o) (h : IsRecolouring F T T') :
    T'.carrier = T.carrier := by
  obtain ⟨h1, h2⟩ | ⟨P, rfl, rfl⟩ := h
  · rw [h1, h2]
  · rfl

/-- A nonempty graph does not go to the empty graph. -/
theorem not_isRecolouring_empty (T : InManifold C o) (T' : InManifold D o)
    (hT : T.carrier.Nonempty) (hT' : T'.carrier = ∅) : ¬ IsRecolouring F T T' :=
  fun h => hT.ne_empty ((carrier_eq F T T' h).symm.trans hT')

/-- The ribbons of the recoloured graph are those of the graph, with the colours moved by `F`. -/
theorem strands_eq (T : InManifold C o) (T' : InManifold D o) (h : IsRecolouring F T T') :
    T'.strands = (fun z => ⟨z.1, z.2.1, z.2.2.1, F.obj z.2.2.2⟩) '' T.strands := by
  obtain ⟨h1, h2⟩ | ⟨P, rfl, rfl⟩ := h
  · have e1 := InManifold.strands_eq_empty_of_support_eq_empty T (T.support_eq_carrier.trans h1)
    have e2 := InManifold.strands_eq_empty_of_support_eq_empty T' (T'.support_eq_carrier.trans h2)
    rw [e1, e2, image_empty]
  · ext z
    constructor
    · rintro ⟨w, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩

/-- The comparison of duals carries the evaluation of `(F X)ᘁ` to the image of that of `Xᘁ`. -/
theorem dualComparison_evaluation (X : C) :
    ((dualComparison F X).hom ▷ F.obj X) ≫ ε_ (F.obj X) (F.obj X)ᘁ =
      Functor.LaxMonoidal.μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ Functor.OplaxMonoidal.η F := by
  refine (@rightAdjointMate_comp_evaluation D _ _ (F.obj X) (F.obj X)
    ⟨(F.obj X)ᘁ⟩ (@HasRightDual.mk D _ _ (F.obj X) (F.obj Xᘁ)
      (Functor.Monoidal.mapExactPairing F X Xᘁ)) (𝟙 (F.obj X))).trans ?_
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

/-- For one leg directed upwards there is nothing to compare, and for two the comparison is the
tensor comparison of `F`. -/
theorem legsComparison_upward (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (b b' : Fin Γ.ribbons × Bool) (hb : Γ.upward b below = true) (hb' : Γ.upward b' below = true) :
    HEq (legsComparison F Γ col below [b]).hom (𝟙 (F.obj (col b.1))) ∧
      HEq (legsComparison F Γ col below [b, b']).hom
        (Functor.OplaxMonoidal.δ F (col b.1) (col b'.1)) := by
  have e : ∀ c, Γ.upward c below = true → Γ.legColour col below c = col c.1 := fun c hc => by
    rw [RibbonGraphB.legColour, if_pos hc]
  have e' : ∀ c, Γ.upward c below = true →
      Γ.legColour (fun r => F.obj (col r)) below c = F.obj (col c.1) := fun c hc => by
    rw [RibbonGraphB.legColour, if_pos hc]
  constructor
  · simp only [legsComparison, legComparison, dif_pos hb, eqToIso.hom]
    exact (eqToHom_heq_id_dom _ _ _).trans (by rw [e b hb])
  · have key : ∀ (A B : C) (A₀ B₀ : C) (A' B' : D) (hA : A = A₀) (hB : B = B₀)
        (h₁ : F.obj A = A') (h₂ : F.obj B = B'),
        HEq (Functor.OplaxMonoidal.δ F A B ≫ (eqToHom h₁ ⊗ₘ eqToHom h₂))
          (Functor.OplaxMonoidal.δ F A₀ B₀) := by
      intro A B A₀ B₀ A' B' hA hB h₁ h₂
      subst hA hB h₁ h₂
      simp
    refine (heq_of_eq ?_).trans (key _ _ _ _ _ _ (e b hb) (e b' hb')
      (by rw [e b hb, e' b hb]) (by rw [e b' hb']; exact (e' b' hb').symm))
    unfold legsComparison legComparison
    rw [dif_pos hb, legsComparison, legComparison, dif_pos hb']
    rfl

/-- For the identity functor the comparison of duals is the identity. -/
theorem dualComparison_id (X : C) : dualComparison (𝟭 C) X = Iso.refl Xᘁ := by
  have e : Functor.Monoidal.mapExactPairing (𝟭 C) X Xᘁ = HasRightDual.exact := by
    cases h : (HasRightDual.exact : ExactPairing X Xᘁ)
    simp only [Functor.Monoidal.mapExactPairing]
    congr 1
    · simp [ExactPairing.coevaluation]
    · simp [ExactPairing.evaluation]
  rw [dualComparison]
  exact (congrArg (fun p => rightDualIso p HasRightDual.exact) e).trans (rightDualIso_id _)

/-- For the identity functor the comparison of legs is the identity. -/
theorem legComparison_id (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (b : Fin Γ.ribbons × Bool) :
    legComparison (𝟭 C) Γ col below b = Iso.refl (Γ.legColour col below b) := by
  ext
  unfold legComparison
  split_ifs with h
  · rfl
  · rw [dualComparison_id]
    simp only [Iso.trans_hom, eqToIso.hom, Iso.refl_hom]
    exact (Category.assoc _ _ _).symm.trans (by simp)

/-- For the identity functor the comparison of products of legs is the identity. -/
theorem legsComparison_id (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool) :
    ∀ l : List (Fin Γ.ribbons × Bool),
      legsComparison (𝟭 C) Γ col below l = Iso.refl (tensorList (l.map (Γ.legColour col below)))
  | [] => Iso.ext (by simp [legsComparison]; rfl)
  | [b] => legComparison_id Γ col below b
  | b :: b' :: l => by
    refine Iso.ext ?_
    rw [legsComparison, legComparison_id, legsComparison_id Γ col below (b' :: l)]
    exact (Category.id_comp _).trans (id_tensorHom_id _ _)

/-- A coupon without legs coloured `f` gets the colour `F f`, read between the unit objects. -/
theorem isRecolouring_floating (f : 𝟙_ C ⟶ 𝟙_ C) (P : InManifold.Drawing C o)
    (Q : InManifold.Drawing D o) (hP : P.diagram = Diagram.floating rfl rfl f)
    (hQ : Q.diagram = Diagram.floating rfl rfl
      (CategoryStruct.comp (Functor.LaxMonoidal.ε F)
        (CategoryStruct.comp (F.map f) (Functor.OplaxMonoidal.η F))))
    (hn : Q.nhd = P.nhd) (hc : Q.chart = P.chart) : IsRecolouring F P.graph Q.graph := by
  refine Or.inr ⟨P, rfl, congrArg InManifold.Drawing.graph (Subtype.ext ?_)⟩
  refine Prod.ext ?_ (Prod.ext hn.symm hc.symm)
  show mapDiagram F P.diagram = Q.diagram
  rw [hP, hQ]
  have e : mapColouring F (Diagram.floating (A := (Boundary.empty : Boundary C))
        (B := Boundary.empty) rfl rfl f).colouring =
      (Diagram.floating (A := (Boundary.empty : Boundary D)) (B := Boundary.empty) rfl rfl
        (CategoryStruct.comp (Functor.LaxMonoidal.ε F)
          (CategoryStruct.comp (F.map f) (Functor.OplaxMonoidal.η F)))).colouring := by
    simp only [mapColouring, Diagram.floating]
    congr 1
    funext r
    exact r.elim0
  unfold mapDiagram
  simp only [e]
  rfl

/-- A ribbon from the bottom base of a coupon back to it: the left leg points downwards, the
right one upwards, and a colour of the coupon is a morphism `Xᘁ ⊗ X ⟶ 𝟙`. -/
def capGraph : RibbonGraphB where
  ribbons := 1
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := if top then [] else [(0, false), (0, true)]
  legs_nodup _ top := by cases top <;> decide
  legs_disjoint c top c' top' h z hz hz' := by
    fin_cases c
    fin_cases c'
    cases top <;> cases top' <;> simp_all
  annular_not_leg _ _ _ _ h := nomatch h

/-- A coupon with a downward and an upward leg coloured by the evaluation of `X` gets, as its
colour, the evaluation of `F X`. -/
theorem mapColouring_evaluation (X : C) :
    (mapColouring F (⟨fun _ => X, fun _ => ε_ X Xᘁ⟩ : capGraph.Colouring C)).coupon (0 : Fin 1) =
      ε_ (F.obj X) (F.obj X)ᘁ := by
  simp only [mapColouring]
  show CategoryStruct.comp (legsComparison F capGraph (fun _ => X) true [((0 : Fin 1), false), ((0 : Fin 1), true)]).inv
    (CategoryStruct.comp (F.map (ε_ X Xᘁ))
      (legsComparison F capGraph (fun _ => X) false []).hom) = _
  have e0 : (legComparison F capGraph (fun _ => X) true ((0 : Fin 1), false)).inv =
      (dualComparison F X).inv := by
    unfold legComparison
    rw [dif_neg (by decide)]
    exact (Category.assoc _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _))
  have e1 : (legComparison F capGraph (fun _ => X) true ((0 : Fin 1), true)).inv =
      𝟙 (F.obj X) := by
    unfold legComparison
    rw [dif_pos (by decide)]
    rfl
  refine (congrArg (fun t : (F.obj X)ᘁ ⊗ F.obj X ⟶ F.obj Xᘁ ⊗ F.obj X =>
    CategoryStruct.comp (CategoryStruct.comp t (Functor.LaxMonoidal.μ F Xᘁ X))
      (CategoryStruct.comp (F.map (ε_ X Xᘁ)) (Functor.OplaxMonoidal.η F)))
    (congrArg₂ (MonoidalCategoryStruct.tensorHom) e0 e1)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  rw [← dualComparison_evaluation F X, tensorHom_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

/-- A graph without coupons has one recolouring: its ribbons, with the colours moved by `F`,
determine it. -/
theorem isRecolouring_unique_of_coupons_eq_empty (T : InManifold C o) (T₁ T₂ : InManifold D o)
    (hT : T.coupons = ∅) (h₁ : IsRecolouring F T T₁) (h₂ : IsRecolouring F T T₂) : T₁ = T₂ := by
  have key : ∀ T', IsRecolouring F T T' →
      T'.figure = ((fun z => ⟨z.1, z.2.1, z.2.2.1, F.obj z.2.2.2⟩) '' T.strands, ∅) := by
    intro T' h
    refine Prod.ext (strands_eq F T T' h) ?_
    obtain ⟨h1, h2⟩ | ⟨P, rfl, rfl⟩ := h
    · have e : T' = InManifold.void o := InManifold.eq_of_support_eq_empty
        (T'.support_eq_carrier.trans h2) (InManifold.void_support o)
      rw [e]
      rfl
    · refine eq_empty_of_forall_notMem ?_
      rintro w ⟨w₀, ⟨c, rfl⟩, -, -⟩
      exact eq_empty_iff_forall_notMem.1 hT
        (P.chart ∘ unitSquare.domRestrict (P.diagram.plaque c),
          Arrow.mk (P.diagram.colouring.coupon c))
        ⟨_, ⟨c, rfl⟩, rfl, Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩,
          fun _ _ _ _ h => h⟩
  exact InManifold.ext_figure ((key T₁ h₁).trans (key T₂ h₂).symm)

/-- The identity functor changes nothing. -/
theorem mapColouring_id {Γ : RibbonGraphB} (col : Γ.Colouring C) :
    mapColouring (𝟭 C) col = col := by
  cases col with
  | mk r c =>
    simp only [mapColouring, Functor.id_obj, legsComparison_id]
    congr 1
    funext i
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- A graph is recoloured to itself by the identity functor, and to no other graph. -/
theorem isRecolouring_id_iff (T T' : InManifold C o) :
    IsRecolouring (𝟭 C) T T' ↔ T' = T := by
  have key : ∀ P : InManifold.Drawing C o, (mapDrawing (𝟭 C) P).graph = P.graph := fun P => by
    simp only [InManifold.Drawing.graph, mapDrawing, InManifold.Drawing.diagram,
      InManifold.Drawing.chart, mapDiagram, mapColouring_id]
  constructor
  · rintro (⟨h, h'⟩ | ⟨P, rfl, rfl⟩)
    · exact InManifold.eq_of_support_eq_empty (T'.support_eq_carrier.trans h')
        (T.support_eq_carrier.trans h)
    · exact key P
  · rintro rfl
    obtain ⟨T'', h''⟩ := exists_isRecolouring (𝟭 C) T'
    obtain ⟨h, h'⟩ | ⟨P, hP, -⟩ := h''
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨P, hP, (key P).trans hP⟩

/-- A real example: the unknot of the 3-sphere coloured `X` goes to the unknot coloured `F X`,
and to the unknot coloured `Y` only for `Y = F X`. -/
theorem isRecolouring_roundGraph_iff (X : C) (Y : D) (d : Bool) :
    IsRecolouring F (roundGraph X d) (roundGraph Y d) ↔ Y = F.obj X := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := InManifoldSanity.roundGraph_strands_nonempty Y d
    obtain ⟨s, κ, -, -, -, hY⟩ := InManifoldSanity.roundGraph_strands Y d hz
    rw [strands_eq F _ _ h] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨s, κ, -, -, -, hX⟩ := InManifoldSanity.roundGraph_strands X d hw
    exact hY.symm.trans (congrArg F.obj hX)
  · rintro rfl
    refine Or.inr ⟨roundDrawing X d, rfl, ?_⟩
    have e : mapColouring F (Diagram.roundAnnulus X d).colouring =
        (Diagram.roundAnnulus (F.obj X) d).colouring := by
      simp only [mapColouring, Diagram.roundAnnulus]
      congr 1
      funext i
      exact i.elim0
    have e2 : mapDiagram F (Diagram.roundAnnulus X d) = Diagram.roundAnnulus (F.obj X) d := by
      unfold mapDiagram
      simp only [e]
      rfl
    show (mapDrawing F (roundDrawing X d)).graph = (roundDrawing (F.obj X) d).graph
    refine congrArg InManifold.Drawing.graph (Subtype.ext ?_)
    exact Prod.ext e2 rfl

/-- What the comparison of one leg is depends on the colour and the direction of the leg only. -/
theorem legComparison_arrow (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (b : Fin Γ.ribbons × Bool) :
    Arrow.mk (legComparison F Γ col below b).hom =
      if Γ.upward b below then Arrow.mk (𝟙 (F.obj (col b.1)))
      else Arrow.mk (dualComparison F (col b.1)).hom := by
  have key : ∀ {A B A' B' : D} (hA : A = A') (hB : B' = B) (f : A' ⟶ B'),
      Arrow.mk (CategoryStruct.comp (eqToHom hA) (CategoryStruct.comp f (eqToHom hB))) =
        Arrow.mk f := by
    intro A B A' B' hA hB f
    subst hA hB
    simp
  unfold legComparison
  split_ifs with h
  · have e : ∀ {A B X : D} (hAB : A = B) (hA : A = X), Arrow.mk (eqToHom hAB) = Arrow.mk (𝟙 X) := by
      intro A B X hAB hA
      subst hAB hA
      simp
    exact e (by rw [legColour, legColour, if_pos h, if_pos h]) (by rw [legColour, if_pos h])
  · exact key (by rw [legColour, if_neg h]) (by rw [legColour, if_neg h]) _

/-- The comparison of a list of legs depends on their colours and directions only. -/
theorem legsComparison_arrow (Γ Γ' : RibbonGraphB) (col : Fin Γ.ribbons → C)
    (col' : Fin Γ'.ribbons → C) (below : Bool) :
    ∀ (l : List (Fin Γ.ribbons × Bool)) (l' : List (Fin Γ'.ribbons × Bool)),
      l'.map (fun b => (col' b.1, Γ'.upward b below)) =
        l.map (fun b => (col b.1, Γ.upward b below)) →
      Arrow.mk (legsComparison F Γ' col' below l').hom =
        Arrow.mk (legsComparison F Γ col below l).hom := by
  have hleg : ∀ b b', (col' b'.1, Γ'.upward b' below) = (col b.1, Γ.upward b below) →
      Arrow.mk (legComparison F Γ' col' below b').hom =
        Arrow.mk (legComparison F Γ col below b).hom ∧
      Γ'.legColour col' below b' = Γ.legColour col below b := fun b b' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨?_, ?_⟩
    · rw [legComparison_arrow, legComparison_arrow, h1, h2]
    · rw [legColour, legColour, h1, h2]
  have htensor : ∀ {X X' Y Y' : C} {A A' B B' : D} (f : F.obj X ⟶ A) (f' : F.obj X' ⟶ A')
      (g : F.obj Y ⟶ B) (g' : F.obj Y' ⟶ B'), X' = X → Y' = Y →
      Arrow.mk f' = Arrow.mk f → Arrow.mk g' = Arrow.mk g →
      Arrow.mk (CategoryStruct.comp (Functor.OplaxMonoidal.δ F X' Y') (f' ⊗ₘ g')) =
        Arrow.mk (CategoryStruct.comp (Functor.OplaxMonoidal.δ F X Y) (f ⊗ₘ g)) := by
    intro X X' Y Y' A A' B B' f f' g g' hX hY hf hg
    subst hX hY
    obtain rfl : A' = A := congrArg Comma.right hf
    obtain rfl : B' = B := congrArg Comma.right hg
    rw [Arrow.mk_injective _ _ hf, Arrow.mk_injective _ _ hg]
  intro l
  induction l with
  | nil =>
    intro l' h
    obtain rfl : l' = [] := List.map_eq_nil_iff.1 h
    rfl
  | cons b l ih =>
    intro l' h
    cases l' with
    | nil => simp at h
    | cons b' l' =>
      obtain ⟨h0, h1⟩ := List.cons_eq_cons.1 h
      cases l with
      | nil =>
        obtain rfl : l' = [] := List.map_eq_nil_iff.1 h1
        exact (hleg b b' h0).1
      | cons c l =>
        cases l' with
        | nil => simp at h1
        | cons c' l' =>
          refine htensor _ _ _ _ (hleg b b' h0).2 ?_ (hleg b b' h0).1 (ih _ h1)
          have e : ∀ (m : List (Fin Γ.ribbons × Bool)) (m' : List (Fin Γ'.ribbons × Bool)),
              m'.map (fun b => (col' b.1, Γ'.upward b below)) =
                m.map (fun b => (col b.1, Γ.upward b below)) →
              m'.map (Γ'.legColour col' below) = m.map (Γ.legColour col below) := fun m m' hm => by
            have := congrArg (List.map fun a : C × Bool => if a.2 then a.1 else (a.1ᘁ : C)) hm
            rw [List.map_map, List.map_map] at this
            exact this
          exact congrArg tensorList (e (c :: l) (c' :: l') h1)

/-- Drawings of one graph in a Hausdorff manifold are recoloured to one graph: the colours and
directions of the legs along each base of a coupon are seen in the manifold. -/
theorem graph_mapDrawing_eq [T2Space M] (P Q : InManifold.Drawing C o) (h : P.graph = Q.graph) :
    (mapDrawing F P).graph = (mapDrawing F Q).graph := by
  have key : ∀ (P Q : InManifold.Drawing C o), P.graph = Q.graph →
      (mapDrawing F P).graph.coupons ⊆ (mapDrawing F Q).graph.coupons := by
    rintro P Q h ⟨w, a⟩ ⟨_, ⟨c, rfl⟩, rfl, hs⟩
    have hm : (w, Arrow.mk (P.diagram.colouring.coupon c)) ∈ P.graph.coupons :=
      ⟨_, ⟨c, rfl⟩, rfl, hs⟩
    rw [h] at hm
    obtain ⟨_, ⟨c', rfl⟩, ha, hs'⟩ := hm
    refine ⟨_, ⟨c', rfl⟩, ?_, hs'⟩
    have hd : ∀ (R : InManifold.Drawing C o) (p : ℝ × ℝ × ℝ), p ∈ R.diagram.support →
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) J R.chart p ∧
          Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J R.chart p) := fun R p hp => by
      refine ⟨(R.contMDiffOn_chart.contMDiffAt
        (R.isOpen_nhd.mem_nhds (R.support_subset_nhd hp))).mdifferentiableAt (by simp), ?_⟩
      obtain ⟨A, hA, -⟩ := R.preservesAt_chart p (R.support_subset_nhd hp)
      intro x y e
      exact A.injective ((hA x).trans (e.trans (hA y).symm))
    have hlist := map_signedLeg_eq_of_image (S := P.diagram.shape) (S' := Q.diagram.shape)
      (hasLegs_shape _) (hasLegs_shape _) (hs.trans hs'.symm)
      (P.injOn_chart.mono P.support_subset_nhd) (Q.injOn_chart.mono Q.support_subset_nhd)
      (Q.continuousOn_chart.mono Q.support_subset_nhd)
      (fun q hq => (hd P _ (LatticeConjectures.Skein.plaque_mem_shapePoints (S := P.diagram.shape) c hq)).1)
      (fun q hq => hd Q _ (LatticeConjectures.Skein.plaque_mem_shapePoints (S := Q.diagram.shape) c' hq))
      (U := univ) (fun _ _ => Filter.Eventually.of_forall fun _ => trivial)
      (fun z hz _ => (congrArg InManifold.strands h).subset hz)
      (fun z hz _ => (congrArg InManifold.strands h).superset hz)
    have hcomp : ∀ top, Arrow.mk (legsComparison F Q.diagram.graph Q.diagram.colouring.ribbon
          (!top) (Q.diagram.graph.legs c' top)).hom =
        Arrow.mk (legsComparison F P.diagram.graph P.diagram.colouring.ribbon
          (!top) (P.diagram.graph.legs c top)).hom :=
      fun top => legsComparison_arrow F _ _ _ _ _ _ _ (hlist top)
    have e : ∀ {X X' Y Y' : C} {A A' B B' : D} (i : F.obj X ≅ A) (i' : F.obj X' ≅ A')
        (j : F.obj Y ≅ B) (j' : F.obj Y' ≅ B') (f : X ⟶ Y) (f' : X' ⟶ Y'),
        Arrow.mk i'.hom = Arrow.mk i.hom → Arrow.mk j'.hom = Arrow.mk j.hom →
        Arrow.mk f' = Arrow.mk f →
        Arrow.mk (CategoryStruct.comp i.inv (CategoryStruct.comp (F.map f) j.hom)) =
          Arrow.mk (CategoryStruct.comp i'.inv (CategoryStruct.comp (F.map f') j'.hom)) := by
      intro X X' Y Y' A A' B B' i i' j j' f f' hi hj hf
      obtain rfl : X' = X := congrArg Comma.left hf
      obtain rfl : Y' = Y := congrArg Comma.right hf
      obtain rfl : A' = A := congrArg Comma.right hi
      obtain rfl : B' = B := congrArg Comma.right hj
      rw [Iso.ext (Arrow.mk_injective _ _ hi), Iso.ext (Arrow.mk_injective _ _ hj),
        Arrow.mk_injective _ _ hf]
    exact e _ _ _ _ _ _ (hcomp false) (hcomp true) ha.symm
  refine InManifold.ext_figure (Prod.ext ?_ ((key P Q h).antisymm (key Q P h.symm)))
  show (mapDrawing F P).graph.strands = (mapDrawing F Q).graph.strands
  rw [strands_eq F P.graph _ (Or.inr ⟨P, rfl, rfl⟩), strands_eq F Q.graph _ (Or.inr ⟨Q, rfl, rfl⟩), h]

/-- In a Hausdorff manifold a graph has one recolouring, whichever drawing is recoloured. -/
theorem isRecolouring_unique [T2Space M] (T : InManifold C o) (T₁ T₂ : InManifold D o)
    (h₁ : IsRecolouring F T T₁) (h₂ : IsRecolouring F T T₂) : T₁ = T₂ := by
  by_cases hT : T.carrier = ∅
  · have hz : ∀ T', IsRecolouring F T T' → T'.support = ∅ := fun T' h =>
      T'.support_eq_carrier.trans ((carrier_eq F T T' h).trans hT)
    exact InManifold.eq_of_support_eq_empty (hz T₁ h₁) (hz T₂ h₂)
  · obtain ⟨P, hP, rfl⟩ := h₁.resolve_left fun h => hT h.1
    obtain ⟨Q, hQ, rfl⟩ := h₂.resolve_left fun h => hT h.1
    exact graph_mapDrawing_eq F P Q (hP.trans hQ.symm)

/-- In a Hausdorff manifold every graph, coupons included, has exactly one recolouring: it does
not depend on the drawing that is recoloured. -/
theorem existsUnique_isRecolouring [T2Space M] (T : InManifold C o) :
    ∃! T', IsRecolouring F T T' :=
  let ⟨T', h⟩ := exists_isRecolouring F T
  ⟨T', h, fun _ h' => isRecolouring_unique F _ _ _ h' h⟩

/-- In a Hausdorff manifold the only graph to which a coupon without legs coloured `f` goes is
the coupon coloured `ε ≫ F f ≫ η`. -/
theorem isRecolouring_floating_iff [T2Space M] (f : 𝟙_ C ⟶ 𝟙_ C) (P : InManifold.Drawing C o)
    (Q : InManifold.Drawing D o) (hP : P.diagram = Diagram.floating rfl rfl f)
    (hQ : Q.diagram = Diagram.floating rfl rfl
      (CategoryStruct.comp (Functor.LaxMonoidal.ε F)
        (CategoryStruct.comp (F.map f) (Functor.OplaxMonoidal.η F))))
    (hn : Q.nhd = P.nhd) (hc : Q.chart = P.chart) (T' : InManifold D o) :
    IsRecolouring F P.graph T' ↔ T' = Q.graph :=
  ⟨fun h => isRecolouring_unique F _ _ _ h (isRecolouring_floating F f P Q hP hQ hn hc),
    fun h => h ▸ isRecolouring_floating F f P Q hP hQ hn hc⟩

/-- **Coupons with legs.** In the barbell of the 3-sphere the lowest coupon has both ends of an
arc coloured `R` below it and the highest one both ends of an arc coloured `R'` above it.  Coloured
by the evaluation followed by `a` and by `b` followed by the coevaluation, they go to the coupons
with the evaluation and the coevaluation of the images, and the coupon `g` between them to `F g`. -/
theorem isRecolouring_barbell_iff {R Z Z' R' : C} (a : 𝟙_ C ⟶ Z) (g : Z ⟶ Z') (b : Z' ⟶ 𝟙_ C)
    (T' : InManifold D (Manifold.sphereOrientation 3)) :
    IsRecolouring F (sphereGraph (DGGPR.barbell (ε_ R Rᘁ ≫ a) g (b ≫ η_ R' R'ᘁ))) T' ↔
      T' = sphereGraph (DGGPR.barbell
        (ε_ (F.obj R) (F.obj R)ᘁ ≫ Functor.LaxMonoidal.ε F ≫ F.map a) (F.map g)
        (F.map b ≫ Functor.OplaxMonoidal.η F ≫ η_ (F.obj R') (F.obj R')ᘁ)) := by
  have h : IsRecolouring F (sphereGraph (DGGPR.barbell (ε_ R Rᘁ ≫ a) g (b ≫ η_ R' R'ᘁ))) _ :=
    Or.inr ⟨sphereDrawing _, rfl, congrArg sphereGraph
      (FurtherNotions.Recolour.mapDiagram_barbell F a g b)⟩
  exact ⟨fun h' => isRecolouring_unique F _ _ _ h' h, fun h' => h' ▸ h⟩

/-- In a Hausdorff manifold recolouring along `F ⋙ G` is recolouring along `F` and then along
`G`. -/
theorem isRecolouring_comp_iff [T2Space M] {B : Type u''} [Category.{v''} B] [MonoidalCategory B]
    [RightRigidCategory B] (G : D ⥤ B) [G.Monoidal] (T : InManifold C o) (T'' : InManifold B o) :
    IsRecolouring (F ⋙ G) T T'' ↔ ∃ T', IsRecolouring F T T' ∧ IsRecolouring G T' T'' := by
  refine ⟨FurtherNotions.Recolour.exists_isRecolouring_of_comp F G, ?_⟩
  rintro ⟨T', h, h'⟩
  obtain ⟨T₃, h₃⟩ := exists_isRecolouring (F ⋙ G) T
  obtain ⟨T₁, h₁, h₂⟩ := FurtherNotions.Recolour.exists_isRecolouring_of_comp F G h₃
  obtain rfl := isRecolouring_unique F _ _ _ h h₁
  obtain rfl := isRecolouring_unique G _ _ _ h' h₂
  exact h₃

end StandardForms.SkeinBaseChange.RecolourTests
