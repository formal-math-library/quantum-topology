import Canon.HigherCat.CoherentNat.Witnesses.Invariance
import Canon.HigherCat.HomotopyRightKan
import Canon.Lemmas.HigherCat.CoherentDiscrete
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Published2.HomotopyLimit

/-!
# Tests for homotopy limits of simplicial sets

* The source's definition: a homotopy limit is a homotopy right Kan extension along the functor to
  the category with one object (`isHomotopyRightKanExtension_star_iff`).
* The replacement by Kan complexes is immaterial (`isHomotopyLimit_iff`,
  `isHomotopyLimit_postcompose_iff`).
* Homotopy limits of sets are limits (`isHomotopyLimit_discrete_iff`).
* Over a category with an initial object the homotopy limit is the value there
  (`isHomotopyLimit_iff_of_isInitial`).
* One point is no homotopy limit of a set with two elements (`not_isHomotopyLimit_point`).
-/

namespace Published2.HomotopyLimit.Sanity

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HigherCat Simplicial Opposite

universe u

variable {J C : Type} [SmallCategory J] [SmallCategory C]

/-- For a diagram of Kan complexes the replacement may be omitted. -/
theorem isHomotopyLimit_iff {F : J ⥤ SSet.{u}} (hF : ∀ j, SSet.KanComplex (F.obj j)) (c : Cone F) :
    IsHomotopyLimit c ↔ IsWeakEquivalence
      (constToCoherentNat c.pt ≫ coherentNat.postcomp (𝟙_ (J ⥤ SSet.{u})) c.π) := by
  refine ⟨fun ⟨F', w, hF', hw, h⟩ => ?_, fun h => ⟨F, 𝟙 F, hF, fun j => ?_, ?_⟩⟩
  · refine (coherentNat.isWeakEquivalence_postcomp_of_levelwise _ hw hF hF').of_comp_right ?_
    simpa only [coherentNat.postcomp_comp, Category.assoc] using h
  · exact isWeakEquivalence_id _
  · simpa only [Category.comp_id] using h

/-- Homotopy limits pass along weak equivalences of diagrams of Kan complexes. -/
theorem isHomotopyLimit_postcompose_iff {F G : J ⥤ SSet.{u}} (hF : ∀ j, SSet.KanComplex (F.obj j))
    (hG : ∀ j, SSet.KanComplex (G.obj j)) (c : Cone F) (v : F ⟶ G)
    (hv : ∀ j, IsWeakEquivalence (v.app j)) :
    IsHomotopyLimit ((Cone.postcompose v).obj c) ↔ IsHomotopyLimit c := by
  have h := coherentNat.isWeakEquivalence_postcomp_of_levelwise (𝟙_ (J ⥤ SSet.{u})) hv hF hG
  rw [isHomotopyLimit_iff hG, isHomotopyLimit_iff hF]
  change IsWeakEquivalence (constToCoherentNat c.pt ≫ coherentNat.postcomp _ (c.π ≫ v)) ↔ _
  rw [coherentNat.postcomp_comp, ← Category.assoc]
  exact ⟨h.of_comp_right, fun h' => h'.comp h⟩

/-- The point of a homotopy limit may be replaced by a weakly equivalent one. -/
theorem isHomotopyLimit_extend_iff {F : J ⥤ SSet.{u}} (c : Cone F) {W : SSet.{u}} {f : W ⟶ c.pt}
    (hf : IsWeakEquivalence f) : IsHomotopyLimit (c.extend f) ↔ IsHomotopyLimit c := by
  refine exists_congr fun F' => exists_congr fun w => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  have h : constToCoherentNat (c.extend f).pt ≫
      coherentNat.postcomp (𝟙_ (J ⥤ SSet.{u})) ((c.extend f).π ≫ w) =
        f ≫ constToCoherentNat c.pt ≫ coherentNat.postcomp (𝟙_ (J ⥤ SSet.{u})) (c.π ≫ w) := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
    funext n σ
    change (snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm y) ≫
        (f ≫ c.π.app σ.right) ≫ w.app σ.right =
      (snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (f.app Δ y)) ≫ c.π.app σ.right ≫ w.app σ.right
    rw [← SSet.yonedaEquiv_symm_comp]
    simp only [Category.assoc]
  rw [h]
  exact ⟨fun h => hf.of_comp_left h, fun h => hf.comp h⟩

/-- The coherent family of a point of a cone has the images of the point as its values. -/
theorem evalAt_constToCoherentNat {F : J ⥤ SSet.{u}} (c : Cone F) (Δ : SimplexCategoryᵒᵖ)
    (y : c.pt.obj Δ) (j : J) (p : PUnit) :
    ((constToCoherentNat c.pt ≫ coherentNat.postcomp (𝟙_ (J ⥤ SSet.{u})) c.π).app Δ y).1.evalAt
      j p = SSet.yonedaEquiv.symm y ≫ c.π.app j := by
  change lift (SSet.const _) (lift (SSet.const _) (𝟙 _)) ≫
    (snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm y) ≫ c.π.app j = _
  simp

/-- **Initial objects.** Over a category with an initial object `i` a cone is a homotopy limit
exactly if its map to the value at `i` is a weak equivalence. -/
theorem isHomotopyLimit_iff_of_isInitial {F : J ⥤ SSet.{u}} {i : J} (hi : IsInitial i)
    (hF : ∀ j, SSet.KanComplex (F.obj j)) (c : Cone F) :
    IsHomotopyLimit c ↔ IsWeakEquivalence (c.π.app i) := by
  let e : UniversalElement ((Functor.const J).obj PUnit.{u + 1}) i :=
    { elt := PUnit.unit
      arrow := fun _ => hi.to _
      map_arrow := fun _ => rfl
      arrow_map := fun _ => hi.hom_ext _ _ }
  have h1 := e.isWeakEquivalence_evalAt F
  have h2 : (constToCoherentNat c.pt ≫ coherentNat.postcomp (𝟙_ (J ⥤ SSet.{u})) c.π) ≫
      coherentNat.evalAt (F := (Functor.const J).obj PUnit.{u + 1} ⋙ discrete) i e.elt =
        c.π.app i := by
    ext Δ y
    refine (congrArg SSet.yonedaEquiv (evalAt_constToCoherentNat c Δ y i PUnit.unit)).trans ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [isHomotopyLimit_iff hF, ← h2]
  exact ⟨fun h => h.comp h1, fun h => h1.of_comp_right h⟩

/-! ### Sets -/

/-- The cone of the compatible families of elements of a diagram of sets. -/
def sectionsCone (P : J ⥤ Type u) : Cone P where
  pt := P.sections
  π := { app := fun j => ↾fun s => s.1 j
         naturality := fun _ _ f => by
          ext s
          exact (s.2 f).symm }

/-- The map from the point of a cone of sets to the coherent families. -/
abbrev toFamilies {P : J ⥤ Type u} (c : Cone P) :
    discrete.obj c.pt ⟶ coherentNat (𝟙_ (J ⥤ SSet.{u})) (P ⋙ discrete) :=
  constToCoherentNat (discrete.obj c.pt) ≫
    coherentNat.postcomp (𝟙_ (J ⥤ SSet.{u})) (discrete.mapCone c).π

theorem evalAt_toFamilies {P : J ⥤ Type u} (c : Cone P) (Δ : SimplexCategoryᵒᵖ)
    (y : (discrete.obj c.pt).obj Δ) (j : J) (p : PUnit) :
    ((toFamilies c).app Δ y).1.evalAt j p =
      SSet.yonedaEquiv.symm y ≫ discrete.map (c.π.app j) :=
  evalAt_constToCoherentNat (discrete.mapCone c) Δ y j p

/-- A map from a simplex to a discrete simplicial set takes one value. -/
theorem discrete_app_eq {S : Type u} {n : SimplexCategory}
    (f : SSet.stdSimplex.obj n ⟶ discrete.obj S)
    (x x' : (SSet.stdSimplex.obj n : SSet.{u}) _⦋0⦌) : f.app (op ⦋0⦌) x = f.app (op ⦋0⦌) x' := by
  have h : ∀ x : (SSet.stdSimplex.obj n : SSet.{u}) _⦋0⦌,
      f.app (op ⦋0⦌) x = f.app (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 n)) := fun x =>
    (congrArg (f.app (op ⦋0⦌)) (SSet.stdSimplex.objEquiv.injective
      (Category.comp_id (SSet.stdSimplex.objEquiv x)).symm)).trans
        (discrete_app_map f (SSet.stdSimplex.objEquiv x).op (SSet.stdSimplex.objEquiv.symm (𝟙 n)))
  rw [h x, h x']

theorem bijective_toFamilies (P : J ⥤ Type u) (Δ : SimplexCategoryᵒᵖ) :
    Function.Bijective ((toFamilies (sectionsCone P)).app Δ) := by
  let v : (SSet.stdSimplex.obj Δ.unop : SSet.{u}) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  constructor
  · intro y y' h
    refine Subtype.ext (funext fun j => ?_)
    have h1 := congrArg (fun φ => (φ.1.evalAt j PUnit.unit).app (op ⦋0⦌) v) h
    simp only [evalAt_toFamilies] at h1
    exact h1
  · rintro ⟨φ, hφ⟩
    let g : ∀ j, SSet.stdSimplex.obj Δ.unop ⟶ discrete.obj (P.obj j) := fun j =>
      φ.evalAt j PUnit.unit
    have hg : ∀ {i j : J} (f : i ⟶ j), g j = g i ≫ discrete.map (P.map f) := fun f =>
      hφ.evalAt_map f (hasConstantPaths_discrete _) PUnit.unit
    let s : P.sections := ⟨fun j => (g j).app (op ⦋0⦌) v, fun f =>
      (congrArg (fun t => t.app (op ⦋0⦌) v) (hg f)).symm⟩
    refine ⟨s, Subtype.ext (CoherentFamily.ext_of_evalAt (P := (Functor.const J).obj PUnit)
      ((toFamilies (sectionsCone P)).app Δ s).2 hφ fun j _ => ?_)⟩
    refine (evalAt_toFamilies (sectionsCone P) Δ s j PUnit.unit).trans ?_
    exact discrete_hom_ext (ψ := g j) fun x => discrete_app_eq (g j) v x

/-- The compatible family of an element of the point of a cone. -/
def toSections {P : J ⥤ Type u} (c : Cone P) (y : c.pt) : P.sections :=
  ⟨fun j => c.π.app j y, fun f => congrArg (fun t => t y) (c.w f)⟩

/-- **Sets.** A cone over a diagram of sets, seen as discrete simplicial sets, is a homotopy limit
exactly if it is a limit. -/
theorem isHomotopyLimit_discrete_iff {P : J ⥤ Type u} (c : Cone P) :
    IsHomotopyLimit (discrete.mapCone c) ↔ Nonempty (IsLimit c) := by
  have hiso : IsIso (toFamilies (sectionsCone P)) := by
    have : ∀ Δ, IsIso ((toFamilies (sectionsCone P)).app Δ) := fun Δ =>
      (isIso_iff_bijective _).2 (bijective_toFamilies P Δ)
    exact NatIso.isIso_of_isIso_app _
  have h : toFamilies c = discrete.map (↾(toSections c)) ≫ toFamilies (sectionsCone P) := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
    refine CoherentFamily.ext_of_evalAt (P := (Functor.const J).obj PUnit)
      ((toFamilies c).app Δ y).2 (((toFamilies (sectionsCone P)).app Δ (toSections c y))).2
        fun j _ => ?_
    exact (evalAt_toFamilies c Δ y j PUnit.unit).trans
      (evalAt_toFamilies (sectionsCone P) Δ (toSections c y) j PUnit.unit).symm
  have hw := isWeakEquivalence_of_isIso (toFamilies (sectionsCone P))
  rw [isHomotopyLimit_iff fun j => discrete_kanComplex (P.obj j)]
  change IsWeakEquivalence (toFamilies c) ↔ _
  rw [h, Types.isLimit_iff]
  refine Iff.trans ⟨fun h => hw.of_comp_right h, fun h => h.comp hw⟩
    ((isWeakEquivalence_discrete_map_iff (toSections c)).trans ?_)
  rw [Function.bijective_iff_existsUnique]
  refine ⟨fun h s hs => ?_, fun h s => ?_⟩
  · obtain ⟨x, hx, hu⟩ := h ⟨s, hs⟩
    exact ⟨x, fun j => congrFun (congrArg Subtype.val hx) j,
      fun y hy => hu y (Subtype.ext (funext hy))⟩
  · obtain ⟨x, hx, hu⟩ := h s.1 s.2
    exact ⟨x, Subtype.ext (funext hx),
      fun y hy => hu y fun j => congrFun (congrArg Subtype.val hy) j⟩

/-- **Non-example.** One point is no homotopy limit of a set with two elements, as a diagram over
the category with one object. -/
theorem not_isHomotopyLimit_point :
    ¬ IsHomotopyLimit (discrete.mapCone
      ({ pt := PUnit
         π := { app := fun _ => ↾fun _ => true } } :
          Cone ((Functor.const (Discrete PUnit.{1})).obj Bool))) := by
  rw [isHomotopyLimit_discrete_iff, Types.isLimit_iff]
  intro h
  obtain ⟨x, hx, -⟩ := h (fun _ => false) fun _ => rfl
  exact Bool.noConfusion (show true = false from hx ⟨PUnit.unit⟩)

/-! ### Homotopy right Kan extensions -/

/-- The universal element of the presheaf that an object of the category with one object
represents. -/
def pointElement (d : Discrete PUnit.{1}) : UniversalElement (yoneda.obj d) (op d) where
  elt := 𝟙 d
  arrow p := p.op
  map_arrow p := Category.comp_id p
  arrow_map f := by
    change (f.unop ≫ 𝟙 d).op = f
    rw [Category.comp_id, Quiver.Hom.op_unop]

/-- The presheaf represented by the object is the point. -/
def pointIso (d : Discrete PUnit.{1}) :
    𝟙_ (Cᵒᵖ ⥤ SSet.{0}) ⟶ (Functor.star C).op ⋙ yoneda.obj d ⋙ SimplicialObject.const Type where
  app x := discrete.map (↾fun _ => Discrete.eqToHom (Subsingleton.elim _ _))
  naturality := fun _ y _ => by
    ext
    exact Subsingleton.elim (α := (Functor.star C).obj y.unop ⟶ d) _ _

/-- **The source's definition.** A cone is a homotopy limit exactly if it is a homotopy right Kan
extension along the functor to the category with one object. -/
theorem isHomotopyRightKanExtension_star_iff {F : Cᵒᵖ ⥤ SSet.{0}} (c : Cone F) :
    IsHomotopyRightKanExtension (Functor.star C) (G := (Functor.const _).obj c.pt) (F := F) c.π ↔
      IsHomotopyLimit c := by
  refine exists_congr fun F' => exists_congr fun w => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  let d : Discrete PUnit.{1} := ⟨PUnit.unit⟩
  refine Iff.trans (b := IsWeakEquivalence (coherentNat.reindex (Functor.star C).op
      (yoneda.obj d ⋙ SimplicialObject.const Type) ((Functor.const _).obj c.pt) ≫
        coherentNat.postcomp _ (c.π ≫ w))) ⟨fun h => h d, fun h _ => h⟩ ?_
  have h1 : IsWeakEquivalence
      ((pointElement d).coherentNatSection ((Functor.const _).obj c.pt)) := by
    refine ((pointElement d).isWeakEquivalence_evalAt ((Functor.const _).obj c.pt)).of_comp_right ?_
    rw [UniversalElement.coherentNatSection_evalAt]
    exact isWeakEquivalence_id _
  have hiso : IsIso (pointIso (C := C) d) := by
    have : ∀ x, IsIso ((pointIso (C := C) d).app x) := fun x =>
      have : IsIso (↾fun _ : PUnit => (Discrete.eqToHom (Subsingleton.elim _ _) :
          (Functor.star C).obj x.unop ⟶ d)) :=
        (isIso_iff_bijective _).2 ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩
      inferInstanceAs (IsIso (discrete.map _))
    exact NatIso.isIso_of_isIso_app _
  have h2 : IsWeakEquivalence (coherentNat.precomp (pointIso (C := C) d) F') := by
    have : IsIso (coherentNat.precomp (pointIso (C := C) d) F') :=
      ⟨coherentNat.precomp (inv (pointIso (C := C) d)) F', by
        rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id], by
        rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩
    exact isWeakEquivalence_of_isIso _
  have h3 : constToCoherentNat c.pt ≫ coherentNat.postcomp (𝟙_ (Cᵒᵖ ⥤ SSet.{0})) (c.π ≫ w) =
      (pointElement d).coherentNatSection ((Functor.const _).obj c.pt) ≫
        (coherentNat.reindex (Functor.star C).op
          (yoneda.obj d ⋙ SimplicialObject.const Type) ((Functor.const _).obj c.pt) ≫
            coherentNat.postcomp _ (c.π ≫ w)) ≫ coherentNat.precomp (pointIso (C := C) d) F' := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
    funext n σ
    ext m ⟨p, a⟩
    rfl
  rw [h3]
  exact ⟨fun h => h1.comp (h.comp h2), fun h => h2.of_comp_right (h1.of_comp_left h)⟩

end Published2.HomotopyLimit.Sanity
