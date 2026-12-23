/-
Tests for the relative matching maps.
-/
import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace
import Canon.Published3.SimplicialObject.RelativeMatchingMap

/-!
# Tests for `Published3.relativeMatchingMap`

* For simplicial sets it is surjective in degree `n` exactly if `f` has the right lifting property
  against the inclusion of the boundary in the `n`-simplex; so it is not surjective for this
  inclusion itself.
* In degree zero it is `f_0`, and for a map to an object with terminal terms it is the matching map.
* It is the Leibniz weighted limit of `f` along the inclusion of the boundary.
-/

namespace Published3.RelativeMatchingMapSanity

open CategoryTheory Limits Opposite Simplicial

universe v u

section General

variable {E : Type u} [Category.{v} E] {n : ℕ} {X Y : SimplicialObject E}
  [HasWeightedLimit (∂Δ[n] : SSet.{0}) X] [HasWeightedLimit (∂Δ[n] : SSet.{0}) Y]

/-- Property: the first component is the matching map of `X`. -/
theorem relativeMatchingMap_fst (f : X ⟶ Y)
    [HasPullback (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n)] :
    relativeMatchingMap n f ≫ pullback.fst _ _ = X.matchingMap n :=
  pullback.lift_fst ..

/-- Property: the second component is `f_n`. -/
theorem relativeMatchingMap_snd (f : X ⟶ Y)
    [HasPullback (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n)] :
    relativeMatchingMap n f ≫ pullback.snd _ _ = f.app (op ⦋n⦌) :=
  pullback.lift_snd ..

end General

section Values

variable {E : Type u} [Category.{v} E] {n : ℕ} {X Y : SimplicialObject E}

/-- Property: in degree zero, where the boundary is empty, the relative matching map is `f_0` up to
isomorphism. -/
theorem isIso_relativeMatchingMap_zero_iff [HasWeightedLimit (∂Δ[0] : SSet.{0}) X]
    [HasWeightedLimit (∂Δ[0] : SSet.{0}) Y] (f : X ⟶ Y)
    [HasPullback (Functor.weightedLimObjMap (∂Δ[0] : SSet.{0}) f) (Y.matchingMap 0)] :
    IsIso (relativeMatchingMap 0 f) ↔ IsIso (f.app (op ⦋0⦌)) := by
  have h : ∀ j, IsEmpty ((∂Δ[0] : SSet.{0}).obj j) := fun j =>
    ⟨fun σ => SSet.boundary_zero.le j σ.2⟩
  have : IsIso (Functor.weightedLimObjMap (∂Δ[0] : SSet.{0}) f) :=
    ⟨(Functor.isLimitWeightedLimCone (∂Δ[0] : SSet.{0}) X).lift (fun j σ => (h j).elim σ)
      fun i _ σ => (h i).elim σ,
      Functor.weightedLimObjObj.hom_ext fun {j} σ => (h j).elim σ,
      Functor.weightedLimObjObj.hom_ext fun {j} σ => (h j).elim σ⟩
  rw [← relativeMatchingMap_snd f, isIso_comp_right_iff]

/-- Property: if the terms of `Y` are terminal, then the relative matching map is the matching map
of `X` up to isomorphism. -/
theorem isIso_relativeMatchingMap_iff_of_isTerminal [HasWeightedLimit (∂Δ[n] : SSet.{0}) X]
    [HasWeightedLimit (∂Δ[n] : SSet.{0}) Y] (hY : ∀ m, Nonempty (IsTerminal (Y.obj m))) (f : X ⟶ Y)
    [HasPullback (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n)] :
    IsIso (relativeMatchingMap n f) ↔ IsIso (X.matchingMap n) := by
  have h : ∀ {Z : E} (a b : Z ⟶ SimplicialObject.matchingObject n Y), a = b := fun a b =>
    Functor.weightedLimObjObj.hom_ext fun {j} _ => (hY j).some.hom_ext _ _
  have : IsIso (Y.matchingMap n) :=
    ⟨(hY (op ⦋n⦌)).some.from _, (hY (op ⦋n⦌)).some.hom_ext _ _, h _ _⟩
  rw [← relativeMatchingMap_fst f, isIso_comp_right_iff]

/-- Property: the limit weighted by the whole simplex is `X_n`. -/
noncomputable def isoWeightedLim [HasWeightedLimit (Δ[n] : SSet.{0}) X] :
    X.obj (op ⦋n⦌) ≅ Functor.weightedLimObjObj (Δ[n] : SSet.{0}) X where
  hom := (Functor.isLimitWeightedLimCone (Δ[n] : SSet.{0}) X).lift
    (fun _ σ => X.map (SSet.stdSimplex.objEquiv σ).op) fun _ _ _ _ => (X.map_comp _ _).symm
  inv := Functor.weightedLimObjObjπ (Δ[n] : SSet.{0}) X (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  hom_inv_id := ((Functor.isLimitWeightedLimCone (Δ[n] : SSet.{0}) X).fac _ _ _).trans (by simp)
  inv_hom_id := Functor.weightedLimObjObj.hom_ext fun {j} σ => by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg (_ ≫ ·)
      ((Functor.isLimitWeightedLimCone (Δ[n] : SSet.{0}) X).fac _ _ σ)).trans ?_
    refine (Functor.weightedLimObjObj_w (Δ[n] : SSet.{0}) X _ _).trans ?_
    exact congrArg _ ((SSet.stdSimplex.map_objEquiv_symm _ _).trans (by simp))

theorem isoWeightedLim_hom_π [HasWeightedLimit (Δ[n] : SSet.{0}) X] {m : SimplexCategoryᵒᵖ}
    (σ : (Δ[n] : SSet.{0}).obj m) :
    (isoWeightedLim (X := X) (n := n)).hom ≫ Functor.weightedLimObjObjπ (Δ[n] : SSet.{0}) X σ =
      X.map (SSet.stdSimplex.objEquiv σ).op :=
  (Functor.isLimitWeightedLimCone (Δ[n] : SSet.{0}) X).fac _ _ σ

/-- Property: the relative matching map is the Leibniz weighted limit of `f` along the inclusion of
the boundary in the `n`-simplex. -/
theorem nonempty_iso_leibniz [HasWeightedLimit (∂Δ[n] : SSet.{0}) X]
    [HasWeightedLimit (∂Δ[n] : SSet.{0}) Y] [HasWeightedLimit (Δ[n] : SSet.{0}) X]
    [HasWeightedLimit (Δ[n] : SSet.{0}) Y] [HasPullbacks E] (f : X ⟶ Y) :
    Nonempty (Arrow.mk (relativeMatchingMap n f) ≅
      Arrow.mk (Functor.leibnizWeightedLimMap ∂Δ[n].ι f)) := by
  have hm : ∀ (Z : SimplicialObject E) [HasWeightedLimit (∂Δ[n] : SSet.{0}) Z]
      [HasWeightedLimit (Δ[n] : SSet.{0}) Z],
      Z.matchingMap n = (isoWeightedLim (X := Z) (n := n)).hom ≫
        Functor.weightedLimFlipObjMap ∂Δ[n].ι Z := fun Z _ _ =>
    Functor.weightedLimObjObj.hom_ext fun {j} σ => by
      refine (matchingMap_π σ).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (Functor.weightedLimObjObjMap_π ∂Δ[n].ι Z σ)).symm
      exact (isoWeightedLim_hom_π _).symm
  let e := pullbackSymmetry (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n) ≪≫
    asIso (pullback.map _ _ (Functor.weightedLimFlipObjMap ∂Δ[n].ι Y)
      (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (isoWeightedLim (X := Y) (n := n)).hom (𝟙 _)
      (𝟙 _) ((Category.comp_id _).trans (hm Y)) (by simp))
  have e1 : e.hom ≫ pullback.fst _ _ =
      pullback.snd _ _ ≫ (isoWeightedLim (X := Y) (n := n)).hom := by
    simp only [e, Iso.trans_hom, asIso_hom, Category.assoc, pullback.map]
    rw [pullback.lift_fst, pullbackSymmetry_hom_comp_fst_assoc]
  have e2 : e.hom ≫ pullback.snd _ _ = pullback.fst _ _ := by
    simp only [e, Iso.trans_hom, asIso_hom, Category.assoc, pullback.map]
    rw [pullback.lift_snd, Category.comp_id, pullbackSymmetry_hom_comp_snd]
  have h1 : (isoWeightedLim (X := X) (n := n)).hom ≫ Functor.weightedLimObjMap (Δ[n] : SSet.{0}) f =
      f.app (op ⦋n⦌) ≫ (isoWeightedLim (X := Y) (n := n)).hom :=
    Functor.weightedLimObjObj.hom_ext fun {j} σ => by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine (congrArg (_ ≫ ·) (Functor.weightedLimObjMap_π (Δ[n] : SSet.{0}) f σ)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (isoWeightedLim_hom_π σ)).trans ?_
      exact (f.naturality _).trans (congrArg (_ ≫ ·) (isoWeightedLim_hom_π σ)).symm
  refine ⟨Arrow.isoMk (isoWeightedLim (X := X) (n := n)) e (pullback.hom_ext ?_ ?_)⟩
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (h1.trans ?_)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) e1).symm
    exact (congrArg (· ≫ _) (relativeMatchingMap_snd f)).symm.trans (Category.assoc _ _ _)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ((hm X).symm.trans ?_)
    exact ((congrArg (_ ≫ ·) e2).trans (pullback.lift_fst _ _ _)).symm

end Values

section Sets

variable {X Y : SSet.{0}} {n : ℕ}

/-- The map from the boundary of a simplex that an element of the matching object stands for. -/
noncomputable def boundaryMap (m : SimplicialObject.matchingObject n X) :
    (∂Δ[n] : SSet.{0}) ⟶ X where
  app j := ↾fun σ => Functor.weightedLimObjObjπ (∂Δ[n] : SSet.{0}) X σ m
  naturality i j θ := by
    ext σ
    exact (ConcreteCategory.congr_hom
      (Functor.weightedLimObjObj_w (∂Δ[n] : SSet.{0}) X σ θ) m).symm

/-- The elements of the matching object are the maps from the boundary of the simplex. -/
theorem bijective_boundaryMap : Function.Bijective (boundaryMap (X := X) (n := n)) := by
  constructor
  · intro m m' h
    have h1 : (↾fun _ : PUnit => m) = ↾fun _ : PUnit => m' :=
      Functor.weightedLimObjObj.hom_ext fun {j} σ => by
        ext
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h j) σ
    exact ConcreteCategory.congr_hom h1 PUnit.unit
  · intro u
    refine ⟨(Functor.isLimitWeightedLimCone (∂Δ[n] : SSet.{0}) X).lift (Z := PUnit)
      (fun j σ => ↾fun _ => u.app j σ) (fun i j σ θ => by
        ext
        exact (ConcreteCategory.congr_hom (u.naturality θ) σ).symm) PUnit.unit, ?_⟩
    ext j σ
    exact ConcreteCategory.congr_hom
      ((Functor.isLimitWeightedLimCone (∂Δ[n] : SSet.{0}) X).fac _ _ σ) PUnit.unit

/-- The matching map restricts a simplex to the boundary. -/
theorem boundaryMap_matchingMap (x : X _⦋n⦌) :
    boundaryMap (X.matchingMap n x) = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x := by
  ext j σ
  exact ConcreteCategory.congr_hom (matchingMap_π (X := X) σ) x

/-- The map of matching objects composes a map from the boundary with `f`. -/
theorem boundaryMap_map (f : X ⟶ Y) (m : SimplicialObject.matchingObject n X) :
    boundaryMap (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f m) = boundaryMap m ≫ f := by
  ext j σ
  exact ConcreteCategory.congr_hom (Functor.weightedLimObjMap_π (∂Δ[n] : SSet.{0}) f σ) m

/-- An element of the pullback is a value of the relative matching map exactly if it comes from a
simplex of `X` with the given boundary and the given image. -/
theorem relativeMatchingMap_eq_iff (f : X ⟶ Y) (x : X _⦋n⦌)
    (p : (pullback (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n) : Type)) :
    relativeMatchingMap n f x = p ↔
      ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x = boundaryMap
          (pullback.fst (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n) p) ∧
        f.app _ x =
          pullback.snd (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n) p := by
  have h1 := ConcreteCategory.congr_hom (relativeMatchingMap_fst f (n := n)) x
  have h2 := ConcreteCategory.congr_hom (relativeMatchingMap_snd f (n := n)) x
  rw [ConcreteCategory.comp_apply] at h1 h2
  rw [← boundaryMap_matchingMap, bijective_boundaryMap.1.eq_iff, ← h1, ← h2]
  refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => ?_⟩
  have h3 : (↾fun _ : PUnit => relativeMatchingMap n f x) = ↾fun _ : PUnit => p :=
    pullback.hom_ext (ConcreteCategory.hom_ext _ _ fun _ => h.1)
      (ConcreteCategory.hom_ext _ _ fun _ => h.2)
  exact ConcreteCategory.congr_hom h3 PUnit.unit

/-- Property: for simplicial sets the relative matching map in degree `n` is surjective exactly if
`f` has the right lifting property against the inclusion of the boundary in the `n`-simplex. -/
theorem surjective_relativeMatchingMap_iff (f : X ⟶ Y) :
    Function.Surjective (relativeMatchingMap n f) ↔ HasLiftingProperty ∂Δ[n].ι f := by
  constructor
  · intro h
    refine ⟨fun {u v} sq => ?_⟩
    obtain ⟨m, rfl⟩ := bijective_boundaryMap.2 u
    have hm : Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f m =
        Y.matchingMap n (SSet.yonedaEquiv v) := by
      apply bijective_boundaryMap.1
      rw [boundaryMap_map, boundaryMap_matchingMap, Equiv.symm_apply_apply, sq.w]
    obtain ⟨x, hx⟩ := h ((pullback.lift (↾fun _ : PUnit => m)
      (↾fun _ : PUnit => SSet.yonedaEquiv v) (ConcreteCategory.hom_ext _ _ fun _ => hm) :
        PUnit ⟶ pullback (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n))
          PUnit.unit)
    obtain ⟨h1, h2⟩ := (relativeMatchingMap_eq_iff f x _).1 hx
    rw [← ConcreteCategory.comp_apply, pullback.lift_fst] at h1
    rw [← ConcreteCategory.comp_apply, pullback.lift_snd] at h2
    refine ⟨⟨⟨SSet.yonedaEquiv.symm x, h1, SSet.yonedaEquiv.injective ?_⟩⟩⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact h2
  · intro h p
    have hp : boundaryMap (pullback.fst (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f)
        (Y.matchingMap n) p) ≫ f = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm
          (pullback.snd (Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) f) (Y.matchingMap n) p) := by
      rw [← boundaryMap_map, ← boundaryMap_matchingMap, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, pullback.condition]
    obtain ⟨⟨l⟩⟩ := h.sq_hasLift ⟨hp⟩
    refine ⟨SSet.yonedaEquiv l.l, (relativeMatchingMap_eq_iff f _ p).2 ⟨?_, ?_⟩⟩
    · rw [Equiv.symm_apply_apply, l.fac_left]
    · rw [← SSet.yonedaEquiv_comp, l.fac_right, Equiv.apply_symm_apply]

/-- Non-example: for the inclusion of the boundary in the `n`-simplex the relative matching map in
degree `n` misses the simplex itself. -/
theorem not_surjective_relativeMatchingMap_boundary (n : ℕ) :
    ¬ Function.Surjective (relativeMatchingMap n (SSet.boundary.{0} n).ι) := by
  rw [surjective_relativeMatchingMap_iff]
  intro h
  obtain ⟨⟨l⟩⟩ := h.sq_hasLift (f := 𝟙 _) (g := 𝟙 _) ⟨rfl⟩
  have h1 : (l.l.app (op ⦋n⦌) (SSet.stdSimplex.objMk .id)).1 = SSet.stdSimplex.objMk .id :=
    ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_right (op ⦋n⦌)) _
  exact SSet.stdSimplex.notMem_boundary n (h1 ▸ (l.l.app _ (SSet.stdSimplex.objMk .id)).2)

end Sets

end Published3.RelativeMatchingMapSanity
