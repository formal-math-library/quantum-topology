import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.CobordismSingularities.Evaluation.Sanity
import Canon.CobordismSingularities.LinkEvaluation.Sanity
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.StandardForms.AnySize.Singularities

/-!
# Tests for the lifted pairs and the evaluation at lifted cones

* In the lowest universe the lifted pairs are the small ones, and the isomorphism carries the
  lifted evaluation to the small one, for framed data and for one link; so the one is a weak
  equivalence exactly when the other is.  There are no more pairs than the values at the links
  allow: at most one over an isolated point, for the natural numbers as target, and at most two of
  one link in the target with two points.
* In every universe a theory, arrows out of the unit and paths from the values of the theory at the
  links to the targets of the arrows are the parts of exactly one pair, and not every theory goes
  with every arrow: in the target with two points the constant ones make a pair exactly when their
  values are equal.
* A theory given by a natural transformation `F` goes to the restriction of `F` and to the images of
  the lifted cones.  For the identity the arrow has a singular point, the restriction has the link
  as value, and the arrows tell the labels apart.
* With the end of the half-interval as link, forgetting the singular stratum is a theory whose arrow
  lies in the component of the half-interval.
* Without labels of the greatest codimension a pair is its theory.
* The evaluation of a link is that of its framed datum, read on the framed bordisms and at the one
  label.
-/

namespace StandardForms.AnySize.SingularitiesSanity

open CategoryTheory Simplicial Opposite HigherBord HigherCat CobordismLurie CobordismSingularities
open Limits (Pi.π Pi.lift Pi.lift_π)
open CobordismLurie.AnyUniverseSanity (up isIso_up compare isIso_compare)
open LoopMorphismsSanity (value not_looped_id not_outOfUnit_id value_eval_ofNatTrans)

universe w

variable {n k : ℕ} {i : Fin n}

/-! ### The lowest universe -/

section Lowest

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- In the lowest universe the value of a lifted theory at a lifted closed morphism is the value of
the small theory at the small one. -/
theorem compare_loopObjectsEval (i : Fin n)
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌)
    (hp : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn p) :
    compare A C ≫ loopObjectsEval i p hp C = liftedObjectsEval i p hp C :=
  loopObjectsEval_map (up A) i p hp _ C

/-- In the lowest universe the value of a lifted theory at a lifted arrow out of the unit is the
value of the small theory at the small one. -/
theorem compare_loopUnitArrowsEval (i : Fin n)
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌)
    (hp : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn p) :
    compare A C ≫ loopUnitArrowsEval i p hp C = liftedArrowsEval i p hp C := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans
    (congrArg (fun t => coherentNat.precomp t _) ?_)
  refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun Δ => ?_))
  exact ConcreteCategory.hom_ext _ _ fun s => rfl

/-- In the lowest universe restriction along a lifted map is restriction along the small one. -/
theorem precomp_comp_compare (ι : B ⟶ A) :
    (symmMonoidalFun.precomp (liftGammaMap.{0} ι) C).app (op (zeroIndex n)) ≫ compare B C =
      compare A C ≫ (symmMonoidalFun.precomp ι C).app (op (zeroIndex n)) := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
  exact congrArg (fun t => coherentNat.precomp t _)
    (NatTrans.ext (funext fun Y => NatTrans.ext (funext fun Δ =>
      ConcreteCategory.hom_ext _ _ fun s => rfl)))

/-- Two commuting squares with isomorphic first corners, with the same second corner and over the
same space, have isomorphic homotopy fibre products, compatibly with the maps into them. -/
theorem exists_iso_hoPullback {P P' Q Z W W' : SSet.{0}} (e : P ⟶ P') [IsIso e] {f : P ⟶ Z}
    {f' : P' ⟶ Z} {g : Q ⟶ Z} (h : f = e ≫ f') {a : W ⟶ P} {b : W ⟶ Q} (w : a ≫ f = b ≫ g)
    (d : W ⟶ W') {a' : W' ⟶ P'} {b' : W' ⟶ Q} (w' : a' ≫ f' = b' ≫ g) (ha : a ≫ e = d ≫ a')
    (hb : b = d ≫ b') :
    ∃ φ : hoPullback f g ≅ hoPullback f' g,
      φ.hom ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ e ∧
        φ.hom ≫ hoPullback.snd _ _ = hoPullback.snd _ _ ∧
          hoPullback.lift w ≫ φ.hom = d ≫ hoPullback.lift w' := by
  subst h hb
  refine ⟨{ hom := hoPullback.map e (𝟙 Q) (𝟙 Z) (by simp) (by simp)
            inv := hoPullback.map (inv e) (𝟙 Q) (𝟙 Z) (by simp) (by simp)
            hom_inv_id := hoPullback.hom_ext (by simp) (by simp) (by simp)
            inv_hom_id := hoPullback.hom_ext (by simp) (by simp) (by simp) },
    by simp, by simp, hoPullback.hom_ext (by simp [ha]) (by simp) ?_⟩
  simp [reassoc_of% ha]

/-- **The small notion back, for framed data.**  In the lowest universe the lifted pairs are the
small ones: the functor is read on the small bordisms and the arrows stay.  This isomorphism carries
the lifted evaluation to the small one. -/
theorem exists_iso_liftedPairs (X : SingularityDatum n (k + 1)) :
    ∃ φ : liftedPairs.{0} X C ≅ X.pairs C,
      φ.hom ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ compare X.below.bord C ∧
        φ.hom ≫ hoPullback.snd _ _ = hoPullback.snd _ _ ∧
          liftedEvalPairs X C ≫ φ.hom = compare X.bord C ≫ X.evalPairs C := by
  have := isIso_compare X.below.bord C
  refine exists_iso_hoPullback (compare X.below.bord C) (Limits.Pi.hom_ext _ _ fun x => ?_)
    (liftedEvalPairs_condition X C) (compare X.bord C) (X.evalPairs_condition C)
    (precomp_comp_compare C X.inclusion) (Limits.Pi.hom_ext _ _ fun x => ?_)
  · refine (Pi.lift_π _ x).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Pi.lift_π _ x)).trans ?_)))
    exact compare_loopObjectsEval C X.coneDirection (X.linkObject x) (X.isTrivialOn_linkObject x)
  · refine (Pi.lift_π _ x).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Pi.lift_π _ x)).trans ?_)))
    exact compare_loopUnitArrowsEval C X.coneDirection (X.cone x) (X.isTrivialOn_cone x)

/-- **The small notion back, for one link.**  In the lowest universe the lifted pairs of a link are
the small ones, and this isomorphism carries the lifted evaluation to the small one. -/
theorem exists_iso_liftedLinkPairs (Y : Link n i) :
    ∃ φ : liftedLinkPairs.{0} Y C ≅ Y.pairs C,
      φ.hom ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ compare (PBordFrGamma n n) C ∧
        φ.hom ≫ hoPullback.snd _ _ = hoPullback.snd _ _ ∧
          liftedEvalLinkPairs Y C ≫ φ.hom = compare Y.datum.bord C ≫ Y.evalPairs C := by
  have := isIso_compare (PBordFrGamma n n) C
  exact exists_iso_hoPullback (compare (PBordFrGamma n n) C)
    (compare_loopObjectsEval C i Y.object Y.isTrivialOn_object).symm
    (liftedEvalLinkPairs_condition Y C) (compare Y.datum.bord C) (Y.evalPairs_condition C)
    (precomp_comp_compare C Y.frInclusion)
    (compare_loopUnitArrowsEval C i (Y.datum.cone Y.singularLabel)
      (Y.datum.isTrivialOn_cone Y.singularLabel)).symm

/-- A map is a weak equivalence exactly when an isomorphic one is. -/
theorem isWeakEquivalence_iff_of_isIso {P P' W W' : SSet.{0}} {u : W ⟶ P} {v : W' ⟶ P'} (φ : P ≅ P')
    (d : W ⟶ W') [IsIso d] (h : u ≫ φ.hom = d ≫ v) : IsWeakEquivalence u ↔ IsWeakEquivalence v :=
  ⟨fun hu => (isWeakEquivalence_of_isIso d).of_comp_left
      (h ▸ hu.comp (isWeakEquivalence_of_isIso φ.hom)),
    fun hv => (isWeakEquivalence_of_isIso φ.hom).of_comp_right
      (h ▸ (isWeakEquivalence_of_isIso d).comp hv)⟩

/-- In the lowest universe the lifted evaluation of framed data is a weak equivalence exactly when
the small one is. -/
theorem isWeakEquivalence_liftedEvalPairs_iff (X : SingularityDatum n (k + 1)) :
    IsWeakEquivalence (liftedEvalPairs.{0} X C) ↔ IsWeakEquivalence (X.evalPairs C) :=
  let ⟨φ, _, _, h⟩ := exists_iso_liftedPairs C X
  have := isIso_compare X.bord C
  isWeakEquivalence_iff_of_isIso φ _ h

/-- In the lowest universe the lifted evaluation of a link is a weak equivalence exactly when the
small one is. -/
theorem isWeakEquivalence_liftedEvalLinkPairs_iff (Y : Link n i) :
    IsWeakEquivalence (liftedEvalLinkPairs.{0} Y C) ↔ IsWeakEquivalence (Y.evalPairs C) :=
  let ⟨φ, _, _, h⟩ := exists_iso_liftedLinkPairs C Y
  have := isIso_compare Y.datum.bord C
  isWeakEquivalence_iff_of_isIso φ _ h

/-- The vertices of isomorphic simplicial sets. -/
def vertices {P P' : SSet.{0}} (φ : P ≅ P') : P _⦋0⦌ ≃ P' _⦋0⦌ :=
  ((SSet.evaluation.obj (op ⦋0⦌)).mapIso φ).toEquiv

/-- **Not every theory goes with every arrow.**  Over an isolated point with no other strata there
is at most one pair into the natural numbers with their order, although `0 ≤ b` is an arrow out of
the unit for every `b`. -/
theorem subsingleton_pairs_noRegular :
    Subsingleton ((liftedPairs.{0} EvaluationSanity.noRegular
      (orderedGamma (Multiplicative ℕ))) _⦋0⦌) :=
  let ⟨φ, _⟩ := exists_iso_liftedPairs (orderedGamma (Multiplicative ℕ)) EvaluationSanity.noRegular
  have := EvaluationSanity.subsingleton_pairs_noRegular
  (vertices φ).subsingleton

/-- In the target with two points there are at most two pairs of one link, not four. -/
theorem linkPairs_boolTarget (Y : Link n i) (P Q R : (liftedLinkPairs.{0} Y (boolTarget n)) _⦋0⦌) :
    P = Q ∨ P = R ∨ Q = R :=
  let ⟨φ, _⟩ := exists_iso_liftedLinkPairs (boolTarget n) Y
  (LinkEvaluationSanity.pairs_boolTarget Y (vertices φ P) (vertices φ Q) (vertices φ R)).imp
    (fun h => (vertices φ).injective h)
    (Or.imp (fun h => (vertices φ).injective h) fun h => (vertices φ).injective h)

end Lowest

/-! ### One link, in every universe -/

section Link

variable (Y : Link n i) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- The theory of a pair of one link. -/
noncomputable abbrev theoryPart :
    liftedLinkPairs Y C ⟶ (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core :=
  hoPullback.fst _ _

/-- The arrow of a pair of one link. -/
noncomputable abbrev arrowPart : liftedLinkPairs Y C ⟶ loopUnitArrows i C :=
  hoPullback.snd _ _

/-- The cell under an arrow out of the unit. -/
noncomputable abbrev arrowCell (i : Fin n) :
    loopUnitArrows i C ⟶ (C.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1))) :=
  value _ (not_outOfUnit_id i) C

/-- The cell under an object of a looping. -/
noncomputable abbrev objectCell (i : Fin n) :
    loopObjects i C ⟶ (C.obj (1 : ℕ)).obj (op (morphismIndex n i.val)) :=
  value _ (not_looped_id i) C

/-- **The pairs are those of the source.**  A theory on the lifted framed bordisms, an arrow out of
the unit and a path from the value of the theory at the lifted link to the target of the arrow are
the parts of exactly one pair. -/
theorem existsUnique_linkPair {K : SSet.{w}}
    (a : K ⟶ (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core)
    (η : K ⟶ loopUnitArrows i C) (p : K ⟶ pathSpace (loopObjects i C))
    (h₀ : a ≫ liftedObjectsEval i Y.object Y.isTrivialOn_object C = p ≫ pathSpace.ev _ 0)
    (h₁ : η ≫ loopTarget i C = p ≫ pathSpace.ev _ 1) :
    ∃! φ : K ⟶ liftedLinkPairs Y C, φ ≫ theoryPart Y C = a ∧ φ ≫ arrowPart Y C = η ∧
      φ ≫ hoPullback.path _ _ = p :=
  existsUnique_hom_hoPullback _ _ a η p h₀ h₁

variable {C}

/-- The theory of the pair of a natural transformation `F` is `F` restricted to the lifted framed
bordisms. -/
theorem theoryPart_liftedEvalLinkPairs (F : liftGamma.{w} Y.datum.bord ⟶ C) :
    (theoryPart Y C).app _ ((liftedEvalLinkPairs Y C).app _ (symmMonoidalFun.ofNatTrans F)) =
      symmMonoidalFun.ofNatTrans (liftGammaMap.{w} Y.frInclusion ≫ F) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (hoPullback.lift_fst (liftedEvalLinkPairs_condition Y C)) (op ⦋0⦌))
      (symmMonoidalFun.ofNatTrans F)).trans ((coherentNat.precomp_ofNatTrans _ _).trans ?_)
  exact congrArg coherentNat.ofNatTrans (NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)))

/-- The arrow of the pair of a natural transformation is the image of the lifted cone. -/
theorem arrowPart_liftedEvalLinkPairs (F : liftGamma.{w} Y.datum.bord ⟶ C) :
    (arrowCell C i).app _ ((arrowPart Y C).app _
        ((liftedEvalLinkPairs Y C).app _ (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (morphismIndex n (i.val + 1)))).app _
        (ULift.up (Y.datum.cone Y.singularLabel)) := by
  have h : liftedEvalLinkPairs Y C ≫ arrowPart Y C =
      loopUnitArrowsEval (A := liftGamma.{w} Y.datum.bord) i
        (ULift.up (Y.datum.cone Y.singularLabel)) (fun _ φ hφ => congrArg ULift.up
          (Y.datum.isTrivialOn_cone Y.singularLabel φ hφ)) C :=
    hoPullback.lift_snd _
  refine (congrArg (fun t => (arrowCell C i).app _ t) (ConcreteCategory.congr_hom
    (NatTrans.congr_app h (op ⦋0⦌)) (symmMonoidalFun.ofNatTrans F))).trans ?_
  exact value_eval_ofNatTrans F _ (not_outOfUnit_id i) _ _

/-- **Example.**  For the identity of the lifted bordisms the arrow is the lifted cone, which is no
lifted framed bordism: it has a singular point, whatever the link is. -/
theorem identity_arrow_notMem :
    ¬ ∃ q, (((liftGammaMap.{w} Y.frInclusion).app (1 : ℕ)).app
        (op (morphismIndex n (i.val + 1)))).app (op ⦋0⦌) q =
      (arrowCell _ i).app _ ((arrowPart Y _).app _ ((liftedEvalLinkPairs Y _).app _
        (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} Y.datum.bord))))) := by
  rintro ⟨q, hq⟩
  rw [arrowPart_liftedEvalLinkPairs] at hq
  exact (LinkSanity.cone_notMem_frInclusion Y).2 ⟨ULift.down q, congrArg ULift.down hq⟩

/-- The restriction of the identity of the lifted bordisms has the lifted link, included, as its
value there. -/
theorem identity_object :
    (objectCell _ i).app _ ((liftedObjectsEval i Y.object Y.isTrivialOn_object _).app _
        ((theoryPart Y _).app _ ((liftedEvalLinkPairs Y _).app _
          (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} Y.datum.bord)))))) =
      ULift.up (((Y.frInclusion.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ Y.object) := by
  rw [theoryPart_liftedEvalLinkPairs]
  exact value_eval_ofNatTrans _ _ (not_looped_id i) _ _

/-- **Boundary conditions.**  If the link is the end of the half-interval, then forgetting the
singular stratum is a theory, with values in the lifted bordisms with free boundary, whose arrow
lies in the component of the lifted half-interval. -/
theorem exists_arrow_halfInterval (m : ℕ) :
    ∃ F : liftGamma.{w} (halfIntervalEnd m).datum.bord ⟶
        liftGamma.{w} (CobordismProgram.freeBoundaryBord m),
      SSet.π₀.mk ((arrowCell _ 0).app (op ⦋0⦌) ((arrowPart (halfIntervalEnd m) _).app _
          ((liftedEvalLinkPairs (halfIntervalEnd m) _).app _ (symmMonoidalFun.ofNatTrans F)))) =
        SSet.π₀.mk (ULift.up (halfIntervalCell m)) := by
  obtain ⟨f, hf⟩ := LinkEvaluationSanity.cone_halfIntervalEnd_component m
  refine ⟨liftGammaMap.{w} f, ?_⟩
  rw [arrowPart_liftedEvalLinkPairs]
  exact congrArg (SSet.π₀.lift (fun x => SSet.π₀.mk
      (X := (((liftGamma.{w} (CobordismProgram.freeBoundaryBord m)).obj (1 : ℕ)).obj
        (op (morphismIndex (m + 1) 1)))) (ULift.up x))
    fun _ _ e => SSet.π₀.sound (SSet.Edge.mk ⟨e.edge⟩ (congrArg ULift.up e.src_eq)
      (congrArg ULift.up e.tgt_eq))) hf

/-- The target with two points, in any universe. -/
abbrev twoPoints (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{w} n :=
  liftGamma.{w} (boolTarget n)

/-- The theory on lifted bordisms that sends everything to one of the two points. -/
noncomputable def constTheory (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (b : Bool) :
    (symmMonoidalFun (liftGamma.{w} A) (twoPoints n)).core _⦋0⦌ :=
  symmMonoidalFun.ofNatTrans (liftGammaMap.{w}
    { app := fun _ => { app := fun _ => SSet.const (Y := discrete.obj Bool) b } })

/-- The arrow out of the unit that is constant at one of the two points. -/
noncomputable def constArrow (i : Fin n) (b : Bool) : (loopUnitArrows i (twoPoints.{w} n)) _⦋0⦌ :=
  coherentNat.ofNatTrans
    ((UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).cellNat (A := twoPoints.{w} n)
      (ULift.up b) fun _ _ _ => rfl)

/-- The value of the theory constant at a point is the target of the arrow constant there. -/
theorem liftedObjectsEval_constTheory {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (i : Fin n)
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌)
    (hp : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn p) (b : Bool) :
    (liftedObjectsEval i p hp (twoPoints.{w} n)).app _ (constTheory A b) =
      (loopTarget i (twoPoints.{w} n)).app _ (constArrow i b) :=
  (coherentNat.precomp_ofNatTrans _ _).trans
    ((congrArg coherentNat.ofNatTrans (NatTrans.ext (funext fun _ => NatTrans.ext
      (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))).trans
        (coherentNat.precomp_ofNatTrans _ _).symm)

/-- **Not every theory goes with every arrow.**  In the target with two points the constant theory
at `b` and the constant arrow at `b'` make a pair exactly when `b = b'`. -/
theorem exists_pair_twoPoints_iff (b b' : Bool) :
    (∃ P : (liftedLinkPairs Y (twoPoints.{w} n)) _⦋0⦌,
      (theoryPart Y _).app _ P = constTheory (PBordFrGamma n n) b ∧
        (arrowPart Y _).app _ P = constArrow i b') ↔ b = b' := by
  refine (exists_vertex_hoPullback_iff _ _ _ _).trans ⟨fun ⟨e⟩ => ?_, fun h => ?_⟩
  · let e' := e.map (objectCell (twoPoints.{w} n) i)
    exact congrArg ULift.down (e'.src_eq.symm.trans e'.tgt_eq)
  · subst h
    exact ⟨liftedObjectsEval_constTheory i Y.object Y.isTrivialOn_object b ▸ SSet.Edge.id _⟩

end Link

/-! ### Framed data, in every universe -/

section Datum

variable (X : SingularityDatum n (k + 1)) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- The arrow of a pair of framed data at a label. -/
noncomputable abbrev arrowAt (x : X.Label (Fin.last (k + 1))) :
    liftedPairs X C ⟶ loopUnitArrows X.coneDirection C :=
  hoPullback.snd _ _ ≫ Pi.π _ x

/-- **The pairs are those of the source.**  A theory on the lifted bordisms of the shorter datum,
an arrow out of the unit for every label and, for every label, a path from the value of the theory
at the lifted link to the target of the arrow are the parts of exactly one pair. -/
theorem existsUnique_pair {K : SSet.{w}}
    (a : K ⟶ (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core)
    (η : X.Label (Fin.last (k + 1)) → (K ⟶ loopUnitArrows X.coneDirection C))
    (p : X.Label (Fin.last (k + 1)) → (K ⟶ pathSpace (loopObjects X.coneDirection C)))
    (h₀ : ∀ x, a ≫ liftedObjectsEval X.coneDirection (X.linkObject x)
      (X.isTrivialOn_linkObject x) C = p x ≫ pathSpace.ev _ 0)
    (h₁ : ∀ x, η x ≫ loopTarget X.coneDirection C = p x ≫ pathSpace.ev _ 1) :
    ∃! φ : K ⟶ liftedPairs X C, φ ≫ hoPullback.fst _ _ = a ∧ (∀ x, φ ≫ arrowAt X C x = η x) ∧
      ∀ x, (φ ≫ hoPullback.path _ _) ≫ (ihom (Δ[1] : SSet.{w})).map (Pi.π _ x) = p x := by
  refine ⟨hoPullback.mk a (Pi.lift η) (pathSpace.pi p) ?_ ?_,
    ⟨hoPullback.mk_fst _ _ _ _ _, fun x => ?_, fun x => ?_⟩, ?_⟩
  · refine Limits.Pi.hom_ext _ _ fun x => ?_
    simp [pathSpace.pi_ev, h₀]
  · refine Limits.Pi.hom_ext _ _ fun x => ?_
    simp [pathSpace.pi_ev, h₁]
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hoPullback.mk_snd _ _ _ _ _)).trans (Pi.lift_π _ x))
  · exact (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans (pathSpace.pi_map_π p x)
  · rintro ψ ⟨ha, hη, hp⟩
    refine hoPullback.hom_ext (ha.trans (hoPullback.mk_fst _ _ _ _ _).symm)
      (Limits.Pi.hom_ext _ _ fun x => ?_) (pathSpace.pi_hom_ext fun x => ?_)
    · exact (Category.assoc _ _ _).trans ((hη x).trans ((Pi.lift_π _ x).symm.trans
        (congrArg (· ≫ _) (hoPullback.mk_snd _ _ _ _ _)).symm))
    · exact (hp x).trans ((pathSpace.pi_map_π p x).symm.trans
        (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).symm)

variable {C}

/-- The theory of the pair of a natural transformation `F` is `F` restricted to the lifted bordisms
of the shorter datum. -/
theorem fst_liftedEvalPairs (F : liftGamma.{w} X.bord ⟶ C) :
    (hoPullback.fst _ _).app _ ((liftedEvalPairs X C).app _ (symmMonoidalFun.ofNatTrans F)) =
      symmMonoidalFun.ofNatTrans (liftGammaMap.{w} X.inclusion ≫ F) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (hoPullback.lift_fst (liftedEvalPairs_condition X C)) (op ⦋0⦌))
      (symmMonoidalFun.ofNatTrans F)).trans ((coherentNat.precomp_ofNatTrans _ _).trans ?_)
  exact congrArg coherentNat.ofNatTrans (NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)))

/-- The arrows of the pair of a natural transformation are the images of the lifted cones. -/
theorem arrowAt_liftedEvalPairs (F : liftGamma.{w} X.bord ⟶ C) (x : X.Label (Fin.last (k + 1))) :
    (arrowCell C X.coneDirection).app _
        ((arrowAt X C x).app _ ((liftedEvalPairs X C).app _ (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app _ (ULift.up (X.cone x)) := by
  have h : liftedEvalPairs X C ≫ arrowAt X C x =
      loopUnitArrowsEval (A := liftGamma.{w} X.bord) X.coneDirection (ULift.up (X.cone x))
        (fun _ φ hφ => congrArg ULift.up (X.isTrivialOn_cone x φ hφ)) C :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Pi.π _ x)
      (hoPullback.lift_snd (liftedEvalPairs_condition X C))).trans (Pi.lift_π _ x))
  refine (congrArg (fun t => (arrowCell C X.coneDirection).app _ t) (ConcreteCategory.congr_hom
    (NatTrans.congr_app h (op ⦋0⦌)) (symmMonoidalFun.ofNatTrans F))).trans ?_
  exact value_eval_ofNatTrans F _ (not_outOfUnit_id X.coneDirection) _ _

/-- For the identity of the lifted bordisms the arrows tell the labels apart. -/
theorem arrowAt_identity_injective :
    Function.Injective fun x => (arrowAt X _ x).app _
      ((liftedEvalPairs X _).app _ (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} X.bord)))) :=
  fun a b h => ConeSanity.cone_injective X (congrArg ULift.down
    ((arrowAt_liftedEvalPairs X (𝟙 (liftGamma.{w} X.bord)) a).symm.trans
      ((congrArg (fun t => (arrowCell _ X.coneDirection).app _ t) h).trans
        (arrowAt_liftedEvalPairs X (𝟙 (liftGamma.{w} X.bord)) b))))

/-- **Not every theory goes with every family of arrows.**  In the target with two points the
constant theory at `b` and the arrows constant at `b' x`, for each label `x`, make a pair exactly
when every `b' x` is `b`. -/
theorem exists_datumPair_twoPoints_iff (b : Bool) (b' : X.Label (Fin.last (k + 1)) → Bool) :
    (∃ P : (liftedPairs X (twoPoints.{w} n)) _⦋0⦌,
      (hoPullback.fst _ _).app _ P = constTheory X.below.bord b ∧
        ∀ x, (arrowAt X _ x).app _ P = constArrow X.coneDirection (b' x)) ↔ ∀ x, b' x = b := by
  constructor
  · rintro ⟨P, hP, hη⟩ x
    obtain ⟨e⟩ := (exists_vertex_hoPullback_iff _ _ _ _).1 ⟨P, rfl, rfl⟩
    let e' := (e.map (Pi.π _ x)).map (objectCell (twoPoints.{w} n) X.coneDirection)
    have hs := (ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π (fun x =>
      liftedObjectsEval X.coneDirection (X.linkObject x) (X.isTrivialOn_linkObject x)
        (twoPoints.{w} n)) x) (op ⦋0⦌)) _).trans (congrArg _ hP)
    have ht := (ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Pi.map_π
      (fun _ : X.Label (Fin.last (k + 1)) => loopTarget X.coneDirection (twoPoints.{w} n)) x)
        (op ⦋0⦌)) ((hoPullback.snd _ _).app _ P)).trans (congrArg
          (fun t => (loopTarget X.coneDirection (twoPoints.{w} n)).app _ t) (hη x))
    have h := (congrArg ((objectCell _ X.coneDirection).app _) hs).symm.trans
      ((e'.src_eq.symm.trans e'.tgt_eq).trans (congrArg ((objectCell _ X.coneDirection).app _) ht))
    exact (congrArg ULift.down h).symm
  · intro h
    have hv : SSet.yonedaEquiv.symm (constTheory.{w} X.below.bord b) ≫ Pi.lift (fun x =>
        liftedObjectsEval X.coneDirection (X.linkObject x) (X.isTrivialOn_linkObject x)
          (twoPoints.{w} n)) =
        Pi.lift (fun x => SSet.yonedaEquiv.symm (constArrow.{w} X.coneDirection (b' x))) ≫
          Limits.Pi.map fun _ : X.Label (Fin.last (k + 1)) =>
            loopTarget X.coneDirection (twoPoints.{w} n) := by
      refine Limits.Pi.hom_ext _ _ fun x => SSet.yonedaEquiv.injective ?_
      simp only [Category.assoc, Pi.lift_π, Limits.Pi.map_π, Limits.Pi.lift_π_assoc,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h]
      exact liftedObjectsEval_constTheory _ _ _ b
    refine ⟨SSet.yonedaEquiv (hoPullback.lift hv), ?_, fun x => ?_⟩
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst hv)).trans (Equiv.apply_symm_apply _ _))
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Pi.π _ x) (hoPullback.lift_snd hv)).trans
          (Pi.lift_π _ x)))).trans (Equiv.apply_symm_apply _ _))

/-- Without labels of the greatest codimension a pair is its theory. -/
theorem isIso_fst_of_isEmpty [IsEmpty (X.Label (Fin.last (k + 1)))] :
    IsIso (hoPullback.fst _ _ :
      liftedPairs X C ⟶ (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core) :=
  ⟨hoPullback.mk (𝟙 _) (Pi.lift isEmptyElim) (pathSpace.pi isEmptyElim)
      (Limits.Pi.hom_ext _ _ isEmptyElim) (Limits.Pi.hom_ext _ _ isEmptyElim),
    hoPullback.hom_ext (by simp) (Limits.Pi.hom_ext _ _ isEmptyElim)
      (pathSpace.pi_hom_ext isEmptyElim),
    hoPullback.mk_fst _ _ _ _ _⟩

/-- **One link is a framed datum.**  In every universe, reading the theory of a pair on the lifted
framed bordisms and taking the arrow and the path at the one label maps the pairs of the datum of a
link to the pairs of the link, and carries the one evaluation to the other. -/
theorem exists_comparison_datum_pairs (Y : Link n i) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    ∃ φ : liftedPairs Y.datum C ⟶ liftedLinkPairs Y C,
      φ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫
          (symmMonoidalFun.precomp (liftGammaMap.{w}
            (Y.datum.below.baseInclusion (Link.regularLabel i.val))) C).app (op (zeroIndex n)) ∧
        φ ≫ hoPullback.snd _ _ = arrowAt Y.datum C Y.singularLabel ∧
          liftedEvalPairs Y.datum C ≫ φ = liftedEvalLinkPairs Y C := by
  have hq : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (A := Y.datum.below.bord)
      ((((Y.datum.below.baseInclusion (Link.regularLabel i.val)).app (1 : ℕ)).app
        (op (morphismIndex n i.val))).app _ Y.object) := by
    rw [← Y.linkObject_eq]
    exact Y.datum.isTrivialOn_linkObject Y.singularLabel
  have e := precomp_comp_liftedObjectsEval.{w}
    (Y.datum.below.baseInclusion (Link.regularLabel i.val)) i Y.object Y.isTrivialOn_object hq C
  refine ⟨hoPullback.map _ (Pi.π _ Y.singularLabel) (Pi.π _ Y.singularLabel) ?_
    (Limits.Pi.map_π _ _), hoPullback.map_fst _ _ _ _ _, hoPullback.map_snd _ _ _ _ _, ?_⟩
  · refine (Pi.lift_π _ _).trans (Eq.trans ?_ e.symm)
    congr 1
    exact Y.linkObject_eq
  · refine (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _ ?_ ?_)
    · exact (coherentNat.precomp_comp _ _ _).symm.trans (congrArg (fun t => coherentNat.precomp t _)
        (NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
          ConcreteCategory.hom_ext _ _ fun _ => rfl))))
    · exact Pi.lift_π _ _

end Datum

end StandardForms.AnySize.SingularitiesSanity
