import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.CobordismProgram.FreeBoundary.Sanity
import Canon.StandardForms.AnySize.FreeBoundary

/-!
# Tests for evaluation at the lifted half-interval

* Evaluation lies over evaluation at the lifted half-interval, and its unit component is the value
  of the theory at the lifted empty tuple.
* The identity theory has the lifted half-interval as its value: an arrow from the empty object to
  a point, with one free end, where the last frame vector points inward, and with the frame of the
  half-interval. This tells it apart from every theory that factors through the point, whose value
  is the empty bordism.
* In the lowest universe the isomorphism of the small bordisms with the lifted ones carries
  evaluation of lifted theories to evaluation of small ones, identifications included; in every
  universe a small theory, lifted, takes as value the lift of its value.
* In every universe the one-point target is symmetric monoidal complete with duals, and evaluation
  is a weak equivalence for it.
-/

namespace StandardForms.AnySize.FreeBoundarySanity

open CategoryTheory Opposite Simplicial MonoidalCategory Bundle
open HigherCat HigherBord CobordismLurie CobordismLurie.AnyUniverseSanity CobordismProgram

universe w

variable {n : ℕ}

/-- Evaluation lies over evaluation at the lifted half-interval. -/
theorem liftedEvalHalfInterval_fst (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) :
    liftedEvalHalfInterval n C ≫ hoPullback.fst _ _ =
      symmMonoidalFun.evalAt (A := liftGamma.{w} (freeBoundaryBord n)) C (op (arrowIndex n))
        (ULift.up (halfInterval n)) :=
  unitSourceEval_fst C _ _ _

/-- A theory given by a natural transformation has as value the image of the lifted
half-interval. -/
theorem liftedEvalHalfInterval_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
    (F : liftGamma.{w} (freeBoundaryBord n) ⟶ C) :
    (hoPullback.fst _ _).app (op ⦋0⦌)
        ((liftedEvalHalfInterval n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)) =
      ((F.app (1 : ℕ)).app (op (arrowIndex n))).app (op ⦋0⦌) (ULift.up (halfInterval n)) :=
  UnitSourceArrowsSanity.unitSourceEval_ofNatTrans C F _ _ _

/-- The unit that such a theory supplies for the identification is its image of the lifted empty
tuple. -/
theorem liftedEvalHalfInterval_unit_ofNatTrans
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
    (F : liftGamma.{w} (freeBoundaryBord n) ⟶ C) :
    (hoPullback.fst (unitMap C) (𝟙 _)).app (op ⦋0⦌) ((hoPullback.snd _ _).app (op ⦋0⦌)
        ((liftedEvalHalfInterval n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F))) =
      NUpleSimplicialSpace.objMap (F.app (0 : ℕ)) (ULift.up (halfIntervalEmptyEnd n)) :=
  UnitSourceArrowsSanity.unitSourceEval_unit_ofNatTrans C F _ _ _

/-- The identity theory has the lifted half-interval as its value. -/
theorem liftedEvalHalfInterval_id :
    (hoPullback.fst _ _).app (op ⦋0⦌)
        ((liftedEvalHalfInterval n (liftGamma.{w} (freeBoundaryBord n))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (freeBoundaryBord n))))) =
      ULift.up (halfInterval n) :=
  liftedEvalHalfInterval_ofNatTrans (𝟙 _)

/-- For the identity theory the unit is the lift of the empty tuple. -/
theorem liftedEvalHalfInterval_unit_id :
    (hoPullback.fst (unitMap (liftGamma.{w} (freeBoundaryBord n))) (𝟙 _)).app (op ⦋0⦌)
        ((hoPullback.snd _ _).app (op ⦋0⦌)
          ((liftedEvalHalfInterval n (liftGamma.{w} (freeBoundaryBord n))).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (freeBoundaryBord n)))))) =
      ULift.up (halfIntervalEmptyEnd n) :=
  liftedEvalHalfInterval_unit_ofNatTrans (𝟙 _)

/-- The value of the identity theory is an arrow out of the empty object: it has no point over the
first interval. -/
theorem identity_source :
    ∃ v : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌,
      (hoPullback.fst _ _).app (op ⦋0⦌)
          ((liftedEvalHalfInterval n (liftGamma.{w} (freeBoundaryBord n))).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (𝟙 _))) = ULift.up v ∧
        ∀ z ∈ v.1.1.2 0, ¬ z.1.1.2.1 0 < 1 / 4 := by
  refine ⟨halfInterval n, liftedEvalHalfInterval_id, fun z hz => ?_⟩
  obtain ⟨y, u, -, -, h, rfl⟩ := (CobordismProgram.FreeBoundarySanity.mem_iff z).1 hz
  show ¬ y.2.1 0 < 1 / 4
  linarith

/-- The value of the identity theory ends in a point: it has a point over the last interval. -/
theorem identity_target :
    ∃ v : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌,
      (hoPullback.fst _ _).app (op ⦋0⦌)
          ((liftedEvalHalfInterval n (liftGamma.{w} (freeBoundaryBord n))).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (𝟙 _))) = ULift.up v ∧
        ∃ z ∈ v.1.1.2 0, 3 / 4 < z.1.1.2.1 0 := by
  refine ⟨halfInterval n, liftedEvalHalfInterval_id, ?_⟩
  let y : Total 1 (n + 1) 0 := (fun _ => 7 / 8 - 1 / 2, fun _ => 7 / 8, ExtSimplex.vertex 0)
  refine ⟨_, (CobordismProgram.FreeBoundarySanity.mem_iff _).2
    ⟨y, 0, fun i => ⟨?_, ?_⟩, ?_, ?_, rfl⟩, ?_⟩ <;> simp [y, Total.toInf] <;> norm_num

/-- The value of the identity theory has a free end, where the vector that goes to the last basis
vector points inward. -/
theorem identity_freeEnd :
    ∃ v : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌,
      (hoPullback.fst _ _).app (op ⦋0⦌)
          ((liftedEvalHalfInterval n (liftGamma.{w} (freeBoundaryBord n))).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (𝟙 _))) = ULift.up v ∧
        ∃ z ∈ StableBdryTuple.colouredBoundary v.1 0,
          z.1.2.1 0 = 1 ∧ z.2 = ⟨PUnit.unit, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟩ :=
  ⟨halfInterval n, liftedEvalHalfInterval_id, CobordismProgram.FreeBoundarySanity.freeEnd_inward⟩

/-- The value of the identity theory carries the frame `∂_1, …, ∂_n, ∂_0`: somewhere on it the
coordinate vector of the direction `j + 1` goes to the `j`-th basis vector. -/
theorem identity_frame (j : Fin n) :
    ∃ v : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌,
      (hoPullback.fst _ _).app (op ⦋0⦌)
          ((liftedEvalHalfInterval n (liftGamma.{w} (freeBoundaryBord n))).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (𝟙 _))) = ULift.up v ∧
        ∃ z ∈ v.1.1.2 0, z.1.2.2 = Pi.single j.succ 1 ∧
          z.2 = ⟨PUnit.unit, EuclideanSpace.single j.castSucc (1 : ℝ)⟩ :=
  ⟨halfInterval n, liftedEvalHalfInterval_id,
    CobordismProgram.FreeBoundarySanity.tangentFrame_mem j⟩

/-- In every universe evaluation at the half-interval tells the identity theory from every trivial
theory that factors through the point on the nose: such a theory sends the half-interval to an
empty bordism. -/
theorem liftedEvalHalfInterval_trivial_ne
    (F : pointGamma (n + 1) ⟶ liftGamma.{w} (freeBoundaryBord n)) :
    (liftedEvalHalfInterval n (liftGamma.{w} (freeBoundaryBord n))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (toPointGamma (liftGamma.{w} (freeBoundaryBord n)) ≫ F)) ≠
      (liftedEvalHalfInterval n (liftGamma.{w} (freeBoundaryBord n))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (freeBoundaryBord n)))) := by
  intro h
  let A := liftGamma.{w} (freeBoundaryBord n)
  have h1 := (liftedEvalHalfInterval_ofNatTrans (toPointGamma A ≫ F)).symm.trans
    ((congrArg (fun v => (hoPullback.fst _ _).app (op ⦋0⦌) v) h).trans liftedEvalHalfInterval_id)
  obtain ⟨z, ⟨hz, -⟩, -⟩ := CobordismProgram.FreeBoundarySanity.freeEnd_inward (n := n)
  let c : ((pointGamma (n + 1)).obj (0 : ℕ)).obj (op (arrowIndex n)) _⦋0⦌ :=
    SSet.yonedaEquiv (𝟙 Δ[0])
  have h2 := congrArg (fun φ => (φ.app (op (arrowIndex n))).app (op ⦋0⦌) c)
    (F.naturality (SegalGamma.unitHom (1 : ℕ)))
  have hc : ((toPointGamma A).app (1 : ℕ)).app (op (arrowIndex n)) =
      SSet.const (SSet.yonedaEquiv (𝟙 Δ[0])) := rfl
  have h3 : (((toPointGamma A ≫ F).app (1 : ℕ)).app (op (arrowIndex n))).app (op ⦋0⦌)
      (ULift.up (halfInterval n)) =
      ((F.app (1 : ℕ)).app (op (arrowIndex n))).app (op ⦋0⦌) c :=
    congrArg (((F.app (1 : ℕ)).app (op (arrowIndex n))).app (op ⦋0⦌))
      (((congrArg (fun g => g.app (op ⦋0⦌) (ULift.up (halfInterval n))) hc)).trans
        (SSet.yonedaEquiv_const (X := Δ[0]) (SSet.yonedaEquiv (𝟙 Δ[0]))))
  have h4 := congrArg ULift.down (h1.symm.trans (h3.trans h2))
  change halfInterval n = _ at h4
  rw [h4] at hz
  exact Fin.elim0 (Set.mem_iUnion.1 hz).choose

/-! ### Comparison with the evaluation of small theories -/

section Restriction

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{w}}

/-- After restriction along a map `k` of diagrams, the value on an arrow at `x` is the value at the
image of `x`. -/
theorem precomp_evalEdge (k : F ⟶ F') {d d' : D} (α : d ⟶ d') (x : F.obj d _⦋0⦌) :
    coherentNat.precomp k G ≫ evalEdge (F := F) (G := G) α x =
      evalEdge (F := F') (G := G) α ((k.app d).app (op ⦋0⦌) x) := by
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
  let p := coherentNat.precomp k G
  let σ := ComposableArrows.mk₁ α
  have h : F.obj d ◁ (Δ[1] ◁ p) ≫ coherentNat.universal F G 1 σ =
      k.app d ▷ _ ≫ coherentNat.universal F' G 1 σ :=
    (congrFun (congrFun (coherentNat.universal_precomp (F := F') (G := G) k) 1) σ).symm
  refine (lift_const_lift x (Δ[1] ◁ p) (coherentNat.universal F G 1 σ)).symm.trans ?_
  refine (congrArg (fun t => CartesianMonoidalCategory.lift (SSet.const x) t ≫
    coherentNat.universal F G 1 σ) (Category.id_comp (Δ[1] ◁ p)).symm).trans ?_
  refine (lift_const_whiskerLeft x (𝟙 _) (Δ[1] ◁ p) _).symm.trans ?_
  refine (congrArg (fun t => CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ t) h).trans ?_
  exact (lift_const_whiskerRight x (𝟙 _) (k.app d) _).symm

/-- After restriction along a map `k` of `Γ`-objects, evaluation at `f` is evaluation at the image
of `f`. -/
theorem precomp_unitSourceEval {A B : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (k : A ⟶ B)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    (f : ((A.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) (p : (A.obj (0 : ℕ)).Obj)
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p)
    (h' : (sourceMap (B.obj (1 : ℕ))).app _ (((k.app (1 : ℕ)).app _).app _ f) =
      (unitMap B).app _ (NUpleSimplicialSpace.objMap (k.app (0 : ℕ)) p)) :
    (symmMonoidalFun.precomp k C).app (op (zeroIndex (n + 1))) ≫ unitSourceEval C f p h =
      unitSourceEval C (((k.app (1 : ℕ)).app _).app _ f)
        (NUpleSimplicialSpace.objMap (k.app (0 : ℕ)) p) h' := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (hoPullback.mk_fst _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (hoPullback.mk_fst _ _ _ _ _).symm
    exact coherentNat.precomp_evalAt _ _ _
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (hoPullback.mk_snd _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (hoPullback.mk_snd _ _ _ _ _).symm
    refine hoPullback.hom_ext ?_ ?_ ?_
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (hoPullback.mk_fst _ _ _ _ _)).trans ?_
      refine Eq.trans ?_ (hoPullback.mk_fst _ _ _ _ _).symm
      exact coherentNat.precomp_evalAt _ _ _
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (hoPullback.mk_snd _ _ _ _ _)).trans ?_
      refine Eq.trans ?_ (hoPullback.mk_snd _ _ _ _ _).symm
      refine (coherentNat.precomp_evalAt _ _ _).trans ?_
      exact congrArg (coherentNat.evalAt _) (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((Functor.uncurry.map k ▷ _).naturality (sourceArrow n)) (op ⦋0⦌)) (withCell f))
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (hoPullback.mk_path _ _ _ _ _)).trans ?_
      refine Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm
      exact precomp_evalEdge _ _ _
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (hoPullback.mk_path _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm
    exact precomp_evalEdge _ _ _

end Restriction

/-- In the lowest universe evaluation of lifted theories is evaluation of small ones. -/
theorem compare_evalHalfInterval (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    compare (freeBoundaryBord n) C ≫ evalHalfInterval n C =
      liftedEvalHalfInterval n C :=
  precomp_unitSourceEval (up (freeBoundaryBord n)) C (halfInterval n)
    (halfIntervalEmptyEnd n) _ _

/-- In every universe the lift of a small theory given by a natural transformation takes at the
half-interval the lift of its value. -/
theorem liftedEvalHalfInterval_whiskerRight
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (F : freeBoundaryBord n ⟶ C) :
    (hoPullback.fst _ _).app (op ⦋0⦌)
        ((liftedEvalHalfInterval n (liftGamma.{w} C)).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (Functor.whiskerRight F _))) =
      ULift.up ((hoPullback.fst _ _).app (op ⦋0⦌)
        ((evalHalfInterval n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F))) :=
  (liftedEvalHalfInterval_ofNatTrans _).trans
    (congrArg ULift.up (CobordismProgram.FreeBoundarySanity.evalHalfInterval_ofNatTrans F).symm)

/-! ### The one-point target -/

/-- A homotopy fibre product of spaces with at most one simplex in each dimension has at most one
simplex in each dimension. -/
theorem subsingleton_hoPullback {X Y Z : SSet.{w}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : ∀ q, Subsingleton (X.obj q)) (hY : ∀ q, Subsingleton (Y.obj q))
    (hZ : ∀ q, Subsingleton (Z.obj q)) (q : SimplexCategoryᵒᵖ) :
    Subsingleton ((hoPullback f g).obj q) := by
  have h : ∀ {K W : SSet.{w}}, (∀ q, Subsingleton (W.obj q)) → ∀ a b : K ⟶ W, a = b :=
    fun hW a b => NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun _ =>
      (hW q).elim _ _)
  refine ⟨fun a b => SSet.yonedaEquiv.symm.injective
    (hoPullback.hom_ext (h hX _ _) (h hY _ _) ?_)⟩
  exact MonoidalClosed.uncurry_injective (A := Δ[1]) (h hZ _ _)

/-- In every universe the one-point target is symmetric monoidal complete with duals, and
evaluation at the half-interval is a weak equivalence for it. -/
theorem isWeakEquivalence_liftedEvalHalfInterval_point (n : ℕ) :
    IsSymmetricMonoidalComplete (pointTarget.{w} (n + 1)) ∧ HasDuals (pointTarget.{w} (n + 1)) ∧
      IsWeakEquivalence (liftedEvalHalfInterval n (pointTarget.{w} (n + 1))) := by
  obtain ⟨h1, h2, -⟩ := isWeakEquivalence_liftedEvalPoint_point.{w} (n + 1)
  refine ⟨h1, h2, ?_⟩
  have hP : ∀ (m : SegalGamma) K q,
      Subsingleton ((((pointTarget.{w} (n + 1)).obj m).obj K).obj q) :=
    fun _ _ _ => inferInstanceAs (Subsingleton PUnit.{w + 1})
  have hS : ∀ q, Subsingleton ((unitSourceArrows (pointTarget.{w} (n + 1))).obj q) :=
    subsingleton_hoPullback _ _ (hP _ _)
      (subsingleton_hoPullback _ _ (hP _ _) (hP _ _) (hP _ _)) (hP _ _)
  have : IsIso (liftedEvalHalfInterval n (pointTarget.{w} (n + 1))) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (subsingleton_core_pointTarget _ q).elim a b, fun y =>
      ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (pointTheory _),
        (hS q).elim _ _⟩⟩
  exact isWeakEquivalence_of_isIso _

end StandardForms.AnySize.FreeBoundarySanity
