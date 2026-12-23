import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.CobordismProgram.DomainWall.Sanity
import Canon.CobordismProgram.UnitSourceArrows
import Canon.Lemmas.CobordismSingularities.SidePaths
import Canon.StandardForms.AnySize.DomainWall

/-!
# Tests for evaluation at the lifted interval that crosses the wall

* The value of every theory at the crossing is a 1-morphism from its value at the framed point in
  the negative part to its value at the framed point in the positive part, each up to a path.
* These are the values at the framed point of the two framed theories that the theory gives by
  restriction to the bordisms with empty positive part and to those with empty negative part.
* The identity theory of the lifted bordisms takes as value an arrow from a point in the negative
  part to a point in the positive part, so that its two ends differ.
* A theory given by a natural transformation takes at the crossing its value there; the theory
  that forgets the wall takes the underlying framed interval; in every universe two constant
  theories have different values.
* Evaluation is natural in the target.
* In the lowest universe evaluation is that of the small theories, and in every universe a small
  theory, lifted, takes as value the lift of its value.
* In every universe the one-point target is symmetric monoidal complete with duals, and evaluation
  is a weak equivalence for it.
-/

namespace StandardForms.AnySize.DomainWallSanity

open CategoryTheory Simplicial Opposite
open HigherCat HigherBord CobordismLurie CobordismLurie.AnyUniverseSanity
open CobordismProgram CobordismProgram.DomainWallSanity CobordismSingularities

universe w

/-! ### The ends of the value -/

section Ends

variable {n : ℕ}

/-- A face of the value of a theory at a cell is joined by a path with its value at that face of
the cell. -/
theorem exists_path_face {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) {k k' : Fin (n + 1) → SimplexCategory}
    (g : k' ⟶ k) (p : ((A.obj (1 : ℕ)).obj (op k)) _⦋0⦌) :
    ∃ H : (symmMonoidalFun A C).core ⟶ pathSpace ((C.obj (1 : ℕ)).obj (op k')),
      H ≫ pathSpace.ev _ 0 = symmMonoidalFun.evalAt C _ p ≫ (C.obj (1 : ℕ)).map g.op ∧
        H ≫ pathSpace.ev _ 1 =
          symmMonoidalFun.evalAt C _ (((A.obj (1 : ℕ)).map g.op).app _ p) := by
  let α : (((1 : ℕ), op k) : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
      ((1 : ℕ), op k') := Prod.mkHom (𝟙 _) g.op
  refine ⟨evalEdge (F := objectsDiagram A) (G := Functor.uncurry.obj C) α (withCell p), ?_, ?_⟩
  · refine (evalEdge_ev_zero α (withCell p)).trans (congrArg (_ ≫ ·) ?_)
    show (C.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ (C.obj (1 : ℕ)).map g.op = _
    rw [C.map_id]
    exact Category.id_comp _
  · refine (evalEdge_ev_one α (withCell p)).trans (congrArg (coherentNat.evalAt _) ?_)
    refine Prod.ext ?_ ?_
    · show ((A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫
        (A.obj (1 : ℕ)).map g.op).app _ p = _
      rw [A.map_id]
      rfl
    · exact congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _)

/-- The value of a theory at the crossing runs from its value at the framed point in the negative
part, the end `0` of the crossing, to its value at the framed point in the positive part, the end
`1`: each end of the value is joined by a path with the value at that end. -/
theorem exists_path_end (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (i : Fin 2) :
    ∃ H : (symmMonoidalFun (liftGamma.{w} (PBordFrWallGamma n (n + 1))) C).core ⟶
        pathSpace ((C.obj (1 : ℕ)).obj (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))),
      H ≫ pathSpace.ev _ 0 = liftedEvalCrossing n C ≫ (C.obj (1 : ℕ)).map (endIndex i).op ∧
        H ≫ pathSpace.ev _ 1 =
          symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrWallGamma n (n + 1))) C _
            (ULift.up (crossingEnd n i)) :=
  exists_path_face C (endIndex i) _

end Ends

/-! ### The framed theories on the two sides -/

section Sides

variable {n : ℕ}

/-- The framed theory that a theory with a wall gives on the side of the sign of `a`: its
restriction along the inclusion of the framed bordisms with the other part empty. -/
noncomputable def sideTheory (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (a : ℝ)
    (ha : a ≠ 0) :
    (symmMonoidalFun (liftGamma.{w} (PBordFrWallGamma n (n + 1))) C).core ⟶
      (symmMonoidalFun (liftGamma.{w} (PBordFrGamma (n + 1) (n + 1))) C).core :=
  (symmMonoidalFun.precomp
    (Functor.whiskerRight (PBordFrWallGamma.sideInclusion n (n + 1) a ha) _) C).app
      (op (zeroIndex (n + 1)))

/-- A theory takes cells in one component to cells in one component. -/
theorem mk_evalAt_congr {A C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
    {k : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (Z : (symmMonoidalFun A C).Obj)
    {p q : ((A.obj (1 : ℕ)).obj k) _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt C k q).app (op ⦋0⦌) Z) := by
  let d : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ := ((1 : ℕ), k)
  let j : (A.obj (1 : ℕ)).obj k ⟶ (objectsDiagram A).obj d :=
    CartesianMonoidalCategory.lift (𝟙 _)
      (SSet.const (ULift.up (Quot.mk _ (toZero k.unop))))
  have key : ∀ x : ((A.obj (1 : ℕ)).obj k) _⦋0⦌,
      SSet.mapπ₀ (j ≫ coherentNat.component (F := objectsDiagram A)
        (G := Functor.uncurry.obj C) Z d) (SSet.π₀.mk x) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt C k x).app (op ⦋0⦌) Z) := fun x => by
    rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (MonoidalFunSanity.component_app_eq_evalAt_app
      (F := objectsDiagram A) (G := Functor.uncurry.obj C) Z d (withCell x))
  rw [← key, h, key]

/-- Each end of the value of a theory at the crossing is in the component of the value at the
framed point, with the frame of the crossing, of the framed theory on the side of that end. -/
theorem mk_end_liftedEvalCrossing (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrWallGamma n (n + 1))) C).Obj) (i : Fin 2) {a : ℝ}
    (ha : 0 < a * (if i = 1 then 1 else -1)) :
    SSet.π₀.mk (((C.obj (1 : ℕ)).map (endIndex i).op).app (op ⦋0⦌)
        ((liftedEvalCrossing n C).app (op ⦋0⦌) Z)) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrGamma (n + 1) (n + 1))) C _
        (ULift.up (crossingCube (endIndex i).op))).app (op ⦋0⦌)
          ((sideTheory C a (left_ne_zero_of_mul ha.ne')).app (op ⦋0⦌) Z)) := by
  have ha' := left_ne_zero_of_mul ha.ne'
  obtain ⟨e⟩ := exists_edge_crossing (endIndex (n := n) i).op ha' (crossingCube _) rfl rfl
    fun x hx => by
      fin_cases i
      · have h1 : (0 : ℝ) < x.1 0 := (hx 0).1
        have h2 : x.1 0 < 1 / 4 := (hx 0).2
        refine ⟨fun j => ?_, mul_pos_of_neg_of_neg (by simpa using ha) (by linarith)⟩
        cases j using Fin.cases with
        | zero => exact ⟨h1, by linarith⟩
        | succ j => exact hx j.succ
      · have h1 : (3 / 4 : ℝ) < x.1 0 := (hx 0).1
        have h2 : x.1 0 < 1 := (hx 0).2
        refine ⟨fun j => ?_, mul_pos (by simpa using ha) (by linarith)⟩
        cases j using Fin.cases with
        | zero => exact ⟨by linarith, h2⟩
        | succ j => exact hx j.succ
  have h : SSet.π₀.mk (X := ((liftGamma.{w} (PBordFrWallGamma n (n + 1))).obj (1 : ℕ)).obj _)
      (ULift.up ((((PBordFrWallGamma.sideInclusion n (n + 1) a ha').app (1 : ℕ)).app _).app
        (op ⦋0⦌) (crossingCube (endIndex i).op))) = SSet.π₀.mk (ULift.up (crossingEnd n i)) :=
    SSet.π₀.sound (SSet.Edge.mk ⟨e.edge⟩ (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))
  have hp := congrArg (fun f => f.app (op ⦋0⦌) Z) (MonoidalFunSanity.precomp_evalAt (B := C)
    (Functor.whiskerRight (PBordFrWallGamma.sideInclusion n (n + 1) a ha')
      ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor)) _
        (ULift.up (crossingCube (endIndex i).op)))
  refine Eq.trans ?_ ((mk_evalAt_congr Z h).symm.trans (congrArg SSet.π₀.mk hp.symm))
  obtain ⟨H, h0, h1⟩ := exists_path_end C i
  refine ((pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨SSet.const Z ≫ H, ?_, ?_⟩).elim
    SSet.π₀.sound
  · exact (congrArg (SSet.const Z ≫ ·) h0).trans (SSet.const_comp _ _)
  · exact (congrArg (SSet.const Z ≫ ·) h1).trans (SSet.const_comp _ _)

/-- **The value runs from the negative theory to the positive one**: its source is, up to a path,
the value at the framed point of the restriction of the theory to bordisms with empty positive
part, and its target that of the restriction to bordisms with empty negative part. -/
theorem source_and_target (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrWallGamma n (n + 1))) C).Obj) :
    SSet.π₀.mk (((C.obj (1 : ℕ)).map (endIndex 0).op).app (op ⦋0⦌)
        ((liftedEvalCrossing n C).app (op ⦋0⦌) Z)) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrGamma (n + 1) (n + 1))) C _
        (ULift.up (crossingCube (endIndex 0).op))).app (op ⦋0⦌)
          ((sideTheory C (-1) (by norm_num)).app (op ⦋0⦌) Z)) ∧
    SSet.π₀.mk (((C.obj (1 : ℕ)).map (endIndex 1).op).app (op ⦋0⦌)
        ((liftedEvalCrossing n C).app (op ⦋0⦌) Z)) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrGamma (n + 1) (n + 1))) C _
        (ULift.up (crossingCube (endIndex 1).op))).app (op ⦋0⦌)
          ((sideTheory C 1 one_ne_zero).app (op ⦋0⦌) Z)) :=
  ⟨mk_end_liftedEvalCrossing C Z 0 (by norm_num), mk_end_liftedEvalCrossing C Z 1 (by norm_num)⟩

end Sides

/-! ### Values -/

section Values

variable {n : ℕ}

/-- A theory given by a natural transformation takes at the crossing its value there. -/
theorem liftedEvalCrossing_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
    (F : liftGamma.{w} (PBordFrWallGamma n (n + 1)) ⟶ C) :
    (liftedEvalCrossing n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      ((F.app (1 : ℕ)).app _).app (op ⦋0⦌) (ULift.up (PBordFrWallGamma.crossing n)) :=
  MonoidalFunSanity.evalAt_ofNatTrans F _ _

/-- The identity theory of the lifted bordisms takes at the crossing an arrow that begins in the
negative part: it has a point there over the first interval, its source. -/
theorem identity_source (n : ℕ) :
    ∃ v : (((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).obj
        (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))) _⦋0⦌,
      (liftedEvalCrossing n (liftGamma.{w} (PBordFrWallGamma n (n + 1)))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 _)) = ULift.up v ∧
        ∃ z ∈ v.1.1.2 0, z.1.1.2.1 0 < 1 / 4 ∧ z.1.1.1 0 < 0 := by
  refine ⟨PBordFrWallGamma.crossing n, liftedEvalCrossing_ofNatTrans (𝟙 _), ?_⟩
  obtain ⟨z, hz, h1, h2, -⟩ := exists_mem_height n (c := 1 / 8) (by norm_num) (by norm_num)
  exact ⟨z, hz, by rw [h2]; norm_num, by rw [h1]; norm_num⟩

/-- The identity theory of the lifted bordisms takes at the crossing an arrow that ends in the
positive part: it has a point there over the last interval, its target. -/
theorem identity_target (n : ℕ) :
    ∃ v : (((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).obj
        (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))) _⦋0⦌,
      (liftedEvalCrossing n (liftGamma.{w} (PBordFrWallGamma n (n + 1)))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 _)) = ULift.up v ∧
        ∃ z ∈ v.1.1.2 0, 3 / 4 < z.1.1.2.1 0 ∧ 0 < z.1.1.1 0 := by
  refine ⟨PBordFrWallGamma.crossing n, liftedEvalCrossing_ofNatTrans (𝟙 _), ?_⟩
  obtain ⟨z, hz, h1, h2, -⟩ := exists_mem_height n (c := 7 / 8) (by norm_num) (by norm_num)
  exact ⟨z, hz, by rw [h2]; norm_num, by rw [h1]; norm_num⟩

/-- The theory that forgets the wall takes at the crossing the underlying framed interval. -/
theorem liftedEvalCrossing_forget (n : ℕ) :
    (liftedEvalCrossing n (liftGamma.{w} (PBordFrGamma (n + 1) (n + 1)))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans
          (Functor.whiskerRight (PBordFrWallGamma.forget n (n + 1)) _)) =
      ULift.up (PBordFrWallGamma.crossing n).1 :=
  liftedEvalCrossing_ofNatTrans _

/-- In every universe the two constant theories with truth values take different values at the
crossing. -/
theorem liftedEvalCrossing_ne (n : ℕ) :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
      (Z Z' : (symmMonoidalFun (liftGamma.{w} (PBordFrWallGamma n (n + 1))) C).Obj),
      (liftedEvalCrossing n C).app (op ⦋0⦌) Z ≠ (liftedEvalCrossing n C).app (op ⦋0⦌) Z' := by
  refine ⟨(Functor.const _).obj ((Functor.const _).obj (discrete.obj (ULift.{w} Bool))),
    symmMonoidalFun.ofNatTrans
    { app := fun _ =>
        { app := fun _ => SSet.const (Y := discrete.obj (ULift.{w} Bool)) (ULift.up true) } },
    symmMonoidalFun.ofNatTrans
    { app := fun _ =>
        { app := fun _ => SSet.const (Y := discrete.obj (ULift.{w} Bool)) (ULift.up false) } },
    fun h => ?_⟩
  rw [liftedEvalCrossing_ofNatTrans, liftedEvalCrossing_ofNatTrans] at h
  exact Bool.noConfusion (congrArg ULift.down h)

/-- Evaluation is natural in the target: composing the theories with a map of targets and then
evaluating is evaluating and then applying the map to 1-morphisms. -/
theorem postcomp_liftedEvalCrossing {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}
    (G : C ⟶ C') :
    (coherentNat.postcomp _ (Functor.uncurry.map G) :
        (symmMonoidalFun (liftGamma.{w} (PBordFrWallGamma n (n + 1))) C).core ⟶
          (symmMonoidalFun (liftGamma.{w} (PBordFrWallGamma n (n + 1))) C').core) ≫
      liftedEvalCrossing n C' = liftedEvalCrossing n C ≫ (G.app (1 : ℕ)).app _ :=
  MonoidalFunSanity.postcomp_evalAt G _ _

end Values

/-! ### Comparison with small theories -/

section Small

/-- In the lowest universe evaluation of lifted theories is evaluation of small ones, through the
isomorphism between the two spaces of theories. -/
theorem compare_evalCrossing (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    IsIso (compare (PBordFrWallGamma n (n + 1)) C) ∧
      compare (PBordFrWallGamma n (n + 1)) C ≫ PBordFrWallGamma.evalCrossing n C =
        liftedEvalCrossing n C :=
  ⟨isIso_compare _ _, MonoidalFunSanity.precomp_evalAt (up (PBordFrWallGamma n (n + 1))) _ _⟩

/-- In every universe the lift of a small theory given by a natural transformation takes at the
crossing the lift of its value. -/
theorem liftedEvalCrossing_whiskerRight {n : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (F : PBordFrWallGamma n (n + 1) ⟶ C) :
    (liftedEvalCrossing n (liftGamma.{w} C)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (Functor.whiskerRight F _)) =
      ULift.up ((PBordFrWallGamma.evalCrossing n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)) :=
  (liftedEvalCrossing_ofNatTrans _).trans (congrArg ULift.up (evalCrossing_ofNatTrans F).symm)

end Small

/-! ### The one-point target -/

/-- In every universe the one-point target is symmetric monoidal complete with duals, and
evaluation at the crossing is a weak equivalence for it. -/
theorem isWeakEquivalence_liftedEvalCrossing_point (n : ℕ) :
    IsSymmetricMonoidalComplete (pointTarget.{w} (n + 1)) ∧ HasDuals (pointTarget.{w} (n + 1)) ∧
      IsWeakEquivalence (liftedEvalCrossing n (pointTarget.{w} (n + 1))) := by
  obtain ⟨h1, h2, -⟩ := isWeakEquivalence_liftedEvalPoint_point.{w} (n + 1)
  refine ⟨h1, h2, ?_⟩
  have : IsIso (liftedEvalCrossing n (pointTarget.{w} (n + 1))) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (subsingleton_core_pointTarget _ q).elim a b, fun y =>
      ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (pointTheory _),
        Subsingleton.elim (α := PUnit.{w + 1}) _ _⟩⟩
  exact isWeakEquivalence_of_isIso _

end StandardForms.AnySize.DomainWallSanity
