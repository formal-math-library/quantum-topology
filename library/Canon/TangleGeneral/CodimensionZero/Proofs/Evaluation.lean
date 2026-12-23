import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Tangle.Higher.Evaluation
import Canon.TangleGeneral.CodimensionZero.Proofs.Boxes
import Canon.TangleGeneral.Local.Proofs.Coherent

/-!
# The tangle hypothesis in codimension zero

The tangles of codimension zero are the empty ones and the filling ones, each a levelwise
contractible copy of the families of intervals.  A pointed map prescribes the value on the empty
ones, and its value on the filling ones is any object, the one at the framed point.  No condition
on the target is used beyond Kan complexes as levels.

## Main results

* `TangleGeneral.CodimensionZero.isWeakEquivalence_evOrigin`: evaluation at the origin is a weak
  equivalence for `k = 0`.
* `TangleGeneral.CodimensionZero.isWeakEquivalence_evalAt_point`: so is evaluation at the vertex.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherBord HigherTangle HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.CodimensionZero

variable {N : ℕ} (C : NUpleSimplicialSpace.{u} N)

/-- Coherent transformations out of an empty diagram form a point. -/
theorem isWeakEquivalence_toUnit_coherentNat_of_isEmpty {A₀ : NUpleSimplicialSpace.{u} N}
    (hA₀ : ∀ m l, IsEmpty ((A₀.obj m).obj l)) (x : C.Obj) :
    IsWeakEquivalence (toUnit (coherentNat A₀ C)) := by
  have hext : ∀ {K : SSet.{u}} (φ ψ : K ⟶ coherentNat A₀ C), φ = ψ := by
    intro K φ ψ
    ext Δ y
    refine Subtype.ext (funext fun n => funext fun σ => ?_)
    ext m ⟨p, _⟩
    exact (hA₀ _ _).elim p
  have : IsIso (toUnit (coherentNat A₀ C)) :=
    ⟨SSet.const (coherentNat.ofNatTrans (A₀.constAt x)), hext _ _, toUnit_unique _ _⟩
  exact isWeakEquivalence_of_isIso _

/-- Every multi-simplex of the zero-dimensional cell is outside the boundary. -/
theorem isEmpty_cellBoundary_zero (N : ℕ) (m : (Fin N → SimplexCategory)ᵒᵖ)
    (l : SimplexCategoryᵒᵖ) :
    IsEmpty (((representableBoundary.{u} (cellIndex N 0)).obj m).obj l) :=
  ⟨fun f => by
    obtain ⟨f, hf⟩ := f
    obtain ⟨i, hi, -⟩ := (mem_cubeBoundary_iff f).1 hf
    exact Nat.not_lt_zero _ hi⟩

/-- Pointed maps out of the zero-dimensional cell are all maps out of it. -/
theorem isWeakEquivalence_forget_cell (hC : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) :
    IsWeakEquivalence
      (pointedMapSpace.forget (representableBoundaryι.{u} (cellIndex N 0)) C x) :=
  Local.isWeakEquivalence_forget _ hC
    (isWeakEquivalence_toUnit_coherentNat_of_isEmpty C (isEmpty_cellBoundary_zero N) x) x

section Sum

variable {C} {A B T : NUpleSimplicialSpace.{u} N} {j : A ⟶ T} {i : B ⟶ T}

/-- Coherent transformations out of a sum are pairs. -/
theorem isIso_lift_precomp (h : IsColimit (BinaryCofan.mk j i)) :
    IsIso (lift (coherentNat.precomp j C) (coherentNat.precomp i C)) := by
  have hl := Bridge.isLimitMapConeCoherentNat h C
  let s : Cone ((pair A B).op ⋙ Bridge.coherentNatFunctor C) :=
    { pt := coherentNat A C ⊗ coherentNat B C
      π :=
        { app := fun d =>
            match d with
            | op ⟨WalkingPair.left⟩ => fst _ _
            | op ⟨WalkingPair.right⟩ => snd _ _
          naturality := by
            rintro ⟨⟨d⟩⟩ ⟨⟨d'⟩⟩ f
            obtain ⟨f, rfl⟩ : ∃ g, f = Quiver.Hom.op g := ⟨f.unop, rfl⟩
            obtain rfl : d' = d := Discrete.eq_of_hom f
            rw [Subsingleton.elim f (𝟙 _), op_id, CategoryTheory.Functor.map_id,
              CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] } }
  have h₁ : hl.lift s ≫ coherentNat.precomp j C = fst _ _ := hl.fac s (op ⟨WalkingPair.left⟩)
  have h₂ : hl.lift s ≫ coherentNat.precomp i C = snd _ _ := hl.fac s (op ⟨WalkingPair.right⟩)
  refine ⟨hl.lift s, hl.hom_ext ?_, ?_⟩
  · rintro ⟨⟨_ | _⟩⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
        ((lift_fst _ _).trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
        ((lift_snd _ _).trans (Category.id_comp _).symm))
  · apply CartesianMonoidalCategory.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        (h₁.trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        (h₂.trans (Category.id_comp _).symm))

/-- Maps out of a sum that are pointed on one summand are maps out of the other. -/
theorem isWeakEquivalence_forget_precomp (h : IsColimit (BinaryCofan.mk j i))
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.forget j C x ≫ coherentNat.precomp i C) := by
  have := Bridge.kanComplex_coherentNat A hC
  have := Bridge.kanComplex_coherentNat B hC
  have := Bridge.kanComplex_coherentNat T hC
  have := kanComplex_stdSimplex_zero.{u}
  have := isIso_lift_precomp (C := C) h
  let P := coherentNat A C
  let Q := coherentNat B C
  let c : Δ[0] ⟶ P := SSet.const (coherentNat.ofNatTrans (A.constAt x))
  let e : coherentNat T C ⟶ P ⊗ Q := lift (coherentNat.precomp j C) (coherentNat.precomp i C)
  have : IsIso e := this
  have : SSet.KanComplex (P ⊗ Q) := kanComplex_of_isIso (inv e)
  have hmap : IsWeakEquivalence (hoPullback.map (f := coherentNat.precomp j C) (g := c)
      (f' := fst P Q) (g' := c) e (𝟙 Δ[0]) (𝟙 P)
      (by rw [Category.comp_id]; exact (lift_fst _ _).symm)
      ((Category.comp_id c).trans (Category.id_comp c).symm)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _
  let pt : Q ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Q
  have sq : IsPullback (lift (pt ≫ c) (𝟙 Q)) pt (fst P Q) c :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk (lift_fst (pt ≫ c) (𝟙 Q))
      (fun s => s.fst ≫ snd P Q)
      (fun s => by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, s.condition, ← Category.assoc,
            SSet.stdSimplex.isTerminalObj₀.hom_ext ((s.fst ≫ snd P Q) ≫ pt) s.snd]
        · rw [Category.assoc, lift_snd, Category.comp_id])
      (fun s => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      fun s m hm _ => by rw [← hm, Category.assoc, lift_snd, Category.comp_id])
  have : Fibration (fst P Q) := fibration_fst P Q
  have hsnd : IsWeakEquivalence (hoPullback.fst (fst P Q) c ≫ snd P Q) := by
    refine IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq) ?_
    rw [hoPullback.lift_fst_assoc, lift_snd]
    exact isWeakEquivalence_id _
  have heq : hoPullback.map (f := coherentNat.precomp j C) (g := c) (f' := fst P Q) (g' := c)
      e (𝟙 Δ[0]) (𝟙 P) (by rw [Category.comp_id]; exact (lift_fst _ _).symm)
        ((Category.comp_id c).trans (Category.id_comp c).symm) ≫
        (hoPullback.fst (fst P Q) c ≫ snd P Q) =
      pointedMapSpace.forget j C x ≫ coherentNat.precomp i C := by
    rw [← Category.assoc, hoPullback.map_fst, Category.assoc]
    exact congrArg _ (lift_snd _ _)
  exact heq ▸ hmap.comp hsnd

end Sum

/-- The representable of the cell with no directions is a point at every level. -/
theorem isWeakEquivalence_toUnit_cell_zero (N : ℕ) (m : (Fin N → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((representable.{u} (cellIndex N 0)).obj m)) := by
  have h : cellIndex N 0 = zeroIndex N := funext fun i => by simp [cellIndex]
  rw [h]
  exact Local.isWeakEquivalence_toUnit_representable_zero m

/-- The classifying map of the framed point of codimension zero factors through the filling
tangles, along the classifying map of its intervals. -/
theorem desc_pointIntervals_comp_fullMap (n : ℕ) :
    representable.desc (Tang.pointIntervals 0 n) ≫ fullMap n =
      representable.desc (Tang.point 0 0 n) := by
  ext m l : 4
  refine TypeCat.Fun.ext (funext fun f => ?_)
  change ((fullMap n).app m).app l (((IntN (0 + n)).obj m).map _ _) = _
  rw [NatTrans.naturality_apply ((fullMap n).app m)]
  refine congrArg (((Tang 0 0 n).obj m).map _) ?_
  exact (congrArg (fun t => t.app (op ⦋0⦌) (Tang.pointIntervals 0 n))
    ((fullMap n).naturality f.down.op)).trans
      (congrArg (((Tang 0 0 n).map f.down.op).app (op ⦋0⦌)) (fullMap_pointIntervals n))

/-- **The tangle hypothesis in codimension zero.** For any diagram with Kan levels and any object
in it, evaluation at the origin is a weak equivalence from the pointed maps out of the framed
tangles of codimension zero onto the space of objects. -/
theorem isWeakEquivalence_evOrigin (n : ℕ) (C : NUpleSimplicialSpace.{0} (0 + n))
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) : IsWeakEquivalence (evOrigin 0 n C x) := by
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_forget_cell C hC x) ?_
  have hdesc : IsWeakEquivalence
      (coherentNat.precomp (representable.desc (Tang.pointIntervals 0 n)) C) :=
    Bridge.isWeakEquivalence_precomp (fun d => IsWeakEquivalence.of_comp_right
      (IntN.isWeakEquivalence_toUnit (0 + n) d)
      ((toUnit_unique _ _ : toUnit _ = (representable.desc (Tang.pointIntervals 0 n)).app d ≫
        toUnit _) ▸ isWeakEquivalence_toUnit_cell_zero (0 + n) d)) hC
  have h := (isWeakEquivalence_forget_precomp (isColimitEmptyFull n) hC x).comp hdesc
  rw [Category.assoc, ← coherentNat.precomp_comp, desc_pointIntervals_comp_fullMap] at h
  exact (pointedMapSpace.map_forget _ _ (Tang.cellBoundary_point 0 0 n) C x).symm ▸ h

/-- In codimension zero the value at the framed point classifies the pointed maps out of the
tangles. -/
theorem isWeakEquivalence_evalAt_point (n : ℕ) (C : NUpleSimplicialSpace.{0} (0 + n))
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt (Tang.empty 0 0 n) C x
      (op (cellIndex (0 + n) 0)) (Tang.point 0 0 n)) := by
  let v : (representable.{0} (cellIndex (0 + n) 0)).obj (op (cellIndex (0 + n) 0)) _⦋0⦌ :=
    ULift.up (𝟙 _)
  have h := (isWeakEquivalence_evOrigin n C hC x).comp
    ((isWeakEquivalence_forget_cell C hC x).comp
      (Local.isWeakEquivalence_evalAt_representable (cellIndex (0 + n) 0) C))
  have e : evOrigin 0 n C x ≫ pointedMapSpace.forget
      (representableBoundaryι.{0} (cellIndex (0 + n) 0)) C x ≫
        coherentNat.evalAt (G := C) (op (cellIndex (0 + n) 0)) v =
      pointedMapSpace.evalAt (Tang.empty 0 0 n) C x (op (cellIndex (0 + n) 0))
        (((representable.desc (Tang.point 0 0 n)).app (op (cellIndex (0 + n) 0))).app (op ⦋0⦌) v) :=
    (pointedMapSpace.map_forget_assoc _ _ (Tang.cellBoundary_point 0 0 n) C x _).trans
      (congrArg (_ ≫ ·) (coherentNat.precomp_evalAt _ _ v))
  have hid : ((representable.desc (Tang.point 0 0 n)).app (op (cellIndex (0 + n) 0))).app (op ⦋0⦌)
      v = Tang.point 0 0 n := by
    change ((Tang 0 0 n).obj _).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
      (((Tang 0 0 n).map (𝟙 (cellIndex (0 + n) 0)).op).app (op ⦋0⦌) (Tang.point 0 0 n)) = _
    rw [show (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ from
      SimplexCategory.isTerminalZero.hom_ext _ _]
    simp
  exact hid ▸ e ▸ h

end TangleGeneral.CodimensionZero
