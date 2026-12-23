import Canon.Tangle.Higher.Evaluation
import Canon.HigherCat.HomotopyClass
import Canon.HigherCat.PointedEvaluation.Sanity
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherCat.Collapse
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.Tangle.Higher.PointIntervals

/-!
# Tests for evaluation at the origin
-/

namespace HigherTangle

namespace EvaluationSanity

open CategoryTheory Simplicial Opposite HigherCat HigherBord

/-- The classifying map of a point of the level `(1, …, 1, 0, …, 0)` takes the identity
multi-simplex of the cell to that point. -/
theorem desc_app_id {N k : ℕ} {C : NUpleSimplicialSpace.{0} N}
    (c : (C.obj (op (cellIndex N k))) _⦋0⦌) :
    ((representable.desc c).app (op (cellIndex N k))).app (op ⦋0⦌) (ULift.up (𝟙 (cellIndex N k)))
        = c := by
  have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  change (C.obj (op (cellIndex N k))).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
    ((C.map (𝟙 (cellIndex N k)).op).app (op ⦋0⦌) c) = c
  rw [h1]
  simp

/-- The underlying transformation of the value of evaluation at the origin, a homotopy coherent
transformation on the `k`-cell, is the restriction of the underlying transformation of the
pointed map along the classifying map of the framed point: evaluation at the origin changes
nothing else. -/
theorem evOrigin_forget (k n : ℕ) (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) :
    evOrigin k n C x ≫ pointedMapSpace.forget (representableBoundaryι (cellIndex (k + n) k)) C x =
      pointedMapSpace.forget (Tang.empty 0 k n) C x ≫
        coherentNat.precomp (representable.desc (Tang.point 0 k n)) C :=
  pointedMapSpace.map_forget _ _ _ C x

/-- The underlying `k`-morphism of the value of evaluation at the origin is the value of the
pointed map at the framed point: evaluation at the origin followed by the map from the
`k`-endomorphisms of `x` to the `k`-morphisms is the evaluation of pointed maps at the vertex
`Tang.point` of the level `(1, …, 1, 0, …, 0)`. -/
theorem evOrigin_toCell (k n : ℕ) (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) :
    evOrigin k n C x ≫ kEnd.toCell k C x =
      pointedMapSpace.evalAt (Tang.empty 0 k n) C x (op (cellIndex (k + n) k))
        (Tang.point 0 k n) := by
  have h2 := coherentNat.precomp_evalAt (G := C) (representable.desc (Tang.point 0 k n))
    (op (cellIndex (k + n) k)) (ULift.up (𝟙 (cellIndex (k + n) k)))
  rw [desc_app_id (Tang.point 0 k n)] at h2
  exact ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ coherentNat.evalAt
    (F := representable (cellIndex (k + n) k)) (op (cellIndex (k + n) k))
    (ULift.up (𝟙 (cellIndex (k + n) k)))) (evOrigin_forget k n C x))).trans
    ((Category.assoc _ _ _).trans (congrArg (fun t =>
      pointedMapSpace.forget (Tang.empty 0 k n) C x ≫ t) h2))

/-- A map `f` out of the framed tangles that is constant at `x` on the empty tangles is a
pointed map, and evaluation at the origin sends it to a `k`-endomorphism of `x` whose underlying
`k`-morphism is the image under `f` of the framed point. -/
theorem exists_point_evOrigin_of_strict (k n : ℕ) (C : NUpleSimplicialSpace.{0} (k + n))
    (x : C.Obj) (f : Tang 0 k n ⟶ C)
    (hf : Tang.empty 0 k n ≫ f = NUpleSimplicialSpace.constAt (IntN (k + n)) x) :
    ∃ v : Δ[0] ⟶ pointedMapSpace (Tang.empty 0 k n) C x,
      v ≫ pointedMapSpace.forget (Tang.empty 0 k n) C x =
          SSet.const (coherentNat.ofNatTrans f) ∧
        v ≫ evOrigin k n C x ≫ kEnd.toCell k C x =
          SSet.const ((f.app (op (cellIndex (k + n) k))).app (op ⦋0⦌) (Tang.point 0 k n)) := by
  have h0 : hoPullback.lift (f := coherentNat.precomp (Tang.empty 0 k n) C)
      (g := (SSet.const (coherentNat.ofNatTrans
        (NUpleSimplicialSpace.constAt (IntN (k + n)) x)) : Δ[0] ⟶ _))
      (a := SSet.const (coherentNat.ofNatTrans f)) (b := 𝟙 Δ[0])
      (by rw [SSet.const_comp, coherentNat.precomp_ofNatTrans, hf, Category.id_comp]) ≫
      pointedMapSpace.forget (Tang.empty 0 k n) C x = SSet.const (coherentNat.ofNatTrans f) :=
    hoPullback.lift_fst _
  refine ⟨_, h0, ?_⟩
  rw [evOrigin_toCell]
  exact PointedEvaluationSanity.evalAt_of_forget_eq _ C x f _ h0 _ _

/-- Evaluation at the origin sends the constant map at `x` to the `k`-fold identity of `x`. -/
theorem exists_point_evOrigin_constAt (k n : ℕ) (C : NUpleSimplicialSpace.{0} (k + n))
    (x : C.Obj) :
    ∃ v : Δ[0] ⟶ pointedMapSpace (Tang.empty 0 k n) C x,
      v ≫ pointedMapSpace.forget (Tang.empty 0 k n) C x =
          SSet.const (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt (Tang 0 k n) x)) ∧
        v ≫ evOrigin k n C x ≫ kEnd.toCell k C x =
          SSet.const ((C.map (toZero (cellIndex (k + n) k)).op).app (op ⦋0⦌) x) := by
  obtain ⟨v, h1, h2⟩ := exists_point_evOrigin_of_strict k n C x
    (NUpleSimplicialSpace.constAt (Tang 0 k n) x)
    (NUpleSimplicialSpace.comp_constAt _ x)
  exact ⟨v, h1, h2.trans (congrArg SSet.const (const_app_vertex _ _))⟩

/-- Evaluation at the origin is natural in the target: for a map `g` from `C` to `C'`,
composing a pointed map with `g` and then evaluating at the origin is evaluating at the origin
and then composing the `k`-endomorphism with `g`. -/
theorem pointedPostcomp_evOrigin (k n : ℕ) {C C' : NUpleSimplicialSpace.{0} (k + n)}
    (g : C ⟶ C') (x : C.Obj) :
    PointedEvaluationSanity.pointedPostcomp (Tang.empty 0 k n) g x ≫ evOrigin k n C' _ =
      evOrigin k n C x ≫ PointedEvaluationSanity.pointedPostcomp (representableBoundaryι
          (cellIndex (k + n) k)) g x := by
  unfold evOrigin pointedMapSpace.map PointedEvaluationSanity.pointedPostcomp
  rw [hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ (coherentNat.precomp_postcomp _ g) rfl
    (coherentNat.precomp_postcomp _ g)

/-- A map out of a diagram with at most one simplex in every degree of every level is the
constant map at the image of any of its objects. -/
theorem eq_constAt_of_subsingleton {N : ℕ} {A₀ C : NUpleSimplicialSpace.{0} N}
    (h : ∀ m l, Subsingleton ((A₀.obj m).obj l)) (g : A₀ ⟶ C) (a : A₀.Obj) :
    g = A₀.constAt ((g.app (op (zeroIndex N))).app (op ⦋0⦌) a) := by
  ext m l s
  have h1 : (C.map (toZero m.unop).op).app (op ⦋0⦌) ((g.app (op (zeroIndex N))).app (op ⦋0⦌) a) =
      (g.app m).app (op ⦋0⦌) ((A₀.map (toZero m.unop).op).app (op ⦋0⦌) a) :=
    (congrArg (fun t => t.app (op ⦋0⦌) a) (g.naturality (toZero m.unop).op)).symm
  have h2 := NatTrans.naturality_apply (g.app m) (l.unop.const ⦋0⦌ 0).op
    ((A₀.map (toZero m.unop).op).app (op ⦋0⦌) a)
  have h3 : (A₀.obj m).map (l.unop.const ⦋0⦌ 0).op
      ((A₀.map (toZero m.unop).op).app (op ⦋0⦌) a) = s :=
    (h m l).elim _ _
  change (g.app m).app l s = (C.obj m).map (l.unop.const ⦋0⦌ 0).op
    ((C.map (toZero m.unop).op).app (op ⦋0⦌) ((g.app (op (zeroIndex N))).app (op ⦋0⦌) a))
  rw [h1, ← h2, h3]

/-- The empty tangle of `ℝ^0`, with no box directions, as an object of `Tang 0 0 0`. -/
noncomputable def emptyObj : NUpleSimplicialSpace.Obj (Tang 0 0 0) :=
  ((Tang.empty 0 0 0).app (op (zeroIndex (0 + 0)))).app (op ⦋0⦌) fun i => i.elim0

/-- The framed point of `ℝ^0` with no box directions is not an empty tangle. -/
theorem point_ne_empty (I : ((IntN (0 + 0)).obj (op (cellIndex (0 + 0) 0))) _⦋0⦌) :
    Tang.point 0 0 0 ≠ ((Tang.empty 0 0 0).app (op (cellIndex (0 + 0) 0))).app (op ⦋0⦌) I := by
  intro h
  have hM : (Tang.point 0 0 0).M = (∅ : Set (Total 0 (0 + 0) 0)) := congrArg (fun t => t.M) h
  have hx : ((0 : Fin 0 → ℝ), ((0 : Fin (0 + 0) → ℝ), ExtSimplex.vertex (0 : Fin (0 + 1)))) ∈
      (Tang.point 0 0 0).M := ⟨rfl, fun b => b.elim0, fun i => i.elim0⟩
  rw [hM] at hx
  exact hx

/-- The identity of the space of framed tangles of `ℝ^0` with no box directions is constant at
the empty tangle on the empty tangles. -/
theorem empty_comp_id :
    Tang.empty 0 0 0 ≫ 𝟙 (Tang 0 0 0) =
      NUpleSimplicialSpace.constAt (IntN (0 + 0)) emptyObj := by
  rw [Category.comp_id]
  exact eq_constAt_of_subsingleton (fun m l => ⟨fun a b => funext fun i => i.elim0⟩)
    (Tang.empty 0 0 0) (fun i => i.elim0)

/-- The identity of the space of framed tangles of `ℝ^0` with no box directions, as a point of
the space of pointed maps from this space to itself, for the empty tangle as chosen object: the
identity transformation, with the constant path at its restriction to the empty tangles. -/
noncomputable def idPoint :
    Δ[0] ⟶ pointedMapSpace (Tang.empty 0 0 0) (Tang 0 0 0) emptyObj :=
  hoPullback.lift (f := coherentNat.precomp (Tang.empty 0 0 0) (Tang 0 0 0))
    (g := (SSet.const (coherentNat.ofNatTrans
      (NUpleSimplicialSpace.constAt (IntN (0 + 0)) emptyObj)) : Δ[0] ⟶ _))
    (a := SSet.const (coherentNat.ofNatTrans (𝟙 (Tang 0 0 0)))) (b := 𝟙 Δ[0])
    (by rw [SSet.const_comp, coherentNat.precomp_ofNatTrans, empty_comp_id, Category.id_comp])

/-- The point `idPoint` of the space of pointed maps lies over the identity of the space of
framed tangles of `ℝ^0` with no box directions, and evaluation at the origin sends it to the
framed point. -/
theorem idPoint_evOrigin :
    idPoint ≫ pointedMapSpace.forget (Tang.empty 0 0 0) (Tang 0 0 0) emptyObj =
        SSet.const (coherentNat.ofNatTrans (𝟙 (Tang 0 0 0))) ∧
      idPoint ≫ evOrigin 0 0 (Tang 0 0 0) emptyObj ≫ kEnd.toCell 0 (Tang 0 0 0) emptyObj =
        SSet.const (Tang.point 0 0 0) := by
  have h0 : idPoint ≫ pointedMapSpace.forget (Tang.empty 0 0 0) (Tang 0 0 0) emptyObj =
      SSet.const (coherentNat.ofNatTrans (𝟙 (Tang 0 0 0))) :=
    hoPullback.lift_fst _
  refine ⟨h0, ?_⟩
  rw [evOrigin_toCell]
  exact PointedEvaluationSanity.evalAt_of_forget_eq _ _ _ (𝟙 (Tang 0 0 0)) _ h0 _ _

/-- The value of evaluation at the origin on the identity of the space of framed tangles of
`ℝ^0` with no box directions is not an empty tangle. -/
theorem idPoint_evOrigin_ne_empty
    (I : ((IntN (0 + 0)).obj (op (cellIndex (0 + 0) 0))) _⦋0⦌) :
    idPoint ≫ evOrigin 0 0 (Tang 0 0 0) emptyObj ≫ kEnd.toCell 0 (Tang 0 0 0) emptyObj ≠
      SSet.const (((Tang.empty 0 0 0).app (op (cellIndex (0 + 0) 0))).app (op ⦋0⦌) I) := by
  intro h
  have h3 := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
    (idPoint_evOrigin.2.symm.trans h)
  simp only [const_app_vertex] at h3
  exact point_ne_empty I h3

/-- The origin lies strictly between the intervals `J` in each of the `k` directions of the
cell: the first interval ends before `0` and the last begins after `0`. -/
abbrev OriginBetween (k n : ℕ)
    (J : ∀ a : Fin (k + n), IntSimplex (cellIndex (k + n) k a).len 0) : Prop :=
  ∀ a : Fin (k + n), (a : ℕ) < k → ∀ s, (J a).b 0 s < 0 ∧ 0 < (J a).a (Fin.last _) s

/-- The choice of the intervals of the framed point changes evaluation at the origin only by a
homotopy. Let `J` be intervals with the origin between them in the `k` directions of the cell,
and let `τ` be the framed point with the intervals `J`: its manifold is the part of the plane
`0 × 0 × ℝ^n` in the box spanned by `J`, with the constant framing at the base plane. The
underlying `k`-morphism of evaluation at the origin is homotopic to the evaluation of pointed
maps at `τ`. -/
theorem exists_homotopy_evOrigin_toCell (k n : ℕ) (C : NUpleSimplicialSpace.{0} (k + n))
    (x : C.Obj)
    (J : ∀ a : Fin (k + n), IntSimplex (cellIndex (k + n) k a).len 0)
    (hJ : OriginBetween k n J) :
    ∃ τ : TangSimplex 0 k n (fun a => (cellIndex (k + n) k a).len) 0,
      τ.I = J ∧
      τ.M = {y | y.1 = 0 ∧ (∀ b : Fin k, y.2.1 (Fin.castAdd n b) = 0) ∧ y.2 ∈ boxFamily J} ∧
      (∀ s y t, (τ.framing s).toFun y t = basePoint 0 k n) ∧
      Nonempty (SSet.Homotopy (evOrigin k n C x ≫ kEnd.toCell k C x)
        (pointedMapSpace.evalAt (Tang.empty 0 k n) C x (op (cellIndex (k + n) k)) τ)) := by
  obtain ⟨σ, hσ1, hσ0⟩ := Tang.exists_edge_point_pointOver 0 k n J hJ
  have H := coherentNat.evalAtHomotopy C (op (cellIndex (k + n) k)) σ
  rw [hσ1, hσ0] at H
  refine ⟨TangSimplex.pointOver 0 J (Tang.not_zero_mem_of_between J hJ), rfl, rfl,
    fun _ _ _ => rfl, ?_⟩
  rw [evOrigin_toCell]
  exact ⟨homotopyPrecomp _ H⟩

/-- For all `k` and `n` a pointed map out of the space of framed tangles tells the framed point
from every other cell. There are a map `f` from the space of framed tangles to some `C` and a
point `v` of the space of pointed maps, with underlying transformation `f`, such that the
underlying `k`-morphism of the value of evaluation at the origin at `v` is the image under `f`
of a cell `τ` exactly when `τ` is the framed point: the value is the image of the framed point,
and of no empty tangle and no other tangle. In the proof `C` is the space of framed tangles with
the empty tangles collapsed to one object, and `f` is the quotient map. -/
theorem exists_point_evOrigin_eq_iff_eq_point (k n : ℕ) :
    ∃ (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) (f : Tang 0 k n ⟶ C)
      (v : Δ[0] ⟶ pointedMapSpace (Tang.empty 0 k n) C x),
      v ≫ pointedMapSpace.forget (Tang.empty 0 k n) C x =
          SSet.const (coherentNat.ofNatTrans f) ∧
        ∀ τ : ((Tang 0 k n).obj (op (cellIndex (k + n) k))) _⦋0⦌,
          v ≫ evOrigin k n C x ≫ kEnd.toCell k C x =
              SSet.const ((f.app (op (cellIndex (k + n) k))).app (op ⦋0⦌) τ) ↔
            τ = Tang.point 0 k n := by
  obtain ⟨v, h1, h2⟩ := exists_point_evOrigin_of_strict k n _ _
    (collapseImage.π (Tang.empty 0 k n))
    (collapseImage.comp_π (Tang.empty 0 k n) fun _ => standardIntervals 0 0)
  refine ⟨_, _, _, v, h1, fun τ => ?_⟩
  rw [h2]
  constructor
  · intro h
    have h3 := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h
    simp only [const_app_vertex] at h3
    rcases (collapseImage.π_app_eq_iff _ _ _ _ _).1 h3 with h4 | ⟨⟨I, hI⟩, -⟩
    · exact h4.symm
    · exfalso
      have hM : (∅ : Set (Total 0 (k + n) 0)) = (Tang.point 0 k n).M :=
        congrArg (fun t : TangSimplex 0 k n _ 0 => t.M) hI
      exact (Tang.point_M_nonempty 0 k n).ne_empty hM.symm
  · rintro rfl
    rfl

end EvaluationSanity

end HigherTangle
