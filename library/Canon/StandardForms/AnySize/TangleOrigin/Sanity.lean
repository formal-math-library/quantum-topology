import Canon.StandardForms.AnySize.TangleOrigin
import Canon.Tangle.Higher.Evaluation.Sanity
import Canon.Tangle.Higher.MonoidalFunctors.Sanity

/-!
# Tests for evaluation at the origin, for targets of any size

* The value of a pointed functor at the origin has the value of the functor at the lifted framed
  point as its underlying `k`-morphism; a map constant at `x` on the empty tangles goes to the image
  of the framed point, and the constant map to the `k`-fold identity of `x`.
* A pointed functor to the tangles with the empty ones collapsed tells the framed point from every
  other cell.
* Counting points is a pointed functor on the tangles of dimension zero with the delooping of a
  commutative monoid as target, and its value at the origin is the weight of a point.
* Evaluation is natural in the target, and other intervals around the origin give a homotopic map.
* In the lowest universe it is evaluation of the small tangles, through an isomorphism.
-/

namespace StandardForms.AnySize

namespace TangleOriginSanity

universe w

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherTangle InfinityCat
  PointedEvaluationSanity

/-- The inclusion of the empty tangles into the framed tangles, in the universe `w`. -/
noncomputable abbrev liftedEmpty (k n : ℕ) :
    IntN (k + n) ⋙ SSet.uliftFunctor.{w, 0} ⟶ Tang 0 k n ⋙ SSet.uliftFunctor.{w, 0} :=
  Functor.whiskerRight (Tang.empty 0 k n) SSet.uliftFunctor.{w, 0}

section Cell

variable {N k : ℕ} {A₀ A : NUpleSimplicialSpace.{w} N} {j : A₀ ⟶ A}

/-- The classifying map of a `k`-morphism takes the identity multi-simplex of the cell to it. -/
theorem desc_app_id (c : (A.obj (op (cellIndex N k))) _⦋0⦌) :
    ((representable.desc c).app (op (cellIndex N k))).app (op ⦋0⦌) (ULift.up (𝟙 (cellIndex N k)))
        = c :=
  (PointedSanity.desc_app_vertex c _ _).trans
    (congrArg (fun f => f.app (op ⦋0⦌) c) (A.map_id (op (cellIndex N k))))

/-- Restriction of pointed maps along the classifying map of a `k`-morphism `a` whose boundary lies
in the base gives `k`-endomorphisms with the value at `a` as underlying `k`-morphism. -/
theorem map_desc_toCell (a : (A.obj (op (cellIndex N k))) _⦋0⦌)
    (b : representableBoundary.{w} (cellIndex N k) ⟶ A₀)
    (h : representableBoundaryι.{w} (cellIndex N k) ≫ representable.desc a = b ≫ j)
    (C : NUpleSimplicialSpace.{w} N) (x : C.Obj) :
    pointedMapSpace.map b (representable.desc a) h C x ≫ kEnd.toCell k C x =
      pointedMapSpace.evalAt j C x (op (cellIndex N k)) a :=
  (map_evalAt b (representable.desc a) h C x (op (cellIndex N k))
    (ULift.up (𝟙 (cellIndex N k)))).trans
      (congrArg (pointedMapSpace.evalAt j C x (op (cellIndex N k))) (desc_app_id a))

end Cell

/-- The underlying `k`-morphism of the value of a pointed map at the origin is its value at the
lifted framed point. -/
theorem liftedEvOrigin_toCell (k n : ℕ) (C : NUpleSimplicialSpace.{w} (k + n)) (x : C.Obj) :
    liftedEvOrigin k n C x ≫ kEnd.toCell k C x =
      pointedMapSpace.evalAt (liftedEmpty k n) C x (op (cellIndex (k + n) k))
        (ULift.up (Tang.point 0 k n)) :=
  map_desc_toCell (A := Tang 0 k n ⋙ SSet.uliftFunctor.{w, 0}) _ _ _ C x

/-- A map `f` out of the lifted tangles that is constant at `x` on the empty tangles is a pointed
map, and its value at the origin is a `k`-endomorphism of `x` whose underlying `k`-morphism is the
image under `f` of the lifted framed point. -/
theorem exists_point_liftedEvOrigin_of_strict (k n : ℕ) (C : NUpleSimplicialSpace.{w} (k + n))
    (x : C.Obj) (f : Tang 0 k n ⋙ SSet.uliftFunctor.{w, 0} ⟶ C)
    (hf : liftedEmpty k n ≫ f = NUpleSimplicialSpace.constAt _ x) :
    ∃ v : Δ[0] ⟶ pointedMapSpace (liftedEmpty k n) C x,
      v ≫ pointedMapSpace.forget (liftedEmpty k n) C x =
          SSet.const (coherentNat.ofNatTrans f) ∧
        v ≫ liftedEvOrigin k n C x ≫ kEnd.toCell k C x =
          SSet.const ((f.app (op (cellIndex (k + n) k))).app (op ⦋0⦌)
            (ULift.up (Tang.point 0 k n))) := by
  obtain ⟨v, h1, h2⟩ := exists_point_evalAt_of_strict (liftedEmpty k n) C x f hf
    (op (cellIndex (k + n) k)) (ULift.up (Tang.point 0 k n))
  exact ⟨v, h1, (congrArg (v ≫ ·) (liftedEvOrigin_toCell k n C x)).trans h2⟩

/-- The constant map at `x` goes to the `k`-fold identity of `x`. -/
theorem exists_point_liftedEvOrigin_constAt (k n : ℕ) (C : NUpleSimplicialSpace.{w} (k + n))
    (x : C.Obj) :
    ∃ v : Δ[0] ⟶ pointedMapSpace (liftedEmpty k n) C x,
      v ≫ pointedMapSpace.forget (liftedEmpty k n) C x =
          SSet.const (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt _ x)) ∧
        v ≫ liftedEvOrigin k n C x ≫ kEnd.toCell k C x =
          SSet.const ((C.map (toZero (cellIndex (k + n) k)).op).app (op ⦋0⦌) x) := by
  obtain ⟨v, h1, h2⟩ := exists_point_evalAt_constAt (liftedEmpty k n) C x
    (op (cellIndex (k + n) k)) (ULift.up (Tang.point 0 k n))
  exact ⟨v, h1, (congrArg (v ≫ ·) (liftedEvOrigin_toCell k n C x)).trans h2⟩

/-- Evaluation at the origin is natural in the target. -/
theorem pointedPostcomp_liftedEvOrigin (k n : ℕ) {C C' : NUpleSimplicialSpace.{w} (k + n)}
    (g : C ⟶ C') (x : C.Obj) :
    pointedPostcomp (liftedEmpty k n) g x ≫ liftedEvOrigin k n C' _ =
      liftedEvOrigin k n C x ≫
        pointedPostcomp (representableBoundaryι (cellIndex (k + n) k)) g x := by
  unfold liftedEvOrigin pointedMapSpace.map pointedPostcomp
  rw [hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ (coherentNat.precomp_postcomp _ g) rfl
    (coherentNat.precomp_postcomp _ g)

/-- For all `k` and `n` and in every universe a pointed map out of the lifted tangles tells the
framed point from every other cell: it takes the value of the map at the origin on the framed point
alone. It collapses the empty tangles to one object. -/
theorem exists_point_liftedEvOrigin_eq_iff_eq_point (k n : ℕ) :
    ∃ (C : NUpleSimplicialSpace.{w} (k + n)) (x : C.Obj)
      (f : Tang 0 k n ⋙ SSet.uliftFunctor.{w, 0} ⟶ C)
      (v : Δ[0] ⟶ pointedMapSpace (liftedEmpty k n) C x),
      v ≫ pointedMapSpace.forget (liftedEmpty k n) C x =
          SSet.const (coherentNat.ofNatTrans f) ∧
        ∀ τ : ((Tang 0 k n).obj (op (cellIndex (k + n) k))) _⦋0⦌,
          v ≫ liftedEvOrigin k n C x ≫ kEnd.toCell k C x =
              SSet.const ((f.app (op (cellIndex (k + n) k))).app (op ⦋0⦌) (ULift.up τ)) ↔
            τ = Tang.point 0 k n := by
  obtain ⟨v, h1, h2⟩ := exists_point_liftedEvOrigin_of_strict k n _ _
    (collapseImage.π (liftedEmpty k n))
    (collapseImage.comp_π (liftedEmpty k n) (ULift.up fun _ => standardIntervals 0 0))
  refine ⟨_, _, _, v, h1, fun τ => ?_⟩
  rw [h2]
  constructor
  · intro h
    have h3 := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h
    simp only [HigherCat.const_app_vertex] at h3
    rcases (collapseImage.π_app_eq_iff _ _ _ _ _).1 h3 with h4 | ⟨⟨I, hI⟩, -⟩
    · exact (congrArg ULift.down h4).symm
    · exfalso
      have hM : (∅ : Set (Total 0 (k + n) 0)) = (Tang.point 0 k n).M :=
        congrArg (fun t : ULift.{w} (TangSimplex 0 k n _ 0) => t.down.M) hI
      exact (Tang.point_M_nonempty 0 k n).ne_empty hM.symm
  · rintro rfl
    rfl

/-- The choice of the intervals of the framed point changes evaluation at the origin by a homotopy
alone: for all intervals `J` around the origin in the `k` directions of the cell, the underlying
`k`-morphism of the value at the origin is homotopic to the value at the framed point with the
intervals `J`. -/
theorem exists_homotopy_liftedEvOrigin_toCell (k n : ℕ) (C : NUpleSimplicialSpace.{w} (k + n))
    (x : C.Obj) (J : ∀ a : Fin (k + n), IntSimplex (cellIndex (k + n) k a).len 0)
    (hJ : EvaluationSanity.OriginBetween k n J) :
    ∃ τ : TangSimplex 0 k n (fun a => (cellIndex (k + n) k a).len) 0,
      τ.I = J ∧
      τ.M = {y | y.1 = 0 ∧ (∀ b : Fin k, y.2.1 (Fin.castAdd n b) = 0) ∧ y.2 ∈ boxFamily J} ∧
      (∀ s y t, (τ.framing s).toFun y t = basePoint 0 k n) ∧
      Nonempty (SSet.Homotopy (liftedEvOrigin k n C x ≫ kEnd.toCell k C x)
        (pointedMapSpace.evalAt (liftedEmpty k n) C x (op (cellIndex (k + n) k))
          (ULift.up τ))) := by
  obtain ⟨σ, hσ1, hσ0⟩ := Tang.exists_edge_point_pointOver 0 k n J hJ
  have H := coherentNat.evalAtHomotopy (F := Tang 0 k n ⋙ SSet.uliftFunctor.{w, 0}) C
    (op (cellIndex (k + n) k)) (ULift.up σ)
  refine ⟨TangSimplex.pointOver 0 J (Tang.not_zero_mem_of_between J hJ), rfl, rfl,
    fun _ _ _ => rfl, ?_⟩
  rw [liftedEvOrigin_toCell, ← hσ1, ← hσ0]
  exact ⟨homotopyPrecomp _ H⟩

/-- Counting the points of a tangle of dimension zero, each with the weight `c` in a commutative
monoid: a map to the `k`-fold delooping of the monoid that is constant at the unit on the empty
tangles and takes the value `c` at the framed point. -/
theorem exists_countPoints (k : ℕ) (M : Type) [AddCommMonoid M] (c : M) :
    ∃ f : Tang 0 k 0 ⟶ underlyingEm k ((gammaConst 0).obj (AddCommMonCat.of M)),
      Tang.empty 0 k 0 ≫ f =
          NUpleSimplicialSpace.constAt (IntN (k + 0)) (MonoidalFunctorsSanity.zeroObj k M) ∧
        ((f.app (op (cellIndex (k + 0) k))).app (op ⦋0⦌) (Tang.point 0 k 0) :
          Fin (DeltaN.numCells ((headIndex k 0).obj (cellIndex (k + 0) k))) → M) = fun _ => c := by
  let C := (gammaConst 0).obj (AddCommMonCat.of M)
  let F : PBordFrGamma 0 0 ⟶ C := PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) c
  refine ⟨Tang.toBord k 0 ≫ Functor.whiskerLeft (deloopIndex k 0) (Functor.uncurry.map F), ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (empty_comp_toBord k 0)).trans ?_)
    ext K L I : 6
    funext β
    let p := ((intsToBord k 0).app K).app L I
    refine Eq.trans (b := (0 : M)) ?_ ?_
    · refine (congrArg (· • c) ((StableStrTuple.ncard_vertexPoints_reindex _ _ β).trans
        (StableStrTuple.ncard_vertexPoints_gamma
        ((deloopIndexUnit k 0).app K).1.hom.toFun p β))).trans ?_
      exact (congrArg (· • c) (Finset.sum_eq_zero fun b _ => b.elim0)).trans (zero_smul _ _)
    · exact (Finset.sum_eq_zero (f := fun b : Fin _ =>
          if ((deloopIndex k 0).map (toZero K.unop).op).1.hom.toFun b.succ = β.succ then (0 : M)
          else 0) (s := Finset.univ) fun b _ => ite_self _).symm
  · funext β
    have h : GraphInf.vertexPoints ((((Tang.toBord k 0).app (op (cellIndex (k + 0) k))).app
        (op ⦋0⦌) (Tang.point 0 k 0) :
      StableStrTuple (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
        0 0 (DeltaN.numCells ((headIndex k 0).obj (cellIndex (k + 0) k)))
        (fun j => ((tailIndex k 0).obj (cellIndex (k + 0) k) j).len) 0).1.2 β) =
        {((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0)} := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hy⟩
        obtain ⟨h1, -, -, -⟩ := (Tang.mem_toBord_tangPoint β z).1 hz
        exact Prod.ext h1 (Prod.ext (Subsingleton.elim _ _) hy)
      · rintro rfl
        exact ⟨⟨((((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0), (0, 0)),
            Bundle.TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 0)),
          (Tang.mem_toBord_tangPoint β _).2 ⟨rfl, fun i => i.elim0, rfl, rfl⟩, rfl⟩, rfl⟩
    exact (congrArg (fun n : ℕ => n • c)
      ((congrArg Set.ncard h).trans (Set.ncard_singleton _))).trans (one_smul ℕ c)

/-- **Counting points.** In every universe each element `c` of a commutative monoid is the value at
the origin of a pointed functor on the tangles of dimension zero in `ℝ^k`: the functor to the
`k`-fold delooping of the monoid that counts the points of a tangle with the weight `c`. -/
theorem exists_point_liftedEvOrigin_countPoints (k : ℕ) (M : Type) [AddCommMonoid M] (c : M) :
    ∃ v : Δ[0] ⟶ pointedMapSpace (liftedEmpty.{w} k 0)
        (underlyingEm k ((gammaConst 0).obj (AddCommMonCat.of M)) ⋙ SSet.uliftFunctor.{w, 0})
        (ULift.up (MonoidalFunctorsSanity.zeroObj k M)),
      v ≫ liftedEvOrigin k 0 _ _ ≫ kEnd.toCell k _ _ =
        SSet.const (ULift.up fun _ : Fin (DeltaN.numCells ((headIndex k 0).obj
          (cellIndex (k + 0) k))) => c) := by
  obtain ⟨f, hf, hc⟩ := exists_countPoints k M c
  obtain ⟨v, -, hv⟩ := exists_point_liftedEvOrigin_of_strict k 0
    (underlyingEm k ((gammaConst 0).obj (AddCommMonCat.of M)) ⋙ SSet.uliftFunctor.{w, 0})
    (ULift.up (MonoidalFunctorsSanity.zeroObj k M))
    (Functor.whiskerRight f SSet.uliftFunctor.{w, 0})
    (congrArg (fun g => Functor.whiskerRight g SSet.uliftFunctor.{w, 0}) hf)
  exact ⟨v, hv.trans (congrArg SSet.const (congrArg ULift.up hc))⟩

section LowestUniverse

variable {N : ℕ} {A₀ A : NUpleSimplicialSpace.{0} N}

/-- In the lowest universe the lift of an `N`-uple simplicial space is isomorphic to it. -/
def upIso (A : NUpleSimplicialSpace.{0} N) : A ≅ A ⋙ SSet.uliftFunctor.{0, 0} :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Equiv.ulift.symm.toIso) fun _ => rfl)
    fun _ => rfl

/-- The isomorphism with the lift is natural. -/
theorem comp_upIso_hom (j : A₀ ⟶ A) :
    j ≫ (upIso A).hom = (upIso A₀).hom ≫ Functor.whiskerRight j SSet.uliftFunctor.{0, 0} :=
  rfl

/-- The inverse of the isomorphism with the lift is natural. -/
theorem comp_upIso_inv (j : A₀ ⟶ A) :
    Functor.whiskerRight j SSet.uliftFunctor.{0, 0} ≫ (upIso A).inv = (upIso A₀).inv ≫ j :=
  rfl

/-- In the lowest universe the pointed maps out of a lifted space, as pointed maps out of the small
one. -/
noncomputable def compare (j : A₀ ⟶ A) (C : NUpleSimplicialSpace.{0} N) (x : C.Obj) :
    pointedMapSpace (Functor.whiskerRight j SSet.uliftFunctor.{0, 0}) C x ⟶ pointedMapSpace j C x :=
  pointedMapSpace.map (upIso A₀).hom (upIso A).hom (comp_upIso_hom j) C x

/-- In the lowest universe the pointed maps out of a lifted space are those out of the small
one. -/
theorem isIso_compare (j : A₀ ⟶ A) (C : NUpleSimplicialSpace.{0} N) (x : C.Obj) :
    IsIso (compare j C x) :=
  ⟨pointedMapSpace.map (upIso A₀).inv (upIso A).inv (comp_upIso_inv j) C x, by
    unfold compare
    constructor <;> rw [pointedMapSpace.map_comp] <;>
      simp only [Iso.inv_hom_id, Iso.hom_inv_id, pointedMapSpace.map_id]⟩

/-- In the lowest universe the value of a functor on the lifted tangles at the origin is that of the
functor on the small tangles. -/
theorem compare_evOrigin (k n : ℕ) (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) :
    compare (Tang.empty 0 k n) C x ≫ evOrigin k n C x = liftedEvOrigin k n C x :=
  pointedMapSpace.map_comp _ _ _ _ _ _ C x

end LowestUniverse

end TangleOriginSanity

end StandardForms.AnySize
