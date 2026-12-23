import Canon.Tangle.Higher.Tower
import Canon.HigherCat.LevelwiseHolim.Cone.Sanity
import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.HigherCat.CoherentMapComp
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.StrictModel
import Canon.Lemmas.HigherCat.UnderlyingEmKMonoidal
import Canon.Lemmas.Tangle.Higher.PointTransition
import Canon.Lemmas.Tangle.Higher.RestrictionValues
import Canon.Lemmas.Tangle.Higher.TowerPairs
import Canon.Lemmas.Tangle.Higher.TwoGaps
import Canon.Tangle.Higher.MonoidalFunctors.Sanity
import Canon.Tangle.Higher.ToBord.Sanity

/-!
# Tests for the tower of monoidal functors out of framed tangles

* The tower consists of the functor categories, its maps restrict along stabilisation, and the
  restrictions from framed bordisms commute with them and are the projections of the map to the
  homotopy limit.
* Restriction is natural in the target.
* The restriction of the identity of framed bordisms evaluates at the point to the bordism of the
  framed point, which is not empty.
* A transition carries that functor to one with the same value at the point, in every dimension and
  codimension, and so does each projection of the map to the homotopy limit.
* Evaluation at the point commutes with every transition, on the whole space of functors.
* The paths that connect the stages in the homotopy limit are constant, at every multi-index.
* At every level and on every tangle the restricted identity keeps intervals and points; it sends
  the point to the standard framing in the first cell and to nothing in the others.
* Counting points restricts to the numbers of points in the cells; two points in neighbouring
  gaps give a pair.  Functors into a commutative monoid send empty tangles to zero and unions to
  sums, and in `ℝ^0` they are determined by the value at the point (Example 4.4.5).
* The stages are told apart by their functors: into a `Γ`-set with one element at `⟨0⟩` and
  `⟨1⟩` the stage of `ℝ^0` has one functor, while that of `ℝ^1` can have two.
* Counting with different weights gives different components of the homotopy limit.
* For a symmetric monoidal category, as that of a commutative monoid, the stages map into
  `m`-monoidal deloopings with contractible units.
-/

namespace HigherTangle

namespace TowerSanity

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Bundle
  HigherBord HigherCat InfinityCat

variable {k : ℕ} (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)

/-- The terms of the tower. -/
theorem tower_obj :
    (Tang.functorTower k C).obj (op m) = Tang.monoidalFun m k (underlyingEm.pointed m C) :=
  rfl

/-- The maps of the tower restrict along stabilisation. -/
theorem tower_map :
    (Tang.functorTower k C).map (homOfLE (Nat.le_add_right m 1)).op =
      coherentHom.map ((𝟭 (Fin 2)).prod (insertIndex m k).op) (prod_insertIndex_comp_snd m k)
        (Tang.stabilisationPointed m k) (eqToHom (prod_insertIndex_comp_pointed m C)) :=
  Functor.ofOpSequence_map_homOfLE_succ _ m

/-- The restrictions commute with the tower. -/
theorem restriction_compatible :
    Tang.restriction (m + 1) C ≫ (Tang.functorTower k C).map (homOfLE (Nat.le_add_right m 1)).op =
      Tang.restriction m C := by
  rw [tower_map]
  exact restriction_comp_functorTransition m C

/-- Restriction is natural in the target: composing with a symmetric monoidal functor `φ` and
restricting is restricting and composing with its delooping. -/
theorem restriction_naturality (m : ℕ) {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} k}
    (φ : C ⟶ C') :
    coherentHom.map (F := Functor.uncurry.obj (PBordFrGamma k k)) (G := Functor.uncurry.obj C)
        (F' := Functor.uncurry.obj (PBordFrGamma k k)) (G' := Functor.uncurry.obj C')
        (P := CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ)
        (P' := CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ)
        (𝟭 _) rfl (𝟙 _) (Functor.uncurry.map φ) ≫ Tang.restriction m C' =
      Tang.restriction m C ≫
        coherentHom.map (F := arrowFunctor (Tang.empty 0 m k)) (G := underlyingEm.pointed m C)
          (F' := arrowFunctor (Tang.empty 0 m k)) (G' := underlyingEm.pointed m C')
          (P := CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙
            (tailIndex m k).op)
          (P' := CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙
            (tailIndex m k).op)
          (𝟭 _) rfl (𝟙 _)
          (Functor.whiskerLeft (arrowFunctor (deloopIndexUnit m k)) (Functor.uncurry.map φ)) := by
  refine (coherentHom.map_map _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (coherentHom.map_map _ _ _ _ _ _ _ _).symm)
  congr 1

/-- The projections of the map to the homotopy limit are the restrictions. -/
theorem toTowerLimit_π :
    Tang.toTowerLimit k C ≫ levelwiseHolim.π (Tang.functorTower k C) (op m) =
      Tang.restriction m C :=
  LevelwiseHolimConeSanity.lift_π _ _ _

/-- The value of a monoidal functor out of the tangles at a tangle of any level. -/
noncomputable abbrev valueAt {m k : ℕ} {G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (Z : (Tang.monoidalFun m k G).Obj) (K : (Fin (m + k) → SimplexCategory)ᵒᵖ)
    (x : ((Tang 0 m k).obj K) _⦋0⦌) : (G.obj ((1 : Fin 2), K)) _⦋0⦌ :=
  (coherentHom.evalAt
    (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
    (F := arrowFunctor (Tang.empty 0 m k)) (G := G) ((1 : Fin 2), K) x).app (op ⦋0⦌) Z

/-- The restriction of a strict functor takes at every tangle of every level, not only at the
point, its value at the tuple of bordisms of the pieces of the tangle. -/
theorem valueAt_restriction (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)
    (F : PBordFrGamma k k ⟶ C) (K : (Fin (m + k) → SimplexCategory)ᵒᵖ)
    (x : ((Tang 0 m k).obj K) _⦋0⦌) :
    valueAt (((Tang.restriction m C).app (op (zeroIndex k))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans F)) K x =
      ((Functor.uncurry.map F).app ((deloopIndex m k).obj K)).app (op ⦋0⦌)
        (((Tang.toBord m k).app K).app (op ⦋0⦌) x) :=
  (evalAt_restriction C F ((1 : Fin 2), K) x).trans
    (congrArg (fun g : (Tang 0 m k).obj K ⟶ (underlyingEm m (PBordFrGamma k k)).obj K =>
      ((Functor.uncurry.map F).app ((deloopIndex m k).obj K)).app (op ⦋0⦌) (g.app (op ⦋0⦌) x))
      (Tang.toBordPointed_app m k K).2)

/-- The restriction of a strict functor evaluates at the point to its value at the bordism of the
framed point. -/
theorem evalPoint_restriction (F : PBordFrGamma k k ⟶ C) :
    (Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m C)).app (op ⦋0⦌)
        (((Tang.restriction m C).app (op (zeroIndex k))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans F)) =
      ((Functor.uncurry.map F).app ((deloopIndex m k).obj (op (cellIndex (m + k) m)))).app
        (op ⦋0⦌) (((Tang.toBord m k).app (op (cellIndex (m + k) m))).app (op ⦋0⦌)
          (Tang.point 0 m k)) :=
  valueAt_restriction m C F _ (Tang.point 0 m k)

/-- The identity of framed bordisms restricts, for every `m` and `k`, to a functor whose value at
the point is not empty in any entry. -/
theorem evalPoint_restriction_id_entry_nonempty (m k : ℕ)
    (β : Fin (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))) :
    (((Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m (PBordFrGamma k k))).app (op ⦋0⦌)
        (((Tang.restriction m (PBordFrGamma k k)).app (op (zeroIndex k))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 _))) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))
        (fun j => ((tailIndex m k).obj (cellIndex (m + k) m) j).len) 0).1.2 β).Nonempty := by
  rw [evalPoint_restriction, CategoryTheory.Functor.map_id]
  refine ⟨(((0, fun _ => -2, ExtSimplex.vertex 0), (0, 0)),
      TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 0)),
    (ToBordSanity.tuple_tangPoint _ _).2 ⟨rfl, fun j => ?_, rfl, rfl⟩⟩
  constructor
  · change 4 * (((0 : Fin _) : ℕ) : ℝ) - 3 < -2
    norm_num
  · change -2 < 4 * (((Fin.last _ : Fin _) : ℕ) : ℝ) - 1
    have h : (0 : ℝ) ≤ (((Fin.last (cellIndex (m + k) m (Fin.natAdd m j)).len : Fin _) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith

/-- A transition carries the point to the point: the functor that `F` gives one stage higher has,
after the transition, the value of `F` at the bordism of the framed point. -/
theorem evalPoint_transition (F : PBordFrGamma k k ⟶ C) :
    (Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m C)).app (op ⦋0⦌)
        ((((Tang.functorTower k C).map (homOfLE (Nat.le_add_right m 1)).op).app
          (op (zeroIndex k))).app (op ⦋0⦌)
            (((Tang.restriction (m + 1) C).app (op (zeroIndex k))).app (op ⦋0⦌)
              (symmMonoidalFun.ofNatTrans F))) =
      ((Functor.uncurry.map F).app ((deloopIndex m k).obj (op (cellIndex (m + k) m)))).app
        (op ⦋0⦌) (((Tang.toBord m k).app (op (cellIndex (m + k) m))).app (op ⦋0⦌)
          (Tang.point 0 m k)) := by
  rw [← evalPoint_restriction m C F]
  exact congrArg _ (congrArg (fun f : symmMonoidalFun (PBordFrGamma k k) C ⟶
      Tang.monoidalFun m k (underlyingEm.pointed m C) =>
    (f.app (op (zeroIndex k))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F))
      (restriction_compatible m C))

/-- Evaluation at the point commutes with the transitions: whatever the functor out of the
tangles in `ℝ^(m+1) × ℝ^k`, after the transition it has the same value at the point, the point of
`ℝ^m` being sent by stabilisation to that of `ℝ^(m+1)`. -/
theorem evalPoint_comp_transition
    (h : (underlyingEm.pointed (m + 1) C).obj ((1 : Fin 2), op (cellIndex (m + 1 + k) (m + 1))) =
      (underlyingEm.pointed m C).obj ((1 : Fin 2), op (cellIndex (m + k) m))) :
    ((Tang.functorTower k C).map (homOfLE (Nat.le_add_right m 1)).op).app (op (zeroIndex k)) ≫
        Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m C) =
      Tang.monoidalFun.evalPoint (m + 1) k (underlyingEm.pointed (m + 1) C) ≫ eqToHom h := by
  rw [tower_map]
  exact functorTransition_evalPoint m C h

/-- The values at the point of neighbouring stages lie in the same space, so the hypothesis of
`evalPoint_comp_transition` holds. -/
theorem evalPoint_target :
    (underlyingEm.pointed (m + 1) C).obj ((1 : Fin 2), op (cellIndex (m + 1 + k) (m + 1))) =
      (underlyingEm.pointed m C).obj ((1 : Fin 2), op (cellIndex (m + k) m)) := by
  rw [← insertIndex_obj_cellIndex m]
  exact Functor.congr_obj (prod_insertIndex_comp_pointed m C)
    ((1 : Fin 2), op (cellIndex (m + k) m))

/-- The transition from the functors out of tangles in `ℝ^(m+1) × ℝ^k` to those in `ℝ^m × ℝ^k`
does not collapse: the identity still has a value at the point that is nowhere empty. -/
theorem evalPoint_transition_id_nonempty (m k : ℕ)
    (β : Fin (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))) :
    (((Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m (PBordFrGamma k k))).app (op ⦋0⦌)
        ((((Tang.functorTower k (PBordFrGamma k k)).map (homOfLE (Nat.le_add_right m 1)).op).app
          (op (zeroIndex k))).app (op ⦋0⦌)
            (((Tang.restriction (m + 1) (PBordFrGamma k k)).app (op (zeroIndex k))).app (op ⦋0⦌)
              (symmMonoidalFun.ofNatTrans (𝟙 _)))) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))
        (fun j => ((tailIndex m k).obj (cellIndex (m + k) m) j).len) 0).1.2 β).Nonempty := by
  rw [evalPoint_transition, ← evalPoint_restriction]
  exact evalPoint_restriction_id_entry_nonempty m k β

/-- The identity of framed bordisms, restricted, sends the point at any level to the tuple with
the cube of the standard framing `w ↦ w` in the cell whose gaps are all the first ones, and with
empty bordisms in the other cells.  So neither the order of the cells nor the sign of a framing is
changed by the restriction. -/
theorem mem_valueAt_restriction_id (m k : ℕ) (K : Fin (m + k) → SimplexCategory)
    (β : Fin (DeltaN.numCells ((headIndex m k).obj K)))
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k 0) :
    z ∈ (valueAt (((Tang.restriction m (PBordFrGamma k k)).app (op (zeroIndex k))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 _))) (op K)
          (TangSimplex.point 0 m k (fun i => (K i).len) 0) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k (DeltaN.numCells ((headIndex m k).obj K))
        (fun j => ((tailIndex m k).obj K j).len) 0).1.2 β ↔
      (∀ i, ((DeltaN.cellEquiv ((headIndex m k).obj K)).symm β i).val = 0) ∧
      z.1.1.1 = 0 ∧
      z.1.1.2 ∈ boxFamily (fun j : Fin k => standardIntervals (K (Fin.natAdd m j)).len 0) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) := by
  have h := valueAt_restriction m (PBordFrGamma k k) (𝟙 _) (op K)
    (TangSimplex.point 0 m k (fun i => (K i).len) 0)
  rw [CategoryTheory.Functor.map_id] at h
  exact (iff_of_eq (congrArg (fun v : StableStrTuple (EuclideanSpace ℝ (Fin k))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k (DeltaN.numCells ((headIndex m k).obj K))
    (fun j => ((tailIndex m k).obj K j).len) 0 => z ∈ v.1.2 β) h)).trans
    (Tang.mem_toBord_point β z)

/-- On every tangle of every level the restricted identity keeps the intervals of the last
directions and loses or adds no point: the bordisms lie under exactly the squashed tangle. -/
theorem support_valueAt_restriction_id (m k : ℕ) (K : Fin (m + k) → SimplexCategory)
    (σ : TangSimplex 0 m k (fun i => (K i).len) 0) :
    let v : StableStrTuple (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k
        (DeltaN.numCells ((headIndex m k).obj K)) (fun j => ((tailIndex m k).obj K j).len) 0 :=
      valueAt (((Tang.restriction m (PBordFrGamma k k)).app (op (zeroIndex k))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 _))) (op K) σ
    (∀ j, v.1.1 j = σ.I (Fin.natAdd m j)) ∧
      (⋃ β, GraphInf.support _ _ (v.1.2 β)) =
        (fun x : Total 0 (m + k) 0 => (squashTotal x).toInf) '' σ.M := by
  intro v
  have hv : v = ToBordSanity.tuple σ :=
    (valueAt_restriction m (PBordFrGamma k k) (𝟙 _) (op K) σ).trans
      (by rw [CategoryTheory.Functor.map_id]; rfl)
  rw [hv]
  refine ⟨fun j => rfl, Set.ext fun y => ⟨?_, ?_⟩⟩
  · intro hy
    obtain ⟨β, z, hz, rfl⟩ := Set.mem_iUnion.1 hy
    obtain ⟨x, u, hx, -, rfl⟩ := σ.mem_graphInf_framedPiece.1 hz
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨β, hβ⟩ := ToBordSanity.mem_support σ hx
    exact Set.mem_iUnion.2 ⟨β, hβ⟩

/-- The symmetric monoidal `(∞, 0)`-category of a commutative monoid. -/
noncomputable abbrev monoidObj (M : Type) [AddCommMonoid M] :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} 0 :=
  (gammaConst 0).obj (AddCommMonCat.of M)

/-- The symmetric monoidal functor that counts framed points with the weight `a`. -/
noncomputable abbrev countFun {M : Type} [AddCommMonoid M] (a : M) :
    PBordFrGamma 0 0 ⟶ monoidObj M :=
  PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) a

/-- Lurie's Example 4.4.5: tangles of dimension zero are finite configurations.  The functor that
counts points, restricted, sends a configuration to the tuple of the numbers of its points in the
cells, times the value `a` at a single point. -/
theorem valueAt_restriction_count {M : Type} [AddCommMonoid M] (a : M) (m : ℕ)
    (K : Fin (m + 0) → SimplexCategory) (σ : TangSimplex 0 m 0 (fun i => (K i).len) 0)
    (c : ∀ i, Fin (K (Fin.castAdd 0 i)).len) :
    (valueAt (((Tang.restriction m (monoidObj M)).app (op (zeroIndex 0))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (countFun a))) (op K) σ :
      Fin (DeltaN.numCells ((headIndex m 0).obj K)) → M)
        (DeltaN.cellEquiv ((headIndex m 0).obj K) c) =
      {x | x ∈ σ.piece c ∧ x.2.2 = ExtSimplex.vertex 0}.ncard • a := by
  exact (congrFun (valueAt_restriction m (monoidObj M) (countFun a) (op K) σ) _).trans
    (congrArg (· • a) (ncard_vertexPoints_toBord σ c))

/-- The two points lie in different cells, so the restriction of the functor that counts points
gives the pair `(a, a)`, one entry for each cell. -/
theorem valueAt_restriction_twoGaps {M : Type} [AddCommMonoid M] (a : M) :
    (valueAt (((Tang.restriction 1 (monoidObj M)).app (op (zeroIndex 0))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (countFun a))) (op (oneIndex 2)) twoGaps :
      Fin 2 → M) = fun _ => a := by
  funext β
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv ((headIndex 1 0).obj (oneIndex 2))).surjective β
  refine (valueAt_restriction_count a 1 (oneIndex 2) twoGaps c).trans ?_
  exact (congrArg (fun n : ℕ => n • a)
    ((congrArg Set.ncard (twoGaps_piece c)).trans (Set.ncard_singleton _))).trans (one_nsmul a)

/-- The levels of the deloopings of a monoid have only constant paths. -/
theorem hasConstantPaths_pointed (m : ℕ) (M : Type) [AddCommMonoid M]
    (d : Fin 2 × (Fin (m + 0) → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((underlyingEm.pointed m (monoidObj M)).obj d) :=
  hasConstantPaths_discrete _

/-- An object of any stage of the tower, into a commutative monoid, is a map of monoids and not
only a coherent family: it sends the empty configurations to zero. -/
theorem valueAt_empty {M : Type} [AddCommMonoid M] (m : ℕ)
    (Z : ((Tang.functorTower 0 (monoidObj M)).obj (op m)).Obj)
    (K : (Fin (m + 0) → SimplexCategory)ᵒᵖ) (I : ((IntN (m + 0)).obj K) _⦋0⦌) :
    (valueAt (G := underlyingEm.pointed m (monoidObj M)) Z K
        (((Tang.empty 0 m 0).app K).app (op ⦋0⦌) I) :
      Fin (DeltaN.numCells ((headIndex m 0).obj K.unop)) → M) = fun _ => 0 := by
  let f : ((0 : Fin 2), K) ⟶ ((1 : Fin 2), K) := (homOfLE (Fin.zero_le 1), 𝟙 K)
  have hf : ((arrowFunctor (Tang.empty 0 m 0)).map f).app (op ⦋0⦌) I =
      ((Tang.empty 0 m 0).app K).app (op ⦋0⦌) I := by
    change ((Tang 0 m 0).map (𝟙 K)).app (op ⦋0⦌) (((Tang.empty 0 m 0).app K).app (op ⦋0⦌) I) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  have h := Tang.monoidalFun_evalAt_map (underlyingEm.pointed m (monoidObj M)) f
    (hasConstantPaths_pointed m M _) I Z
  rw [hf] at h
  refine h.trans (funext fun β => ?_)
  exact Finset.sum_eq_zero (M := M) (s := (Finset.univ : Finset (Fin 0)))
    (f := fun b => if ((arrowFunctor (deloopIndexUnit m 0)).map f).1.hom.toFun b.succ = β.succ
      then b.elim0 else 0) fun b _ => b.elim0

/-- An object of the stage `m = 1` is monoidal: the value at the union of the parts of a
configuration in two neighbouring gaps is the sum of the values at the two parts. -/
theorem valueAt_union {M : Type} [AddCommMonoid M]
    (Z : ((Tang.functorTower 0 (monoidObj M)).obj (op 1)).Obj)
    (x : ((Tang 0 1 0).obj (op (oneIndex 2))) _⦋0⦌) :
    let v : Fin 3 → M := fun j =>
      (show Fin 1 → M from valueAt (G := underlyingEm.pointed 1 (monoidObj M)) Z (op (oneIndex 1))
        (((Tang 0 1 0).map
          (show oneIndex 1 ⟶ oneIndex 2 from fun _ => SimplexCategory.δ j).op).app (op ⦋0⦌) x)) 0
    v 1 = v 2 + v 0 := by
  intro v
  let u : Fin 2 → M := valueAt (G := underlyingEm.pointed 1 (monoidObj M)) Z (op (oneIndex 2)) x
  have h : ∀ j : Fin 3, v j = ∑ i : Fin 2,
      if (show Fin 2 from ((deloopIndex 1 0).map (show oneIndex 1 ⟶ oneIndex 2 from
        fun _ => SimplexCategory.δ j).op).1.hom.toFun i.succ) = 1
      then u i else 0 := fun j => by
    let g : ((1 : Fin 2), op (oneIndex 2)) ⟶ ((1 : Fin 2), op (oneIndex 1)) :=
      (𝟙 (1 : Fin 2), (show oneIndex 1 ⟶ oneIndex 2 from fun _ => SimplexCategory.δ j).op)
    have h1 := Tang.monoidalFun_evalAt_map (underlyingEm.pointed 1 (monoidObj M)) g
      (hasConstantPaths_pointed 1 M _) x Z
    exact congrFun (show (show Fin 1 → M from _) = (show Fin 1 → M from _) from h1) (0 : Fin 1)
  rw [h 1, h 2, h 0, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  let f : Fin 3 → Fin 2 → Prop := fun j i => (show Fin 2 from ((deloopIndex 1 0).map
    (show oneIndex 1 ⟶ oneIndex 2 from fun _ => SimplexCategory.δ j).op).1.hom.toFun i.succ) = 1
  have h10 : f 1 0 := rfl
  have h11 : f 1 1 := rfl
  have h20 : f 2 0 := rfl
  have h21 : ¬ f 2 1 := fun e => Fin.zero_ne_one e
  have h00 : ¬ f 0 0 := fun e => Fin.zero_ne_one e
  have h01 : f 0 1 := rfl
  rw [if_pos h10, if_pos h11, if_pos h20, if_neg h21, if_neg h00, if_pos h01, add_zero, zero_add]

/-- The value at the point of a restricted functor is unchanged by the transitions and is found at
every stage of the homotopy limit. -/
theorem evalPoint_toTowerLimit (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)
    (F : PBordFrGamma k k ⟶ C) :
    (Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m C)).app (op ⦋0⦌)
        (((levelwiseHolim.π (Tang.functorTower k C) (op m)).app (op (zeroIndex k))).app (op ⦋0⦌)
          (((Tang.toTowerLimit k C).app (op (zeroIndex k))).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans F))) =
      ((Functor.uncurry.map F).app ((deloopIndex m k).obj (op (cellIndex (m + k) m)))).app
        (op ⦋0⦌) (((Tang.toBord m k).app (op (cellIndex (m + k) m))).app (op ⦋0⦌)
          (Tang.point 0 m k)) := by
  have h := congrArg (fun f : symmMonoidalFun (PBordFrGamma k k) C ⟶
      Tang.monoidalFun m k (underlyingEm.pointed m C) =>
    (Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m C)).app (op ⦋0⦌)
      ((f.app (op (zeroIndex k))).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)))
      (toTowerLimit_π m C)
  exact h.trans (evalPoint_restriction m C F)

/-- The restricted identity gives the point its standard framing `w ↦ w`, with no change of
sign. -/
theorem mem_evalPoint_restriction_id (m k : ℕ)
    (β : Fin (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m))))
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k 0) :
    z ∈ (((Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m (PBordFrGamma k k))).app (op ⦋0⦌)
        (((Tang.restriction m (PBordFrGamma k k)).app (op (zeroIndex k))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 _))) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))
        (fun j => ((tailIndex m k).obj (cellIndex (m + k) m) j).len) 0).1.2 β) ↔
      z.1.1.1 = 0 ∧
      z.1.1.2 ∈ boxFamily
        (fun j : Fin k => standardIntervals (cellIndex (m + k) m (Fin.natAdd m j)).len 0) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) := by
  rw [evalPoint_restriction, CategoryTheory.Functor.map_id]
  exact ToBordSanity.tuple_tangPoint β z

/-- At every stage of the homotopy limit the identity gives the point its standard framing, with no
change of sign. -/
theorem mem_evalPoint_toTowerLimit_id (m k : ℕ)
    (β : Fin (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m))))
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k 0) :
    z ∈ (((Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m (PBordFrGamma k k))).app (op ⦋0⦌)
        (((levelwiseHolim.π (Tang.functorTower k (PBordFrGamma k k)) (op m)).app
          (op (zeroIndex k))).app (op ⦋0⦌)
            (((Tang.toTowerLimit k (PBordFrGamma k k)).app (op (zeroIndex k))).app (op ⦋0⦌)
              (symmMonoidalFun.ofNatTrans (𝟙 _)))) :
      StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        k k (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)))
        (fun j => ((tailIndex m k).obj (cellIndex (m + k) m) j).len) 0).1.2 β) ↔
      z.1.1.1 = 0 ∧
      z.1.1.2 ∈ boxFamily
        (fun j : Fin k => standardIntervals (cellIndex (m + k) m (Fin.natAdd m j)).len 0) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) := by
  rw [evalPoint_toTowerLimit, CategoryTheory.Functor.map_id]
  exact ToBordSanity.tuple_tangPoint β z

/-- The value at the point of a functor that counts points is the weight, at every stage of the
homotopy limit: every element of the monoid is the value of a compatible family. -/
theorem evalPoint_toTowerLimit_count {M : Type} [AddCommMonoid M] (a : M) (m : ℕ) :
    ((Tang.monoidalFun.evalPoint m 0 (underlyingEm.pointed m (monoidObj M))).app (op ⦋0⦌)
        (((levelwiseHolim.π (Tang.functorTower 0 (monoidObj M)) (op m)).app
          (op (zeroIndex 0))).app (op ⦋0⦌)
            (((Tang.toTowerLimit 0 (monoidObj M)).app (op (zeroIndex 0))).app (op ⦋0⦌)
              (symmMonoidalFun.ofNatTrans (countFun a)))) :
      Fin (DeltaN.numCells ((headIndex m 0).obj (cellIndex (m + 0) m))) → M) = fun _ => a := by
  refine (evalPoint_toTowerLimit m (monoidObj M) (countFun a)).trans (funext fun β => ?_)
  have h : GraphInf.vertexPoints ((((Tang.toBord m 0).app (op (cellIndex (m + 0) m))).app
      (op ⦋0⦌) (Tang.point 0 m 0) :
    StableStrTuple (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
      0 0 (DeltaN.numCells ((headIndex m 0).obj (cellIndex (m + 0) m)))
      (fun j => ((tailIndex m 0).obj (cellIndex (m + 0) m) j).len) 0).1.2 β) =
      {((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0)} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact Prod.ext ((Tang.mem_toBord_tangPoint β z).1 hz).1
        (Prod.ext (Subsingleton.elim _ _) hy)
    · rintro rfl
      exact ⟨⟨((((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0), (0, 0)),
          TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 0)),
        (Tang.mem_toBord_tangPoint β _).2 ⟨rfl, fun i => i.elim0, rfl, rfl⟩, rfl⟩, rfl⟩
  exact (congrArg (fun n : ℕ => n • a)
    ((congrArg Set.ncard h).trans (Set.ncard_singleton _))).trans (one_nsmul a)

/-- The map to the homotopy limit does not collapse: functors that count points with different
weights land in different components. -/
theorem toTowerLimit_count_injective {M : Type} [AddCommMonoid M] (a b : M)
    (h : SSet.π₀.mk (((Tang.toTowerLimit 0 (monoidObj M)).app (op (zeroIndex 0))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (countFun a))) =
        SSet.π₀.mk (((Tang.toTowerLimit 0 (monoidObj M)).app (op (zeroIndex 0))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (countFun b)))) :
    a = b := by
  let f : (levelwiseHolim (Tang.functorTower 0 (monoidObj M))).obj (op (zeroIndex 0)) ⟶
      discrete.obj (Fin (DeltaN.numCells ((headIndex 0 0).obj (cellIndex (0 + 0) 0))) → M) :=
    (levelwiseHolim.π (Tang.functorTower 0 (monoidObj M)) (op 0)).app (op (zeroIndex 0)) ≫
      Tang.monoidalFun.evalPoint 0 0 (underlyingEm.pointed 0 (monoidObj M))
  have h' := congrArg (SSet.π₀.lift
    (fun y => (f.app (op ⦋0⦌) y :
      Fin (DeltaN.numCells ((headIndex 0 0).obj (cellIndex (0 + 0) 0))) → M))
    fun x₀ x₁ E => (E.map f).src_eq.symm.trans (E.map f).tgt_eq) h
  have ha := congrFun (evalPoint_toTowerLimit_count a 0)
    (DeltaN.cellEquiv _ fun i => i.elim0)
  have hb := congrFun (evalPoint_toTowerLimit_count b 0)
    (DeltaN.cellEquiv _ fun i => i.elim0)
  exact ha.symm.trans ((congrFun h' _).trans hb)

/-- For a symmetric monoidal `(∞, k)`-category every stage is the category of monoidal functors
into an `E_m`-monoidal one: the delooping is weakly equivalent to an `m`-monoidal one and its unit
starts at contractible levels. -/
theorem tower_stage_isKMonoidal (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)
    (hC : IsSymmetricMonoidalComplete C) :
    (Tang.functorTower k C).obj (op m) = Tang.monoidalFun m k (underlyingEm.pointed m C) ∧
      (∃ (X : NUpleSimplicialSpace.{0} (m + k)) (φ : underlyingEm m C ⟶ X),
        (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal m 0 X) ∧
      (∀ K, (underlyingEm.pointed m C).obj ((1 : Fin 2), K) = (underlyingEm m C).obj K) ∧
      ∀ K, IsWeakEquivalence (toUnit ((underlyingEm.pointed m C).obj ((0 : Fin 2), K))) :=
  ⟨rfl, exists_isKMonoidal_of_isHybrid ((Nat.zero_add m).symm ▸ underlyingEm.isHybrid m hC)
    fun j hj => underlyingEm.isJConnected hC.1 (by omega), fun _ => rfl,
    fun _ => hC.1.isWeakEquivalence_toUnit_obj_zero _⟩

/-- A commutative monoid is such a category, and its delooping is `m`-monoidal itself. -/
theorem tower_stage_isKMonoidal_monoid (m : ℕ) (M : Type) [AddCommMonoid M] :
    IsKMonoidal m 0 (underlyingEm m (monoidObj M)) :=
  underlyingEm.isKMonoidal m (isSymmetricMonoidalComplete_gammaConst 0 M)

/-- Example 4.4.5 for `k = n = 0`: a configuration in `ℝ^0` is empty or the point, so a monoidal
functor into a monoid is determined by its value at the point. -/
theorem valueAt_stage_zero_ext {M : Type} [AddCommMonoid M]
    (Z Z' : ((Tang.functorTower 0 (monoidObj M)).obj (op 0)).Obj)
    (h : (Tang.monoidalFun.evalPoint 0 0 (underlyingEm.pointed 0 (monoidObj M))).app (op ⦋0⦌) Z =
      (Tang.monoidalFun.evalPoint 0 0 (underlyingEm.pointed 0 (monoidObj M))).app (op ⦋0⦌) Z')
    (x : ((Tang 0 0 0).obj (op (cellIndex (0 + 0) 0))) _⦋0⦌) :
    valueAt (G := underlyingEm.pointed 0 (monoidObj M)) Z (op (cellIndex (0 + 0) 0)) x =
      valueAt (G := underlyingEm.pointed 0 (monoidObj M)) Z' (op (cellIndex (0 + 0) 0)) x := by
  let σ : TangSimplex 0 0 0 (fun i => (cellIndex (0 + 0) 0 i).len) 0 := x
  rcases Set.eq_empty_or_nonempty (fibre σ.M (ExtSimplex.vertex 0)) with he | ⟨v, hv⟩
  · let I : ((IntN (0 + 0)).obj (op (cellIndex (0 + 0) 0))) _⦋0⦌ := σ.I
    have e : x = ((Tang.empty 0 0 0).app (op (cellIndex (0 + 0) 0))).app (op ⦋0⦌) I :=
      TangSimplex.eq_of_fibre_eq (τ := TangSimplex.empty 0 σ.I)
        (he.trans (Set.eq_empty_iff_forall_notMem.2 fun w hw => hw.elim).symm)
    rw [e]
    exact (valueAt_empty (M := M) 0 Z (op (cellIndex (0 + 0) 0)) I).trans
      (valueAt_empty (M := M) 0 Z' (op (cellIndex (0 + 0) 0)) I).symm
  · have e : x = Tang.point 0 0 0 :=
      TangSimplex.eq_of_fibre_eq (τ := TangSimplex.point 0 0 0 _ 0) (Set.ext fun w => by
        have hw : w = v := by
          ext i
          rcases i with i | i <;> exact i.elim0
        subst hw
        exact ⟨fun _ => ⟨Subsingleton.elim _ _, fun b => b.elim0, fun i => i.elim0⟩, fun _ => hv⟩)
    rw [e]
    exact h

/-- Example 4.4.5 for the stage `m = 0`: the configurations in `ℝ^0` are the empty one and the
point, so into a `Γ`-set with one element at `⟨0⟩` and at `⟨1⟩` this stage has one functor. -/
theorem stage_zero_subsingleton (S : SegalGamma ⥤ Type)
    (hS : ∀ n : ℕ, n ≤ 1 → Subsingleton (S.obj n)) :
    Subsingleton ((Tang.functorTower 0 (PairTargets.setGamma S)).obj (op 0)).Obj :=
  PairTargets.subsingleton_stageZero S hS

/-- Example 4.4.5 for the stage `m = 1`: configurations in `ℝ^1` see pairs, so this stage has two
functors into a `Γ`-set with one element at `⟨0⟩` and `⟨1⟩` that tells pairs apart. -/
theorem stage_one_not_subsingleton :
    ¬ Subsingleton ((Tang.functorTower 0 PairTargets.pairGamma).obj (op 1)).Obj :=
  PairTargets.not_subsingleton_stageOne

/-- The connecting paths are constant at every level: between two stages the cell of the homotopy
limit that a cell of functors of any multi-index gives has the constant path at its restriction. -/
theorem toTowerLimit_edge_cell (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)
    (K : (Fin k → SimplexCategory)ᵒᵖ)
    (Z : ((symmMonoidalFun (PBordFrGamma k k) C).obj K) _⦋0⦌) :
    coherentNat.edge (((Tang.toTowerLimit k C).app K).app (op ⦋0⦌) Z)
        (homOfLE (Nat.le_add_right m 1)).op PUnit.unit =
      SSet.const (((Tang.restriction m C).app K).app (op ⦋0⦌) Z) := by
  ext q a
  rfl

end TowerSanity

end HigherTangle
