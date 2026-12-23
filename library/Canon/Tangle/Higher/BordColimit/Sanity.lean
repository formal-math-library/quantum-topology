import Canon.Tangle.Higher.BordColimit
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceLevels
import Canon.Lemmas.Tangle.Higher.Configuration
import Canon.Lemmas.Tangle.Higher.Juxtapose
import Canon.Lemmas.Tangle.Higher.PointStabilisation
import Canon.Lemmas.Tangle.Higher.ToBordSheets
import Canon.Tangle.Higher.ToBord.Sanity

/-!
# Tests for the direct limit of the framed tangle categories

* The terms of the sequence are the levels `(1, …, 1, •)` of the delooped tangles, and on the
  term of codimension `m` the map from the colimit forgets the embedding.
* The framed point and the empty tangle of codimension `0` go to different bordisms; the point
  goes to the cube with its standard framing.
* The maps place a tangle in the hyperplane of vanishing last coordinate of `ℝ^(m+1)`, and no
  two sets of points get the same image.
* The framed points of all stages are identified, and so are the empty tangles; point and empty
  tangle are two different objects of the colimit.
* For `k = 0` the objects are finite configurations of points of `ℝ^m`, every finite
  configuration in the open cube occurs, and the maps append the coordinate `0`.
* The sequence starts in `ℝ^0`, where for `k = 0` there are at most two objects.
* A tangle of the stage `m` lies strictly between the two intervals in each of the `m`
  directions, so none of its ends is on a face of the disk.
* The map from the colimit is a weak homotopy equivalence at every level.
* The bordism under any tangle of any stage has the intervals of the last `k` directions and, as
  manifold, the tangle with its first `m` coordinates squashed; over parallel sheets it carries the
  standard framing, and for `k = 0` every number of points occurs.
* Tangles placed side by side go, under the maps of the sequence, to tangles placed side by side
  and, under the map from the colimit, to the union of the two bordisms with their framings.
-/

namespace HigherTangle

namespace BordColimitSanity

open CategoryTheory Simplicial Opposite Limits Bundle HigherBord HigherCat InfinityCat

variable (m k : ℕ)

/-- The terms of the sequence. -/
theorem sequence_obj (b : Fin k → SimplexCategory) :
    ((Tang.stabilisationSequence k).obj m).obj (op b) =
      (Tang 0 m k).obj (op ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b)) :=
  rfl

/-- The maps of the sequence are stabilisation. -/
theorem sequence_map :
    (Tang.stabilisationSequence k).map (homOfLE (Nat.le_add_right m 1)) =
      underlyingStabilisation m k :=
  Functor.ofSequence_map_homOfLE_succ _ m

/-- On the term of codimension `m` the map from the colimit forgets the embedding. -/
theorem ι_colimitToBord :
    colimit.ι (Tang.stabilisationSequence k) m ≫ Tang.colimitToBord k =
      Functor.whiskerLeft (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).op (Tang.toBord m k) ≫
        eqToHom (prependIndex_comp_underlyingEm (PBordFrGamma k k) m) :=
  colimit.ι_desc _ _

/-- The map from the colimit separates the framed point from the empty tangle. -/
theorem colimitToBord_point_ne_empty (b : Fin k → SimplexCategory) (hb : ∀ j, b j = ⦋0⦌) :
    ((colimit.ι (Tang.stabilisationSequence k) 0 ≫ Tang.colimitToBord k).app (op b)).app (op ⦋0⦌)
        (TangSimplex.point 0 0 k
          (fun i => ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).obj b i).len) 0) ≠
      ((colimit.ι (Tang.stabilisationSequence k) 0 ≫ Tang.colimitToBord k).app (op b)).app (op ⦋0⦌)
        (TangSimplex.empty 0
          (k := fun i => ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).obj b i).len)
          fun _ => standardIntervals _ 0) := by
  let K := (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).obj b
  have hK : ∀ i, K i = ⦋0⦌ := fun i => by
    induction i using Fin.addCases with
    | left i => exact i.elim0
    | right j => exact (congrArg (fun F : (Fin k → SimplexCategory) ⥤ SimplexCategory => F.obj b)
      (Fin.addCases_right j)).trans (hb j)
  rw [ι_colimitToBord, NatTrans.comp_app]
  intro h
  have h' := ((Functor.mapIso ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌))
    ((eqToIso (prependIndex_comp_underlyingEm (PBordFrGamma k k) 0)).app (op b))).toEquiv).injective
      (a₁ := ((Tang.toBord 0 k).app (op K)).app (op ⦋0⦌)
        (TangSimplex.point 0 0 k (fun i => (K i).len) 0))
      (a₂ := ((Tang.toBord 0 k).app (op K)).app (op ⦋0⦌)
        (TangSimplex.empty 0 (k := fun i => (K i).len) fun _ => standardIntervals _ 0)) h
  let β : Fin (DeltaN.numCells ((headIndex 0 k).obj K)) := DeltaN.cellEquiv _ fun i => i.elim0
  let z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k 0 :=
    (((0, fun _ => -2, ExtSimplex.vertex 0), (0, 0)),
      TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 0))
  have hbox : z.1.1.2 ∈
      boxFamily (fun j : Fin k => standardIntervals (K (Fin.natAdd 0 j)).len 0) := fun j => by
    have hlen : (((Fin.last (K (Fin.natAdd 0 j)).len : Fin _) : ℕ) : ℝ) = 0 := by
      simp [hK]
    change 4 * (((0 : Fin ((K (Fin.natAdd 0 j)).len + 1)) : ℕ) : ℝ) - 3 < (-2 : ℝ) ∧
      (-2 : ℝ) < 4 * (((Fin.last (K (Fin.natAdd 0 j)).len : Fin _) : ℕ) : ℝ) - 1
    rw [hlen]
    simp
    norm_num
  have hz := (ToBordSanity.tuple_point (K := K) β z).2
    ⟨fun i => i.elim0, rfl, hbox, rfl, rfl⟩
  have e := congrArg (fun p : StableStrTuple (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k
      (DeltaN.numCells ((headIndex 0 k).obj K)) (fun j => ((tailIndex 0 k).obj K j).len) 0 =>
        p.1.2 β) h'
  exact (Set.eq_empty_iff_forall_notMem.1
    ((e.trans (ToBordSanity.tuple_empty (K := K) _ β) :)) z) hz

/-- The framed point of `ℝ^0` goes to one bordism, the cube with its standard framing: a vector
along the last `k` directions has itself as its coordinates. -/
theorem colimitToBord_point (b : Fin k → SimplexCategory)
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k 0) :
    z ∈ (show StableStrTuple (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k 1 (fun j => (b j).len) 0 from
      ((colimit.ι (Tang.stabilisationSequence k) 0 ≫ Tang.colimitToBord k).app (op b)).app (op ⦋0⦌)
        (TangSimplex.point 0 0 k
          (fun i => ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).obj b i).len) 0)).1.2 0 ↔
      z.1.1.1 = 0 ∧
      z.1.1.2 ∈ boxFamily (fun j : Fin k => standardIntervals (b j).len 0) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) := by
  let K := (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).obj b
  rw [ι_colimitToBord]
  have hK : (fun j : Fin k => (K (Fin.natAdd 0 j)).len) = fun j => (b j).len := funext fun j =>
    (congrArg (fun F : (Fin k → SimplexCategory) ⥤ SimplexCategory => (F.obj b).len)
      (Fin.addCases_right (motive := fun _ => (Fin k → SimplexCategory) ⥤ SimplexCategory)
        (left := fun i => (Functor.const _).obj ((fun _ : Fin 0 => ⦋1⦌) i))
        (right := fun j => Pi.eval (fun _ : Fin k => SimplexCategory) j) j) :)
  have hbox : ∀ (N : Fin k → ℕ), N = (fun j => (b j).len) →
      (z.1.1.2 ∈ boxFamily (fun j : Fin k => standardIntervals (N j) 0) ↔
        z.1.1.2 ∈ boxFamily (fun j : Fin k => standardIntervals (b j).len 0)) := by
    rintro _ rfl
    rfl
  refine Iff.trans ?_ ((ToBordSanity.tuple_point (K := K) (0 : Fin 1) z).trans
    ((and_iff_right fun i : Fin 0 => i.elim0).trans
      (and_congr_right' (and_congr_left' (hbox _ hK)))))
  have hcast : ∀ {F G : NUpleSimplicialSpace.{0} k} (h : F = G)
      (x : (F.obj (op b)) _⦋0⦌), HEq (((eqToHom h).app (op b)).app (op ⦋0⦌) x) x := by
    rintro F _ rfl x
    rfl
  have key : ∀ {N : Fin k → ℕ} {c : ℕ} (q : StableStrTuple (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k c N 0)
      (p : StableStrTuple (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k 1 (fun j => (b j).len) 0)
      (i : Fin c), N = (fun j => (b j).len) → c = 1 → HEq p q →
      (z ∈ p.1.2 0 ↔ z ∈ q.1.2 i) := by
    rintro _ _ q p i rfl rfl e
    rw [eq_of_heq e, Fin.fin_one_eq_zero i]
  exact key _ _ _ hK rfl (hcast (prependIndex_comp_underlyingEm (PBordFrGamma k k) 0) _)

/-- Stabilisation carries the framed point of every stage to that of the next, so all of them
are one object of the colimit. -/
theorem sequence_map_point (b : Fin k → SimplexCategory) :
    (((Tang.stabilisationSequence k).map (homOfLE (Nat.le_add_right m 1))).app (op b)).app (op ⦋0⦌)
        (TangSimplex.point 0 m k
          (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) 0) =
      TangSimplex.point 0 (m + 1) k
        (fun i => ((prependIndexFunctor (fun _ : Fin (m + 1) => ⦋1⦌) k).obj b i).len) 0 := by
  rw [sequence_map]
  have key : ∀ (P : (Fin k → SimplexCategory) ⥤ (Fin (m + 1 + k) → SimplexCategory))
      (e : P = prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k ⋙ insertIndex m k),
      (show TangSimplex 0 (m + 1) k (fun i => (P.obj b i).len) 0 from
        ((Functor.whiskerLeft (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).op
            (Tang.stabilisationDelooped m k) ≫
          eqToHom (Y := P.op ⋙ Tang 0 (m + 1) k)
            (congrArg (fun Q => Functor.op Q ⋙ Tang 0 (m + 1) k) e.symm)).app (op b)).app
        (op ⦋0⦌) (TangSimplex.point 0 m k
          (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) 0)) =
        TangSimplex.point 0 (m + 1) k (fun i => (P.obj b i).len) 0 := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id]
    exact TangSimplex.insertCoord_point _
  exact key _ (prependIndexFunctor_one_succ m k)

/-- A point lies in the image of a tangle under a map of the sequence exactly when its last
coordinate in `ℝ^(m+1)` vanishes and the remaining ones give a point of the tangle. -/
theorem mem_sequence_map (b : Fin k → SimplexCategory) (l : ℕ)
    (σ : TangSimplex 0 m k
      (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l)
    (x : Total 0 (m + 1 + k) l) :
    x ∈ (show TangSimplex 0 (m + 1) k
        (fun i => ((prependIndexFunctor (fun _ : Fin (m + 1) => ⦋1⦌) k).obj b i).len) l from
      (((Tang.stabilisationSequence k).map (homOfLE (Nat.le_add_right m 1))).app (op b)).app
        (op ⦋l⦌) σ).M ↔
      x.2.1 (Fin.castAdd k (Fin.last m)) = 0 ∧
        (x.1, Fin.append (fun i : Fin m => x.2.1 (Fin.castAdd k i.castSucc))
          (fun j : Fin k => x.2.1 (Fin.natAdd (m + 1) j)), x.2.2) ∈ σ.M := by
  rw [sequence_map]
  have hdrop : dropNew x = (x.1, Fin.append (fun i : Fin m => x.2.1 (Fin.castAdd k i.castSucc))
      (fun j : Fin k => x.2.1 (Fin.natAdd (m + 1) j)), x.2.2) := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    induction i using Fin.addCases <;> simp [dropNew, skipNew]
  rw [← hdrop]
  have key : ∀ (P : (Fin k → SimplexCategory) ⥤ (Fin (m + 1 + k) → SimplexCategory))
      (e : P = prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k ⋙ insertIndex m k),
      x ∈ (show TangSimplex 0 (m + 1) k (fun i => (P.obj b i).len) l from
        ((Functor.whiskerLeft (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).op
            (Tang.stabilisationDelooped m k) ≫
          eqToHom (Y := P.op ⋙ Tang 0 (m + 1) k)
            (congrArg (fun Q => Functor.op Q ⋙ Tang 0 (m + 1) k) e.symm)).app (op b)).app
        (op ⦋l⦌) σ).M ↔ x.2.1 (Fin.castAdd k (Fin.last m)) = 0 ∧ dropNew x ∈ σ.M := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id]
    exact and_comm
  exact key _ (prependIndexFunctor_one_succ m k)

/-- A map of the sequence identifies no two sets of points. -/
theorem sequence_map_M_injective (b : Fin k → SimplexCategory) (l : ℕ)
    (σ τ : TangSimplex 0 m k
      (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l)
    (h : (((Tang.stabilisationSequence k).map (homOfLE (Nat.le_add_right m 1))).app (op b)).app
        (op ⦋l⦌) σ =
      (((Tang.stabilisationSequence k).map (homOfLE (Nat.le_add_right m 1))).app (op b)).app
        (op ⦋l⦌) τ) :
    σ.M = τ.M := by
  ext y
  let x : Total 0 (m + 1 + k) l := (y.1, Fin.append
    (Fin.snoc (fun i : Fin m => y.2.1 (Fin.castAdd k i)) 0)
    (fun j : Fin k => y.2.1 (Fin.natAdd m j)), y.2.2)
  have h1 := mem_sequence_map m k b l σ x
  have h2 := mem_sequence_map m k b l τ x
  have hy : (x.1, Fin.append (fun i : Fin m => x.2.1 (Fin.castAdd k i.castSucc))
      (fun j : Fin k => x.2.1 (Fin.natAdd (m + 1) j)), x.2.2) = y := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    induction i using Fin.addCases <;> simp [x]
  have h0 : x.2.1 (Fin.castAdd k (Fin.last m)) = 0 := by simp [x]
  rw [hy, and_iff_right h0] at h1 h2
  rw [← h1, h, h2]

/-- Stabilisation carries the empty tangle of every stage to that of the next. -/
theorem sequence_map_empty (b : Fin k → SimplexCategory) :
    (((Tang.stabilisationSequence k).map (homOfLE (Nat.le_add_right m 1))).app (op b)).app (op ⦋0⦌)
        (TangSimplex.empty 0
          (k := fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len)
          fun _ => standardIntervals _ 0) =
      TangSimplex.empty 0
        (k := fun i => ((prependIndexFunctor (fun _ : Fin (m + 1) => ⦋1⦌) k).obj b i).len)
        fun _ => standardIntervals _ 0 := by
  rw [sequence_map]
  have key : ∀ (P : (Fin k → SimplexCategory) ⥤ (Fin (m + 1 + k) → SimplexCategory))
      (e : P = prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k ⋙ insertIndex m k),
      (show TangSimplex 0 (m + 1) k (fun i => (P.obj b i).len) 0 from
        ((Functor.whiskerLeft (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).op
            (Tang.stabilisationDelooped m k) ≫
          eqToHom (Y := P.op ⋙ Tang 0 (m + 1) k)
            (congrArg (fun Q => Functor.op Q ⋙ Tang 0 (m + 1) k) e.symm)).app (op b)).app
        (op ⦋0⦌) (TangSimplex.empty 0
          (k := fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len)
          fun _ => standardIntervals _ 0)) =
        TangSimplex.empty 0 (k := fun i => (P.obj b i).len) fun _ => standardIntervals _ 0 := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id]
    refine TangSimplex.ext_framing (PBordSimplex.ext (funext fun i =>
      insertAux_standardIntervals _ (insertSlot m k i)) ?_) fun _ _ _ hv' => hv'.elim
    exact Set.eq_empty_iff_forall_notMem.2 fun x hx => hx.1.elim
  exact key _ (prependIndexFunctor_one_succ m k)

/-- In the colimit the framed point of every stage is that of `ℝ^0`, the empty tangle of every
stage is that of `ℝ^0`, and these two objects are different. -/
theorem ι_point_ne_empty (b : Fin k → SimplexCategory) (hb : ∀ j, b j = ⦋0⦌) :
    ((colimit.ι (Tang.stabilisationSequence k) m).app (op b)).app (op ⦋0⦌)
        (TangSimplex.point 0 m k
          (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) 0) =
      ((colimit.ι (Tang.stabilisationSequence k) 0).app (op b)).app (op ⦋0⦌)
        (TangSimplex.point 0 0 k
          (fun i => ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).obj b i).len) 0) ∧
    ((colimit.ι (Tang.stabilisationSequence k) m).app (op b)).app (op ⦋0⦌)
        (TangSimplex.point 0 m k
          (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) 0) ≠
      ((colimit.ι (Tang.stabilisationSequence k) m).app (op b)).app (op ⦋0⦌)
        (TangSimplex.empty 0
          (k := fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len)
          fun _ => standardIntervals _ 0) := by
  suffices h : ((colimit.ι (Tang.stabilisationSequence k) m).app (op b)).app (op ⦋0⦌)
        (TangSimplex.point 0 m k
          (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) 0) =
      ((colimit.ι (Tang.stabilisationSequence k) 0).app (op b)).app (op ⦋0⦌)
        (TangSimplex.point 0 0 k
          (fun i => ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).obj b i).len) 0) ∧
    ((colimit.ι (Tang.stabilisationSequence k) m).app (op b)).app (op ⦋0⦌)
        (TangSimplex.empty 0
          (k := fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len)
          fun _ => standardIntervals _ 0) =
      ((colimit.ι (Tang.stabilisationSequence k) 0).app (op b)).app (op ⦋0⦌)
        (TangSimplex.empty 0
          (k := fun i => ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).obj b i).len)
          fun _ => standardIntervals _ 0) by
    refine ⟨h.1, fun e => colimitToBord_point_ne_empty k b hb ?_⟩
    exact congrArg (fun x => ((Tang.colimitToBord k).app (op b)).app (op ⦋0⦌) x)
      (h.1.symm.trans (e.trans h.2))
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hw := colimit.w (Tang.stabilisationSequence k) (homOfLE (Nat.le_add_right m 1))
    refine ⟨?_, ?_⟩
    · rw [← sequence_map_point m k b]
      exact (congrArg (fun η => (η.app (op b)).app (op ⦋0⦌) (TangSimplex.point 0 m k
        (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) 0)) hw).trans ih.1
    · rw [← sequence_map_empty m k b]
      exact (congrArg (fun η => (η.app (op b)).app (op ⦋0⦌) (TangSimplex.empty 0
        (k := fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len)
          fun _ => standardIntervals _ 0)) hw).trans ih.2

/-- For `k = 0` an object of the stage `m` is a finite configuration of points of `ℝ^m`. -/
theorem sequence_objects_finite (c : Fin 0 → SimplexCategory)
    (σ : TangSimplex 0 m 0
      (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) 0).obj c i).len) 0) :
    ((fun x : Total 0 (m + 0) 0 => x.2.1) '' σ.M).Finite := by
  refine ((σ.finite_fibre (ExtSimplex.vertex 0)).image fun v i => v (Sum.inr i)).subset ?_
  rintro _ ⟨⟨x₁, x₂, s⟩, hx, rfl⟩
  obtain rfl := ExtSimplex.eq_vertex_zero s
  refine ⟨WithLp.toLp 2 (Sum.elim x₁ x₂), ?_, funext fun i => rfl⟩
  exact hx

/-- For `k = 0` every finite configuration in the open cube of `ℝ^m` is an object of the stage
`m`, and its image is the same configuration with last coordinate `0`. -/
theorem exists_sequence_configuration (c : Fin 0 → SimplexCategory) (A : Set (Fin m → ℝ))
    (hA : A.Finite) (hA1 : ∀ p ∈ A, ∀ i, |p i| < 1) :
    ∃ σ : TangSimplex 0 m 0
        (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) 0).obj c i).len) 0,
      (fun x : Total 0 (m + 0) 0 => x.2.1) '' σ.M = A ∧
      (fun x : Total 0 (m + 1 + 0) 0 => x.2.1) '' (show TangSimplex 0 (m + 1) 0
        (fun i => ((prependIndexFunctor (fun _ : Fin (m + 1) => ⦋1⦌) 0).obj c i).len) 0 from
          (((Tang.stabilisationSequence 0).map (homOfLE (Nat.le_add_right m 1))).app (op c)).app
            (op ⦋0⦌) σ).M = (fun p : Fin m → ℝ => (Fin.snoc p 0 : Fin (m + 1) → ℝ)) '' A := by
  let K := (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) 0).obj c
  let σ : TangSimplex 0 m 0 (fun i => (K i).len) 0 :=
    TangSimplex.sheets ((fun p => ((fun i => i.elim0 : Fin 0 → ℝ), p)) '' A) (hA.image _)
      (by rintro _ ⟨p, hp, rfl⟩ i; exact hA1 p hp i) 0 _ 0
  have hσ : ∀ y : Total 0 (m + 0) 0, y ∈ σ.M ↔ y.2.1 ∈ A := fun y => by
    constructor
    · rintro ⟨⟨p, hp, e⟩, -⟩
      have e2 : p = fun i => y.2.1 (Fin.castAdd 0 i) := congrArg Prod.snd e
      exact (show y.2.1 = p from (e2.trans (funext fun i => rfl)).symm) ▸ hp
    · intro hy
      refine ⟨⟨y.2.1, hy, Prod.ext (Subsingleton.elim _ _) rfl⟩, fun i => ?_⟩
      have hlen : ((K i).len : ℝ) = 1 := by
        induction i using Fin.addCases with
        | left a =>
          have hK : K (Fin.castAdd 0 a) = ⦋1⦌ :=
            congrArg (fun F : (Fin 0 → SimplexCategory) ⥤ SimplexCategory => F.obj c)
              (Fin.addCases_left (motive := fun _ => (Fin 0 → SimplexCategory) ⥤ SimplexCategory)
                (left := fun i => (Functor.const _).obj ((fun _ : Fin m => ⦋1⦌) i))
                (right := fun j => Pi.eval (fun _ : Fin 0 => SimplexCategory) j) a)
          change ((K (Fin.castAdd 0 a)).len : ℝ) = 1
          rw [hK]
          simp
        | right j => exact j.elim0
      have h := abs_lt.1 (hA1 _ hy i)
      simp only [standardIntervals_a_zero, standardIntervals_b_last, hlen]
      constructor <;> linarith [h.1, h.2]
  refine ⟨σ, ?_, ?_⟩
  · ext t
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ (hσ y).1 hy, fun ht =>
      ⟨(fun i => i.elim0, t, ExtSimplex.vertex 0), (hσ _).2 ht, rfl⟩⟩
  · ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h0, hm⟩ := (mem_sequence_map m 0 c 0 σ x).1 hx
      refine ⟨_, (hσ _).1 hm, funext fun i => ?_⟩
      induction i using Fin.lastCases with
      | last => simpa using h0.symm
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (Fin.append_left _ _ i :)
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(fun i => i.elim0, Fin.snoc p 0, ExtSimplex.vertex 0),
        (mem_sequence_map m 0 c 0 σ _).2 ⟨Fin.snoc_last (α := fun _ => ℝ) _ _, (hσ _).2 ?_⟩, rfl⟩
      refine Set.mem_of_eq_of_mem (funext fun i : Fin m => ?_) hp
      change Fin.append (fun i : Fin m => (Fin.snoc p 0 : Fin (m + 1) → ℝ) i.castSucc)
        (fun j : Fin 0 => (Fin.snoc p 0 : Fin (m + 1) → ℝ) (Fin.natAdd (m + 1) j))
        (Fin.castAdd 0 i) = p i
      rw [Fin.append_left, Fin.snoc_castSucc]

/-- The sequence starts with the tangles in `ℝ^0`: for `k = 0` there are at most two objects,
the empty set and the point. -/
theorem sequence_zero_objects (b : Fin 0 → SimplexCategory)
    (σ τ υ : (((Tang.stabilisationSequence 0).obj 0).obj (op b)) _⦋0⦌) :
    σ = τ ∨ τ = υ ∨ σ = υ := by
  let T := TangSimplex 0 0 0
    (fun i => ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) 0).obj b i).len) 0
  have : IsEmpty (Fin (0 + 0)) := ⟨fun i : Fin 0 => i.elim0⟩
  have hM : ∀ p q : T, p.M = q.M → p = q := fun p q h =>
    TangSimplex.ext_framing (PBordSimplex.ext (funext fun i : Fin 0 => i.elim0) h)
      fun _ _ _ _ _ => Subtype.ext (Subsingleton.elim _ _)
  have hpt : ∀ p : T, p.M = ∅ ∨ p.M = Set.univ := fun p => by
    rcases p.M.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl h
    · refine Or.inr (Set.eq_univ_of_forall fun y => ?_)
      rwa [show y = x from Prod.ext (Subsingleton.elim _ _)
        (Prod.ext (funext fun i : Fin 0 => i.elim0) (Subsingleton.elim _ _))]
  rcases hpt σ with h1 | h1 <;> rcases hpt τ with h2 | h2 <;> rcases hpt υ with h3 | h3 <;>
    first
      | exact Or.inl (hM σ τ (h1.trans h2.symm))
      | exact Or.inr (Or.inl (hM τ υ (h2.trans h3.symm)))
      | exact Or.inr (Or.inr (hM σ υ (h1.trans h3.symm)))

/-- In each of the first `m` directions a tangle of the stage `m` lies strictly between the right
end of the first interval and the left end of the last, so it runs out through no face of the
disk. -/
theorem sequence_mem_gap (b : Fin k → SimplexCategory) {l : ℕ}
    (σ : TangSimplex 0 m k
      (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l)
    {x : Total 0 (m + k) l} (hx : x ∈ σ.M) (i : Fin m) :
    (σ.I (Fin.castAdd k i)).b 0 x.2.2 < x.2.1 (Fin.castAdd k i) ∧
      x.2.1 (Fin.castAdd k i) < (σ.I (Fin.castAdd k i)).a (Fin.last _) x.2.2 := by
  have hi : ((Fin.castAdd k i : Fin (m + k)) : ℕ) < m := i.2
  have hb := σ.subset_box x hx (Fin.castAdd k i)
  exact ⟨not_le.1 fun h => σ.not_mem_interval _ hi 0 hx ⟨hb.1.le, h⟩,
    not_le.1 fun h => σ.not_mem_interval _ hi (Fin.last _) hx ⟨h, hb.2.le⟩⟩

/-- The comparison from the colimit is a weak homotopy equivalence at every level: the framed
bordisms are the direct limit of the tangle categories. -/
theorem colimitToBord_isWeakEquivalence (K : (Fin k → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Tang.colimitToBord k).app K) :=
  Bridge.isWeakEquivalence_colimitToBord_app k K

/-- The bordism under a tangle of the stage `m`, as a tuple with one entry. -/
noncomputable abbrev image (b : Fin k → SimplexCategory) (l : ℕ)
    (σ : TangSimplex 0 m k
      (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l) :
    StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
      k k 1 (fun j => (b j).len) l :=
  ((colimit.ι (Tang.stabilisationSequence k) m ≫ Tang.colimitToBord k).app (op b)).app (op ⦋l⦌) σ

/-- The multi-index of the stage `m` has a `⦋1⦌` in each of the first `m` directions. -/
theorem index_castAdd (b : Fin k → SimplexCategory) (i : Fin m) :
    (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b (Fin.castAdd k i) = ⦋1⦌ :=
  congrArg (fun F : (Fin k → SimplexCategory) ⥤ SimplexCategory => F.obj b)
    (Fin.addCases_left (motive := fun _ => (Fin k → SimplexCategory) ⥤ SimplexCategory)
      (left := fun i => (Functor.const _).obj ((fun _ : Fin m => ⦋1⦌) i))
      (right := fun j => Pi.eval (fun _ : Fin k => SimplexCategory) j) i)

/-- The multi-index of the stage `m` ends with the multi-index of the bordisms. -/
theorem index_natAdd (b : Fin k → SimplexCategory) (j : Fin k) :
    (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b (Fin.natAdd m j) = b j :=
  congrArg (fun F : (Fin k → SimplexCategory) ⥤ SimplexCategory => F.obj b)
    (Fin.addCases_right (motive := fun _ => (Fin k → SimplexCategory) ⥤ SimplexCategory)
      (left := fun i => (Functor.const _).obj ((fun _ : Fin m => ⦋1⦌) i))
      (right := fun j => Pi.eval (fun _ : Fin k => SimplexCategory) j) j)

/-- The bordism under a tangle of the stage `m` is the piece in the one cell, and its intervals
are those of the last `k` directions. -/
theorem image_eq (b : Fin k → SimplexCategory) (l : ℕ)
    (σ : TangSimplex 0 m k
      (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l) :
    (∀ j, HEq ((image m k b l σ).1.1 j) (σ.I (Fin.natAdd m j))) ∧
      ∀ (c : ∀ i : Fin m,
          Fin ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b (Fin.castAdd k i)).len)
        (z : GraphInf (EuclideanSpace ℝ (Fin k))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l),
        z ∈ (image m k b l σ).1.2 0 ↔
          z ∈ (TangSimplex.framedPiece (K := fun i =>
            ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) σ c).graphInf := by
  let K := (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b
  have hcast : ∀ {F G : NUpleSimplicialSpace.{0} k} (h : F = G)
      (x : (F.obj (op b)) _⦋l⦌), HEq (((eqToHom h).app (op b)).app (op ⦋l⦌) x) x := by
    rintro F _ rfl x
    rfl
  have hN : (fun j : Fin k => ((tailIndex m k).obj K j).len) = fun j => (b j).len :=
    funext fun j => congrArg SimplexCategory.len (index_natAdd m k b j)
  have hc : DeltaN.numCells ((headIndex m k).obj K) = 1 :=
    Finset.prod_eq_one fun i _ => congrArg SimplexCategory.len (index_castAdd m k b i)
  have key : ∀ {N : Fin k → ℕ} {n : ℕ} (q : StableStrTuple (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k n N l)
      (p : StableStrTuple (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k 1 (fun j => (b j).len) l),
      N = (fun j => (b j).len) → n = 1 → HEq p q →
      (∀ j, HEq (p.1.1 j) (q.1.1 j)) ∧ ∀ β, p.1.2 0 = q.1.2 β := by
    rintro _ _ q p rfl rfl e
    rw [eq_of_heq e]
    exact ⟨fun _ => HEq.rfl, fun β => by rw [Fin.fin_one_eq_zero β]⟩
  have himg : image m k b l σ =
      ((eqToHom (prependIndex_comp_underlyingEm (PBordFrGamma k k) m)).app (op b)).app (op ⦋l⦌)
        (((Tang.toBord m k).app (op K)).app (op ⦋l⦌) σ) := by
    unfold image
    rw [ι_colimitToBord]
    rfl
  obtain ⟨h1, h2⟩ := key (TangSimplex.bordTuple (K := K) σ) (image m k b l σ) hN hc
    ((heq_of_eq himg).trans (hcast _ _))
  refine ⟨fun j => h1 j, fun c z => ?_⟩
  rw [h2 (DeltaN.cellEquiv ((headIndex m k).obj K) c)]
  change z ∈ (TangSimplex.framedPiece (K := fun i => (K i).len) σ
    ((DeltaN.cellEquiv ((headIndex m k).obj K)).symm
      (DeltaN.cellEquiv ((headIndex m k).obj K) c))).graphInf ↔ _
  exact iff_of_eq (congrArg (fun d => z ∈ (TangSimplex.framedPiece (K := fun i => (K i).len) σ
    d).graphInf) ((DeltaN.cellEquiv ((headIndex m k).obj K)).symm_apply_apply c))

/-- The intervals of the bordism under a tangle are those of its last `k` directions. -/
theorem colimitToBord_intervals (b : Fin k → SimplexCategory) (l : ℕ)
    (σ : TangSimplex 0 m k
      (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l) (j : Fin k) :
    HEq ((image m k b l σ).1.1 j) (σ.I (Fin.natAdd m j)) :=
  (image_eq m k b l σ).1 j

/-- The manifold under the image of a tangle: each point keeps its time and its last `k`
coordinates, and each of its first `m` coordinates `u` becomes `u / √(1 + u²)`, in the first `m`
of the coordinates of `ℝ^∞`. -/
theorem colimitToBord_support (b : Fin k → SimplexCategory) (l : ℕ)
    (σ : TangSimplex 0 m k
      (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l) :
    GraphInf.support _ _ ((image m k b l σ).1.2 0) =
      (fun x : Total 0 (m + k) l =>
        ((extendZero m fun i =>
            x.2.1 (Fin.castAdd k i) / √(1 + x.2.1 (Fin.castAdd k i) ^ 2)),
          (fun j : Fin k => x.2.1 (Fin.natAdd m j)), x.2.2)) '' σ.M := by
  let K := (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b
  let c₀ : ∀ i : Fin m, Fin (K (Fin.castAdd k i)).len :=
    fun i => ⟨0, by
      change 0 < ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b (Fin.castAdd k i)).len
      rw [index_castAdd]
      exact Nat.one_pos⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, u, -, -, rfl⟩ := (TangSimplex.mem_graphInf_framedPiece _).1
      (((image_eq m k b l σ).2 c₀ z).1 hz)
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, -⟩ := TangSimplex.existsUnique_piece (K := fun i => (K i).len) σ hx
    refine ⟨TangSimplex.bordPoint (K := K) σ ⟨x, hx⟩ 0, ((image_eq m k b l σ).2 c _).2
      ((TangSimplex.mem_graphInf_framedPiece _).2 ⟨⟨x, hx⟩, 0, hc, ?_, rfl⟩), rfl⟩
    rw [map_zero]
    exact Submodule.zero_mem _

/-- Parallel sheets over any finite configuration of the open cube of `ℝ^m`: in every stage, at
every level and time, the bordism is the box over the squashed configuration, and a vector along
the last `k` directions has itself as its coordinates. -/
theorem colimitToBord_sheets (b : Fin k → SimplexCategory) (l : ℕ)
    (A : Set ((Fin 0 → ℝ) × (Fin m → ℝ))) (hA : A.Finite) (hA1 : ∀ p ∈ A, ∀ i, |p.2 i| < 1)
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l) :
    z ∈ (image m k b l (TangSimplex.sheets A hA hA1 k _ l)).1.2 0 ↔
      (∃ p ∈ A, z.1.1.1 = extendZero m fun i => p.2 i / √(1 + p.2 i ^ 2)) ∧
      z.1.1.2 ∈ boxFamily (fun j : Fin k => standardIntervals (b j).len l) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) := by
  let K := (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b
  let σ : TangSimplex 0 m k (fun i => (K i).len) l := TangSimplex.sheets A hA hA1 k _ l
  let c₀ : ∀ i : Fin m, Fin (K (Fin.castAdd k i)).len :=
    fun i => ⟨0, by
      change 0 < ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b (Fin.castAdd k i)).len
      rw [index_castAdd]
      exact Nat.one_pos⟩
  refine (((image_eq m k b l σ).2 c₀ z).trans (TangSimplex.mem_graphInf_framedPiece _)).trans ?_
  constructor
  · rintro ⟨⟨x, hx⟩, u, -, hu, rfl⟩
    have hu0 : u.1 = 0 := funext fun i => by
      have h := (TangSimplex.mem_verticalSpace_sheets (K := K) hA hA1 hx _).1 hu i
      rw [unsquashVec_castAdd] at h
      exact (mul_eq_zero.1 h).resolve_left (deriv_unsquash_ne_zero (squash_sq_lt_one _))
    refine ⟨⟨(x.1, fun i => x.2.1 (Fin.castAdd k i)), hx.1, rfl⟩, fun j => ?_, ?_, ?_⟩
    · change (standardIntervals (b j).len l).a 0 x.2.2 < x.2.1 (Fin.natAdd m j) ∧
        x.2.1 (Fin.natAdd m j) < (standardIntervals (b j).len l).b (Fin.last _) x.2.2
      rw [← index_natAdd m k b j]
      exact hx.2 (Fin.natAdd m j)
    · funext a
      change extendZero m u.1 a = 0
      simp [extendZero, hu0]
    · refine congrArg (TotalSpace.mk' _ PUnit.unit) (PiLp.ext fun j => ?_)
      exact (TangSimplex.tangentFrame_sheets (K := K) hA hA1 ⟨x, hx⟩ _ j).trans
        (unsquashVec_natAdd _ _ _)
  · obtain ⟨⟨⟨a, y, s⟩, v, w⟩, e⟩ := z
    rintro ⟨⟨p, hp, ha⟩, hbox, hv, he⟩
    change a = extendZero m (fun i => p.2 i / √(1 + p.2 i ^ 2)) at ha
    change v = 0 at hv
    change e = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 w) at he
    subst ha hv he
    let x : Total 0 (m + k) l := (p.1, Fin.append p.2 y, s)
    have hx : x ∈ σ.M := by
      refine ⟨?_, fun i => ?_⟩
      · convert hp using 1
        exact Prod.ext rfl (funext fun i => Fin.append_left _ _ _)
      induction i using Fin.addCases with
      | left i =>
        have hlen : ((K (Fin.castAdd k i)).len : ℝ) = 1 := by
          simp [K, index_castAdd]
        have h := abs_lt.1 (hA1 p hp i)
        simp only [x, Fin.append_left, standardIntervals_a_zero, standardIntervals_b_last, hlen]
        constructor <;> linarith [h.1, h.2]
      | right j =>
        simp only [x, Fin.append_right]
        change (standardIntervals
            ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b (Fin.natAdd m j)).len l).a 0 s <
            y j ∧
          y j < (standardIntervals
            ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b (Fin.natAdd m j)).len l).b
              (Fin.last _) s
        rw [index_natAdd]
        exact hbox j
    obtain ⟨c, hc, -⟩ := TangSimplex.existsUnique_piece (K := fun i => (K i).len) σ hx
    have hcc : c = c₀ := funext fun i => by
      have h : (K (Fin.castAdd k i)).len = 1 :=
        congrArg SimplexCategory.len (index_castAdd m k b i)
      exact Fin.ext (by have := (c i).2; have := (c₀ i).2; omega)
    refine ⟨⟨x, hx⟩, (0, w), hcc ▸ hc,
      (TangSimplex.mem_verticalSpace_sheets (K := K) hA hA1 hx _).2 fun i => by simp, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ rfl)) ?_
    · funext a
      change extendZero m (fun i => squash (x.2.1 (Fin.castAdd k i))) a =
        extendZero m (fun i => p.2 i / √(1 + p.2 i ^ 2)) a
      simp only [x, Fin.append_left]
      rfl
    · funext j
      change x.2.1 (Fin.natAdd m j) = y j
      simp [x]
    · funext a
      change extendZero m 0 a = 0
      simp [extendZero]
    · refine congrArg (TotalSpace.mk' _ PUnit.unit) (PiLp.ext fun j => ?_)
      exact (TangSimplex.tangentFrame_sheets (K := K) hA hA1 ⟨x, hx⟩ _ j).trans
        (unsquashVec_natAdd _ _ _)

/-- For `k = 0` the colimit has, for every number `n`, an object which goes to a bordism of `n`
points. -/
theorem colimitToBord_point_counts (b : Fin 0 → SimplexCategory) (n : ℕ) :
    ∃ x : ((colimit (Tang.stabilisationSequence 0)).obj (op b)) _⦋0⦌,
      (GraphInf.support _ _ ((show StableStrTuple (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0 1 (fun j => (b j).len) 0 from
          ((Tang.colimitToBord 0).app (op b)).app (op ⦋0⦌) x).1.2 0)).ncard = n := by
  let f : Fin n → (Fin 0 → ℝ) × (Fin 1 → ℝ) :=
    fun i => (0, fun _ => (i : ℝ) / (n + 1))
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hA1 : ∀ p ∈ Set.range f, ∀ i, |p.2 i| < 1 := by
    rintro _ ⟨i, rfl⟩ -
    change |(i : ℝ) / (n + 1)| < 1
    rw [abs_of_nonneg (by positivity), div_lt_one hpos]
    have : (i : ℝ) < n := by exact_mod_cast i.2
    linarith
  let σ : TangSimplex 0 1 0
      (fun i => ((prependIndexFunctor (fun _ : Fin 1 => ⦋1⦌) 0).obj b i).len) 0 :=
    TangSimplex.sheets (Set.range f) (Set.finite_range f) hA1 0 _ 0
  refine ⟨((colimit.ι (Tang.stabilisationSequence 0) 1).app (op b)).app (op ⦋0⦌) σ, ?_⟩
  change (GraphInf.support _ _ ((image 1 0 b 0 σ).1.2 0)).ncard = n
  let g : Fin n → TotalInf 0 0 := fun i =>
    (extendZero 1 (fun _ => squash ((i : ℝ) / (n + 1))), Fin.elim0, ExtSimplex.vertex 0)
  have hg : Function.Injective g := fun i j h => by
    have h0 := congrFun (congrArg Prod.fst h) 0
    simp only [g, extendZero] at h0
    rw [dif_pos Nat.one_pos, dif_pos Nat.one_pos] at h0
    have h1 := congrArg unsquash h0
    rw [unsquash_squash, unsquash_squash, div_left_inj' hpos.ne'] at h1
    exact Fin.ext (by exact_mod_cast h1)
  have hset : GraphInf.support _ _ ((image 1 0 b 0 σ).1.2 0) = Set.range g := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨⟨_, ⟨i, rfl⟩, he⟩, -⟩ := (colimitToBord_sheets 1 0 b 0 _ _ hA1 z).1 hz
      exact ⟨i, Prod.ext he.symm (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    · rintro ⟨i, rfl⟩
      exact ⟨((g i, (0, 0)), TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 0)),
        (colimitToBord_sheets 1 0 b 0 _ _ hA1 _).2
          ⟨⟨f i, ⟨i, rfl⟩, rfl⟩, fun j => j.elim0, rfl, rfl⟩, rfl⟩
  rw [hset, Set.ncard_range_of_injective hg, Nat.card_eq_fintype_card, Fintype.card_fin]


/-- Placing two tangles of a stage side by side commutes with the maps of the sequence: the images
of tangles with the same intervals and disjoint manifolds can again be placed side by side, and
this gives the image of the two together, with its framing. -/
theorem sequence_map_union (b : Fin k → SimplexCategory) (l : ℕ)
    (σ τ : TangSimplex 0 m k
      (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l)
    (hI : τ.I = σ.I) (hd : Disjoint σ.M τ.M) :
    let push := fun ρ : TangSimplex 0 m k
        (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l =>
      (show TangSimplex 0 (m + 1) k
          (fun i => ((prependIndexFunctor (fun _ : Fin (m + 1) => ⦋1⦌) k).obj b i).len) l from
        (((Tang.stabilisationSequence k).map (homOfLE (Nat.le_add_right m 1))).app (op b)).app
          (op ⦋l⦌) ρ)
    ∃ (hI' : (push τ).I = (push σ).I) (hd' : Disjoint (push σ).M (push τ).M),
      push (σ.union τ hI hd) = (push σ).union (push τ) hI' hd' := by
  rw [sequence_map]
  have key : ∀ (P : (Fin k → SimplexCategory) ⥤ (Fin (m + 1 + k) → SimplexCategory))
      (e : P = prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k ⋙ insertIndex m k),
      let push := fun ρ : TangSimplex 0 m k
          (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l =>
        (show TangSimplex 0 (m + 1) k (fun i => (P.obj b i).len) l from
          ((Functor.whiskerLeft (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).op
              (Tang.stabilisationDelooped m k) ≫
            eqToHom (Y := P.op ⋙ Tang 0 (m + 1) k)
              (congrArg (fun Q => Functor.op Q ⋙ Tang 0 (m + 1) k) e.symm)).app (op b)).app
            (op ⦋l⦌) ρ)
      ∃ (hI' : (push τ).I = (push σ).I) (hd' : Disjoint (push σ).M (push τ).M),
        push (σ.union τ hI hd) = (push σ).union (push τ) hI' hd' := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id]
    let K := (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b
    refine ⟨congrArg (insertIntervals K) hI, Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 hd hx.1 hx'.1, ?_⟩
    refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => ?_
    · ext x
      exact or_and_right
    rcases hv' with h | h
    · refine Eq.trans ?_ (TangSimplex.union_toFun_left (TangSimplex.insertCoord (K := K) σ)
        (TangSimplex.insertCoord (K := K) τ) _ _ s v h (Or.inl h) t).symm
      refine Subtype.ext (congrArg (StarProjection.mapAddLine _ _) (congrArg Subtype.val ?_))
      exact TangSimplex.union_toFun_left σ τ hI hd s _ ((fibre_insert σ.M s).subset h).1 _ t
    · refine Eq.trans ?_ (TangSimplex.union_toFun_right (TangSimplex.insertCoord (K := K) σ)
        (TangSimplex.insertCoord (K := K) τ) _ _ s v h (Or.inr h) t).symm
      refine Subtype.ext (congrArg (StarProjection.mapAddLine _ _) (congrArg Subtype.val ?_))
      exact TangSimplex.union_toFun_right σ τ hI hd s _ ((fibre_insert τ.M s).subset h).1 _ t
  exact key _ (prependIndexFunctor_one_succ m k)


/-- The bordism under two tangles placed side by side is the union of the bordisms under each of
them, framings included. -/
theorem colimitToBord_union (b : Fin k → SimplexCategory) (l : ℕ)
    (σ τ : TangSimplex 0 m k
      (fun i => ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b i).len) l)
    (hI : τ.I = σ.I) (hd : Disjoint σ.M τ.M) :
    (image m k b l (σ.union τ hI hd)).1.2 0 =
      (image m k b l σ).1.2 0 ∪ (image m k b l τ).1.2 0 := by
  let K := (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b
  let c₀ : ∀ i : Fin m, Fin (K (Fin.castAdd k i)).len :=
    fun i => ⟨0, by
      change 0 < ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).obj b (Fin.castAdd k i)).len
      rw [index_castAdd]
      exact Nat.one_pos⟩
  have hone : ∀ c : ∀ i : Fin m, Fin (K (Fin.castAdd k i)).len, c = c₀ := fun c => funext fun i => by
    have h : (K (Fin.castAdd k i)).len = 1 :=
      congrArg SimplexCategory.len (index_castAdd m k b i)
    exact Fin.ext (by have := (c i).2; have := (c₀ i).2; omega)
  let ρ : TangSimplex 0 m k (fun i => (K i).len) l := σ.union τ hI hd
  have hσ : ∀ (x : Total 0 (m + k) l) (hx : x ∈ σ.M) (u : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)),
      (u ∈ verticalSpace ρ.M x ↔ u ∈ verticalSpace σ.M x) ∧
        TangSimplex.tangentFrame (K := fun i => (K i).len) ρ ⟨x, Or.inl hx⟩ u =
          TangSimplex.tangentFrame (K := fun i => (K i).len) σ ⟨x, hx⟩ u := by
    intro x hx u
    have h := (ρ.tangentSpace_fibre_eq (x := x) (Or.inl hx)).symm.trans
      ((tangentSpace_union_left (notMem_closure_fibre_of_disjoint σ.toPBordSimplex τ.toPBordSimplex
        hI hd x.2.2 _ (euclid_mem_fibre hx))).trans (TangSimplex.tangentSpace_fibre_eq σ hx))
    refine ⟨?_, ?_⟩
    · have h' := SetLike.ext_iff.1 h (euclid 0 (m + k) u)
      rwa [mem_verticalPlane_iff, mem_verticalPlane_iff,
        ContinuousLinearEquiv.symm_apply_apply] at h'
    · have hP : TangSimplex.complPath (K := fun i => (K i).len) ρ ⟨x, Or.inl hx⟩ =
          TangSimplex.complPath (K := fun i => (K i).len) σ ⟨x, hx⟩ := funext fun t =>
        congrArg (1 - ·) (congrArg Subtype.val
          (TangSimplex.union_toFun_left σ τ hI hd x.2.2 _ (euclid_mem_fibre hx) _ t))
      unfold TangSimplex.tangentFrame
      rw [hP]
  have hτ : ∀ (x : Total 0 (m + k) l) (hx : x ∈ τ.M) (u : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)),
      (u ∈ verticalSpace ρ.M x ↔ u ∈ verticalSpace τ.M x) ∧
        TangSimplex.tangentFrame (K := fun i => (K i).len) ρ ⟨x, Or.inr hx⟩ u =
          TangSimplex.tangentFrame (K := fun i => (K i).len) τ ⟨x, hx⟩ u := by
    intro x hx u
    have h := (ρ.tangentSpace_fibre_eq (x := x) (Or.inr hx)).symm.trans
      ((tangentSpace_union_right (notMem_closure_fibre_of_disjoint τ.toPBordSimplex σ.toPBordSimplex
        hI.symm hd.symm x.2.2 _ (euclid_mem_fibre hx))).trans
          (TangSimplex.tangentSpace_fibre_eq τ hx))
    refine ⟨?_, ?_⟩
    · have h' := SetLike.ext_iff.1 h (euclid 0 (m + k) u)
      rwa [mem_verticalPlane_iff, mem_verticalPlane_iff,
        ContinuousLinearEquiv.symm_apply_apply] at h'
    · have hP : TangSimplex.complPath (K := fun i => (K i).len) ρ ⟨x, Or.inr hx⟩ =
          TangSimplex.complPath (K := fun i => (K i).len) τ ⟨x, hx⟩ := funext fun t =>
        congrArg (1 - ·) (congrArg Subtype.val
          (TangSimplex.union_toFun_right σ τ hI hd x.2.2 _ (euclid_mem_fibre hx) _ t))
      unfold TangSimplex.tangentFrame
      rw [hP]
  have hmem : ∀ (υ : TangSimplex 0 m k (fun i => (K i).len) l) (z : GraphInf
      (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l),
      z ∈ (image m k b l υ).1.2 0 ↔ ∃ (x : υ.M) (u : (Fin m → ℝ) × (Fin k → ℝ)),
        unsquashVec (squashTotal x.1).1 u ∈ verticalSpace υ.M x.1 ∧
          TangSimplex.bordPoint (K := K) υ x u = z := by
    intro υ z
    refine (((image_eq m k b l υ).2 c₀ z).trans (TangSimplex.mem_graphInf_framedPiece _)).trans
      ⟨fun ⟨x, u, _, hu, he⟩ => ⟨x, u, hu, he⟩, fun ⟨x, u, hu, he⟩ => ?_⟩
    obtain ⟨c, hc, -⟩ := TangSimplex.existsUnique_piece (K := fun i => (K i).len) υ x.2
    exact ⟨x, u, hone c ▸ hc, hu, he⟩
  ext z
  refine (hmem ρ z).trans (Iff.trans ?_ (or_congr (hmem σ z) (hmem τ z)).symm)
  constructor
  · rintro ⟨⟨x, hx | hx⟩, u, hu, rfl⟩
    · exact Or.inl ⟨⟨x, hx⟩, u, ((hσ x hx _).1).1 hu, Prod.ext rfl
        (congrArg (Bundle.TotalSpace.mk' _ PUnit.unit) ((hσ x hx _).2).symm)⟩
    · exact Or.inr ⟨⟨x, hx⟩, u, ((hτ x hx _).1).1 hu, Prod.ext rfl
        (congrArg (Bundle.TotalSpace.mk' _ PUnit.unit) ((hτ x hx _).2).symm)⟩
  · rintro (⟨⟨x, hx⟩, u, hu, rfl⟩ | ⟨⟨x, hx⟩, u, hu, rfl⟩)
    · exact ⟨⟨x, Or.inl hx⟩, u, ((hσ x hx _).1).2 hu, Prod.ext rfl
        (congrArg (Bundle.TotalSpace.mk' _ PUnit.unit) (hσ x hx _).2)⟩
    · exact ⟨⟨x, Or.inr hx⟩, u, ((hτ x hx _).1).2 hu, Prod.ext rfl
        (congrArg (Bundle.TotalSpace.mk' _ PUnit.unit) (hτ x hx _).2)⟩


end BordColimitSanity

end HigherTangle
