import Canon.Tangle.Higher.MonoidalFunctors
import Canon.HigherCat.PointedEvaluation
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.UnderlyingEmKMonoidal
import Canon.Lemmas.Tangle.Higher.EmptyLevel
import Canon.Lemmas.Tangle.Higher.ToBordPoint
import Canon.Lemmas.Tangle.Higher.TowerSquares
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests for monoidal functors out of framed tangles

* A cell of multi-index `(1)` of monoidal functors gives at the point, with no delooping direction
  or with one, a cell of the target in the last direction; its two ends lie in the path components
  of the values of the two faces.
* There are cells of monoidal functors whose two faces are different objects, told apart by their
  values at the point: the universal cell out of the product with the walking arrow, which has
  no cell in the opposite direction.
* The monoidal functors are globular: over an object in the first of the last `k` directions
  every cell is degenerate, so the levels `(0, 1)` and `(0, 0)` agree for `k = 2`.
* The tangles pointed by an empty tangle have the empty tangles as unit.
* A natural transformation of the diagrams is a monoidal functor, and evaluates at the point to
  its value there; the identity functor evaluates to the framed point and not to the empty tangle.
* A map of deloopings that sends the empty tangles to `x` is a monoidal functor into `(X, x)`,
  with the same value at the point as the pointed map it gives.
* The constant functor at the unit is monoidal, so every pointed delooping has one.
* Every monoidal functor joins its value at an empty tangle to the unit by a path, and that path
  need not be constant: the functors are coherent maps, not strict ones.
* Every element of a commutative monoid, delooped `m` times, is the value at the point of a
  monoidal functor: counting points.
* There is no monoidal functor into a target without a unit or without objects, so evaluation at
  the point is not an equivalence for every target.
* The tangles with a delooping direction, pointed, have only empty tangles as objects.
* The target of evaluation at the point is the space of objects: the core for `m = 0`, and that
  of `C` for the structures under a symmetric monoidal `C`.
* The diagram of `(X, x)` is `X` at the end of the arrow and the point at its start, and the
  arrow carries the point to the degenerate images of `x`, so it remembers `x`.
-/

namespace HigherTangle

namespace MonoidalFunctorsSanity

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat InfinityCat Bundle

variable {m k : ℕ}

/-- The monoidal functor given by a natural transformation of the diagrams. -/
noncomputable def ofNatTrans {G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (α : arrowFunctor (Tang.empty 0 m k) ⟶ G) : (Tang.monoidalFun m k G).Obj :=
  coherentNat.ofNatTrans (fst _ _ ≫ α)

/-- A natural transformation evaluates at the point to its value there. -/
theorem evalPoint_ofNatTrans {G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (α : arrowFunctor (Tang.empty 0 m k) ⟶ G) :
    (Tang.monoidalFun.evalPoint m k G).app (op ⦋0⦌) (ofNatTrans α) =
      (α.app ((1 : Fin 2), op (cellIndex (m + k) m))).app (op ⦋0⦌) (Tang.point 0 m k) :=
  coherentNat.evalAt_ofNatTrans _ _ _

/-- The identity functor of the tangles evaluates to the framed point. -/
theorem evalPoint_id :
    ((Tang.monoidalFun.evalPoint m k (arrowFunctor (Tang.empty 0 m k))).app (op ⦋0⦌)
        (ofNatTrans (𝟙 _)) :
      TangSimplex 0 m k (fun i => (cellIndex (m + k) m i).len) 0).M =
      (Tang.point 0 m k : TangSimplex 0 m k (fun i => (cellIndex (m + k) m i).len) 0).M :=
  congrArg (fun σ : TangSimplex 0 m k (fun i => (cellIndex (m + k) m i).len) 0 => σ.M)
    (evalPoint_ofNatTrans (𝟙 (arrowFunctor (Tang.empty 0 m k))))

/-- The framed point of `ℝ^0` is not the empty tangle, so the identity functor of `Tang 0 0 0`
does not evaluate to the empty tangle. -/
theorem evalPoint_id_nonempty :
    ((Tang.monoidalFun.evalPoint 0 0 (arrowFunctor (Tang.empty 0 0 0))).app (op ⦋0⦌)
        (ofNatTrans (𝟙 _)) :
      TangSimplex 0 0 0 (fun i => (cellIndex (0 + 0) 0 i).len) 0).M.Nonempty := by
  rw [evalPoint_id]
  exact ⟨(Fin.elim0, Fin.elim0, ExtSimplex.vertex 0),
    Subsingleton.elim _ _, fun b => b.elim0, fun i => i.elim0⟩

/-- A map of deloopings constant at `x` on the empty tangles is a monoidal functor into `(X, x)`;
its value at the point is the value of the map, as for the pointed map of deloopings. -/
theorem exists_obj_of_pointed {X : NUpleSimplicialSpace.{0} (m + k)} (x : X.Obj)
    (f : Tang 0 m k ⟶ X)
    (hf : Tang.empty 0 m k ≫ f = NUpleSimplicialSpace.constAt (IntN (m + k)) x) :
    ∃ Z : (Tang.monoidalFun m k (pointedDiagram X x)).Obj,
      (Tang.monoidalFun.evalPoint m k (pointedDiagram X x)).app (op ⦋0⦌) Z =
          (f.app (op (cellIndex (m + k) m))).app (op ⦋0⦌) (Tang.point 0 m k) ∧
        ∃ v : Δ[0] ⟶ pointedMapSpace (Tang.empty 0 m k) X x,
          v ≫ pointedMapSpace.evalAt (Tang.empty 0 m k) X x (op (cellIndex (m + k) m))
              (Tang.point 0 m k) =
            SSet.const ((Tang.monoidalFun.evalPoint m k (pointedDiagram X x)).app (op ⦋0⦌) Z) := by
  have w : Tang.empty 0 m k ≫ f = toUnit (IntN (m + k)) ≫
      NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{0} (m + k))) x :=
    hf.trans (NUpleSimplicialSpace.comp_constAt _ _).symm
  let α : arrowFunctor (Tang.empty 0 m k) ⟶ pointedDiagram X x :=
    arrowFunctor.homMk (toUnit _) f w
  refine ⟨ofNatTrans α, evalPoint_ofNatTrans α,
    hoPullback.lift (a := SSet.const (coherentNat.ofNatTrans f)) (b := 𝟙 Δ[0]) ?_, ?_⟩
  · rw [SSet.const_comp, coherentNat.precomp_ofNatTrans, hf, Category.id_comp]
  · rw [pointedMapSpace.evalAt, pointedMapSpace.forget, hoPullback.lift_fst_assoc,
      SSet.const_comp, coherentNat.evalAt_ofNatTrans, evalPoint_ofNatTrans α]
    rfl

/-- The constant functor at the unit is monoidal, for every pointed delooping: it carries the point
to the degenerate image of `x`, an identity of the unit. -/
theorem exists_constant {X : NUpleSimplicialSpace.{0} (m + k)} (x : X.Obj) :
    ∃ Z : (Tang.monoidalFun m k (pointedDiagram X x)).Obj,
      (Tang.monoidalFun.evalPoint m k (pointedDiagram X x)).app (op ⦋0⦌) Z =
        (X.map (toZero (cellIndex (m + k) m)).op).app (op ⦋0⦌) x := by
  obtain ⟨Z, hZ, -⟩ := exists_obj_of_pointed x (NUpleSimplicialSpace.constAt (Tang 0 m k) x)
    (NUpleSimplicialSpace.comp_constAt _ _)
  refine ⟨Z, hZ.trans ?_⟩
  have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  change (X.obj _).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
    ((X.map (toZero (cellIndex (m + k) m)).op).app (op ⦋0⦌) x) = _
  rw [h1]
  simp

/-- A monoidal functor into `(X, x)` carries every empty tangle to the unit up to a path: an edge
leads from the degenerate image of `x` to the value there. -/
theorem exists_path_unit {X : NUpleSimplicialSpace.{0} (m + k)} (x : X.Obj)
    (Z : (Tang.monoidalFun m k (pointedDiagram X x)).Obj)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) (I : ((IntN (m + k)).obj K) _⦋0⦌) :
    ∃ p : Δ[1] ⟶ X.obj K,
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ p =
          (SSet.const ((X.map (toZero K.unop).op).app (op ⦋0⦌) x) : Δ[0] ⟶ X.obj K) ∧
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ p =
          (SSet.const ((coherentHom.evalAt
            (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
            (F := arrowFunctor (Tang.empty 0 m k)) (G := pointedDiagram X x) ((1 : Fin 2), K)
            (((Tang.empty 0 m k).app K).app (op ⦋0⦌) I)).app (op ⦋0⦌) Z) :
              Δ[0] ⟶ X.obj K) := by
  let f : ((0 : Fin 2), K) ⟶ ((1 : Fin 2), K) := (homOfLE (Fin.zero_le 1), 𝟙 K)
  let P := (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙
    (tailIndex m k).op) ⋙ (NUpleSimplicialSpace.cell.{0} k).obj (zeroIndex k)
  let F := arrowFunctor (Tang.empty 0 m k) ⊗ P
  let v : F.obj ((0 : Fin 2), K) _⦋0⦌ :=
    ⟨I, ULift.up (Quot.mk _ (toZero ((tailIndex m k).obj K.unop)))⟩
  refine ⟨coherentNat.edge (F := F) (G := pointedDiagram X x) Z f v,
    (coherentNat.const_zero_comp_edge (F := F) (G := pointedDiagram X x) Z f v).trans ?_,
    (coherentNat.const_one_comp_edge (F := F) (G := pointedDiagram X x) Z f v).trans ?_⟩
  · have hf : (pointedDiagram X x).map f =
        (SSet.const ((X.map (toZero K.unop).op).app (op ⦋0⦌) x) :
          (pointedDiagram X x).obj (0, K) ⟶ (pointedDiagram X x).obj (1, K)) :=
      (congrArg (_ ≫ ·) (X.map_id K)).trans (Category.comp_id _)
    rw [hf]
    exact SSet.comp_const _ _
  · have hv : (F.map f).app (op ⦋0⦌) v =
        (⟨((Tang.empty 0 m k).app K).app (op ⦋0⦌) I,
          ULift.up (Quot.mk _ (toZero ((tailIndex m k).obj K.unop)))⟩ :
            F.obj ((1 : Fin 2), K) _⦋0⦌) := by
      refine Prod.ext ?_ ?_
      · change ((Tang 0 m k).map (𝟙 K)).app (op ⦋0⦌) (((Tang.empty 0 m k).app K).app (op ⦋0⦌) I) = _
        rw [CategoryTheory.Functor.map_id]
        rfl
      · exact congrArg (fun g => ULift.up (Quot.mk _ g)) (funext fun _ => Subsingleton.elim _ _)
    rw [hv]
    exact (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
      (SSet.yonedaEquiv.symm_apply_eq.2 (SSet.yonedaEquiv_const _).symm)

/-- The space with two objects joined by a unique edge in each direction, a contractible one. -/
def pairSpace : SSet.{0} := nerve (Codiscrete Bool)

/-- The simplex of the pair space with the vertices `b`. -/
def toPairSpace {n : ℕ} (b : Fin (n + 1) → Bool) : Δ[n] ⟶ pairSpace where
  app _ := ↾fun t => Codiscrete.functor fun j => b ((SSet.stdSimplex.objEquiv t).toOrderHom j)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

theorem map_toPairSpace {n l : ℕ} (θ : ⦋l⦌ ⟶ ⦋n⦌) (b : Fin (n + 1) → Bool) :
    SSet.stdSimplex.map θ ≫ toPairSpace b = toPairSpace (fun j => b (θ.toOrderHom j)) := rfl

/-- A monoidal functor need carry the empty tangles to the unit only up to coherent homotopy:
into a contractible delooping with a second object, one has that object as value at every empty
tangle and at the point. -/
theorem exists_empty_ne_unit :
    ∃ (X : NUpleSimplicialSpace.{0} (m + k)) (x : X.Obj)
      (Z : (Tang.monoidalFun m k (pointedDiagram X x)).Obj),
      (Tang.monoidalFun.evalPoint m k (pointedDiagram X x)).app (op ⦋0⦌) Z ≠
          (X.map (toZero (cellIndex (m + k) m)).op).app (op ⦋0⦌) x ∧
      ∀ (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) (I : ((IntN (m + k)).obj K) _⦋0⦌),
        (coherentHom.evalAt
          (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
          (F := arrowFunctor (Tang.empty 0 m k)) (G := pointedDiagram X x) ((1 : Fin 2), K)
          (((Tang.empty 0 m k).app K).app (op ⦋0⦌) I)).app (op ⦋0⦌) Z ≠
            (X.map (toZero K.unop).op).app (op ⦋0⦌) x := by
  let X : NUpleSimplicialSpace.{0} (m + k) := NUpleSimplicialSpace.const (m + k) pairSpace
  let x : X.Obj := ComposableArrows.mk₀ (Codiscrete.mk false)
  let G := pointedDiagram X x
  let out : ∀ (d : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ) {n : ℕ},
      (Fin (n + 1) → Bool) → ((Δ[n] : SSet.{0}) ⟶ G.obj d) := fun d {n} b =>
    match d with
    | (0, _) => toUnit _
    | (1, _) => toPairSpace b
  let flag : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ → Bool := fun d => decide (d.1 = 1)
  have hout : ∀ {d d' : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ} (f : d ⟶ d') {n : ℕ}
      (b : Fin (n + 1) → Bool), (d.1 = 0 → ∀ j, b j = false) →
      out d b ≫ G.map f = out d' b := by
    rintro ⟨i, K⟩ ⟨i', K'⟩ ⟨f, g⟩ n b hb
    fin_cases i <;> fin_cases i'
    · exact toUnit_unique _ _
    · refine SSet.hom_ext_iff.2 fun q => ?_
      ext t
      exact CategoryTheory.Functor.ext (fun j => congrArg Codiscrete.mk (hb rfl _).symm)
        fun _ _ _ => Subsingleton.elim _ _
    · exact absurd (leOfHom f) (Fin.not_le.2 Nat.one_pos)
    · rfl
  let φ : CoherentFamily (arrowFunctor (Tang.empty 0 m k) ⊗
      ((CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op) ⋙
        (NUpleSimplicialSpace.cell.{0} k).obj (zeroIndex k))) G Δ[0] := fun n σ =>
    snd _ _ ≫ fst _ _ ≫ out σ.right fun j => flag (σ.obj j)
  have hφ : φ.IsCoherent := by
    intro l n θ σ
    have h := hout (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last l)))))
      (fun j => flag (σ.obj (θ.toOrderHom j))) fun h0 j => by
        have hle : (σ.obj (θ.toOrderHom j)).1 ≤ (σ.obj (θ.toOrderHom (Fin.last l))).1 :=
          leOfHom (σ.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last j)))).1
        simp only [flag, decide_eq_false_iff_not]
        omega
    have hmap : ∀ d : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ,
        out d (fun j => flag (σ.obj (θ.toOrderHom j))) =
          SSet.stdSimplex.map θ ≫ out d fun j => flag (σ.obj j) := by
      rintro ⟨i, K⟩
      fin_cases i
      · exact toUnit_unique _ _
      · rfl
    refine SSet.hom_ext_iff.2 fun q => ?_
    ext ⟨a, t, e⟩
    exact congrArg (fun g => (ConcreteCategory.hom (g.app q)) t) (h.trans (hmap σ.right))
  refine ⟨X, x, ⟨φ, hφ⟩, fun h => ?_, fun K I h => ?_⟩
  · exact Bool.noConfusion (congrArg (fun t => (t.obj 0).as) h : (true : Bool) = false)
  · exact Bool.noConfusion (congrArg (fun t => (t.obj 0).as) h : (true : Bool) = false)

/-- There is no monoidal functor into a target whose unit diagram has an empty level. -/
theorem isEmpty_obj_of_isEmpty_unit
    (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) [h : IsEmpty (G.obj (0, K) _⦋0⦌)] :
    IsEmpty (Tang.monoidalFun m k G).Obj :=
  ⟨fun Z => h.false ((coherentHom.evalAt
    (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
    (F := arrowFunctor (Tang.empty 0 m k)) ((0 : Fin 2), K)
    (fun _ => standardIntervals _ 0)).app (op ⦋0⦌) Z)⟩

/-- There is no monoidal functor into a target without objects. -/
theorem isEmpty_obj_of_isEmpty
    (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    [h : IsEmpty (G.obj (1, op (cellIndex (m + k) m)) _⦋0⦌)] :
    IsEmpty (Tang.monoidalFun m k G).Obj :=
  ⟨fun Z => h.false ((Tang.monoidalFun.evalPoint m k G).app (op ⦋0⦌) Z)⟩

/-- Evaluation at the point is not an equivalence for every target: with no unit there is no
monoidal functor, while the target can still have an object. -/
theorem exists_not_isWeakEquivalence_evalPoint :
    ∃ G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0},
      ¬ IsWeakEquivalence (Tang.monoidalFun.evalPoint m k G) := by
  let E : SSet.{0} := (Functor.const _).obj PEmpty
  let f : E ⟶ 𝟙_ SSet.{0} := toUnit _
  refine ⟨arrowFunctor ((Functor.const (Fin (m + k) → SimplexCategory)ᵒᵖ).map f), fun h => ?_⟩
  have hE : IsEmpty (E _⦋0⦌) := inferInstanceAs (IsEmpty PEmpty)
  have := @isEmpty_obj_of_isEmpty_unit m k
    (arrowFunctor ((Functor.const (Fin (m + k) → SimplexCategory)ᵒᵖ).map f))
    (op (cellIndex (m + k) m)) hE
  obtain ⟨a, -⟩ := (HigherCat.IsWeakEquivalence.bijective_mapπ₀ h).2
    (SSet.π₀.mk (X := 𝟙_ SSet.{0}) PUnit.unit)
  obtain ⟨a', rfl⟩ := SSet.π₀.mk_surjective a
  exact this.false a'

/-- The two ends of the diagram of a pointed delooping. -/
theorem pointedDiagram_obj {X : NUpleSimplicialSpace.{0} (m + k)} (x : X.Obj)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    (pointedDiagram X x).obj (1, K) = X.obj K ∧ (pointedDiagram X x).obj (0, K) = 𝟙_ SSet.{0} :=
  ⟨rfl, rfl⟩

/-- The arrow of the diagram of `(X, x)` carries the point to the degenerate image of `x`. -/
theorem pointedDiagram_map {X : NUpleSimplicialSpace.{0} (m + k)} (x : X.Obj)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) (p : (𝟙_ SSet.{0}) _⦋0⦌) :
    (((pointedDiagram X x).map
        ((homOfLE (Fin.zero_le 1), 𝟙 K) : ((0 : Fin 2), K) ⟶ ((1 : Fin 2), K))).app (op ⦋0⦌) p :
        (X.obj K) _⦋0⦌) =
      (X.map (toZero K.unop).op).app (op ⦋0⦌) x := by
  have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  change (X.map (𝟙 K)).app (op ⦋0⦌)
    ((X.obj K).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
      ((X.map (toZero K.unop).op).app (op ⦋0⦌) x)) = _
  rw [h1]
  simp

/-- With no delooping direction the target of evaluation at the point is the core. -/
theorem evalPoint_target_eq_core {k : ℕ} (X : NUpleSimplicialSpace.{0} (0 + k)) (x : X.Obj) :
    (pointedDiagram X x).obj ((1 : Fin 2), op (cellIndex (0 + k) 0)) = X.core :=
  congrArg (fun K => X.obj (op K)) (funext fun _ => if_neg (Nat.not_lt_zero _))

/-- For the `E_m`-monoidal structure under a symmetric monoidal `C`, whatever `m`, the target of
evaluation at the point is the space of objects of `C`. -/
theorem evalPoint_target_underlyingEm (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) :
    (underlyingEm.pointed m C).obj ((1 : Fin 2), op (cellIndex (m + k) m)) = (C.obj (1 : ℕ)).core := by
  have h1 : DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [headIndex, selectIndex, cellIndex]
  have h2 : (tailIndex m k).obj (cellIndex (m + k) m) = zeroIndex k :=
    funext fun j => by simp [tailIndex, selectIndex, cellIndex, zeroIndex]
  exact (congrArg (fun n : ℕ => (C.obj n).obj (op ((tailIndex m k).obj (cellIndex (m + k) m)))) h1).trans
    (congrArg (fun K => (C.obj (1 : ℕ)).obj (op K)) h2)
/-- The unit of the `m`-fold delooping of a commutative monoid. -/
noncomputable def zeroObj (m : ℕ) (M : Type) [AddCommMonoid M] :
    (underlyingEm m ((gammaConst 0).obj (AddCommMonCat.of M))).Obj :=
  fun _ => (0 : M)

/-- The `m`-fold delooping of a commutative monoid is `m`-monoidal, and for each of its elements
`c` counting points is a monoidal functor out of the tangles of dimension zero in `ℝ^m` with the
value `c` at the point: evaluation at the point is onto. -/
theorem exists_obj_countPoints (m : ℕ) (M : Type) [AddCommMonoid M] (c : M) :
    IsKMonoidal m 0 (underlyingEm m ((gammaConst 0).obj (AddCommMonCat.of M))) ∧
      ∃ Z : (Tang.monoidalFun m 0 (pointedDiagram _ (zeroObj m M))).Obj,
        Nonempty (Fin (DeltaN.numCells ((headIndex m 0).obj (cellIndex (m + 0) m)))) ∧
        ((Tang.monoidalFun.evalPoint m 0 (pointedDiagram _ (zeroObj m M))).app (op ⦋0⦌) Z :
          Fin (DeltaN.numCells ((headIndex m 0).obj (cellIndex (m + 0) m))) → M) = fun _ => c := by
  refine ⟨underlyingEm.isKMonoidal m (isSymmetricMonoidalComplete_gammaConst 0 M), ?_⟩
  let C := (gammaConst 0).obj (AddCommMonCat.of M)
  let F : PBordFrGamma 0 0 ⟶ C := PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) c
  let f : Tang 0 m 0 ⟶ underlyingEm m C :=
    Tang.toBord m 0 ≫ Functor.whiskerLeft (deloopIndex m 0) (Functor.uncurry.map F)
  have hf : Tang.empty 0 m 0 ≫ f =
      NUpleSimplicialSpace.constAt (IntN (m + 0)) (zeroObj m M) := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (empty_comp_toBord m 0)).trans ?_)
    ext K L I : 6
    funext β
    let p := ((intsToBord m 0).app K).app L I
    let g : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
    refine Eq.trans (b := (0 : M)) ?_ ?_
    · refine (congrArg (· • c) ((StableStrTuple.ncard_vertexPoints_reindex _ _ β).trans
        (StableStrTuple.ncard_vertexPoints_gamma
        ((deloopIndexUnit m 0).app K).1.hom.toFun p β))).trans ?_
      exact (congrArg (· • c) (Finset.sum_eq_zero fun b _ => b.elim0)).trans (zero_smul _ _)
    · exact (Finset.sum_eq_zero (f := fun b : Fin _ =>
        if ((deloopIndex m 0).map (toZero K.unop).op).1.hom.toFun b.succ = β.succ then (0 : M) else 0)
        (s := Finset.univ) fun b _ => ite_self _).symm
  obtain ⟨Z, hZ, -⟩ := exists_obj_of_pointed (zeroObj m M) f hf
  refine ⟨Z, ⟨DeltaN.cellEquiv _ fun i => ⟨0, ?_⟩⟩, hZ.trans (funext fun β => ?_)⟩
  · simp [headIndex, selectIndex, cellIndex]
  · have h : GraphInf.vertexPoints ((((Tang.toBord m 0).app (op (cellIndex (m + 0) m))).app
        (op ⦋0⦌) (Tang.point 0 m 0) :
      StableStrTuple (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
        0 0 (DeltaN.numCells ((headIndex m 0).obj (cellIndex (m + 0) m)))
        (fun j => ((tailIndex m 0).obj (cellIndex (m + 0) m) j).len) 0).1.2 β) =
        {((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0)} := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hy⟩
        obtain ⟨h1, -, -, -⟩ := (Tang.mem_toBord_tangPoint β z).1 hz
        exact Prod.ext h1 (Prod.ext (Subsingleton.elim _ _) hy)
      · rintro rfl
        exact ⟨⟨((((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0), (0, 0)),
            TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 0)),
          (Tang.mem_toBord_tangPoint β _).2 ⟨rfl, fun i => i.elim0, rfl, rfl⟩, rfl⟩, rfl⟩
    exact (congrArg (fun n : ℕ => n • c)
      ((congrArg Set.ncard h).trans (Set.ncard_singleton _))).trans (one_smul ℕ c)

/-- A cell of the multi-index `(1)` of functors out of the framed tangles in `ℝ^0 × ℝ^1` gives an
arrow of the target at the point: its two ends lie in the path components of the values at the
point of the two faces of the cell. -/
theorem exists_arrow_evalPoint_faces
    (G : Fin 2 × (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (Z : ((Tang.monoidalFun 0 1 G).obj (op fun _ => ⦋1⦌)) _⦋0⦌) :
    ∃ e : (G.obj ((1 : Fin 2), op fun _ => ⦋1⦌)) _⦋0⦌, ∀ i : Fin 2,
      SSet.π₀.mk ((G.map ((𝟙 (1 : Fin 2),
          (show cellIndex (0 + 1) 0 ⟶ fun _ => ⦋1⦌ from
            fun _ => SimplexCategory.const _ _ i).op) :
          ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶ ((1 : Fin 2), op (cellIndex (0 + 1) 0)))).app (op ⦋0⦌) e) =
        SSet.π₀.mk ((Tang.monoidalFun.evalPoint 0 1 G).app (op ⦋0⦌)
          (((Tang.monoidalFun 0 1 G).map (show zeroIndex 1 ⟶ fun _ => ⦋1⦌ from
            fun _ => SimplexCategory.const _ _ i).op).app (op ⦋0⦌) Z)) := by
  let P := CategoryTheory.Prod.snd (Fin 2) (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⋙ (tailIndex 0 1).op
  let F := arrowFunctor (Tang.empty 0 0 1) ⊗
    (P ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj fun _ => ⦋1⦌)
  let σ : (fun _ : Fin (0 + 1) => (⦋1⦌ : SimplexCategory)) ⟶ cellIndex (0 + 1) 0 :=
    fun _ => SimplexCategory.const _ _ 0
  let x : F.obj ((1 : Fin 2), op fun _ => ⦋1⦌) _⦋0⦌ :=
    ⟨((Tang 0 0 1).map σ.op).app (op ⦋0⦌) (Tang.point 0 0 1),
      ULift.up (Quot.mk _ fun _ => 𝟙 _)⟩
  refine ⟨(coherentNat.evalAt (F := F) (G := G) ((1 : Fin 2), op fun _ => ⦋1⦌) x).app (op ⦋0⦌) Z,
    fun i => ?_⟩
  let δ : cellIndex (0 + 1) 0 ⟶ fun _ => ⦋1⦌ := fun _ => SimplexCategory.const _ _ i
  refine (MonoidalFunSanity.π₀_mk_evalAt_map (F := F) (G := G) Z
    ((𝟙 (1 : Fin 2), δ.op) : ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶
      ((1 : Fin 2), op (cellIndex (0 + 1) 0))) x).symm.trans (congrArg SSet.π₀.mk ?_)
  let v : zeroIndex 1 ⟶ fun _ => ⦋1⦌ := fun _ => SimplexCategory.const _ _ i
  let X : (F.obj ((1 : Fin 2), op (cellIndex (0 + 1) 0))) _⦋0⦌ :=
    ⟨Tang.point 0 0 1,
      ULift.up (Quot.mk _ (toZero ((tailIndex 0 1).obj (cellIndex (0 + 1) 0)) ≫ v))⟩
  have hσ : δ ≫ σ = 𝟙 (cellIndex (0 + 1) 0) := funext fun j =>
    SimplexCategory.isTerminalZero.hom_ext _ _
  have hx : (F.map ((𝟙 (1 : Fin 2), δ.op) : ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶
      ((1 : Fin 2), op (cellIndex (0 + 1) 0)))).app (op ⦋0⦌) x = X := by
    refine _root_.Prod.ext ?_ (congrArg ULift.up (congrArg (Quot.mk _) (funext fun j => ?_)))
    · change ((Tang 0 0 1).map δ.op).app (op ⦋0⦌)
        (((Tang 0 0 1).map σ.op).app (op ⦋0⦌) (Tang.point 0 0 1)) = Tang.point 0 0 1
      have h : (Tang 0 0 1).map σ.op ≫ (Tang 0 0 1).map δ.op = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, hσ, op_id, CategoryTheory.Functor.map_id]
      exact congrArg (fun f => f (Tang.point 0 0 1))
        (congrArg (fun f => ConcreteCategory.hom (NatTrans.app f (op ⦋0⦌))) h)
    · rfl
  rw [hx]
  rfl

/-- The morphism from the level `(1, 0)` of the point to `(1, 1)` at the end `i` of the last
direction. -/
noncomputable def pointEnd (i : Fin 2) : cellIndex (1 + 1) 1 ⟶ fun _ => ⦋1⦌ :=
  fun j => if h : (j : ℕ) < 1 then eqToHom (if_pos h) else SimplexCategory.const _ _ i

/-- With one delooping direction the cells still lie in the last direction: a cell of the
multi-index `(1)` of functors out of the framed tangles in `ℝ^1 × ℝ^1` gives a cell of the target
over `(1, 1)` whose ends in the last direction lie in the path components of the values at the
point of the two faces. -/
theorem exists_cell_evalPoint_faces_one
    (G : Fin 2 × (Fin (1 + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (Z : ((Tang.monoidalFun 1 1 G).obj (op fun _ => ⦋1⦌)) _⦋0⦌) :
    ∃ e : (G.obj ((1 : Fin 2), op fun _ => ⦋1⦌)) _⦋0⦌, ∀ i : Fin 2,
      SSet.π₀.mk ((G.map ((𝟙 (1 : Fin 2),
          (show cellIndex (1 + 1) 1 ⟶ fun _ => ⦋1⦌ from fun j =>
            if h : (j : ℕ) < 1 then eqToHom (if_pos h) else SimplexCategory.const _ _ i).op) :
          ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶ ((1 : Fin 2), op (cellIndex (1 + 1) 1)))).app (op ⦋0⦌) e) =
        SSet.π₀.mk ((Tang.monoidalFun.evalPoint 1 1 G).app (op ⦋0⦌)
          (((Tang.monoidalFun 1 1 G).map (show zeroIndex 1 ⟶ fun _ => ⦋1⦌ from
            fun _ => SimplexCategory.const _ _ i).op).app (op ⦋0⦌) Z)) := by
  let P := CategoryTheory.Prod.snd (Fin 2) (Fin (1 + 1) → SimplexCategory)ᵒᵖ ⋙ (tailIndex 1 1).op
  let F := arrowFunctor (Tang.empty 0 1 1) ⊗
    (P ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj fun _ => ⦋1⦌)
  let σ : (fun _ : Fin (1 + 1) => (⦋1⦌ : SimplexCategory)) ⟶ cellIndex (1 + 1) 1 :=
    fun j => if h : (j : ℕ) < 1 then eqToHom (if_pos h).symm else SimplexCategory.const _ _ 0
  let x : F.obj ((1 : Fin 2), op fun _ => ⦋1⦌) _⦋0⦌ :=
    ⟨((Tang 0 1 1).map σ.op).app (op ⦋0⦌) (Tang.point 0 1 1),
      ULift.up (Quot.mk _ fun _ => 𝟙 _)⟩
  refine ⟨(coherentNat.evalAt (F := F) (G := G) ((1 : Fin 2), op fun _ => ⦋1⦌) x).app (op ⦋0⦌) Z,
    fun i => ?_⟩
  let δ : cellIndex (1 + 1) 1 ⟶ fun _ => ⦋1⦌ := pointEnd i
  refine (MonoidalFunSanity.π₀_mk_evalAt_map (F := F) (G := G) Z
    ((𝟙 (1 : Fin 2), δ.op) : ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶
      ((1 : Fin 2), op (cellIndex (1 + 1) 1))) x).symm.trans (congrArg SSet.π₀.mk ?_)
  let v : zeroIndex 1 ⟶ fun _ => ⦋1⦌ := fun _ => SimplexCategory.const _ _ i
  let X : (F.obj ((1 : Fin 2), op (cellIndex (1 + 1) 1))) _⦋0⦌ :=
    ⟨Tang.point 0 1 1,
      ULift.up (Quot.mk _ (toZero ((tailIndex 1 1).obj (cellIndex (1 + 1) 1)) ≫ v))⟩
  have hσ : δ ≫ σ = 𝟙 (cellIndex (1 + 1) 1) := funext fun j => by
    change pointEnd i j ≫ σ j = 𝟙 _
    by_cases h : (j : ℕ) < 1
    · simp only [pointEnd, σ, dif_pos h]
      exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    · have hz : cellIndex (1 + 1) 1 j = ⦋0⦌ := if_neg h
      have : Subsingleton (cellIndex (1 + 1) 1 j ⟶ cellIndex (1 + 1) 1 j) := by
        rw [hz]
        exact ⟨SimplexCategory.isTerminalZero.hom_ext⟩
      exact Subsingleton.elim _ _
  have hx : (F.map ((𝟙 (1 : Fin 2), δ.op) : ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶
      ((1 : Fin 2), op (cellIndex (1 + 1) 1)))).app (op ⦋0⦌) x = X := by
    refine _root_.Prod.ext ?_ (congrArg ULift.up (congrArg (Quot.mk _) (funext fun j => ?_)))
    · change ((Tang 0 1 1).map δ.op).app (op ⦋0⦌)
        (((Tang 0 1 1).map σ.op).app (op ⦋0⦌) (Tang.point 0 1 1)) = Tang.point 0 1 1
      have h : (Tang 0 1 1).map σ.op ≫ (Tang 0 1 1).map δ.op = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, hσ, op_id, CategoryTheory.Functor.map_id]
      exact congrArg (fun f => f (Tang.point 0 1 1))
        (congrArg (fun f => ConcreteCategory.hom (NatTrans.app f (op ⦋0⦌))) h)
    · fin_cases j
      rfl
  rw [hx]
  rfl

/-- The cells are neither all degenerate nor invertible: into the product of the unit diagram with
the walking arrow there is a cell of multi-index `(1)` whose two faces have values at the point in
different path components, and no cell runs from the second of these components to the first. -/
theorem exists_cell_evalPoint_ne :
    ∃ (G : Fin 2 × (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
      (Z : ((Tang.monoidalFun 0 1 G).obj (op fun _ => ⦋1⦌)) _⦋0⦌),
      let face := fun (i : Fin 2) (Y : ((Tang.monoidalFun 0 1 G).obj (op fun _ => ⦋1⦌)) _⦋0⦌) =>
        SSet.π₀.mk ((Tang.monoidalFun.evalPoint 0 1 G).app (op ⦋0⦌)
          (((Tang.monoidalFun 0 1 G).map (show zeroIndex 1 ⟶ fun _ => ⦋1⦌ from
            fun _ => SimplexCategory.const _ _ i).op).app (op ⦋0⦌) Y))
      face 0 Z ≠ face 1 Z ∧ ∀ Y, ¬ (face 0 Y = face 1 Z ∧ face 1 Y = face 0 Z) := by
  let P := CategoryTheory.Prod.snd (Fin 2) (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⋙ (tailIndex 0 1).op
  let W : Fin 2 × (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
    P ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj fun _ => ⦋1⦌
  let G := arrowFunctor (Tang.empty 0 0 1) ⊗ W
  let Z : ((Tang.monoidalFun 0 1 G).obj (op fun _ => ⦋1⦌)) _⦋0⦌ := coherentNat.ofNatTrans (𝟙 G)
  let f : (W.obj ((1 : Fin 2), op (cellIndex (0 + 1) 0))) _⦋0⦌ → ℕ := fun y =>
    Quot.lift (fun g : (P.obj ((1 : Fin 2), op (cellIndex (0 + 1) 0))).unop ⟶ fun _ => ⦋1⦌ =>
        ((g 0).toOrderHom 0 : ℕ))
      (by
        rintro a b ⟨j, hj, -⟩
        exact congrArg (fun g => ((g.toOrderHom 0 : Fin 2) : ℕ))
          (hj 0 (le_of_eq (Subsingleton.elim _ _))))
      y.down
  let q : G.obj ((1 : Fin 2), op (cellIndex (0 + 1) 0)) ⟶
      W.obj ((1 : Fin 2), op (cellIndex (0 + 1) 0)) :=
    (snd (arrowFunctor (Tang.empty 0 0 1)) W).app _
  let c := SSet.π₀.lift (fun y => f (q.app (op ⦋0⦌) y)) fun x₀ x₁ E =>
    congrArg f ((E.map q).src_eq.symm.trans (E.map q).tgt_eq)
  refine ⟨G, Z, fun h => absurd (show (0 : ℕ) = 1 from congrArg c h) Nat.zero_ne_one, ?_⟩
  rintro Y ⟨h₀, h₁⟩
  obtain ⟨⟨a, ⟨w⟩⟩, he⟩ := exists_arrow_evalPoint_faces G Y
  revert he
  refine Quot.inductionOn w fun g he => ?_
  have hle : ((g 0).toOrderHom 0 : ℕ) ≤ ((g 0).toOrderHom 1 : ℕ) :=
    (g 0).toOrderHom.monotone (Fin.zero_le 1)
  have e₀ : ((g 0).toOrderHom 0 : ℕ) = 1 := congrArg c ((he 0).trans h₀)
  have e₁ : ((g 0).toOrderHom 1 : ℕ) = 0 := congrArg c ((he 1).trans h₁)
  omega

/-- A walking cell whose multi-index starts with `0` is the point. -/
theorem isIso_cell_map_toZero {n : ℕ} {K : Fin (n + 1) → SimplexCategory} (hK : K 0 = ⦋0⦌) :
    IsIso ((NUpleSimplicialSpace.cell.{0} (n + 1)).map (toZero K)) := by
  have hsub : ∀ (j : Fin (n + 1)), K j = ⦋0⦌ → ∀ a, Subsingleton (a ⟶ K j) := fun j hj a => by
    rw [hj]
    exact ⟨SimplexCategory.isTerminalZero.hom_ext⟩
  have hrel : ∀ {l : Fin (n + 1) → SimplexCategory} (f g : l ⟶ K),
      NUpleSimplicialSpace.CellRel f g := fun {l} f g => by
    have := hsub 0 hK (l 0)
    exact ⟨0, fun j hj => by obtain rfl := le_antisymm hj (Fin.zero_le j); exact Subsingleton.elim _ _,
      0, Subsingleton.elim _ _⟩
  have : ∀ l, IsIso (((NUpleSimplicialSpace.cellSet (n + 1)).map (toZero K)).app l) := fun l => by
    rw [isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · rintro ⟨f⟩ ⟨g⟩ -
      exact Quot.sound (hrel f g)
    · rintro ⟨f⟩
      exact ⟨Quot.mk _ fun j => (l.unop j).const (K j) 0, congrArg (Quot.mk _)
        (funext fun j => SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  have : IsIso ((NUpleSimplicialSpace.cellSet (n + 1)).map (toZero K)) :=
    NatIso.isIso_of_isIso_app _
  exact Functor.map_isIso ((Functor.whiskeringRight (Fin (n + 1) → SimplexCategory)ᵒᵖ _ _).obj
    (uliftFunctor.{0, 0} ⋙ SimplicialObject.const (Type))) _

/-- The cells of monoidal functors are globular: at a multi-index that starts with `0` in the last
directions, as `(0, 1)` for two of them, the space of cells is the space of objects, through
degeneration. -/
theorem isIso_map_toZero_of_apply_zero {m k : ℕ}
    (G : Fin 2 × (Fin (m + (k + 1)) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    {K : Fin (k + 1) → SimplexCategory} (hK : K 0 = ⦋0⦌) :
    IsIso ((Tang.monoidalFun m (k + 1) G).map (toZero K).op) := by
  have := isIso_cell_map_toZero hK
  let α := arrowFunctor (Tang.empty 0 m (k + 1)) ◁ Functor.whiskerLeft
    (CategoryTheory.Prod.snd (Fin 2) (Fin (m + (k + 1)) → SimplexCategory)ᵒᵖ ⋙
      (tailIndex m (k + 1)).op) ((NUpleSimplicialSpace.cell.{0} (k + 1)).map (toZero K))
  have : IsIso α := inferInstance
  change IsIso (coherentNat.precomp α G)
  exact ⟨coherentNat.precomp (inv α) G,
    by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
    by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩

/-- The tangles pointed by the empty tangle: at every level the unit is an empty tangle. -/
theorem pointedDiagram_empty_M (m k : ℕ) (I : ((IntN (m + k)).obj (op (zeroIndex (m + k)))) _⦋0⦌)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) (p : (𝟙_ SSet.{0}) _⦋0⦌) :
    ((((pointedDiagram (Tang 0 m k)
        (((Tang.empty 0 m k).app (op (zeroIndex (m + k)))).app (op ⦋0⦌) I)).map
        ((homOfLE (Fin.zero_le 1), 𝟙 K) : ((0 : Fin 2), K) ⟶ ((1 : Fin 2), K))).app (op ⦋0⦌) p :
        ((Tang 0 m k).obj K) _⦋0⦌) : TangSimplex 0 m k (fun i => (K.unop i).len) 0).M = ∅ := by
  refine (congrArg (fun σ : TangSimplex 0 m k (fun i => (K.unop i).len) 0 => σ.M)
    (pointedDiagram_map _ K p)).trans ?_
  exact Set.eq_empty_iff_forall_notMem.2 fun z hz => hz.1

/-- The pointed tangles with a delooping direction are a delooping: at the end of the arrow every
object is an empty tangle, and the space of objects is contractible. -/
theorem pointedDiagram_tang_objects {m k : ℕ} (hm : 0 < m)
    (x : NUpleSimplicialSpace.Obj (Tang 0 m k)) :
    IsWeakEquivalence
        (toUnit ((pointedDiagram (Tang 0 m k) x).obj ((1 : Fin 2), op (zeroIndex (m + k))))) ∧
      ∀ σ : (pointedDiagram (Tang 0 m k) x).obj ((1 : Fin 2), op (zeroIndex (m + k))) _⦋0⦌,
        (σ : TangSimplex 0 m k (fun i => (zeroIndex (m + k) i).len) 0).M = ∅ :=
  ⟨Tang.isWeakEquivalence_toUnit_of_len_eq_zero (op (zeroIndex (m + k))) ⟨0, by omega⟩ hm rfl,
    fun σ => TangSimplex.M_eq_empty σ ⟨0, by omega⟩ hm rfl⟩

end MonoidalFunctorsSanity

end HigherTangle
