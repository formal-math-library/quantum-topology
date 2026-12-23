import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherCat.PointedEvaluation
import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.HigherCat.CoherentMapComp
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.GammaMonoidZero
import Canon.Lemmas.HigherCat.UnderlyingEmKMonoidal
import Canon.Lemmas.StandardForms.AnySize.CoherentHomLift
import Canon.Lemmas.Tangle.Higher.ToBordPoint
import Canon.Lemmas.Tangle.Higher.TowerSquares
import Canon.StandardForms.AnySize.Tangles
import Canon.Tangle.Higher.MonoidalFunctors
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests for monoidal functors out of lifted framed tangles

* In the lowest universe the pointed diagrams, the functors out of the lifted tangles and their
  evaluation at the point are the ones without lifting; in every universe the functors into the lift
  of a small target are the lifts of those.
* In every universe the simplices of the lifted tangles are the tangles, and their units the empty
  tangles.
* A natural transformation of the diagrams is a monoidal functor, and evaluates at the point to its
  value there; the identity functor evaluates to the lift of the framed point, which is not empty.
* A map of deloopings that sends the empty tangles to `x` is a monoidal functor into `(X, x)`, with
  the same value at the point as the pointed map it gives.  The constant one at `x` is an example.
* Every monoidal functor joins its value at an empty tangle to the unit by a path, and that path
  need not be constant: the functors are coherent maps, not strict ones.
* Every element of a commutative monoid of any universe, delooped `m` times, is the value at the
  point of a monoidal functor: counting points.
* There is no monoidal functor into a target without a unit or without objects, so evaluation at
  the point is not an equivalence for every target.
* The diagram of `(X, x)` is `X` at the end of the arrow and the point at its start, and the arrow
  carries the point to the degenerate images of `x`, so it remembers `x`.
* The target of evaluation at the point is the space of objects: the core for `m = 0`, and that of
  `C` for the structures under a symmetric monoidal `C`.
* A cell of multi-index `(1)` of monoidal functors gives at the point a cell of the target in the
  last direction; its two ends lie in the path components of the values of the two faces.  There are
  cells with different faces and no cell in the opposite direction.
* The monoidal functors are globular: over an object in the first of the last `k` directions every
  cell is degenerate.
-/

namespace StandardForms.AnySize

namespace TanglesSanity

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Bundle
open HigherBord HigherCat HigherTangle InfinityCat

universe w

variable {m k : ℕ}

/-- In the lowest universe the pointed diagram is the small one. -/
theorem pointedDiagram_eq (X : NUpleSimplicialSpace.{0} (m + k)) (x : X.Obj) :
    pointedDiagram X x = HigherTangle.pointedDiagram X x :=
  rfl

/-- The map from the small tangles with their empty tangles to their lift in the lowest universe. -/
noncomputable def up (m k : ℕ) : arrowFunctor (Tang.empty 0 m k) ⟶ liftTang.{0} m k where
  app d := { app := fun c => ↾ULift.up }
  naturality d d' f := rfl

/-- The map back from the lift in the lowest universe. -/
noncomputable def down (m k : ℕ) : liftTang.{0} m k ⟶ arrowFunctor (Tang.empty 0 m k) where
  app d := { app := fun c => ↾ULift.down }
  naturality d d' f := rfl

/-- In the lowest universe the functors out of lifted tangles are compared with the small ones. -/
noncomputable def compare (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    liftedMonoidalFun m k G ⟶ Tang.monoidalFun m k G where
  app _ := coherentNat.precomp (up m k ▷ _) G
  naturality _ _ _ := rfl

/-- In the lowest universe the functors out of lifted tangles are those out of the small ones. -/
theorem isIso_compare (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    IsIso (compare G) :=
  ⟨{ app := fun _ => coherentNat.precomp (down m k ▷ _) G
     naturality := fun _ _ _ => rfl }, rfl, rfl⟩

/-- In the lowest universe evaluation at the lifted point is evaluation at the point. -/
theorem compare_evalPoint (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    (compare G).app (op (zeroIndex k)) ≫ Tang.monoidalFun.evalPoint m k G =
      liftedMonoidalFun.evalPoint m k G :=
  rfl

/-- In every universe the monoidal functors to the lift of a small target are the lifts of the small
ones, and evaluation at the point is lifted with them. -/
theorem exists_iso_lift (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    ∃ e : Tang.monoidalFun m k G ⋙ SSet.uliftFunctor.{w, 0} ≅
        liftedMonoidalFun m k (G ⋙ SSet.uliftFunctor.{w, 0}),
      e.hom.app (op (zeroIndex k)) ≫
          liftedMonoidalFun.evalPoint m k (G ⋙ SSet.uliftFunctor.{w, 0}) =
        SSet.uliftFunctor.{w, 0}.map (Tang.monoidalFun.evalPoint m k G) :=
  ⟨coherentHomLift _ _ G, coherentHomLift_evalAt _ G _ _⟩

/-- At the end of the arrow the simplices of the lifted tangles are the tangles, at its start the
families of intervals. -/
theorem down_bijective (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun x : ((liftTang.{w} m k).obj (1, K)).obj c =>
        (ULift.down x : ((Tang 0 m k).obj K).obj c)) ∧
      Function.Bijective (fun x : ((liftTang.{w} m k).obj (0, K)).obj c =>
        (ULift.down x : ((IntN (m + k)).obj K).obj c)) :=
  ⟨Equiv.ulift.bijective, Equiv.ulift.bijective⟩

/-- The arrow of the lifted tangles sends a family of intervals to the empty tangle over it. -/
theorem liftTang_map (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
    (I : ((IntN (m + k)).obj K).obj c) :
    ((liftTang.{w} m k).map
        ((homOfLE (Fin.zero_le 1), 𝟙 K) : ((0 : Fin 2), K) ⟶ ((1 : Fin 2), K))).app c (ULift.up I) =
      ULift.up (((Tang.empty 0 m k).app K).app c I) := by
  refine congrArg ULift.up ?_
  change ((Tang 0 m k).map (𝟙 K)).app c (((Tang.empty 0 m k).app K).app c I) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The monoidal functor given by a natural transformation of the diagrams. -/
noncomputable def ofNatTrans {G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
    (α : liftTang.{w} m k ⟶ G) : (liftedMonoidalFun m k G).Obj :=
  coherentNat.ofNatTrans (fst _ _ ≫ α)

/-- A natural transformation evaluates at the point to its value there. -/
theorem evalPoint_ofNatTrans {G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
    (α : liftTang.{w} m k ⟶ G) :
    (liftedMonoidalFun.evalPoint m k G).app (op ⦋0⦌) (ofNatTrans α) =
      (α.app ((1 : Fin 2), op (cellIndex (m + k) m))).app (op ⦋0⦌) (ULift.up (Tang.point 0 m k)) :=
  coherentNat.evalAt_ofNatTrans _ _ _

/-- The identity functor of the lifted tangles evaluates to the lift of the framed point. -/
theorem evalPoint_id :
    (liftedMonoidalFun.evalPoint m k (liftTang.{w} m k)).app (op ⦋0⦌) (ofNatTrans (𝟙 _)) =
      ULift.up (Tang.point 0 m k) :=
  evalPoint_ofNatTrans (𝟙 (liftTang.{w} m k))

/-- The framed point of `ℝ^0` is not the empty tangle, so the identity functor of the lifted tangles
of `ℝ^0` does not evaluate to an empty tangle. -/
theorem evalPoint_id_nonempty :
    (ULift.down ((liftedMonoidalFun.evalPoint 0 0 (liftTang.{w} 0 0)).app (op ⦋0⦌)
        (ofNatTrans (𝟙 _))) :
      TangSimplex 0 0 0 (fun i => (cellIndex (0 + 0) 0 i).len) 0).M.Nonempty := by
  rw [evalPoint_id]
  exact ⟨(Fin.elim0, Fin.elim0, ExtSimplex.vertex 0),
    Subsingleton.elim _ _, fun b => b.elim0, fun i => i.elim0⟩

/-- A map of deloopings constant at `x` on the empty tangles is a monoidal functor into `(X, x)`;
its value at the point is the value of the map, as for the pointed map of deloopings. -/
theorem exists_obj_of_pointed {X : NUpleSimplicialSpace.{w} (m + k)} (x : X.Obj)
    (f : Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0} ⟶ X)
    (hf : Functor.whiskerRight (Tang.empty 0 m k) SSet.uliftFunctor.{w, 0} ≫ f =
      NUpleSimplicialSpace.constAt (IntN (m + k) ⋙ SSet.uliftFunctor.{w, 0}) x) :
    ∃ Z : (liftedMonoidalFun m k (pointedDiagram X x)).Obj,
      (liftedMonoidalFun.evalPoint m k (pointedDiagram X x)).app (op ⦋0⦌) Z =
          (f.app (op (cellIndex (m + k) m))).app (op ⦋0⦌) (ULift.up (Tang.point 0 m k)) ∧
        ∃ v : Δ[0] ⟶ pointedMapSpace
            (Functor.whiskerRight (Tang.empty 0 m k) SSet.uliftFunctor.{w, 0}) X x,
          v ≫ pointedMapSpace.evalAt
              (Functor.whiskerRight (Tang.empty 0 m k) SSet.uliftFunctor.{w, 0}) X x
              (op (cellIndex (m + k) m)) (ULift.up (Tang.point 0 m k)) =
            SSet.const
              ((liftedMonoidalFun.evalPoint m k (pointedDiagram X x)).app (op ⦋0⦌) Z) := by
  have w' : Functor.whiskerRight (Tang.empty 0 m k) SSet.uliftFunctor.{w, 0} ≫ f =
      toUnit (IntN (m + k) ⋙ SSet.uliftFunctor.{w, 0}) ≫
        NUpleSimplicialSpace.constAt (𝟙_ (NUpleSimplicialSpace.{w} (m + k))) x :=
    hf.trans (NUpleSimplicialSpace.comp_constAt _ _).symm
  let α : liftTang.{w} m k ⟶ pointedDiagram X x :=
    eqToHom (arrowFunctor_comp _ _) ≫ arrowFunctor.homMk (toUnit _) f w'
  have hα : (liftedMonoidalFun.evalPoint m k (pointedDiagram X x)).app (op ⦋0⦌) (ofNatTrans α) =
      (f.app (op (cellIndex (m + k) m))).app (op ⦋0⦌) (ULift.up (Tang.point 0 m k)) := by
    refine (evalPoint_ofNatTrans α).trans ?_
    have h : α.app ((1 : Fin 2), op (cellIndex (m + k) m)) = f.app (op (cellIndex (m + k) m)) :=
      (congrArg (· ≫ _) (eqToHom_app _ _)).trans (Category.id_comp _)
    exact congrArg (fun g => g.app (op ⦋0⦌) (ULift.up (Tang.point 0 m k))) h
  refine ⟨ofNatTrans α, hα,
    hoPullback.lift (a := SSet.const (coherentNat.ofNatTrans f)) (b := 𝟙 Δ[0]) ?_, ?_⟩
  · rw [SSet.const_comp, coherentNat.precomp_ofNatTrans, hf, Category.id_comp]
  · refine (hoPullback.lift_fst_assoc _ _).trans ?_
    rw [SSet.const_comp, hα]
    exact congrArg SSet.const (coherentNat.evalAt_ofNatTrans f _ _)

/-- The constant functor at the unit is monoidal, for every pointed delooping: it carries the point
to the degenerate image of `x`, an identity of the unit. -/
theorem exists_constant {X : NUpleSimplicialSpace.{w} (m + k)} (x : X.Obj) :
    ∃ Z : (liftedMonoidalFun m k (pointedDiagram X x)).Obj,
      (liftedMonoidalFun.evalPoint m k (pointedDiagram X x)).app (op ⦋0⦌) Z =
        (X.map (toZero (cellIndex (m + k) m)).op).app (op ⦋0⦌) x := by
  obtain ⟨Z, hZ, -⟩ := exists_obj_of_pointed x
    (NUpleSimplicialSpace.constAt (Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0}) x)
    (NUpleSimplicialSpace.comp_constAt _ _)
  refine ⟨Z, hZ.trans ?_⟩
  have h1 : ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0) = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  change (X.obj _).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
    ((X.map (toZero (cellIndex (m + k) m)).op).app (op ⦋0⦌) x) = _
  rw [h1]
  simp

/-- The value of a monoidal functor out of the lifted tangles at a tangle of any level. -/
noncomputable abbrev valueAt {G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
    (Z : (liftedMonoidalFun m k G).Obj) (K : (Fin (m + k) → SimplexCategory)ᵒᵖ)
    (x : ((Tang 0 m k).obj K) _⦋0⦌) : (G.obj ((1 : Fin 2), K)) _⦋0⦌ :=
  (coherentHom.evalAt
    (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
    (F := liftTang.{w} m k) (G := G) ((1 : Fin 2), K) (ULift.up x)).app (op ⦋0⦌) Z

/-- A monoidal functor into `(X, x)` carries every empty tangle to the unit up to a path: an edge
leads from the degenerate image of `x` to the value there. -/
theorem exists_path_unit {X : NUpleSimplicialSpace.{w} (m + k)} (x : X.Obj)
    (Z : (liftedMonoidalFun m k (pointedDiagram X x)).Obj)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) (I : ((IntN (m + k)).obj K) _⦋0⦌) :
    ∃ p : Δ[1] ⟶ X.obj K,
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ p =
          (SSet.const ((X.map (toZero K.unop).op).app (op ⦋0⦌) x) : Δ[0] ⟶ X.obj K) ∧
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ p =
          (SSet.const (valueAt Z K (((Tang.empty 0 m k).app K).app (op ⦋0⦌) I)) :
              Δ[0] ⟶ X.obj K) := by
  let f : ((0 : Fin 2), K) ⟶ ((1 : Fin 2), K) := (homOfLE (Fin.zero_le 1), 𝟙 K)
  let P := (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙
    (tailIndex m k).op) ⋙ (NUpleSimplicialSpace.cell.{w} k).obj (zeroIndex k)
  let F := liftTang.{w} m k ⊗ P
  let v : F.obj ((0 : Fin 2), K) _⦋0⦌ :=
    ⟨ULift.up I, ULift.up (Quot.mk _ (toZero ((tailIndex m k).obj K.unop)))⟩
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
        (⟨ULift.up (((Tang.empty 0 m k).app K).app (op ⦋0⦌) I),
          ULift.up (Quot.mk _ (toZero ((tailIndex m k).obj K.unop)))⟩ :
            F.obj ((1 : Fin 2), K) _⦋0⦌) := by
      refine Prod.ext ?_ ?_
      · refine congrArg ULift.up ?_
        change ((Tang 0 m k).map (𝟙 K)).app (op ⦋0⦌) (((Tang.empty 0 m k).app K).app (op ⦋0⦌) I) = _
        rw [CategoryTheory.Functor.map_id]
        rfl
      · exact congrArg (fun g => ULift.up (Quot.mk _ g)) (funext fun _ => Subsingleton.elim _ _)
    rw [hv]
    exact (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
      (SSet.yonedaEquiv.symm_apply_eq.2 (SSet.yonedaEquiv_const _).symm)

/-- The space with two objects joined by a unique edge in each direction, a contractible one, in
the universe `w`. -/
noncomputable def pairSpace : SSet.{w} := nerve (Codiscrete (ULift.{w} Bool))

/-- The simplex of the pair space with the vertices `b`. -/
noncomputable def toPairSpace {n : ℕ} (b : Fin (n + 1) → Bool) : Δ[n] ⟶ pairSpace.{w} where
  app _ := ↾fun t => Codiscrete.functor fun j =>
    ULift.up (b ((SSet.stdSimplex.objEquiv t).toOrderHom j))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- A monoidal functor need carry the empty tangles to the unit only up to coherent homotopy:
into a contractible delooping with a second object, one has that object as value at every empty
tangle and at the point. -/
theorem exists_empty_ne_unit :
    ∃ (X : NUpleSimplicialSpace.{w} (m + k)) (x : X.Obj)
      (Z : (liftedMonoidalFun m k (pointedDiagram X x)).Obj),
      (liftedMonoidalFun.evalPoint m k (pointedDiagram X x)).app (op ⦋0⦌) Z ≠
          (X.map (toZero (cellIndex (m + k) m)).op).app (op ⦋0⦌) x ∧
      ∀ (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) (I : ((IntN (m + k)).obj K) _⦋0⦌),
        valueAt Z K (((Tang.empty 0 m k).app K).app (op ⦋0⦌) I) ≠
          (X.map (toZero K.unop).op).app (op ⦋0⦌) x := by
  let X : NUpleSimplicialSpace.{w} (m + k) := NUpleSimplicialSpace.const (m + k) pairSpace.{w}
  let x : X.Obj := ComposableArrows.mk₀ (Codiscrete.mk (ULift.up false))
  let G := pointedDiagram X x
  let out : ∀ (d : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ) {n : ℕ},
      (Fin (n + 1) → Bool) → ((Δ[n] : SSet.{w}) ⟶ G.obj d) := fun d {n} b =>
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
      exact CategoryTheory.Functor.ext
        (fun j => congrArg (fun a => Codiscrete.mk (ULift.up a)) (hb rfl _).symm)
        fun _ _ _ => Subsingleton.elim _ _
    · exact absurd (leOfHom f) (Fin.not_le.2 Nat.one_pos)
    · rfl
  let φ : CoherentFamily (liftTang.{w} m k ⊗
      ((CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op) ⋙
        (NUpleSimplicialSpace.cell.{w} k).obj (zeroIndex k))) G Δ[0] := fun n σ =>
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
  · exact Bool.noConfusion (congrArg (fun t => (t.obj 0).as.down) h : (true : Bool) = false)
  · exact Bool.noConfusion (congrArg (fun t => (t.obj 0).as.down) h : (true : Bool) = false)

/-- There is no monoidal functor into a target whose unit diagram has an empty level. -/
theorem isEmpty_obj_of_isEmpty_unit
    (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w})
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) [h : IsEmpty (G.obj (0, K) _⦋0⦌)] :
    IsEmpty (liftedMonoidalFun m k G).Obj :=
  ⟨fun Z => h.false ((coherentHom.evalAt
    (CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op)
    (F := liftTang.{w} m k) ((0 : Fin 2), K)
    (ULift.up fun _ => standardIntervals _ 0)).app (op ⦋0⦌) Z)⟩

/-- There is no monoidal functor into a target without objects. -/
theorem isEmpty_obj_of_isEmpty
    (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w})
    [h : IsEmpty (G.obj (1, op (cellIndex (m + k) m)) _⦋0⦌)] :
    IsEmpty (liftedMonoidalFun m k G).Obj :=
  ⟨fun Z => h.false ((liftedMonoidalFun.evalPoint m k G).app (op ⦋0⦌) Z)⟩

/-- Evaluation at the point is not an equivalence for every target: with no unit there is no
monoidal functor, while the target can still have an object. -/
theorem exists_not_isWeakEquivalence_evalPoint :
    ∃ G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w},
      ¬ IsWeakEquivalence (liftedMonoidalFun.evalPoint m k G) := by
  let E : SSet.{w} := (Functor.const _).obj PEmpty
  let f : E ⟶ 𝟙_ SSet.{w} := toUnit _
  refine ⟨arrowFunctor ((Functor.const (Fin (m + k) → SimplexCategory)ᵒᵖ).map f), fun h => ?_⟩
  have hE : IsEmpty (E _⦋0⦌) := inferInstanceAs (IsEmpty PEmpty)
  have := @isEmpty_obj_of_isEmpty_unit m k
    (arrowFunctor ((Functor.const (Fin (m + k) → SimplexCategory)ᵒᵖ).map f))
    (op (cellIndex (m + k) m)) hE
  obtain ⟨a, -⟩ := (HigherCat.IsWeakEquivalence.bijective_mapπ₀ h).2
    (SSet.π₀.mk (X := 𝟙_ SSet.{w}) PUnit.unit)
  obtain ⟨a', rfl⟩ := SSet.π₀.mk_surjective a
  exact this.false a'

/-- The two ends of the diagram of a pointed delooping. -/
theorem pointedDiagram_obj {X : NUpleSimplicialSpace.{w} (m + k)} (x : X.Obj)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    (pointedDiagram X x).obj (1, K) = X.obj K ∧ (pointedDiagram X x).obj (0, K) = 𝟙_ SSet.{w} :=
  ⟨rfl, rfl⟩

/-- The arrow of the diagram of `(X, x)` carries the point to the degenerate image of `x`. -/
theorem pointedDiagram_map {X : NUpleSimplicialSpace.{w} (m + k)} (x : X.Obj)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) (p : (𝟙_ SSet.{w}) _⦋0⦌) :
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
theorem evalPoint_target_eq_core {k : ℕ} (X : NUpleSimplicialSpace.{w} (0 + k)) (x : X.Obj) :
    (pointedDiagram X x).obj ((1 : Fin 2), op (cellIndex (0 + k) 0)) = X.core :=
  congrArg (fun K => X.obj (op K)) (funext fun _ => if_neg (Nat.not_lt_zero _))

/-- For the `E_m`-monoidal structure under a symmetric monoidal `C`, whatever `m`, the target of
evaluation at the point is the space of objects of `C`. -/
theorem evalPoint_target_underlyingEm (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} k) :
    (underlyingEm.pointed m C).obj ((1 : Fin 2), op (cellIndex (m + k) m)) =
      (C.obj (1 : ℕ)).core := by
  have h1 : DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m)) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [headIndex, selectIndex, cellIndex]
  have h2 : (tailIndex m k).obj (cellIndex (m + k) m) = zeroIndex k :=
    funext fun j => by simp [tailIndex, selectIndex, cellIndex, zeroIndex]
  exact (congrArg (fun n : ℕ => (C.obj n).obj (op ((tailIndex m k).obj (cellIndex (m + k) m))))
    h1).trans (congrArg (fun K => (C.obj (1 : ℕ)).obj (op K)) h2)

/-- The unit of the `m`-fold delooping of a commutative monoid of any universe. -/
noncomputable def zeroObj (m : ℕ) (M : Type w) [AddCommMonoid M] :
    (underlyingEm m ((gammaConst.{w} 0).obj (AddCommMonCat.of M))).Obj :=
  fun _ => (0 : M)

/-- The multiples of an element `c` of a commutative monoid, as a map from the lifted delooping of
the natural numbers to the delooping of the monoid. -/
noncomputable def multiples (m : ℕ) {M : Type w} [AddCommMonoid M] (c : M) :
    underlyingEm m ((gammaConst.{0} 0).obj (AddCommMonCat.of ℕ)) ⋙ SSet.uliftFunctor.{w, 0} ⟶
      underlyingEm m ((gammaConst.{w} 0).obj (AddCommMonCat.of M)) where
  app K := { app := fun L => ↾fun a β => (ULift.down a : Fin _ → ℕ) β • c }
  naturality K K' g := by
    ext L a
    funext j
    change gammaPush (M := ℕ) ((deloopIndex m 0).map g).1.hom.toFun (ULift.down a) j • c =
      gammaPush ((deloopIndex m 0).map g).1.hom.toFun
        (fun β => (ULift.down a : Fin _ → ℕ) β • c) j
    rw [gammaPush, gammaPush, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => (ite_smul _ _ _ _).trans (by rw [zero_smul])

/-- Counting the points of a tangle of dimension zero in each of its cells. -/
noncomputable def count (m : ℕ) :
    Tang 0 m 0 ⟶ underlyingEm m ((gammaConst.{0} 0).obj (AddCommMonCat.of ℕ)) :=
  Tang.toBord m 0 ≫ Functor.whiskerLeft (deloopIndex m 0) (Functor.uncurry.map
    (PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 1))

/-- An empty tangle has no points. -/
theorem empty_count (m : ℕ) (K : (Fin (m + 0) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (I : ((IntN (m + 0)).obj K).obj L) :
    (((Tang.empty 0 m 0 ≫ count m).app K).app L I : Fin _ → ℕ) = fun _ => (0 : ℕ) := by
  have h := congrArg (· ≫ Functor.whiskerLeft (deloopIndex m 0) (Functor.uncurry.map
    (PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) (1 : ℕ)))) (empty_comp_toBord m 0)
  funext β
  let p := ((intsToBord m 0).app K).app L I
  refine (congrArg (fun g : IntN (m + 0) ⟶
      underlyingEm m ((gammaConst.{0} 0).obj (AddCommMonCat.of ℕ)) =>
    ((g.app K).app L I : Fin _ → ℕ) β) h).trans ?_
  refine (congrArg (· • (1 : ℕ)) ((StableStrTuple.ncard_vertexPoints_reindex _ _ β).trans
    (StableStrTuple.ncard_vertexPoints_gamma
      ((deloopIndexUnit m 0).app K).1.hom.toFun p β))).trans ?_
  exact (congrArg (· • (1 : ℕ)) (Finset.sum_eq_zero fun b _ => b.elim0)).trans (zero_smul _ _)

/-- The point has one point. -/
theorem count_point (m : ℕ) :
    (((count m).app (op (cellIndex (m + 0) m))).app (op ⦋0⦌) (Tang.point 0 m 0) :
      Fin (DeltaN.numCells ((headIndex m 0).obj (cellIndex (m + 0) m))) → ℕ) =
        fun _ => (1 : ℕ) := by
  funext β
  have h : GraphInf.vertexPoints ((((Tang.toBord m 0).app (op (cellIndex (m + 0) m))).app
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
  exact (congrArg (fun n : ℕ => n • (1 : ℕ))
    ((congrArg Set.ncard h).trans (Set.ncard_singleton _))).trans (one_smul ℕ 1)

/-- The `m`-fold delooping of a commutative monoid of any universe is `m`-monoidal, and for each of
its elements `c` counting points is a monoidal functor out of the lifted tangles of dimension zero
in `ℝ^m` with the value `c` at the point: evaluation at the point is onto. -/
theorem exists_obj_countPoints (m : ℕ) (M : Type w) [AddCommMonoid M] (c : M) :
    IsKMonoidal m 0 (underlyingEm m ((gammaConst.{w} 0).obj (AddCommMonCat.of M))) ∧
      ∃ Z : (liftedMonoidalFun m 0 (pointedDiagram _ (zeroObj m M))).Obj,
        Nonempty (Fin (DeltaN.numCells ((headIndex m 0).obj (cellIndex (m + 0) m)))) ∧
        ((liftedMonoidalFun.evalPoint m 0 (pointedDiagram _ (zeroObj m M))).app (op ⦋0⦌) Z :
          Fin (DeltaN.numCells ((headIndex m 0).obj (cellIndex (m + 0) m))) → M) = fun _ => c := by
  refine ⟨underlyingEm.isKMonoidal m (isSymmetricMonoidalComplete_gammaConst 0 M), ?_⟩
  let f : Tang 0 m 0 ⋙ SSet.uliftFunctor.{w, 0} ⟶
      underlyingEm m ((gammaConst.{w} 0).obj (AddCommMonCat.of M)) :=
    Functor.whiskerRight (count m) SSet.uliftFunctor.{w, 0} ≫ multiples m c
  have hf : Functor.whiskerRight (Tang.empty 0 m 0) SSet.uliftFunctor.{w, 0} ≫ f =
      NUpleSimplicialSpace.constAt (IntN (m + 0) ⋙ SSet.uliftFunctor.{w, 0}) (zeroObj m M) := by
    ext K L I
    funext β
    refine Eq.trans (b := (0 : M)) ?_ ?_
    · exact (congrArg (fun a : Fin _ → ℕ => a β • c) (empty_count m K L (ULift.down I))).trans
        (zero_smul ℕ c)
    · exact congrFun (gammaPush_zero (M := M)
        ((deloopIndex m 0).map (toZero K.unop).op).1.hom.toFun).symm β
  obtain ⟨Z, hZ, -⟩ := exists_obj_of_pointed (zeroObj m M) f hf
  refine ⟨Z, ⟨DeltaN.cellEquiv _ fun i => ⟨0, ?_⟩⟩, hZ.trans (funext fun β => ?_)⟩
  · simp [headIndex, selectIndex, cellIndex]
  · exact (congrArg (fun a : Fin _ → ℕ => a β • c) (count_point m)).trans (one_smul ℕ c)

/-- A cell of the multi-index `(1)` of functors out of the framed tangles in `ℝ^0 × ℝ^1` gives an
arrow of the target at the point: its two ends lie in the path components of the values at the
point of the two faces of the cell. -/
theorem exists_arrow_evalPoint_faces
    (G : Fin 2 × (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{w})
    (Z : ((liftedMonoidalFun 0 1 G).obj (op fun _ => ⦋1⦌)) _⦋0⦌) :
    ∃ e : (G.obj ((1 : Fin 2), op fun _ => ⦋1⦌)) _⦋0⦌, ∀ i : Fin 2,
      SSet.π₀.mk ((G.map ((𝟙 (1 : Fin 2),
          (show cellIndex (0 + 1) 0 ⟶ fun _ => ⦋1⦌ from
            fun _ => SimplexCategory.const _ _ i).op) :
          ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶ ((1 : Fin 2), op (cellIndex (0 + 1) 0)))).app
            (op ⦋0⦌) e) =
        SSet.π₀.mk ((liftedMonoidalFun.evalPoint 0 1 G).app (op ⦋0⦌)
          (((liftedMonoidalFun 0 1 G).map (show zeroIndex 1 ⟶ fun _ => ⦋1⦌ from
            fun _ => SimplexCategory.const _ _ i).op).app (op ⦋0⦌) Z)) := by
  let P := CategoryTheory.Prod.snd (Fin 2) (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⋙ (tailIndex 0 1).op
  let F := liftTang.{w} 0 1 ⊗
    (P ⋙ (NUpleSimplicialSpace.cell.{w} 1).obj fun _ => ⦋1⦌)
  let σ : (fun _ : Fin (0 + 1) => (⦋1⦌ : SimplexCategory)) ⟶ cellIndex (0 + 1) 0 :=
    fun _ => SimplexCategory.const _ _ 0
  let x : F.obj ((1 : Fin 2), op fun _ => ⦋1⦌) _⦋0⦌ :=
    ⟨ULift.up (((Tang 0 0 1).map σ.op).app (op ⦋0⦌) (Tang.point 0 0 1)),
      ULift.up (Quot.mk _ fun _ => 𝟙 _)⟩
  refine ⟨(coherentNat.evalAt (F := F) (G := G) ((1 : Fin 2), op fun _ => ⦋1⦌) x).app (op ⦋0⦌) Z,
    fun i => ?_⟩
  let δ : cellIndex (0 + 1) 0 ⟶ fun _ => ⦋1⦌ := fun _ => SimplexCategory.const _ _ i
  refine (MonoidalFunSanity.π₀_mk_evalAt_map (F := F) (G := G) Z
    ((𝟙 (1 : Fin 2), δ.op) : ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶
      ((1 : Fin 2), op (cellIndex (0 + 1) 0))) x).symm.trans (congrArg SSet.π₀.mk ?_)
  let v : zeroIndex 1 ⟶ fun _ => ⦋1⦌ := fun _ => SimplexCategory.const _ _ i
  let X : (F.obj ((1 : Fin 2), op (cellIndex (0 + 1) 0))) _⦋0⦌ :=
    ⟨ULift.up (Tang.point 0 0 1),
      ULift.up (Quot.mk _ (toZero ((tailIndex 0 1).obj (cellIndex (0 + 1) 0)) ≫ v))⟩
  have hσ : δ ≫ σ = 𝟙 (cellIndex (0 + 1) 0) := funext fun j =>
    SimplexCategory.isTerminalZero.hom_ext _ _
  have hx : (F.map ((𝟙 (1 : Fin 2), δ.op) : ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶
      ((1 : Fin 2), op (cellIndex (0 + 1) 0)))).app (op ⦋0⦌) x = X := by
    refine _root_.Prod.ext ?_ (congrArg ULift.up (congrArg (Quot.mk _) (funext fun j => ?_)))
    · refine congrArg ULift.up ?_
      change ((Tang 0 0 1).map δ.op).app (op ⦋0⦌)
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
    (G : Fin 2 × (Fin (1 + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{w})
    (Z : ((liftedMonoidalFun 1 1 G).obj (op fun _ => ⦋1⦌)) _⦋0⦌) :
    ∃ e : (G.obj ((1 : Fin 2), op fun _ => ⦋1⦌)) _⦋0⦌, ∀ i : Fin 2,
      SSet.π₀.mk ((G.map ((𝟙 (1 : Fin 2),
          (show cellIndex (1 + 1) 1 ⟶ fun _ => ⦋1⦌ from fun j =>
            if h : (j : ℕ) < 1 then eqToHom (if_pos h) else SimplexCategory.const _ _ i).op) :
          ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶ ((1 : Fin 2), op (cellIndex (1 + 1) 1)))).app
            (op ⦋0⦌) e) =
        SSet.π₀.mk ((liftedMonoidalFun.evalPoint 1 1 G).app (op ⦋0⦌)
          (((liftedMonoidalFun 1 1 G).map (show zeroIndex 1 ⟶ fun _ => ⦋1⦌ from
            fun _ => SimplexCategory.const _ _ i).op).app (op ⦋0⦌) Z)) := by
  let P := CategoryTheory.Prod.snd (Fin 2) (Fin (1 + 1) → SimplexCategory)ᵒᵖ ⋙ (tailIndex 1 1).op
  let F := liftTang.{w} 1 1 ⊗
    (P ⋙ (NUpleSimplicialSpace.cell.{w} 1).obj fun _ => ⦋1⦌)
  let σ : (fun _ : Fin (1 + 1) => (⦋1⦌ : SimplexCategory)) ⟶ cellIndex (1 + 1) 1 :=
    fun j => if h : (j : ℕ) < 1 then eqToHom (if_pos h).symm else SimplexCategory.const _ _ 0
  let x : F.obj ((1 : Fin 2), op fun _ => ⦋1⦌) _⦋0⦌ :=
    ⟨ULift.up (((Tang 0 1 1).map σ.op).app (op ⦋0⦌) (Tang.point 0 1 1)),
      ULift.up (Quot.mk _ fun _ => 𝟙 _)⟩
  refine ⟨(coherentNat.evalAt (F := F) (G := G) ((1 : Fin 2), op fun _ => ⦋1⦌) x).app (op ⦋0⦌) Z,
    fun i => ?_⟩
  let δ : cellIndex (1 + 1) 1 ⟶ fun _ => ⦋1⦌ := pointEnd i
  refine (MonoidalFunSanity.π₀_mk_evalAt_map (F := F) (G := G) Z
    ((𝟙 (1 : Fin 2), δ.op) : ((1 : Fin 2), op fun _ => ⦋1⦌) ⟶
      ((1 : Fin 2), op (cellIndex (1 + 1) 1))) x).symm.trans (congrArg SSet.π₀.mk ?_)
  let v : zeroIndex 1 ⟶ fun _ => ⦋1⦌ := fun _ => SimplexCategory.const _ _ i
  let X : (F.obj ((1 : Fin 2), op (cellIndex (1 + 1) 1))) _⦋0⦌ :=
    ⟨ULift.up (Tang.point 0 1 1),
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
    · refine congrArg ULift.up ?_
      change ((Tang 0 1 1).map δ.op).app (op ⦋0⦌)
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
    ∃ (G : Fin 2 × (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{w})
      (Z : ((liftedMonoidalFun 0 1 G).obj (op fun _ => ⦋1⦌)) _⦋0⦌),
      let face := fun (i : Fin 2) (Y : ((liftedMonoidalFun 0 1 G).obj (op fun _ => ⦋1⦌)) _⦋0⦌) =>
        SSet.π₀.mk ((liftedMonoidalFun.evalPoint 0 1 G).app (op ⦋0⦌)
          (((liftedMonoidalFun 0 1 G).map (show zeroIndex 1 ⟶ fun _ => ⦋1⦌ from
            fun _ => SimplexCategory.const _ _ i).op).app (op ⦋0⦌) Y))
      face 0 Z ≠ face 1 Z ∧ ∀ Y, ¬ (face 0 Y = face 1 Z ∧ face 1 Y = face 0 Z) := by
  let P := CategoryTheory.Prod.snd (Fin 2) (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⋙ (tailIndex 0 1).op
  let W : Fin 2 × (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{w} :=
    P ⋙ (NUpleSimplicialSpace.cell.{w} 1).obj fun _ => ⦋1⦌
  let G := liftTang.{w} 0 1 ⊗ W
  let Z : ((liftedMonoidalFun 0 1 G).obj (op fun _ => ⦋1⦌)) _⦋0⦌ := coherentNat.ofNatTrans (𝟙 G)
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
    (snd (liftTang.{w} 0 1) W).app _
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
    IsIso ((NUpleSimplicialSpace.cell.{w} (n + 1)).map (toZero K)) := by
  have hsub : ∀ (j : Fin (n + 1)), K j = ⦋0⦌ → ∀ a, Subsingleton (a ⟶ K j) := fun j hj a => by
    rw [hj]
    exact ⟨SimplexCategory.isTerminalZero.hom_ext⟩
  have hrel : ∀ {l : Fin (n + 1) → SimplexCategory} (f g : l ⟶ K),
      NUpleSimplicialSpace.CellRel f g := fun {l} f g => by
    have := hsub 0 hK (l 0)
    refine ⟨0, fun j hj => ?_, 0, Subsingleton.elim _ _⟩
    obtain rfl := le_antisymm hj (Fin.zero_le j)
    exact Subsingleton.elim _ _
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
    (uliftFunctor.{w, 0} ⋙ SimplicialObject.const (Type w))) _

/-- The cells of monoidal functors are globular: at a multi-index that starts with `0` in the last
directions, as `(0, 1)` for two of them, the space of cells is the space of objects, through
degeneration. -/
theorem isIso_map_toZero_of_apply_zero {m k : ℕ}
    (G : Fin 2 × (Fin (m + (k + 1)) → SimplexCategory)ᵒᵖ ⥤ SSet.{w})
    {K : Fin (k + 1) → SimplexCategory} (hK : K 0 = ⦋0⦌) :
    IsIso ((liftedMonoidalFun m (k + 1) G).map (toZero K).op) := by
  have := isIso_cell_map_toZero hK
  let α := liftTang.{w} m (k + 1) ◁ Functor.whiskerLeft
    (CategoryTheory.Prod.snd (Fin 2) (Fin (m + (k + 1)) → SimplexCategory)ᵒᵖ ⋙
      (tailIndex m (k + 1)).op) ((NUpleSimplicialSpace.cell.{w} (k + 1)).map (toZero K))
  have : IsIso α := inferInstance
  change IsIso (coherentNat.precomp α G)
  exact ⟨coherentNat.precomp (inv α) G,
    by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
    by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩

end TanglesSanity

end StandardForms.AnySize
