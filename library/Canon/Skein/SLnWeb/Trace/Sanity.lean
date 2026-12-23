import Canon.Skein.SLnWeb.Trace
import Canon.Lemmas.Skein.GraphSum
import Canon.Lemmas.Skein.GraphFamily
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Canon.Lemmas.Skein.SLnWeb.SquareWeb
import Canon.Lemmas.Skein.SLnWeb.WebTrace
import Canon.Lemmas.Skein.GraphResolution.Cycles
import Canon.Lemmas.FurtherTheory.SLnWebLoop
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for traces of webs

`Skein.GraphRep.BasePaths`, `Skein.GraphRep.webTrace` and `Skein.GraphSkeinAlgebra.loop`.

* Paths from the base point exist in a path connected space; for a graph with a vertex in another
  component they do not.
* The empty graph has trace `1`, a circle along `p` has `tr ρ(p)` for every choice of paths, and
  `k` circles multiply.
* The graph with two vertices and two edges along loops `p` and `q` has `tr A tr B - tr (A B)`,
  and `n` edges along constant loops give `n!`.
* The direction of an edge: on the complement of two points in the plane a square of four edges
  has the value `3`, where reading the matrices transposed, or the edges backwards, gives `2`; a
  circle has the trace `1` of a matrix whose inverse has trace `0`.
* The trace is the tensor evaluation of the labelled graph at the transposed representation.
* The trace does not depend on the paths, is multiplicative and satisfies the skein relation; `L_g`
  depends only on the conjugacy class of `g`, and the trace map takes it to `tr ρ(g)`.  Around a
  puncture `L_g` and `L_(g⁻¹)` have the values `1` and `0`.
* A graph of one circle, wherever it lies, is the `L_g` of its free homotopy class, a graph
  without vertices is the product of them, two graphs `L_g`, `L_h` are equal exactly for conjugate
  `g` and `h`, and the `L_g` generate the skein algebra.  They are `1` for one strand, independent
  of the direction for two, and separate the two punctures and the powers of a loop.
-/

noncomputable section

namespace Skein.SLnWebTraceSanity

universe u v

open unitInterval

open scoped MatrixGroups

open SikoraGraph SquareWeb FundamentalGroup

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ} {K : Type v} [CommRing K]

/-! ### Paths from the base point -/

/-- In a path connected space every graph has paths from every base point. -/
theorem nonempty_basePaths [PathConnectedSpace X] (D : GraphRep X n) :
    Nonempty (D.BasePaths x₀) :=
  ⟨⟨fun _ ↦ PathConnectedSpace.somePath _ _, fun _ ↦ PathConnectedSpace.somePath _ _⟩⟩

/-- Without a path to a vertex there is no choice of paths: two points with the discrete
topology. -/
theorem isEmpty_basePaths_discrete :
    IsEmpty ((GraphRep.theta 2 true : GraphRep Bool 2).BasePaths false) :=
  ⟨fun α ↦ by
    have h := α.vertex (false : Bool)
    exact Bool.false_ne_true
      ((h.source.symm.trans ((IsPreconnected.subsingleton
        (isPreconnected_range h.continuous)) ⟨0, rfl⟩ ⟨1, rfl⟩)).trans h.target)⟩

/-! ### Circles -/

/-- A loop conjugated by a path at the base point has the conjugate class. -/
theorem mk_conj {a : X} (ha : x₀ = a) (β : Path x₀ a) (q : Path a a) (p : Path x₀ x₀)
    (hp : ∀ t, q t = p t) :
    Concat.mk ((β.trans q).trans β.symm) =
      Concat.mk (β.cast rfl ha) * Concat.mk p * (Concat.mk (β.cast rfl ha))⁻¹ := by
  subst ha
  obtain rfl : q = p := by ext t; exact hp t
  simp

/-- A circle along the loop `p` has the trace `tr ρ(p)`, whichever paths are chosen. -/
theorem webTrace_loop (p : Path x₀ x₀) (α : (GraphRep.loop (n := n) p).BasePaths x₀)
    (ρ : Concat X x₀ →* SL(n, K)) :
    (GraphRep.loop p).webTrace α ρ =
      Matrix.trace (ρ (Concat.mk p) : Matrix (Fin n) (Fin n) K) := by
  classical
  have hl : ∀ l : (GraphRep.loop (n := n) p).graph.L, l = () := fun _ ↦ rfl
  have hc : GraphRep.circleClass _ α () = _ :=
    mk_conj (show x₀ = p 0 from p.source.symm) (α.circle ())
      ((GraphRep.loop (n := n) p).circlePath ()) p fun t ↦ rfl
  have : IsEmpty (GraphRep.loop (n := n) p).graph.E := ⟨fun e ↦ e.elim⟩
  have : IsEmpty (GraphRep.loop (n := n) p).graph.V := ⟨fun v ↦ v.elim⟩
  refine (congrArg₂ (· * ·)
    (finprod_eq_single _ (() : (GraphRep.loop (n := n) p).graph.L) fun l hl' ↦ absurd (hl l) hl')
    ((finsum_eq_single _ isEmptyElim fun f hf ↦ absurd (Subsingleton.elim f _) hf).trans
      ((congrArg₂ (· * ·) (finprod_of_isEmpty _) (finprod_of_isEmpty _)).trans
        (one_mul 1)))).trans ?_
  rw [mul_one, hc, map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    one_mul]

/-- The empty graph has trace `1`. -/
theorem webTrace_empty (α : (GraphRep.empty : GraphRep X n).BasePaths x₀)
    (ρ : Concat X x₀ →* SL(n, K)) : GraphRep.empty.webTrace α ρ = 1 := by
  classical
  have : IsEmpty (GraphRep.empty : GraphRep X n).graph.L := ⟨fun l ↦ l.elim⟩
  have : IsEmpty (GraphRep.empty : GraphRep X n).graph.E := ⟨fun e ↦ e.elim⟩
  have : IsEmpty (GraphRep.empty : GraphRep X n).graph.V := ⟨fun v ↦ v.elim⟩
  rw [GraphRep.webTrace, finprod_of_isEmpty, finsum_eq_single _ isEmptyElim fun f hf ↦
    absurd (Subsingleton.elim f _) hf, finprod_of_isEmpty, finprod_of_isEmpty, one_mul, one_mul]

/-! ### Evaluation of the sum -/

/-- For a graph without circles the trace is the contraction of its edge matrices. -/
theorem webTrace_eq_contraction (D : GraphRep X n) [Fintype D.graph.E] [DecidableEq D.graph.E]
    [Fintype D.graph.V] [DecidableEq D.graph.V] [IsEmpty D.graph.L] (α : D.BasePaths x₀)
    (ρ : Concat X x₀ →* SL(n, ℤ)) (M : D.graph.E → Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ e, (ρ (D.edgeClass α e) : Matrix (Fin n) (Fin n) ℤ) = M e) :
    D.webTrace α ρ = contraction D.graph.vertexOf D.graph.incidenceIndex n M := by
  rw [GraphRep.webTrace, finprod_of_isEmpty, one_mul, finsum_eq_sum_of_fintype, contraction]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ ↦ by rw [hM e])
    (Finset.prod_congr rfl fun v _ ↦ vertexTensor_eq_signAt D.graph v f)

/-! ### Graphs with their vertices at the base point -/

/-- The constant paths from the base point, for vertices at the base point. -/
theorem mk_refl_trans {a b : X} (ha : a = x₀) (hb : b = x₀) (q : Path a b) (p : Path x₀ x₀)
    (hp : ∀ t, q t = p t) :
    Concat.mk ((((Path.refl x₀).cast rfl ha).trans q).trans
      ((Path.refl x₀).cast rfl hb).symm) = Concat.mk p := by
  subst ha hb
  obtain rfl : q = p := by ext t; exact hp t
  rw [Path.cast_rfl_rfl, Path.refl_symm, ← Concat.mk_mul_mk, ← Concat.mk_mul_mk,
    ← Concat.one_eq_mk_refl, one_mul, mul_one]

/-- The constant paths for the graph with two vertices at the base point and edges along loops. -/
def thetaBase (p : Fin n → Path x₀ x₀) : (GraphRep.thetaPaths p).BasePaths x₀ where
  vertex v := (Path.refl x₀).cast rfl (by cases v <;> rfl)
  circle l := l.elim

theorem edgeClass_theta (p : Fin n → Path x₀ x₀) (e : Fin n) :
    (GraphRep.thetaPaths p).edgeClass (thetaBase p) e = Concat.mk (p e) :=
  mk_refl_trans rfl rfl _ (p e) fun _ ↦ rfl

/-- Two vertices and two edges along `p` and `q`: the value is the contraction of the two
matrices with the two signs, `tr A tr B - tr (A B)`. -/
theorem webTrace_theta_two (p : Fin 2 → Path x₀ x₀) (ρ : Concat X x₀ →* SL(2, ℤ))
    (hA : (ρ (Concat.mk (p 0)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1])
    (hB : (ρ (Concat.mk (p 1)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1]) :
    (GraphRep.thetaPaths p).webTrace (thetaBase p) ρ = 1 := by
  have : IsEmpty (GraphRep.thetaPaths p).graph.L := ⟨fun l ↦ l.elim⟩
  refine (@webTrace_eq_contraction X _ x₀ 2 (GraphRep.thetaPaths p)
    (inferInstanceAs (Fintype (Fin 2))) (inferInstanceAs (DecidableEq (Fin 2)))
    (inferInstanceAs (Fintype Bool)) (inferInstanceAs (DecidableEq Bool)) this (thetaBase p) ρ
    ![!![1, 1; 0, 1], !![1, 0; 1, 1]] ?_).trans ?_
  · intro (e : Fin 2)
    refine (congrArg (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) ℤ)) (edgeClass_theta p e)).trans ?_
    fin_cases e
    · exact hA
    · exact hB
  · show contraction (E := Fin 2) (V := Bool) (fun h ↦ bif h.2 then true else false)
      (fun h ↦ (h.1 : ℕ) + 1) 2 ![!![1, 1; 0, 1], !![1, 0; 1, 1]] = 1
    decide +kernel

/-- Three edges give `3! = 6` at the trivial representation, whichever paths are chosen. -/
theorem webTrace_theta_three (x₀ : X) (α : (GraphRep.theta 3 x₀).BasePaths x₀) :
    (GraphRep.theta 3 x₀).webTrace α (1 : Concat X x₀ →* SL(3, ℤ)) = 6 := by
  have : IsEmpty (GraphRep.theta 3 x₀).graph.L := ⟨fun l ↦ l.elim⟩
  refine (@webTrace_eq_contraction X _ x₀ 3 (GraphRep.theta 3 x₀)
    (inferInstanceAs (Fintype (Fin 3))) (inferInstanceAs (DecidableEq (Fin 3)))
    (inferInstanceAs (Fintype Bool)) (inferInstanceAs (DecidableEq Bool)) this α 1
    (fun _ ↦ 1) fun _ ↦ rfl).trans ?_
  show contraction (E := Fin 3) (V := Bool) (fun h ↦ bif h.2 then true else false)
    (fun h ↦ (h.1 : ℕ) + 1) 3 (fun _ ↦ 1) = 6
  decide +kernel

/-! ### The square -/

/-- **The beginning of an edge gives the row.**  For the matrices `1`, `A`, `B` and `A B` on the
four edges of the square, `A = (1 1; 0 1)` and `B = (1 0; 1 1)`, the value is `3`. -/
theorem webTrace_square (p q : Path x₀ x₀) (ρ : Concat X x₀ →* SL(2, ℤ))
    (hA : (ρ (Concat.mk p) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1])
    (hB : (ρ (Concat.mk q) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1]) :
    (squarePaths fun e ↦ ![![Path.refl x₀, p], ![q, p.trans q]] e.1 e.2).webTrace
      ⟨fun _ ↦ Path.refl x₀, fun l ↦ l.elim⟩ ρ = 3 := by
  let P : Fin 2 × Fin 2 → Path x₀ x₀ := fun e ↦ ![![Path.refl x₀, p], ![q, p.trans q]] e.1 e.2
  have : IsEmpty (squarePaths P).graph.L := ⟨fun l ↦ l.elim⟩
  let M : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := fun e ↦
    ![![1, !![1, 1; 0, 1]], ![!![1, 0; 1, 1], !![1, 1; 0, 1] * !![1, 0; 1, 1]]] e.1 e.2
  refine (@webTrace_eq_contraction X _ x₀ 2 (squarePaths P)
    (inferInstanceAs (Fintype (Fin 2 × Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 × Fin 2)))
    (inferInstanceAs (Fintype (Fin 2 × Bool))) (inferInstanceAs (DecidableEq (Fin 2 × Bool)))
    this ⟨fun _ ↦ Path.refl x₀, fun l ↦ l.elim⟩ ρ M ?_).trans ?_
  · intro e
    rw [show (squarePaths P).edgeClass ⟨fun _ ↦ Path.refl x₀, fun l ↦ l.elim⟩ e =
      Concat.mk (P e) from mk_refl_trans (x₀ := x₀) rfl rfl _ (P e) fun _ ↦ rfl]
    rcases e with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · show (ρ (Concat.mk (Path.refl x₀)) : Matrix (Fin 2) (Fin 2) ℤ) = 1
      rw [← Concat.one_eq_mk_refl, map_one, Matrix.SpecialLinearGroup.coe_one]
    · exact hA
    · exact hB
    · show (ρ (Concat.mk (p.trans q)) : Matrix (Fin 2) (Fin 2) ℤ) = _
      rw [← Concat.mk_mul_mk, map_mul, Matrix.SpecialLinearGroup.coe_mul, hA, hB]
      rfl
  · show contraction (E := Fin 2 × Fin 2) (V := Fin 2 × Bool)
      (fun h ↦ bif h.2 then (h.1.2, true) else (h.1.1, false))
      (fun h ↦ bif h.2 then (h.1.1 : ℕ) + 1 else (h.1.2 : ℕ) + 1) 2 M = 3
    decide +kernel

/-! ### A space with these matrices -/

open Surface.PointPush in
/-- The plane without two points has a representation with any two given matrices at the loops
around them. -/
theorem exists_rep_pants {R : Type v} [CommRing R] {m : ℕ} (A B : SL(m, R)) :
    ∃ ρ : Concat ↥twicePuncturedPlane pantsBase →* SL(m, R),
      ρ (Concat.mk pantsLoopZero) = A ∧ ρ (Concat.mk pantsLoopOne) = B := by
  obtain ⟨e, ha, hb⟩ := exists_mulEquiv_freeGroup_pantsLoop
  let τ := (FreeGroup.lift ![A⁻¹, B⁻¹]).comp e.toMonoidHom
  refine ⟨MonoidHom.mk' (fun g ↦ (τ g.unop)⁻¹) fun g h ↦ ?_, ?_, ?_⟩
  · rw [MulOpposite.unop_mul, map_mul, _root_.mul_inv_rev]
  · show (FreeGroup.lift ![A⁻¹, B⁻¹] (e _))⁻¹ = A
    rw [Concat.mk, MulOpposite.unop_op, ha]
    simp
  · show (FreeGroup.lift ![A⁻¹, B⁻¹] (e _))⁻¹ = B
    rw [Concat.mk, MulOpposite.unop_op, hb]
    simp

/-- A matrix of trace `1` whose inverse has trace `0`. -/
def companion : SL(3, ℤ) := ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 1], by decide⟩

open Surface.PointPush in
/-- A circle keeps its direction: around a puncture it has the trace `1`. -/
theorem exists_webTrace_loop_eq_one :
    ∃ ρ : Concat ↥twicePuncturedPlane pantsBase →* SL(3, ℤ),
      ∀ α : (GraphRep.loop (n := 3) pantsLoopZero).BasePaths pantsBase,
        (GraphRep.loop (n := 3) pantsLoopZero).webTrace α ρ = 1 := by
  obtain ⟨ρ, h, -⟩ := exists_rep_pants companion 1
  refine ⟨ρ, fun α ↦ (webTrace_loop _ α ρ).trans ?_⟩
  rw [h]
  decide

/-- The class `L_g` is that of a circle along any loop representing `g`. -/
theorem loop_mk (p : Path x₀ x₀) :
    GraphSkeinAlgebra.loop X K n (Concat.mk p) =
      GraphSkeinAlgebra.of X K n (Quot.mk _ (GraphRep.loop p)) :=
  congrArg (GraphSkeinAlgebra.of X K n)
    (GraphRep.loop_eq_of_homotopic (Quotient.exact (s := Path.Homotopic.setoid x₀ x₀)
      (Quotient.out_eq _)))

/-! ### Independence and the relations of the skein algebra -/

/-- The trace does not depend on the paths from the base point. -/
theorem webTrace_eq_webTrace [PathConnectedSpace X] (D : GraphRep X n) (α β : D.BasePaths x₀)
    (ρ : Concat X x₀ →* SL(n, K)) : D.webTrace α ρ = D.webTrace β ρ :=
  let c : ∀ x : X, Path.Homotopic.Quotient x₀ x := fun x ↦ .mk (PathConnectedSpace.somePath x₀ x)
  (SLnWeb.webTrace_eq_evalMap c D α ρ).trans (SLnWeb.webTrace_eq_evalMap c D β ρ).symm

/-- The trace is multiplicative on disjoint unions. -/
theorem webTrace_union [PathConnectedSpace X] (f g : GraphRep X n)
    (α : (f.union g).BasePaths x₀) (β : f.BasePaths x₀) (γ : g.BasePaths x₀)
    (ρ : Concat X x₀ →* SL(n, K)) :
    (f.union g).webTrace α ρ = f.webTrace β ρ * g.webTrace γ ρ := by
  let c : ∀ x : X, Path.Homotopic.Quotient x₀ x := fun x ↦ .mk (PathConnectedSpace.somePath x₀ x)
  have key : ∀ (D : GraphRep X n) (δ : D.BasePaths x₀),
      D.webTrace δ ρ = SLnWeb.graphHom c (GraphSkeinAlgebra.of X K n (Quot.mk _ D)) ρ :=
    fun D δ ↦ (SLnWeb.webTrace_eq_evalMap c D δ ρ).trans
      (congrFun (SLnWeb.graphHom_of c (Quot.mk _ D)) ρ).symm
  rw [key, key, key, GraphSkeinAlgebra.of_union, map_mul]
  rfl

/-- The trace satisfies the relation at a source and a sink with the same image. -/
theorem webTrace_skeinFamily [PathConnectedSpace X] (F : SkeinFamily X n)
    (α : F.base.BasePaths x₀) (β : ∀ τ, (F.term τ).BasePaths x₀)
    (ρ : Concat X x₀ →* SL(n, K)) :
    F.base.webTrace α ρ =
      ∑ τ : Equiv.Perm (Fin n), (Equiv.Perm.sign τ : ℤ) • (F.term τ).webTrace (β τ) ρ := by
  let c : ∀ x : X, Path.Homotopic.Quotient x₀ x := fun x ↦ .mk (PathConnectedSpace.somePath x₀ x)
  rw [SLnWeb.webTrace_eq_evalMap c, SLnWeb.evalMap_skeinFamily c F ρ]
  exact Finset.sum_congr rfl fun τ _ ↦ by rw [SLnWeb.webTrace_eq_evalMap c (F.term τ) (β τ)]

/-- The class `L_g` depends only on the conjugacy class of `g`. -/
theorem loop_conj (g h : Concat X x₀) :
    GraphSkeinAlgebra.loop X K n (h * g * h⁻¹) = GraphSkeinAlgebra.loop X K n g := by
  rw [GraphSkeinAlgebra.loop, mul_assoc, GraphSkeinAlgebra.loopGraph_mul_comm,
    inv_mul_cancel_right]
  rfl

/-- The class of the trivial loop is `n`. -/
theorem loop_one : GraphSkeinAlgebra.loop X K n (1 : Concat X x₀) = n :=
  GraphSkeinAlgebra.of_loopGraph_one K x₀

/-- A homomorphism on the skein algebra takes `L_g` to `tr ρ(g)`. -/
theorem exists_hom_loop [PathConnectedSpace X] (ρ : Concat X x₀ →* SL(n, K)) :
    ∃ φ : GraphSkeinAlgebra X K n →ₐ[K] K, ∀ g : Concat X x₀,
      φ (GraphSkeinAlgebra.loop X K n g) = Matrix.trace (ρ g : Matrix (Fin n) (Fin n) K) := by
  let c : ∀ x : X, Path.Homotopic.Quotient x₀ x := fun x ↦ .mk (PathConnectedSpace.somePath x₀ x)
  refine ⟨(Pi.evalAlgHom K (fun _ ↦ K) ρ).comp (SLnWeb.graphHom c), fun g ↦ ?_⟩
  exact (congrFun (SLnWeb.graphHom_of c _) ρ).trans (SLnWeb.graphValue_loopGraph c g ρ)

open Surface.PointPush in
/-- **The direction and the position of a loop.**  Around a puncture, with the companion matrix,
a trace functional takes the circle drawn along the loop and the class `L_g` to `1`, and the class
`L_(g⁻¹)` to `0`; so `L_g` is neither the circle run backwards nor a constant circle. -/
theorem exists_hom_loop_puncture :
    ∃ φ : GraphSkeinAlgebra ↥twicePuncturedPlane ℤ 3 →ₐ[ℤ] ℤ,
      φ (GraphSkeinAlgebra.of _ ℤ 3 (Quot.mk _ (GraphRep.loop pantsLoopZero))) = 1 ∧
      φ (GraphSkeinAlgebra.loop ↥twicePuncturedPlane ℤ 3 (Concat.mk pantsLoopZero)) = 1 ∧
      φ (GraphSkeinAlgebra.loop ↥twicePuncturedPlane ℤ 3 (Concat.mk pantsLoopZero)⁻¹) = 0 := by
  have : PathConnectedSpace ↥twicePuncturedPlane :=
    isPathConnected_iff_pathConnectedSpace.1
      (Set.Countable.isPathConnected_compl_of_one_lt_rank
        (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num)
        ((Set.toFinite {(0 : ℂ), 1}).countable))
  obtain ⟨ρ, h, -⟩ := exists_rep_pants companion 1
  obtain ⟨φ, hφ⟩ := exists_hom_loop ρ
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [← loop_mk, hφ, h]
    decide
  · rw [hφ, h]
    decide
  · rw [hφ, map_inv, h]
    decide

open Surface.PointPush in
/-- Around a puncture, for three strands, the classes of `g` and of `g⁻¹` differ: there is a
representation with `tr ρ(g) ≠ tr ρ(g⁻¹)`. -/
theorem loop_ne_loop_inv :
    GraphSkeinAlgebra.loop ↥twicePuncturedPlane ℤ 3 (Concat.mk pantsLoopZero) ≠
      GraphSkeinAlgebra.loop ↥twicePuncturedPlane ℤ 3 (Concat.mk pantsLoopZero)⁻¹ := by
  obtain ⟨φ, -, h1, h2⟩ := exists_hom_loop_puncture
  exact fun h ↦ one_ne_zero (h1.symm.trans ((congrArg φ h).trans h2))

/-! ### The classes `L_g` -/

/-- A graph without vertices is the product of the classes `L_g` of its circles, whatever paths
lead to them. -/
theorem of_vertexFree_eq_prod_loop (D : GraphRep X n) [IsEmpty D.graph.V] [Fintype D.graph.L]
    (α : D.BasePaths x₀) :
    GraphSkeinAlgebra.of X K n (Quot.mk _ D) =
      ∏ l, GraphSkeinAlgebra.loop X K n (D.circleClass α l) :=
  FurtherTheory.SLnWebLoop.of_mk_eq_prod_loop K D α

/-- A graph of a single circle, mapped anywhere in `X`, is `L_g` for the element `g` of the loop
that goes to the circle, once round it and back. -/
theorem of_circle_eq_loop (D : GraphRep X n) [IsEmpty D.graph.V] [Unique D.graph.L]
    (α : D.BasePaths x₀) :
    GraphSkeinAlgebra.of X K n (Quot.mk _ D) =
      GraphSkeinAlgebra.loop X K n (D.circleClass α default) :=
  (of_vertexFree_eq_prod_loop D α).trans (Fintype.prod_unique _)

/-- The graph behind `L_g` is the conjugacy class of `g`: the circles along `g` and `h` are the
same graph in a path connected space exactly when `g` and `h` are conjugate, and then
`L_g = L_h`. -/
theorem loop_isConj [PathConnectedSpace X] (g h : Concat X x₀) :
    (loopGraph n g = loopGraph n h ↔ IsConj g h) ∧
      (IsConj g h → GraphSkeinAlgebra.loop X K n g = GraphSkeinAlgebra.loop X K n h) :=
  have e := FurtherTheory.SLnWebLoop.loopGraph_eq_iff_isConj (n := n) g h
  ⟨e, fun c ↦ congrArg (GraphSkeinAlgebra.of X K n) (e.2 c)⟩

/-- The class `L_g` does not change when the base point moves along a path. -/
theorem loop_basepointChange {y : X} (a : Path x₀ y) (g : Concat X x₀) :
    GraphSkeinAlgebra.loop X K n (Concat.basepointChange a g) =
      GraphSkeinAlgebra.loop X K n g := by
  obtain ⟨p, rfl⟩ : ∃ p, Concat.mk p = g := ⟨_, concatMk_loopRep g⟩
  have : IsEmpty (GraphRep.loop (n := n) p).graph.V := ⟨fun v ↦ v.elim⟩
  let : Unique (GraphRep.loop (n := n) p).graph.L := inferInstanceAs (Unique Unit)
  let α : (GraphRep.loop (n := n) p).BasePaths y :=
    ⟨fun v ↦ v.elim, fun _ ↦ a.symm.cast rfl p.source⟩
  have key : ∀ {b : X} (hb : x₀ = b) (q : Path b b), (∀ t, q t = p t) →
      Concat.mk (((a.symm.cast rfl hb.symm).trans q).trans (a.symm.cast rfl hb.symm).symm) =
        Concat.basepointChange a (Concat.mk p) := fun {b} hb q hp ↦ by
    subst hb
    obtain rfl : q = p := by ext t; exact hp t
    simp [Concat.basepointChange, Concat.mk, fundamentalGroupMulEquivOfPath,
      CategoryTheory.Iso.conj_apply, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← CategoryTheory.Groupoid.inv_eq_inv]
    rfl
  rw [loop_mk p, of_circle_eq_loop _ α, ← key p.source.symm
    ((GraphRep.loop (n := n) p).circlePath ()) fun t ↦ rfl]
  rfl

/-- In a path connected space the classes `L_g` generate the skein algebra. -/
theorem adjoin_range_loop_eq_top [PathConnectedSpace X] (hn : 0 < n) :
    Algebra.adjoin K (Set.range fun g : Concat X x₀ ↦ GraphSkeinAlgebra.loop X K n g) = ⊤ :=
  GraphSkeinAlgebra.adjoin_range_loopGraph_eq_top X n x₀ K hn

/-- For one strand every `L_g` is `1`: the trace of a matrix in `SL₁`. -/
theorem loop_eq_one [PathConnectedSpace X] (g : Concat X x₀) :
    GraphSkeinAlgebra.loop X K 1 g = 1 :=
  FurtherTheory.SLnWebLoop.loop_eq_one K g

/-- For two strands the direction of a circle does not matter, as `tr A = tr A⁻¹` in `SL₂`. -/
theorem loop_inv_two [PathConnectedSpace X] (h2 : IsUnit (2 : K)) (g : Concat X x₀) :
    GraphSkeinAlgebra.loop X K 2 g⁻¹ = GraphSkeinAlgebra.loop X K 2 g :=
  FurtherTheory.SLnWebLoop.loop_inv_two K h2 g

open Surface.PointPush in
/-- Around two punctures the classes of the two loops differ, that of a loop differs from that of
its square, and neither is the class `n` of a constant loop. -/
theorem loop_separates_punctures :
    let L := GraphSkeinAlgebra.loop ↥twicePuncturedPlane ℤ 3 (x₀ := pantsBase)
    L (Concat.mk pantsLoopZero) ≠ L (Concat.mk pantsLoopOne) ∧
      L (Concat.mk pantsLoopZero * Concat.mk pantsLoopZero) ≠ L (Concat.mk pantsLoopZero) ∧
      L (Concat.mk pantsLoopZero) ≠ 3 := by
  have : PathConnectedSpace ↥twicePuncturedPlane :=
    isPathConnected_iff_pathConnectedSpace.1
      (Set.Countable.isPathConnected_compl_of_one_lt_rank
        (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num)
        ((Set.toFinite {(0 : ℂ), 1}).countable))
  obtain ⟨ρ, hA, hB⟩ := exists_rep_pants companion⁻¹ companion
  obtain ⟨φ, hφ⟩ := exists_hom_loop ρ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg φ h
    rw [hφ, hφ, hA, hB] at h'
    revert h'
    decide
  · have h' := congrArg φ h
    rw [hφ, hφ, map_mul, hA] at h'
    revert h'
    decide
  · have h' := congrArg φ h
    rw [hφ, map_ofNat, hA] at h'
    revert h'
    decide

/-! ### The tensor evaluation -/

/-- The representation transposed, of the fundamental group in composition order. -/
def transposeRep (ρ : Concat X x₀ →* SL(n, K)) : FundamentalGroup X x₀ →* SL(n, K) where
  toFun a := (ρ (MulOpposite.op a)).transpose
  map_one' := by
    rw [show MulOpposite.op (1 : FundamentalGroup X x₀) = 1 from rfl, map_one]
    exact Subtype.ext Matrix.transpose_one
  map_mul' a b := by
    rw [show MulOpposite.op (a * b) = MulOpposite.op b * MulOpposite.op a from rfl, map_mul]
    exact Subtype.ext (Matrix.transpose_mul _ _)

/-- **The trace of a web is the tensor evaluation** of its labelled graph, the labels in the order
of composition and the matrices transposed. -/
theorem webTrace_eq_tensorEval (D : GraphRep X n) (α : D.BasePaths x₀)
    (ρ : Concat X x₀ →* SL(n, K)) :
    D.webTrace α ρ = LabelledGraphRep.tensorEval (transposeRep ρ)
      ⟨D.graph, D.isGn, ⟨fun e => (D.edgeClass α e).unop,
        fun l => ConjClasses.mk (D.circleClass α l).unop⟩⟩ := by
  refine congrArg₂ (· * ·) (finprod_congr fun l => ?_) rfl
  have h := (ConjClasses.mk_eq_mk_iff_isConj.1
    (ConjClasses.exists_rep (ConjClasses.mk (D.circleClass α l).unop)).choose_spec)
  obtain ⟨c, hc⟩ := isConj_iff.1 h.symm
  rw [← hc, map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    one_mul]
  exact (Matrix.trace_transpose _).symm

end Skein.SLnWebTraceSanity

end
