/-
Tests of peripheral classes of loops and of the Neumann–Zagier matrices.
-/
import Canon.Lemmas.KnotResurgence.FigureEightRows
import Canon.Lemmas.SpineCalculus.SimpleLoop.Examples
import Canon.Lemmas.ThreeDIndex.Curves
import Canon.KnotResurgence.TriangulationDatum
import Canon.SpineCalculus.NeumannZagier
import Canon.ThreeDIndex.Index
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.LinearCombination

/-!
# Tests: loop classes and Neumann–Zagier matrices

* On the figure-eight cusp the short loop and the loop of eight steps have the classes of a
  meridian and of a curve meeting it once, which form a basis; the circles around ends of edges
  have class zero, reversing a loop negates its class and running it twice doubles it.
* An even renumbering of the vertices of a tetrahedron shifts the edge types cyclically and an odd
  one reverses them, and the gluings of an oriented ideal triangulation keep their cyclic order.
* The rows of edges are those of the 3D index; moving `z` to the next pair of edges turns `(A, B)`
  into `(-B, A - B)`; the matrices are those of Neumann–Zagier data and of the one-loop invariant,
  and flattenings solve `A f + B f'' = ν`.
* For the figure-eight knot the values are those of the sources, `A Bᵀ` is symmetric and `(A | B)`
  has rank two, but rank at most one when the loop is null-homologous.
-/

noncomputable section

open Finset Matrix

namespace SpineCalculus.NeumannZagierSanity

open TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace
open IdealExamples IndexExamples FigureEightCusp LoopExamples

/-! ### Classes of loops on the figure-eight cusp -/

/-- The periods of a class. -/
def periodsOfClass : figureEight.PeripheralHomology →+ ℤ × ℤ :=
  QuotientAddGroup.lift _
    { toFun := fun φ => periods φ.1
      map_zero' := by simp [periods]
      map_add' := fun φ ψ => by simp [periods]; constructor <;> ring }
    fun φ hφ => periods_eq_zero_of_mem _ (AddSubgroup.mem_addSubgroupOf.1 hφ)

theorem periodsOfClass_injective : Function.Injective periodsOfClass := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (QuotientAddGroup.eq_zero_iff _).2 ((mem_peripheralBoundaries_iff _ φ.2).2 hx)

theorem periodsOfClass_loopClass :
    periodsOfClass (loopClass shortLoop) = (1, 0) ∧ periodsOfClass (loopClass longLoop) = (0, 1) ∧
      periodsOfClass (loopClass shortLoopReversed) = (-1, 0) ∧
      periodsOfClass (loopClass (linkingLoop true)) = 0 ∧
      periodsOfClass (loopClass (linkingLoop false)) = 0 ∧
      periodsOfClass (loopClass shortLoopTwice) = (2, 0) := by
  have h : ∀ L : figureEight.CuspLoop, periodsOfClass (loopClass L) =
      periods fun t a b => ∑ i, ((if exitSide L i = (t, a, b) then 1 else 0) -
        (if entrySide L i = (t, a, b) then 1 else 0)) := fun L => by
    show periods (loopFlux L) = _
    congr 1
    funext t a b
    unfold loopFlux
    congr!
  simp only [h]
  unfold periods exitSide entrySide
  decide +kernel

theorem periods_multicurves :
    periods (figureEight.sideFlux meridian.cornerTurning) = (1, 0) ∧
      periods (figureEight.sideFlux longitude.cornerTurning) = (0, 1) := by
  unfold periods sideFlux NormalMulticurve.cornerTurning signedCount
  decide +kernel

/-- The loops have the classes of the multicurves with the same arcs in the same directions. -/
theorem loopClass_eq_homologyClass :
    loopClass shortLoop = meridian.homologyClass ∧
      loopClass longLoop = longitude.homologyClass :=
  ⟨periodsOfClass_injective (periodsOfClass_loopClass.1.trans periods_multicurves.1.symm),
    periodsOfClass_injective (periodsOfClass_loopClass.2.1.trans periods_multicurves.2.symm)⟩

/-- The short loop, in its direction and not the opposite one, is the meridian. -/
theorem loopClass_shortLoop : loopClass shortLoop = meridian.homologyClass :=
  loopClass_eq_homologyClass.1

/-- Backwards a loop has the negative class. -/
theorem loopClass_shortLoopReversed : loopClass shortLoopReversed = -loopClass shortLoop := by
  refine periodsOfClass_injective ?_
  rw [map_neg, periodsOfClass_loopClass.1, periodsOfClass_loopClass.2.2.1]
  rfl

/-- A loop run twice has twice the class. -/
theorem loopClass_shortLoopTwice : loopClass shortLoopTwice = 2 • loopClass shortLoop := by
  refine periodsOfClass_injective ?_
  rw [map_nsmul, periodsOfClass_loopClass.1, periodsOfClass_loopClass.2.2.2.2.2]
  rfl

/-- The circle around an end of an edge is null-homologous. -/
theorem loopClass_linkingLoop (first : Bool) : loopClass (linkingLoop first) = 0 := by
  refine periodsOfClass_injective ?_
  rw [map_zero]
  cases first
  exacts [periodsOfClass_loopClass.2.2.2.2.1, periodsOfClass_loopClass.2.2.2.1]

theorem loopClass_shortLoop_ne_zero : loopClass shortLoop ≠ 0 := fun h => by
  have := periodsOfClass_loopClass.1
  rw [h, map_zero] at this
  exact absurd this (by decide)

/-- The classes of the two loops form a basis, those of one loop taken twice do not. -/
theorem bijective_loopClass :
    Function.Bijective (fun c : ℤ × ℤ => c.1 • loopClass shortLoop + c.2 • loopClass longLoop) ∧
      ¬Function.Bijective fun c : ℤ × ℤ => c.1 • loopClass shortLoop + c.2 • loopClass shortLoop := by
  obtain ⟨hs, hl, -⟩ := periodsOfClass_loopClass
  have h : ∀ c : ℤ × ℤ,
      periodsOfClass (c.1 • loopClass shortLoop + c.2 • loopClass longLoop) = c := fun c => by
    rw [map_add, map_zsmul, map_zsmul, hs, hl]
    simp
  refine ⟨⟨fun c d e => ?_, fun x => ⟨periodsOfClass x, periodsOfClass_injective (h _)⟩⟩,
    fun hb => ?_⟩
  · rw [← h c, ← h d]
    exact congrArg periodsOfClass e
  · have := @hb.1 (1, -1) (0, 0) (by simp)
    simp at this

/-! ### The cyclic order of the edge types -/

/-- The types of the edges at the first vertex of an ordering follow each other cyclically in the
sense of the sign of the ordering: so renumbering by an even permutation shifts them, and by an
odd one reverses them. -/
theorem parameterIndex_cyclic (σ : Equiv.Perm (Fin 4)) :
    (leadingEdge (σ * Equiv.swap 1 2)).parameterIndex =
      (leadingEdge σ).parameterIndex + (if Equiv.Perm.sign σ = 1 then 1 else 2) := by
  revert σ
  decide +kernel

/-- In an oriented ideal triangulation the two tetrahedra at a face see one orientation: an
ordering of the first and the ordering that the gluing makes of it in the second, with the order
of the vertices outside the edge reversed, have the same sense of the types. -/
theorem parameterIndex_glued {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsOrientedIdeal) (f : T.Face) (σ : Equiv.Perm (Fin 4)) :
    (leadingEdge (T.perm f * σ * Equiv.swap 2 3 * Equiv.swap 1 2)).parameterIndex =
      (leadingEdge (T.perm f * σ * Equiv.swap 2 3)).parameterIndex +
        (if Equiv.Perm.sign σ = 1 then 1 else 2) := by
  rw [parameterIndex_cyclic, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, hT.2 f,
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  simp

/-- An even renumbering shifts the types cyclically, an odd one reverses them. -/
theorem parameterIndex_renumber (π : Equiv.Perm (Fin 4)) :
    ∃ k : Fin 3, ∀ σ : Equiv.Perm (Fin 4), (leadingEdge (π * σ)).parameterIndex =
      if Equiv.Perm.sign π = 1 then (leadingEdge σ).parameterIndex + k
      else k - (leadingEdge σ).parameterIndex := by
  revert π
  decide +kernel

/-! ### General properties of the matrices -/

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {Q : T.Tet → Fin 3}
  {e : T.Tet ≃ T.Edge} {t₀ : T.Tet} {L : T.CuspLoop}

theorem shapeIncidence_apply_loop (k : Fin 3) (t : T.Tet) :
    shapeIncidence T Q e t₀ L k t₀ t = L.cornerCount t (Q t + k) :=
  congrFun ((Function.injective_of_subsingleton (fun _ : Unit => t₀)).extend_apply
    (fun _ t' => L.cornerCount t' (Q t + k))
    (fun i t' => (T.edgeCount (e i) t' (Q t + k) : ℤ)) ()) t

theorem shapeIncidence_apply_edge (k : Fin 3) {i : T.Tet} (hi : i ≠ t₀) (t : T.Tet) :
    shapeIncidence T Q e t₀ L k i t = (T.edgeCount (e i) t (Q t + k) : ℤ) :=
  congrFun (Function.extend_apply' (f := fun _ : Unit => t₀)
    (fun _ t' => L.cornerCount t' (Q t + k)) (fun i t' => (T.edgeCount (e i) t' (Q t + k) : ℤ)) i
    fun ⟨_, hk⟩ => hi hk.symm) t

/-- Off the deleted edge the rows `(A | B)` are those of the 3D index, with `z'` in the middle. -/
theorem row_eq_edgeEquationRow {i : T.Tet} (hi : i ≠ t₀) (t : T.Tet) :
    (neumannZagierA T Q e t₀ L i t, neumannZagierB T Q e t₀ L i t) =
      T.edgeEquationRow (fun t => Q t + 1) (e i) t := by
  simp only [neumannZagierA, neumannZagierB, Matrix.sub_apply, shapeIncidence_apply_edge _ hi,
    edgeEquationRow]
  generalize Q t = q
  fin_cases q <;> rfl

/-- With `z'` as the new `z` the matrices `(A, B)` become `(-B, A - B)`. -/
theorem matrices_next_quad :
    neumannZagierA T (fun t => Q t + 1) e t₀ L = -neumannZagierB T Q e t₀ L ∧
      neumannZagierB T (fun t => Q t + 1) e t₀ L =
        neumannZagierA T Q e t₀ L - neumannZagierB T Q e t₀ L := by
  have h : ∀ k, shapeIncidence T (fun t => Q t + 1) e t₀ L k =
      shapeIncidence T Q e t₀ L (k + 1) := fun k => by
    ext i t
    simp only [shapeIncidence, Matrix.of_apply, add_assoc, add_comm (1 : Fin 3) k]
  simp only [neumannZagierA, neumannZagierB, h]
  refine ⟨?_, ?_⟩ <;>
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl] <;> abel

/-- The source's form of the flattening equations: `A f + B f'' = ν`. -/
theorem mulVec_of_isCombinatorialFlattening {f : T.Tet → Fin 3 → ℤ}
    (hf : T.IsCombinatorialFlattening L f) (i : T.Tet) [Decidable (i = t₀)] :
    (neumannZagierA T Q e t₀ L *ᵥ fun t => f t (Q t)) i +
        (neumannZagierB T Q e t₀ L *ᵥ fun t => f t (Q t + 2)) i =
      if i = t₀ then -∑ t, L.cornerCount t (Q t + 1)
      else 2 - ∑ t, (T.edgeCount (e i) t (Q t + 1) : ℤ) := by
  obtain ⟨-, h1, h2, h3⟩ := hf
  have key : ∀ (g : Fin 3 → ℤ) (t : T.Tet),
      (g (Q t + 0) - g (Q t + 1)) * f t (Q t) + (g (Q t + 2) - g (Q t + 1)) * f t (Q t + 2) =
        ∑ j, g j * f t j - g (Q t + 1) := fun g t => by
    have hs := h1 t
    simp only [Fin.sum_univ_three] at hs ⊢
    generalize Q t = q
    have e1 : ((0 : Fin 3) + 1 = 1) ∧ ((1 : Fin 3) + 1 = 2) ∧ ((2 : Fin 3) + 1 = 0) ∧
        ((0 : Fin 3) + 2 = 2) ∧ ((1 : Fin 3) + 2 = 0) ∧ ((2 : Fin 3) + 2 = 1) := by decide
    fin_cases q <;> simp [e1]
    · linear_combination (-g 1) * hs
    · linear_combination (-g 2) * hs
    · linear_combination (-g 0) * hs
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib, neumannZagierA, neumannZagierB,
    Matrix.sub_apply]
  split_ifs with hi
  · subst hi
    simp only [shapeIncidence_apply_loop, key, Finset.sum_sub_distrib, h3, zero_sub]
  · simp only [shapeIncidence_apply_edge _ hi,
      fun t => key (fun j => (T.edgeCount (e i) t j : ℤ)) t, Finset.sum_sub_distrib, h2]

/-- The matrices of a Neumann–Zagier datum of a triangulation are these, with `z` on the first
pair of edges in every tetrahedron. -/
theorem exists_eq_of_isNeumannZagierDatum [DecidableEq T.Tet] {D : NeumannZagierDatum T.Tet}
    (h : T.IsNeumannZagierDatum L D) : ∃ (e : T.Tet ≃ T.Edge) (t₀ : T.Tet),
      D.A = neumannZagierA T (fun _ => 0) e t₀ L ∧ D.B = neumannZagierB T (fun _ => 0) e t₀ L := by
  obtain ⟨-, -, ⟨e, t₀, h⟩, -⟩ := h
  refine ⟨e, t₀, ?_, ?_⟩ <;> ext i t <;> rcases eq_or_ne i t₀ with hi | hi
  · rw [(((h i).2 hi).1 t).1]
    subst hi
    simp [neumannZagierA, shapeIncidence_apply_loop]
  · rw [(((h i).1 hi).1 t).1]
    simp [neumannZagierA, shapeIncidence_apply_edge _ hi]
  · rw [(((h i).2 hi).1 t).2]
    subst hi
    simp [neumannZagierB, shapeIncidence_apply_loop]
  · rw [(((h i).1 hi).1 t).2]
    simp [neumannZagierB, shapeIncidence_apply_edge _ hi]

open Classical in
/-- The one-loop invariant is formed with these matrices. -/
theorem oneLoopInvariant_eq (z : T.Tet → ℂ) (f : T.Tet → Fin 3 → ℤ) :
    T.oneLoopInvariant e ⟨fun _ : Unit => t₀, Function.injective_of_subsingleton _⟩ (fun _ => L)
        z f =
      ((neumannZagierB T (fun _ => 0) e t₀ L).map (Int.cast : ℤ → ℂ) *
            diagonal (fun t => (z t)⁻¹) +
          (neumannZagierA T (fun _ => 0) e t₀ L).map (Int.cast : ℤ → ℂ) *
            diagonal (fun t => 1 - 1 / z t)).det *
        (∏ t, z t ^ f t 2 * (1 - 1 / z t) ^ (-f t 0)) / 2 := by
  have h : ∀ k, shapeIncidence T (fun _ => 0) e t₀ L k =
      T.gluingMatrix e ⟨fun _ : Unit => t₀, Function.injective_of_subsingleton _⟩
        (fun _ => L) k := fun k => by
    ext i t
    simp [shapeIncidence]
  simp only [oneLoopInvariant, neumannZagierA, neumannZagierB, h]

open Classical in
/-- The edge rows add up to zero, so any one of them may be given up: the rows kept add up to
minus the one given up. -/
theorem sum_rows_eq_neg_deleted (t : T.Tet) :
    ∑ i ∈ univ.erase t₀, neumannZagierA T Q e t₀ L i t =
        -((T.edgeCount (e t₀) t (Q t) : ℤ) - T.edgeCount (e t₀) t (Q t + 1)) ∧
      ∑ i ∈ univ.erase t₀, neumannZagierB T Q e t₀ L i t =
        -((T.edgeCount (e t₀) t (Q t + 2) : ℤ) - T.edgeCount (e t₀) t (Q t + 1)) := by
  have two : ∀ j, ∑ i, (T.edgeCount (e i) t j : ℤ) = 2 := by
    intro j
    rw [Equiv.sum_comp e (fun x => (T.edgeCount x t j : ℤ)), ← Nat.cast_sum]
    have h : ∑ x, T.edgeCount x t j = #{s : TetEdge | s.parameterIndex = j} := by
      simp only [edgeCount]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun s => T.edge t s) (t := univ)
        fun _ _ => Finset.mem_univ _]
      refine Finset.sum_congr rfl fun x _ => congrArg Finset.card ?_
      ext s
      simp [and_comm]
    rw [h]
    exact (by decide +kernel :
      ∀ j, ((#{s : TetEdge | s.parameterIndex = j} : ℕ) : ℤ) = 2) j
  have key : ∀ j, ∑ i ∈ univ.erase t₀, (T.edgeCount (e i) t j : ℤ) =
      2 - T.edgeCount (e t₀) t j := fun j => by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), two]
  have row : ∀ k, ∀ i ∈ univ.erase t₀, shapeIncidence T Q e t₀ L k i t =
      (T.edgeCount (e i) t (Q t + k) : ℤ) := fun k i hi =>
    shapeIncidence_apply_edge k (Finset.ne_of_mem_erase hi) t
  constructor <;>
  · simp only [neumannZagierA, neumannZagierB, Matrix.sub_apply, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (row _), Finset.sum_congr rfl (row _), key, key]
    try simp only [add_zero]
    ring

open Classical in
/-- The gluing equations of complete shapes in the source's form `z ^ A z'' ^ B = (-1) ^ η`. -/
theorem prod_zpow_of_isCompleteShape {z : T.Tet → ℂ} (hz : T.IsCompleteShape z) (i : T.Tet) :
    ∏ t, edgeParameters (z t) (Q t) ^ neumannZagierA T Q e t₀ L i t *
        edgeParameters (z t) (Q t + 2) ^ neumannZagierB T Q e t₀ L i t =
      (-1 : ℂ) ^ (-∑ t, shapeIncidence T Q e t₀ L 1 i t) := by
  obtain ⟨-, h01, hE, hL⟩ := hz
  have key : ∀ (g : Fin 3 → ℤ) (t : T.Tet),
      edgeParameters (z t) (Q t) ^ (g (Q t + 0) - g (Q t + 1)) *
          edgeParameters (z t) (Q t + 2) ^ (g (Q t + 2) - g (Q t + 1)) =
        (∏ j, edgeParameters (z t) j ^ g j) * (-1 : ℂ) ^ (-g (Q t + 1)) := fun g t => by
    obtain ⟨h0, h1⟩ := h01 t
    have a : (1 : ℂ) - z t ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have b : z t - 1 ≠ 0 := sub_ne_zero.2 h1
    have c : 1 - 1 / z t = (z t - 1) / z t := by field_simp
    have hne : ∀ j, edgeParameters (z t) j ≠ 0 := fun j => by
      fin_cases j <;> simp only [edgeParameters] <;>
        first
        | exact h0
        | exact one_div_ne_zero a
        | (show (1 : ℂ) - 1 / z t ≠ 0; rw [c]; exact div_ne_zero b h0)
    have hprod : ∏ j, edgeParameters (z t) j = -1 := by
      simp [Fin.prod_univ_three, edgeParameters]
      field_simp
      ring
    rw [← hprod, ← Finset.prod_zpow, ← Finset.prod_mul_distrib, Fin.prod_univ_three]
    simp only [← zpow_add₀ (hne _)]
    generalize Q t = q
    fin_cases q <;> simp [sub_eq_add_neg] <;> ring
  have hsum : ∀ h : T.Tet → ℤ, ∏ t, (-1 : ℂ) ^ h t = (-1 : ℂ) ^ ∑ t, h t := fun h => by
    induction (univ : Finset T.Tet) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp only [neumannZagierA, neumannZagierB, Matrix.sub_apply]
  rcases eq_or_ne i t₀ with rfl | hi
  · simp only [shapeIncidence_apply_loop, key, Finset.prod_mul_distrib]
    rw [show (∏ t, ∏ j, edgeParameters (z t) j ^ L.cornerCount t j) = 1 from hL L, one_mul,
      ← Finset.sum_neg_distrib]
    exact hsum _
  · simp only [shapeIncidence_apply_edge _ hi,
      fun t => key (fun j => (T.edgeCount (e i) t j : ℤ)) t, Finset.prod_mul_distrib]
    simp only [zpow_natCast, hE, one_mul, ← Finset.sum_neg_distrib]
    exact hsum _

/-! ### The figure-eight knot -/

/-- The rows of the edge with six corners and of the short loop. -/
theorem matrices_figureEight (i t : Bool) :
    neumannZagierA figureEight (fun _ => 0) edgeRows true shortLoop i t =
        (if i then -1 else 1) ∧
      neumannZagierB figureEight (fun _ => 0) edgeRows true shortLoop i t =
        (if i then (if t then -1 else 0) else if t then 2 else -1) ∧
      neumannZagierA figureEight (fun t => if t then 0 else 1) edgeRows true shortLoop i t =
        (if i then (if t then -1 else 0) else 1) ∧
      neumannZagierB figureEight (fun t => if t then 0 else 1) edgeRows true shortLoop i t =
        (if i then -1 else 2) := by
  simp only [neumannZagierA, neumannZagierB, Matrix.sub_apply]
  cases i <;> cases t <;>
    simp [shapeIncidence_apply_loop, shapeIncidence_apply_edge, cornerCount_shortLoop,
      show edgeRows false = figureEight.edge false ⟨{0, 1}, rfl⟩ from rfl,
      edgeCount_figureEight]

/-- The matrices printed by Dimofte and Garoufalidis for the figure-eight knot: with their pairs of
edges, their edge equation `2 Z + Z'' + 2 W + W'' = 2 π i` and their meridian `-Z' + W = 0`. -/
theorem matrices_figureEight_source (i t : Bool) :
    neumannZagierA figureEight (fun t => if t then 1 else 2) edgeRows false shortLoop i t =
        (if i then 2 else 1) ∧
      neumannZagierB figureEight (fun t => if t then 1 else 2) edgeRows false shortLoop i t =
        (if i then 1 else if t then 0 else 1) := by
  simp only [neumannZagierA, neumannZagierB, Matrix.sub_apply]
  cases i <;> cases t <;>
    simp [shapeIncidence_apply_loop, shapeIncidence_apply_edge, cornerCount_shortLoop,
      show edgeRows true = figureEight.edge false ⟨{0, 2}, rfl⟩ from rfl,
      edgeCount_figureEight]

/-- For a simple curve the row is that of its turning numbers, the meridian's with its sign for
the opposite orientation. -/
theorem row_shortLoop_eq_turningNumber (Q : Bool → Fin 3) (t₀ t : Bool) :
    neumannZagierA figureEight Q edgeRows t₀ shortLoop t₀ t =
        meridian.turningNumber t (Q t + 1) - meridian.turningNumber t (Q t) ∧
      neumannZagierB figureEight Q edgeRows t₀ shortLoop t₀ t =
        meridian.turningNumber t (Q t + 1) - meridian.turningNumber t (Q t + 2) := by
  have h : ∀ t j, meridian.turningNumber t j = -shortLoop.cornerCount t j := by
    intro t j
    rw [cornerCount_shortLoop]
    revert t j
    unfold NormalMulticurve.turningNumber NormalMulticurve.cornerTurning signedCount
    decide +kernel
  simp only [neumannZagierA, neumannZagierB, Matrix.sub_apply, h]
  rw [shapeIncidence_apply_loop, shapeIncidence_apply_loop, shapeIncidence_apply_loop, add_zero]
  constructor <;> ring

/-- They are symplectic and of full rank. -/
theorem symplectic_figureEight :
    (neumannZagierA figureEight (fun _ => 0) edgeRows true shortLoop *
        (neumannZagierB figureEight (fun _ => 0) edgeRows true shortLoop)ᵀ).IsSymm ∧
      (fromCols (neumannZagierA figureEight (fun _ => 0) edgeRows true shortLoop)
        (neumannZagierB figureEight (fun _ => 0) edgeRows true shortLoop)).rank = 2 := by
  have hA := fun i t => (matrices_figureEight i t).1
  have hB := fun i t => (matrices_figureEight i t).2.1
  set A := neumannZagierA figureEight (fun _ => 0) edgeRows true shortLoop
  set B := neumannZagierB figureEight (fun _ => 0) edgeRows true shortLoop
  refine ⟨?_, le_antisymm (Matrix.rank_le_card_height _) ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.mul_apply]
    cases i <;> cases j <;> simp [hA, hB]
  · let C : Matrix Bool Bool ℤ := Matrix.of fun i t =>
      if i then (if t then -1 else 0) else if t then -2 else -1
    have hC : B * C = 1 := by
      ext i j
      simp only [Matrix.mul_apply]
      cases i <;> cases j <;> simp [hB, C]
    calc 2 = (1 : Matrix Bool Bool ℤ).rank := by simp
      _ = (fromCols A B * fromRows 0 C).rank := by rw [fromCols_mul_fromRows]; simp [hC]
      _ ≤ _ := Matrix.rank_mul_le_left _ _

/-- They stay symplectic for a mixed choice of the pairs and for the other deleted edge. -/
theorem symplectic_figureEight_mixed :
    ∀ t₀ : Bool, (neumannZagierA figureEight (fun t => if t then 0 else 1) edgeRows t₀ shortLoop *
      (neumannZagierB figureEight (fun t => if t then 0 else 1) edgeRows t₀ shortLoop)ᵀ).IsSymm := by
  intro t₀
  cases t₀
  · ext i j
    simp only [transpose_apply, Matrix.mul_apply, neumannZagierA, neumannZagierB, Matrix.sub_apply]
    cases i <;> cases j <;>
      simp [shapeIncidence_apply_loop, shapeIncidence_apply_edge, cornerCount_shortLoop,
        show edgeRows true = figureEight.edge false ⟨{0, 2}, rfl⟩ from rfl, edgeCount_figureEight]
  · have hA := fun i t => (matrices_figureEight i t).2.2.1
    have hB := fun i t => (matrices_figureEight i t).2.2.2
    ext i j
    simp only [transpose_apply, Matrix.mul_apply]
    cases i <;> cases j <;> simp [hA, hB]

/-- A null-homologous loop repeats the row of an edge and the rank drops. -/
theorem rank_linkingLoop :
    (fromCols (neumannZagierA figureEight (fun _ => 0) edgeRows true (linkingLoop true))
      (neumannZagierB figureEight (fun _ => 0) edgeRows true (linkingLoop true))).rank < 2 := by
  set R := fromCols (neumannZagierA figureEight (fun _ => 0) edgeRows true (linkingLoop true))
    (neumannZagierB figureEight (fun _ => 0) edgeRows true (linkingLoop true))
  have hc : ∀ t j, (linkingLoop true).cornerCount t j =
      (figureEight.edgeCount (figureEight.edge false ⟨{0, 1}, rfl⟩) t j : ℤ) := by
    intro t j
    simp only [edgeCount_figureEight]
    revert t j
    simp only [CuspLoop.cornerCount]
    intro t j
    fin_cases t <;> fin_cases j <;> simp +decide
  have hrow : ∀ i x, R i x = R false x := by
    have h : ∀ i k t, shapeIncidence figureEight (fun _ => 0) edgeRows true (linkingLoop true) k i t =
        (figureEight.edgeCount (edgeRows false) t (0 + k) : ℤ) := by
      intro i k t
      cases i
      · exact shapeIncidence_apply_edge k (by decide) t
      · exact (shapeIncidence_apply_loop k t).trans (hc t _)
    rintro i (t | t) <;> simp [R, neumannZagierA, neumannZagierB, h]
  have : R = (Matrix.of fun (_ : Bool) (_ : Unit) => (1 : ℤ)) *
      Matrix.of fun (_ : Unit) x => R false x := by
    ext i x
    simp [Matrix.mul_apply, hrow i x]
  rw [this]
  exact lt_of_le_of_lt ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _))
    (by decide)

/-- One flattening vanishes on the short and on the long loop; others do not. -/
theorem exists_flattening_figureEight :
    (∃ f, figureEight.IsCombinatorialFlattening shortLoop f ∧
      figureEight.IsCombinatorialFlattening longLoop f) ∧
    ∃ f, figureEight.IsCombinatorialFlattening shortLoop f ∧
      ¬figureEight.IsCombinatorialFlattening longLoop f := by
  have hl : ∀ t j, longLoop.cornerCount t j =
      if t then ![-2, 0, -2] j else ![2, 2, 0] j := by
    intro t j
    revert t j
    simp only [CuspLoop.cornerCount]
    intro t j
    fin_cases t <;> fin_cases j <;> simp +decide
  have hfam := fun a b : ℤ => (isCombinatorialFlattening_iff_figureEight
    fun t => if t then ![1 - a - b, b, a] else ![b, 1 - a - b, a]).2 ⟨a, b, rfl⟩
  refine ⟨⟨_, hfam 0 0, (hfam 0 0).1, (hfam 0 0).2.1, (hfam 0 0).2.2.1, ?_⟩,
    ⟨_, hfam 1 0, fun h => ?_⟩⟩
  · simp [hl, Fin.sum_univ_three]
  · have := h.2.2.2
    simp [hl, Fin.sum_univ_three] at this

end SpineCalculus.NeumannZagierSanity

end
