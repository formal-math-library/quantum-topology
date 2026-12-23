import Canon.Topology.ThreeManifold.TuraevViro.Coloring
import Canon.TuraevViro.TetColouring.Sanity
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

noncomputable section

open Finset QuantumGroup TuraevViro

namespace TuraevViro.ColoringSanity

/-- The empty gluing, with no tetrahedra: the triangulation of the empty manifold. -/
def emptyGluing : TetrahedralGluing (Fin 0) where
  partner f := f
  vertexMap _ := 1
  partner_partner _ := rfl
  partner_ne f := f.1.elim0
  vertexMap_self f := f.1.elim0
  vertexMap_partner f := f.1.elim0

/-- One tetrahedron, its face opposite `0` glued to the face opposite `1` by the transposition
`(0 1)` and its face opposite `2` to the face opposite `3` by `(2 3)`. -/
def foldGluing : TetrahedralGluing (Fin 1) where
  partner f := (f.1, Equiv.swap (0 : Fin 4) 1 (Equiv.swap (2 : Fin 4) 3 f.2))
  vertexMap f := if f.2 = 0 ∨ f.2 = 1 then Equiv.swap 0 1 else Equiv.swap 2 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The tetrahedron colouring `1` on the edges `01, 02, 13, 23` and `0` on `03, 12`. -/
def cycleColoring : TetrahedronEdge → ℕ := fun p =>
  if (p : Sym2 (Fin 4)) = s(0, 3) ∨ (p : Sym2 (Fin 4)) = s(1, 2) then 0 else 1

/-- The tetrahedron colouring `1` on the three edges at the vertex `0` and `0` on the others. -/
def starColoring : TetrahedronEdge → ℕ := fun p => if (0 : Fin 4) ∈ (p : Sym2 (Fin 4)) then 1 else 0

/-- The tetrahedron colouring `1` on `01, 02, 13, 23`, `2` on `03` and `0` on `12`. -/
def skewColoring : TetrahedronEdge → ℕ := fun p =>
  if (p : Sym2 (Fin 4)) = s(0, 3) then 2 else if (p : Sym2 (Fin 4)) = s(1, 2) then 0 else 1

/-- `[1]_q = 1`. -/
theorem quantumInt_one' (q : ℂˣ) : balancedInt q 1 = 1 := by
  simp only [balancedInt, Int.sign_one, Int.cast_one, isUnit_one, Int.natAbs_of_isUnit, range_one,
    Nat.cast_one, sub_self, zero_sub, zpow_neg, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, sum_singleton, CharP.cast_eq_zero, mul_zero, zpow_ofNat, pow_zero,
    inv_one, mul_one]

/-- `[2]_q = q + q⁻¹`. -/
theorem quantumInt_two' (q : ℂˣ) : balancedInt q 2 = (q : ℂ) + (q : ℂ)⁻¹ := by
  norm_num [balancedInt, sum_range_succ, Units.val_zpow_eq_zpow_val,
    show Int.sign 2 = 1 from rfl]

/-- `[n+1]_q! = [n]_q! [n+1]_q`. -/
theorem quantumFactorial_succ' (q : ℂˣ) (n : ℕ) :
    balancedFactorial q (n + 1) = balancedFactorial q n * balancedInt q ((n : ℤ) + 1) := by
  simp only [balancedFactorial, prod_range_succ]

/-- `[0]_q! = 1`. -/
theorem quantumFactorial_zero' (q : ℂˣ) : balancedFactorial q 0 = 1 := by
  simp only [balancedFactorial, range_zero, prod_empty]

/-- `[1]_q! = 1`. -/
theorem quantumFactorial_one' (q : ℂˣ) : balancedFactorial q 1 = 1 := by
  simp only [balancedFactorial, range_one, prod_singleton, CharP.cast_eq_zero, zero_add,
    quantumInt_one']

/-- `[2]_q! = q + q⁻¹`. -/
theorem quantumFactorial_two' (q : ℂˣ) : balancedFactorial q 2 = (q : ℂ) + (q : ℂ)⁻¹ := by
  rw [quantumFactorial_succ', quantumFactorial_one', one_mul]
  norm_num [quantumInt_two']

/-- At `q = 1` the quantum integers are the integers. -/
theorem quantumInt_one_succ (n : ℕ) : balancedInt (1 : ℂˣ) ((n : ℤ) + 1) = n + 1 := by
  rw [balancedInt, Int.sign_eq_one_of_pos (by omega),
    show ((n : ℤ) + 1).natAbs = n + 1 by omega]
  simp only [Int.cast_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, one_zpow,
    Units.val_one, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul]

/-- At `q = 1` the quantum factorials are the factorials. -/
theorem quantumFactorial_one_units (n : ℕ) : balancedFactorial (1 : ℂˣ) n = n.factorial := by
  induction n with
  | zero => simp only [balancedFactorial, range_zero, prod_empty, Nat.factorial_zero, Nat.cast_one]
  | succ n ih =>
    rw [quantumFactorial_succ', ih, quantumInt_one_succ, Nat.factorial_succ]
    push_cast
    ring

/-- The edges of a tetrahedron are the edges of Mathlib's complete graph on `Fin 4`. -/
def tetrahedronEdgeEquivTop : TetrahedronEdge ≃ (⊤ : SimpleGraph (Fin 4)).edgeSet :=
  Equiv.subtypeEquivRight fun p => by
    rw [SimpleGraph.edgeSet_top]
    rfl

/-- A colouring of the edges of a tetrahedron is Mathlib's edge labelling of the complete graph on
`Fin 4` by `ℕ`. -/
def coloringEquivTopEdgeLabeling :
    (TetrahedronEdge → ℕ) ≃ SimpleGraph.TopEdgeLabeling (Fin 4) ℕ :=
  tetrahedronEdgeEquivTop.arrowCongr (Equiv.refl ℕ)

/-- The zero colouring of a tetrahedron is admissible at level `2`. -/
theorem zero_isAdmissibleTetrahedronColoring :
    IsAdmissibleTetrahedronColoring 2 (fun _ => 0) := by
  unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
  decide

/-- The constant colouring `1` is admissible at no level: every face sum is `3`, odd. -/
theorem one_not_isAdmissibleTetrahedronColoring (r : ℕ) :
    ¬IsAdmissibleTetrahedronColoring r (fun _ => 1) := by
  intro h
  obtain ⟨-, -, -, -, -, -, he, -⟩ := h 0
  exact absurd he (by decide)

/-- At level `3` (`I_3 = {0, 1}`, face sums at most `2`), the colouring `1` on a 4-cycle of edges
and `0` on the other two is admissible, and so is the colouring `1` on the three edges at one
vertex and `0` on the opposite face: admissibility is a condition on faces, not on the (here odd)
triples of edges at a vertex. -/
theorem cycleColoring_starColoring_isAdmissible :
    IsAdmissibleTetrahedronColoring 3 cycleColoring ∧
      IsAdmissibleTetrahedronColoring 3 starColoring := by
  unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
  decide

/-- The constant colouring `2` is admissible at level `5` but not at level `4`, where the face sum
`6` exceeds `2(r - 2) = 4`. -/
theorem two_isAdmissible_level :
    IsAdmissibleTetrahedronColoring 5 (fun _ => 2) ∧
      ¬IsAdmissibleTetrahedronColoring 4 (fun _ => 2) := by
  unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
  decide

/-- The constant colouring `n`, which puts the triple `(a, a, a)` of the colour `a = n / 2` on
every face, is admissible at a level `r ≥ 3` exactly when `n` is even, so that `a` is an integer,
and `3 n ≤ 2 (r - 2)`, that is `a ≤ (r - 2) / 3`. -/
theorem const_isAdmissibleTetrahedronColoring_iff {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    IsAdmissibleTetrahedronColoring r (fun _ => n) ↔ Even n ∧ 3 * n ≤ 2 * (r - 2) := by
  unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
  simp only [Finset.mem_range]
  have hpar : Even (n + n + n) ↔ Even n := by
    rw [Nat.even_add, Nat.even_add]
    simp
  constructor
  · intro h
    obtain ⟨-, -, -, -, -, -, he, hs⟩ := h 0
    exact ⟨hpar.1 he, by omega⟩
  · rintro ⟨he, hs⟩ a
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hpar.2 he, by omega⟩

/-- The colouring `b` on a 4-cycle of edges and `0` on the other two, which puts the triple
`(0, b, b)` on every face, is admissible at a level `r ≥ 2` for every colour `b ≤ r - 2`. -/
theorem cycle_isAdmissibleTetrahedronColoring {r b : ℕ} (hr : 2 ≤ r) (hb : b ≤ r - 2) :
    IsAdmissibleTetrahedronColoring r fun p =>
      if (p : Sym2 (Fin 4)) = s(0, 3) ∨ (p : Sym2 (Fin 4)) = s(1, 2) then 0 else b := by
  have key : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R],
      (P ∧ ¬Q ∧ ¬R) ∨ (¬P ∧ Q ∧ ¬R) ∨ (¬P ∧ ¬Q ∧ R) →
        IsAdmissibleColorTriple r (if P then 0 else b) (if Q then 0 else b)
          (if R then 0 else b) := by
    intro P Q R _ _ _ h
    unfold IsAdmissibleColorTriple levelColors
    simp only [Finset.mem_range]
    rcases h with ⟨hP, hQ, hR⟩ | ⟨hP, hQ, hR⟩ | ⟨hP, hQ, hR⟩ <;>
      simp only [hP, hQ, hR, if_true, if_false] <;>
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨b, by omega⟩,
        by omega⟩
  intro a
  exact key _ _ _ (by revert a; decide)

/-- Link with the edges as sets of two vertices. Reading an edge `s(k, l)` of the tetrahedron as
the set `{k, l}`, the admissible colourings are those of `TuraevViro.IsAdmissibleTetColouring`,
which names each face by its three vertices. -/
theorem isAdmissibleTetrahedronColoring_iff_isAdmissibleTetColouring (r : ℕ)
    (c : TetEdge → ℕ) :
    (IsAdmissibleTetrahedronColoring r fun p =>
        c ⟨(p : Sym2 (Fin 4)).toFinset, Sym2.card_toFinset_of_not_isDiag _ p.2⟩) ↔
      IsAdmissibleTetColouring r c :=
  (TetColouringSanity.isAdmissibleTetColouring_iff_isAdmissibleTetrahedronColoring r c).symm

/-- Every colouring of the empty triangulation is admissible, at every level. -/
theorem emptyGluing_isAdmissibleColoring (r : ℕ) (c : emptyGluing.Edge → ℕ) :
    emptyGluing.IsAdmissibleColoring r c := fun t => t.elim0

/-- In the one-tetrahedron gluing, the edges `02` and `12` are one edge (across faces `0 ↔ 1`),
and so are `03` and `02` (across faces `2 ↔ 3`). -/
theorem foldGluing_edge_eq :
    foldGluing.edge 0 0 2 = foldGluing.edge 0 1 2 ∧
      foldGluing.edge 0 0 3 = foldGluing.edge 0 0 2 := by
  have h₁ : foldGluing.EdgeGlued (0, tetrahedronEdge 1 2) (0, tetrahedronEdge 0 2) :=
    ⟨0, by decide, rfl, by decide⟩
  have h₂ : foldGluing.EdgeGlued (0, tetrahedronEdge 0 3) (0, tetrahedronEdge 0 2) :=
    ⟨2, by decide, rfl, by decide⟩
  exact ⟨(Quot.sound h₁).symm, Quot.sound h₂⟩

/-- The admissible tetrahedron colouring `cycleColoring` gives the glued edges `02` and `12`
different colours, so it is not induced by any colouring of the one-tetrahedron gluing. -/
theorem cycleColoring_not_descends :
    ¬∃ c : foldGluing.Edge → ℕ, foldGluing.tetrahedronColoring c 0 = cycleColoring := by
  rintro ⟨c, hc⟩
  have h := congrArg c foldGluing_edge_eq.1
  have h₁ : c (foldGluing.edge 0 0 2) = cycleColoring (tetrahedronEdge 0 2) := congrFun hc _
  have h₂ : c (foldGluing.edge 0 1 2) = cycleColoring (tetrahedronEdge 1 2) := congrFun hc _
  rw [h₁, h₂] at h
  exact absurd h (by decide)

/-- The constant colouring `1` of the one-tetrahedron gluing is admissible at no level. -/
theorem not_foldGluing_isAdmissibleColoring_one (r : ℕ) :
    ¬foldGluing.IsAdmissibleColoring r (fun _ => 1) := fun h =>
  one_not_isAdmissibleTetrahedronColoring r (h 0)

/-- The zero colouring of the one-tetrahedron gluing is admissible at level `2`. -/
theorem foldGluing_isAdmissibleColoring_zero :
    foldGluing.IsAdmissibleColoring 2 (fun _ => 0) := fun _ =>
  zero_isAdmissibleTetrahedronColoring

/-- In the one-tetrahedron gluing the edges `01` and `23` stay distinct: both gluing maps fix the
local edge `01`, so whether a local edge is `01` is invariant under the identifications. -/
theorem foldGluing_edge_01_ne_23 : foldGluing.edge 0 0 1 ≠ foldGluing.edge 0 2 3 := by
  intro h
  have key := congrArg (Quot.lift
    (fun p : Fin 1 × TetrahedronEdge => decide ((p.2 : Sym2 (Fin 4)) = s(0, 1))) (by
      rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, -, -, hy⟩
      simp only at hy ⊢
      rw [hy]
      clear hy
      revert t a x
      decide)) h
  exact absurd key (by decide)

/-- An edge of colour `0` has weight `1`. -/
theorem edgeWeight_of_eq_zero {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (c : g.Edge → ℕ)
    (e : g.Edge) (h : c e = 0) : g.edgeWeight q c e = 1 := by
  simp only [TetrahedralGluing.edgeWeight, colorWeight, h, pow_zero, balancedInt,
    CharP.cast_eq_zero, zero_add, Int.sign_one, Int.cast_one, isUnit_one, Int.natAbs_of_isUnit,
    range_one, Nat.cast_one, sub_self, zero_sub, zpow_neg, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, sum_singleton, mul_zero, zpow_ofNat, inv_one, mul_one]

/-- An edge of colour `1` has weight `-[2] = -(q + q⁻¹)`. -/
theorem edgeWeight_of_eq_one {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (c : g.Edge → ℕ)
    (e : g.Edge) (h : c e = 1) : g.edgeWeight q c e = -((q : ℂ) + (q : ℂ)⁻¹) := by
  simp only [TetrahedralGluing.edgeWeight, colorWeight, h]
  norm_num [quantumInt_two']

/-- The edge weight is Chen–Yang's `w_{c(e)/2} = (-1)^{2i} [2i + 1]` of the spin colour
`i = c(e)/2`. -/
theorem edgeWeight_eq_spinWeight {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (c : g.Edge → ℕ)
    (e : g.Edge) : g.edgeWeight q c e = spinWeight q ((c e : ℚ) / 2) := by
  have h : ⌊2 * ((c e : ℚ) / 2)⌋ = (c e : ℤ) := by
    rw [show 2 * ((c e : ℚ) / 2) = (c e : ℚ) by ring, Int.floor_natCast]
  simp only [TetrahedralGluing.edgeWeight, colorWeight, spinWeight, h, zpow_natCast]

/-- A face all of whose edges have colour `0` has trihedral weight `θ(0, 0, 0) = 1`. -/
theorem faceWeight_zero {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (t : τ) (a : Fin 4) :
    g.faceWeight q (fun _ => 0) t a = 1 := by
  simp only [TetrahedralGluing.faceWeight, trihedralCoefficient,
    TetrahedralGluing.tetrahedronColoring, add_zero, Nat.zero_div, pow_zero, zero_add,
    quantumFactorial_one', tsub_self, quantumFactorial_zero', mul_one, ne_eq, one_ne_zero,
    not_false_eq_true, div_self]

/-- A face with edge colours `(1, 1, 0)` has trihedral weight `θ(1, 1, 0) = -[2]`. -/
theorem faceWeight_one_one_zero {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (c : g.Edge → ℕ)
    (t : τ) (a : Fin 4) (h₀₁ : g.tetrahedronColoring c t (faceEdge a 0 1) = 1)
    (h₁₂ : g.tetrahedronColoring c t (faceEdge a 1 2) = 1)
    (h₀₂ : g.tetrahedronColoring c t (faceEdge a 0 2) = 0) :
    g.faceWeight q c t a = -((q : ℂ) + (q : ℂ)⁻¹) := by
  simp only [TetrahedralGluing.faceWeight, h₀₁, h₁₂, h₀₂, trihedralCoefficient]
  norm_num [quantumFactorial_zero', quantumFactorial_one', quantumFactorial_two']

/-- A face all of whose edges have colour `0` has theta weight `⟨0, 0, 0⟩ = 1`. -/
theorem thetaFaceWeight_zero {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (t : τ) (a : Fin 4) :
    g.thetaFaceWeight q (fun _ => 0) t a = 1 := by
  simp only [TetrahedralGluing.thetaFaceWeight, thetaSymbol, TetrahedralGluing.tetrahedronColoring,
    add_zero, Nat.zero_div, pow_zero, tsub_self, quantumFactorial_zero', mul_one, zero_add,
    quantumFactorial_one', ne_eq, one_ne_zero, not_false_eq_true, div_self]

/-- A face with edge colours `(1, 1, 0)` has theta weight `⟨1, 1, 0⟩ = -1/[2]`. -/
theorem thetaFaceWeight_one_one_zero {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ)
    (c : g.Edge → ℕ) (t : τ) (a : Fin 4) (h₀₁ : g.tetrahedronColoring c t (faceEdge a 0 1) = 1)
    (h₁₂ : g.tetrahedronColoring c t (faceEdge a 1 2) = 1)
    (h₀₂ : g.tetrahedronColoring c t (faceEdge a 0 2) = 0) :
    g.thetaFaceWeight q c t a = -1 / ((q : ℂ) + (q : ℂ)⁻¹) := by
  simp only [TetrahedralGluing.thetaFaceWeight, h₀₁, h₁₂, h₀₂, thetaSymbol]
  norm_num [quantumFactorial_zero', quantumFactorial_one', quantumFactorial_two']

/-- The zero colouring gives every tetrahedron tetrahedral weight `τ(0, …, 0) = 1`. -/
theorem tetrahedronWeight_zero {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (t : τ) :
    g.tetrahedronWeight q (fun _ => 0) t = 1 := by
  simp only [TetrahedralGluing.tetrahedronWeight, tetrahedralCoefficient, racahQuadSum,
    TetrahedralGluing.tetrahedronColoring, add_zero, Nat.zero_div, racahFaceSum,
    Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, zero_tsub, quantumFactorial_zero',
    Matrix.cons_val_one, mul_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Nat.succ_eq_add_one, Nat.reduceAdd, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_fin_one, prod_const_one, ne_eq, one_ne_zero, not_false_eq_true, div_self,
    sixJSymbol, racahSum, max_self, Matrix.cons_val_three, Fin.succ_one_eq_two, min_self, Icc_self,
    Fin.prod_univ_four, tsub_zero, sum_singleton, pow_zero, zero_add, quantumFactorial_one']

/-- At `q = 1`, a tetrahedron coloured by `skewColoring` (faces `(1, 1, 0)`, `(1, 1, 2)`,
`(1, 1, 2)`, `(0, 1, 1)`) has tetrahedral weight `3`. Arranging the colours other than by faces
(e.g. the linear order `(c₂₃, c₁₂, c₂₄, c₁₃, c₁₄, c₃₄)`) gives an empty Racah sum, `0`. -/
theorem tetrahedronWeight_skew {τ : Type} (g : TetrahedralGluing τ) (c : g.Edge → ℕ) (t : τ)
    (hc : g.tetrahedronColoring c t = skewColoring) : g.tetrahedronWeight 1 c t = 3 := by
  have e₀₁ : skewColoring (tetrahedronEdge 0 1) = 1 := by decide
  have e₀₂ : skewColoring (tetrahedronEdge 0 2) = 1 := by decide
  have e₁₂ : skewColoring (tetrahedronEdge 1 2) = 0 := by decide
  have e₂₃ : skewColoring (tetrahedronEdge 2 3) = 1 := by decide
  have e₁₃ : skewColoring (tetrahedronEdge 1 3) = 1 := by decide
  have e₀₃ : skewColoring (tetrahedronEdge 0 3) = 2 := by decide
  simp only [TetrahedralGluing.tetrahedronWeight, hc, e₀₁, e₀₂, e₁₂, e₂₃, e₁₃, e₀₃]
  norm_num [tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum, racahQuadSum,
    quantumFactorial_one_units, Fin.prod_univ_four, Fin.prod_univ_three, Nat.factorial,
    Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- At `q = 1`, the `6j` weight of a tetrahedron coloured by `skewColoring` is
`{1 1 0; 1 1 2} = [3]! = 6`. -/
theorem sixJTetrahedronWeight_skew {τ : Type} (g : TetrahedralGluing τ) (c : g.Edge → ℕ) (t : τ)
    (hc : g.tetrahedronColoring c t = skewColoring) : g.sixJTetrahedronWeight 1 c t = 6 := by
  have e₀₁ : skewColoring (tetrahedronEdge 0 1) = 1 := by decide
  have e₀₂ : skewColoring (tetrahedronEdge 0 2) = 1 := by decide
  have e₁₂ : skewColoring (tetrahedronEdge 1 2) = 0 := by decide
  have e₂₃ : skewColoring (tetrahedronEdge 2 3) = 1 := by decide
  have e₁₃ : skewColoring (tetrahedronEdge 1 3) = 1 := by decide
  have e₀₃ : skewColoring (tetrahedronEdge 0 3) = 2 := by decide
  simp only [TetrahedralGluing.sixJTetrahedronWeight, hc, e₀₁, e₀₂, e₁₂, e₂₃, e₁₃, e₀₃]
  norm_num [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, quantumFactorial_one_units,
    Fin.prod_univ_four, Fin.prod_univ_three, Nat.factorial, Matrix.cons_val, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- The zero colouring gives every tetrahedron `6j` weight `{0 0 0; 0 0 0} = 1`. -/
theorem sixJTetrahedronWeight_zero {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (t : τ) :
    g.sixJTetrahedronWeight q (fun _ => 0) t = 1 := by
  simp only [TetrahedralGluing.sixJTetrahedronWeight, sixJSymbol, racahSum, racahFaceSum,
    TetrahedralGluing.tetrahedronColoring, add_zero, Nat.zero_div, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, max_self, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_three, Fin.succ_one_eq_two, Matrix.cons_val_fin_one, racahQuadSum, min_self,
    Icc_self, Fin.prod_univ_four, tsub_zero, Fin.prod_univ_three, zero_tsub, quantumFactorial_zero',
    mul_one, sum_singleton, pow_zero, zero_add, quantumFactorial_one', ne_eq, one_ne_zero,
    not_false_eq_true, div_self]

/-- The zero colouring gives every tetrahedron Chen–Yang weight `1`. -/
theorem spinTetrahedronWeight_zero {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (t : τ) :
    g.spinTetrahedronWeight q (fun _ => 0) t = 1 := by
  simp only [TetrahedralGluing.spinTetrahedronWeight, spinSixJSymbol, spinTriangleCoefficient,
    TetrahedralGluing.tetrahedronColoring, CharP.cast_eq_zero, zero_div, add_zero, sub_self,
    Nat.floor_zero, quantumFactorial_zero', mul_one, zero_add, quantumFactorial_one', ne_eq,
    one_ne_zero, not_false_eq_true, div_self, one_div, Complex.one_cpow, mul_zero, Int.floor_zero,
    neg_zero, zpow_ofNat, pow_zero, sixJSymbol, racahSum, racahFaceSum, Nat.zero_div, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, max_self, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_three, Fin.succ_one_eq_two, Matrix.cons_val_fin_one, racahQuadSum, min_self,
    Icc_self, Fin.prod_univ_four, tsub_zero, Fin.prod_univ_three, zero_tsub, sum_singleton]

/-- At `q = 1`, a tetrahedron coloured by `cycleColoring` (spins `½, ½, 0, ½, ½, 0`) has Chen–Yang
weight `Δ(½, ½, 0)⁴ · (√-1)^{-4} · (-[2]!) = (1/2)² · (-2) = -1/2`. -/
theorem spinTetrahedronWeight_cycle {τ : Type} (g : TetrahedralGluing τ) (c : g.Edge → ℕ)
    (t : τ) (hc : g.tetrahedronColoring c t = cycleColoring) :
    g.spinTetrahedronWeight 1 c t = -1 / 2 := by
  have e₀₁ : cycleColoring (tetrahedronEdge 0 1) = 1 := by decide
  have e₀₂ : cycleColoring (tetrahedronEdge 0 2) = 1 := by decide
  have e₁₂ : cycleColoring (tetrahedronEdge 1 2) = 0 := by decide
  have e₂₃ : cycleColoring (tetrahedronEdge 2 3) = 1 := by decide
  have e₁₃ : cycleColoring (tetrahedronEdge 1 3) = 1 := by decide
  have e₀₃ : cycleColoring (tetrahedronEdge 0 3) = 0 := by decide
  have hX : ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = 1 / 2 := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  simp only [TetrahedralGluing.spinTetrahedronWeight, hc, e₀₁, e₀₂, e₁₂, e₂₃, e₁₃, e₀₃]
  norm_num [spinSixJSymbol, spinTriangleCoefficient, sixJSymbol, racahSum, racahFaceSum,
    racahQuadSum, quantumFactorial_one_units, Fin.prod_univ_four, Fin.prod_univ_three,
    Nat.factorial, Complex.I_pow_four, Matrix.cons_val, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  linear_combination (2 * (((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ 2 + 1 / 2)) * hX

/-- The edge with ends `k`, `l` does not depend on the order of its ends. -/
theorem tetrahedronEdge_comm (k l : Fin 4) (h : k ≠ l) :
    tetrahedronEdge k l h = tetrahedronEdge l k h.symm :=
  Subtype.ext Sym2.eq_swap

/-- Two edges agree exactly when they have the same two ends. -/
theorem tetrahedronEdge_eq_iff (k l k' l' : Fin 4) (h : k ≠ l) (h' : k' ≠ l') :
    tetrahedronEdge k l h = tetrahedronEdge k' l' h' ↔ k = k' ∧ l = l' ∨ k = l' ∧ l = k' := by
  rw [← Sym2.eq_iff]
  exact Subtype.ext_iff

/-- Every edge of a tetrahedron joins two distinct vertices `k < l`. -/
theorem exists_tetrahedronEdge_eq (e : TetrahedronEdge) :
    ∃ (k l : Fin 4) (h : k < l), e = tetrahedronEdge k l h.ne := by
  revert e
  decide

/-- A tetrahedron has six edges. -/
theorem card_tetrahedronEdge : Fintype.card TetrahedronEdge = 6 := by
  decide

/-- The three edges `faceEdge a 0 1`, `faceEdge a 1 2`, `faceEdge a 0 2` are the three edges of
the face opposite the vertex `a`: the edges that do not contain `a`. -/
theorem not_mem_iff_eq_faceEdge (a : Fin 4) (e : TetrahedronEdge) :
    a ∉ (e : Sym2 (Fin 4)) ↔ e = faceEdge a 0 1 ∨ e = faceEdge a 1 2 ∨ e = faceEdge a 0 2 := by
  revert a e
  decide

/-- On the face opposite the vertex `3` the three edges are `01`, `12` and `02`; on the face
opposite `0` they are `12`, `23` and `13`. -/
theorem faceEdge_three_zero :
    faceEdge 3 0 1 = tetrahedronEdge 0 1 ∧ faceEdge 3 1 2 = tetrahedronEdge 1 2 ∧
      faceEdge 3 0 2 = tetrahedronEdge 0 2 ∧ faceEdge 0 0 1 = tetrahedronEdge 1 2 ∧
      faceEdge 0 1 2 = tetrahedronEdge 2 3 ∧ faceEdge 0 0 2 = tetrahedronEdge 1 3 := by
  decide

/-- In the one-tetrahedron gluing the local edge `12` is glued to `02` across the pair of faces
`0 ↔ 1`, whose vertex map is the transposition `(0 1)`; the local edges `01` and `23` are not
glued, and neither is `12` to itself. -/
theorem foldGluing_edgeGlued :
    foldGluing.EdgeGlued (0, tetrahedronEdge 1 2) (0, tetrahedronEdge 0 2) ∧
      ¬foldGluing.EdgeGlued (0, tetrahedronEdge 0 1) (0, tetrahedronEdge 2 3) ∧
      ¬foldGluing.EdgeGlued (0, tetrahedronEdge 1 2) (0, tetrahedronEdge 1 2) := by
  unfold TetrahedralGluing.EdgeGlued
  decide

/-- The gluing of edges across a face is symmetric: the partner face glues back by the inverse
vertex map. -/
theorem edgeGlued_symm {τ : Type} (g : TetrahedralGluing τ) (x y : τ × TetrahedronEdge)
    (h : g.EdgeGlued x y) : g.EdgeGlued y x := by
  obtain ⟨a, ha, h₁, h₂⟩ := h
  have hp : g.partner (x.1, a) = (y.1, g.vertexMap (x.1, a) a) :=
    Prod.ext h₁ (g.vertexMap_self (x.1, a)).symm
  refine ⟨g.vertexMap (x.1, a) a, ?_, ?_, ?_⟩
  · rw [h₂, Sym2.mem_map]
    rintro ⟨b, hb, hab⟩
    exact ha ((g.vertexMap (x.1, a)).injective hab ▸ hb)
  · rw [← hp, g.partner_partner]
  · rw [← hp, g.vertexMap_partner, h₂, Sym2.map_map]
    simp

/-- A face with edge colours `(0, 1, 1)`, the colour `0` on the first edge, has trihedral weight
`-[2]`: the weight reads the three distinct edges of the face. -/
theorem faceWeight_zero_one_one {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (c : g.Edge → ℕ)
    (t : τ) (a : Fin 4) (h₀₁ : g.tetrahedronColoring c t (faceEdge a 0 1) = 0)
    (h₁₂ : g.tetrahedronColoring c t (faceEdge a 1 2) = 1)
    (h₀₂ : g.tetrahedronColoring c t (faceEdge a 0 2) = 1) :
    g.faceWeight q c t a = -((q : ℂ) + (q : ℂ)⁻¹) := by
  simp only [TetrahedralGluing.faceWeight, h₀₁, h₁₂, h₀₂, trihedralCoefficient]
  norm_num [quantumFactorial_zero', quantumFactorial_one', quantumFactorial_two']

/-- A face with edge colours `(0, 1, 1)` has theta weight `-1/[2]`. -/
theorem thetaFaceWeight_zero_one_one {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ)
    (c : g.Edge → ℕ) (t : τ) (a : Fin 4) (h₀₁ : g.tetrahedronColoring c t (faceEdge a 0 1) = 0)
    (h₁₂ : g.tetrahedronColoring c t (faceEdge a 1 2) = 1)
    (h₀₂ : g.tetrahedronColoring c t (faceEdge a 0 2) = 1) :
    g.thetaFaceWeight q c t a = -1 / ((q : ℂ) + (q : ℂ)⁻¹) := by
  simp only [TetrahedralGluing.thetaFaceWeight, h₀₁, h₁₂, h₀₂, thetaSymbol]
  norm_num [quantumFactorial_zero', quantumFactorial_one', quantumFactorial_two']

/-- At `q = 1`, the `6j` weight of a tetrahedron coloured by `cycleColoring` is
`{1 1 0; 1 1 0} = -[2]! = -2`. -/
theorem sixJTetrahedronWeight_cycle {τ : Type} (g : TetrahedralGluing τ) (c : g.Edge → ℕ) (t : τ)
    (hc : g.tetrahedronColoring c t = cycleColoring) : g.sixJTetrahedronWeight 1 c t = -2 := by
  have e₀₁ : cycleColoring (tetrahedronEdge 0 1) = 1 := by decide
  have e₀₂ : cycleColoring (tetrahedronEdge 0 2) = 1 := by decide
  have e₁₂ : cycleColoring (tetrahedronEdge 1 2) = 0 := by decide
  have e₂₃ : cycleColoring (tetrahedronEdge 2 3) = 1 := by decide
  have e₁₃ : cycleColoring (tetrahedronEdge 1 3) = 1 := by decide
  have e₀₃ : cycleColoring (tetrahedronEdge 0 3) = 0 := by decide
  simp only [TetrahedralGluing.sixJTetrahedronWeight, hc, e₀₁, e₀₂, e₁₂, e₂₃, e₁₃, e₀₃]
  norm_num [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, quantumFactorial_one_units,
    Fin.prod_univ_four, Fin.prod_univ_three, Nat.factorial, Matrix.cons_val, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-! ### The doubled tetrahedron, the figure-eight triangulation, and colourings of them -/

/-- The doubled tetrahedron: two tetrahedra, each face of one glued to the same face of the other
by the identity of the vertex labels. -/
def doubleGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner f := by simp
  partner_ne := by decide
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- The colouring of the doubled tetrahedron that restricts to `χ` on both tetrahedra. -/
def doubleColoring (χ : TetrahedronEdge → ℕ) : doubleGluing.Edge → ℕ :=
  Quot.lift (fun p => χ p.2) (by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, -, -, hy⟩
    have hxy : y = x := Subtype.ext (by simpa [doubleGluing] using hy)
    simp only [hxy])

/-- The gluing maps of the one-tetrahedron gluing preserve each of the local edges `01` and `23`. -/
theorem foldGluing_map_eq_iff : ∀ (t : Fin 1) (a : Fin 4) (x : TetrahedronEdge),
    ((x : Sym2 (Fin 4)).map (foldGluing.vertexMap (t, a)) = s(0, 1) ↔
        (x : Sym2 (Fin 4)) = s(0, 1)) ∧
      ((x : Sym2 (Fin 4)).map (foldGluing.vertexMap (t, a)) = s(2, 3) ↔
        (x : Sym2 (Fin 4)) = s(2, 3)) := by
  decide

/-- The colouring of the one-tetrahedron gluing with colour `b` on the edge `01`, colour `d` on
the edge `23` and colour `a` on the third edge, the class of `02`, `12`, `03` and `13`. -/
def foldColoring (a b d : ℕ) : foldGluing.Edge → ℕ :=
  Quot.lift (fun p : Fin 1 × TetrahedronEdge =>
    if (p.2 : Sym2 (Fin 4)) = s(0, 1) then b else if (p.2 : Sym2 (Fin 4)) = s(2, 3) then d else a)
    (by
      rintro ⟨t, x⟩ ⟨t', y⟩ ⟨v, -, -, hy⟩
      have h := foldGluing_map_eq_iff t v x
      simp only at hy ⊢
      simp only [hy, h.1, h.2])

/-- The face gluings of the ideal triangulation of the figure-eight knot complement by two
tetrahedra: the face opposite the vertex `j` of the first tetrahedron is glued to a face of the
second by the bijection `figureEightPerm j` of the vertices. -/
def figureEightPerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩]

/-- The ideal triangulation of the figure-eight knot complement by two tetrahedra: the faces
opposite `0, 1, 2, 3` of the first are glued to the faces opposite `0, 1, 3, 2` of the second. -/
def figureEightGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1 + 1, ![0, 1, 3, 2] f.2)
  vertexMap f := if f.1 = 0 then figureEightPerm f.2 else (figureEightPerm (![0, 1, 3, 2] f.2))⁻¹
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- Whether a local edge of the figure-eight triangulation lies in the class of the edge `01` of
the first tetrahedron: the local edges `01`, `12`, `23` of the first tetrahedron and `12`, `03`,
`13` of the second. -/
def figureEightFirst (t : Fin 2) (x : Sym2 (Fin 4)) : Bool :=
  if t = 0 then x = s(0, 1) ∨ x = s(1, 2) ∨ x = s(2, 3) else x = s(1, 2) ∨ x = s(0, 3) ∨ x = s(1, 3)

/-- The gluing maps of the figure-eight triangulation preserve the class of the edge `01` of the
first tetrahedron. -/
theorem figureEightFirst_map : ∀ (t : Fin 2) (a : Fin 4) (x : TetrahedronEdge),
    a ∉ (x : Sym2 (Fin 4)) →
      figureEightFirst (figureEightGluing.partner (t, a)).1
        ((x : Sym2 (Fin 4)).map (figureEightGluing.vertexMap (t, a))) =
      figureEightFirst t x := by
  decide

/-- The colouring of the figure-eight triangulation with colour `a` on the edge of the local edge
`01` of the first tetrahedron and colour `b` on the other edge. -/
def figureEightColoring (a b : ℕ) : figureEightGluing.Edge → ℕ :=
  Quot.lift (fun p : Fin 2 × TetrahedronEdge => if figureEightFirst p.1 p.2 then a else b) (by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨v, hv, ht, hy⟩
    simp only at hv ht hy ⊢
    rw [← ht, hy, figureEightFirst_map t v x hv])

/-! ### Edges of a triangulation -/

/-- The colour of the local edge `kl` of a tetrahedron `t` under the colouring induced on `t` is
the colour of the edge `g.edge t k l` of the triangulation. -/
theorem tetrahedronColoring_tetrahedronEdge {τ : Type} (g : TetrahedralGluing τ) (c : g.Edge → ℕ)
    (t : τ) (k l : Fin 4) (h : k ≠ l) :
    g.tetrahedronColoring c t (tetrahedronEdge k l h) = c (g.edge t k l h) :=
  rfl

/-- Every edge of the triangulation is the edge `kl` of some tetrahedron. -/
theorem exists_edge_eq {τ : Type} (g : TetrahedralGluing τ) (e : g.Edge) :
    ∃ (t : τ) (k l : Fin 4) (h : k ≠ l), e = g.edge t k l h := by
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨k, l, h, hx⟩ := exists_tetrahedronEdge_eq x.2
    exact ⟨x.1, k, l, h.ne, by rw [TetrahedralGluing.edge, ← hx]⟩

/-- The values of `foldColoring a b d` on the six local edges of the tetrahedron: `b` on `01`,
`d` on `23` and `a` on the four others, which are one edge of the triangulation. -/
theorem foldColoring_edge (a b d : ℕ) :
    foldColoring a b d (foldGluing.edge 0 0 1) = b ∧
      foldColoring a b d (foldGluing.edge 0 2 3) = d ∧
      foldColoring a b d (foldGluing.edge 0 0 2) = a ∧
      foldColoring a b d (foldGluing.edge 0 1 2) = a ∧
      foldColoring a b d (foldGluing.edge 0 0 3) = a ∧
      foldColoring a b d (foldGluing.edge 0 1 3) = a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The one-tetrahedron gluing has three edges, the classes of `02`, `01` and `23`: every
colouring of it is `foldColoring a b d` for the colours `a`, `b`, `d` of these edges. -/
theorem eq_foldColoring (c : foldGluing.Edge → ℕ) :
    c = foldColoring (c (foldGluing.edge 0 0 2)) (c (foldGluing.edge 0 0 1))
      (c (foldGluing.edge 0 2 3)) := by
  have h12 : foldGluing.edge 0 1 2 = foldGluing.edge 0 0 2 := foldGluing_edge_eq.1.symm
  have h03 : foldGluing.edge 0 0 3 = foldGluing.edge 0 0 2 := foldGluing_edge_eq.2
  have h13 : foldGluing.edge 0 1 3 = foldGluing.edge 0 0 2 :=
    (Quot.sound (⟨2, by decide, rfl, by decide⟩ :
      foldGluing.EdgeGlued (0, tetrahedronEdge 1 3) (0, tetrahedronEdge 1 2))).trans h12
  funext e
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, x⟩ := x
    obtain rfl : t = 0 := Subsingleton.elim _ _
    have hcases : ∀ x : TetrahedronEdge, x = tetrahedronEdge 0 1 ∨ x = tetrahedronEdge 2 3 ∨
        x = tetrahedronEdge 0 2 ∨ x = tetrahedronEdge 1 2 ∨ x = tetrahedronEdge 0 3 ∨
        x = tetrahedronEdge 1 3 := by
      decide
    rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact congrArg c h12
    · exact congrArg c h03
    · exact congrArg c h13

/-- In the doubled tetrahedron the edge `kl` of one tetrahedron is the edge `kl` of the other, and
edges with different ends are different: the doubled tetrahedron has six edges. -/
theorem doubleGluing_edge_eq_iff (t t' : Fin 2) (k l k' l' : Fin 4) (h : k ≠ l) (h' : k' ≠ l') :
    doubleGluing.edge t k l h = doubleGluing.edge t' k' l' h' ↔
      tetrahedronEdge k l h = tetrahedronEdge k' l' h' := by
  constructor
  · intro hh
    exact congrArg (Quot.lift (fun p : Fin 2 × TetrahedronEdge => p.2) (by
      rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, -, -, hy⟩
      exact (Subtype.ext (by simpa [doubleGluing] using hy)).symm)) hh
  · intro hh
    rw [TetrahedralGluing.edge, TetrahedralGluing.edge, hh]
    by_cases ht : t = t'
    · rw [ht]
    · have hmiss : ∀ x : TetrahedronEdge, ∃ a : Fin 4, a ∉ (x : Sym2 (Fin 4)) := by decide
      have hrev : ∀ t t' : Fin 2, t ≠ t' → t.rev = t' := by decide
      obtain ⟨a, ha⟩ := hmiss (tetrahedronEdge k' l' h')
      exact Quot.sound ⟨a, ha, hrev t t' ht, by simp [doubleGluing]⟩

/-- The colouring that `doubleColoring χ` induces on each of the two tetrahedra is `χ`: every
colouring of the edges of a tetrahedron is induced by a colouring of a triangulation. -/
theorem tetrahedronColoring_doubleColoring (χ : TetrahedronEdge → ℕ) (t : Fin 2) :
    doubleGluing.tetrahedronColoring (doubleColoring χ) t = χ :=
  rfl

/-- Under `figureEightColoring a b` the edges `01, 02, 12, 23, 13, 03` of the first tetrahedron
of the figure-eight triangulation have the colours `a, b, a, a, b, b`. -/
theorem figureEightColoring_edge_zero (a b : ℕ) :
    figureEightColoring a b (figureEightGluing.edge 0 0 1) = a ∧
      figureEightColoring a b (figureEightGluing.edge 0 0 2) = b ∧
      figureEightColoring a b (figureEightGluing.edge 0 1 2) = a ∧
      figureEightColoring a b (figureEightGluing.edge 0 2 3) = a ∧
      figureEightColoring a b (figureEightGluing.edge 0 1 3) = b ∧
      figureEightColoring a b (figureEightGluing.edge 0 0 3) = b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Under `figureEightColoring a b` the edges `01, 02, 12, 23, 13, 03` of the second tetrahedron
have the colours `b, b, a, b, a, a`. -/
theorem figureEightColoring_edge_one (a b : ℕ) :
    figureEightColoring a b (figureEightGluing.edge 1 0 1) = b ∧
      figureEightColoring a b (figureEightGluing.edge 1 0 2) = b ∧
      figureEightColoring a b (figureEightGluing.edge 1 1 2) = a ∧
      figureEightColoring a b (figureEightGluing.edge 1 2 3) = b ∧
      figureEightColoring a b (figureEightGluing.edge 1 1 3) = a ∧
      figureEightColoring a b (figureEightGluing.edge 1 0 3) = a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The figure-eight triangulation has two edges, each with six local edges: every colouring of
it is `figureEightColoring a b` for the colours `a`, `b` of the edges `01` and `02` of the first
tetrahedron. -/
theorem eq_figureEightColoring (c : figureEightGluing.Edge → ℕ) :
    c = figureEightColoring (c (figureEightGluing.edge 0 0 1))
      (c (figureEightGluing.edge 0 0 2)) := by
  have glue : ∀ (t t' : Fin 2) (x y : TetrahedronEdge), figureEightGluing.EdgeGlued (t, x) (t', y) →
      c (Quot.mk _ (t', y)) = c (Quot.mk _ (t, x)) := fun t t' x y h =>
    congrArg c (Quot.sound h).symm
  have a₁ := glue 0 1 (tetrahedronEdge 0 1) (tetrahedronEdge 1 2) ⟨2, by decide, rfl, by decide⟩
  have a₂ := glue 1 0 (tetrahedronEdge 1 2) (tetrahedronEdge 1 2) ⟨0, by decide, rfl, by decide⟩
  have a₃ := glue 0 1 (tetrahedronEdge 1 2) (tetrahedronEdge 0 3) ⟨3, by decide, rfl, by decide⟩
  have a₄ := glue 1 0 (tetrahedronEdge 0 3) (tetrahedronEdge 2 3) ⟨1, by decide, rfl, by decide⟩
  have a₅ := glue 0 1 (tetrahedronEdge 2 3) (tetrahedronEdge 1 3) ⟨0, by decide, rfl, by decide⟩
  have b₁ := glue 0 1 (tetrahedronEdge 0 2) (tetrahedronEdge 0 2) ⟨1, by decide, rfl, by decide⟩
  have b₂ := glue 1 0 (tetrahedronEdge 0 2) (tetrahedronEdge 1 3) ⟨3, by decide, rfl, by decide⟩
  have b₃ := glue 0 1 (tetrahedronEdge 1 3) (tetrahedronEdge 2 3) ⟨0, by decide, rfl, by decide⟩
  have b₄ := glue 1 0 (tetrahedronEdge 2 3) (tetrahedronEdge 0 3) ⟨1, by decide, rfl, by decide⟩
  have b₅ := glue 0 1 (tetrahedronEdge 0 3) (tetrahedronEdge 0 1) ⟨2, by decide, rfl, by decide⟩
  have hcases : ∀ x : TetrahedronEdge, x = tetrahedronEdge 0 1 ∨ x = tetrahedronEdge 0 2 ∨
      x = tetrahedronEdge 1 2 ∨ x = tetrahedronEdge 2 3 ∨ x = tetrahedronEdge 1 3 ∨
      x = tetrahedronEdge 0 3 := by
    decide
  funext e
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, x⟩ := x
    fin_cases t <;> rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact a₂.trans a₁
    · exact a₄.trans (a₃.trans (a₂.trans a₁))
    · exact b₂.trans b₁
    · exact b₄.trans (b₃.trans (b₂.trans b₁))
    · exact b₅.trans (b₄.trans (b₃.trans (b₂.trans b₁)))
    · exact b₁
    · exact a₁
    · exact b₃.trans (b₂.trans b₁)
    · exact a₅.trans (a₄.trans (a₃.trans (a₂.trans a₁)))
    · exact a₃.trans (a₂.trans a₁)

/-- With the same colour on its two edges, the colouring of the figure-eight triangulation is
constant. -/
theorem figureEightColoring_self (a : ℕ) : figureEightColoring a a = fun _ => a := by
  funext e
  induction e using Quot.ind with
  | mk x => exact ite_self a

/-! ### Admissible colourings of a triangulation -/

/-- A colouring of the doubled tetrahedron by `χ` on both tetrahedra is admissible exactly when
`χ` is an admissible colouring of the tetrahedron. -/
theorem doubleColoring_isAdmissibleColoring_iff (r : ℕ) (χ : TetrahedronEdge → ℕ) :
    doubleGluing.IsAdmissibleColoring r (doubleColoring χ) ↔
      IsAdmissibleTetrahedronColoring r χ :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- A colouring of the one-tetrahedron gluing, with colour `a` on the edge `02 = 12 = 03 = 13`,
`b` on `01` and `d` on `23`, is admissible at level `r` exactly when the triples `(b, a, a)` of
the faces opposite `3` and `2`, and `(a, d, a)` of the faces opposite `0` and `1`, are
admissible. -/
theorem foldColoring_isAdmissibleColoring_iff (r a b d : ℕ) :
    foldGluing.IsAdmissibleColoring r (foldColoring a b d) ↔
      IsAdmissibleColorTriple r b a a ∧ IsAdmissibleColorTriple r a d a := by
  constructor
  · intro h
    exact ⟨h 0 3, h 0 0⟩
  · rintro ⟨h₁, h₂⟩ t v
    fin_cases v
    · exact h₂
    · exact h₂
    · exact h₁
    · exact h₁

/-- At the level `r = 3`, where the colours are `0` and `1`, the colouring of the one-tetrahedron
gluing with the odd colour `1` on the edge `02 = 12 = 03 = 13` and `0` on the edges `01` and
`23` is admissible: its four faces carry the triples `(0, 1, 1)` and `(1, 0, 1)`. -/
theorem foldColoring_isAdmissibleColoring_three :
    foldGluing.IsAdmissibleColoring 3 (foldColoring 1 0 0) := by
  rw [foldColoring_isAdmissibleColoring_iff]
  unfold IsAdmissibleColorTriple levelColors
  decide

/-- The colouring of the one-tetrahedron gluing with colours `1` on `02 = 12 = 03 = 13`, `2` on
`01` and `0` on `23` is admissible at level `4` and not at level `3`: the faces opposite `3` and
`2` carry the triple `(2, 1, 1)`, of sum `4 > 2 (3 - 2)`. -/
theorem foldColoring_isAdmissibleColoring_four :
    foldGluing.IsAdmissibleColoring 4 (foldColoring 1 2 0) ∧
      ¬foldGluing.IsAdmissibleColoring 3 (foldColoring 1 2 0) := by
  rw [foldColoring_isAdmissibleColoring_iff, foldColoring_isAdmissibleColoring_iff]
  unfold IsAdmissibleColorTriple levelColors
  decide

/-- Two colourings of the one-tetrahedron gluing that are admissible at no level: with colours
`1, 1, 0` the faces opposite `3` and `2` carry the triple `(1, 1, 1)`, of odd sum; with colours
`0, 2, 0` they carry `(2, 0, 0)`, which fails the triangle inequality. -/
theorem not_foldColoring_isAdmissibleColoring (r : ℕ) :
    ¬foldGluing.IsAdmissibleColoring r (foldColoring 1 1 0) ∧
      ¬foldGluing.IsAdmissibleColoring r (foldColoring 0 2 0) := by
  rw [foldColoring_isAdmissibleColoring_iff, foldColoring_isAdmissibleColoring_iff]
  constructor
  · rintro ⟨⟨-, -, -, -, -, -, he, -⟩, -⟩
    exact absurd he (by decide)
  · rintro ⟨⟨-, -, -, -, h, -, -, -⟩, -⟩
    exact absurd h (by decide)

/-- The zero colouring of any triangulation is admissible at every level `r ≥ 2`. -/
theorem zero_isAdmissibleColoring {τ : Type} (g : TetrahedralGluing τ) {r : ℕ} (hr : 2 ≤ r) :
    g.IsAdmissibleColoring r (fun _ => 0) := by
  intro t a
  have h0 : (0 : ℕ) ∈ levelColors r := Finset.mem_range.mpr (by omega)
  exact ⟨h0, h0, h0, le_rfl, le_rfl, le_rfl, ⟨0, rfl⟩, Nat.zero_le _⟩

/-- The constant colouring `2` of any triangulation is admissible at level `5`; on the
one-tetrahedron gluing it is not admissible at level `4`. -/
theorem two_isAdmissibleColoring {τ : Type} (g : TetrahedralGluing τ) :
    g.IsAdmissibleColoring 5 (fun _ => 2) ∧ ¬foldGluing.IsAdmissibleColoring 4 (fun _ => 2) :=
  ⟨fun _ => two_isAdmissible_level.1, fun h => two_isAdmissible_level.2 (h 0)⟩

/-- A colouring admissible at level `r` is admissible at every higher level. -/
theorem isAdmissibleColoring_mono {τ : Type} (g : TetrahedralGluing τ) {r r' : ℕ} (h : r ≤ r')
    (c : g.Edge → ℕ) (hc : g.IsAdmissibleColoring r c) : g.IsAdmissibleColoring r' c := by
  intro t a
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hc t a
  simp only [levelColors, Finset.mem_range] at h₁ h₂ h₃
  refine ⟨?_, ?_, ?_, h₄, h₅, h₆, h₇, by omega⟩ <;> exact Finset.mem_range.mpr (by omega)

/-- An admissible colouring at level `r` takes its values in `I_r = {0, …, r - 2}`. -/
theorem isAdmissibleColoring_add_two_le {τ : Type} (g : TetrahedralGluing τ) {r : ℕ}
    (c : g.Edge → ℕ) (hc : g.IsAdmissibleColoring r c) (e : g.Edge) : c e + 2 ≤ r := by
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, x⟩ := x
    have hcover : ∀ e : TetrahedronEdge, ∃ a : Fin 4,
        e = faceEdge a 0 1 ∨ e = faceEdge a 1 2 ∨ e = faceEdge a 0 2 := by
      decide
    have hlt : ∀ n : ℕ, n ∈ levelColors r → n + 2 ≤ r := fun n hn => by
      have := Finset.mem_range.mp hn
      omega
    obtain ⟨a, he | he | he⟩ := hcover x
    · exact hlt _ (he ▸ (hc t a).1)
    · exact hlt _ (he ▸ (hc t a).2.1)
    · exact hlt _ (he ▸ (hc t a).2.2.1)

/-- A colouring of a triangulation is admissible at level `r` exactly when, in every tetrahedron,
the colours of the three edges of each of the four faces `012`, `023`, `013`, `123` form an
admissible triple. -/
theorem isAdmissibleColoring_iff_edge {τ : Type} (g : TetrahedralGluing τ) (r : ℕ)
    (c : g.Edge → ℕ) :
    g.IsAdmissibleColoring r c ↔ ∀ t : τ,
      IsAdmissibleColorTriple r (c (g.edge t 0 1)) (c (g.edge t 1 2)) (c (g.edge t 0 2)) ∧
        IsAdmissibleColorTriple r (c (g.edge t 0 2)) (c (g.edge t 2 3)) (c (g.edge t 0 3)) ∧
        IsAdmissibleColorTriple r (c (g.edge t 0 1)) (c (g.edge t 1 3)) (c (g.edge t 0 3)) ∧
        IsAdmissibleColorTriple r (c (g.edge t 1 2)) (c (g.edge t 2 3)) (c (g.edge t 1 3)) := by
  constructor
  · intro h t
    exact ⟨h t 3, h t 1, h t 2, h t 0⟩
  · intro h t a
    obtain ⟨h₃, h₁, h₂, h₀⟩ := h t
    fin_cases a
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃

/-- The colouring of the figure-eight triangulation with colours `a` and `b` on its two edges is
admissible at level `r` exactly when the triples `(a, a, b)` and `(b, b, a)` are admissible: each
tetrahedron has two faces with colours `a, a, b` and two with colours `a, b, b`. -/
theorem figureEightColoring_isAdmissibleColoring_iff (r a b : ℕ) :
    figureEightGluing.IsAdmissibleColoring r (figureEightColoring a b) ↔
      IsAdmissibleColorTriple r a a b ∧ IsAdmissibleColorTriple r b b a := by
  have swap₂₃ : ∀ i j k : ℕ, IsAdmissibleColorTriple r i j k → IsAdmissibleColorTriple r i k j := by
    rintro i j k ⟨hi, hj, hk, h₁, h₂, h₃, he, hs⟩
    exact ⟨hi, hk, hj, by omega, by omega, by omega, by rwa [show i + k + j = i + j + k by omega],
      by omega⟩
  have swap₁₂ : ∀ i j k : ℕ, IsAdmissibleColorTriple r i j k → IsAdmissibleColorTriple r j i k := by
    rintro i j k ⟨hi, hj, hk, h₁, h₂, h₃, he, hs⟩
    exact ⟨hj, hi, hk, by omega, by omega, by omega, by rwa [show j + i + k = i + j + k by omega],
      by omega⟩
  constructor
  · intro h
    exact ⟨h 0 3, h 1 1⟩
  · rintro ⟨h₁, h₂⟩ t v
    fin_cases t <;> fin_cases v
    · exact h₁
    · exact swap₂₃ _ _ _ h₂
    · exact swap₁₂ _ _ _ (swap₂₃ _ _ _ h₂)
    · exact h₁
    · exact swap₂₃ _ _ _ h₁
    · exact h₂
    · exact swap₁₂ _ _ _ (swap₂₃ _ _ _ h₁)
    · exact swap₂₃ _ _ _ h₂

/-- On the figure-eight triangulation the colouring `2, 2` is admissible at level `5`, the
colouring `2, 4` is admissible at level `7` and not at level `6`, and the colourings `1, 1` and
`2, 0` are admissible at no level; the two colours of an admissible colouring are even. -/
theorem figureEightColoring_isAdmissibleColoring :
    figureEightGluing.IsAdmissibleColoring 5 (figureEightColoring 2 2) ∧
      figureEightGluing.IsAdmissibleColoring 7 (figureEightColoring 2 4) ∧
      ¬figureEightGluing.IsAdmissibleColoring 6 (figureEightColoring 2 4) ∧
      (∀ r, ¬figureEightGluing.IsAdmissibleColoring r (figureEightColoring 1 1)) ∧
      (∀ r, ¬figureEightGluing.IsAdmissibleColoring r (figureEightColoring 2 0)) ∧
      ∀ r a b, figureEightGluing.IsAdmissibleColoring r (figureEightColoring a b) →
        Even a ∧ Even b := by
  simp only [figureEightColoring_isAdmissibleColoring_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsAdmissibleColorTriple levelColors
    decide
  · unfold IsAdmissibleColorTriple levelColors
    decide
  · unfold IsAdmissibleColorTriple levelColors
    decide
  · rintro r ⟨⟨-, -, -, -, -, -, he, -⟩, -⟩
    exact absurd he (by decide)
  · rintro r ⟨-, ⟨-, -, -, h, -, -, -, -⟩⟩
    exact absurd h (by decide)
  · rintro r a b ⟨⟨-, -, -, -, -, -, ⟨s, hs⟩, -⟩, ⟨-, -, -, -, -, -, ⟨s', hs'⟩, -⟩⟩
    exact ⟨⟨s' - b, by omega⟩, ⟨s - a, by omega⟩⟩

/-! ### The weights of a face: the two sides of a glued face, and the order of its edges -/

/-- A function of three colours that is unchanged when its first two arguments are exchanged, and
when its last two are, takes the same value on every arrangement of three colours. -/
theorem apply_comp_injective {F : ℕ → ℕ → ℕ → ℂ} (h₁₂ : ∀ i j k, F i j k = F j i k)
    (h₂₃ : ∀ i j k, F i j k = F i k j) (x : Fin 3 → ℕ) {ρ : Fin 3 → Fin 3}
    (hρ : Function.Injective ρ) : F (x (ρ 0)) (x (ρ 1)) (x (ρ 2)) = F (x 0) (x 1) (x 2) := by
  have h01 : ρ 0 ≠ ρ 1 := hρ.ne (by decide)
  have h12 : ρ 1 ≠ ρ 2 := hρ.ne (by decide)
  have h02 : ρ 0 ≠ ρ 2 := hρ.ne (by decide)
  generalize ρ 0 = i at h01 h02 ⊢
  generalize ρ 1 = j at h01 h12 ⊢
  generalize ρ 2 = k at h12 h02 ⊢
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h12
    | exact absurd rfl h02
    | rfl
    | exact h₁₂ _ _ _
    | exact h₂₃ _ _ _
    | exact (h₂₃ _ _ _).trans (h₁₂ _ _ _)
    | exact (h₁₂ _ _ _).trans (h₂₃ _ _ _)
    | exact (h₁₂ _ _ _).trans ((h₂₃ _ _ _).trans (h₁₂ _ _ _))

/-- For such a function `F`, a colouring `χ` of the edges of a tetrahedron and any list `u` of
the three edges of the face opposite the vertex `a`, the value of `F` at the colours of `u` is
its value at the colours of `faceEdge a 0 1`, `faceEdge a 1 2`, `faceEdge a 0 2`. -/
theorem apply_faceEdge_eq_of_injective {F : ℕ → ℕ → ℕ → ℂ} (h₁₂ : ∀ i j k, F i j k = F j i k)
    (h₂₃ : ∀ i j k, F i j k = F i k j) (χ : TetrahedronEdge → ℕ) (a : Fin 4)
    (u : Fin 3 → TetrahedronEdge) (hu : Function.Injective u)
    (ha : ∀ i, a ∉ (u i : Sym2 (Fin 4))) :
    F (χ (faceEdge a 0 1)) (χ (faceEdge a 1 2)) (χ (faceEdge a 0 2)) =
      F (χ (u 0)) (χ (u 1)) (χ (u 2)) := by
  have hex : ∀ i, ∃ k : Fin 3, u i = ![faceEdge a 0 1, faceEdge a 1 2, faceEdge a 0 2] k := by
    intro i
    rcases (not_mem_iff_eq_faceEdge a (u i)).mp (ha i) with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  choose ρ hρ using hex
  have hρi : Function.Injective ρ := fun i j hij => hu (by rw [hρ i, hρ j, hij])
  rw [hρ 0, hρ 1, hρ 2]
  exact (apply_comp_injective h₁₂ h₂₃
    (fun k => χ (![faceEdge a 0 1, faceEdge a 1 2, faceEdge a 0 2] k)) hρi).symm

/-- For such a function `F` and a colouring `c` of a triangulation, the value of `F` at the
colours of the three edges of a face of a tetrahedron is its value at the colours of the three
edges of the face glued to it. -/
theorem apply_faceEdge_partner {τ : Type} (g : TetrahedralGluing τ) {F : ℕ → ℕ → ℕ → ℂ}
    (h₁₂ : ∀ i j k, F i j k = F j i k) (h₂₃ : ∀ i j k, F i j k = F i k j) (c : g.Edge → ℕ)
    (t : τ) (a : Fin 4) :
    F (g.tetrahedronColoring c (g.partner (t, a)).1 (faceEdge (g.partner (t, a)).2 0 1))
        (g.tetrahedronColoring c (g.partner (t, a)).1 (faceEdge (g.partner (t, a)).2 1 2))
        (g.tetrahedronColoring c (g.partner (t, a)).1 (faceEdge (g.partner (t, a)).2 0 2)) =
      F (g.tetrahedronColoring c t (faceEdge a 0 1)) (g.tetrahedronColoring c t (faceEdge a 1 2))
        (g.tetrahedronColoring c t (faceEdge a 0 2)) := by
  have hinj : ∀ a : Fin 4, Function.Injective
      (![faceEdge a 0 1, faceEdge a 1 2, faceEdge a 0 2] : Fin 3 → TetrahedronEdge) := by
    decide
  have hmem : ∀ (a : Fin 4) (k : Fin 3),
      a ∉ ((![faceEdge a 0 1, faceEdge a 1 2, faceEdge a 0 2] : Fin 3 → TetrahedronEdge) k :
        Sym2 (Fin 4)) := by
    decide
  set σ := g.vertexMap (t, a) with hσ
  have hσa : σ a = (g.partner (t, a)).2 := g.vertexMap_self (t, a)
  let f : Fin 3 → TetrahedronEdge := ![faceEdge a 0 1, faceEdge a 1 2, faceEdge a 0 2]
  have hf : Function.Injective f := hinj a
  have haf : ∀ k, a ∉ (f k : Sym2 (Fin 4)) := hmem a
  let u : Fin 3 → TetrahedronEdge := fun k =>
    ⟨(f k : Sym2 (Fin 4)).map σ, by
      rw [Sym2.isDiag_map σ.injective]
      exact (f k).2⟩
  have hu : Function.Injective u := fun i j hij =>
    hf (Subtype.ext (Sym2.map.injective σ.injective (congrArg Subtype.val hij)))
  have ha : ∀ k, (g.partner (t, a)).2 ∉ (u k : Sym2 (Fin 4)) := by
    intro k hk
    obtain ⟨b, hb, hσb⟩ := Sym2.mem_map.mp hk
    rw [← hσa] at hσb
    exact haf k (σ.injective hσb ▸ hb)
  have hglue : ∀ k, g.tetrahedronColoring c (g.partner (t, a)).1 (u k) =
      g.tetrahedronColoring c t (f k) := fun k =>
    congrArg c (Quot.sound ⟨a, haf k, rfl, rfl⟩ : Quot.mk g.EdgeGlued (t, f k) =
      Quot.mk g.EdgeGlued ((g.partner (t, a)).1, u k)).symm
  rw [apply_faceEdge_eq_of_injective h₁₂ h₂₃ _ _ u hu ha, hglue 0, hglue 1, hglue 2]
  rfl

/-- The trihedral coefficient does not depend on the order of its first two colours. -/
theorem trihedralCoefficient_swap₁₂ (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q j i k := by
  unfold trihedralCoefficient
  rw [show j + i + k = i + j + k by omega, show j + i - k = i + j - k by omega,
    show i + k - j = k + i - j by omega, show k + j - i = j + k - i by omega]
  ring

/-- The trihedral coefficient does not depend on the order of its last two colours. -/
theorem trihedralCoefficient_swap₂₃ (q : ℂˣ) (i j k : ℕ) :
    trihedralCoefficient q i j k = trihedralCoefficient q i k j := by
  unfold trihedralCoefficient
  rw [show i + k + j = i + j + k by omega, show i + k - j = k + i - j by omega,
    show k + j - i = j + k - i by omega, show j + i - k = i + j - k by omega]
  ring

/-- The theta symbol does not depend on the order of its first two colours. -/
theorem thetaSymbol_swap₁₂ (q : ℂˣ) (i j k : ℕ) : thetaSymbol q i j k = thetaSymbol q j i k := by
  unfold thetaSymbol
  rw [show j + i + k = i + j + k by omega, show j + i - k = i + j - k by omega,
    show i + k - j = k + i - j by omega, show k + j - i = j + k - i by omega]
  ring

/-- The theta symbol does not depend on the order of its last two colours. -/
theorem thetaSymbol_swap₂₃ (q : ℂˣ) (i j k : ℕ) : thetaSymbol q i j k = thetaSymbol q i k j := by
  unfold thetaSymbol
  rw [show i + k + j = i + j + k by omega, show i + k - j = k + i - j by omega,
    show k + j - i = j + k - i by omega, show j + i - k = i + j - k by omega]
  ring

/-- The two sides of a glued face have the same trihedral weight: the weight of the face `a` of
the tetrahedron `t` is the weight of the face `g.partner (t, a)` glued to it, so the weight is
attached to the face of the triangulation. -/
theorem faceWeight_partner {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (c : g.Edge → ℕ) (t : τ)
    (a : Fin 4) :
    g.faceWeight q c (g.partner (t, a)).1 (g.partner (t, a)).2 = g.faceWeight q c t a :=
  apply_faceEdge_partner g (trihedralCoefficient_swap₁₂ q) (trihedralCoefficient_swap₂₃ q) c t a

/-- The two sides of a glued face have the same theta weight. -/
theorem thetaFaceWeight_partner {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (c : g.Edge → ℕ)
    (t : τ) (a : Fin 4) :
    g.thetaFaceWeight q c (g.partner (t, a)).1 (g.partner (t, a)).2 = g.thetaFaceWeight q c t a :=
  apply_faceEdge_partner g (thetaSymbol_swap₁₂ q) (thetaSymbol_swap₂₃ q) c t a

/-- The trihedral weight of a face does not depend on the order in which its three edges are
read: for any list `u` of the three edges of the tetrahedron `t` that do not contain the vertex
`a`, it is the trihedral coefficient of the colours of `u 0`, `u 1`, `u 2`. -/
theorem faceWeight_eq_of_injective {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) (c : g.Edge → ℕ)
    (t : τ) (a : Fin 4) (u : Fin 3 → TetrahedronEdge) (hu : Function.Injective u)
    (ha : ∀ i, a ∉ (u i : Sym2 (Fin 4))) :
    g.faceWeight q c t a = trihedralCoefficient q (g.tetrahedronColoring c t (u 0))
      (g.tetrahedronColoring c t (u 1)) (g.tetrahedronColoring c t (u 2)) :=
  apply_faceEdge_eq_of_injective (trihedralCoefficient_swap₁₂ q) (trihedralCoefficient_swap₂₃ q)
    (g.tetrahedronColoring c t) a u hu ha

/-- The theta weight of a face does not depend on the order in which its three edges are
read. -/
theorem thetaFaceWeight_eq_of_injective {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ)
    (c : g.Edge → ℕ) (t : τ) (a : Fin 4) (u : Fin 3 → TetrahedronEdge)
    (hu : Function.Injective u) (ha : ∀ i, a ∉ (u i : Sym2 (Fin 4))) :
    g.thetaFaceWeight q c t a = thetaSymbol q (g.tetrahedronColoring c t (u 0))
      (g.tetrahedronColoring c t (u 1)) (g.tetrahedronColoring c t (u 2)) :=
  apply_faceEdge_eq_of_injective (thetaSymbol_swap₁₂ q) (thetaSymbol_swap₂₃ q)
    (g.tetrahedronColoring c t) a u hu ha

/-- On the one-tetrahedron gluing coloured `1` on the edge `02 = 12 = 03 = 13` and `0` on `01`
and `23`, every face carries the colours `0, 1, 1` in some order, and has trihedral weight
`-[2] = -(q + q⁻¹)`. -/
theorem foldGluing_faceWeight (q : ℂˣ) (a : Fin 4) :
    foldGluing.faceWeight q (foldColoring 1 0 0) 0 a = -((q : ℂ) + (q : ℂ)⁻¹) := by
  have h₀₁₁ : trihedralCoefficient q 0 1 1 = -((q : ℂ) + (q : ℂ)⁻¹) := by
    norm_num [trihedralCoefficient, quantumFactorial_zero', quantumFactorial_one',
      quantumFactorial_two']
  have h₁₀₁ : trihedralCoefficient q 1 0 1 = -((q : ℂ) + (q : ℂ)⁻¹) := by
    norm_num [trihedralCoefficient, quantumFactorial_zero', quantumFactorial_one',
      quantumFactorial_two']
  fin_cases a
  · exact h₁₀₁
  · exact h₁₀₁
  · exact h₀₁₁
  · exact h₀₁₁

/-- On the same colouring every face has theta weight `-1/[2] = -1/(q + q⁻¹)`. -/
theorem foldGluing_thetaFaceWeight (q : ℂˣ) (a : Fin 4) :
    foldGluing.thetaFaceWeight q (foldColoring 1 0 0) 0 a = -1 / ((q : ℂ) + (q : ℂ)⁻¹) := by
  have h₀₁₁ : thetaSymbol q 0 1 1 = -1 / ((q : ℂ) + (q : ℂ)⁻¹) := by
    norm_num [thetaSymbol, quantumFactorial_zero', quantumFactorial_one', quantumFactorial_two']
  have h₁₀₁ : thetaSymbol q 1 0 1 = -1 / ((q : ℂ) + (q : ℂ)⁻¹) := by
    norm_num [thetaSymbol, quantumFactorial_zero', quantumFactorial_one', quantumFactorial_two']
  fin_cases a
  · exact h₁₀₁
  · exact h₁₀₁
  · exact h₀₁₁
  · exact h₀₁₁

/-- On the one-tetrahedron gluing coloured `1` on `02 = 12 = 03 = 13`, `2` on `01` and `0` on
`23`, at `q = 1`, the glued faces opposite `3` and `2`, of colours `2, 1, 1`, have trihedral
weight `[3]!/[2]! = 3`, and the glued faces opposite `0` and `1`, of colours `1, 0, 1`, have
trihedral weight `-[2] = -2`. -/
theorem foldGluing_faceWeight_one :
    foldGluing.faceWeight 1 (foldColoring 1 2 0) 0 3 = 3 ∧
      foldGluing.faceWeight 1 (foldColoring 1 2 0) 0 2 = 3 ∧
      foldGluing.faceWeight 1 (foldColoring 1 2 0) 0 0 = -2 ∧
      foldGluing.faceWeight 1 (foldColoring 1 2 0) 0 1 = -2 := by
  have h₂₁₁ : trihedralCoefficient 1 2 1 1 = 3 := by
    norm_num [trihedralCoefficient, quantumFactorial_one_units, Nat.factorial]
  have h₁₀₁ : trihedralCoefficient 1 1 0 1 = -2 := by
    norm_num [trihedralCoefficient, quantumFactorial_one_units, Nat.factorial]
  exact ⟨h₂₁₁, h₂₁₁, h₁₀₁, h₁₀₁⟩

/-- On the same colouring, at `q = 1`, the glued faces opposite `3` and `2`, of colours
`2, 1, 1`, have theta weight `1/[3]! = 1/6`, and the glued faces opposite `0` and `1`, of colours
`1, 0, 1`, have theta weight `-1/[2] = -1/2`. -/
theorem foldGluing_thetaFaceWeight_one :
    foldGluing.thetaFaceWeight 1 (foldColoring 1 2 0) 0 3 = 1 / 6 ∧
      foldGluing.thetaFaceWeight 1 (foldColoring 1 2 0) 0 2 = 1 / 6 ∧
      foldGluing.thetaFaceWeight 1 (foldColoring 1 2 0) 0 0 = -1 / 2 ∧
      foldGluing.thetaFaceWeight 1 (foldColoring 1 2 0) 0 1 = -1 / 2 := by
  have k₂₁₁ : thetaSymbol 1 2 1 1 = 1 / 6 := by
    norm_num [thetaSymbol, quantumFactorial_one_units, Nat.factorial]
  have k₁₀₁ : thetaSymbol 1 1 0 1 = -1 / 2 := by
    norm_num [thetaSymbol, quantumFactorial_one_units, Nat.factorial]
  exact ⟨k₂₁₁, k₂₁₁, k₁₀₁, k₁₀₁⟩

/-- At `q = 1` a face with three edges of colour `2` has trihedral weight `-[4]!/[2]!³ = -3` and
theta weight `-1/[4]! = -1/24`. -/
theorem faceWeight_two_one {τ : Type} (g : TetrahedralGluing τ) (t : τ) (a : Fin 4) :
    g.faceWeight 1 (fun _ => 2) t a = -3 ∧ g.thetaFaceWeight 1 (fun _ => 2) t a = -1 / 24 := by
  constructor
  · simp only [TetrahedralGluing.faceWeight, TetrahedralGluing.tetrahedronColoring,
      trihedralCoefficient]
    norm_num [quantumFactorial_one_units, Nat.factorial]
  · simp only [TetrahedralGluing.thetaFaceWeight, TetrahedralGluing.tetrahedronColoring,
      thetaSymbol]
    norm_num [quantumFactorial_one_units, Nat.factorial]

/-! ### The weights of a tetrahedron do not depend on the labelling of its vertices -/

/-- The maximum of four numbers does not depend on their order. -/
theorem max_four_comp_perm (T : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) :
    max (max (T (π 0)) (T (π 1))) (max (T (π 2)) (T (π 3))) =
      max (max (T 0) (T 1)) (max (T 2) (T 3)) := by
  have key : ∀ (T : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)),
      max (max (T (π 0)) (T (π 1))) (max (T (π 2)) (T (π 3))) ≤
        max (max (T 0) (T 1)) (max (T 2) (T 3)) := by
    intro T π
    have h : ∀ a, T a ≤ max (max (T 0) (T 1)) (max (T 2) (T 3)) := by
      intro a
      fin_cases a <;> simp
    exact max_le (max_le (h _) (h _)) (max_le (h _) (h _))
  refine le_antisymm (key T π) ?_
  simpa using key (fun a => T (π a)) π⁻¹

/-- The minimum of three numbers does not depend on their order. -/
theorem min_three_comp_perm (Q : Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)) :
    min (Q (ρ 0)) (min (Q (ρ 1)) (Q (ρ 2))) = min (Q 0) (min (Q 1) (Q 2)) := by
  have key : ∀ (Q : Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)),
      min (Q 0) (min (Q 1) (Q 2)) ≤ min (Q (ρ 0)) (min (Q (ρ 1)) (Q (ρ 2))) := by
    intro Q ρ
    have h : ∀ b, min (Q 0) (min (Q 1) (Q 2)) ≤ Q b := by
      intro b
      fin_cases b <;> simp
    exact le_min (h _) (le_min (h _) (h _))
  refine le_antisymm ?_ (key Q ρ)
  simpa using key (fun b => Q (ρ b)) ρ⁻¹

/-- The `6j`-symbol depends on its six colours only through the four face sums and the three
quadrilateral sums, each up to order. -/
theorem sixJSymbol_eq_of_sums (q : ℂˣ) (i j k l m n i' j' k' l' m' n' : ℕ)
    (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (hT : ∀ a, racahFaceSum i' j' k' l' m' n' a = racahFaceSum i j k l m n (π a))
    (hQ : ∀ b, racahQuadSum i' j' k' l' m' n' b = racahQuadSum i j k l m n (ρ b)) :
    sixJSymbol q i' j' k' l' m' n' = sixJSymbol q i j k l m n := by
  unfold sixJSymbol racahSum
  dsimp only
  rw [hT 0, hT 1, hT 2, hT 3, hQ 0, hQ 1, hQ 2, max_four_comp_perm, min_three_comp_perm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Fintype.prod_equiv π (fun a => balancedFactorial q (z - racahFaceSum i' j' k' l' m' n' a))
      (fun a => balancedFactorial q (z - racahFaceSum i j k l m n a)) (fun a => by rw [hT]),
    Fintype.prod_equiv ρ (fun b => balancedFactorial q (racahQuadSum i' j' k' l' m' n' b - z))
      (fun b => balancedFactorial q (racahQuadSum i j k l m n b - z)) (fun b => by rw [hQ])]

/-- The tetrahedral coefficient depends on its six colours only through the face sums and the
quadrilateral sums, each up to order, and the product of the six factorials. -/
theorem tetrahedralCoefficient_eq_of_sums (q : ℂˣ) (i j k l m n i' j' k' l' m' n' : ℕ)
    (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (hT : ∀ a, racahFaceSum i' j' k' l' m' n' a = racahFaceSum i j k l m n (π a))
    (hQ : ∀ b, racahQuadSum i' j' k' l' m' n' b = racahQuadSum i j k l m n (ρ b))
    (hP : balancedFactorial q i' * balancedFactorial q j' * balancedFactorial q k' *
        balancedFactorial q l' * balancedFactorial q m' * balancedFactorial q n' =
      balancedFactorial q i * balancedFactorial q j * balancedFactorial q k *
        balancedFactorial q l * balancedFactorial q m * balancedFactorial q n) :
    tetrahedralCoefficient q i' j' k' l' m' n' = tetrahedralCoefficient q i j k l m n := by
  have hA : (∏ a, ∏ b, balancedFactorial q (racahQuadSum i' j' k' l' m' n' b -
      racahFaceSum i' j' k' l' m' n' a)) =
        ∏ a, ∏ b,
          balancedFactorial q (racahQuadSum i j k l m n b - racahFaceSum i j k l m n a) := by
    refine Fintype.prod_equiv π _ _ (fun a => ?_)
    refine Fintype.prod_equiv ρ _ _ (fun b => ?_)
    rw [hT, hQ]
  unfold tetrahedralCoefficient
  rw [hA, hP, sixJSymbol_eq_of_sums q i j k l m n i' j' k' l' m' n' π ρ hT hQ]

/-- Exchanging the vertices `0` and `1` of the tetrahedron permutes the face sums by `(2 3)` and
the quadrilateral sums by `(0 1)`. -/
theorem racahSums_swap_zero_one (i j k l m n : ℕ) :
    (∀ a, racahFaceSum i k j l n m a = racahFaceSum i j k l m n (Equiv.swap 2 3 a)) ∧
      ∀ b, racahQuadSum i k j l n m b = racahQuadSum i j k l m n (Equiv.swap 0 1 b) := by
  constructor
  · intro a
    fin_cases a <;> simp [racahFaceSum, Equiv.swap_apply_of_ne_of_ne] <;> omega
  · intro b
    fin_cases b
    all_goals simp [racahQuadSum, Equiv.swap_apply_of_ne_of_ne]
    all_goals omega

/-- Exchanging the vertices `1` and `2` of the tetrahedron permutes the face sums by `(1 2)` and
the quadrilateral sums by `(1 2)`. -/
theorem racahSums_swap_one_two (i j k l m n : ℕ) :
    (∀ a, racahFaceSum j i k m l n a = racahFaceSum i j k l m n (Equiv.swap 1 2 a)) ∧
      ∀ b, racahQuadSum j i k m l n b = racahQuadSum i j k l m n (Equiv.swap 1 2 b) := by
  constructor
  · intro a
    fin_cases a <;> simp [racahFaceSum, Equiv.swap_apply_of_ne_of_ne] <;> omega
  · intro b
    fin_cases b
    all_goals simp [racahQuadSum, Equiv.swap_apply_of_ne_of_ne]
    all_goals omega

/-- Exchanging the vertices `2` and `3` of the tetrahedron permutes the face sums by `(0 1)` and
the quadrilateral sums by `(0 1)`. -/
theorem racahSums_swap_two_three (i j k l m n : ℕ) :
    (∀ a, racahFaceSum i n m l k j a = racahFaceSum i j k l m n (Equiv.swap 0 1 a)) ∧
      ∀ b, racahQuadSum i n m l k j b = racahQuadSum i j k l m n (Equiv.swap 0 1 b) := by
  constructor
  · intro a
    fin_cases a <;> simp [racahFaceSum, Equiv.swap_apply_of_ne_of_ne] <;> omega
  · intro b
    fin_cases b <;> simp [racahQuadSum, Equiv.swap_apply_of_ne_of_ne] <;> omega

/-- The edge `e` of the tetrahedron moved by a permutation `σ` of the vertices. -/
def mapEdge (σ : Equiv.Perm (Fin 4)) (e : TetrahedronEdge) : TetrahedronEdge :=
  ⟨(e : Sym2 (Fin 4)).map σ, by
    rw [Sym2.isDiag_map σ.injective]
    exact e.2⟩

/-- A function `W` of the six colours `(c₀₁, c₀₂, c₁₂, c₂₃, c₁₃, c₀₃)` of the edges of a
tetrahedron that is unchanged when the vertices `0, 1`, or `1, 2`, or `2, 3` are exchanged is
unchanged by every permutation `σ` of the four vertices. -/
theorem apply_perm_vertices {α : Type} {W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α}
    (h₀₁ : ∀ i j k l m n, W i k j l n m = W i j k l m n)
    (h₁₂ : ∀ i j k l m n, W j i k m l n = W i j k l m n)
    (h₂₃ : ∀ i j k l m n, W i n m l k j = W i j k l m n)
    (σ : Equiv.Perm (Fin 4)) (x : TetrahedronEdge → ℕ) :
    W (x (tetrahedronEdge (σ 0) (σ 1) (σ.injective.ne (by decide))))
        (x (tetrahedronEdge (σ 0) (σ 2) (σ.injective.ne (by decide))))
        (x (tetrahedronEdge (σ 1) (σ 2) (σ.injective.ne (by decide))))
        (x (tetrahedronEdge (σ 2) (σ 3) (σ.injective.ne (by decide))))
        (x (tetrahedronEdge (σ 1) (σ 3) (σ.injective.ne (by decide))))
        (x (tetrahedronEdge (σ 0) (σ 3) (σ.injective.ne (by decide)))) =
      W (x (tetrahedronEdge 0 1)) (x (tetrahedronEdge 0 2)) (x (tetrahedronEdge 1 2))
        (x (tetrahedronEdge 2 3)) (x (tetrahedronEdge 1 3)) (x (tetrahedronEdge 0 3)) := by
  have hmap : ∀ (σ : Equiv.Perm (Fin 4)) (k l : Fin 4) (h : k ≠ l),
      tetrahedronEdge (σ k) (σ l) (σ.injective.ne h) = mapEdge σ (tetrahedronEdge k l h) :=
    fun σ k l h => Subtype.ext (Sym2.map_mk σ k l).symm
  have key : ∀ x : TetrahedronEdge → ℕ,
      W (x (mapEdge σ (tetrahedronEdge 0 1))) (x (mapEdge σ (tetrahedronEdge 0 2)))
          (x (mapEdge σ (tetrahedronEdge 1 2))) (x (mapEdge σ (tetrahedronEdge 2 3)))
          (x (mapEdge σ (tetrahedronEdge 1 3))) (x (mapEdge σ (tetrahedronEdge 0 3))) =
        W (x (tetrahedronEdge 0 1)) (x (tetrahedronEdge 0 2)) (x (tetrahedronEdge 1 2))
          (x (tetrahedronEdge 2 3)) (x (tetrahedronEdge 1 3)) (x (tetrahedronEdge 0 3)) := by
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin 3 => Equiv.swap (Fin.castSucc i) (Fin.succ i)) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction with
    | mem ρ hρ =>
      obtain ⟨i, rfl⟩ := hρ
      intro x
      fin_cases i
      · exact (congr (congr (congr (congr (congr (congrArg W (congrArg x (by decide)))
          (congrArg x (by decide))) (congrArg x (by decide))) (congrArg x (by decide)))
          (congrArg x (by decide))) (congrArg x (by decide))).trans (h₀₁ _ _ _ _ _ _)
      · exact (congr (congr (congr (congr (congr (congrArg W (congrArg x (by decide)))
          (congrArg x (by decide))) (congrArg x (by decide))) (congrArg x (by decide)))
          (congrArg x (by decide))) (congrArg x (by decide))).trans (h₁₂ _ _ _ _ _ _)
      · exact (congr (congr (congr (congr (congr (congrArg W (congrArg x (by decide)))
          (congrArg x (by decide))) (congrArg x (by decide))) (congrArg x (by decide)))
          (congrArg x (by decide))) (congrArg x (by decide))).trans (h₂₃ _ _ _ _ _ _)
    | one =>
      intro x
      have h1 : ∀ e : TetrahedronEdge, mapEdge 1 e = e := fun e =>
        Subtype.ext (by simp [mapEdge])
      simp only [h1]
    | mul ρ ρ' _ _ hρ hρ' =>
      intro x
      have hmul : ∀ e : TetrahedronEdge, mapEdge (ρ * ρ') e = mapEdge ρ (mapEdge ρ' e) :=
        fun e => Subtype.ext (by simp [mapEdge, Sym2.map_map, Equiv.Perm.coe_mul])
      simp only [hmul]
      exact (hρ' (fun e => x (mapEdge ρ e))).trans (hρ x)
  have h := key x
  simp only [← hmap] at h
  exact h

/-- The `6j`-symbol is unchanged when the vertices `0, 1`, or `1, 2`, or `2, 3` of the
tetrahedron are exchanged. -/
theorem sixJSymbol_swap_vertices (q : ℂˣ) :
    (∀ i j k l m n, sixJSymbol q i k j l n m = sixJSymbol q i j k l m n) ∧
      (∀ i j k l m n, sixJSymbol q j i k m l n = sixJSymbol q i j k l m n) ∧
      ∀ i j k l m n, sixJSymbol q i n m l k j = sixJSymbol q i j k l m n :=
  ⟨fun i j k l m n => sixJSymbol_eq_of_sums q i j k l m n _ _ _ _ _ _ _ _
      (racahSums_swap_zero_one i j k l m n).1 (racahSums_swap_zero_one i j k l m n).2,
    fun i j k l m n => sixJSymbol_eq_of_sums q i j k l m n _ _ _ _ _ _ _ _
      (racahSums_swap_one_two i j k l m n).1 (racahSums_swap_one_two i j k l m n).2,
    fun i j k l m n => sixJSymbol_eq_of_sums q i j k l m n _ _ _ _ _ _ _ _
      (racahSums_swap_two_three i j k l m n).1 (racahSums_swap_two_three i j k l m n).2⟩

/-- The tetrahedral coefficient is unchanged when the vertices `0, 1`, or `1, 2`, or `2, 3` of
the tetrahedron are exchanged. -/
theorem tetrahedralCoefficient_swap_vertices (q : ℂˣ) :
    (∀ i j k l m n, tetrahedralCoefficient q i k j l n m = tetrahedralCoefficient q i j k l m n) ∧
      (∀ i j k l m n,
        tetrahedralCoefficient q j i k m l n = tetrahedralCoefficient q i j k l m n) ∧
      ∀ i j k l m n, tetrahedralCoefficient q i n m l k j = tetrahedralCoefficient q i j k l m n :=
  ⟨fun i j k l m n => tetrahedralCoefficient_eq_of_sums q i j k l m n _ _ _ _ _ _ _ _
      (racahSums_swap_zero_one i j k l m n).1 (racahSums_swap_zero_one i j k l m n).2 (by ring),
    fun i j k l m n => tetrahedralCoefficient_eq_of_sums q i j k l m n _ _ _ _ _ _ _ _
      (racahSums_swap_one_two i j k l m n).1 (racahSums_swap_one_two i j k l m n).2 (by ring),
    fun i j k l m n => tetrahedralCoefficient_eq_of_sums q i j k l m n _ _ _ _ _ _ _ _
      (racahSums_swap_two_three i j k l m n).1 (racahSums_swap_two_three i j k l m n).2
      (by ring)⟩

/-- The triangle coefficient does not depend on the order of its first two colours. -/
theorem spinTriangleCoefficient_swap₁₂ (v : ℂˣ) (b₀ b₁ b₂ : ℚ) :
    spinTriangleCoefficient v b₀ b₁ b₂ = spinTriangleCoefficient v b₁ b₀ b₂ := by
  unfold spinTriangleCoefficient
  rw [show b₁ + b₀ - b₂ = b₀ + b₁ - b₂ by ring, show b₁ + b₀ + b₂ = b₀ + b₁ + b₂ by ring]
  congr 1
  ring

/-- The triangle coefficient does not depend on the order of its last two colours. -/
theorem spinTriangleCoefficient_swap₂₃ (v : ℂˣ) (b₀ b₁ b₂ : ℚ) :
    spinTriangleCoefficient v b₀ b₁ b₂ = spinTriangleCoefficient v b₀ b₂ b₁ := by
  unfold spinTriangleCoefficient
  rw [show b₂ + b₁ - b₀ = b₁ + b₂ - b₀ by ring, show b₀ + b₂ + b₁ = b₀ + b₁ + b₂ by ring]
  congr 1
  ring

/-- The normalised `6j`-symbol is unchanged when the vertices `0, 1`, or `1, 2`, or `2, 3` of
the tetrahedron are exchanged. -/
theorem spinSixJSymbol_swap_vertices (v : ℂˣ) (b₀ b₁ b₂ b₃ b₄ b₅ : ℚ) :
    spinSixJSymbol v b₀ b₂ b₁ b₃ b₅ b₄ = spinSixJSymbol v b₀ b₁ b₂ b₃ b₄ b₅ ∧
      spinSixJSymbol v b₁ b₀ b₂ b₄ b₃ b₅ = spinSixJSymbol v b₀ b₁ b₂ b₃ b₄ b₅ ∧
      spinSixJSymbol v b₀ b₅ b₄ b₃ b₂ b₁ = spinSixJSymbol v b₀ b₁ b₂ b₃ b₄ b₅ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold spinSixJSymbol
    rw [(sixJSymbol_swap_vertices v).1, spinTriangleCoefficient_swap₂₃ v b₀ b₂ b₁,
      spinTriangleCoefficient_swap₂₃ v b₀ b₅ b₄, spinTriangleCoefficient_swap₂₃ v b₃ b₂ b₄,
      spinTriangleCoefficient_swap₂₃ v b₃ b₅ b₁,
      show b₀ + b₂ + b₁ + b₃ + b₅ + b₄ = b₀ + b₁ + b₂ + b₃ + b₄ + b₅ by ring]
    ring
  · unfold spinSixJSymbol
    rw [(sixJSymbol_swap_vertices v).2.1, spinTriangleCoefficient_swap₁₂ v b₁ b₀ b₂,
      spinTriangleCoefficient_swap₁₂ v b₁ b₃ b₅, spinTriangleCoefficient_swap₁₂ v b₄ b₀ b₅,
      spinTriangleCoefficient_swap₁₂ v b₄ b₃ b₂,
      show b₁ + b₀ + b₂ + b₄ + b₃ + b₅ = b₀ + b₁ + b₂ + b₃ + b₄ + b₅ by ring]
    ring
  · unfold spinSixJSymbol
    rw [(sixJSymbol_swap_vertices v).2.2, spinTriangleCoefficient_swap₂₃ v b₀ b₅ b₄,
      spinTriangleCoefficient_swap₂₃ v b₀ b₂ b₁, spinTriangleCoefficient_swap₂₃ v b₃ b₅ b₁,
      spinTriangleCoefficient_swap₂₃ v b₃ b₂ b₄,
      show b₀ + b₅ + b₄ + b₃ + b₂ + b₁ = b₀ + b₁ + b₂ + b₃ + b₄ + b₅ by ring]
    ring

/-- The tetrahedral weight does not depend on the labelling of the vertices of the tetrahedron:
for every permutation `σ` of the vertices `0, 1, 2, 3` of the tetrahedron `t`, the tetrahedral
coefficient of the colours of its edges, read from the vertices `σ 0, σ 1, σ 2, σ 3` in place of
`0, 1, 2, 3`, is the weight of `t`. -/
theorem tetrahedronWeight_perm_vertices {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ)
    (c : g.Edge → ℕ) (t : τ) (σ : Equiv.Perm (Fin 4)) :
    tetrahedralCoefficient q (c (g.edge t (σ 0) (σ 1) (σ.injective.ne (by decide))))
        (c (g.edge t (σ 0) (σ 2) (σ.injective.ne (by decide))))
        (c (g.edge t (σ 1) (σ 2) (σ.injective.ne (by decide))))
        (c (g.edge t (σ 2) (σ 3) (σ.injective.ne (by decide))))
        (c (g.edge t (σ 1) (σ 3) (σ.injective.ne (by decide))))
        (c (g.edge t (σ 0) (σ 3) (σ.injective.ne (by decide)))) =
      g.tetrahedronWeight q c t :=
  apply_perm_vertices (tetrahedralCoefficient_swap_vertices q).1
    (tetrahedralCoefficient_swap_vertices q).2.1 (tetrahedralCoefficient_swap_vertices q).2.2 σ
    (g.tetrahedronColoring c t)

/-- The `6j` weight does not depend on the labelling of the vertices of the tetrahedron. -/
theorem sixJTetrahedronWeight_perm_vertices {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ)
    (c : g.Edge → ℕ) (t : τ) (σ : Equiv.Perm (Fin 4)) :
    sixJSymbol q (c (g.edge t (σ 0) (σ 1) (σ.injective.ne (by decide))))
        (c (g.edge t (σ 0) (σ 2) (σ.injective.ne (by decide))))
        (c (g.edge t (σ 1) (σ 2) (σ.injective.ne (by decide))))
        (c (g.edge t (σ 2) (σ 3) (σ.injective.ne (by decide))))
        (c (g.edge t (σ 1) (σ 3) (σ.injective.ne (by decide))))
        (c (g.edge t (σ 0) (σ 3) (σ.injective.ne (by decide)))) =
      g.sixJTetrahedronWeight q c t :=
  apply_perm_vertices (sixJSymbol_swap_vertices q).1 (sixJSymbol_swap_vertices q).2.1
    (sixJSymbol_swap_vertices q).2.2 σ (g.tetrahedronColoring c t)

/-- The Chen–Yang weight does not depend on the labelling of the vertices of the tetrahedron:
for every permutation `σ` of the vertices of `t`, the normalised `6j`-symbol of the halved
colours of its edges, read from the vertices `σ 0, σ 1, σ 2, σ 3`, is the weight of `t`. -/
theorem spinTetrahedronWeight_perm_vertices {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ)
    (c : g.Edge → ℕ) (t : τ) (σ : Equiv.Perm (Fin 4)) :
    spinSixJSymbol q ((c (g.edge t (σ 0) (σ 1) (σ.injective.ne (by decide))) : ℚ) / 2)
        ((c (g.edge t (σ 0) (σ 2) (σ.injective.ne (by decide))) : ℚ) / 2)
        ((c (g.edge t (σ 1) (σ 2) (σ.injective.ne (by decide))) : ℚ) / 2)
        ((c (g.edge t (σ 2) (σ 3) (σ.injective.ne (by decide))) : ℚ) / 2)
        ((c (g.edge t (σ 1) (σ 3) (σ.injective.ne (by decide))) : ℚ) / 2)
        ((c (g.edge t (σ 0) (σ 3) (σ.injective.ne (by decide))) : ℚ) / 2) =
      g.spinTetrahedronWeight q c t :=
  apply_perm_vertices
    (W := fun i j k l m n : ℕ => spinSixJSymbol q ((i : ℚ) / 2) ((j : ℚ) / 2) ((k : ℚ) / 2)
      ((l : ℚ) / 2) ((m : ℚ) / 2) ((n : ℚ) / 2))
    (fun _ _ _ _ _ _ => (spinSixJSymbol_swap_vertices q _ _ _ _ _ _).1)
    (fun _ _ _ _ _ _ => (spinSixJSymbol_swap_vertices q _ _ _ _ _ _).2.1)
    (fun _ _ _ _ _ _ => (spinSixJSymbol_swap_vertices q _ _ _ _ _ _).2.2) σ
    (g.tetrahedronColoring c t)

/-- Two tetrahedra whose colourings differ by a relabelling `σ` of the vertices have the same
tetrahedral weight, the same `6j` weight and the same Chen–Yang weight. -/
theorem tetrahedronWeights_eq_of_relabel {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ)
    (c : g.Edge → ℕ) (t t' : τ) (σ : Equiv.Perm (Fin 4))
    (h : ∀ (k l : Fin 4) (hkl : k ≠ l),
      c (g.edge t' k l hkl) = c (g.edge t (σ k) (σ l) (σ.injective.ne hkl))) :
    g.tetrahedronWeight q c t' = g.tetrahedronWeight q c t ∧
      g.sixJTetrahedronWeight q c t' = g.sixJTetrahedronWeight q c t ∧
      g.spinTetrahedronWeight q c t' = g.spinTetrahedronWeight q c t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← tetrahedronWeight_perm_vertices g q c t σ]
    show tetrahedralCoefficient q (c (g.edge t' 0 1)) (c (g.edge t' 0 2)) (c (g.edge t' 1 2))
      (c (g.edge t' 2 3)) (c (g.edge t' 1 3)) (c (g.edge t' 0 3)) = _
    rw [h 0 1, h 0 2, h 1 2, h 2 3, h 1 3, h 0 3]
  · rw [← sixJTetrahedronWeight_perm_vertices g q c t σ]
    show sixJSymbol q (c (g.edge t' 0 1)) (c (g.edge t' 0 2)) (c (g.edge t' 1 2))
      (c (g.edge t' 2 3)) (c (g.edge t' 1 3)) (c (g.edge t' 0 3)) = _
    rw [h 0 1, h 0 2, h 1 2, h 2 3, h 1 3, h 0 3]
  · rw [← spinTetrahedronWeight_perm_vertices g q c t σ]
    show spinSixJSymbol q ((c (g.edge t' 0 1) : ℚ) / 2) ((c (g.edge t' 0 2) : ℚ) / 2)
      ((c (g.edge t' 1 2) : ℚ) / 2) ((c (g.edge t' 2 3) : ℚ) / 2) ((c (g.edge t' 1 3) : ℚ) / 2)
      ((c (g.edge t' 0 3) : ℚ) / 2) = _
    rw [h 0 1, h 0 2, h 1 2, h 2 3, h 1 3, h 0 3]

/-- In the figure-eight triangulation the colourings of the two tetrahedra differ by the
relabelling `0 ↦ 3`, `1 ↦ 1`, `2 ↦ 0`, `3 ↦ 2` of the vertices, so the two tetrahedra have the
same tetrahedral weight, the same `6j` weight and the same Chen–Yang weight, whatever the colours
`a` and `b` of the two edges. -/
theorem figureEightGluing_tetrahedronWeights (q : ℂˣ) (a b : ℕ) :
    figureEightGluing.tetrahedronWeight q (figureEightColoring a b) 1 =
        figureEightGluing.tetrahedronWeight q (figureEightColoring a b) 0 ∧
      figureEightGluing.sixJTetrahedronWeight q (figureEightColoring a b) 1 =
        figureEightGluing.sixJTetrahedronWeight q (figureEightColoring a b) 0 ∧
      figureEightGluing.spinTetrahedronWeight q (figureEightColoring a b) 1 =
        figureEightGluing.spinTetrahedronWeight q (figureEightColoring a b) 0 := by
  refine tetrahedronWeights_eq_of_relabel figureEightGluing q _ 0 1
    ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩ ?_
  intro k l hkl
  fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | rfl

/-! ### The Chen–Yang weight, the `6j` weight and the theta weights of the faces -/

/-- The Chen–Yang weight of a tetrahedron with colours `i, j, k, l, m, n` on the edges `01`, `02`,
`12`, `23`, `13`, `03` is its `6j` weight times the triangle coefficients of the halved colours
of its four faces `012`, `013`, `023`, `123` and the power `(√-1)^{-(i + j + k + l + m + n)}`. -/
theorem spinTetrahedronWeight_eq_mul_sixJTetrahedronWeight {τ : Type} (g : TetrahedralGluing τ)
    (q : ℂˣ) (c : g.Edge → ℕ) (t : τ) (i j k l m n : ℕ) (hi : c (g.edge t 0 1) = i)
    (hj : c (g.edge t 0 2) = j) (hk : c (g.edge t 1 2) = k) (hl : c (g.edge t 2 3) = l)
    (hm : c (g.edge t 1 3) = m) (hn : c (g.edge t 0 3) = n) :
    g.spinTetrahedronWeight q c t =
      spinTriangleCoefficient q (i / 2) (j / 2) (k / 2) *
        spinTriangleCoefficient q (i / 2) (m / 2) (n / 2) *
        spinTriangleCoefficient q (l / 2) (j / 2) (n / 2) *
        spinTriangleCoefficient q (l / 2) (m / 2) (k / 2) *
        (Complex.I ^ (-((i + j + k + l + m + n : ℕ) : ℤ)) * g.sixJTetrahedronWeight q c t) := by
  have hfl : ∀ x : ℕ, ⌊(2 : ℚ) * ((x : ℚ) / 2)⌋₊ = x := fun x => by
    rw [mul_div_cancel₀ _ (two_ne_zero' ℚ), Nat.floor_natCast]
  have hN : ⌊(2 : ℚ) * ((i : ℚ) / 2 + (j : ℚ) / 2 + (k : ℚ) / 2 + (l : ℚ) / 2 + (m : ℚ) / 2 +
      (n : ℚ) / 2)⌋ = ((i + j + k + l + m + n : ℕ) : ℤ) := by
    rw [show (2 : ℚ) * ((i : ℚ) / 2 + (j : ℚ) / 2 + (k : ℚ) / 2 + (l : ℚ) / 2 + (m : ℚ) / 2 +
      (n : ℚ) / 2) = ((i + j + k + l + m + n : ℕ) : ℚ) by
        push_cast
        ring, Int.floor_natCast]
  subst hi hj hk hl hm hn
  rw [← hN]
  simp only [TetrahedralGluing.spinTetrahedronWeight, TetrahedralGluing.sixJTetrahedronWeight,
    spinSixJSymbol, hfl]
  rfl

/-- For colours `x, y, z` of even sum that satisfy the triangle inequalities, the square of the
triangle coefficient of the halved colours is the theta symbol up to the sign
`(-1) ^ ((x + y + z) / 2)`. -/
theorem spinTriangleCoefficient_half_sq (v : ℂˣ) {x y z : ℕ} (he : Even (x + y + z))
    (h₁ : z ≤ x + y) (h₂ : x ≤ y + z) (h₃ : y ≤ z + x) :
    spinTriangleCoefficient v ((x : ℚ) / 2) ((y : ℚ) / 2) ((z : ℚ) / 2) ^ 2 =
      (-1) ^ ((x + y + z) / 2) * thetaSymbol v x y z := by
  obtain ⟨s, hs⟩ := he
  have hq : (x : ℚ) + y + z = s + s := by exact_mod_cast hs
  have e1 : ⌊(x : ℚ) / 2 + (y : ℚ) / 2 - (z : ℚ) / 2⌋₊ = (x + y - z) / 2 := by
    rw [show (x : ℚ) / 2 + (y : ℚ) / 2 - (z : ℚ) / 2 = ((s - z : ℕ) : ℚ) by
      rw [Nat.cast_sub (by omega)]
      linarith, Nat.floor_natCast]
    omega
  have e2 : ⌊(x : ℚ) / 2 + (z : ℚ) / 2 - (y : ℚ) / 2⌋₊ = (z + x - y) / 2 := by
    rw [show (x : ℚ) / 2 + (z : ℚ) / 2 - (y : ℚ) / 2 = ((s - y : ℕ) : ℚ) by
      rw [Nat.cast_sub (by omega)]
      linarith, Nat.floor_natCast]
    omega
  have e3 : ⌊(y : ℚ) / 2 + (z : ℚ) / 2 - (x : ℚ) / 2⌋₊ = (y + z - x) / 2 := by
    rw [show (y : ℚ) / 2 + (z : ℚ) / 2 - (x : ℚ) / 2 = ((s - x : ℕ) : ℚ) by
      rw [Nat.cast_sub (by omega)]
      linarith, Nat.floor_natCast]
    omega
  have e4 : ⌊(x : ℚ) / 2 + (y : ℚ) / 2 + (z : ℚ) / 2⌋₊ = (x + y + z) / 2 := by
    rw [show (x : ℚ) / 2 + (y : ℚ) / 2 + (z : ℚ) / 2 = ((s : ℕ) : ℚ) by linarith,
      Nat.floor_natCast]
    omega
  have hsign : ((-1 : ℂ) ^ ((x + y + z) / 2)) * (-1) ^ ((x + y + z) / 2) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [spinTriangleCoefficient, cpow_half_sq, e1, e2, e3, e4, thetaSymbol]
  linear_combination (-(balancedFactorial v ((x + y - z) / 2) *
    balancedFactorial v ((z + x - y) / 2) * balancedFactorial v ((y + z - x) / 2) /
      balancedFactorial v ((x + y + z) / 2 + 1))) * hsign

/-- On an admissible colouring the square of the Chen–Yang weight of a tetrahedron is the product
of the theta weights of its four faces and the square of its `6j` weight: the squares of the four
triangle coefficients and of the power of `√-1` in the normalised `6j`-symbol are, up to signs
that cancel, the theta weights of the faces. -/
theorem spinTetrahedronWeight_sq {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) {r : ℕ}
    (c : g.Edge → ℕ) (hc : g.IsAdmissibleColoring r c) (t : τ) :
    g.spinTetrahedronWeight q c t ^ 2 =
      (∏ a, g.thetaFaceWeight q c t a) * g.sixJTetrahedronWeight q c t ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, g.tetrahedronColoring c t (tetrahedronEdge 0 1) = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, g.tetrahedronColoring c t (tetrahedronEdge 0 2) = j := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, g.tetrahedronColoring c t (tetrahedronEdge 1 2) = k := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, g.tetrahedronColoring c t (tetrahedronEdge 2 3) = l := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, g.tetrahedronColoring c t (tetrahedronEdge 1 3) = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, g.tetrahedronColoring c t (tetrahedronEdge 0 3) = n := ⟨_, rfl⟩
  have h₃ : IsAdmissibleColorTriple r i k j := by
    rw [← hi, ← hk, ← hj]
    exact hc t 3
  have h₂ : IsAdmissibleColorTriple r i m n := by
    rw [← hi, ← hm, ← hn]
    exact hc t 2
  have h₁ : IsAdmissibleColorTriple r j l n := by
    rw [← hj, ← hl, ← hn]
    exact hc t 1
  have h₀ : IsAdmissibleColorTriple r k l m := by
    rw [← hk, ← hl, ← hm]
    exact hc t 0
  have hθ : (∏ a, g.thetaFaceWeight q c t a) =
      thetaSymbol q k l m * thetaSymbol q j l n * thetaSymbol q i m n * thetaSymbol q i k j := by
    rw [Fin.prod_univ_four, ← hi, ← hj, ← hk, ← hl, ← hm, ← hn]
    rfl
  have hJ : g.sixJTetrahedronWeight q c t = sixJSymbol q i j k l m n := by
    rw [← hi, ← hj, ← hk, ← hl, ← hm, ← hn]
    rfl
  have hfl : ∀ x : ℕ, ⌊(2 : ℚ) * ((x : ℚ) / 2)⌋₊ = x := fun x => by
    rw [mul_div_cancel₀ _ (two_ne_zero' ℚ), Nat.floor_natCast]
  have hN : ⌊(2 : ℚ) * ((i : ℚ) / 2 + (j : ℚ) / 2 + (k : ℚ) / 2 + (l : ℚ) / 2 + (m : ℚ) / 2 +
      (n : ℚ) / 2)⌋ = ((i + j + k + l + m + n : ℕ) : ℤ) := by
    rw [show (2 : ℚ) * ((i : ℚ) / 2 + (j : ℚ) / 2 + (k : ℚ) / 2 + (l : ℚ) / 2 + (m : ℚ) / 2 +
      (n : ℚ) / 2) = ((i + j + k + l + m + n : ℕ) : ℚ) by
        push_cast
        ring, Int.floor_natCast]
  have hS : g.spinTetrahedronWeight q c t =
      spinTriangleCoefficient q ((i : ℚ) / 2) ((j : ℚ) / 2) ((k : ℚ) / 2) *
        spinTriangleCoefficient q ((i : ℚ) / 2) ((m : ℚ) / 2) ((n : ℚ) / 2) *
        spinTriangleCoefficient q ((l : ℚ) / 2) ((j : ℚ) / 2) ((n : ℚ) / 2) *
        spinTriangleCoefficient q ((l : ℚ) / 2) ((m : ℚ) / 2) ((k : ℚ) / 2) *
        (Complex.I ^ (-((i + j + k + l + m + n : ℕ) : ℤ)) * sixJSymbol q i j k l m n) := by
    rw [← hN, ← hi, ← hj, ← hk, ← hl, ← hm, ← hn]
    simp only [TetrahedralGluing.spinTetrahedronWeight, spinSixJSymbol, hfl]
  have hI : (Complex.I ^ (-((i + j + k + l + m + n : ℕ) : ℤ))) ^ 2 =
      (-1) ^ (i + j + k + l + m + n) := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul, Complex.I_sq,
      ← inv_pow, inv_neg_one]
  obtain ⟨-, -, -, a₁, a₂, a₃, ⟨sa, hsa⟩, -⟩ := h₃
  obtain ⟨-, -, -, b₁, b₂, b₃, be, -⟩ := h₂
  obtain ⟨-, -, -, c₁, c₂, c₃, ⟨sc, hsc⟩, -⟩ := h₁
  obtain ⟨-, -, -, d₁, d₂, d₃, ⟨sd, hsd⟩, -⟩ := h₀
  have hΔ₁ := spinTriangleCoefficient_half_sq q (x := i) (y := j) (z := k) ⟨sa, by omega⟩
    (by omega) (by omega) (by omega)
  have hΔ₂ := spinTriangleCoefficient_half_sq q (x := i) (y := m) (z := n) be b₁ b₂ b₃
  have hΔ₃ := spinTriangleCoefficient_half_sq q (x := l) (y := j) (z := n) ⟨sc, by omega⟩
    (by omega) (by omega) (by omega)
  have hΔ₄ := spinTriangleCoefficient_half_sq q (x := l) (y := m) (z := k) ⟨sd, by omega⟩
    (by omega) (by omega) (by omega)
  obtain ⟨sb, hsb⟩ := be
  have hsign : ((-1 : ℂ) ^ ((i + j + k) / 2) * (-1) ^ ((i + m + n) / 2) *
      (-1) ^ ((l + j + n) / 2) * (-1) ^ ((l + m + k) / 2)) * (-1) ^ (i + j + k + l + m + n) =
        1 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
      show (i + j + k) / 2 + (i + m + n) / 2 + (l + j + n) / 2 + (l + m + k) / 2 +
        (i + j + k + l + m + n) = 2 * (i + j + k + l + m + n) by omega, pow_mul]
    norm_num
  rw [hS, hθ, hJ,
    show ∀ A B C D E J : ℂ, (A * B * C * D * (E * J)) ^ 2 =
      A ^ 2 * B ^ 2 * C ^ 2 * D ^ 2 * (E ^ 2 * J ^ 2) from fun _ _ _ _ _ _ => by ring,
    hΔ₁, hΔ₂, hΔ₃, hΔ₄, hI, thetaSymbol_swap₂₃ q i k j, thetaSymbol_swap₁₂ q j l n,
    thetaSymbol_swap₁₂ q k l m, thetaSymbol_swap₂₃ q l k m]
  linear_combination (thetaSymbol q i j k * thetaSymbol q i m n * thetaSymbol q l j n *
    thetaSymbol q l m k * sixJSymbol q i j k l m n ^ 2) * hsign

/-- The trihedral coefficient times the theta symbol of one triple: the factorials of the three
halved differences, squared, over the factorials of the colours. -/
theorem trihedralCoefficient_mul_thetaSymbol (q : ℂˣ) (x y z : ℕ)
    (h : balancedFactorial q ((x + y + z) / 2 + 1) ≠ 0) :
    trihedralCoefficient q x y z * thetaSymbol q x y z =
      (balancedFactorial q ((x + y - z) / 2) * balancedFactorial q ((y + z - x) / 2) *
        balancedFactorial q ((z + x - y) / 2)) ^ 2 /
        (balancedFactorial q x * balancedFactorial q y * balancedFactorial q z) := by
  rw [trihedralCoefficient, thetaSymbol, div_mul_div_comm]
  set A := balancedFactorial q ((x + y + z) / 2 + 1)
  set B := balancedFactorial q ((x + y - z) / 2) * balancedFactorial q ((y + z - x) / 2) *
    balancedFactorial q ((z + x - y) / 2)
  set C := balancedFactorial q x * balancedFactorial q y * balancedFactorial q z
  have hs : ((-1 : ℂ) ^ ((x + y + z) / 2)) * (-1) ^ ((x + y + z) / 2) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [show (-1 : ℂ) ^ ((x + y + z) / 2) * (A * balancedFactorial q ((x + y - z) / 2) *
      balancedFactorial q ((y + z - x) / 2) * balancedFactorial q ((z + x - y) / 2)) *
      ((-1) ^ ((x + y + z) / 2) * B) = B ^ 2 * A by linear_combination B ^ 2 * A * hs,
    mul_div_mul_right _ _ h]

/-- The two normalisations of the weights of a face and of a tetrahedron agree: on an admissible
colouring, where the factorials `[n]!`, `n < r`, do not vanish, the square of the tetrahedral
weight is the product over the four faces of trihedral weight times theta weight, times the square
of the `6j` weight. So dividing by trihedral weights with tetrahedral coefficients is the same as
multiplying by theta weights with `6j`-symbols. -/
theorem tetrahedronWeight_sq {τ : Type} (g : TetrahedralGluing τ) (q : ℂˣ) {r : ℕ}
    (c : g.Edge → ℕ) (hc : g.IsAdmissibleColoring r c) (t : τ)
    (hq : ∀ n < r, balancedFactorial q n ≠ 0) :
    g.tetrahedronWeight q c t ^ 2 = (∏ a, g.faceWeight q c t a * g.thetaFaceWeight q c t a) *
      g.sixJTetrahedronWeight q c t ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, g.tetrahedronColoring c t (tetrahedronEdge 0 1) = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, g.tetrahedronColoring c t (tetrahedronEdge 0 2) = j := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, g.tetrahedronColoring c t (tetrahedronEdge 1 2) = k := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, g.tetrahedronColoring c t (tetrahedronEdge 2 3) = l := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, g.tetrahedronColoring c t (tetrahedronEdge 1 3) = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, g.tetrahedronColoring c t (tetrahedronEdge 0 3) = n := ⟨_, rfl⟩
  have h₃ : IsAdmissibleColorTriple r i k j := by
    rw [← hi, ← hk, ← hj]
    exact hc t 3
  have h₂ : IsAdmissibleColorTriple r i m n := by
    rw [← hi, ← hm, ← hn]
    exact hc t 2
  have h₁ : IsAdmissibleColorTriple r j l n := by
    rw [← hj, ← hl, ← hn]
    exact hc t 1
  have h₀ : IsAdmissibleColorTriple r k l m := by
    rw [← hk, ← hl, ← hm]
    exact hc t 0
  have hP : (∏ a, g.faceWeight q c t a * g.thetaFaceWeight q c t a) =
      trihedralCoefficient q k l m * thetaSymbol q k l m *
        (trihedralCoefficient q j l n * thetaSymbol q j l n) *
        (trihedralCoefficient q i m n * thetaSymbol q i m n) *
        (trihedralCoefficient q i k j * thetaSymbol q i k j) := by
    rw [Fin.prod_univ_four, ← hi, ← hj, ← hk, ← hl, ← hm, ← hn]
    rfl
  have hJ : g.sixJTetrahedronWeight q c t = sixJSymbol q i j k l m n := by
    rw [← hi, ← hj, ← hk, ← hl, ← hm, ← hn]
    rfl
  have hW : g.tetrahedronWeight q c t = tetrahedralCoefficient q i j k l m n := by
    rw [← hi, ← hj, ← hk, ← hl, ← hm, ← hn]
    rfl
  obtain ⟨u₁, -, -, a₁, a₂, a₃, ⟨sa, hsa⟩, a₄⟩ := h₃
  obtain ⟨-, -, -, b₁, b₂, b₃, ⟨sb, hsb⟩, b₄⟩ := h₂
  obtain ⟨-, -, -, c₁, c₂, c₃, ⟨sc, hsc⟩, c₄⟩ := h₁
  obtain ⟨-, -, -, d₁, d₂, d₃, ⟨sd, hsd⟩, d₄⟩ := h₀
  rw [levelColors, Finset.mem_range] at u₁
  rw [hP, hJ, hW,
    trihedralCoefficient_mul_thetaSymbol q k l m (hq _ (by omega)),
    trihedralCoefficient_mul_thetaSymbol q j l n (hq _ (by omega)),
    trihedralCoefficient_mul_thetaSymbol q i m n (hq _ (by omega)),
    trihedralCoefficient_mul_thetaSymbol q i k j (hq _ (by omega))]
  simp only [tetrahedralCoefficient, racahQuadSum, racahFaceSum, Fin.prod_univ_four,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [show (i + j + l + m) / 2 - (i + j + k) / 2 = (l + m - k) / 2 by omega,
    show (i + j + l + m) / 2 - (i + m + n) / 2 = (j + l - n) / 2 by omega,
    show (i + j + l + m) / 2 - (j + l + n) / 2 = (i + m - n) / 2 by omega,
    show (i + j + l + m) / 2 - (k + l + m) / 2 = (j + i - k) / 2 by omega,
    show (i + k + l + n) / 2 - (i + j + k) / 2 = (l + n - j) / 2 by omega,
    show (i + k + l + n) / 2 - (i + m + n) / 2 = (k + l - m) / 2 by omega,
    show (i + k + l + n) / 2 - (j + l + n) / 2 = (i + k - j) / 2 by omega,
    show (i + k + l + n) / 2 - (k + l + m) / 2 = (n + i - m) / 2 by omega,
    show (j + k + m + n) / 2 - (i + j + k) / 2 = (m + n - i) / 2 by omega,
    show (j + k + m + n) / 2 - (i + m + n) / 2 = (k + j - i) / 2 by omega,
    show (j + k + m + n) / 2 - (j + l + n) / 2 = (m + k - l) / 2 by omega,
    show (j + k + m + n) / 2 - (k + l + m) / 2 = (n + j - l) / 2 by omega]
  simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]
  ring

/-- The link holds at every admissible colouring of every odd level at the Turaev–Viro root. -/
theorem tetrahedronWeight_sq_turaevViroRoot {τ : Type} (g : TetrahedralGluing τ) {r : ℕ}
    (hr : Odd r) (c : g.Edge → ℕ) (hc : g.IsAdmissibleColoring r c) (t : τ) :
    g.tetrahedronWeight (turaevViroRoot r) c t ^ 2 =
      (∏ a, g.faceWeight (turaevViroRoot r) c t a * g.thetaFaceWeight (turaevViroRoot r) c t a) *
        g.sixJTetrahedronWeight (turaevViroRoot r) c t ^ 2 :=
  tetrahedronWeight_sq g _ c hc t fun _ hn => balancedFactorial_turaevViroRoot_ne_zero hr hn

/-! ### Values of the weights of a tetrahedron on coloured triangulations -/

/-- The one-tetrahedron gluing coloured `1` on the edge `02 = 12 = 03 = 13` and `0` on `01` and
`23`, with colours `(c₀₁, c₀₂, c₁₂, c₂₃, c₁₃, c₀₃) = (0, 1, 1, 0, 1, 1)`, has tetrahedral weight
`-[2] = -(q + q⁻¹)`, `6j` weight `-[2]` and Chen–Yang weight `-1/[2]`, at every `q`. -/
theorem foldGluing_tetrahedronWeights (q : ℂˣ) :
    foldGluing.tetrahedronWeight q (foldColoring 1 0 0) 0 = -((q : ℂ) + (q : ℂ)⁻¹) ∧
      foldGluing.sixJTetrahedronWeight q (foldColoring 1 0 0) 0 = -((q : ℂ) + (q : ℂ)⁻¹) ∧
      foldGluing.spinTetrahedronWeight q (foldColoring 1 0 0) 0 =
        -1 / ((q : ℂ) + (q : ℂ)⁻¹) := by
  have hJ : sixJSymbol q 0 1 1 0 1 1 = -((q : ℂ) + (q : ℂ)⁻¹) := by
    norm_num [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
      Fin.prod_univ_three, quantumFactorial_zero', quantumFactorial_one', quantumFactorial_two',
      Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail]
  have hT : tetrahedralCoefficient q 0 1 1 0 1 1 = -((q : ℂ) + (q : ℂ)⁻¹) := by
    rw [tetrahedralCoefficient, hJ]
    norm_num [racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three,
      quantumFactorial_zero', quantumFactorial_one', Matrix.cons_val, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have hΔ : spinTriangleCoefficient q 0 (1 / 2) (1 / 2) ^ 2 = 1 / ((q : ℂ) + (q : ℂ)⁻¹) := by
    rw [spinTriangleCoefficient, cpow_half_sq]
    norm_num [quantumFactorial_zero', quantumFactorial_one', quantumFactorial_two']
  have hS : spinSixJSymbol q 0 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) =
      -1 / ((q : ℂ) + (q : ℂ)⁻¹) := by
    have e1 : ⌊(2 : ℚ) * (1 / 2)⌋₊ = 1 := by norm_num
    have e2 : ⌊(2 : ℚ) * (0 + 1 / 2 + 1 / 2 + 0 + 1 / 2 + 1 / 2)⌋ = 4 := by norm_num
    have e3 : Complex.I ^ (-(4 : ℤ)) = 1 := by
      rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.I_pow_four,
        inv_one]
    rw [spinSixJSymbol, e1, e2, e3, mul_zero, Nat.floor_zero, hJ,
      show spinTriangleCoefficient q 0 (1 / 2) (1 / 2) *
        spinTriangleCoefficient q 0 (1 / 2) (1 / 2) *
        spinTriangleCoefficient q 0 (1 / 2) (1 / 2) *
        spinTriangleCoefficient q 0 (1 / 2) (1 / 2) =
        (spinTriangleCoefficient q 0 (1 / 2) (1 / 2) ^ 2) ^ 2 by ring, hΔ]
    by_cases h : (q : ℂ) + (q : ℂ)⁻¹ = 0
    · simp [h]
    · field_simp
  refine ⟨hT, hJ, ?_⟩
  have hc : ∀ e : TetrahedronEdge,
      ((foldGluing.tetrahedronColoring (foldColoring 1 0 0) 0 e : ℕ) : ℚ) / 2 =
        if (e : Sym2 (Fin 4)) = s(0, 1) ∨ (e : Sym2 (Fin 4)) = s(2, 3) then 0 else 1 / 2 := by
    intro e
    have h : foldGluing.tetrahedronColoring (foldColoring 1 0 0) 0 e =
        if (e : Sym2 (Fin 4)) = s(0, 1) ∨ (e : Sym2 (Fin 4)) = s(2, 3) then 0 else 1 := by
      revert e
      decide
    rw [h]
    split_ifs <;> simp
  simp only [TetrahedralGluing.spinTetrahedronWeight, hc]
  exact hS

/-- The one-tetrahedron gluing coloured `1` on the edge `02 = 12 = 03 = 13`, `2` on `01` and `0`
on `23`, with colours `(c₀₁, c₀₂, c₁₂, c₂₃, c₁₃, c₀₃) = (2, 1, 1, 0, 1, 1)`, has at `q = 1`
tetrahedral weight `[3]!/[2]! = 3`, `6j` weight `[3]! = 6` and Chen–Yang weight
`Δ(1, ½, ½)² Δ(0, ½, ½)² (√-1)^{-6} [3]! = (1/6) (1/2) (-6) = -1/2`. -/
theorem foldGluing_tetrahedronWeights_one :
    foldGluing.tetrahedronWeight 1 (foldColoring 1 2 0) 0 = 3 ∧
      foldGluing.sixJTetrahedronWeight 1 (foldColoring 1 2 0) 0 = 6 ∧
      foldGluing.spinTetrahedronWeight 1 (foldColoring 1 2 0) 0 = -1 / 2 := by
  have hJ : sixJSymbol 1 2 1 1 0 1 1 = 6 := by
    norm_num [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, quantumFactorial_one_units,
      Fin.prod_univ_four, Fin.prod_univ_three, Nat.factorial, Matrix.cons_val,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have hT : tetrahedralCoefficient 1 2 1 1 0 1 1 = 3 := by
    rw [tetrahedralCoefficient, hJ]
    norm_num [racahFaceSum, racahQuadSum, quantumFactorial_one_units, Fin.prod_univ_four,
      Fin.prod_univ_three, Nat.factorial, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  have hΔ₁ : spinTriangleCoefficient 1 1 (1 / 2) (1 / 2) ^ 2 = 1 / 6 := by
    rw [spinTriangleCoefficient, cpow_half_sq]
    norm_num [quantumFactorial_one_units, Nat.factorial]
  have hΔ₀ : spinTriangleCoefficient 1 0 (1 / 2) (1 / 2) ^ 2 = 1 / 2 := by
    rw [spinTriangleCoefficient, cpow_half_sq]
    norm_num [quantumFactorial_one_units, Nat.factorial]
  have hS : spinSixJSymbol 1 1 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) = -1 / 2 := by
    have e1 : ⌊(2 : ℚ) * (1 / 2)⌋₊ = 1 := by norm_num
    have e2 : ⌊(2 : ℚ) * (1 + 1 / 2 + 1 / 2 + 0 + 1 / 2 + 1 / 2)⌋ = 6 := by norm_num
    have e3 : Complex.I ^ (-(6 : ℤ)) = -1 := by
      rw [zpow_neg, show (6 : ℤ) = ((2 * 3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul,
        Complex.I_sq]
      norm_num
    rw [spinSixJSymbol, e1, e2, e3, mul_zero, mul_one, Nat.floor_zero, Nat.floor_ofNat, hJ,
      show spinTriangleCoefficient 1 1 (1 / 2) (1 / 2) *
        spinTriangleCoefficient 1 1 (1 / 2) (1 / 2) *
        spinTriangleCoefficient 1 0 (1 / 2) (1 / 2) *
        spinTriangleCoefficient 1 0 (1 / 2) (1 / 2) =
        spinTriangleCoefficient 1 1 (1 / 2) (1 / 2) ^ 2 *
          spinTriangleCoefficient 1 0 (1 / 2) (1 / 2) ^ 2 by ring, hΔ₁, hΔ₀]
    norm_num
  refine ⟨hT, hJ, ?_⟩
  have hc : ∀ e : TetrahedronEdge,
      ((foldGluing.tetrahedronColoring (foldColoring 1 2 0) 0 e : ℕ) : ℚ) / 2 =
        if (e : Sym2 (Fin 4)) = s(0, 1) then 1 else
          if (e : Sym2 (Fin 4)) = s(2, 3) then 0 else 1 / 2 := by
    intro e
    have h : foldGluing.tetrahedronColoring (foldColoring 1 2 0) 0 e =
        if (e : Sym2 (Fin 4)) = s(0, 1) then 2 else
          if (e : Sym2 (Fin 4)) = s(2, 3) then 0 else 1 := by
      revert e
      decide
    rw [h]
    split_ifs <;> simp
  simp only [TetrahedralGluing.spinTetrahedronWeight, hc]
  exact hS

/-- The tetrahedron colourings `skewColoring` and `cycleColoring`, carried by the doubled
tetrahedron: there `skewColoring` is admissible at level `4` and not at level `3`,
`cycleColoring` is admissible at level `3`, and the weights of both tetrahedra at `q = 1` are the
values `3`, `6`, `-2` and `-1/2` found above. -/
theorem doubleGluing_skew_cycle (t : Fin 2) :
    doubleGluing.IsAdmissibleColoring 4 (doubleColoring skewColoring) ∧
      ¬doubleGluing.IsAdmissibleColoring 3 (doubleColoring skewColoring) ∧
      doubleGluing.IsAdmissibleColoring 3 (doubleColoring cycleColoring) ∧
      doubleGluing.tetrahedronWeight 1 (doubleColoring skewColoring) t = 3 ∧
      doubleGluing.sixJTetrahedronWeight 1 (doubleColoring skewColoring) t = 6 ∧
      doubleGluing.sixJTetrahedronWeight 1 (doubleColoring cycleColoring) t = -2 ∧
      doubleGluing.spinTetrahedronWeight 1 (doubleColoring cycleColoring) t = -1 / 2 := by
  refine ⟨?_, ?_, ?_, tetrahedronWeight_skew _ _ _ rfl, sixJTetrahedronWeight_skew _ _ _ rfl,
    sixJTetrahedronWeight_cycle _ _ _ rfl, spinTetrahedronWeight_cycle _ _ _ rfl⟩
  · rw [doubleColoring_isAdmissibleColoring_iff]
    unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
    decide
  · rw [doubleColoring_isAdmissibleColoring_iff]
    unfold IsAdmissibleTetrahedronColoring IsAdmissibleColorTriple levelColors
    decide
  · rw [doubleColoring_isAdmissibleColoring_iff]
    exact cycleColoring_starColoring_isAdmissible.1

/-- The `6j`-symbol of six colours `2` is `[5]! - [4]!`: the sum has the terms `z = 3`, `z = 4`. -/
theorem sixJSymbol_two (q : ℂˣ) :
    sixJSymbol q 2 2 2 2 2 2 = balancedFactorial q 5 - balancedFactorial q 4 := by
  have h : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, h, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial_zero, balancedFactorial_one]
  ring

/-- At `q = 1` a tetrahedron with six edges of colour `2` has tetrahedral weight
`([5]! - [4]!)/[2]!⁶ = 3/2`, `6j` weight `[5]! - [4]! = 96` and Chen–Yang weight
`([5]! - [4]!)/[4]!² = 1/6`. -/
theorem tetrahedronWeights_two_one {τ : Type} (g : TetrahedralGluing τ) (t : τ) :
    g.tetrahedronWeight 1 (fun _ => 2) t = 3 / 2 ∧
      g.sixJTetrahedronWeight 1 (fun _ => 2) t = 96 ∧
      g.spinTetrahedronWeight 1 (fun _ => 2) t = 1 / 6 := by
  have hJ : sixJSymbol 1 2 2 2 2 2 2 = 96 := by
    rw [sixJSymbol_two]
    norm_num [quantumFactorial_one_units, Nat.factorial]
  have hΔ : spinTriangleCoefficient 1 1 1 1 ^ 2 = 1 / 24 := by
    rw [spinTriangleCoefficient, cpow_half_sq]
    norm_num [quantumFactorial_one_units, Nat.factorial]
  refine ⟨?_, hJ, ?_⟩
  · simp only [TetrahedralGluing.tetrahedronWeight, TetrahedralGluing.tetrahedronColoring,
      tetrahedralCoefficient, hJ]
    norm_num [racahFaceSum, racahQuadSum, quantumFactorial_one_units, Fin.prod_univ_four,
      Fin.prod_univ_three, Nat.factorial, Matrix.cons_val, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · have e0 : ((2 : ℕ) : ℚ) / 2 = 1 := by norm_num
    have e1 : ⌊(2 : ℚ) * 1⌋₊ = 2 := by norm_num
    have e2 : ⌊(2 : ℚ) * (1 + 1 + 1 + 1 + 1 + 1)⌋ = 12 := by norm_num
    have e3 : Complex.I ^ (-(12 : ℤ)) = 1 := by
      rw [zpow_neg, show (12 : ℤ) = ((4 * 3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul,
        Complex.I_pow_four, one_pow, inv_one]
    simp only [TetrahedralGluing.spinTetrahedronWeight, TetrahedralGluing.tetrahedronColoring,
      e0]
    rw [spinSixJSymbol, e1, e2, e3, hJ,
      show spinTriangleCoefficient 1 1 1 1 * spinTriangleCoefficient 1 1 1 1 *
        spinTriangleCoefficient 1 1 1 1 * spinTriangleCoefficient 1 1 1 1 =
        (spinTriangleCoefficient 1 1 1 1 ^ 2) ^ 2 by ring, hΔ]
    norm_num

/-! ### The level `r = 5`, at the root of unity `q = e^{2πi/5}` -/

/-- `√5² = 5` in `ℂ`. -/
theorem ofReal_sqrt_five_sq : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `√5 ≠ 1` in `ℂ`. -/
theorem ofReal_sqrt_five_sub_one_ne_zero : ((Real.sqrt 5 : ℝ) : ℂ) - 1 ≠ 0 := by
  intro h
  have h1 : ((Real.sqrt 5 : ℝ) : ℂ) = 1 := sub_eq_zero.1 h
  have h2 := ofReal_sqrt_five_sq
  rw [h1] at h2
  norm_num at h2

/-- The root of unity `q = e^{2πi/5}` of the level `r = 5`: its square is a primitive fifth root
of unity. -/
theorem isTuraevViroRoot_five : IsTuraevViroRoot 5 (turaevViroRoot 5) :=
  (isPrimitiveRoot_turaevViroRoot (by norm_num)).pow_of_coprime 2 (by norm_num)

/-- The unit of `ℂ` with value `e^{2πi/5}` is `turaevViroRoot 5`. -/
theorem eq_turaevViroRoot_five {q : ℂˣ}
    (hq : (q : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 5)) : q = turaevViroRoot 5 :=
  Units.ext (by
    rw [hq]
    simp [turaevViroRoot, Complex.expPrimitiveRoot])

/-- At the level `r = 5`, at the root of unity `q = e^{2πi/5}`, where `[2] = (√5 - 1)/2`,
`[3] = -[2]`, `[4] = -1` and `[5] = 0`, a face with three edges of colour `2` of the admissible
constant colouring `2` has trihedral weight `-[3][4]/[2]² = -(1 + √5)/2` and theta weight
`-1/[4]! = -(3 + √5)/2`. -/
theorem faceWeight_two_level_five {τ : Type} (g : TetrahedralGluing τ) (t : τ) (a : Fin 4)
    (q : ℂˣ) (hq : (q : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 5)) :
    g.faceWeight q (fun _ => 2) t a = ((-((1 + Real.sqrt 5) / 2) : ℝ) : ℂ) ∧
      g.thetaFaceWeight q (fun _ => 2) t a = ((-((3 + Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  obtain rfl := eq_turaevViroRoot_five hq
  have h := ofReal_sqrt_five_sq
  have h1 := ofReal_sqrt_five_sub_one_ne_zero
  constructor
  · simp only [TetrahedralGluing.faceWeight, TetrahedralGluing.tetrahedronColoring]
    rw [trihedralCoefficient, show (2 + 2 + 2) / 2 = 3 from rfl, show (2 + 2 - 2) / 2 = 1 from rfl,
      show 3 + 1 = 4 from rfl, balancedFactorial_four, balancedFactorial_one,
      balancedFactorial_two, balancedInt_turaevViroRoot_five_four,
      balancedInt_turaevViroRoot_five_three, balancedInt_turaevViroRoot_five_two]
    push_cast
    field_simp
    linear_combination h
  · simp only [TetrahedralGluing.thetaFaceWeight, TetrahedralGluing.tetrahedronColoring]
    rw [thetaSymbol, show (2 + 2 + 2) / 2 = 3 from rfl, show (2 + 2 - 2) / 2 = 1 from rfl,
      show 3 + 1 = 4 from rfl, balancedFactorial_four, balancedFactorial_one,
      balancedInt_turaevViroRoot_five_four, balancedInt_turaevViroRoot_five_three,
      balancedInt_turaevViroRoot_five_two]
    push_cast
    field_simp
    linear_combination (1 + ((Real.sqrt 5 : ℝ) : ℂ)) * h

/-- At the level `r = 5`, at `q = e^{2πi/5}`, the `6j`-symbol of six colours `2` is
`-[4]! = -(3 - √5)/2`. -/
theorem sixJSymbol_two_level_five :
    sixJSymbol (turaevViroRoot 5) 2 2 2 2 2 2 = ((-((3 - Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  rw [sixJSymbol_two, balancedFactorial_five, balancedFactorial_four,
    balancedInt_turaevViroRoot_five_five, balancedInt_turaevViroRoot_five_four,
    balancedInt_turaevViroRoot_five_three, balancedInt_turaevViroRoot_five_two]
  push_cast
  linear_combination (-(1 / 4 : ℂ)) * ofReal_sqrt_five_sq

/-- At the level `r = 5`, at the root of unity `q = e^{2πi/5}`, whose square is a primitive fifth
root of unity, a tetrahedron of the admissible constant colouring `2` has tetrahedral weight
`-[4]!/[2]⁶ = -(7 + 3√5)/2`, `6j` weight `-[4]! = -(3 - √5)/2` and Chen–Yang weight
`-1/[4]! = -(3 + √5)/2`. -/
theorem tetrahedronWeights_two_level_five {τ : Type} (g : TetrahedralGluing τ) (t : τ) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 5)) :
    IsPrimitiveRoot (q ^ 2) 5 ∧
      g.tetrahedronWeight q (fun _ => 2) t = ((-((7 + 3 * Real.sqrt 5) / 2) : ℝ) : ℂ) ∧
      g.sixJTetrahedronWeight q (fun _ => 2) t = ((-((3 - Real.sqrt 5) / 2) : ℝ) : ℂ) ∧
      g.spinTetrahedronWeight q (fun _ => 2) t = ((-((3 + Real.sqrt 5) / 2) : ℝ) : ℂ) := by
  obtain rfl := eq_turaevViroRoot_five hq
  have h := ofReal_sqrt_five_sq
  have h1 := ofReal_sqrt_five_sub_one_ne_zero
  refine ⟨isTuraevViroRoot_five, ?_, sixJSymbol_two_level_five, ?_⟩
  · simp only [TetrahedralGluing.tetrahedronWeight, TetrahedralGluing.tetrahedronColoring]
    rw [tetrahedralCoefficient, sixJSymbol_two_level_five]
    simp only [racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [show (2 + 2 + 2 + 2) / 2 - (2 + 2 + 2) / 2 = 1 from rfl, balancedFactorial_one,
      balancedFactorial_two, balancedInt_turaevViroRoot_five_two]
    push_cast
    field_simp
    linear_combination (37 - 5 * ((Real.sqrt 5 : ℝ) : ℂ) - 10 * ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 +
      18 * ((Real.sqrt 5 : ℝ) : ℂ) ^ 3 - 11 * ((Real.sqrt 5 : ℝ) : ℂ) ^ 4 +
      3 * ((Real.sqrt 5 : ℝ) : ℂ) ^ 5) * h
  · have hΔ : spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 ^ 2 =
        1 / (balancedInt (turaevViroRoot 5) 2 * balancedInt (turaevViroRoot 5) 3 *
          balancedInt (turaevViroRoot 5) 4) := by
      rw [spinTriangleCoefficient, cpow_half_sq]
      norm_num [balancedFactorial_one, balancedFactorial_four]
    rw [balancedInt_turaevViroRoot_five_four, balancedInt_turaevViroRoot_five_three,
      balancedInt_turaevViroRoot_five_two] at hΔ
    have e0 : ((2 : ℕ) : ℚ) / 2 = 1 := by norm_num
    have e1 : ⌊(2 : ℚ) * 1⌋₊ = 2 := by norm_num
    have e2 : ⌊(2 : ℚ) * (1 + 1 + 1 + 1 + 1 + 1)⌋ = 12 := by norm_num
    have e3 : Complex.I ^ (-(12 : ℤ)) = 1 := by
      rw [zpow_neg, show (12 : ℤ) = ((4 * 3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul,
        Complex.I_pow_four, one_pow, inv_one]
    simp only [TetrahedralGluing.spinTetrahedronWeight, TetrahedralGluing.tetrahedronColoring,
      e0]
    rw [spinSixJSymbol, e1, e2, e3, sixJSymbol_two_level_five,
      show spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 *
        spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 *
        spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 *
        spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 =
        (spinTriangleCoefficient (turaevViroRoot 5) 1 1 1 ^ 2) ^ 2 by ring, hΔ]
    push_cast
    field_simp
    linear_combination (9 - ((Real.sqrt 5 : ℝ) : ℂ) - ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 +
      ((Real.sqrt 5 : ℝ) : ℂ) ^ 3) * h

/-! ### The ends of an edge, and the number of edges of a triangulation -/

/-- The edge `tetrahedronEdge k l` is the edge with the ends `k` and `l`: these are the two
vertices that lie on it. -/
theorem mem_tetrahedronEdge_iff (k l : Fin 4) (h : k ≠ l) (v : Fin 4) :
    v ∈ (tetrahedronEdge k l h : Sym2 (Fin 4)) ↔ v = k ∨ v = l :=
  Sym2.mem_iff

/-- The one-tetrahedron gluing has three edges: the classes of the local edges `02`, `01` and
`23`. -/
theorem card_foldGluing_edge : Nat.card foldGluing.Edge = 3 := by
  classical
  have hsurj : ∀ e : foldGluing.Edge, e = foldGluing.edge 0 0 2 ∨ e = foldGluing.edge 0 0 1 ∨
      e = foldGluing.edge 0 2 3 := by
    intro e
    by_contra hne
    rw [not_or, not_or] at hne
    have h := congrFun (eq_foldColoring fun e' => if e' = e then 1 else 0) e
    rw [if_pos rfl, if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2.1),
      if_neg (Ne.symm hne.2.2)] at h
    induction e using Quot.ind with
    | mk x => simp [foldColoring] at h
  have hval := foldColoring_edge 0 1 2
  refine (Nat.card_eq_of_bijective
    (![foldGluing.edge 0 0 2, foldGluing.edge 0 0 1, foldGluing.edge 0 2 3] :
      Fin 3 → foldGluing.Edge) ⟨fun i j hij => ?_, fun e => ?_⟩).symm.trans (Nat.card_fin 3)
  · have h := congrArg (foldColoring 0 1 2) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; simp [hval])
  · rcases hsurj e with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The doubled tetrahedron has six edges, one for each edge of a tetrahedron. -/
theorem card_doubleGluing_edge : Nat.card doubleGluing.Edge = 6 := by
  have hbij : Function.Bijective (fun x : TetrahedronEdge =>
      (Quot.mk doubleGluing.EdgeGlued (0, x) : doubleGluing.Edge)) := by
    refine ⟨fun x y hxy => ?_, fun e => ?_⟩
    · obtain ⟨k, l, h, rfl⟩ := exists_tetrahedronEdge_eq x
      obtain ⟨k', l', h', rfl⟩ := exists_tetrahedronEdge_eq y
      exact (doubleGluing_edge_eq_iff 0 0 k l k' l' h.ne h'.ne).1 hxy
    · obtain ⟨t, k, l, h, rfl⟩ := exists_edge_eq doubleGluing e
      exact ⟨tetrahedronEdge k l h, (doubleGluing_edge_eq_iff 0 t k l k l h h).2 rfl⟩
  exact (Nat.card_eq_of_bijective _ hbij).symm.trans
    (Nat.card_eq_fintype_card.trans card_tetrahedronEdge)

/-- In the ideal triangulation of the figure-eight knot complement the local edges `01`, `12`
and `23` of the first tetrahedron are one edge, the local edges `02`, `13` and `03` are one
edge, and these two edges are different. -/
theorem figureEightGluing_edge_eq :
    figureEightGluing.edge 0 0 1 = figureEightGluing.edge 0 1 2 ∧
      figureEightGluing.edge 0 1 2 = figureEightGluing.edge 0 2 3 ∧
      figureEightGluing.edge 0 0 2 = figureEightGluing.edge 0 1 3 ∧
      figureEightGluing.edge 0 1 3 = figureEightGluing.edge 0 0 3 ∧
      figureEightGluing.edge 0 0 1 ≠ figureEightGluing.edge 0 0 2 := by
  have glue : ∀ (t t' : Fin 2) (x y : TetrahedronEdge),
      figureEightGluing.EdgeGlued (t, x) (t', y) →
      (Quot.mk figureEightGluing.EdgeGlued (t, x) : figureEightGluing.Edge) =
        Quot.mk figureEightGluing.EdgeGlued (t', y) := fun t t' x y h => Quot.sound h
  have a₁ := glue 0 1 (tetrahedronEdge 0 1) (tetrahedronEdge 1 2) ⟨2, by decide, rfl, by decide⟩
  have a₂ := glue 1 0 (tetrahedronEdge 1 2) (tetrahedronEdge 1 2) ⟨0, by decide, rfl, by decide⟩
  have a₃ := glue 0 1 (tetrahedronEdge 1 2) (tetrahedronEdge 0 3) ⟨3, by decide, rfl, by decide⟩
  have a₄ := glue 1 0 (tetrahedronEdge 0 3) (tetrahedronEdge 2 3) ⟨1, by decide, rfl, by decide⟩
  have b₁ := glue 0 1 (tetrahedronEdge 0 2) (tetrahedronEdge 0 2) ⟨1, by decide, rfl, by decide⟩
  have b₂ := glue 1 0 (tetrahedronEdge 0 2) (tetrahedronEdge 1 3) ⟨3, by decide, rfl, by decide⟩
  have b₃ := glue 0 1 (tetrahedronEdge 1 3) (tetrahedronEdge 2 3) ⟨0, by decide, rfl, by decide⟩
  have b₄ := glue 1 0 (tetrahedronEdge 2 3) (tetrahedronEdge 0 3) ⟨1, by decide, rfl, by decide⟩
  refine ⟨a₁.trans a₂, a₃.trans a₄, b₁.trans b₂, b₃.trans b₄, fun h => ?_⟩
  exact absurd (congrArg (figureEightColoring 0 1) h) (by decide)

/-- The ideal triangulation of the figure-eight knot complement by two tetrahedra has two
edges. -/
theorem card_figureEightGluing_edge : Nat.card figureEightGluing.Edge = 2 := by
  classical
  have hsurj : ∀ e : figureEightGluing.Edge, e = figureEightGluing.edge 0 0 1 ∨
      e = figureEightGluing.edge 0 0 2 := by
    intro e
    by_contra hne
    rw [not_or] at hne
    have h := congrFun (eq_figureEightColoring fun e' => if e' = e then 1 else 0) e
    rw [if_pos rfl, if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2),
      figureEightColoring_self] at h
    exact one_ne_zero h
  refine (Nat.card_eq_of_bijective
    (![figureEightGluing.edge 0 0 1, figureEightGluing.edge 0 0 2] :
      Fin 2 → figureEightGluing.Edge) ⟨fun i j hij => ?_, fun e => ?_⟩).symm.trans
    (Nat.card_fin 2)
  · fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij figureEightGluing_edge_eq.2.2.2.2 |
        exact absurd hij.symm figureEightGluing_edge_eq.2.2.2.2
  · rcases hsurj e with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end TuraevViro.ColoringSanity
