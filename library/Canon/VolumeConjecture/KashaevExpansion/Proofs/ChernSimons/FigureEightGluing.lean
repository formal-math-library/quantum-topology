import Canon.Lemmas.StateIntegral.Volume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellOrder
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellSign
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SymSquareValue
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Rogers
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The flattened tetrahedra of the figure-eight knot

The two regular ideal tetrahedra of the figure-eight knot over `ℤ[u]`, `u = exp (πi/3)`, with the
vectors at their cusps multiplied by powers of `u` so that every pairing carries vectors to vectors
up to sign, and with an order of the vertices that agrees across the faces.  The logarithms of the
squared determinants along the edges give the flattenings `(ū; 1, -1)` and `(u; -1, 1)`; the signed
sum of their Rogers dilogarithms is `i` times the volume of the complement, so the Chern–Simons
invariant is zero.

## Main definitions

* `VolumeConjecture.Expansion.FourOne.gluingData`: the two tetrahedra.
* `VolumeConjecture.Expansion.FourOne.flattening`: their flattenings.

## Main results

* `VolumeConjecture.Expansion.FourOne.isVertexOrder`,
  `VolumeConjecture.Expansion.FourOne.cellSign_orderedVertices`: the order and the signs.
* `VolumeConjecture.Expansion.FourOne.logParam_flattening`: the flattenings are those of the edge
  logarithms.
* `VolumeConjecture.Expansion.FourOne.sum_rogersTerm`: the value.
-/

noncomputable section

open Matrix Complex
open scoped Real MatrixGroups

namespace VolumeConjecture.Expansion.FourOne

open Canon Canon.UpperHalfSpace3 Canon.IdealTetrahedron

/-- The root `exp (πi/3)` of `u ^ 2 = u - 1` and its ball. -/
def rootData : RootData where
  rel := [-1, 1]
  prec := 100
  centre := (633825300114114700748351602688, 1097817622920238380819884895107)
  radius := 2 ^ 60

/-- The two tetrahedra with their pairings and edges. -/
def gluingData : GluingData 2 where
  root := rootData
  vertex :=
    ![![([1], []), ([], [0, 1]), ([0, 1], [0, 1]), ([-1], [-1, 1])],
      ![([1], []), ([], [0, 1]), ([-1], [-1, 1]), ([0, -1], [-1, 1])]]
  neighbour := ![![1, 1, 1, 1], ![0, 0, 0, 0]]
  across :=
    ![![![1, 3, 0, 2], ![0, 2, 1, 3], ![0, 1, 3, 2], ![2, 3, 1, 0]],
      ![![3, 2, 0, 1], ![2, 0, 3, 1], ![0, 2, 1, 3], ![0, 1, 3, 2]]]
  pairing :=
    let A : MatrixData := ⟨1, [2, -1], [-1], [0, -1], [0, 1]⟩
    let T : MatrixData := ⟨1, [1], [-1], [], [1]⟩
    let M : MatrixData := ⟨1, [1], [-1], [1, -1], [0, 1]⟩
    let I := MatrixData.one
    ![![A, T, I, M], ![M.adj, A.adj, T.adj, I]]
  cycles := [(0, 0, 1, 6), (0, 0, 3, 6)]
  shapeEdge := ![(0, 1), (0, 1)]

/-- The data pass the tests. -/
theorem gluingData_isValid : gluingData.IsValid where
  table := by decide +kernel
  det := by decide +kernel
  vertex := by decide +kernel
  flat := by decide +kernel
  opposite := by decide +kernel
  cycles := by decide +kernel
  pairing := by decide +kernel
  shape := by decide +kernel

/-- A root in the ball is `exp (πi/3)`. -/
theorem eq_exp_of_isRoot {u : ℂ} (hu : rootData.IsRoot u) : u = exp (π * I / 3) := by
  have h := hu.rel_eq
  simp only [rootData, List.length_cons, List.length_nil, coeffValue_cons, coeffValue_nil,
    mul_zero, add_zero, Int.cast_neg, Int.cast_one, mul_one] at h
  have hi : 0 < u.im := hu.mem.im_pos (by decide +kernel)
  have e1 := congrArg re h
  have e2 := congrArg im h
  simp [sq, mul_re, mul_im] at e1 e2
  have hre : u.re = 1 / 2 := by nlinarith
  have him : u.im = Real.sqrt 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring]
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, Real.cos_pi_div_three, hre]
  · rw [exp_ofReal_mul_I_im, Real.sin_pi_div_three, him]

/-- The root of the data. -/
theorem isRoot_exp : gluingData.root.IsRoot (exp (π * I / 3)) := by
  obtain ⟨u, hu⟩ := RootData.exists_isRoot (R := rootData) (by decide +kernel)
  exact eq_exp_of_isRoot hu ▸ hu

/-- The gluing. -/
abbrev gluing : IdealGluing (Fin 2) :=
  gluingData.gluing (exp (π * I / 3))

theorem isMatched : gluing.IsMatched :=
  gluingData_isValid.isMatched isRoot_exp

theorem isGauge : gluing.IsGauge gluing.pairingIsometry :=
  gluingData_isValid.isGauge isRoot_exp

/-- The pairings take vectors to vectors up to sign. -/
theorem mulVec_vertex (i : Fin 2) (a b : Fin 4) (hb : b ≠ a) :
    (gluing.pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ gluing.vertex i b =
        gluing.vertex (gluing.neighbour i a) (gluing.perm i a b) ∨
      (gluing.pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ gluing.vertex i b =
        -gluing.vertex (gluing.neighbour i a) (gluing.perm i a b) :=
  gluingData_isValid.mulVec_vertex isRoot_exp i a b hb

/-- The ranks of the vertices. -/
def rank : Fin 2 → Fin 4 → Fin 4 :=
  ![![0, 3, 1, 2], ![0, 2, 1, 3]]

/-- The vertex in each position. -/
abbrev ord (i : Fin 2) : Equiv.Perm (Fin 4) :=
  (GluingData.rankPerm rank i).symm

/-- The orders agree on glued faces; the first ordered tetrahedron is positive. -/
theorem orderTest : gluingData.orderTest rank ![true, false] = true := by
  decide +kernel

/-- The orders agree across the faces. -/
theorem isVertexOrder : IsVertexOrder gluing ord := fun i a b c hb hc h => by
  simp only [Equiv.symm_symm] at h ⊢
  exact (GluingData.rankPerm_lt_iff orderTest i a b c hb hc).1 h

/-- The signs of the ordered tetrahedra. -/
theorem cellSign_orderedVertices (i : Fin 2) :
    cellSign (orderedVertices gluing ord i) = ![-1, 1] i := by
  have h := GluingData.im_crossRatio_ordered isRoot_exp orderTest i
  rw [cellSign_eq_neg_sign_im_crossRatio (isIndependent_orderedVertices isMatched ord i)]
  fin_cases i
  · rw [sign_pos (by simpa [orderedVertices] using h)]
    rfl
  · rw [sign_neg (by simpa [orderedVertices] using h)]
    rfl

/-- The logarithm along an edge: half that of the squared determinant of the two vectors. -/
def edgeLog (v : Fin 4 → Fin 2 → ℂ) (a b : Fin 4) : ℂ :=
  log (vecDet (v a) (v b) ^ 2) / 2

/-- Two vertices of an ordered tetrahedron have determinant a sixth root of one. -/
theorem eltDet_table : ∀ (i : Fin 2) (a b : Fin 4), a < b →
    (RootData.eqElt (rootData.mulElt
        (gluingData.eltDet (gluingData.vertex i (ord i a)) (gluingData.vertex i (ord i b)))
        (gluingData.eltDet (gluingData.vertex i (ord i a)) (gluingData.vertex i (ord i b))))
      (if (i = 0 ↔ ((a = 0 ∧ b ≠ 2) ∨ (a = 2 ∧ b = 3))) then [-1, 1] else [0, -1])) = true := by
  decide +kernel

/-- The edge logarithms are `± πi/3`. -/
theorem edgeLog_orderedVertices (i : Fin 2) (a b : Fin 4) (hab : a < b) :
    edgeLog (orderedVertices gluing ord i) a b =
      if (i = 0 ↔ ((a = 0 ∧ b ≠ 2) ∨ (a = 2 ∧ b = 3))) then π * I / 3 else -(π * I / 3) := by
  have h := RootData.coeffValue_eq_of_eqElt (u := exp (π * I / 3)) (eltDet_table i a b hab)
  simp only [show rootData = gluingData.root from rfl, isRoot_exp.coeffValue_mulElt,
    ← GluingData.vecDet_vectorValue isRoot_exp] at h
  have hu : exp (π * I / 3) ^ 2 = exp (π * I / 3) - 1 := by
    have := isRoot_exp.rel_eq
    simp [gluingData, rootData] at this
    linear_combination this
  have hsq : exp (2 * π * I / 3) = exp (π * I / 3) - 1 := by
    rw [← hu, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hneg : exp (-(2 * π * I / 3)) = -exp (π * I / 3) := by
    rw [← mul_neg_one (exp _), ← exp_pi_mul_I, ← exp_add]
    rw [show (π : ℂ) * I / 3 + π * I = -(2 * π * I / 3) + 2 * π * I by ring, exp_add,
      exp_two_pi_mul_I, mul_one]
  have hb : ∀ t : ℝ, |t| < π → log (exp ((t : ℂ) * I)) = (t : ℂ) * I := fun t ht =>
    log_exp (by simpa using (abs_lt.1 ht).1) (by simpa using (abs_lt.1 ht).2.le)
  rw [edgeLog, sq, orderedVertices, Function.comp_apply, Function.comp_apply,
    show gluing.vertex i = fun k => GluingData.vectorValue _ (gluingData.vertex i k) from rfl]
  simp only [h]
  have hπ := Real.pi_pos
  split_ifs
  · rw [show coeffValue (exp (π * I / 3)) [-1, 1] = exp ((2 * π / 3 : ℝ) * I) by
      push_cast
      rw [show (2 * (π : ℂ) / 3) * I = 2 * π * I / 3 by ring, hsq]
      simp
      ring, hb _ (by rw [abs_lt]; constructor <;> linarith)]
    push_cast
    ring
  · rw [show coeffValue (exp (π * I / 3)) [0, -1] = exp ((-(2 * π / 3) : ℝ) * I) by
      push_cast
      rw [show (-(2 * (π : ℂ) / 3)) * I = -(2 * π * I / 3) by ring, hneg]
      simp, hb _ (by rw [abs_lt]; constructor <;> linarith)]
    push_cast
    ring

/-- The determinants along the edges are not zero. -/
theorem vecDet_orderedVertices_ne_zero (i : Fin 2) (a b : Fin 4) (hab : a < b) :
    vecDet (orderedVertices gluing ord i a) (orderedVertices gluing ord i b) ≠ 0 := fun h0 => by
  have h := edgeLog_orderedVertices i a b hab
  rw [edgeLog, h0] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  split_ifs at h <;> simp [hπ, eq_comm (a := (0 : ℂ))] at h

/-- The edge logarithms are logarithms of the squared determinants. -/
theorem exp_two_mul_edgeLog (i : Fin 2) (a b : Fin 4) (hab : a < b) :
    exp (2 * edgeLog (orderedVertices gluing ord i) a b) =
      (orderedVertices gluing ord i a 0 * orderedVertices gluing ord i b 1 -
        orderedVertices gluing ord i a 1 * orderedVertices gluing ord i b 0) ^ 2 := by
  rw [edgeLog, mul_div_cancel₀ _ two_ne_zero,
    exp_log (pow_ne_zero 2 (vecDet_orderedVertices_ne_zero i a b hab))]
  rfl

/-- A pairing carries an ordered face to the ordered face across it, up to signs. -/
theorem mulVec_orderedVertices (f : Fin 2 × Fin 4) (l : Fin 3) :
    (gluing.pairing f.1 (ord f.1 f.2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          orderedVertices gluing ord f.1 (f.2.succAbove l) =
        orderedVertices gluing ord (orderedPair gluing ord f).1
          ((orderedPair gluing ord f).2.succAbove l) ∨
      (gluing.pairing f.1 (ord f.1 f.2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          orderedVertices gluing ord f.1 (f.2.succAbove l) =
        -orderedVertices gluing ord (orderedPair gluing ord f).1
          ((orderedPair gluing ord f).2.succAbove l) := by
  have h := mulVec_vertex f.1 (ord f.1 f.2) (ord f.1 (f.2.succAbove l)) fun he =>
    Fin.succAbove_ne f.2 l ((ord f.1).injective he)
  rwa [isVertexOrder.perm_ord_succAbove f l] at h

/-- The edge logarithms agree on glued faces. -/
theorem facePairs_edgeLog (f : Fin 2 × Fin 4) :
    facePairs (edgeLog (orderedVertices gluing ord f.1)) f.2 =
      facePairs (edgeLog (orderedVertices gluing ord (orderedPair gluing ord f).1))
        (orderedPair gluing ord f).2 := by
  have key : ∀ l l', edgeLog (orderedVertices gluing ord f.1) (f.2.succAbove l)
      (f.2.succAbove l') = edgeLog (orderedVertices gluing ord (orderedPair gluing ord f).1)
        ((orderedPair gluing ord f).2.succAbove l)
        ((orderedPair gluing ord f).2.succAbove l') := fun l l' => by
    have e := (gluing.pairing f.1 (ord f.1 f.2)).det_coe
    rw [Matrix.det_fin_two] at e
    have hdet : ∀ x y : Fin 2 → ℂ, vecDet
        ((gluing.pairing f.1 (ord f.1 f.2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)
        ((gluing.pairing f.1 (ord f.1 f.2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y) = vecDet x y := by
      intro x y
      simp only [vecDet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (x 0 * y 1 - x 1 * y 0) * e
    rw [edgeLog, edgeLog, ← hdet (orderedVertices gluing ord f.1 (f.2.succAbove l))]
    rcases mulVec_orderedVertices f l with h | h <;>
      rcases mulVec_orderedVertices f l' with h' | h' <;>
      rw [h, h'] <;> simp [vecDet] <;> ring_nf
  funext i
  fin_cases i <;> exact key _ _

/-- The two shapes are each one minus the other. -/
theorem one_sub_exp : 1 - exp (π * I / 3) = exp (-(π * I / 3)) := by
  rw [one_sub_exp_pi_div_three_mul_I]
  ring_nf

/-- The two shapes are each one minus the other. -/
theorem one_sub_exp_neg : 1 - exp (-(π * I / 3)) = exp (π * I / 3) := by
  linear_combination one_sub_exp

/-- The principal logarithms of the two shapes. -/
theorem log_shape : log (exp (π * I / 3)) = π * I / 3 ∧
    log (exp (-(π * I / 3))) = -(π * I / 3) := by
  have hπ := Real.pi_pos
  constructor <;> rw [log_exp] <;> simp <;> linarith

/-- Neither shape is one. -/
theorem shape_ne_one : exp (π * I / 3) ≠ 1 ∧ exp (-(π * I / 3)) ≠ 1 := by
  refine ⟨fun h => exp_ne_zero (-(π * I / 3)) ?_, fun h => exp_ne_zero (π * I / 3) ?_⟩
  · rw [← one_sub_exp, h, sub_self]
  · rw [← one_sub_exp_neg, h, sub_self]

/-- The flattenings `(ū; 1, -1)` and `(u; -1, 1)` of the two tetrahedra. -/
def flattening : Fin 2 → FlattenedBloch.Flattening :=
  ![⟨⟨exp (-(π * I / 3)), exp_ne_zero _, shape_ne_one.2⟩, 1, -1⟩,
    ⟨⟨exp (π * I / 3), exp_ne_zero _, shape_ne_one.1⟩, -1, 1⟩]

/-- The parameters of the flattenings are the combinations of the edge logarithms. -/
theorem logParam_flattening (i : Fin 2) :
    let l := edgeLog (orderedVertices gluing ord i)
    (flattening i).logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧
      (flattening i).logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3 := by
  intro l
  simp only [l]
  rw [edgeLog_orderedVertices i 0 3 (by decide), edgeLog_orderedVertices i 1 2 (by decide),
    edgeLog_orderedVertices i 0 2 (by decide), edgeLog_orderedVertices i 1 3 (by decide),
    edgeLog_orderedVertices i 0 1 (by decide), edgeLog_orderedVertices i 2 3 (by decide)]
  obtain ⟨hp, hm⟩ := log_shape
  fin_cases i <;>
    simp [FlattenedBloch.Flattening.logParam, flattening, one_sub_exp,
      one_sub_exp_neg, hp, hm] <;>
    constructor <;> ring

/-- The signed sum of the Rogers dilogarithms of the flattenings is `i` times the volume of the
complement. -/
theorem sum_rogersTerm :
    ∑ i, (cellSign (orderedVertices gluing ord i) : ℂ) * rogersTerm (flattening i) =
      (Hyperbolic.figureEightVolume 0 : ℝ) * I := by
  obtain ⟨hp, hm⟩ := log_shape
  have hmem : exp (π * I / 3) ∈ slitPlane ∧ 1 - exp (π * I / 3) ∈ slitPlane := by
    have hi : (exp (π * I / 3)).im = Real.sqrt 3 / 2 := by
      rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im,
        Real.sin_pi_div_three]
    exact ⟨mem_slitPlane_iff.2 (.inr (by rw [hi]; positivity)),
      mem_slitPlane_iff.2 (.inr (by simp [hi]))⟩
  have hd := dilog_conj hmem.2
  rw [← exp_conj] at hd
  have e : starRingEnd ℂ (π * I / 3) = -(π * I / 3) := by simp [map_ofNat, neg_div]
  rw [e] at hd
  simp [Fin.sum_univ_two, cellSign_orderedVertices, rogersTerm, flattening, one_sub_exp,
    one_sub_exp_neg, hp, hm, hd]
  rw [← two_mul_im_dilog_eq_figureEightVolume]
  have := Complex.sub_conj (dilog (exp (π * I / 3)))
  push_cast at this ⊢
  linear_combination this

end VolumeConjecture.Expansion.FourOne

end
