/-
The inputs of the Chern–Simons value from a certified gluing with certified orders.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellOrder
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellSign
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SymSquareValue
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.OrderCertificate

/-!
# The data of the Chern–Simons value from a gluing certificate

The Chern–Simons value of a gluing is read from an order of the vertices that the pairings keep,
the signs of the ordered tetrahedra and logarithms of the squared determinants along their edges
that agree on glued faces.  The certificates give the first two.  Where pairings take vectors to
vectors up to sign, half the principal logarithms agree on glued faces, and such logarithms always
flatten the tetrahedra.

## Main definitions

* `VolumeConjecture.Expansion.halfLogDet`: half the logarithm of a squared determinant.

## Main results

* `VolumeConjecture.Expansion.facePairs_halfLogDet`
* `VolumeConjecture.Expansion.exists_flattening_orderedVertices`
* `VolumeConjecture.Expansion.GluingData.isVertexOrder_gluing`
* `VolumeConjecture.Expansion.GluingData.cellSign_gluing`
-/

noncomputable section

open Complex Matrix
open scoped Real MatrixGroups

namespace VolumeConjecture.Expansion

open Canon (IdealGluing)
open Canon.IdealTetrahedron

/-- Half the principal logarithm of the square of the determinant of two vectors. -/
def halfLogDet (v : Fin 4 → Fin 2 → ℂ) (a b : Fin 4) : ℂ :=
  log (vecDet (v a) (v b) ^ 2) / 2

/-- It is half a logarithm of that square. -/
theorem exp_two_mul_halfLogDet {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) {a b : Fin 4}
    (hab : a ≠ b) : exp (2 * halfLogDet v a b) = vecDet (v a) (v b) ^ 2 := by
  rw [halfLogDet, mul_div_cancel₀ _ two_ne_zero, exp_log (pow_ne_zero _ (vecDet_ne_zero hv hab))]

/-- A nonzero vector is the first column of a matrix of determinant one. -/
theorem exists_matrix_firstColumn {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ g : SL(2, ℂ), g.1 0 0 = v 0 ∧ g.1 1 0 = v 1 := by
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
    exact ⟨⟨!![0, -(v 1)⁻¹; v 1, 0], by simp [det_fin_two, h1]⟩, by simp [h], by simp⟩
  · exact ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [det_fin_two, h]⟩, by simp, by simp⟩

variable {ι : Type*} {D : IdealGluing ι} {ord : ι → Equiv.Perm (Fin 4)}

/-- **The flattenings.** Logarithms of the six squared determinants flatten each ordered
tetrahedron. -/
theorem exists_flattening_orderedVertices (hD : D.IsMatched) {l : ι → Fin 4 → Fin 4 → ℂ}
    (hl : ∀ i a b, a < b → exp (2 * l i a b) =
      vecDet (orderedVertices D ord i a) (orderedVertices D ord i b) ^ 2) :
    ∃ F : ι → FlattenedBloch.Flattening, ∀ i,
      (F i).logParam 0 = l i 0 3 + l i 1 2 - l i 0 2 - l i 1 3 ∧
      (F i).logParam 1 = l i 0 2 + l i 1 3 - l i 0 1 - l i 2 3 ∧
      (F i).z.1 =
        vecDet (orderedVertices D ord i 0) (orderedVertices D ord i 3) *
            vecDet (orderedVertices D ord i 1) (orderedVertices D ord i 2) /
          (vecDet (orderedVertices D ord i 0) (orderedVertices D ord i 2) *
            vecDet (orderedVertices D ord i 1) (orderedVertices D ord i 3)) := by
  refine Classical.axiom_of_choice
    (r := fun i (F : FlattenedBloch.Flattening) => F.logParam 0 = _ ∧ F.logParam 1 = _ ∧ F.z.1 = _)
    fun i => ?_
  have hv := isIndependent_orderedVertices hD ord i
  choose h h0 h1 using fun a => exists_matrix_firstColumn (v := orderedVertices D ord i a)
    (fun e => hv.ne_zero a (by simp [e, nullForm]))
  have hd : ∀ a b, columnDet (h a) (h b) =
      vecDet (orderedVertices D ord i a) (orderedVertices D ord i b) := fun a b => by
    rw [columnDet, h0, h0, h1, h1, vecDet]
  obtain ⟨F, e0, e1, ez⟩ := exists_flattening (h := h) (l := l i)
    (fun a b hab => by rw [hd]; exact vecDet_ne_zero hv hab.ne)
    (fun a b hab => by rw [hd]; exact hl i a b hab)
  exact ⟨F, e0, e1, by rw [ez, hd, hd, hd, hd]⟩

/-- **The logarithms agree on glued faces** when the pairings take vectors to vectors up to
sign. -/
theorem facePairs_halfLogDet (h : IsVertexOrder D ord)
    (hv : ∀ i a b, b ≠ a →
      (D.pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.vertex i b =
          D.vertex (D.neighbour i a) (D.perm i a b) ∨
        (D.pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.vertex i b =
          -D.vertex (D.neighbour i a) (D.perm i a b)) (f : ι × Fin 4) :
    facePairs (halfLogDet (orderedVertices D ord f.1)) f.2 =
      facePairs (halfLogDet (orderedVertices D ord (orderedPair D ord f).1))
        (orderedPair D ord f).2 := by
  have key : ∀ k m : Fin 3,
      halfLogDet (orderedVertices D ord f.1) (f.2.succAbove k) (f.2.succAbove m) =
        halfLogDet (orderedVertices D ord (orderedPair D ord f).1)
          ((orderedPair D ord f).2.succAbove k) ((orderedPair D ord f).2.succAbove m) := by
    intro k m
    have hne : ∀ k, ord f.1 (f.2.succAbove k) ≠ ord f.1 f.2 := fun k =>
      (ord f.1).injective.ne (Fin.succAbove_ne f.2 k)
    have hw : ∀ k, D.vertex (D.neighbour f.1 (ord f.1 f.2))
        (D.perm f.1 (ord f.1 f.2) (ord f.1 (f.2.succAbove k))) =
        orderedVertices D ord (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove k) :=
      fun k => by rw [h.perm_ord_succAbove f k]; rfl
    simp only [halfLogDet, orderedVertices, Function.comp_apply] at hw ⊢
    rw [← IdealGluing.vecDet_mulVec (D.pairing f.1 (ord f.1 f.2))]
    congr 2
    rcases hv f.1 _ _ (hne k) with e | e <;> rcases hv f.1 _ _ (hne m) with e' | e' <;>
      rw [e, e', hw, hw] <;> simp [vecDet] <;> ring
  funext j
  fin_cases j <;> exact key _ _

namespace GluingData

variable {n : ℕ} {G : GluingData n} {u : ℂ} {rank : Fin n → Fin 4 → Fin 4}
  {positive : Fin n → Bool}

/-- The certified orders are kept by the pairings. -/
theorem isVertexOrder_gluing (h : G.orderTest rank positive = true) :
    IsVertexOrder (G.gluing u) fun i => (rankPerm rank i).symm :=
  fun i a b c hb hc hlt => by
    simp only [Equiv.symm_symm] at hlt ⊢
    exact (rankPerm_lt_iff h i a b c hb hc).1 hlt

/-- The certified signs: `positive` means `-1`. -/
theorem cellSign_gluing (hV : G.IsValid) (hu : G.root.IsRoot u)
    (h : G.orderTest rank positive = true) (i : Fin n) :
    cellSign (orderedVertices (G.gluing u) (fun i => (rankPerm rank i).symm) i) =
      if positive i then -1 else 1 := by
  have hs := im_crossRatio_ordered hu h i
  simp only [Function.comp_apply] at hs
  rw [cellSign_eq_neg_sign_im_crossRatio
    (isIndependent_orderedVertices (hV.isMatched hu) _ i)]
  simp only [orderedVertices, Function.comp_apply]
  split_ifs at hs ⊢ with hp
  · rw [sign_pos hs]
    decide
  · rw [sign_neg hs]
    decide

end GluingData

end VolumeConjecture.Expansion

end
