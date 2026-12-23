/-
Vertex orders of a gluing of ideal tetrahedra that agree on glued faces, and the signs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Basic
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellSign

/-!
# Ordered cells of a gluing

A vertex order of a gluing of ideal tetrahedra is compatible when every pairing keeps the order on
its face.  The ordered tetrahedra are then glued along faces with the order of their vertices, and
the signs of the two sides of every glued face are opposite.

## Main definitions

* `VolumeConjecture.Expansion.IsVertexOrder D ord`
* `VolumeConjecture.Expansion.orderedVertices D ord`, `VolumeConjecture.Expansion.orderedPair D ord`

## Main results

* `VolumeConjecture.Expansion.IsVertexOrder.involutive_orderedPair`
* `VolumeConjecture.Expansion.IsVertexOrder.sign_orderedPair`
* `VolumeConjecture.Expansion.IsVertexOrder.smul_cellPoint_face`
-/

noncomputable section

open Matrix Set
open scoped MatrixGroups

namespace VolumeConjecture.Expansion

open Canon Canon.IdealTetrahedron Canon.UpperHalfSpace3

variable {ι : Type*}

/-- A vertex order, `ord i k` the vertex of the tetrahedron `i` in position `k`, that every
pairing keeps on its face. -/
def IsVertexOrder (D : IdealGluing ι) (ord : ι → Equiv.Perm (Fin 4)) : Prop :=
  ∀ i a b c, b ≠ a → c ≠ a → (ord i).symm b < (ord i).symm c →
    (ord (D.neighbour i a)).symm (D.perm i a b) < (ord (D.neighbour i a)).symm (D.perm i a c)

/-- The vectors at the vertices of a tetrahedron in the order of the positions. -/
def orderedVertices (D : IdealGluing ι) (ord : ι → Equiv.Perm (Fin 4)) (i : ι) :
    Fin 4 → Fin 2 → ℂ :=
  D.vertex i ∘ ord i

/-- The face across a face, both named by the position of the opposite vertex. -/
def orderedPair (D : IdealGluing ι) (ord : ι → Equiv.Perm (Fin 4)) (f : ι × Fin 4) : ι × Fin 4 :=
  (D.neighbour f.1 (ord f.1 f.2),
    (ord (D.neighbour f.1 (ord f.1 f.2))).symm (D.perm f.1 (ord f.1 f.2) (ord f.1 f.2)))

/-- The ordered vectors have independent null forms. -/
theorem isIndependent_orderedVertices {D : IdealGluing ι} (hD : D.IsMatched)
    (ord : ι → Equiv.Perm (Fin 4)) (i : ι) : IsIndependent (orderedVertices D ord i) :=
  (hD.independent i).comp _ (ord i).injective

namespace IsVertexOrder

variable {D : IdealGluing ι} {ord : ι → Equiv.Perm (Fin 4)}

/-- **Across a face the positions keep their order.** -/
theorem perm_ord_succAbove (h : IsVertexOrder D ord) (f : ι × Fin 4) (l : Fin 3) :
    D.perm f.1 (ord f.1 f.2) (ord f.1 (f.2.succAbove l)) =
      ord (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove l) := by
  obtain ⟨i, k⟩ := f
  set a := ord i k
  set j := D.neighbour i a with hj
  set k' := (ord j).symm (D.perm i a a)
  have hne : ∀ l, ord i (k.succAbove l) ≠ a := fun l he =>
    Fin.succAbove_ne k l ((ord i).injective he)
  let φ : Fin 3 → Fin 4 := fun l => (ord j).symm (D.perm i a (ord i (k.succAbove l)))
  have hmono : StrictMono φ := fun l l' hl => h i a _ _ (hne l) (hne l') (by
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (Fin.strictMono_succAbove k) hl)
  have hrange : range φ = range k'.succAbove := by
    rw [Fin.range_succAbove]
    ext m
    simp only [mem_range, mem_compl_iff, mem_singleton_iff]
    refine ⟨?_, fun hm => ?_⟩
    · rintro ⟨l, rfl⟩ he
      exact hne l ((D.perm i a).injective ((ord j).symm.injective he))
    · obtain ⟨b, rfl⟩ : ∃ b, (ord j).symm (D.perm i a (ord i b)) = m :=
        ⟨(ord i).symm ((D.perm i a).symm (ord j m)), by simp⟩
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (x := b) (y := k) fun hb => hm (by rw [hb])
      exact ⟨l, rfl⟩
  have he : φ = k'.succAbove := (hmono.range_inj (Fin.strictMono_succAbove k')).1 hrange
  show D.perm i a (ord i (k.succAbove l)) = ord j (k'.succAbove l)
  rw [← congrFun he l, Equiv.apply_symm_apply]

/-- Crossing back gives the face again. -/
theorem involutive_orderedPair (hD : D.IsMatched) : Function.Involutive (orderedPair D ord) := by
  rintro ⟨i, k⟩
  have hback : ord (D.neighbour i (ord i k))
      ((ord (D.neighbour i (ord i k))).symm (D.perm i (ord i k) (ord i k))) =
      D.perm i (ord i k) (ord i k) := Equiv.apply_symm_apply _ _
  refine Prod.ext ?_ ?_
  · simp only [orderedPair, hback, hD.neighbour_neighbour]
  · simp only [orderedPair, hback, hD.neighbour_neighbour, hD.perm_neighbour,
      Equiv.symm_apply_apply]

/-- The pairing carries the null forms of a face to those of the face across it, in order. -/
theorem nullForm_pairing_succAbove (h : IsVertexOrder D ord) (hD : D.IsMatched) (f : ι × Fin 4)
    (l : Fin 3) :
    nullForm ((D.pairing f.1 (ord f.1 f.2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        orderedVertices D ord f.1 (f.2.succAbove l)) =
      nullForm (orderedVertices D ord (orderedPair D ord f).1
        ((orderedPair D ord f).2.succAbove l)) := by
  rw [orderedVertices, Function.comp_apply, hD.nullForm_pairing f.1 _ _ fun he =>
    Fin.succAbove_ne f.2 l ((ord f.1).injective he), h.perm_ord_succAbove f l]
  rfl

/-- The determinants of the two sides of a face, up to a negative factor. -/
theorem exists_cellDet_eq (h : IsVertexOrder D ord) (hD : D.IsMatched) (f : ι × Fin 4) :
    ∃ c : ℝ, c < 0 ∧ cellDet (orderedVertices D ord f.1) * (-1) ^ (f.2 : ℕ) =
      c * (cellDet (orderedVertices D ord (orderedPair D ord f).1) *
        (-1) ^ ((orderedPair D ord f).2 : ℕ)) := by
  set g := D.pairing f.1 (ord f.1 f.2)
  set v := orderedVertices D ord f.1
  set w := orderedVertices D ord (orderedPair D ord f).1 with hw
  set k := f.2
  set k' := (orderedPair D ord f).2 with hk'
  have hwi : IsIndependent w := isIndependent_orderedVertices hD ord _
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun m => formCoords
    (nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v m))
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun m => formCoords (nullForm (w m))
  set x := nullForm ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v k)
  have hx : x.IsHermitian := by
    ext a b
    simp [x, nullForm_apply, mul_comm]
  -- congruence multiplies the determinant by a positive number
  have hA : A.det = (congrMatrix (g : Matrix (Fin 2) (Fin 2) ℂ)).det * cellDet v := by
    have : A = (Matrix.of fun m => formCoords (nullForm (v m))) *
        (congrMatrix (g : Matrix (Fin 2) (Fin 2) ℂ))ᵀ := by
      refine Matrix.ext fun m q => ?_
      have hherm : (nullForm (v m)).IsHermitian := by
        ext a b
        simp [nullForm_apply, mul_comm]
      have e := congrFun (congrMatrix_mulVec (g : Matrix (Fin 2) (Fin 2) ℂ)
        (formCoords (nullForm (v m)))) q
      rw [coordForm_formCoords hherm, ← nullForm_mulVec] at e
      simp only [A, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, ← e]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [this, Matrix.det_mul, Matrix.det_transpose, mul_comm]
    rfl
  -- the new vertex has a negative coordinate opposite the face
  set c := coord w x
  have hc : c k' < 0 := by
    obtain ⟨i, m⟩ := f
    have hp : (orderedPair D ord (i, m)).1 = D.neighbour i (ord i m) := rfl
    have hopp := hD.opposite i (ord i m)
    have e : coord w x ∘ (ord (D.neighbour i (ord i m))).symm =
        coord (D.vertex (D.neighbour i (ord i m))) x := by
      have h1 := nullSum_coord hwi hx
      have h2 : nullSum (D.vertex (D.neighbour i (ord i m)))
          (coord w x ∘ (ord (D.neighbour i (ord i m))).symm) = x := by
        rw [← nullSum_comp (ord (D.neighbour i (ord i m)))]
        rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
        exact h1
      conv_rhs => rw [← h2, coord_nullSum (hD.independent _)]
    show coord w x k' < 0
    have e' := congrFun e (D.perm i (ord i m) (ord i m))
    exact (show coord w x k' = _ from e').trans_lt hopp
  have hsum : formCoords x = ∑ q, c q • B q := by
    conv_lhs => rw [← nullSum_coord hwi hx, nullSum_eq_sum]
    exact map_sum (hermitianEntries) (fun q => c q • nullForm (w q)) Finset.univ |>.trans
      (Finset.sum_congr rfl fun q _ => hermitianEntries.map_smul _ _)
  have hB : (B.updateRow k' (formCoords x)).det = c k' * B.det := by
    rw [hsum, Matrix.det_updateRow_sum, smul_eq_mul]
  have hrow : ∀ l, A (k.succAbove l) = B (k'.succAbove l) := fun l => funext fun q => by
    simp only [A, B, Matrix.of_apply]
    rw [h.nullForm_pairing_succAbove hD f l]
  have key : A.det * (-1) ^ (k : ℕ) = (B.updateRow k' (formCoords x)).det * (-1) ^ (k' : ℕ) := by
    rw [Matrix.det_succ_row A k, Matrix.det_succ_row (B.updateRow k' (formCoords x)) k',
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hsub : A.submatrix k.succAbove q.succAbove =
        (B.updateRow k' (formCoords x)).submatrix k'.succAbove q.succAbove :=
      Matrix.ext fun l r => by
        simp [Matrix.submatrix_apply, Fin.succAbove_ne, hrow]
    rw [hsub, Matrix.updateRow_self, show A k q = formCoords x q from rfl]
    have h1 : ((-1 : ℝ) ^ (k : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have h2 : ((-1 : ℝ) ^ (k' : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [pow_add, pow_add]
    linear_combination ((-1 : ℝ) ^ (q : ℕ) * formCoords x q *
      ((B.updateRow k' (formCoords x)).submatrix k'.succAbove q.succAbove).det) * (h1 - h2)
  rw [hA, hB] at key
  refine ⟨c k' / (congrMatrix (g : Matrix (Fin 2) (Fin 2) ℂ)).det,
    div_neg_of_neg_of_pos hc (det_congrMatrix_pos g), ?_⟩
  have hne := (det_congrMatrix_pos g).ne'
  rw [show cellDet w = B.det from rfl]
  field_simp
  linear_combination key

/-- **The signs of the two sides of a face are opposite.** -/
theorem sign_orderedPair (h : IsVertexOrder D ord) (hD : D.IsMatched) (f : ι × Fin 4) :
    cellSign (orderedVertices D ord (orderedPair D ord f).1) *
        (-1) ^ ((orderedPair D ord f).2 : ℕ) =
      -(cellSign (orderedVertices D ord f.1) * (-1) ^ (f.2 : ℕ)) := by
  obtain ⟨c, hc, he⟩ := h.exists_cellDet_eq hD f
  set v := orderedVertices D ord f.1
  set w := orderedVertices D ord (orderedPair D ord f).1
  have hd : cellDet w ≠ 0 := cellDet_ne_zero (isIndependent_orderedVertices hD ord _)
  rcases neg_one_pow_eq_or ℤ (f.2 : ℕ) with hp | hp <;>
    rcases neg_one_pow_eq_or ℤ ((orderedPair D ord f).2 : ℕ) with hq | hq <;>
    have hp' := congrArg (Int.cast : ℤ → ℝ) hp <;>
    have hq' := congrArg (Int.cast : ℤ → ℝ) hq <;>
    push_cast at hp' hq' <;> rw [hp', hq'] at he <;> rw [hp, hq] <;>
    simp only [cellSign] <;> split_ifs with hvp hwp <;>
    first | (norm_num; done) |
      (exfalso; rcases hd.lt_or_gt with hw | hw <;> nlinarith)

/-- **A pairing carries a face of a tetrahedron to the face across it, point by point.** -/
theorem smul_cellPoint_face (h : IsVertexOrder D ord) (hD : D.IsMatched) (f : ι × Fin 4)
    (u : Fin 3 → ℝ) (hu : f.2.insertNth 0 u ∈ weightSimplex) :
    D.pairing f.1 (ord f.1 f.2) • cellPoint (orderedVertices D ord f.1) (f.2.insertNth 0 u) =
      cellPoint (orderedVertices D ord (orderedPair D ord f).1)
        ((orderedPair D ord f).2.insertNth 0 u) := by
  obtain ⟨h1, h2⟩ := nullSum_pos_of_mem (isIndependent_orderedVertices hD ord f.1) hu
  rw [cellPoint, ← formPoint_congr _ (isHermitian_nullSum _ _) h1 h2, ← nullSum_mulVec, cellPoint]
  congr 1
  rw [nullSum_eq_sum, nullSum_eq_sum, Fin.sum_univ_succAbove _ f.2,
    Fin.sum_univ_succAbove _ (orderedPair D ord f).2]
  simp only [Fin.insertNth_apply_same, zero_smul, Fin.insertNth_apply_succAbove,
    h.nullForm_pairing_succAbove hD f]

end IsVertexOrder

end VolumeConjecture.Expansion

end
