/-
The exterior of a fundamental shadow link as a union of truncated octahedra.
-/
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.Topology.FundamentalShadowLink.Fibres

/-!
# The exterior from truncated octahedra

The octahedron spanned by the middles of the six edges of a tetrahedron is the part
`q n ≤ 1/2` of the tetrahedron, in barycentric coordinates: the triangle `q i = 1/2` lies at the
corner `i`, the triangle `q k = 0` on the face opposite to `k`, and the vertex on the edge from
`i` to `j` is cut off along `q i + q j = 5/6`.  Two such cells for each vertex, glued as the
blocks are, make a compact model of the exterior of the link; its boundary is the image of the
cuts.

## Main definitions

* `FundamentalShadowLink.OctCell`, `FundamentalShadowLink.CellSpace`,
  `FundamentalShadowLink.cellBoundary`.

## Main results

* `FundamentalShadowLink.mk_cell_eq_iff`: the fibres.
* `FundamentalShadowLink.t2Space_cellSpace`, `compactSpace_cellSpace`.
-/

noncomputable section

open Set Topology

namespace FundamentalShadowLink

/-- The octahedron on the middles of the edges of a tetrahedron, cut off at its six vertices. -/
def OctCell : Type :=
  {q : Fin 4 → ℝ // ((∀ n, 0 ≤ q n ∧ q n ≤ 1 / 2) ∧ ∀ i j, i ≠ j → q i + q j ≤ 5 / 6) ∧
    ∑ n, q n = 1}

instance : TopologicalSpace OctCell := inferInstanceAs (TopologicalSpace (Subtype _))

instance : T2Space OctCell := inferInstanceAs (T2Space (Subtype _))

instance : CompactSpace OctCell := by
  have hc : IsClosed {q : Fin 4 → ℝ | ((∀ n, 0 ≤ q n ∧ q n ≤ 1 / 2) ∧
      ∀ i j, i ≠ j → q i + q j ≤ 5 / 6) ∧ ∑ n, q n = 1} := by
    simp only [ofPred_and, ofPred_forall]
    exact ((isClosed_iInter fun n => (isClosed_le continuous_const (continuous_apply n)).inter
      (isClosed_le (continuous_apply n) continuous_const)).inter (isClosed_iInter fun i =>
        isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le ((continuous_apply i).add (continuous_apply j)) continuous_const)).inter
      (isClosed_eq (continuous_finsetSum _ fun n _ => continuous_apply n) continuous_const)
  exact isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ : Fin 4 =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).of_isClosed_subset hc fun q hq n _ => hq.1.1 n)

theorem OctCell.continuous_coord (n : Fin 4) : Continuous fun q : OctCell => q.1 n :=
  (continuous_apply n).comp continuous_subtype_val

/-- The other coordinates at a face of a corner. -/
theorem OctCell.eq_of_eq_half (q : OctCell) {i j : Fin 4} (hi : q.1 i = 1 / 2)
    (hj : q.1 j = 1 / 2) : i = j := by
  by_contra h
  have := q.2.1.2 i j h
  rw [hi, hj] at this
  norm_num at this

/-- Two different coordinates add up to at least `1/6`. -/
theorem OctCell.sixth_le_add (q : OctCell) {k l : Fin 4} (h : k ≠ l) :
    1 / 6 ≤ q.1 k + q.1 l := by
  obtain ⟨i, j, hij, hi⟩ : ∃ i j : Fin 4, i ≠ j ∧
      ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
    revert h; clear q; revert k l; decide
  have hs := q.2.2
  have hne : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
    revert hij hi h; clear hs q; revert i j k l; decide
  rw [show (∑ n, q.1 n) = ∑ n ∈ ({i, j, k, l} : Finset (Fin 4)), q.1 n by rw [hi],
    Finset.sum_insert (by simp [hij, hne]), Finset.sum_insert (by simp [hne]),
    Finset.sum_pair h] at hs
  linarith [q.2.1.2 i j hij]

/-- The cell with the coordinates permuted. -/
def permCell (σ : Equiv.Perm (Fin 4)) (q : OctCell) : OctCell :=
  ⟨fun j => q.1 (σ.symm j),
    ⟨fun _ => q.2.1.1 _, fun _ _ h => q.2.1.2 _ _ (σ.symm.injective.ne h)⟩,
    (Equiv.sum_comp σ.symm q.1).trans q.2.2⟩

theorem continuous_permCell (σ : Equiv.Perm (Fin 4)) : Continuous (permCell σ) :=
  Continuous.subtype_mk (continuous_pi fun _ => OctCell.continuous_coord _) _

theorem permCell_symm_apply (σ : Equiv.Perm (Fin 4)) (q : OctCell) (i : Fin 4) :
    (permCell σ q).1 (σ i) = q.1 i :=
  congrArg q.1 (σ.symm_apply_apply i)

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- Equal up to the layer on a hexagon. -/
def SameCellPoint (x y : Fin g × OctCell × Bool) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ (x.2.2 = y.2.2 ∨ ∃ k, x.2.1.1 k = 0)

/-- The point glued to a point of the face at the corner `i`. -/
def acrossCell (x : Fin g × OctCell × Bool) (i : Fin 4) : Fin g × OctCell × Bool :=
  ((D.partner (x.1, i)).1, permCell (D.gluing (x.1, i)) x.2.1, D.flipLayer (x.1, i) x.2.2)

/-- The identifications of the cells: the two layers agree on the hexagons, and the face at an
end goes to the face at its partner. -/
def CellGlued (x y : Fin g × OctCell × Bool) : Prop :=
  SameCellPoint x y ∨ ∃ i, x.2.1.1 i = 1 / 2 ∧ y = D.acrossCell x i

/-- The compact model of the exterior of the link. -/
def CellSpace : Type := Quot D.CellGlued

instance : TopologicalSpace D.CellSpace := inferInstanceAs (TopologicalSpace (Quot _))

/-- The class of a point of a cell. -/
def cellMk (x : Fin g × OctCell × Bool) : D.CellSpace := Quot.mk _ x

/-- The image of the cuts at the vertices of the octahedra. -/
def cellBoundary : Set D.CellSpace :=
  D.cellMk '' {x | ∃ i j, i ≠ j ∧ x.2.1.1 i + x.2.1.1 j = 5 / 6}

/-- Equal up to the layer on a hexagon and one gluing. -/
def SameCellFibre (x y : Fin g × OctCell × Bool) : Prop :=
  SameCellPoint x y ∨ ∃ i, x.2.1.1 i = 1 / 2 ∧ SameCellPoint (D.acrossCell x i) y

variable {D} {x y z : Fin g × OctCell × Bool}

theorem SameCellPoint.symm (h : SameCellPoint x y) : SameCellPoint y x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.imp Eq.symm fun ⟨i, hi⟩ => ⟨i, h.2.1 ▸ hi⟩⟩

theorem SameCellPoint.trans (h : SameCellPoint x y) (h' : SameCellPoint y z) :
    SameCellPoint x z := by
  refine ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, ?_⟩
  rcases h.2.2 with e | e
  · exact h'.2.2.imp e.trans fun ⟨i, hi⟩ => ⟨i, h.2.1.symm ▸ hi⟩
  · exact Or.inr e

variable (D)

theorem sameCellPoint_acrossCell (h : SameCellPoint x y) (i : Fin 4) :
    SameCellPoint (D.acrossCell x i) (D.acrossCell y i) := by
  obtain ⟨v, q, b⟩ := x
  obtain ⟨w, r, c⟩ := y
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2
  refine ⟨rfl, rfl, h3.imp (fun e => by rw [e]) fun ⟨j, hj⟩ => ⟨D.gluing (v, i) j, ?_⟩⟩
  simpa [acrossCell, permCell] using hj

/-- Gluing twice returns. -/
theorem acrossCell_acrossCell (x : Fin g × OctCell × Bool) (i : Fin 4) :
    D.acrossCell (D.acrossCell x i) (D.gluing (x.1, i) i) = x := by
  have h1 : D.gluing (x.1, i) i = (D.partner (x.1, i)).2 := D.gluing_apply (x.1, i)
  have h2 : D.partner ((D.partner (x.1, i)).1, (D.partner (x.1, i)).2) = (x.1, i) :=
    D.partner_partner _
  have h3 : D.gluing ((D.partner (x.1, i)).1, (D.partner (x.1, i)).2) = (D.gluing (x.1, i))⁻¹ :=
    D.gluing_partner _
  obtain ⟨v, q, b⟩ := x
  simp only [acrossCell] at *
  rw [h1]
  have h4 : (D.partner ((D.partner (v, i)).1, (D.partner (v, i)).2)).1 = v := by rw [h2]
  refine Prod.ext h4 (Prod.ext (Subtype.ext (funext fun j => ?_)) ?_)
  · show q.1 ((D.gluing (v, i)).symm ((D.gluing ((D.partner (v, i)).1, _)).symm j)) = q.1 j
    rw [h3, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply]
  · show D.flipLayer _ (D.flipLayer _ b) = b
    simp only [flipLayer, h3, Equiv.Perm.sign_inv]
    split_ifs <;> simp

theorem acrossCell_apply_gluing {i : Fin 4} (hi : x.2.1.1 i = 1 / 2) :
    (D.acrossCell x i).2.1.1 (D.gluing (x.1, i) i) = 1 / 2 :=
  (permCell_symm_apply _ _ i).trans hi

/-- The fibre relation is an equivalence. -/
theorem equivalence_sameCellFibre : Equivalence D.SameCellFibre := by
  have hsymm : ∀ {x y}, D.SameCellFibre x y → D.SameCellFibre y x := by
    rintro x y (h | ⟨i, hi, h⟩)
    · exact Or.inl h.symm
    · refine Or.inr ⟨D.gluing (x.1, i) i, ?_, ?_⟩
      · rw [← h.2.1]; exact D.acrossCell_apply_gluing hi
      · have := D.sameCellPoint_acrossCell h.symm (D.gluing (x.1, i) i)
        rwa [D.acrossCell_acrossCell] at this
  refine ⟨fun x => Or.inl ⟨rfl, rfl, Or.inl rfl⟩, hsymm, fun {x y z} h h' => ?_⟩
  rcases h with h | ⟨i, hi, h⟩
  · rcases h' with h' | ⟨j, hj, h'⟩
    · exact Or.inl (h.trans h')
    · exact Or.inr ⟨j, h.2.1 ▸ hj, (D.sameCellPoint_acrossCell h j).trans h'⟩
  · rcases h' with h' | ⟨j, hj, h'⟩
    · exact Or.inr ⟨i, hi, h.trans h'⟩
    · have hj' : j = D.gluing (x.1, i) i :=
        OctCell.eq_of_eq_half _ (h.2.1 ▸ hj) (D.acrossCell_apply_gluing hi)
      subst hj'
      have h2 := D.sameCellPoint_acrossCell h (D.gluing (x.1, i) i)
      rw [D.acrossCell_acrossCell] at h2
      exact Or.inl (h2.trans h')

/-- **The fibres** of the cells. -/
theorem mk_cell_eq_iff : D.cellMk x = D.cellMk y ↔ D.SameCellFibre x y := by
  constructor
  · intro h
    refine (D.equivalence_sameCellFibre.eqvGen_iff).1
      (Relation.EqvGen.mono ?_ _ _ (Quot.eqvGen_exact h))
    rintro x y (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, rfl, rfl, Or.inl rfl⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact Quot.sound (Or.inl h)
    · exact (Quot.sound (r := D.CellGlued) (b := D.acrossCell x i) (Or.inr ⟨i, hi, rfl⟩)).trans
        (Quot.sound (Or.inl h))

theorem continuous_cellMk : Continuous D.cellMk :=
  continuous_quot_mk

theorem isQuotientMap_cellMk : IsQuotientMap D.cellMk :=
  isQuotientMap_quot_mk

theorem continuous_acrossCell (i : Fin 4) : Continuous fun x => D.acrossCell x i := by
  refine continuous_prod_of_discrete_left.2 fun v => ?_
  have h1 : Continuous fun y : OctCell × Bool => permCell (D.gluing (v, i)) y.1 :=
    (continuous_permCell _).comp continuous_fst
  have h2 : Continuous fun y : OctCell × Bool => D.flipLayer (v, i) y.2 :=
    (continuous_of_discreteTopology (f := D.flipLayer (v, i))).comp continuous_snd
  have h0 : Continuous fun _ : OctCell × Bool => (D.partner (v, i)).1 := continuous_const
  exact h0.prodMk (h1.prodMk h2)

/-- The model of the exterior is Hausdorff. -/
theorem t2Space_cellSpace : T2Space D.CellSpace := by
  refine D.isQuotientMap_cellMk.t2Space_of_isClosed_ker ?_
  have hx : ∀ n, Continuous fun p : (Fin g × OctCell × Bool) × Fin g × OctCell × Bool =>
      p.1.2.1.1 n := fun n =>
    (OctCell.continuous_coord n).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have hsame : IsClosed {p : (Fin g × OctCell × Bool) × Fin g × OctCell × Bool |
      SameCellPoint p.1 p.2} := by
    simp only [SameCellPoint, ofPred_and, ofPred_or, ofPred_exists]
    exact (isClosed_eq (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd)).inter
      ((isClosed_eq (continuous_fst.comp (continuous_snd.comp continuous_fst))
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter
        ((isClosed_eq (continuous_snd.comp (continuous_snd.comp continuous_fst))
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).union
          (isClosed_iUnion_of_finite fun k => isClosed_eq (hx k) continuous_const)))
  simp only [D.mk_cell_eq_iff, SameCellFibre, ofPred_or, ofPred_exists, ofPred_and]
  exact hsame.union (isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (hx i) continuous_const).inter
      (hsame.preimage (((D.continuous_acrossCell i).comp continuous_fst).prodMk continuous_snd)))

/-- The model of the exterior is compact. -/
theorem compactSpace_cellSpace : CompactSpace D.CellSpace :=
  inferInstanceAs (CompactSpace (Quot D.CellGlued))

/-- The boundary is read off the coordinates. -/
theorem cellMk_mem_cellBoundary_iff : D.cellMk x ∈ D.cellBoundary ↔
    ∃ i j, i ≠ j ∧ x.2.1.1 i + x.2.1.1 j = 5 / 6 := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, ⟨i, j, hij, h⟩, hy⟩
  rcases D.mk_cell_eq_iff.1 hy with e | ⟨k, -, e⟩
  · exact ⟨i, j, hij, e.2.1 ▸ h⟩
  · refine ⟨D.gluing (y.1, k) i, D.gluing (y.1, k) j, (D.gluing (y.1, k)).injective.ne hij, ?_⟩
    rw [← e.2.1]
    show (permCell _ y.2.1).1 _ + (permCell _ y.2.1).1 _ = _
    rwa [permCell_symm_apply, permCell_symm_apply]

end FundamentalShadowLink

end
