/-
The SO(3) state sum of the octahedral triangulation.
-/
import Canon.Bridge.Proofs.TuraevViro.ColourSum
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasic
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.OctahedralEdges

/-!
# The `SO(3)` state sum of the octahedral triangulation

Each octahedron has one vertex, six spokes and eight tetrahedra, and each pair of corners shares
three edges and two triangles.  Summing over the colours of the spokes first gives the sum of an
octahedron.

## Main results

* `TuraevViro.ShadowLink.turaevViroSO3_octahedralTriangulation`
-/

noncomputable section

open Finset FundamentalShadowLink
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r g : ℕ} (q : ℂˣ) (D : FundamentalShadowLink g)

/-- The term of an octahedron at given colours of the spokes. -/
def cubeTerm (x : Fin 4 → Fin 4 → Colour r) (s : Fin 6 → Colour r) : ℂ :=
  (∏ m, colorWeight q (s m).1) *
      (∏ e ∈ univ.filter fun e : Fin 4 × Fin 4 => e.1 ≠ e.2,
        triangleInv r q (x e.1 e.2).1 (s (strandBetween e.1 (otherTwo e.1 e.2).1)).1
          (s (strandBetween e.1 (otherTwo e.1 e.2).2)).1) *
      (∏ i : Fin 4,
        tetrahedronTerm r q (x i (i.succAbove 2)).1 (x i (i.succAbove 1)).1
          (x i (i.succAbove 0)).1 (s (strandBetween i (i.succAbove 2))).1
          (s (strandBetween i (i.succAbove 1))).1 (s (strandBetween i (i.succAbove 0))).1) *
      ∏ k : Fin 4,
        tetrahedronTerm r q (x (k.succAbove 0) k).1 (x (k.succAbove 1) k).1
          (x (k.succAbove 2) k).1 (s (strandBetween (k.succAbove 1) (k.succAbove 2))).1
          (s (strandBetween (k.succAbove 0) (k.succAbove 2))).1
          (s (strandBetween (k.succAbove 0) (k.succAbove 1))).1

/-- The sum of an octahedron is the sum of its terms. -/
theorem cubeSum_eq (x : Fin 4 → Fin 4 → Colour r) :
    cubeSum q x = (vertexFactor q r)⁻¹ * ∑ s, cubeTerm q x s :=
  rfl

variable (f : EdgeIndex D → Colour r)

/-- The colours of the edges of the octahedra, read from colours of all the edges. -/
def blockColours (v : Fin g) (i k : Fin 4) : Colour r :=
  if k = i then zeroColour else f (Sum.inr (cornerEdgeIndex D (v, i) k))

/-- The colours of the spokes, read from colours of all the edges. -/
def spokeColours (p : Fin g × Bool) (j : Fin 6) : Colour r :=
  f (Sum.inl (p.1, p.2, j))

/-- The colour at a pair of corners and a place. -/
theorem blockColours_succAbove (e : {e : Fin g × Fin 4 // toLex e < toLex (D.partner e)})
    (n : Fin 3) : blockColours D f e.1.1 e.1.2 (e.1.2.succAbove n) = f (Sum.inr (e, n)) := by
  simp [blockColours, Fin.succAbove_ne, cornerEdgeIndex, e.2, cornerPlace_succAbove]

/-- The colours agree across the edges of the graph. -/
theorem blockColours_partner (e : Fin g × Fin 4) (k : Fin 4) :
    blockColours D f (D.partner e).1 (D.partner e).2 (D.gluing e k) =
      blockColours D f e.1 e.2 k := by
  by_cases h : k = e.2
  · subst h
    simp [blockColours, D.gluing_apply]
  · have h' : D.gluing e k ≠ (D.partner e).2 := D.gluing_apply e ▸ (D.gluing e).injective.ne h
    rw [blockColours, blockColours, if_neg h, if_neg h']
    exact congrArg (fun z => f (Sum.inr z)) (cornerEdgeIndex_partner D e k)

/-- The colouring of the triangulation with given colours on the indices of its edges. -/
def indexColours : (octahedralTriangulation D).Edge → ℕ :=
  fun e => (f (octEdgeEquiv D e)).1

/-- The colour of an edge of a tetrahedron. -/
theorem colour_indexColours (t : OctTet g) {a c : Fin 4} (h : a ≠ c) :
    (octahedralTriangulation D).colour (indexColours D f) t a c h = (f (pairIndex D t a c)).1 :=
  congrArg (fun z => (f z).1) (octEdgeEquiv_edge D t h)

/-- The term of a tetrahedron on a corner. -/
theorem tetrahedronTerm_corner (v : Fin g) (s : Bool) (i : Fin 4) :
    (tetrahedronTerm r q (f (pairIndex D (v, s, Sum.inl i) 0 1)).1
        (f (pairIndex D (v, s, Sum.inl i) 0 2)).1 (f (pairIndex D (v, s, Sum.inl i) 1 2)).1
        (f (pairIndex D (v, s, Sum.inl i) 2 3)).1 (f (pairIndex D (v, s, Sum.inl i) 1 3)).1
        (f (pairIndex D (v, s, Sum.inl i) 0 3)).1) =
      tetrahedronTerm r q (blockColours D f v i (i.succAbove 2)).1
        (blockColours D f v i (i.succAbove 1)).1 (blockColours D f v i (i.succAbove 0)).1
        (spokeColours D f (v, s) (strandBetween i (i.succAbove 2))).1
        (spokeColours D f (v, s) (strandBetween i (i.succAbove 1))).1
        (spokeColours D f (v, s) (strandBetween i (i.succAbove 0))).1 := by
  have hb : ∀ i : Fin 4,
      Function.Bijective ![i.succAbove 0, i.succAbove 1, i.succAbove 2, i] := by decide
  rw [← tetrahedronTerm_perm (e := fun a c => (f (pairIndex D (v, s, Sum.inl i) a c)).1)
    (fun a c => by rw [pairIndex_comm]) (Equiv.ofBijective _ (hb i))]
  have he : ∀ i : Fin 4, pairSwap (i.succAbove 0) (i.succAbove 1) i = i.succAbove 2 ∧
      pairSwap (i.succAbove 0) (i.succAbove 2) i = i.succAbove 1 ∧
      pairSwap (i.succAbove 1) (i.succAbove 2) i = i.succAbove 0 := by decide
  obtain ⟨e1, e2, e3⟩ := he i
  simp [pairIndex, blockColours, spokeColours, Fin.succAbove_ne, e1, e2, e3]

/-- The term of a tetrahedron on a hexagon. -/
theorem tetrahedronTerm_hexagon (v : Fin g) (s : Bool) (k : Fin 4) :
    (tetrahedronTerm r q (f (pairIndex D (v, s, Sum.inr k) 0 1)).1
        (f (pairIndex D (v, s, Sum.inr k) 0 2)).1 (f (pairIndex D (v, s, Sum.inr k) 1 2)).1
        (f (pairIndex D (v, s, Sum.inr k) 2 3)).1 (f (pairIndex D (v, s, Sum.inr k) 1 3)).1
        (f (pairIndex D (v, s, Sum.inr k) 0 3)).1) =
      tetrahedronTerm r q (blockColours D f v (k.succAbove 0) k).1
        (blockColours D f v (k.succAbove 1) k).1 (blockColours D f v (k.succAbove 2) k).1
        (spokeColours D f (v, s) (strandBetween (k.succAbove 1) (k.succAbove 2))).1
        (spokeColours D f (v, s) (strandBetween (k.succAbove 0) (k.succAbove 2))).1
        (spokeColours D f (v, s) (strandBetween (k.succAbove 0) (k.succAbove 1))).1 := by
  have hb : ∀ i : Fin 4,
      Function.Bijective ![i.succAbove 2, i.succAbove 1, i.succAbove 0, i] := by decide
  rw [← tetrahedronTerm_perm (e := fun a c => (f (pairIndex D (v, s, Sum.inr k) a c)).1)
    (fun a c => by rw [pairIndex_comm]) (Equiv.ofBijective _ (hb k))]
  have he : ∀ k : Fin 4, pairSwap (k.succAbove 2) (k.succAbove 1) k = k.succAbove 0 ∧
      pairSwap (k.succAbove 2) (k.succAbove 0) k = k.succAbove 1 ∧
      pairSwap (k.succAbove 1) (k.succAbove 0) k = k.succAbove 2 ∧
      strandBetween k (k.succAbove 0) + 3 = strandBetween (k.succAbove 1) (k.succAbove 2) ∧
      strandBetween k (k.succAbove 1) + 3 = strandBetween (k.succAbove 0) (k.succAbove 2) ∧
      strandBetween k (k.succAbove 2) + 3 = strandBetween (k.succAbove 0) (k.succAbove 1) := by
    decide
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := he k
  simp [pairIndex, blockColours, spokeColours, Fin.succAbove_ne, Fin.ne_succAbove,
    e1, e2, e3, e4, e5, e6]

/-- The weight of a face. -/
def faceTerm (φ : OctFace D) : ℂ :=
  triangleInv r q
    ((octahedralTriangulation D).sideColours (indexColours D f) (octSide D (φ, false))).1
    ((octahedralTriangulation D).sideColours (indexColours D f) (octSide D (φ, false))).2.1
    ((octahedralTriangulation D).sideColours (indexColours D f) (octSide D (φ, false))).2.2

/-- The weight of a face in an octahedron. -/
theorem faceTerm_inner (v : Fin g) (s : Bool) (p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2}) :
    faceTerm q D f (Sum.inl (v, s, p)) =
      triangleInv r q (blockColours D f v p.1.1 p.1.2).1
        (spokeColours D f (v, s) (strandBetween p.1.1 (otherTwo p.1.1 p.1.2).1)).1
        (spokeColours D f (v, s) (strandBetween p.1.1 (otherTwo p.1.1 p.1.2).2)).1 := by
  obtain ⟨⟨i, k⟩, h⟩ := p
  have hall : ∀ i k : Fin 4, i ≠ k → i ≠ (otherTwo i k).1 ∧ i ≠ (otherTwo i k).2 ∧
      (otherTwo i k).1 ≠ (otherTwo i k).2 ∧ (otherTwo i k).1 ≠ k ∧ (otherTwo i k).2 ≠ k ∧
      pairSwap (otherTwo i k).1 (otherTwo i k).2 i = k := by decide
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hall i k h
  unfold faceTerm
  rw [(octahedralTriangulation D).triangleInv_colour (indexColours D f)
    (octSide D (Sum.inl (v, s, ⟨(i, k), h⟩), false)) (a := i) (b := (otherTwo i k).1)
    (d := (otherTwo i k).2) d1 d2 d3 h d4 d5]
  show triangleInv r q
    ((octahedralTriangulation D).colour (indexColours D f) (v, s, Sum.inl i) _ _ _)
    ((octahedralTriangulation D).colour (indexColours D f) (v, s, Sum.inl i) _ _ _)
    ((octahedralTriangulation D).colour (indexColours D f) (v, s, Sum.inl i) _ _ _) = _
  rw [colour_indexColours, colour_indexColours, colour_indexColours,
    triangleInv_rotate (q := q), triangleInv_rotate (q := q)]
  simp [pairIndex, blockColours, spokeColours, d1.symm, d2.symm, h.symm, d6]

/-- The weight of a hexagon. -/
theorem faceTerm_hexagon (v : Fin g) (k : Fin 4) :
    faceTerm q D f (Sum.inr (Sum.inl (v, k))) =
      triInv q (faceColours (blockColours D f v) k) := by
  have hne : ∀ {n m : Fin 3}, n ≠ m → k.succAbove n ≠ k.succAbove m :=
    fun h => Fin.succAbove_right_injective.ne h
  have he : ∀ k : Fin 4, pairSwap (k.succAbove 2) (k.succAbove 1) k = k.succAbove 0 ∧
      pairSwap (k.succAbove 2) (k.succAbove 0) k = k.succAbove 1 ∧
      pairSwap (k.succAbove 1) (k.succAbove 0) k = k.succAbove 2 := by decide
  obtain ⟨e1, e2, e3⟩ := he k
  unfold faceTerm
  rw [(octahedralTriangulation D).triangleInv_colour (indexColours D f)
    (octSide D (Sum.inr (Sum.inl (v, k)), false)) (a := k.succAbove 2) (b := k.succAbove 1)
    (d := k.succAbove 0) (hne (by decide)) (hne (by decide)) (hne (by decide))
    (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)]
  show triangleInv r q
    ((octahedralTriangulation D).colour (indexColours D f) (v, false, Sum.inr k) _ _ _)
    ((octahedralTriangulation D).colour (indexColours D f) (v, false, Sum.inr k) _ _ _)
    ((octahedralTriangulation D).colour (indexColours D f) (v, false, Sum.inr k) _ _ _) = _
  rw [colour_indexColours, colour_indexColours, colour_indexColours]
  simp [pairIndex, triInv, faceColours, blockColours, Fin.succAbove_ne, Fin.ne_succAbove,
    e1, e2, e3]

/-- The weight of a triangle at a pair of corners. -/
theorem faceTerm_corner (e : {e : Fin g × Fin 4 // toLex e < toLex (D.partner e)}) (s : Bool) :
    faceTerm q D f (Sum.inr (Sum.inr (e, s))) =
      triInv q (cornerColours (blockColours D f e.1.1) e.1.2) := by
  obtain ⟨⟨v, i⟩, he'⟩ := e
  have hne : ∀ {n m : Fin 3}, n ≠ m → i.succAbove n ≠ i.succAbove m :=
    fun h => Fin.succAbove_right_injective.ne h
  have he : ∀ k : Fin 4, pairSwap (k.succAbove 2) (k.succAbove 1) k = k.succAbove 0 ∧
      pairSwap (k.succAbove 2) (k.succAbove 0) k = k.succAbove 1 ∧
      pairSwap (k.succAbove 1) (k.succAbove 0) k = k.succAbove 2 := by decide
  obtain ⟨e1, e2, e3⟩ := he i
  unfold faceTerm
  rw [(octahedralTriangulation D).triangleInv_colour (indexColours D f)
    (octSide D (Sum.inr (Sum.inr (⟨(v, i), he'⟩, s)), false)) (a := i.succAbove 2)
    (b := i.succAbove 1) (d := i.succAbove 0) (hne (by decide)) (hne (by decide))
    (hne (by decide)) (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)]
  show triangleInv r q
    ((octahedralTriangulation D).colour (indexColours D f) (v, s, Sum.inl i) _ _ _)
    ((octahedralTriangulation D).colour (indexColours D f) (v, s, Sum.inl i) _ _ _)
    ((octahedralTriangulation D).colour (indexColours D f) (v, s, Sum.inl i) _ _ _) = _
  rw [colour_indexColours, colour_indexColours, colour_indexColours]
  simp [pairIndex, triInv, cornerColours, blockColours, Fin.succAbove_ne, e1, e2, e3]

/-- The product of the weights of the edges, tetrahedra and faces. -/
theorem prod_weights :
    (∏ z : EdgeIndex D, colorWeight q (f z).1) *
        (∏ t : OctTet g, tetrahedronTerm r q (f (pairIndex D t 0 1)).1 (f (pairIndex D t 0 2)).1
          (f (pairIndex D t 1 2)).1 (f (pairIndex D t 2 3)).1 (f (pairIndex D t 1 3)).1
          (f (pairIndex D t 0 3)).1) *
        ∏ φ : OctFace D, faceTerm q D f φ =
      (∏ e ∈ univ.filter fun e => toLex e < toLex (D.partner e),
          tripleWeight q (cornerColours (blockColours D f e.1) e.2)) *
        ((∏ p : Fin g × Bool, cubeTerm q (blockColours D f p.1) (spokeColours D f p)) *
          ∏ v, ∏ k, triInv q (faceColours (blockColours D f v) k)) := by
  rw [Finset.prod_subtype (p := fun e => toLex e < toLex (D.partner e))
    (univ.filter fun e => toLex e < toLex (D.partner e)) (fun e => by simp)]
  simp only [cubeTerm, tripleWeight, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Finset.prod_subtype (p := fun e : Fin 4 × Fin 4 => e.1 ≠ e.2)
    (univ.filter fun e : Fin 4 × Fin 4 => e.1 ≠ e.2) (fun e => by simp)]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool,
    tetrahedronTerm_corner, tetrahedronTerm_hexagon, faceTerm_inner, faceTerm_hexagon,
    faceTerm_corner, Finset.prod_mul_distrib, cornerColours, blockColours_succAbove, spokeColours]
  ring

variable (r) in
/-- **The `SO(3)` state sum of the octahedral triangulation.** -/
theorem turaevViroSO3_octahedralTriangulation (hr : 2 ≤ r) (A : ℂˣ) :
    (octahedralTriangulation D).turaevViroSO3 r A = octahedralSum r (A ^ 2) D := by
  classical
  let q := A ^ 2
  let G : (EdgeIndex D → Colour r) → ℂ := fun f =>
    (∏ e ∈ univ.filter fun e => toLex e < toLex (D.partner e),
        tripleWeight q (cornerColours (blockColours D f e.1) e.2)) *
      ((∏ p : Fin g × Bool, cubeTerm q (blockColours D f p.1) (spokeColours D f p)) *
        ∏ v, ∏ k, triInv q (faceColours (blockColours D f v) k))
  have hlhs : (octahedralTriangulation D).turaevViroSO3 r A =
      (vertexFactor q r)⁻¹ ^ (2 * g) * ∑ f, G f := by
    rw [(octahedralTriangulation D).turaevViroSO3_eq_sum_colour hr A, natCard_vertex,
      vertexFactor, inv_inv]
    congr 1
    refine Fintype.sum_equiv (Equiv.arrowCongr (octEdgeEquiv D) (Equiv.refl _)) _ _ fun c => ?_
    set f := Equiv.arrowCongr (octEdgeEquiv D) (Equiv.refl _) c with hf
    have hc : ∀ e, c e = f (octEdgeEquiv D e) := fun e => by simp [hf]
    have hcf : (octahedralTriangulation D).evenColours c = indexColours D f :=
      funext fun e => congrArg Subtype.val (hc e)
    refine Eq.trans ?_ (prod_weights q D f)
    rw [hcf]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · exact Fintype.prod_equiv (octEdgeEquiv D) _ _ fun e => by rw [hc]
    · refine Finset.prod_congr rfl fun t _ => ?_
      simp only [colour_indexColours D f t]
      rfl
    · rfl
  rw [hlhs]
  have hblock : ∀ X : Fin g → Fin 4 → Fin 4 → Colour r,
      ∏ v, blockWeight q (X v) = (vertexFactor q r)⁻¹ ^ (2 * g) *
        ∑ S : Fin g × Bool → Fin 6 → Colour r,
          (∏ p : Fin g × Bool, cubeTerm q (X p.1) (S p)) * ∏ v, ∏ k, triInv q (faceColours (X v) k)
      := by
    intro X
    rw [← Finset.sum_mul, ← mul_assoc]
    have h : ∏ v, cubeSum q (X v) ^ 2 = (vertexFactor q r)⁻¹ ^ (2 * g) *
        ∑ S : Fin g × Bool → Fin 6 → Colour r, ∏ p : Fin g × Bool, cubeTerm q (X p.1) (S p) := by
      rw [← Fintype.prod_sum (fun p s => cubeTerm q (X (Prod.fst p)) s), Fintype.prod_prod_type]
      simp only [cubeSum_eq, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_bool, ← pow_mul]
    simp only [blockWeight, Finset.prod_mul_distrib, h]
  rw [show A ^ 2 = q from rfl, octahedralSum]
  simp only [hblock, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun f => (blockColours D f, spokeColours D f))
    (fun z => Sum.elim (fun w => z.2 (w.1, w.2.1) w.2.2)
      (fun w => z.1 w.1.1.1 w.1.1.2 (w.1.1.2.succAbove w.2))) ?_ ?_ ?_ ?_ ?_
  · intro f _
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨fun v i => if_pos rfl, blockColours_partner D f⟩
  · exact fun z _ => Finset.mem_univ _
  · intro f _
    funext w
    rcases w with ⟨v, s, j⟩ | ⟨e, n⟩
    · rfl
    · exact blockColours_succAbove D f e n
  · rintro ⟨X, S⟩ hX
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hX
    refine Prod.ext (funext fun v => funext fun i => funext fun k => ?_) rfl
    show blockColours D _ v i k = X v i k
    by_cases h : k = i
    · subst h
      simp [blockColours, hX.1]
    · rw [blockColours, if_neg h, cornerEdgeIndex]
      split_ifs with he
      · simp [succAbove_cornerPlace h]
      · have h' : D.gluing (v, i) k ≠ (D.partner (v, i)).2 :=
          D.gluing_apply (v, i) ▸ (D.gluing (v, i)).injective.ne h
        simp [succAbove_cornerPlace h', hX.2 (v, i) k]
  · intro f _
    simp only [G]
    ring

end TuraevViro.ShadowLink

end
