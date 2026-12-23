/-
The octahedral triangulation and the cell model of the exterior of a fundamental shadow link.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorModel
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.Triangulation

/-!
# The octahedral triangulation fills the cell model of the exterior

A cell is coned from its centre, all whose coordinates are `1/4`, to its faces.  The cone over the
triangle at the corner `i` is where `1/2 ≤ q i + q a` for `a ≠ i`, and that over the hexagon
opposite to `k` where `q k + q a ≤ 1/2` for `a ≠ k`.  Each is a tetrahedron of the octahedral
triangulation by an affine map which sends the centre to the centre, a vertex on a strand to the
middle of its edge and the truncation triangles into the cuts.  These maps agree on glued sides and
identify nothing else, so they give a homeomorphism.

## Main definitions

* `TuraevViro.ShadowLink.cellOfPoint`: the point of a cell at a point of a tetrahedron.
* `TuraevViro.ShadowLink.exteriorHomeomorph`: the homeomorphism onto the cell model.
* `TuraevViro.ShadowLink.cellTriangulation`: the octahedral triangulation of the cell model.
-/

noncomputable section

open FundamentalShadowLink

namespace TuraevViro.ShadowLink

variable {g : ℕ}

/-- Four different vertices carry all of a sum over the vertices. -/
theorem sum_eq_add_of_ne {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (x : Fin 4 → ℝ) : ∑ n, x n = x i + x j + x k + x l := by
  have hu : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
    revert hij hik hil hjk hjl hkl
    clear x
    revert i j k l
    decide
  rw [← hu, Finset.sum_insert (by simp [hij, hik, hil]), Finset.sum_insert (by simp [hjk, hjl]),
    Finset.sum_pair hkl]
  ring

/-- Two vertices leave two others. -/
theorem exists_other_pair {i j : Fin 4} (h : i ≠ j) :
    ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  revert h
  revert i j
  decide

/-- The coordinates in the cell of a point of the cone over a face, the triangle at a corner or
the hexagon opposite to one. -/
def coneCoord : Fin 4 ⊕ Fin 4 → (Fin 4 → ℝ) → Fin 4 → ℝ
  | Sum.inl i, x, n => if n = i then 1 / 2 - x i / 4 else x i / 4 + x n / 2
  | Sum.inr k, x, n => if n = k then x k / 4 else 1 / 2 - x k / 4 - x n / 2

/-- The barycentric coordinates in the cone over a face of a point of the cell. -/
def coneInv : Fin 4 ⊕ Fin 4 → (Fin 4 → ℝ) → Fin 4 → ℝ
  | Sum.inl i, q, a => if a = i then 2 - 4 * q i else 2 * (q i + q a) - 1
  | Sum.inr k, q, a => if a = k then 4 * q k else 1 - 2 * (q k + q a)

/-- The cone over a face in the cell. -/
def InCone : Fin 4 ⊕ Fin 4 → (Fin 4 → ℝ) → Prop
  | Sum.inl i, q => ∀ a, a ≠ i → 1 / 2 ≤ q i + q a
  | Sum.inr k, q => ∀ a, a ≠ k → q k + q a ≤ 1 / 2

/-- The coordinates in the cone and in the cell determine each other. -/
theorem coneCoord_coneInv (f : Fin 4 ⊕ Fin 4) (q : Fin 4 → ℝ) :
    coneCoord f (coneInv f q) = q := by
  funext n
  rcases f with i | i <;> by_cases h : n = i <;> simp [coneCoord, coneInv, h] <;> ring

/-- The coordinates in the cell and in the cone determine each other. -/
theorem coneInv_coneCoord (f : Fin 4 ⊕ Fin 4) (x : Fin 4 → ℝ) :
    coneInv f (coneCoord f x) = x := by
  funext n
  rcases f with i | i <;> by_cases h : n = i <;> simp [coneCoord, coneInv, h] <;> ring

/-- The hexagons are where the triangles are after the exchange of each coordinate with its
complement to `1/2`. -/
theorem coneCoord_inr (c : Fin 4) (x : Fin 4 → ℝ) (n : Fin 4) :
    coneCoord (Sum.inr c) x n = 1 / 2 - coneCoord (Sum.inl c) x n := by
  by_cases h : n = c
  · simp [coneCoord, h]
  · simp [coneCoord, h]
    ring

/-- A point of a truncated tetrahedron lies in the cell and in the cone over its face. -/
theorem coneCoord_mem {t : OctTet g} {x : Fin 4 → ℝ} (hx : x ∈ truncatedTetrahedron t.IsIdeal) :
    (((∀ n, 0 ≤ coneCoord t.2.2 x n ∧ coneCoord t.2.2 x n ≤ 1 / 2) ∧
        ∀ i j, i ≠ j → coneCoord t.2.2 x i + coneCoord t.2.2 x j ≤ 5 / 6) ∧
      ∑ n, coneCoord t.2.2 x n = 1) ∧ InCone t.2.2 (coneCoord t.2.2 x) := by
  obtain ⟨⟨h0, hs⟩, h⟩ := hx
  obtain ⟨v, b, f⟩ := t
  -- the corner at the centre `c`, whether the face is a triangle or a hexagon
  have corner : ∀ c, (∀ a, a ≠ c → x a ≤ 2 / 3) →
      (∀ n, 0 ≤ coneCoord (Sum.inl c) x n ∧ coneCoord (Sum.inl c) x n ≤ 1 / 2) ∧
      (∀ i j, i ≠ j → coneCoord (Sum.inl c) x i + coneCoord (Sum.inl c) x j ≤ 5 / 6) ∧
      (∑ n, coneCoord (Sum.inl c) x n = 1) ∧ InCone (Sum.inl c) (coneCoord (Sum.inl c) x) := by
    intro c hc
    refine ⟨fun n => ?_, fun i j hij => ?_, ?_, fun a ha => ?_⟩
    · obtain ⟨m, hm⟩ := exists_ne n
      by_cases e : n = c
      · obtain ⟨k, l, hnk, hnl, hmk, hml, hkl⟩ := exists_other_pair hm.symm
        rw [sum_eq_add_of_ne hm.symm hnk hnl hmk hml hkl] at hs
        simp [coneCoord, e]
        subst e
        constructor <;> linarith [h0 n, h0 m, h0 k, h0 l]
      · obtain ⟨k, l, hck, hcl, hnk, hnl, hkl⟩ := exists_other_pair (Ne.symm e)
        rw [sum_eq_add_of_ne (Ne.symm e) hck hcl hnk hnl hkl] at hs
        simp [coneCoord, e]
        constructor <;> linarith [h0 c, h0 n, h0 k, h0 l]
    · by_cases ei : i = c
      · subst ei
        simp [coneCoord, hij.symm]
        linarith [hc j hij.symm]
      by_cases ej : j = c
      · subst ej
        simp [coneCoord, hij]
        linarith [hc i hij]
      obtain ⟨k, hck, hik, hjk⟩ : ∃ k, c ≠ k ∧ i ≠ k ∧ j ≠ k := by
        revert hij ei ej
        clear h hc hs
        revert i j c
        decide
      rw [sum_eq_add_of_ne (Ne.symm ei) (Ne.symm ej) hck hij hik hjk] at hs
      simp [coneCoord, ei, ej]
      linarith [h0 c, h0 i, h0 j, h0 k]
    · obtain ⟨j, hj⟩ := exists_ne c
      obtain ⟨k, l, hck, hcl, hjk, hjl, hkl⟩ := exists_other_pair hj.symm
      rw [sum_eq_add_of_ne hj.symm hck hcl hjk hjl hkl] at hs ⊢
      simp [coneCoord, hj, hck.symm, hcl.symm]
      linarith
    · simp [coneCoord, ha]
      linarith [h0 a]
  rcases f with c | c
  · obtain ⟨hb, hp, ht, hi⟩ := corner c h
    exact ⟨⟨⟨hb, hp⟩, ht⟩, hi⟩
  obtain ⟨hb, hp, ht, hi⟩ := corner c h
  refine ⟨⟨⟨fun n => ?_, fun i j hij => ?_⟩, ?_⟩, fun a ha => ?_⟩
  · rw [coneCoord_inr]
    constructor <;> linarith [hb n]
  · obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := exists_other_pair hij
    rw [sum_eq_add_of_ne hij hik hil hjk hjl hkl] at ht
    rw [coneCoord_inr, coneCoord_inr]
    linarith [hp k l hkl]
  · simp only [coneCoord_inr, Finset.sum_sub_distrib, ht, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  · rw [coneCoord_inr, coneCoord_inr]
    linarith [hi a ha]

/-- A point of the cell in the cone over a face has coordinates in the truncated tetrahedron. -/
theorem coneInv_mem (v : Fin g) (b : Bool) {f : Fin 4 ⊕ Fin 4} (q : OctCell)
    (h : InCone f q.1) :
    coneInv f q.1 ∈ truncatedTetrahedron (OctTet.IsIdeal ((v, b, f) : OctTet g)) := by
  obtain ⟨⟨hb, hp⟩, hs⟩ := q.2
  rw [Fin.sum_univ_four] at hs
  rcases f with i | i
  · refine ⟨⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩
    · by_cases e : a = i
      · simp only [coneInv, e, if_true]
        linarith [(hb i).2]
      · simp only [coneInv, e, if_false]
        linarith [h a e]
    · rw [Fin.sum_univ_four]
      fin_cases i <;> simp [coneInv] <;> linarith
    · have e : a ≠ i := ha
      simp only [coneInv, e, if_false]
      linarith [hp i a e.symm]
  · refine ⟨⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩
    · by_cases e : a = i
      · simp only [coneInv, e, if_true]
        linarith [(hb i).1]
      · simp only [coneInv, e, if_false]
        linarith [h a e]
    · rw [Fin.sum_univ_four]
      fin_cases i <;> simp [coneInv] <;> linarith
    · have e : a ≠ i := ha
      simp only [coneInv, e, if_false]
      linarith [q.sixth_le_add e.symm]

/-- The cones over the faces fill the cell. -/
theorem exists_inCone (q : Fin 4 → ℝ) : ∃ f, InCone f q := by
  obtain ⟨i, hi⟩ := Finite.exists_max q
  obtain ⟨k, hk⟩ := Finite.exists_min q
  by_cases h : 1 / 2 ≤ q i + q k
  · exact ⟨Sum.inl i, fun a _ => by linarith [hk a]⟩
  · exact ⟨Sum.inr k, fun a _ => by linarith [hi a]⟩

/-- The point of a cell at a point of a tetrahedron. -/
def cellOfPoint (p : Σ t : OctTet g, truncatedTetrahedron t.IsIdeal) :
    Fin g × OctCell × Bool :=
  (p.1.1, ⟨coneCoord p.1.2.2 p.2.1, (coneCoord_mem p.2.2).1⟩, p.1.2.1)

/-- The point of the tetrahedron on a face at a point of a cell in the cone over that face. -/
def pointOfCell (x : Fin g × OctCell × Bool) (f : Fin 4 ⊕ Fin 4) (h : InCone f x.2.1.1) :
    Σ t : OctTet g, truncatedTetrahedron t.IsIdeal :=
  ⟨(x.1, x.2.2, f), ⟨coneInv f x.2.1.1, coneInv_mem x.1 x.2.2 x.2.1 h⟩⟩

/-- Going to a tetrahedron and back. -/
theorem cellOfPoint_pointOfCell (x : Fin g × OctCell × Bool) (f : Fin 4 ⊕ Fin 4)
    (h : InCone f x.2.1.1) : cellOfPoint (pointOfCell x f h) = x :=
  Prod.ext rfl (Prod.ext (Subtype.ext (coneCoord_coneInv f _)) rfl)

/-- Going to a cell and back. -/
theorem pointOfCell_cellOfPoint (p : Σ t : OctTet g, truncatedTetrahedron t.IsIdeal) :
    pointOfCell (cellOfPoint p) p.1.2.2 (coneCoord_mem p.2.2).2 = p :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (coneInv_coneCoord _ _)))

/-- The sides between a corner and a hexagon match in the cell. -/
theorem coneCoord_pairSwap {i k : Fin 4} (hik : i ≠ k) {x : Fin 4 → ℝ} (hs : ∑ n, x n = 1)
    (hk : x k = 0) :
    coneCoord (Sum.inr k) (x ∘ (pairSwap i k).symm) = coneCoord (Sum.inl i) x := by
  have hsymm : ∀ n, (pairSwap i k).symm n = pairSwap i k n := fun _ => rfl
  funext n
  simp only [coneCoord, Function.comp, hsymm, pairSwap_right]
  by_cases h1 : n = k
  · subst h1
    simp [hik.symm, hk]
  by_cases h2 : n = i
  · subst h2
    simp [h1, pairSwap_left, hk]
  simp only [h1, h2, if_false]
  have hne : pairSwap i k n ≠ i ∧ pairSwap i k n ≠ k ∧ pairSwap i k n ≠ n := by
    revert hik h1 h2
    clear hsymm hs hk x
    revert i k n
    decide
  have := sum_eq_add_of_ne hik (Ne.symm h2) (Ne.symm hne.1) (Ne.symm h1) (Ne.symm hne.2.1)
    (Ne.symm hne.2.2) x
  linarith

/-- The cones over corners are permuted with the vertices. -/
theorem coneCoord_comp_perm (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (x : Fin 4 → ℝ) (n : Fin 4) :
    coneCoord (Sum.inl (σ i)) (x ∘ σ.symm) n = coneCoord (Sum.inl i) x (σ.symm n) := by
  simp [coneCoord, Equiv.symm_apply_eq]

variable (D : FundamentalShadowLink g)

/-- Glued points of the tetrahedra give the same point of the cell model. -/
theorem cellMk_cellOfPoint_eq {p p' : Σ t : OctTet g, truncatedTetrahedron t.IsIdeal}
    (h : GlueStep (octSide D) (octPerm D) OctTet.IsIdeal p p') :
    D.cellMk (cellOfPoint p) = D.cellMk (cellOfPoint p') := by
  obtain ⟨t, x, hx⟩ := p
  obtain ⟨t', y, hy⟩ := p'
  obtain ⟨⟨v, b, ⟨⟨i, k⟩, hik⟩⟩ | ⟨v, k⟩ | ⟨⟨e, he⟩, b⟩, h1, h0, h2, hyx⟩ := h <;>
    (change t = _ at h1; change t' = _ at h2; subst h1 h2; change y = _ at hyx; subst hyx)
  · refine congrArg D.cellMk (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
    exact (coneCoord_pairSwap hik hx.1.2 h0).symm
  · refine D.mk_cell_eq_iff.2 (Or.inl ⟨rfl, Subtype.ext ?_, Or.inr ⟨k, ?_⟩⟩)
    · rfl
    · show coneCoord (Sum.inr k) x k = 0
      have h0' : x k = 0 := h0
      simp [coneCoord, h0']
  · have h0' : x e.2 = 0 := h0
    refine Quot.sound (Or.inr ⟨e.2, ?_, ?_⟩)
    · show coneCoord (Sum.inl e.2) x e.2 = 1 / 2
      simp [coneCoord, h0']
    · refine Prod.ext rfl (Prod.ext (Subtype.ext (funext fun n => ?_)) rfl)
      show coneCoord (Sum.inl (D.partner e).2) (x ∘ (D.gluing e).symm) n =
        coneCoord (Sum.inl e.2) x ((D.gluing e).symm n)
      rw [← D.gluing_apply e, coneCoord_comp_perm]

/-- The class of a point of a tetrahedron in the exterior. -/
def exteriorMk (p : Σ t : OctTet g, truncatedTetrahedron t.IsIdeal) : Exterior D :=
  Quot.mk _ p

/-- A point of a cell in the cones over a corner and over another hexagon. -/
theorem exteriorMk_corner_hexagon (x : Fin g × OctCell × Bool) {i k : Fin 4} (hik : i ≠ k)
    (h : InCone (Sum.inl i) x.2.1.1) (h' : InCone (Sum.inr k) x.2.1.1) :
    exteriorMk D (pointOfCell x _ h) = exteriorMk D (pointOfCell x _ h') := by
  have hm := coneInv_mem x.1 x.2.2 x.2.1 h
  have h0 : coneInv (Sum.inl i) x.2.1.1 k = 0 := by
    simp only [coneInv, hik.symm, if_false]
    linarith [h k hik.symm, h' i hik]
  refine Quot.sound ⟨Sum.inl (x.1, x.2.2, ⟨(i, k), hik⟩), rfl, h0, rfl, ?_⟩
  have key := coneCoord_pairSwap hik hm.1.2 h0
  rw [coneCoord_coneInv] at key
  show coneInv (Sum.inr k) x.2.1.1 = coneInv (Sum.inl i) x.2.1.1 ∘ (pairSwap i k).symm
  conv_lhs => rw [← key]
  exact coneInv_coneCoord _ _

/-- The point does not depend on the cone. -/
theorem exteriorMk_pointOfCell_congr (x : Fin g × OctCell × Bool) {f f' : Fin 4 ⊕ Fin 4}
    (h : InCone f x.2.1.1) (h' : InCone f' x.2.1.1) :
    exteriorMk D (pointOfCell x f h) = exteriorMk D (pointOfCell x f' h') := by
  have hs := x.2.1.2.2
  have corners : ∀ i j (h : InCone (Sum.inl i) x.2.1.1) (h' : InCone (Sum.inl j) x.2.1.1),
      exteriorMk D (pointOfCell x _ h) = exteriorMk D (pointOfCell x _ h') := fun i j h h' => by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := exists_other_pair hij
    rw [sum_eq_add_of_ne hij hik hil hjk hjl hkl] at hs
    have hk : InCone (Sum.inr k) x.2.1.1 := fun a ha => by
      obtain rfl | rfl | rfl : a = i ∨ a = j ∨ a = l := by
        revert hij hik hil hjk hjl hkl ha
        clear hs h h'
        revert i j k l a
        decide
      · linarith [h' l hjl.symm]
      · linarith [h l hil.symm]
      · linarith [h j hij.symm]
    exact (exteriorMk_corner_hexagon D x hik h hk).trans
      (exteriorMk_corner_hexagon D x hjk h' hk).symm
  have hexagons : ∀ i j (h : InCone (Sum.inr i) x.2.1.1) (h' : InCone (Sum.inr j) x.2.1.1),
      exteriorMk D (pointOfCell x _ h) = exteriorMk D (pointOfCell x _ h') := fun i j h h' => by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := exists_other_pair hij
    rw [sum_eq_add_of_ne hij hik hil hjk hjl hkl] at hs
    have hk : InCone (Sum.inl k) x.2.1.1 := fun a ha => by
      obtain rfl | rfl | rfl : a = i ∨ a = j ∨ a = l := by
        revert hij hik hil hjk hjl hkl ha
        clear hs h h'
        revert i j k l a
        decide
      · linarith [h' l hjl.symm]
      · linarith [h l hil.symm]
      · linarith [h j hij.symm]
    exact (exteriorMk_corner_hexagon D x hik.symm hk h).symm.trans
      (exteriorMk_corner_hexagon D x hjk.symm hk h')
  have mixed : ∀ i k (h : InCone (Sum.inl i) x.2.1.1) (h' : InCone (Sum.inr k) x.2.1.1),
      exteriorMk D (pointOfCell x _ h) = exteriorMk D (pointOfCell x _ h') := fun i k h h' => by
    rcases eq_or_ne i k with rfl | hik
    swap
    · exact exteriorMk_corner_hexagon D x hik h h'
    obtain ⟨j, hij⟩ := exists_ne i
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := exists_other_pair hij.symm
    rw [sum_eq_add_of_ne hij.symm hik hil hjk hjl hkl] at hs
    have hj : InCone (Sum.inr j) x.2.1.1 := fun a ha => by
      obtain rfl | rfl | rfl : a = i ∨ a = k ∨ a = l := by
        revert hij hik hil hjk hjl hkl ha
        clear hs h h'
        revert i j k l a
        decide
      · linarith [h' j hij]
      · linarith [h a hik.symm, h l hil.symm]
      · linarith [h a hil.symm, h k hik.symm]
    exact (exteriorMk_corner_hexagon D x hij.symm h hj).trans (hexagons j i hj h')
  rcases f with i | i <;> rcases f' with j | j
  · exact corners i j h h'
  · exact mixed i j h h'
  · exact (mixed j i h' h).symm
  · exact hexagons i j h h'

/-- The two layers meet on the hexagons. -/
theorem exteriorMk_eq_of_sameCellPoint {x y : Fin g × OctCell × Bool} (hxy : SameCellPoint x y)
    {f f' : Fin 4 ⊕ Fin 4} (h : InCone f x.2.1.1) (h' : InCone f' y.2.1.1) :
    exteriorMk D (pointOfCell x f h) = exteriorMk D (pointOfCell y f' h') := by
  obtain ⟨v, q, b⟩ := x
  obtain ⟨w, q', c⟩ := y
  obtain ⟨h1, h2, h3⟩ := hxy
  change v = w at h1
  change q = q' at h2
  subst h1 h2
  rcases h3 with h3 | ⟨k, hk⟩
  · change b = c at h3
    subst h3
    exact exteriorMk_pointOfCell_congr D _ h h'
  have hk' : q.1 k = 0 := hk
  have hc : InCone (Sum.inr k) q.1 := fun a _ => by linarith [(q.2.1.1 a).2]
  refine (exteriorMk_pointOfCell_congr D (v, q, b) h hc).trans
    (Eq.trans ?_ (exteriorMk_pointOfCell_congr D (v, q, c) hc h'))
  have h0 : coneInv (Sum.inr k) q.1 k = 0 := by simp [coneInv, hk']
  have key : ∀ b, exteriorMk D (pointOfCell (v, q, false) _ hc) =
      exteriorMk D (pointOfCell (v, q, b) _ hc) := fun b => by
    cases b
    · rfl
    · exact Quot.sound ⟨Sum.inr (Sum.inl (v, k)), rfl, h0, rfl, rfl⟩
  exact (key b).symm.trans (key c)

/-- The cells meet on the triangles at glued ends. -/
theorem exteriorMk_eq_across (x : Fin g × OctCell × Bool) {i : Fin 4} (hi : x.2.1.1 i = 1 / 2)
    {f f' : Fin 4 ⊕ Fin 4} (h : InCone f x.2.1.1)
    (h' : InCone f' (D.acrossCell x i).2.1.1) :
    exteriorMk D (pointOfCell x f h) = exteriorMk D (pointOfCell (D.acrossCell x i) f' h') := by
  have cone : ∀ (y : Fin g × OctCell × Bool) j, y.2.1.1 j = 1 / 2 →
      InCone (Sum.inl j) y.2.1.1 := fun y j hj a _ => by
    linarith [(y.2.1.2.1.1 a).1]
  have key : ∀ (y : Fin g × OctCell × Bool) (j : Fin 4) (hj : y.2.1.1 j = 1 / 2),
      toLex (y.1, j) < toLex (D.partner (y.1, j)) →
      exteriorMk D (pointOfCell y _ (cone y j hj)) = exteriorMk D (pointOfCell (D.acrossCell y j) _
        (cone _ _ (D.acrossCell_apply_gluing hj))) := fun y j hj hlt => by
    refine Quot.sound ⟨Sum.inr (Sum.inr (⟨(y.1, j), hlt⟩, y.2.2)), rfl, ?_, ?_, ?_⟩
    · show coneInv (Sum.inl j) y.2.1.1 j = 0
      simp [coneInv, hj]
      norm_num
    · show ((D.partner (y.1, j)).1, D.flipLayer (y.1, j) y.2.2, Sum.inl (D.gluing (y.1, j) j)) =
        ((D.partner (y.1, j)).1, D.flipLayer (y.1, j) y.2.2, Sum.inl (D.partner (y.1, j)).2)
      rw [← D.gluing_apply (y.1, j)]
    · funext n
      show coneInv (Sum.inl (D.gluing (y.1, j) j)) (permCell (D.gluing (y.1, j)) y.2.1).1 n =
        coneInv (Sum.inl j) y.2.1.1 ((D.gluing (y.1, j)).symm n)
      simp [coneInv, permCell, Equiv.symm_apply_eq]
  by_cases hlt : toLex (x.1, i) < toLex (D.partner (x.1, i))
  · exact (exteriorMk_pointOfCell_congr D x h (cone x i hi)).trans
      ((key x i hi hlt).trans (exteriorMk_pointOfCell_congr D _ _ h'))
  have hi' := D.acrossCell_apply_gluing hi
  have hlt' : toLex ((D.acrossCell x i).1, D.gluing (x.1, i) i) <
      toLex (D.partner ((D.acrossCell x i).1, D.gluing (x.1, i) i)) := by
    have hp : ((D.acrossCell x i).1, D.gluing (x.1, i) i) = D.partner (x.1, i) :=
      Prod.ext rfl (D.gluing_apply (x.1, i))
    rw [hp]
    exact toLex_partner_lt D hlt
  have hback := key _ _ hi' hlt'
  have hsame : SameCellPoint (D.acrossCell (D.acrossCell x i) (D.gluing (x.1, i) i)) x := by
    rw [D.acrossCell_acrossCell]
    exact ⟨rfl, rfl, Or.inl rfl⟩
  exact ((exteriorMk_pointOfCell_congr D _ h' (cone _ _ hi')).trans
    (hback.trans (exteriorMk_eq_of_sameCellPoint D hsame _ h))).symm

/-- The map from the glued tetrahedra to the cell model. -/
def exteriorToCell : Exterior D → D.CellSpace :=
  Quot.lift (fun p => D.cellMk (cellOfPoint p)) fun _ _ h => cellMk_cellOfPoint_eq D h

/-- The map to the cell model identifies nothing more. -/
theorem bijective_exteriorToCell : Function.Bijective (exteriorToCell D) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p⟩ ⟨p'⟩ h
    change exteriorMk D p = exteriorMk D p'
    rw [← pointOfCell_cellOfPoint p, ← pointOfCell_cellOfPoint p']
    rcases D.mk_cell_eq_iff.1 h with h | ⟨i, hi, h⟩
    · exact exteriorMk_eq_of_sameCellPoint D h _ _
    · obtain ⟨f, hf⟩ := exists_inCone (D.acrossCell (cellOfPoint p) i).2.1.1
      exact (exteriorMk_eq_across D _ hi _ hf).trans (exteriorMk_eq_of_sameCellPoint D h hf _)
  · rintro ⟨x⟩
    obtain ⟨f, hf⟩ := exists_inCone x.2.1.1
    exact ⟨exteriorMk D (pointOfCell x f hf),
      congrArg D.cellMk (cellOfPoint_pointOfCell x f hf)⟩

/-- The coordinates in the cell are continuous. -/
theorem continuous_coneCoord (f : Fin 4 ⊕ Fin 4) : Continuous (coneCoord f) := by
  refine continuous_pi fun n => ?_
  rcases f with i | i <;> by_cases h : n = i <;> simp only [coneCoord, h, if_true, if_false] <;>
    fun_prop

/-- The map to the cell model is continuous. -/
theorem continuous_exteriorToCell : Continuous (exteriorToCell D) := by
  refine continuous_quot_lift _ (D.continuous_cellMk.comp (continuous_sigma fun t => ?_))
  have hcell : Continuous fun x : truncatedTetrahedron t.IsIdeal =>
      (cellOfPoint ⟨t, x⟩).2.1 := by
    exact Continuous.subtype_mk ((continuous_coneCoord t.2.2).comp continuous_subtype_val) _
  have h1 : Continuous fun _ : truncatedTetrahedron t.IsIdeal => t.1 := continuous_const
  have h2 : Continuous fun _ : truncatedTetrahedron t.IsIdeal => t.2.1 := continuous_const
  exact h1.prodMk (hcell.prodMk h2)

/-- The exterior is compact. -/
theorem compactSpace_exterior : CompactSpace (Exterior D) := by
  have (t : OctTet g) : CompactSpace (truncatedTetrahedron t.IsIdeal) := by
    refine isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_
      fun x hx => hx.1)
    refine (isClosed_stdSimplex ℝ (Fin 4)).inter ?_
    show IsClosed {x : Fin 4 → ℝ | ∀ a, t.IsIdeal a → x a ≤ 2 / 3}
    rw [show {x : Fin 4 → ℝ | ∀ a, t.IsIdeal a → x a ≤ 2 / 3} =
      ⋂ a, ⋂ _ : t.IsIdeal a, {x | x a ≤ 2 / 3} by ext x; simp]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) continuous_const
  exact Quot.compactSpace

/-- **The octahedral triangulation fills the cell model**: the exterior made of the tetrahedra is
the union of the truncated octahedra. -/
def exteriorHomeomorph : Exterior D ≃ₜ D.CellSpace :=
  have := compactSpace_exterior D
  have := D.t2Space_cellSpace
  (continuous_exteriorToCell D).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (exteriorToCell D) (bijective_exteriorToCell D))

/-- The octahedral triangulation of the cell model: the same tetrahedra and gluings. -/
def cellTriangulation : GluedTetrahedra D.CellSpace where
  __ := octahedralTriangulation D
  homeo := exteriorHomeomorph D

end TuraevViro.ShadowLink

end
