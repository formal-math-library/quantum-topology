/-
Tests for the blocks into which a normal surface cuts a tetrahedron.
-/
import Canon.Lemmas.Links3.NormalSurface.ProductBlock
import Canon.Published3.NormalSurface.FlatSurface.Sanity
import Canon.Published3.NormalSurface.ProductBlock

/-!
# Tests for blocks and product blocks

* Disjoint flat normal discs, `x k` of the type `k`, have as many product blocks as there are pairs
  of neighbours, the sum of the numbers `x k - 1`.
* The slab between two parallel triangles is a product block; the part of the tetrahedron between a
  triangle and its corner is a block, but not a product block.
* Homeomorphisms of the tetrahedron that keep every face map product blocks to product blocks.
-/

namespace Published3.ProductBlockSanity

open NormalSurface NormalSurfaces Set

/-- Value. Without a surface the tetrahedron is one block. -/
theorem isBlock_empty (B : Set (stdSimplex ℝ (Fin 4))) : IsBlock ∅ B ↔ B = univ := by
  have h : IsPreconnected (univ : Set (stdSimplex ℝ (Fin 4))) :=
    FlatBlock.isPreconnected_of_segment fun _ _ _ _ _ _ _ _ _ _ _ => mem_univ _
  have h1 (y : stdSimplex ℝ (Fin 4)) : closure (connectedComponentIn ∅ᶜ y) = univ := by
    rw [compl_empty, h.connectedComponentIn (mem_univ y), closure_univ]
  exact ⟨fun ⟨y, _, e⟩ => e.trans (h1 y),
    fun e => ⟨cornerPoint 0, notMem_empty _, e.trans (h1 _).symm⟩⟩

section Numbers

variable {x : Fin 7 → ℕ} {D : (Σ k : Fin 7, Fin (x k)) → Set (stdSimplex ℝ (Fin 4))}
  (hD : ∀ p, IsFlatNormalDisc (discSide p.1) (D p))
  (hdis : Pairwise fun p q => Disjoint (D p) (D q))

include hD hdis

/-- Property. Disjoint flat normal discs, `x k` of the type `k`, have a product block for every two
neighbours of one type. -/
theorem card_productBlock : Nat.card {B // IsProductBlock (⋃ p, D p) B} = ∑ k, (x k - 1) := by
  obtain ⟨c, hc, e⟩ := FlatBlock.exists_isStack hD hdis
  rw [← e, ← Nat.card_congr hc.productBlockEquiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

/-- Property. No product block contains a corner of the tetrahedron. -/
theorem cornerPoint_notMem {B : Set (stdSimplex ℝ (Fin 4))} (hB : IsProductBlock (⋃ p, D p) B)
    (a : Fin 4) : cornerPoint a ∉ B := by
  obtain ⟨c, hc, e⟩ := FlatBlock.exists_isStack hD hdis
  obtain ⟨q, rfl⟩ := hc.exists_eq_region (e ▸ hB)
  rintro ⟨h1, h2⟩
  rw [affineValue_cornerPoint] at h1 h2
  by_cases ha : a ∈ discSide q.1
  · exact (hc.neg ⟨q.1, q.2, by omega⟩ a ha).not_ge h1
  · exact (hc.pos ⟨q.1, q.2 + 1, by omega⟩ a ha).not_ge h2

end Numbers

/-- Value. Three triangles at the corner `0`, one at the corner `2` and two squares have three
product blocks. -/
theorem card_three {D : (Σ k : Fin 7, Fin (![3, 0, 1, 0, 2, 0, 0] k)) → Set (stdSimplex ℝ (Fin 4))}
    (hD : ∀ p, IsFlatNormalDisc (discSide p.1) (D p))
    (hdis : Pairwise fun p q => Disjoint (D p) (D q)) :
    Nat.card {B // IsProductBlock (⋃ p, D p) B} = 3 :=
  (card_productBlock hD hdis).trans (by decide)

section Corner

variable (a : Fin 4) {s t : ℝ}

/-- The function that vanishes on the triangle at the corner `a` where this coordinate is `t`. -/
theorem affineValue_corner (y : stdSimplex ℝ (Fin 4)) :
    affineValue (fun i => if i = a then t - 1 else t) y = t - (y : Fin 4 → ℝ) a := by
  have h : ∀ i, (if i = a then t - 1 else t) * (y : Fin 4 → ℝ) i =
      t * (y : Fin 4 → ℝ) i - if i = a then (y : Fin 4 → ℝ) i else 0 := by
    intro i
    split <;> ring
  rw [affineValue, Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    coord_sum, Finset.sum_ite_eq' Finset.univ a]
  simp

/-- The triangles parallel to one face are normal discs. -/
theorem isDiscSeparating_triangle (h0 : 0 < t) (h1 : t < 1) :
    IsDiscSeparating (discSide (Fin.castAdd 3 a)) {y | (y : Fin 4 → ℝ) a = t} := by
  rw [(by decide : ∀ a : Fin 4, discSide (Fin.castAdd 3 a) = {a}) a]
  exact FlatSurfaceSanity.isDiscSeparating (FlatSurfaceSanity.corner a h0 h1)

/-- A coordinate takes all values between `0` and `1`. -/
theorem exists_coord_eq (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ y : stdSimplex ℝ (Fin 4), (y : Fin 4 → ℝ) a = t :=
  ⟨edgePoint a (a + 1) t h0 h1,
    edgePoint_apply_left ((by decide : ∀ a : Fin 4, a ≠ a + 1) a) t h0 h1⟩

/-- Example. The slab between two parallel triangles is a product block. -/
theorem isProductBlock_slab (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    IsProductBlock {y | (y : Fin 4 → ℝ) a = s ∨ (y : Fin 4 → ℝ) a = t}
      {y | s ≤ (y : Fin 4 → ℝ) a ∧ (y : Fin 4 → ℝ) a ≤ t} := by
  let c (b : Bool) (i : Fin 4) : ℝ := if i = a then cond b s t - 1 else cond b s t
  have hc (b : Bool) (y : stdSimplex ℝ (Fin 4)) :
      affineValue (c b) y = cond b s t - (y : Fin 4 → ℝ) a := affineValue_corner a y
  have hw : FlatBlock.wall c =
      {y : stdSimplex ℝ (Fin 4) | (y : Fin 4 → ℝ) a = s ∨ (y : Fin 4 → ℝ) a = t} := by
    ext y
    simp [FlatBlock.wall, hc, sub_eq_zero, eq_comm (b := (y : Fin 4 → ℝ) a), or_comm]
  obtain ⟨y, hy⟩ := exists_coord_eq a (t := (s + t) / 2) (by linarith) (by linarith)
  refine ⟨?_, Fin.castAdd 3 a, _, _, isDiscSeparating_triangle a hs (hst.trans ht),
    isDiscSeparating_triangle a (hs.trans hst) ht,
      disjoint_left.2 fun z hz hz' => hst.ne (hz.symm.trans hz'), ?_⟩
  · rw [← hw, FlatBlock.isBlock_wall_iff]
    refine ⟨y, ?_, ?_⟩
    · rw [hw, mem_ofPred_eq, hy]
      rintro (h | h) <;> linarith
    · ext z
      simp only [FlatBlock.cell, hc, hy, mem_ofPred_eq, Bool.forall_bool, cond_true, cond_false]
      constructor
      · exact fun h => ⟨mul_nonneg (by linarith) (by linarith),
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩
      · exact fun h => ⟨by nlinarith, by nlinarith⟩
  · ext z
    constructor
    · exact fun h => h.2
    · rintro (h | h) <;> rw [mem_ofPred_eq] at h
      · exact ⟨⟨h.ge, h.trans_le hst.le⟩, Or.inl h⟩
      · exact ⟨⟨hst.le.trans_eq h.symm, h.le⟩, Or.inr h⟩

/-- Non-example. The part between a triangle and its corner is a block with one normal disc. -/
theorem not_isProductBlock_corner (ht : 0 < t) (ht' : t < 1) :
    IsBlock {y | (y : Fin 4 → ℝ) a = t} {y | t ≤ (y : Fin 4 → ℝ) a} ∧
      ¬ IsProductBlock {y | (y : Fin 4 → ℝ) a = t} {y | t ≤ (y : Fin 4 → ℝ) a} := by
  constructor
  · have hw : FlatBlock.wall (fun (_ : Unit) i => if i = a then t - 1 else t) =
        {y : stdSimplex ℝ (Fin 4) | (y : Fin 4 → ℝ) a = t} := by
      ext y
      simp only [FlatBlock.wall, affineValue_corner, sub_eq_zero, mem_ofPred_eq]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩
    rw [← hw, FlatBlock.isBlock_wall_iff]
    refine ⟨cornerPoint a, ?_, ?_⟩
    · rw [hw, mem_ofPred_eq, cornerPoint_apply, Pi.single_eq_same]
      exact ht'.ne'
    · ext z
      simp only [FlatBlock.cell, affineValue_corner, mem_ofPred_eq, cornerPoint_apply,
        Pi.single_eq_same]
      exact ⟨fun h _ => mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith),
        fun h => by nlinarith [h ()]⟩
  · rintro ⟨-, k, D, D', hD, hD', hdis, e⟩
    obtain ⟨i, hi, j, hj⟩ : ∃ i ∈ discSide k, ∃ j, j ∉ discSide k :=
      (by decide : ∀ k, ∃ i ∈ discSide k, ∃ j, j ∉ discSide k) k
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    obtain ⟨y, hy, hy'⟩ := (hD.inter_edgeOf_nonempty_iff hij).2 (by simp [hi, hj])
    obtain ⟨z, hz, hz'⟩ := (hD'.inter_edgeOf_nonempty_iff hij).2 (by simp [hi, hj])
    have h := ((isDiscSeparating_triangle a ht ht').isNormalDisc
      ((by decide : ∀ k, (discSide k).Nonempty) _) ((by decide : ∀ k, discSide k ≠ Finset.univ)
        _)).inter_edgeOf_subsingleton hij ⟨(e.superset (Or.inl hy)).2, hy'⟩
          ⟨(e.superset (Or.inr hz)).2, hz'⟩
    exact disjoint_left.1 hdis hy (h ▸ hz)

end Corner

section Homeomorph

variable {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} {S B : Set (stdSimplex ℝ (Fin 4))}

/-- Property. Homeomorphisms of the tetrahedron that keep every face map product blocks to product
blocks. -/
theorem isProductBlock_image (hφ : IsFacePreserving φ) (h : IsProductBlock S B) :
    IsProductBlock (φ '' S) (φ '' B) := by
  obtain ⟨⟨y, hy, rfl⟩, k, D, D', hD, hD', hdis, e⟩ := h
  have hcomp : ∀ {D}, IsDiscSeparating (discSide k) D → IsDiscSeparating (discSide k) (φ '' D) := by
    rintro _ ⟨ψ, c, hψ, h1, h2, rfl⟩
    exact ⟨ψ.trans φ, c, fun x a => (hφ _ a).trans (hψ x a), h1, h2, image_image φ ψ _⟩
  refine ⟨⟨φ y, by rwa [φ.injective.mem_set_image], ?_⟩, k, _, _, hcomp hD, hcomp hD',
    (disjoint_image_iff φ.injective).2 hdis, ?_⟩
  · rw [φ.image_closure, φ.image_connectedComponentIn hy, image_compl_eq φ.bijective]
  · rw [← image_inter φ.injective, e, image_union]

end Homeomorph

end Published3.ProductBlockSanity
