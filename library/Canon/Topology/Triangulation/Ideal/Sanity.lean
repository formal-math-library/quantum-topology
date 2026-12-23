import Canon.Topology.Triangulation.Ideal
import Canon.Topology.Triangulation.Ideal.Widening.CheckInteriorVerticesAgreement
import Canon.Lemmas.Topology.TruncatedDoubledTetrahedron
import Canon.Lemmas.TuraevViro.FoldedTetrahedron.Sphere
import Canon.Models.TruncatedDoubleAllCorners

/-!
# Tests for partially ideal triangulations

The running example is the doubled tetrahedron with the corner `0` of both tetrahedra cut off: its
space is a closed 3-ball, realised as a closed hemisphere of the 3-sphere, and its two truncation
triangles make up the boundary sphere.  It has three interior vertices and six interior edges.
A second example, one tetrahedron folded onto itself, tests the singular gluings.  A third, one
tetrahedron twisted onto itself, has a vertex map that is not its own inverse and tests the
direction in which the vertex maps are read.

The 3-sphere, a closed manifold, is one tetrahedron whose faces are folded together along two
opposite edges; these become loops.  The doubled tetrahedron may also be truncated at every corner,
and triangulations of two manifolds make up one of their disjoint union.
-/

namespace PartiallyIdealTriangulation.Sanity

open Set Topology
open scoped Manifold

noncomputable section

/-! ### The truncated tetrahedron -/

/-- With no corner truncated, `truncatedTetrahedron` is the standard simplex. -/
theorem truncatedTetrahedron_false :
    truncatedTetrahedron (fun _ => False) = stdSimplex ℝ (Fin 4) := by
  ext x
  simp [truncatedTetrahedron]

/-- The barycentre lies in every `truncatedTetrahedron`. -/
theorem barycentre_mem_truncatedTetrahedron (T : Fin 4 → Prop) :
    (fun _ => 1 / 4 : Fin 4 → ℝ) ∈ truncatedTetrahedron T :=
  ⟨⟨fun _ => by norm_num, by simp⟩, fun k _ => by norm_num⟩

/-- A corner of the simplex lies in `truncatedTetrahedron T` exactly when it is not truncated. -/
theorem single_mem_truncatedTetrahedron_iff (T : Fin 4 → Prop) (k : Fin 4) :
    (Pi.single k 1 : Fin 4 → ℝ) ∈ truncatedTetrahedron T ↔ ¬T k := by
  constructor
  · intro h hk
    have h1 := h.2 k hk
    rw [Pi.single_eq_same] at h1
    norm_num at h1
  · intro hk
    refine ⟨single_mem_stdSimplex ℝ k, fun l hl => ?_⟩
    have hlk : l ≠ k := fun h => hk (h ▸ hl)
    rw [Pi.single_eq_of_ne hlk]
    norm_num

/-- The corner `(2/3) eₖ + (1/3) eₗ` of the truncation triangle at `k` lies in every
`truncatedTetrahedron`, whatever is truncated. -/
theorem truncation_corner_mem_truncatedTetrahedron (T : Fin 4 → Prop) {k l : Fin 4}
    (hkl : k ≠ l) :
    ((2 / 3 : ℝ) • Pi.single k 1 + (1 / 3 : ℝ) • Pi.single l 1 : Fin 4 → ℝ) ∈
      truncatedTetrahedron T := by
  refine ⟨convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ k) (single_mem_stdSimplex ℝ l)
    (by norm_num) (by norm_num) (by norm_num), fun i _ => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hkl
  all_goals norm_num

/-- A point beyond the truncation plane, with `xₖ > 2/3` at a truncated corner `k`, is cut off
from `truncatedTetrahedron T`. -/
theorem not_mem_truncatedTetrahedron_of_lt {T : Fin 4 → Prop} {k : Fin 4} (hk : T k)
    {x : Fin 4 → ℝ} (hx : 2 / 3 < x k) : x ∉ truncatedTetrahedron T :=
  fun h => absurd (h.2 k hk) (not_le.2 hx)

/-- The whole triangle `xₖ = 2/3` of the simplex lies in every `truncatedTetrahedron`: a
truncation at one corner removes nothing from the truncation triangle of another. -/
theorem truncation_triangle_subset_truncatedTetrahedron (T : Fin 4 → Prop) (k : Fin 4) :
    {x | x ∈ stdSimplex ℝ (Fin 4) ∧ x k = 2 / 3} ⊆ truncatedTetrahedron T := by
  rintro x ⟨hx, hk⟩
  refine ⟨hx, fun l _ => ?_⟩
  by_cases hlk : l = k
  · rw [hlk, hk]
  · have h2 : x l + x k ≤ 1 := by
      rw [← hx.2, ← Finset.sum_pair hlk]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hx.1 i
    linarith

/-- The truncation triangles of a `truncatedTetrahedron` at two different corners are
disjoint. -/
theorem truncation_triangles_disjoint {T : Fin 4 → Prop} {x : Fin 4 → ℝ}
    (hx : x ∈ truncatedTetrahedron T) {k l : Fin 4} (hkl : k ≠ l) (hk : x k = 2 / 3) :
    x l ≠ 2 / 3 := by
  intro hl
  have h2 : x k + x l ≤ 1 := by
    rw [← hx.1.2, ← Finset.sum_pair hkl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hx.1.1 i
  linarith

/-- Truncating more corners gives a smaller `truncatedTetrahedron`. -/
theorem truncatedTetrahedron_antitone {T T' : Fin 4 → Prop} (h : ∀ k, T k → T' k) :
    truncatedTetrahedron T' ⊆ truncatedTetrahedron T :=
  fun _ hx => ⟨hx.1, fun k hk => hx.2 k (h k hk)⟩

/-- Every `truncatedTetrahedron` is compact. -/
theorem isCompact_truncatedTetrahedron (T : Fin 4 → Prop) :
    IsCompact (truncatedTetrahedron T) := by
  have hc : IsClosed {x : Fin 4 → ℝ | ∀ k, T k → x k ≤ 2 / 3} := by
    have h : {x : Fin 4 → ℝ | ∀ k, T k → x k ≤ 2 / 3} = ⋂ k, ⋂ _ : T k, {x | x k ≤ 2 / 3} := by
      ext x
      simp
    rw [h]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply k) continuous_const
  exact (isCompact_stdSimplex ℝ (Fin 4)).inter_right hc

/-- Every `truncatedTetrahedron` is convex. -/
theorem convex_truncatedTetrahedron (T : Fin 4 → Prop) : Convex ℝ (truncatedTetrahedron T) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ (Fin 4) hx.1 hy.1 ha hb hab, fun k hk => ?_⟩
  have hxk := hx.2 k hk
  have hyk := hy.2 k hk
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a * x k + b * y k ≤ a * (2 / 3) + b * (2 / 3) := by gcongr
    _ = 2 / 3 := by rw [← add_mul, hab, one_mul]

/-! ### Gluings, their pieces and their face identifications -/

/-- The doubled tetrahedron with the corner `0` of both tetrahedra truncated, as a
`TruncatedTetrahedralGluing`. -/
abbrev truncGluing : TruncatedTetrahedralGluing where
  ι := Fin 2
  finite := inferInstance
  toTetrahedralGluing := TruncatedDouble.faceSwap
  truncated _ k := k = 0
  truncated_glue f k _ := by simp [TruncatedDouble.faceSwap]

/-- Every face pairing of finitely many tetrahedra is a `TruncatedTetrahedralGluing` in two ways:
with no corner truncated (`c` false) and with every corner truncated (`c` true). -/
abbrev ofConst {ι : Type} [Finite ι] (g : TetrahedralGluing ι) (c : Prop) :
    TruncatedTetrahedralGluing where
  ι := ι
  finite := inferInstance
  toTetrahedralGluing := g
  truncated _ _ := c
  truncated_glue _ _ _ := Iff.rfl

/-- Not every choice of corners can be truncated: if the face `2` of a tetrahedron `a` of a
`TruncatedTetrahedralGluing` is glued to a face of `a` itself by a map of the corners taking `0`
to `1`, as in the folded tetrahedron, then the corner `0` of `a` is not truncated without the
corner `1`. -/
theorem truncated_one_of_self_glued (G : TruncatedTetrahedralGluing) (a : G.ι)
    (hpart : (G.toTetrahedralGluing.partner (a, 2)).1 = a)
    (hv : G.toTetrahedralGluing.vertexMap (a, 2) 0 = 1) (h0 : G.truncated a 0) :
    G.truncated a 1 := by
  have h := (G.truncated_glue (a, 2) 0 (show (0 : Fin 4) ≠ 2 by decide)).1 h0
  rwa [hpart, hv] at h

/-- Only the corners of a face have to be truncated like those of its partner: a tetrahedron with
one truncated corner may be glued, along the opposite face, to one with none. -/
theorem exists_truncated_opposite :
    ∃ (G : TruncatedTetrahedralGluing) (f : G.ι × Fin 4), G.truncated f.1 f.2 ∧
      ∀ k, ¬G.truncated (G.toTetrahedralGluing.partner f).1 k :=
  ⟨{ ι := Fin 2 × Fin 2
     finite := inferInstance
     toTetrahedralGluing :=
      { partner := fun f => (if f.2 = 0 then (f.1.1, f.1.2.rev) else (f.1.1.rev, f.1.2), f.2)
        vertexMap := fun _ => 1
        partner_partner := by decide
        partner_ne := by decide
        vertexMap_self := fun _ => rfl
        vertexMap_partner := fun _ => rfl }
     truncated := fun a k => a.2 = 0 ∧ k = 0
     truncated_glue := by decide },
    ((0, 0), 0), ⟨rfl, rfl⟩, fun _ h => absurd h.1 (by decide)⟩

/-- The points of the `Pieces` keep to the truncation: `xₖ ≤ 2/3` at every truncated corner of
their tetrahedron. -/
theorem pieces_le_of_truncated (G : TruncatedTetrahedralGluing) (p : G.Pieces) (k : Fin 4)
    (hk : G.truncated p.1 k) : p.2.1 k ≤ 2 / 3 :=
  p.2.2.2 k hk

/-- The points of the `Pieces` are points of the standard simplex. -/
theorem pieces_mem_stdSimplex (G : TruncatedTetrahedralGluing) (p : G.Pieces) :
    p.2.1 ∈ stdSimplex ℝ (Fin 4) :=
  p.2.2.1

/-- In the pieces of `truncGluing` the corner `0` of each tetrahedron is missing and the corners
`1`, `2`, `3` are present. -/
theorem exists_pieces_truncGluing_single_iff (a : Fin 2) (k : Fin 4) :
    (∃ p : truncGluing.Pieces, p.1 = a ∧ p.2.1 = Pi.single k 1) ↔ k ≠ 0 := by
  constructor
  · rintro ⟨p, rfl, hp⟩
    have h := p.2.2
    rw [hp, single_mem_truncatedTetrahedron_iff] at h
    exact h
  · intro hk
    exact ⟨⟨a, Pi.single k 1, (single_mem_truncatedTetrahedron_iff _ k).2 hk⟩, rfl, rfl⟩

/-- The `Pieces` of a `TruncatedTetrahedralGluing` are compact: finitely many compact
tetrahedra. -/
theorem compactSpace_pieces (G : TruncatedTetrahedralGluing) : CompactSpace G.Pieces := by
  have := G.finite
  have : ∀ a, CompactSpace (truncatedTetrahedron (G.truncated a)) := fun a =>
    isCompact_iff_compactSpace.1 (isCompact_truncatedTetrahedron _)
  infer_instance

/-- Each tetrahedron is an open and closed part of the `Pieces`: the union is disjoint. -/
theorem isClopen_pieces_fst_eq (G : TruncatedTetrahedralGluing) (a : G.ι) :
    IsClopen {p : G.Pieces | p.1 = a} := by
  have h : {p : G.Pieces | p.1 = a} = Set.range (Sigma.mk a) := (Set.range_sigmaMk a).symm
  rw [h]
  exact ⟨isClosed_range_sigmaMk, isOpen_range_sigmaMk⟩

/-- The face identifications `rel` are symmetric. -/
theorem rel_symm (G : TruncatedTetrahedralGluing) {p q : G.Pieces} (h : G.rel p q) :
    G.rel q p := by
  obtain ⟨j, hj, hpart, hv⟩ := h
  have hq : (q.1, G.toTetrahedralGluing.vertexMap (p.1, j) j) =
      G.toTetrahedralGluing.partner (p.1, j) :=
    Prod.ext hpart.symm (G.toTetrahedralGluing.vertexMap_self (p.1, j))
  refine ⟨G.toTetrahedralGluing.vertexMap (p.1, j) j, (hv j).trans hj, ?_, fun k => ?_⟩
  · rw [hq, G.toTetrahedralGluing.partner_partner]
  · rw [hq, G.toTetrahedralGluing.vertexMap_partner]
    have h1 := hv ((G.toTetrahedralGluing.vertexMap (p.1, j)).symm k)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm

/-- A point in the interior of a tetrahedron is glued to nothing by `rel`. -/
theorem not_rel_of_pos (G : TruncatedTetrahedralGluing) (p q : G.Pieces)
    (hp : ∀ k, 0 < p.2.1 k) : ¬G.rel p q := by
  rintro ⟨j, hj, -⟩
  exact (hp j).ne' hj

/-- Points glued by `rel` have the same barycentric coordinates up to a permutation of the
corners. -/
theorem exists_perm_of_rel (G : TruncatedTetrahedralGluing) {p q : G.Pieces} (h : G.rel p q) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ k, q.2.1 (σ k) = p.2.1 k := by
  obtain ⟨j, -, -, hv⟩ := h
  exact ⟨_, hv⟩

/-- To every point of a face there is a point of the partner face with the same coordinates at the
corners that are glued. -/
theorem exists_partner_point (G : TruncatedTetrahedralGluing) (p : G.Pieces) (j : Fin 4)
    (hj : p.2.1 j = 0) : ∃ q : G.Pieces, (G.toTetrahedralGluing.partner (p.1, j)).1 = q.1 ∧
      ∀ k, q.2.1 (G.toTetrahedralGluing.vertexMap (p.1, j) k) = p.2.1 k := by
  set σ := G.toTetrahedralGluing.vertexMap (p.1, j) with hσ
  refine ⟨⟨(G.toTetrahedralGluing.partner (p.1, j)).1, fun i => p.2.1 (σ.symm i),
    ⟨fun i => p.2.2.1.1 _, ?_⟩, fun i hi => ?_⟩, rfl, fun k => ?_⟩
  · rw [← p.2.2.1.2]
    exact Equiv.sum_comp σ.symm fun i => p.2.1 i
  · change p.2.1 (σ.symm i) ≤ 2 / 3
    by_cases hij : σ.symm i = j
    · rw [hij, hj]
      norm_num
    · refine p.2.2.2 _ ((G.truncated_glue (p.1, j) (σ.symm i) hij).2 ?_)
      rw [← hσ, Equiv.apply_symm_apply]
      exact hi
  · change p.2.1 (σ.symm (σ k)) = p.2.1 k
    rw [Equiv.symm_apply_apply]

/-- Every point of a face of a tetrahedron is glued by `rel` to a point of the partner face: the
truncated faces of a `TruncatedTetrahedralGluing` fit onto each other. -/
theorem exists_rel_of_face (G : TruncatedTetrahedralGluing) (p : G.Pieces) (j : Fin 4)
    (hj : p.2.1 j = 0) : ∃ q, G.rel p q :=
  (exists_partner_point G p j hj).imp fun _ h => ⟨j, hj, h⟩

/-- In a gluing with every corner truncated, a point of the `Pieces` is glued by `rel` to at most
two different points: it lies on at most two faces, since the corners of the tetrahedra, where
three faces meet, are cut off. -/
theorem eq_or_eq_of_rel_of_truncated (G : TruncatedTetrahedralGluing)
    (h : ∀ a k, G.truncated a k) (p q₁ q₂ q₃ : G.Pieces) (h₁ : G.rel p q₁) (h₂ : G.rel p q₂)
    (h₃ : G.rel p q₃) : q₁ = q₂ ∨ q₁ = q₃ ∨ q₂ = q₃ := by
  obtain ⟨j₁, hj₁, hp₁, hv₁⟩ := h₁
  obtain ⟨j₂, hj₂, hp₂, hv₂⟩ := h₂
  obtain ⟨j₃, hj₃, hp₃, hv₃⟩ := h₃
  have det : ∀ (j : Fin 4) (q q' : G.Pieces),
      (G.toTetrahedralGluing.partner (p.1, j)).1 = q.1 →
      (∀ k, q.2.1 (G.toTetrahedralGluing.vertexMap (p.1, j) k) = p.2.1 k) →
      (G.toTetrahedralGluing.partner (p.1, j)).1 = q'.1 →
      (∀ k, q'.2.1 (G.toTetrahedralGluing.vertexMap (p.1, j) k) = p.2.1 k) → q = q' := by
    intro j q q' hq hv hq' hv'
    refine Sigma.subtype_ext (hq.symm.trans hq') (funext fun i => ?_)
    obtain ⟨k, rfl⟩ := (G.toTetrahedralGluing.vertexMap (p.1, j)).surjective i
    rw [hv k, hv' k]
  by_contra hne
  rw [not_or, not_or] at hne
  have h12 : j₁ ≠ j₂ := fun e => hne.1 (by subst e; exact det _ _ _ hp₁ hv₁ hp₂ hv₂)
  have h13 : j₁ ≠ j₃ := fun e => hne.2.1 (by subst e; exact det _ _ _ hp₁ hv₁ hp₃ hv₃)
  have h23 : j₂ ≠ j₃ := fun e => hne.2.2 (by subst e; exact det _ _ _ hp₂ hv₂ hp₃ hv₃)
  have hfour : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∃ k, ∀ i, i ≠ k → i = a ∨ i = b ∨ i = c := by decide
  obtain ⟨k, hk⟩ := hfour j₁ j₂ j₃ h12 h13 h23
  have hsum : ∑ i, p.2.1 i = p.2.1 k :=
    Finset.sum_eq_single k (fun i _ hik => by
      rcases hk i hik with rfl | rfl | rfl <;> assumption)
      (fun hk' => absurd (Finset.mem_univ k) hk')
  have h1 : p.2.1 k = 1 := hsum.symm.trans p.2.2.1.2
  have h2 := p.2.2.2 k (h _ _)
  rw [h1] at h2
  norm_num at h2

/-- The truncation triangles are saturated under `rel`: in a `TruncatedTetrahedralGluing` a
truncation triangle is glued only to truncation triangles, so that glued corners are truncated
together. -/
theorem mem_truncationTriangles_iff_of_rel (G : TruncatedTetrahedralGluing) {p q : G.Pieces}
    (h : G.rel p q) : p ∈ G.truncationTriangles ↔ q ∈ G.truncationTriangles := by
  obtain ⟨j, hj, hpart, hv⟩ := h
  constructor
  · rintro ⟨k, hk, hpk⟩
    have hkj : k ≠ j := by
      rintro rfl
      rw [hj] at hpk
      norm_num at hpk
    refine ⟨G.toTetrahedralGluing.vertexMap (p.1, j) k, ?_, (hv k).trans hpk⟩
    have h1 := (G.truncated_glue (p.1, j) k hkj).1 hk
    rwa [hpart] at h1
  · rintro ⟨k', hk', hqk⟩
    obtain ⟨k, rfl⟩ := (G.toTetrahedralGluing.vertexMap (p.1, j)).surjective k'
    have hpk : p.2.1 k = 2 / 3 := (hv k).symm.trans hqk
    have hkj : k ≠ j := by
      rintro rfl
      rw [hj] at hpk
      norm_num at hpk
    refine ⟨k, (G.truncated_glue (p.1, j) k hkj).2 ?_, hpk⟩
    rwa [hpart]

/-- `truncatedTetrahedron` with only the corner `0` truncated is the model set of the lemmas. -/
theorem truncatedTetrahedron_eq_trunc :
    truncatedTetrahedron (fun k : Fin 4 => k = 0) = TruncatedDouble.Trunc := by
  ext x
  simp [truncatedTetrahedron, TruncatedDouble.Trunc]

/-- The face identifications `rel` of `truncGluing`: a point is glued exactly to the same point
of the other tetrahedron, and only if it lies on a face. -/
theorem truncGluing_rel_iff (p q : truncGluing.Pieces) :
    truncGluing.rel p q ↔ p.2.1 = q.2.1 ∧ p.1 ≠ q.1 ∧ ∃ j, p.2.1 j = 0 := by
  have hrev : ∀ s t : Fin 2, s.rev = t ↔ s ≠ t := by decide
  constructor
  · rintro ⟨j, hj, hpart, hv⟩
    exact ⟨funext fun k => (hv k).symm, (hrev _ _).1 hpart, j, hj⟩
  · rintro ⟨h, hne, j, hj⟩
    exact ⟨j, hj, (hrev _ _).2 hne, fun k => (congrFun h k).symm⟩

/-- The direction of the vertex maps, on a face whose vertex map is not its own inverse: in the
tetrahedron twisted onto itself the face `0` is glued to the face `2` by the cyclic permutation
`0 ↦ 2 ↦ 1 ↦ 0` of the corners, so that the point `(0, 1/2, 1/3, 1/6)` is glued by `rel` to the
point `(1/2, 1/3, 0, 1/6)` of the face `2` and to no other point; the inverse permutation would
give the point `(1/3, 0, 1/2, 1/6)` of the face `1`. -/
theorem twist_rel_iff (p q : (ofConst TruncatedDouble.twist False).Pieces)
    (hp : p.2.1 = ![0, 1 / 2, 1 / 3, 1 / 6]) :
    (ofConst TruncatedDouble.twist False).rel p q ↔ q.2.1 = ![1 / 2, 1 / 3, 0, 1 / 6] := by
  have hv0 : TruncatedDouble.twist.vertexMap (p.1, 0) = Equiv.swap 0 1 * Equiv.swap 0 2 := rfl
  constructor
  · rintro ⟨j, hj, -, hv⟩
    have hj0 : j = 0 := by
      rw [hp] at hj
      fin_cases j
      · rfl
      · norm_num at hj
      · norm_num at hj
      · norm_num at hj
    subst hj0
    change ∀ k, q.2.1 (TruncatedDouble.twist.vertexMap (p.1, 0) k) = p.2.1 k at hv
    rw [hv0, hp] at hv
    funext i
    fin_cases i
    · exact hv 1
    · exact hv 2
    · exact hv 0
    · exact hv 3
  · intro hq
    refine ⟨0, by rw [hp]; rfl, rfl, fun k => ?_⟩
    change q.2.1 (TruncatedDouble.twist.vertexMap (p.1, 0) k) = p.2.1 k
    rw [hv0, hp, hq]
    fin_cases k <;> rfl

/-! ### The space of a gluing -/

/-- The `Glued` of a `TruncatedTetrahedralGluing` is compact. -/
theorem compactSpace_glued (G : TruncatedTetrahedralGluing) : CompactSpace G.Glued := by
  have := compactSpace_pieces G
  infer_instance

/-- The point of the `Glued` of a gluing that a point of its pieces gives. -/
def toGlued (G : TruncatedTetrahedralGluing) (p : G.Pieces) : G.Glued :=
  Quot.mk _ p

/-- The `Glued` carries the quotient topology of the pieces. -/
theorem isQuotientMap_toGlued (G : TruncatedTetrahedralGluing) : IsQuotientMap (toGlued G) :=
  isQuotientMap_quot_mk

/-- Points glued by a face identification are one point of the `Glued`. -/
theorem toGlued_eq_of_rel (G : TruncatedTetrahedralGluing) {p q : G.Pieces} (h : G.rel p q) :
    toGlued G p = toGlued G q :=
  Quot.sound h

/-- Two faces of one tetrahedron may be glued to each other, and are then glued in the `Glued`:
if the face `0` of the tetrahedron of `p` is glued to a face of the same tetrahedron by a map of
the corners taking `1` to `0`, then the corners `1` and `0` of that tetrahedron are one point. -/
theorem corner_eq_of_self_glued (G : TruncatedTetrahedralGluing) (p q : G.Pieces)
    (hpq : p.1 = q.1) (hp : p.2.1 = Pi.single 1 1) (hq : q.2.1 = Pi.single 0 1)
    (hpart : (G.toTetrahedralGluing.partner (p.1, 0)).1 = p.1)
    (hv : G.toTetrahedralGluing.vertexMap (p.1, 0) 1 = 0) : toGlued G p = toGlued G q := by
  refine toGlued_eq_of_rel G ⟨0, by rw [hp]; simp, hpart.trans hpq, fun k => ?_⟩
  rw [hp, hq]
  by_cases hk : k = 1
  · rw [hk, hv]
    simp
  · have h0 : G.toTetrahedralGluing.vertexMap (p.1, 0) k ≠ 0 := fun h =>
      hk ((G.toTetrahedralGluing.vertexMap (p.1, 0)).injective (h.trans hv.symm))
    rw [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne hk]

/-- In the `Glued` of the folded tetrahedron the corners `1` and `0` are one point. -/
theorem fold_corner_one_eq_zero :
    toGlued (ofConst TruncatedDouble.fold False)
        ⟨(), Pi.single 1 1, (single_mem_truncatedTetrahedron_iff _ 1).2 not_false⟩ =
      toGlued (ofConst TruncatedDouble.fold False)
        ⟨(), Pi.single 0 1, (single_mem_truncatedTetrahedron_iff _ 0).2 not_false⟩ :=
  corner_eq_of_self_glued (ofConst TruncatedDouble.fold False) _ _ rfl rfl rfl rfl (by decide)

/-- A point in the interior of a tetrahedron is a point of the `Glued` by itself: it is
identified with no other point of the pieces. -/
theorem eq_of_toGlued_eq_of_pos (G : TruncatedTetrahedralGluing) {p q : G.Pieces}
    (hp : ∀ k, 0 < p.2.1 k) (h : toGlued G p = toGlued G q) : p = q := by
  have key : ∀ a b : G.Pieces, Relation.EqvGen G.rel a b →
      ((∀ k, 0 < a.2.1 k) → a = b) ∧ ((∀ k, 0 < b.2.1 k) → a = b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      exact ⟨fun ha => absurd hab (not_rel_of_pos G a b ha),
        fun hb => absurd (rel_symm G hab) (not_rel_of_pos G b a hb)⟩
    | refl a => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm a b _ ih => exact ⟨fun hb => (ih.2 hb).symm, fun ha => (ih.1 ha).symm⟩
    | trans a b c _ _ ih1 ih2 =>
      refine ⟨fun ha => ?_, fun hc => ?_⟩
      · have hab := ih1.1 ha
        subst hab
        exact ih2.1 ha
      · have hbc := ih2.2 hc
        subst hbc
        exact ih1.2 hc
  exact (key p q (Quot.eqvGen_exact h)).1 hp

/-- The `Glued` of a gluing with at least one tetrahedron is infinite: the interior points of a
tetrahedron stay pairwise different in it, the gluing identifies no two of them. -/
theorem infinite_glued (G : TruncatedTetrahedralGluing) (a : G.ι) : Infinite G.Glued := by
  have hmem : ∀ t : ℝ, 0 < t → t ≤ 1 / 8 →
      (![1 / 4 + t, 1 / 4 - t, 1 / 4, 1 / 4] : Fin 4 → ℝ) ∈ truncatedTetrahedron (G.truncated a) ∧
        ∀ k, 0 < (![1 / 4 + t, 1 / 4 - t, 1 / 4, 1 / 4] : Fin 4 → ℝ) k := by
    intro t h1 h2
    refine ⟨⟨⟨fun i => ?_, ?_⟩, fun k _ => ?_⟩, fun k => ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]; ring
    · fin_cases k <;> simp <;> linarith
    · fin_cases k <;> simp <;> linarith
  have ht : ∀ n : ℕ, 0 < 1 / (8 * ((n : ℝ) + 1)) ∧ 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8 := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine Infinite.of_injective
    (fun n : ℕ => toGlued G ⟨a, _, (hmem _ (ht n).1 (ht n).2).1⟩) fun m n h => ?_
  have hpq := eq_of_toGlued_eq_of_pos G (hmem _ (ht m).1 (ht m).2).2 h
  have h0 := congrArg (fun p : G.Pieces => (p.2 : Fin 4 → ℝ) 0) hpq
  simp only [Matrix.cons_val_zero] at h0
  have hm : (8 * ((m : ℝ) + 1)) ≠ 0 := by positivity
  have hn : (8 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have h1 : 1 / (8 * ((m : ℝ) + 1)) = 1 / (8 * ((n : ℝ) + 1)) := by linarith
  rw [div_eq_div_iff hm hn] at h1
  have h2 : (m : ℝ) = n := by linarith
  exact_mod_cast h2

/-- Points that are one point of the `Glued` lie together on the truncation triangles or
together off them. -/
theorem mem_truncationTriangles_iff_of_toGlued_eq (G : TruncatedTetrahedralGluing)
    {p q : G.Pieces} (h : toGlued G p = toGlued G q) :
    p ∈ G.truncationTriangles ↔ q ∈ G.truncationTriangles := by
  have key : ∀ a b : G.Pieces, Relation.EqvGen G.rel a b →
      (a ∈ G.truncationTriangles ↔ b ∈ G.truncationTriangles) := by
    intro a b hab
    induction hab with
    | rel a b hab => exact mem_truncationTriangles_iff_of_rel G hab
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact key p q (Quot.eqvGen_exact h)

/-- In the `Glued` of `truncGluing` two points of the pieces are one point exactly when they are
equal or are the same point of a face in the two tetrahedra. -/
theorem truncGluing_toGlued_eq_iff (p q : truncGluing.Pieces) :
    toGlued truncGluing p = toGlued truncGluing q ↔
      p = q ∨ (p.2.1 = q.2.1 ∧ ∃ j, p.2.1 j = 0) := by
  constructor
  · intro h
    have hval : p.2.1 = q.2.1 :=
      TruncatedDouble.val_eq_of_mk_eq (S := truncatedTetrahedron fun k : Fin 4 => k = 0)
        (r := truncGluing.rel) truncGluing_rel_iff h
    by_cases hpos : ∀ k, 0 < p.2.1 k
    · exact Or.inl (eq_of_toGlued_eq_of_pos _ hpos h)
    · obtain ⟨j, hj⟩ := not_forall.1 hpos
      exact Or.inr ⟨hval, j, le_antisymm (not_lt.1 hj) (p.2.2.1.1 j)⟩
  · rintro (rfl | ⟨hval, j, hj⟩)
    · rfl
    · by_cases hfst : p.1 = q.1
      · rw [Sigma.subtype_ext hfst hval]
      · exact toGlued_eq_of_rel _ ((truncGluing_rel_iff p q).2 ⟨hval, hfst, j, hj⟩)

/-- The homeomorphism of the `Glued` of a gluing with no corner truncated and the space of its face
pairing. -/
def gluedHomeo (G : TruncatedTetrahedralGluing) (h : ∀ a k, ¬G.truncated a k) :
    G.Glued ≃ₜ G.toTetrahedralGluing.space :=
  let f : G.Pieces → Σ _ : G.ι, stdSimplex ℝ (Fin 4) := fun p => ⟨p.1, p.2.1, p.2.2.1⟩
  let g : (Σ _ : G.ι, stdSimplex ℝ (Fin 4)) → G.Pieces := fun x =>
    ⟨x.1, x.2.1, x.2.2, fun k hk => (h _ k hk).elim⟩
  have hf : Continuous f := continuous_sigma fun a =>
    continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)
  have hg : Continuous g := continuous_sigma fun a => by
    have h1 : Continuous fun x : stdSimplex ℝ (Fin 4) =>
        (⟨x.1, x.2, fun k hk => (h _ k hk).elim⟩ : truncatedTetrahedron (G.truncated a)) :=
      continuous_subtype_val.subtype_mk _
    exact continuous_sigmaMk.comp h1
  { toFun := Quot.map f fun _ _ hpq => hpq
    invFun := Quot.map g fun _ _ hxy => hxy
    left_inv := by rintro ⟨p⟩; rfl
    right_inv := by rintro ⟨x⟩; rfl
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp hf)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp hg) }

/-- With no corner truncated, the `Glued` of a gluing is the space of its face pairing, the
complex of a singular triangulation. -/
theorem nonempty_glued_homeomorph_of_not_truncated (G : TruncatedTetrahedralGluing)
    (h : ∀ a k, ¬G.truncated a k) : Nonempty (G.Glued ≃ₜ G.toTetrahedralGluing.space) :=
  ⟨gluedHomeo G h⟩

/-- The `Glued` of `truncGluing`, the doubled tetrahedron truncated at one corner, is a closed
3-ball: it is homeomorphic to a closed hemisphere of the 3-sphere. -/
theorem nonempty_glued_truncGluing_homeomorph :
    Nonempty (truncGluing.Glued ≃ₜ TruncatedDouble.Hemisphere) :=
  ⟨TruncatedDouble.spaceHomeo truncatedTetrahedron_eq_trunc truncGluing_rel_iff⟩

/-! ### Partially ideal triangulations -/

/-- The doubled tetrahedron truncated at the corner `0` is a `PartiallyIdealTriangulation` of the
closed hemisphere of the 3-sphere: the two truncation triangles make up the boundary sphere. -/
def truncatedDouble : PartiallyIdealTriangulation TruncatedDouble.Hemisphere where
  gluing := truncGluing
  homeo := TruncatedDouble.spaceHomeo truncatedTetrahedron_eq_trunc truncGluing_rel_iff
  image_truncationTriangles := by
    rw [← TruncatedDouble.image_spaceHomeo_triangles truncatedTetrahedron_eq_trunc
      truncGluing_rel_iff]
    congr 1
    ext p
    simp [TruncatedTetrahedralGluing.truncationTriangles]

/-- The closed hemisphere of the 3-sphere has a `PartiallyIdealTriangulation`. -/
theorem nonempty_partiallyIdealTriangulation_hemisphere :
    Nonempty (PartiallyIdealTriangulation TruncatedDouble.Hemisphere) :=
  ⟨truncatedDouble⟩

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A manifold with a `PartiallyIdealTriangulation` is compact. -/
theorem compactSpace_of_partiallyIdealTriangulation (τ : PartiallyIdealTriangulation M) :
    CompactSpace M := by
  have := compactSpace_glued τ.gluing
  exact τ.homeo.compactSpace

/-- `pieceMap` sends a point to the boundary of `M` exactly when it lies on a truncation
triangle. -/
theorem pieceMap_mem_boundary_iff (τ : PartiallyIdealTriangulation M) (p : τ.gluing.Pieces) :
    τ.pieceMap p ∈ (𝓡∂ 3).boundary M ↔ p ∈ τ.gluing.truncationTriangles := by
  rw [← τ.image_truncationTriangles]
  constructor
  · rintro ⟨q, hq, hqp⟩
    exact (mem_truncationTriangles_iff_of_toGlued_eq τ.gluing (τ.homeo.injective hqp)).1 hq
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- With no corner truncated, a `PartiallyIdealTriangulation` triangulates a manifold without
boundary. -/
theorem boundary_eq_empty_of_not_truncated (τ : PartiallyIdealTriangulation M)
    (h : ∀ a k, ¬τ.gluing.truncated a k) : (𝓡∂ 3).boundary M = ∅ := by
  rw [← τ.image_truncationTriangles, Set.image_eq_empty]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, hk, -⟩
  exact h _ _ hk

/-- With some corner truncated, the manifold of a `PartiallyIdealTriangulation` has a nonempty
boundary. -/
theorem boundary_nonempty_of_truncated (τ : PartiallyIdealTriangulation M) {a : τ.gluing.ι}
    {k : Fin 4} (h : τ.gluing.truncated a k) : ((𝓡∂ 3).boundary M).Nonempty := by
  obtain ⟨l, hl⟩ : ∃ l : Fin 4, k ≠ l := ⟨k + 1, by omega⟩
  refine ⟨τ.pieceMap ⟨a, _, truncation_corner_mem_truncatedTetrahedron _ hl⟩,
    (pieceMap_mem_boundary_iff τ _).2 ⟨k, h, ?_⟩⟩
  simp [Pi.single_eq_of_ne hl]

/-- `pieceMap` is onto the manifold. -/
theorem pieceMap_surjective (τ : PartiallyIdealTriangulation M) :
    Function.Surjective τ.pieceMap :=
  τ.homeo.surjective.comp Quot.mk_surjective

/-- `pieceMap` is continuous. -/
theorem continuous_pieceMap (τ : PartiallyIdealTriangulation M) : Continuous τ.pieceMap :=
  τ.homeo.continuous.comp continuous_quot_mk

/-- `pieceMap` is a quotient map: the manifold has the topology glued from the tetrahedra. -/
theorem isQuotientMap_pieceMap (τ : PartiallyIdealTriangulation M) : IsQuotientMap τ.pieceMap :=
  τ.homeo.isQuotientMap.comp isQuotientMap_quot_mk

/-- `pieceMap` identifies exactly the points that are one point of the space of the gluing. -/
theorem pieceMap_eq_iff (τ : PartiallyIdealTriangulation M) (p q : τ.gluing.Pieces) :
    τ.pieceMap p = τ.pieceMap q ↔ toGlued τ.gluing p = toGlued τ.gluing q :=
  τ.homeo.injective.eq_iff

/-- `pieceMap` is injective on the interiors of the tetrahedra. -/
theorem pieceMap_injOn_pos (τ : PartiallyIdealTriangulation M) :
    Set.InjOn τ.pieceMap {p | ∀ k, 0 < p.2.1 k} :=
  fun _ hp _ _ h => eq_of_toGlued_eq_of_pos τ.gluing hp ((pieceMap_eq_iff τ _ _).1 h)

/-- The set of `interiorVertices` is the set of the vertices of the triangulation (the corners
of the tetrahedra and of the truncation triangles) that do not lie on the boundary. -/
theorem interiorVertices_eq_vertices_diff_boundary (τ : PartiallyIdealTriangulation M) :
    τ.interiorVertices = τ.pieceMap '' {p | (∃ k, p.2.1 = Pi.single k 1) ∨
      ∃ k l, k ≠ l ∧ τ.gluing.truncated p.1 k ∧
        p.2.1 = (2 / 3 : ℝ) • Pi.single k 1 + (1 / 3 : ℝ) • Pi.single l 1} \
        (𝓡∂ 3).boundary M :=
  τ.interiorVertices_eq_corners_diff_boundary

/-- No point of `interiorVertices` lies on the boundary. -/
theorem interiorVertices_disjoint_boundary (τ : PartiallyIdealTriangulation M) :
    Disjoint τ.interiorVertices ((𝓡∂ 3).boundary M) := by
  rw [interiorVertices_eq_vertices_diff_boundary]
  exact Set.disjoint_sdiff_left

/-- The image of a corner of a tetrahedron belongs to `interiorVertices`. -/
theorem pieceMap_single_mem_interiorVertices (τ : PartiallyIdealTriangulation M)
    (p : τ.gluing.Pieces) (k : Fin 4) (hp : p.2.1 = Pi.single k 1) :
    τ.pieceMap p ∈ τ.interiorVertices := by
  refine ⟨p, ⟨k, fun hk => ?_, hp⟩, rfl⟩
  have h := p.2.2
  rw [hp, single_mem_truncatedTetrahedron_iff] at h
  exact h hk

/-- With every corner truncated there are no `interiorVertices`. -/
theorem interiorVertices_eq_empty_of_truncated (τ : PartiallyIdealTriangulation M)
    (h : ∀ a k, τ.gluing.truncated a k) : τ.interiorVertices = ∅ := by
  rw [PartiallyIdealTriangulation.interiorVertices, Set.image_eq_empty]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, hk, -⟩
  exact hk (h _ _)

/-- There are finitely many `interiorVertices`. -/
theorem interiorVertices_finite (τ : PartiallyIdealTriangulation M) :
    τ.interiorVertices.Finite := by
  have := τ.gluing.finite
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_range
    fun ak : {ak : τ.gluing.ι × Fin 4 // ¬τ.gluing.truncated ak.1 ak.2} =>
      (⟨ak.1.1, Pi.single ak.1.2 1, (single_mem_truncatedTetrahedron_iff _ _).2 ak.2⟩ :
        τ.gluing.Pieces)) ?_)
  rintro p ⟨k, hk, hp⟩
  exact ⟨⟨(p.1, k), hk⟩, Sigma.subtype_ext rfl hp.symm⟩

/-- No member of `interiorEdges` lies in the boundary: the edges of the truncation triangles are
not interior edges. The midpoint of an edge is never on the boundary. -/
theorem not_subset_boundary_of_mem_interiorEdges (τ : PartiallyIdealTriangulation M)
    {S : Set M} (hS : S ∈ τ.interiorEdges) : ¬S ⊆ (𝓡∂ 3).boundary M := by
  obtain ⟨a, k, l, hkl, rfl⟩ := hS
  intro hsub
  have hmem : ((1 / 2 : ℝ) • Pi.single k 1 + (1 / 2 : ℝ) • Pi.single l 1 : Fin 4 → ℝ) ∈
      truncatedTetrahedron (τ.gluing.truncated a) := by
    refine ⟨convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ k) (single_mem_stdSimplex ℝ l)
      (by norm_num) (by norm_num) (by norm_num), fun i _ => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hkl
    all_goals norm_num
  have hb := hsub ⟨⟨a, _, hmem⟩, ⟨rfl, fun i hik hil => by
    simp [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hil]⟩, rfl⟩
  obtain ⟨i, -, hi⟩ := (pieceMap_mem_boundary_iff τ _).1 hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hi
  split_ifs at hi with h1 h2
  · exact absurd (h1.symm.trans h2) hkl
  all_goals norm_num at hi

/-- Every member of `interiorEdges` is compact. -/
theorem isCompact_of_mem_interiorEdges (τ : PartiallyIdealTriangulation M) {S : Set M}
    (hS : S ∈ τ.interiorEdges) : IsCompact S := by
  obtain ⟨a, k, l, -, rfl⟩ := hS
  have := compactSpace_pieces τ.gluing
  refine IsCompact.image (IsClosed.isCompact ?_) (continuous_pieceMap τ)
  have hcoord : ∀ i : Fin 4, Continuous fun p : τ.gluing.Pieces => p.2.1 i := fun i =>
    continuous_sigma fun b => (continuous_apply i).comp continuous_subtype_val
  have hset : {p : τ.gluing.Pieces | p.1 = a ∧ ∀ i, i ≠ k → i ≠ l → p.2.1 i = 0} =
      {p | p.1 = a} ∩ ⋂ i, ⋂ (_ : i ≠ k), ⋂ (_ : i ≠ l), {p | p.2.1 i = 0} := by
    ext p
    simp
  rw [hset]
  exact (isClopen_pieces_fst_eq τ.gluing a).1.inter (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (hcoord i) continuous_const)

/-- A member of `interiorEdges` meets the boundary in at most two points, its ends at truncated
corners: the interior edges do not run along the boundary. -/
theorem encard_inter_boundary_le_two_of_mem_interiorEdges (τ : PartiallyIdealTriangulation M)
    {S : Set M} (hS : S ∈ τ.interiorEdges) : (S ∩ (𝓡∂ 3).boundary M).encard ≤ 2 := by
  obtain ⟨a, k, l, hkl, rfl⟩ := hS
  have hsub : τ.pieceMap '' {p | p.1 = a ∧ ∀ i, i ≠ k → i ≠ l → p.2.1 i = 0} ∩
      (𝓡∂ 3).boundary M ⊆
      {τ.pieceMap ⟨a, _, truncation_corner_mem_truncatedTetrahedron _ hkl⟩,
        τ.pieceMap ⟨a, _, truncation_corner_mem_truncatedTetrahedron _ hkl.symm⟩} := by
    rintro v ⟨⟨p, ⟨rfl, hp⟩, rfl⟩, hv⟩
    obtain ⟨i, -, hi⟩ := (pieceMap_mem_boundary_iff τ p).1 hv
    have hsum : p.2.1 k + p.2.1 l = 1 := by
      rw [← p.2.2.1.2]
      exact (Finset.sum_eq_add k l hkl (fun c _ hc => hp c hc.1 hc.2)
        (fun h => absurd (Finset.mem_univ k) h) (fun h => absurd (Finset.mem_univ l) h)).symm
    have hi' : i = k ∨ i = l := by
      by_contra hne
      rw [not_or] at hne
      rw [hp i hne.1 hne.2] at hi
      norm_num at hi
    rcases hi' with rfl | rfl
    · left
      refine congrArg τ.pieceMap (Sigma.subtype_ext rfl (funext fun c => ?_))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hci : c = i
      · rw [hci, if_pos rfl, if_neg hkl, hi]
        norm_num
      · by_cases hcl : c = l
        · rw [hcl, if_neg hkl.symm, if_pos rfl]
          linarith
        · rw [if_neg hci, if_neg hcl, hp c hci hcl]
          norm_num
    · right
      refine congrArg τ.pieceMap (Sigma.subtype_ext rfl (funext fun c => ?_))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hci : c = i
      · rw [hci, if_pos rfl, if_neg hkl.symm, hi]
        norm_num
      · by_cases hck : c = k
        · rw [hck, if_neg hkl, if_pos rfl]
          linarith
        · rw [if_neg hci, if_neg hck, hp c hck hci]
          norm_num
  exact (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans_eq
    (by rw [Set.encard_singleton, one_add_one_eq_two]))

/-- There are finitely many `interiorEdges`. -/
theorem interiorEdges_finite (τ : PartiallyIdealTriangulation M) : τ.interiorEdges.Finite := by
  have := τ.gluing.finite
  refine Set.Finite.subset (Set.finite_range fun akl : τ.gluing.ι × Fin 4 × Fin 4 =>
    τ.pieceMap '' {p | p.1 = akl.1 ∧ ∀ i, i ≠ akl.2.1 → i ≠ akl.2.2 → p.2.1 i = 0}) ?_
  rintro S ⟨a, k, l, -, rfl⟩
  exact ⟨(a, k, l), rfl⟩

/-- An edge of a face and the edge of the partner face to which it is glued are one edge. -/
theorem edge_subset_of_face (τ : PartiallyIdealTriangulation M) (f : τ.gluing.ι × Fin 4)
    {k l : Fin 4} (hk : f.2 ≠ k) (hl : f.2 ≠ l) :
    τ.pieceMap '' {p | p.1 = f.1 ∧ ∀ i, i ≠ k → i ≠ l → p.2.1 i = 0} ⊆
      τ.pieceMap '' {p | p.1 = (τ.gluing.toTetrahedralGluing.partner f).1 ∧
        ∀ i, i ≠ τ.gluing.toTetrahedralGluing.vertexMap f k →
          i ≠ τ.gluing.toTetrahedralGluing.vertexMap f l → p.2.1 i = 0} := by
  obtain ⟨a, j⟩ := f
  rintro _ ⟨p, ⟨rfl, hp⟩, rfl⟩
  obtain ⟨q, hq, hv⟩ := exists_partner_point _ p j (hp j hk hl)
  refine ⟨q, ⟨hq.symm, fun i hik hil => ?_⟩, ((pieceMap_eq_iff τ p q).2
    (toGlued_eq_of_rel _ ⟨j, hp j hk hl, hq, hv⟩)).symm⟩
  obtain ⟨c, rfl⟩ := (τ.gluing.toTetrahedralGluing.vertexMap (p.1, j)).surjective i
  rw [hv]
  exact hp c (fun h => hik (h ▸ rfl)) fun h => hil (h ▸ rfl)

end

/-! ### The example: values -/

/-- Every `PartiallyIdealTriangulation` of the hemisphere truncates some corner, because the
hemisphere has a boundary. -/
theorem exists_truncated_of_hemisphere
    (τ : PartiallyIdealTriangulation TruncatedDouble.Hemisphere) :
    ∃ a k, τ.gluing.truncated a k := by
  by_contra h
  have hm := TruncatedDouble.meridianPoint_mem_boundary
  rw [boundary_eq_empty_of_not_truncated τ fun a k hk => h ⟨a, k, hk⟩] at hm
  exact hm

/-- The half-space is not compact and so has no `PartiallyIdealTriangulation`. -/
theorem isEmpty_partiallyIdealTriangulation_halfSpace :
    IsEmpty (PartiallyIdealTriangulation (EuclideanHalfSpace 3)) := by
  refine ⟨fun τ => ?_⟩
  have := compactSpace_of_partiallyIdealTriangulation τ
  have hc : IsCompact (Set.range fun x : EuclideanHalfSpace 3 => x.1 1) :=
    isCompact_range (TruncatedDouble.continuous_coord 1)
  have hr : (Set.range fun x : EuclideanHalfSpace 3 => x.1 1) = Set.univ :=
    Set.range_eq_univ.2 fun t => ⟨TruncatedDouble.halfSpacePoint 0 t 0 le_rfl,
      TruncatedDouble.halfSpacePoint_one 0 t 0 le_rfl⟩
  rw [hr] at hc
  exact noncompact_univ ℝ hc

/-- In the example, `pieceMap` identifies two points exactly when they are equal or are the same
point of a face in the two tetrahedra. -/
theorem truncatedDouble_pieceMap_eq_iff (p q : truncatedDouble.gluing.Pieces) :
    truncatedDouble.pieceMap p = truncatedDouble.pieceMap q ↔
      p = q ∨ (p.2.1 = q.2.1 ∧ ∃ j, p.2.1 j = 0) :=
  (pieceMap_eq_iff truncatedDouble p q).trans (truncGluing_toGlued_eq_iff p q)

/-- In the example, `pieceMap` sends the centre of the truncation triangle of each tetrahedron to
a pole `(0, 0, 0, ±1)` of the boundary sphere. -/
theorem truncatedDouble_pieceMap_centre (p : truncatedDouble.gluing.Pieces)
    (hp : p.2.1 = TruncatedDouble.centre) :
    (truncatedDouble.pieceMap p).1 = ![0, 0, 0, TruncatedDouble.sgn p.1] :=
  TruncatedDouble.spaceHomeo_centre truncatedTetrahedron_eq_trunc truncGluing_rel_iff p hp

/-- Each pole `(0, 0, 0, ±1)` of the boundary sphere is the image under `pieceMap` of the centre
of the truncation triangle of one of the two tetrahedra. -/
theorem exists_truncatedDouble_pieceMap_eq_pole (t : Fin 2) :
    ∃ p : truncatedDouble.gluing.Pieces, p.1 = t ∧
      (truncatedDouble.pieceMap p).1 = ![0, 0, 0, TruncatedDouble.sgn t] :=
  ⟨⟨t, TruncatedDouble.centre, truncatedTetrahedron_eq_trunc ▸ TruncatedDouble.centre_mem_trunc⟩,
    rfl, truncatedDouble_pieceMap_centre _ rfl⟩

/-- The example has exactly three `interiorVertices`: the corners `1`, `2`, `3`, each common to
the two tetrahedra. -/
theorem truncatedDouble_interiorVertices_ncard : truncatedDouble.interiorVertices.ncard = 3 := by
  have hmem : ∀ i : Fin 3, (Pi.single i.succ 1 : Fin 4 → ℝ) ∈
      truncatedTetrahedron (fun k : Fin 4 => k = 0) := fun i =>
    (single_mem_truncatedTetrahedron_iff _ _).2 (Fin.succ_ne_zero i)
  have hrange : truncatedDouble.interiorVertices = Set.range fun i : Fin 3 =>
      truncatedDouble.pieceMap ⟨(0 : Fin 2), Pi.single i.succ 1, hmem i⟩ := by
    ext v
    constructor
    · rintro ⟨p, ⟨k, hk, hp⟩, rfl⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hk
      exact ⟨i, (truncatedDouble_pieceMap_eq_iff _ _).2 (Or.inr ⟨hp.symm, 0,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm 1⟩)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i.succ, Fin.succ_ne_zero i, rfl⟩, rfl⟩
  have hinj : Function.Injective fun i : Fin 3 =>
      truncatedDouble.pieceMap ⟨(0 : Fin 2), Pi.single i.succ 1, hmem i⟩ := by
    intro i i' h
    have hval : (Pi.single i.succ 1 : Fin 4 → ℝ) = Pi.single i'.succ 1 := by
      rcases (truncatedDouble_pieceMap_eq_iff _ _).1 h with h1 | ⟨h1, -⟩
      · exact congrArg (fun p : truncatedDouble.gluing.Pieces => p.2.1) h1
      · exact h1
    have h1 := congrFun hval i.succ
    rw [Pi.single_eq_same] at h1
    by_contra hne
    rw [Pi.single_eq_of_ne fun h => hne (Fin.succ_injective _ h)] at h1
    norm_num at h1
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- The points of the example carried by the corners in `s`. -/
def edgeSet (s : Finset (Fin 4)) : Set TruncatedDouble.Hemisphere :=
  truncatedDouble.pieceMap '' {p | ∀ i, i ∉ s → p.2.1 i = 0}

/-- In the example, the edge between the corners `k` and `l` of either tetrahedron is the set
carried by `{k, l}`: the two tetrahedra have the same edges. -/
theorem truncatedDouble_edge_eq (a : Fin 2) {k l : Fin 4} :
    truncatedDouble.pieceMap '' {p | p.1 = a ∧ ∀ i, i ≠ k → i ≠ l → p.2.1 i = 0} =
      edgeSet {k, l} := by
  have hout : ∀ k l : Fin 4, ∃ j, j ≠ k ∧ j ≠ l := by decide
  ext v
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    refine ⟨p, fun i hi => ?_, rfl⟩
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hp i hi.1 hi.2
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, hjk, hjl⟩ := hout k l
    have hmem : ∀ i, i ≠ k → i ≠ l → p.2.1 i = 0 := fun i hik hil =>
      hp i (by rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hik, hil⟩)
    exact ⟨⟨a, p.2⟩, ⟨rfl, hmem⟩,
      (truncatedDouble_pieceMap_eq_iff _ _).2 (Or.inr ⟨rfl, j, hmem j hjk hjl⟩)⟩

/-- In the example, different pairs of corners carry different edges. -/
theorem edgeSet_injOn : Set.InjOn edgeSet {s | s.card = 2} := by
  intro s hs s' hs' h
  have hs2 : s.card = 2 := hs
  have hs2' : s'.card = 2 := hs'
  have hmem : (fun i => if i ∈ s then 1 / 2 else 0 : Fin 4 → ℝ) ∈
      truncatedTetrahedron (fun k : Fin 4 => k = 0) := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩
    · change (0 : ℝ) ≤ if i ∈ s then 1 / 2 else 0
      split_ifs <;> norm_num
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hs2]
      norm_num
    · change (if i ∈ s then 1 / 2 else 0 : ℝ) ≤ 2 / 3
      split_ifs <;> norm_num
  have hin : truncatedDouble.pieceMap ⟨(0 : Fin 2), _, hmem⟩ ∈ edgeSet s :=
    ⟨_, fun i hi => if_neg hi, rfl⟩
  rw [h] at hin
  obtain ⟨p, hp, hpe⟩ := hin
  have hval : p.2.1 = fun i => if i ∈ s then 1 / 2 else 0 := by
    rcases (truncatedDouble_pieceMap_eq_iff _ _).1 hpe with h1 | ⟨h1, -⟩
    · exact congrArg (fun p : truncatedDouble.gluing.Pieces => p.2.1) h1
    · exact h1
  refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [hs2, hs2'])
  by_contra hi'
  have h0 : (if i ∈ s then 1 / 2 else 0 : ℝ) = 0 := by
    have h1 := hp i hi'
    rw [hval] at h1
    exact h1
  rw [if_pos hi] at h0
  norm_num at h0

/-- The `interiorEdges` of the example are the sets carried by the pairs of corners. -/
theorem truncatedDouble_interiorEdges_eq :
    truncatedDouble.interiorEdges = edgeSet '' {s | s.card = 2} := by
  ext S
  constructor
  · rintro ⟨a, k, l, hkl, rfl⟩
    exact ⟨{k, l}, Finset.card_pair hkl, (truncatedDouble_edge_eq a).symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.1 hs
    exact ⟨(0 : Fin 2), k, l, hkl, (truncatedDouble_edge_eq 0).symm⟩

/-- The example has exactly six `interiorEdges`, one for each pair of corners: an edge is
counted once, although it lies in both tetrahedra and the three edges at the corner `0` are
shortened by the truncation. -/
theorem truncatedDouble_interiorEdges_ncard : truncatedDouble.interiorEdges.ncard = 6 := by
  rw [truncatedDouble_interiorEdges_eq, Set.InjOn.ncard_image edgeSet_injOn,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (Fintype.card_finset_len 2).trans (by decide)

/-! ### Truncation at every corner and disjoint unions -/

open TruncatedDoubleFour in
/-- **An ideal triangulation.** All corners may be truncated: the doubled tetrahedron with every
corner cut off is a 3-sphere without four balls. -/
theorem exists_all_truncated : ∃ τ : PartiallyIdealTriangulation Manifold,
    ∀ a k, τ.gluing.truncated a k := by
  let G := ofConst TruncatedDouble.faceSwap True
  have hrev : ∀ s t : Fin 2, s.rev = t ↔ s ≠ t := by decide
  let f : G.Pieces → Pieces := fun p => ⟨p.1, p.2.1, p.2.2.1, fun k => p.2.2.2 k trivial⟩
  let g : Pieces → G.Pieces := fun p => ⟨p.1, p.2.1, p.2.2.1, fun k _ => p.2.2.2 k⟩
  have hf : Continuous f := continuous_sigma fun a =>
    continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)
  have hg : Continuous g := continuous_sigma fun a => by
    have h1 : Continuous fun x : Trunc =>
        (⟨x.1, x.2.1, fun k _ => x.2.2 k⟩ : truncatedTetrahedron (G.truncated a)) :=
      continuous_subtype_val.subtype_mk _
    exact continuous_sigmaMk.comp h1
  let e : G.Glued ≃ₜ Manifold :=
    { toFun := Quot.map f fun _ _ ⟨j, hj, h, hv⟩ =>
        ⟨funext fun k => (hv k).symm, (hrev _ _).1 h, j, hj⟩
      invFun := Quot.map g fun _ _ ⟨h, hne, j, hj⟩ =>
        ⟨j, hj, (hrev _ _).2 hne, fun k => (congrFun h k).symm⟩
      left_inv := by rintro ⟨p⟩; rfl
      right_inv := by rintro ⟨p⟩; rfl
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp hf)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp hg) }
  refine ⟨⟨G, e, ?_⟩, fun _ _ => trivial⟩
  rw [boundary_eq]
  ext m
  constructor
  · rintro ⟨p, ⟨k, -, hk⟩, rfl⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨p, rfl⟩ := mk_surjective m
    exact ⟨g p, ⟨k, trivial, hk⟩, rfl⟩

/-- The disjoint union of two gluings. -/
abbrev sumGluing (G H : TruncatedTetrahedralGluing) : TruncatedTetrahedralGluing where
  ι := G.ι ⊕ H.ι
  finite := by
    have := G.finite
    have := H.finite
    infer_instance
  toTetrahedralGluing :=
    { partner := fun f => f.1.elim
        (fun a => ((G.toTetrahedralGluing.partner (a, f.2)).map .inl id))
        fun b => ((H.toTetrahedralGluing.partner (b, f.2)).map .inr id)
      vertexMap := fun f => f.1.elim (fun a => G.toTetrahedralGluing.vertexMap (a, f.2))
        fun b => H.toTetrahedralGluing.vertexMap (b, f.2)
      partner_partner := by
        rintro ⟨a | b, j⟩
        · simp [G.toTetrahedralGluing.partner_partner]
        · simp [H.toTetrahedralGluing.partner_partner]
      partner_ne := by
        rintro ⟨a | b, j⟩ h
        · exact G.toTetrahedralGluing.partner_ne (a, j) (by simpa [Prod.ext_iff] using h)
        · exact H.toTetrahedralGluing.partner_ne (b, j) (by simpa [Prod.ext_iff] using h)
      vertexMap_self := by
        rintro ⟨a | b, j⟩
        · exact G.toTetrahedralGluing.vertexMap_self (a, j)
        · exact H.toTetrahedralGluing.vertexMap_self (b, j)
      vertexMap_partner := by
        rintro ⟨a | b, j⟩
        · exact G.toTetrahedralGluing.vertexMap_partner (a, j)
        · exact H.toTetrahedralGluing.vertexMap_partner (b, j) }
  truncated := Sum.elim G.truncated H.truncated
  truncated_glue := by
    rintro ⟨a | b, j⟩
    · exact G.truncated_glue (a, j)
    · exact H.truncated_glue (b, j)

/-- The space of a disjoint union of gluings. -/
def sumGluedHomeo (G H : TruncatedTetrahedralGluing) :
    (sumGluing G H).Glued ≃ₜ G.Glued ⊕ H.Glued where
  toFun := Quot.lift (fun
    | ⟨.inl a, x⟩ => .inl (Quot.mk _ ⟨a, x⟩)
    | ⟨.inr b, x⟩ => .inr (Quot.mk _ ⟨b, x⟩)) <| by
    rintro ⟨a | b, x⟩ ⟨a' | b', y⟩ ⟨j, h, h', hv⟩
    · exact congrArg Sum.inl (Quot.sound ⟨j, h, Sum.inl_injective h', hv⟩)
    · cases h'
    · cases h'
    · exact congrArg Sum.inr (Quot.sound ⟨j, h, Sum.inr_injective h', hv⟩)
  invFun := Sum.elim
    (Quot.map (fun p => ⟨.inl p.1, p.2⟩) fun _ _ ⟨j, h, h', hv⟩ => ⟨j, h, congrArg Sum.inl h', hv⟩)
    (Quot.map (fun p => ⟨.inr p.1, p.2⟩) fun _ _ ⟨j, h, h', hv⟩ => ⟨j, h, congrArg Sum.inr h', hv⟩)
  left_inv := by rintro ⟨⟨a | b, x⟩⟩ <;> rfl
  right_inv := by rintro (p | p) <;> induction p using Quot.ind <;> rfl
  continuous_toFun := continuous_quot_lift _ <| continuous_sigma <| by
    rintro (a | b)
    · exact continuous_inl.comp (continuous_quot_mk.comp continuous_sigmaMk)
    · exact continuous_inr.comp (continuous_quot_mk.comp continuous_sigmaMk)
  continuous_invFun := by
    have h (c : G.ι ⊕ H.ι) :
        Continuous (Sigma.mk c : _ → (sumGluing G H).Pieces) := continuous_sigmaMk
    exact continuous_sumElim.2
      ⟨continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun a => h (.inl a))),
        continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun b => h (.inr b)))⟩

/-- A manifold need not be connected: triangulations of two manifolds make up one of their disjoint
union. -/
theorem nonempty_sum {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    (τ : PartiallyIdealTriangulation M) (σ : PartiallyIdealTriangulation N) :
    Nonempty (PartiallyIdealTriangulation (M ⊕ N)) := by
  refine ⟨⟨sumGluing τ.gluing σ.gluing,
    (sumGluedHomeo _ _).trans (τ.homeo.sumCongr σ.homeo), ?_⟩⟩
  rw [ModelWithCorners.boundary_disjointUnion, ← τ.image_truncationTriangles,
    ← σ.image_truncationTriangles]
  ext v
  constructor
  · rintro ⟨⟨a | b, x⟩, h, rfl⟩
    exacts [.inl ⟨_, ⟨⟨a, x⟩, h, rfl⟩, rfl⟩, .inr ⟨_, ⟨⟨b, x⟩, h, rfl⟩, rfl⟩]
  · rintro (⟨_, ⟨p, h, rfl⟩, rfl⟩ | ⟨_, ⟨p, h, rfl⟩, rfl⟩)
    exacts [⟨⟨.inl p.1, p.2⟩, h, rfl⟩, ⟨⟨.inr p.1, p.2⟩, h, rfl⟩]

/-! ### The 3-sphere as one folded tetrahedron -/

open Metric TuraevViro
open TuraevViro.FoldedTetrahedron (Carrier circlePoint pairVector permute)
open scoped Canon.Models.DoubledTetrahedron

/-- One tetrahedron folded along the edges `{0, 1}` and `{2, 3}`: the faces `0` and `1` are glued by
exchanging these labels, and the faces `2` and `3` likewise. -/
abbrev foldedGluing : TruncatedTetrahedralGluing := ofConst (ι := Unit)
  { partner := fun f => (f.1, ![1, 0, 3, 2] f.2)
    vertexMap := fun f => ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 2 3] f.2
    partner_partner := by decide
    partner_ne := by decide
    vertexMap_self := by decide
    vertexMap_partner := by decide } False

/-- The space of the folded tetrahedron is the 3-sphere. -/
def foldedHomeo : foldedGluing.Glued ≃ₜ Carrier :=
  Homeomorph.trans (Y := FoldedTetrahedron.Glued)
    { toFun := Quot.lift (fun p => FoldedTetrahedron.mk p.2) fun p q ⟨j, hj, _, hv⟩ => by
        have hq (a b : Fin 4) (h : ∀ k, q.2.1 (Equiv.swap a b k) = p.2.1 k) :
            q.2 = permute (Equiv.swap a b) p.2 :=
          Subtype.ext (funext fun i =>
            (congrArg q.2.1 (Equiv.swap_apply_self a b i)).symm.trans (h (Equiv.swap a b i)))
        fin_cases j
        · rw [hq 0 1 hv, FoldedTetrahedron.mk_permute_zero_one (.inl hj)]
        · rw [hq 0 1 hv, FoldedTetrahedron.mk_permute_zero_one (.inr hj)]
        · rw [hq 2 3 hv, FoldedTetrahedron.mk_permute_two_three (.inl hj)]
        · rw [hq 2 3 hv, FoldedTetrahedron.mk_permute_two_three (.inr hj)]
      invFun := Quot.lift (fun p => toGlued _ ⟨p.1, p.2⟩) fun p q ⟨f, _, h, _, e⟩ => by
        refine toGlued_eq_of_rel _ ⟨(FoldedTetrahedron.side (f, false)).2, h, rfl, fun k => ?_⟩
        fin_cases f <;> simp [e, FoldedTetrahedron.side, FoldedTetrahedron.perm]
      left_inv := by rintro ⟨p⟩; rfl
      right_inv := by rintro ⟨p⟩; rfl
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_id) }
    FoldedTetrahedron.triangulation.homeo

/-- The 3-sphere has no boundary. -/
theorem boundary_sphere : (𝓡∂ 3).boundary Carrier = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    extChartAt_coe, frontier_range_modelWithCornersEuclideanHalfSpace] at hx
  change (0 : ℝ) = Real.exp _ at hx
  exact (Real.exp_pos _).ne hx

/-- The 3-sphere as one tetrahedron whose faces are folded together along two opposite edges: a
`PartiallyIdealTriangulation` with no truncated corner. -/
def foldedSphere : PartiallyIdealTriangulation Carrier where
  gluing := foldedGluing
  homeo := foldedHomeo
  image_truncationTriangles := by
    rw [boundary_sphere, image_eq_empty]
    exact eq_empty_of_forall_notMem fun p ⟨_, h, _⟩ => h

/-- In the folded tetrahedron two points are one point of the 3-sphere exactly when they have the
same image in the join of two circles. -/
theorem foldedSphere_pieceMap_eq_iff (p q : foldedSphere.gluing.Pieces) :
    foldedSphere.pieceMap p = foldedSphere.pieceMap q ↔
      pairVector p.2.1 = pairVector q.2.1 :=
  Subtype.ext_iff

/-- The image of a corner of the folded tetrahedron in the join of two circles. -/
theorem pairVector_single (k : Fin 4) : pairVector (Pi.single k 1) =
    EuclideanSpace.single (if k = 0 ∨ k = 1 then 0 else 2) 1 := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [pairVector, circlePoint, Complex.exp_two_pi_mul_I]

/-- The corners of the folded tetrahedron. -/
def foldedCorner (k : Fin 4) : foldedSphere.gluing.Pieces :=
  ⟨(), Pi.single k 1, (single_mem_truncatedTetrahedron_iff _ _).2 id⟩

/-- The ends of each of the two folded edges are one vertex. -/
theorem foldedCorner_eq_iff (k l : Fin 4) :
    foldedSphere.pieceMap (foldedCorner k) = foldedSphere.pieceMap (foldedCorner l) ↔
      (k = 0 ∨ k = 1 ↔ l = 0 ∨ l = 1) := by
  rw [foldedSphere_pieceMap_eq_iff]
  change pairVector (Pi.single k 1) = pairVector (Pi.single l 1) ↔ _
  rw [pairVector_single, pairVector_single]
  have h : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ EuclideanSpace.single 2 1 :=
    fun h => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  by_cases hk : k = 0 ∨ k = 1 <;> by_cases hl : l = 0 ∨ l = 1 <;> simp [hk, hl, h, h.symm]

/-- The two vertices of the folded tetrahedron. -/
theorem foldedSphere_interiorVertices :
    foldedSphere.interiorVertices =
      {foldedSphere.pieceMap (foldedCorner 0), foldedSphere.pieceMap (foldedCorner 2)} := by
  ext v
  constructor
  · rintro ⟨p, ⟨k, -, hk⟩, rfl⟩
    obtain rfl : p = foldedCorner k := Sigma.subtype_ext (Subsingleton.elim (α := Unit) _ _) hk
    by_cases h : k = 0 ∨ k = 1
    · exact .inl ((foldedCorner_eq_iff _ _).2 (by simp [h]))
    · exact .inr ((foldedCorner_eq_iff _ _).2 (by simp [h]))
  · rintro (rfl | rfl)
    exacts [⟨_, ⟨0, id, rfl⟩, rfl⟩, ⟨_, ⟨2, id, rfl⟩, rfl⟩]

/-- The edge of the folded tetrahedron between the corners `k` and `l`. -/
def foldedEdge (k l : Fin 4) : Set Carrier :=
  foldedSphere.pieceMap '' {p | p.1 = () ∧ ∀ i, i ≠ k → i ≠ l → p.2.1 i = 0}

/-- The three edges of the folded tetrahedron: the two folded edges, and the other four, which are
one edge. -/
theorem foldedSphere_interiorEdges :
    foldedSphere.interiorEdges = {foldedEdge 0 1, foldedEdge 2 3, foldedEdge 0 2} := by
  have comm (k l : Fin 4) : foldedEdge k l = foldedEdge l k :=
    congrArg _ (ext fun p => and_congr_right fun _ => forall_congr' fun _ => forall_comm)
  have h (j : Fin 4) {k l : Fin 4} (hk : j ≠ k := by decide) (hl : j ≠ l := by decide) :
      foldedEdge k l ⊆ foldedEdge (foldedGluing.toTetrahedralGluing.vertexMap ((), j) k)
        (foldedGluing.toTetrahedralGluing.vertexMap ((), j) l) :=
    edge_subset_of_face foldedSphere ((), j) hk hl
  have h03 : foldedEdge 0 3 = foldedEdge 0 2 := (h 2).antisymm (h 3)
  have h12 : foldedEdge 1 2 = foldedEdge 0 2 := (h 0).antisymm (h 1)
  have h13 : foldedEdge 1 3 = foldedEdge 0 3 := (h 0).antisymm (h 1)
  ext S
  constructor
  · rintro ⟨a, k, l, hkl, rfl⟩
    obtain rfl : a = () := Subsingleton.elim (α := Unit) _ _
    change foldedEdge k l ∈ _
    fin_cases k <;> fin_cases l <;>
      simp [comm 1 0, comm 2 0, comm 3 0, comm 2 1, comm 3 1, comm 3 2, h03, h12, h13] at hkl ⊢
  · rintro (rfl | rfl | rfl)
    exacts [⟨_, 0, 1, by decide, rfl⟩, ⟨_, 2, 3, by decide, rfl⟩, ⟨_, 0, 2, by decide, rfl⟩]

/-- The ends of an edge lie on it. -/
theorem foldedCorner_mem (k l : Fin 4) :
    foldedSphere.pieceMap (foldedCorner k) ∈ foldedEdge k l ∧
      foldedSphere.pieceMap (foldedCorner l) ∈ foldedEdge k l :=
  ⟨⟨_, ⟨rfl, fun _ hi _ => Pi.single_eq_of_ne hi 1⟩, rfl⟩,
    _, ⟨rfl, fun _ _ hi => Pi.single_eq_of_ne hi 1⟩, rfl⟩

/-- The two folded edges do not meet. -/
theorem foldedCorner_notMem :
    foldedSphere.pieceMap (foldedCorner 2) ∉ foldedEdge 0 1 ∧
      foldedSphere.pieceMap (foldedCorner 0) ∉ foldedEdge 2 3 := by
  constructor
  all_goals
    rintro ⟨p, ⟨-, hp⟩, h⟩
    have h := ((foldedSphere_pieceMap_eq_iff p _).1 h).trans (pairVector_single _)
  · simpa [pairVector, circlePoint, hp 2, hp 3] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  · simpa [pairVector, circlePoint, hp 0, hp 1] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h

/-- **The 3-sphere is one folded tetrahedron.** A closed manifold is triangulated without
truncation, faces of one tetrahedron may be glued to each other, and an edge may be a loop: a
tetrahedron whose faces are folded together along two opposite edges is a 3-sphere with two
vertices and three edges, and the two folded edges are loops. -/
theorem exists_folded_sphere :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (τ : PartiallyIdealTriangulation M), Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        (𝓡∂ 3).boundary M = ∅ ∧ Nat.card τ.gluing.ι = 1 ∧ τ.interiorVertices.ncard = 2 ∧
          τ.interiorEdges.ncard = 3 ∧
            ∃ S ∈ τ.interiorEdges, (S ∩ τ.interiorVertices).ncard = 1 := by
  obtain ⟨h2, h0⟩ := foldedCorner_notMem
  have hne : foldedSphere.pieceMap (foldedCorner 0) ≠ foldedSphere.pieceMap (foldedCorner 2) :=
    fun h => h2 (h ▸ (foldedCorner_mem 0 1).1)
  refine ⟨_, _, _, foldedSphere, ⟨.refl _⟩, boundary_sphere, Nat.card_unique (α := Unit), ?_, ?_,
    foldedEdge 0 1, ?_, ?_⟩
  · rw [foldedSphere_interiorVertices, ncard_pair hne]
  · rw [foldedSphere_interiorEdges, ncard_eq_three]
    refine ⟨_, _, _, fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩
    · exact h2 (h ▸ (foldedCorner_mem 2 3).1)
    · exact h2 (h ▸ (foldedCorner_mem 0 2).2)
    · exact h0 (h ▸ (foldedCorner_mem 0 2).1)
  · rw [foldedSphere_interiorEdges]
    exact .inl rfl
  · rw [foldedSphere_interiorVertices, inter_insert_of_mem (foldedCorner_mem 0 1).1,
      inter_singleton_eq_empty.2 h2, insert_empty_eq, ncard_singleton]

/-- A manifold with a `PartiallyIdealTriangulation` need not be connected: there is one of two
3-spheres. -/
theorem exists_not_connected :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M),
      Nonempty (PartiallyIdealTriangulation M) ∧ Nonempty M ∧ ¬ConnectedSpace M := by
  let x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨_, _, _, nonempty_sum foldedSphere foldedSphere, ⟨.inl x⟩, fun _ => ?_⟩
  obtain ⟨y, hy⟩ := (isClopen_range_inl (Y := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).eq_univ
    ⟨Sum.inl x, x, rfl⟩ |>.ge (mem_univ (Sum.inr x))
  cases hy

end

end PartiallyIdealTriangulation.Sanity
