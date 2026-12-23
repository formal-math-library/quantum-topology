/-
The arcs that cut a listed surface into cells.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.StarCell

/-!
# The arcs of the cells of a listed surface

Each triangle has an inner triangle, where all three coordinates are at least a sixth.  The arcs
are straight: across a side from the middle of the inner triangle's side, along the sides of the
inner triangle, and from a vertex to the middle of a boundary side.  They meet in end points only,
and they meet the inner triangles and the cells at the vertices on their rims only.

## Main definitions

* `NormalSurfaces.Conjugacy.trianglePoint`: a point of a triangle by its coordinates.
* `NormalSurfaces.Conjugacy.CutArc`: the arcs.
* `NormalSurfaces.Conjugacy.arcPoint`: their points.
* `NormalSurfaces.Conjugacy.innerTriangle`: the inner triangle.

## Main results

* `NormalSurfaces.Conjugacy.exists_inner_disc`: the inner triangles are discs.
* `NormalSurfaces.Conjugacy.eq_of_arcPoint_eq`: two arcs meet in end points only.
-/

open Set Metric Topology Canon

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)} {t : Finset (Fin (c.1 + 1))} {a b i : Fin (c.1 + 1)}
  {α β ρ : ℝ} {x : Fin (c.1 + 1) → ℝ}

/-- The point with coordinate `α` at `a`, `β` at `b` and `ρ` at the other labels of `t`. -/
def trianglePoint (t : Finset (Fin (c.1 + 1))) (a b : Fin (c.1 + 1)) (α β ρ : ℝ) :
    Fin (c.1 + 1) → ℝ :=
  fun i => if i ∉ t then 0 else if i = a then α else if i = b then β else ρ

/-- No coordinates off the triangle. -/
theorem trianglePoint_off (hi : i ∉ t) : trianglePoint t a b α β ρ i = 0 :=
  if_pos hi

/-- The first coordinate. -/
theorem trianglePoint_fst (ha : a ∈ t) : trianglePoint t a b α β ρ a = α := by
  simp [trianglePoint, ha]

/-- The second coordinate. -/
theorem trianglePoint_snd (hb : b ∈ t) (hab : a ≠ b) : trianglePoint t a b α β ρ b = β := by
  simp [trianglePoint, hb, hab.symm]

/-- The other coordinates. -/
theorem trianglePoint_other (hi : i ∈ t) (hia : i ≠ a) (hib : i ≠ b) :
    trianglePoint t a b α β ρ i = ρ := by
  simp [trianglePoint, hi, hia, hib]

/-- A triangle with two named labels has one more. -/
theorem IsTriangle.exists_third (ht : IsTriangle c t) (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) :
    ∃ w ∈ t, w ≠ a ∧ w ≠ b ∧ ∀ i ∈ t, i = a ∨ i = b ∨ i = w := by
  classical
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show ((t.erase a).erase b).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, ht.1])
  have hmem : ∀ i, i ∈ (t.erase a).erase b ↔ i = w := fun i => by rw [hw, Finset.mem_singleton]
  simp only [Finset.mem_erase] at hmem
  obtain ⟨hwb, hwa, hwt⟩ := (hmem w).2 rfl
  refine ⟨w, hwt, hwa, hwb, fun i hi => ?_⟩
  by_cases hia : i = a
  · exact Or.inl hia
  by_cases hib : i = b
  · exact Or.inr (Or.inl hib)
  exact Or.inr (Or.inr ((hmem i).1 ⟨hib, hia, hi⟩))

/-- Three coordinates adding up to one give a point of the space. -/
theorem IsTriangle.trianglePoint_mem (ht : IsTriangle c t) (ha : a ∈ t) (hb : b ∈ t) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (h : a ≠ b → α + β + ρ = 1) (h' : a = b → α + 2 * ρ = 1) :
    trianglePoint t a b α β ρ ∈ (listComplex c).space := by
  classical
  refine (ht.mem_space (fun i hi => ?_) (fun i hi => trianglePoint_off hi) ?_).2
  · simp only [trianglePoint, hi, not_true_eq_false, if_false]
    split_ifs <;> assumption
  · rw [← Finset.add_sum_erase t _ ha, trianglePoint_fst ha]
    rcases eq_or_ne a b with rfl | hab
    · rw [Finset.sum_congr rfl fun i hi => trianglePoint_other (Finset.mem_erase.1 hi).2
        (Finset.mem_erase.1 hi).1 (Finset.mem_erase.1 hi).1, Finset.sum_const,
        Finset.card_erase_of_mem ha, ht.1, ← h' rfl]
      simp
    · obtain ⟨w, hw, hwa, hwb, huniv⟩ := ht.exists_third ha hb hab
      have he : t.erase a = {b, w} := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hi => (huniv i hi.2).resolve_left hi.1,
          fun hi => hi.elim (fun h => h ▸ ⟨hab.symm, hb⟩) fun h => h ▸ ⟨hwa, hw⟩⟩
      rw [he, Finset.sum_pair hwb.symm, trianglePoint_snd hb hab, trianglePoint_other hw hwa hwb,
        ← add_assoc, h hab]

/-- The triangles. -/
abbrev Triangle (c : ℕ × List (List ℕ)) : Type :=
  {t : Finset (Fin (c.1 + 1)) // IsTriangle c t}

/-- The vertices of triangles. -/
abbrev Vertex (c : ℕ × List (List ℕ)) : Type :=
  {v : Fin (c.1 + 1) // ∃ t, IsTriangle c t ∧ v ∈ t}

/-- Triangles with a corner: the arcs across the opposite sides. -/
abbrev CornerPair (c : ℕ × List (List ℕ)) : Type :=
  {p : Finset (Fin (c.1 + 1)) × Fin (c.1 + 1) // IsTriangle c p.1 ∧ p.2 ∈ p.1}

/-- Triangles with two corners: the halves of the sides of the inner triangles. -/
abbrev CornerTriple (c : ℕ × List (List ℕ)) : Type :=
  {p : Finset (Fin (c.1 + 1)) × Fin (c.1 + 1) × Fin (c.1 + 1) //
    IsTriangle c p.1 ∧ p.2.1 ∈ p.1 ∧ p.2.2 ∈ p.1 ∧ p.2.1 ≠ p.2.2}

/-- The arcs: across the sides, along the inner triangles, and along the boundary. -/
abbrev CutArc (c : ℕ × List (List ℕ)) : Type :=
  CornerPair c ⊕ CornerTriple c ⊕ {p : CornerTriple c // IsBoundarySide c p.1.1 p.1.2.2}

/-- The point of an arc at the parameter `s`. -/
noncomputable def arcPoint : CutArc c → ℝ → (Fin (c.1 + 1) → ℝ)
  | .inl p, s => trianglePoint p.1.1 p.1.2 p.1.2 (s / 6) (s / 6) (1 / 2 - s / 12)
  | .inr (.inl p), s => trianglePoint p.1.1 p.1.2.1 p.1.2.2 (2 / 3 - s / 4) (1 / 6) (1 / 6 + s / 4)
  | .inr (.inr p), s => trianglePoint p.1.1.1 p.1.1.2.1 p.1.1.2.2 (1 - s / 2) 0 (s / 2)

/-- The points of the arcs are points of the space. -/
theorem arcPoint_mem (k : CutArc c) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    arcPoint k s ∈ (listComplex c).space := by
  rcases k with ⟨⟨t, b⟩, ht, hb⟩ | ⟨⟨t, v, b⟩, ht, hv, hb, hvb⟩ | ⟨⟨⟨t, v, b⟩, ht, hv, hb, hvb⟩, -⟩
  · exact ht.trianglePoint_mem hb hb (by linarith) (by linarith) (by linarith)
      (fun h => absurd rfl h) fun _ => by ring
  · exact ht.trianglePoint_mem hv hb (by linarith) (by linarith) (by linarith)
      (fun _ => by ring) fun h => absurd h hvb
  · exact ht.trianglePoint_mem hv hb (by linarith) le_rfl (by linarith)
      (fun _ => by ring) fun h => absurd h hvb

/-- The arcs along the boundary lie in the boundary sides. -/
theorem arcPoint_mem_boundarySides (p : {p : CornerTriple c // IsBoundarySide c p.1.1 p.1.2.2})
    (s : ℝ) : arcPoint (.inr (.inr p)) s ∈ boundarySides c := by
  obtain ⟨⟨⟨t, v, b⟩, ht, -, hb, hvb⟩, hbd⟩ := p
  refine ⟨t, b, ht, hb, hbd, fun i hi => ?_⟩
  by_cases hit : i ∈ t
  · obtain rfl : i = b := by_contra fun hib => hi (Finset.mem_erase.2 ⟨hib, hit⟩)
    exact trianglePoint_snd hb hvb
  · exact trianglePoint_off hit

/-- The arcs along the boundary cover the boundary sides. -/
theorem exists_mem_arcPoint (hx : x ∈ (listComplex c).space) (hb : x ∈ boundarySides c) :
    ∃ p : {p : CornerTriple c // IsBoundarySide c p.1.1 p.1.2.2},
      x ∈ arcPoint (.inr (.inr p)) '' Icc 0 1 := by
  classical
  obtain ⟨t, b, ht, hb, hbd, h0⟩ := hb
  obtain ⟨v, w, hvw, he⟩ := Finset.card_eq_two.1
    (show (t.erase b).card = 2 by rw [Finset.card_erase_of_mem hb, ht.1])
  wlog hwv : x w ≤ x v generalizing v w
  · exact this w v hvw.symm (by rw [he, Finset.pair_comm]) (le_of_not_ge hwv)
  obtain ⟨hvb, hv⟩ := Finset.mem_erase.1 (by simp [he] : v ∈ t.erase b)
  have hsum := sum_eq_one hx h0
  rw [he, Finset.sum_pair hvw] at hsum
  have h1 := nonneg_of_mem hx w
  refine ⟨⟨⟨(t, v, b), ht, hv, hb, hvb⟩, hbd⟩, 2 * x w, ⟨by linarith, by linarith⟩,
    funext fun i => ?_⟩
  show trianglePoint t v b _ _ _ i = _
  by_cases hi : i ∈ t.erase b
  · obtain ⟨hib, hit⟩ := Finset.mem_erase.1 hi
    rw [he, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [trianglePoint_fst hit]
      linarith
    · rw [trianglePoint_other hit hvw.symm hib]
      ring
  · rw [h0 i hi]
    by_cases hit : i ∈ t
    · obtain rfl : i = b := by_contra fun hib => hi (Finset.mem_erase.2 ⟨hib, hit⟩)
      exact trianglePoint_snd hb hvb
    · exact trianglePoint_off hit

/-- The arcs are straight. -/
theorem arcPoint_eq (k : CutArc c) (s : ℝ) :
    arcPoint k s = (1 - s) • arcPoint k 0 + s • arcPoint k 1 := by
  rcases k with ⟨⟨t, b⟩, _⟩ | ⟨⟨t, v, b⟩, _⟩ | ⟨⟨⟨t, v, b⟩, _⟩, -⟩ <;>
    refine funext fun i => ?_ <;>
    simp only [arcPoint, trianglePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    split_ifs <;> ring

/-- A point of an arc is on the segment between its ends. -/
theorem arcPoint_mem_segment (k : CutArc c) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    arcPoint k s ∈ segment ℝ (arcPoint k 0) (arcPoint k 1) :=
  ⟨1 - s, s, by linarith, h0, by ring, (arcPoint_eq k s).symm⟩

/-- The segment between the ends of an arc lies in the space. -/
theorem segment_arcPoint_subset (k : CutArc c) :
    segment ℝ (arcPoint k 0) (arcPoint k 1) ⊆ (listComplex c).space := by
  rintro x ⟨p, q, hp, hq, hpq, rfl⟩
  obtain rfl : p = 1 - q := by linarith
  rw [← arcPoint_eq]
  exact arcPoint_mem k hq (by linarith)

variable (c) in
/-- The inner triangle of a triangle: all three coordinates are at least a sixth. -/
def innerTriangle (t : Finset (Fin (c.1 + 1))) : Set (Fin (c.1 + 1) → ℝ) :=
  {x | x ∈ (listComplex c).space ∧ (∀ i ∉ t, x i = 0) ∧ ∀ i ∈ t, 1 / 6 ≤ x i}

/-- The inner triangle is a disc; on the open disc all three coordinates exceed a sixth, on the
rim one of them is a sixth. -/
theorem exists_inner_disc (ht : IsTriangle c t) :
    ∃ δ : C((closedBall (0 : ℂ) 1), (listComplex c).space), Function.Injective δ ∧
      (∀ x : (listComplex c).space, x ∈ range δ ↔ (x : _ → ℝ) ∈ innerTriangle c t) ∧
      ∀ z : (closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 ↔ ∀ i ∈ t, 1 / 6 < (δ z : _ → ℝ) i := by
  classical
  have hcard : (t.map Canon.unitVertex).card = 3 := by rw [Finset.card_map, ht.1]
  obtain ⟨η, hη, hηr, hηo⟩ := exists_triangle_disc ((listComplex c).indep ht.mem_faces) hcard
    ((listComplex c).convexHull_subset_space ht.mem_faces)
  let θ : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ := fun x i =>
    x i / 2 + if i ∈ t then 1 / 6 else 0
  have hsupp : ∀ z, ∀ i ∉ t, (η z : _ → ℝ) i = 0 := fun z =>
    eq_zero_of_mem_convexHull (hηr.subset (mem_range_self z))
  have hθ : ∀ z, θ (η z : _ → ℝ) ∈ (listComplex c).space := fun z => by
    refine (ht.mem_space (fun i hi => ?_) (fun i hi => ?_) ?_).2
    · simp only [θ, if_pos hi]
      linarith [nonneg_of_mem (η z).2 i]
    · simp [θ, if_neg hi, hsupp z i hi]
    · rw [Finset.sum_congr rfl fun i hi => show θ (η z : _ → ℝ) i = (η z : _ → ℝ) i / 2 + 1 / 6 by
        simp [θ, if_pos hi], Finset.sum_add_distrib, ← Finset.sum_div,
        sum_eq_one (η z).2 (hsupp z), Finset.sum_const, ht.1]
      norm_num
  have hθc : Continuous θ := continuous_pi fun i => by fun_prop
  refine ⟨⟨fun z => ⟨θ (η z : _ → ℝ), hθ z⟩, by fun_prop⟩, fun z w h => hη (Subtype.ext ?_),
    fun x => ⟨?_, fun hx => ?_⟩, fun z => ⟨fun hz i hi => ?_, fun hz => ?_⟩⟩
  · funext i
    have : θ (η z : _ → ℝ) i = θ (η w : _ → ℝ) i := congrFun (congrArg Subtype.val h :) i
    simp only [θ] at this
    linarith
  · rintro ⟨z, rfl⟩
    refine ⟨hθ z, fun i hi => by simp [θ, if_neg hi, hsupp z i hi], fun i hi => ?_⟩
    show 1 / 6 ≤ θ (η z : _ → ℝ) i
    simp only [θ, if_pos hi]
    linarith [nonneg_of_mem (η z).2 i]
  · obtain ⟨hxK, hx0, hx6⟩ := hx
    set y : Fin (c.1 + 1) → ℝ := fun i => 2 * ((x : _ → ℝ) i - if i ∈ t then 1 / 6 else 0)
    have hy : y ∈ convexHull ℝ ((t.map Canon.unitVertex : Finset _) : Set _) := by
      refine (ht.mem_space (fun i hi => ?_) (fun i hi => ?_) ?_).1
      · simp only [y, if_pos hi]
        linarith [hx6 i hi]
      · simp [y, if_neg hi, hx0 i hi]
      · rw [Finset.sum_congr rfl fun i hi => show y i = 2 * (x : _ → ℝ) i - 1 / 3 by
          simp [y, if_pos hi]; ring, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_eq_one hxK hx0, Finset.sum_const, ht.1]
        norm_num
    obtain ⟨z, hz⟩ := hηr.superset hy
    refine ⟨z, Subtype.ext (funext fun i => ?_)⟩
    show θ (η z : _ → ℝ) i = _
    simp [θ, y, show ((η z : _ → ℝ)) = y from hz]
  · have hzo : (η z : _ → ℝ) ∈ Canon.openFace (t.map Canon.unitVertex) :=
      hηo.subset ⟨z, hz, rfl⟩
    show 1 / 6 < θ (η z : _ → ℝ) i
    simp only [θ, if_pos hi]
    linarith [(ht.mem_openFace_iff.1 hzo).1 i hi]
  · have hzo : (η z : _ → ℝ) ∈ Canon.openFace (t.map Canon.unitVertex) := by
      refine ht.mem_openFace_iff.2 ⟨fun i hi => ?_, hsupp z, sum_eq_one (η z).2 (hsupp z)⟩
      have h : 1 / 6 < θ (η z : _ → ℝ) i := hz i hi
      simp only [θ, if_pos hi] at h
      linarith
    obtain ⟨w, hw, he⟩ := hηo.superset hzo
    rwa [← hη (Subtype.ext he)]

/-- An arc does not return to a point. -/
theorem eq_of_arcPoint_eq_arcPoint (k : CutArc c) {s s' : ℝ} (h : arcPoint k s = arcPoint k s') :
    s = s' := by
  rcases k with ⟨⟨t, b⟩, ht, hb⟩ | ⟨⟨t, v, b⟩, ht, hv, hb, hvb⟩ |
    ⟨⟨⟨t, v, b⟩, ht, hv, hb, hvb⟩, hbd⟩
  · have := congrFun h b
    simp only [arcPoint, trianglePoint_fst hb] at this
    linarith
  · have := congrFun h v
    simp only [arcPoint, trianglePoint_fst hv] at this
    linarith
  · have := congrFun h v
    simp only [arcPoint, trianglePoint_fst hv] at this
    linarith

/-- An inner point of an arc lies on no other arc. -/
theorem eq_of_arcPoint_eq {k k' : CutArc c} {s s' : ℝ} (h0 : 0 < s) (h1 : s < 1) (h0' : 0 ≤ s')
    (h1' : s' ≤ 1) (h : arcPoint k s = arcPoint k' s') : k = k' := by
  rcases k with ⟨⟨t, b⟩, ht, hb⟩ | ⟨⟨t, a, b⟩, ht, ha, hb, hab⟩ |
    ⟨⟨⟨t, a, b⟩, ht, ha, hb, hab⟩, hbd⟩
  · have hval : ∀ i ∈ t, arcPoint k' s' i = if i = b then s / 6 else 1 / 2 - s / 12 :=
      fun i hi => by
        rw [← h]
        by_cases hib : i = b
        · rw [if_pos hib, hib]
          exact trianglePoint_fst hb
        · rw [if_neg hib]
          exact trianglePoint_other hi hib hib
    have hpos : ∀ i ∈ t, 0 < arcPoint k' s' i := fun i hi => by
      rw [hval i hi]
      split_ifs <;> linarith
    have hbv := hval b hb
    rw [if_pos rfl] at hbv
    rcases k' with ⟨⟨t', b'⟩, ht', hb'⟩ | ⟨⟨t', a', b'⟩, ht', ha', hb', hab'⟩ |
      ⟨⟨⟨t', a', b'⟩, ht', ha', hb', hab'⟩, hbd'⟩ <;>
      obtain rfl := eq_of_forall_pos ht ht' hpos (fun i hi => trianglePoint_off hi)
    · rcases eq_or_ne b b' with rfl | hne'
      · rfl
      · rw [arcPoint, trianglePoint_other hb hne' hne'] at hbv
        linarith
    · simp only [arcPoint, trianglePoint, hb, not_true_eq_false, if_false] at hbv
      split_ifs at hbv <;> linarith
    · have := hpos b' hb'
      rw [arcPoint, trianglePoint_snd hb' hab'] at this
      linarith
  · obtain ⟨w, hw, hwa, hwb, huniv⟩ := ht.exists_third ha hb hab
    have hva : arcPoint k' s' a = 2 / 3 - s / 4 := h ▸ trianglePoint_fst ha
    have hvb : arcPoint k' s' b = 1 / 6 := h ▸ trianglePoint_snd hb hab
    have hvw : arcPoint k' s' w = 1 / 6 + s / 4 := h ▸ trianglePoint_other hw hwa hwb
    have hpos : ∀ i ∈ t, 0 < arcPoint k' s' i := fun i hi => by
      rcases huniv i hi with rfl | rfl | rfl <;> linarith
    rcases k' with ⟨⟨t', b'⟩, ht', hb'⟩ | ⟨⟨t', a', b'⟩, ht', ha', hb', hab'⟩ |
      ⟨⟨⟨t', a', b'⟩, ht', ha', hb', hab'⟩, hbd'⟩ <;>
      obtain rfl := eq_of_forall_pos ht ht' hpos (fun i hi => trianglePoint_off hi)
    · simp only [arcPoint, trianglePoint, ha, hb, hw, not_true_eq_false, if_false] at hva hvb hvw
      split_ifs at hva hvb hvw <;> linarith
    · rcases huniv a' ha' with rfl | rfl | rfl
      · rcases huniv b' hb' with rfl | rfl | rfl
        · exact absurd rfl hab'
        · rfl
        · rw [arcPoint, trianglePoint_snd hb' hab'] at hvw
          linarith
      all_goals
        simp only [arcPoint, trianglePoint_fst ha'] at hvb hvw
        linarith
    · have := hpos b' hb'
      rw [arcPoint, trianglePoint_snd hb' hab'] at this
      linarith
  · obtain ⟨w, hw, hwa, hwb, huniv⟩ := ht.exists_third ha hb hab
    have hva : arcPoint k' s' a = 1 - s / 2 := h ▸ trianglePoint_fst ha
    have hvb : arcPoint k' s' b = 0 := h ▸ trianglePoint_snd hb hab
    have hvw : arcPoint k' s' w = s / 2 := h ▸ trianglePoint_other hw hwa hwb
    have hsub : ∀ (t' : Finset (Fin (c.1 + 1))), (∀ i ∉ t', arcPoint k' s' i = 0) →
        t.erase b ⊆ t' := fun t' ht0 i hi => by_contra fun hit' => by
      have := ht0 i hit'
      obtain ⟨hib, hit⟩ := Finset.mem_erase.1 hi
      rcases huniv i hit with rfl | rfl | rfl
      exacts [by linarith, hib rfl, by linarith]
    rcases k' with ⟨⟨t', b'⟩, ht', hb'⟩ | ⟨⟨t', a', b'⟩, ht', ha', hb', hab'⟩ |
      ⟨⟨⟨t', a', b'⟩, ht', ha', hb', hab'⟩, hbd'⟩ <;>
      obtain rfl := hbd t' ht' (hsub t' fun i hi => trianglePoint_off hi)
    · simp only [arcPoint, trianglePoint, ha, hb, hw, not_true_eq_false, if_false] at hva hvb hvw
      split_ifs at hva hvb hvw <;> linarith
    · simp only [arcPoint, trianglePoint, hb, not_true_eq_false, if_false] at hvb
      split_ifs at hvb <;> linarith
    · rcases huniv b' hb' with rfl | rfl | rfl
      · rw [arcPoint, trianglePoint_snd hb' hab'] at hva
        linarith
      · rcases huniv a' ha' with rfl | rfl | rfl
        · rfl
        · exact absurd rfl hab'
        · rw [arcPoint, trianglePoint_fst ha'] at hvw
          linarith
      · rw [arcPoint, trianglePoint_snd hb' hab'] at hvw
        linarith

/-- The rim of an inner triangle is covered by the arcs along it. -/
theorem exists_arcPoint_of_inner_rim (t : Triangle c) {x : Fin (c.1 + 1) → ℝ}
    (hx : x ∈ innerTriangle c t.1) {b : Fin (c.1 + 1)} (hb : b ∈ t.1) (hb6 : x b = 1 / 6) :
    ∃ k, ∃ s : unitInterval, arcPoint k s = x := by
  obtain ⟨hxK, hx0, hx6⟩ := hx
  obtain ⟨v₀, hv₀, hv₀b⟩ := Finset.exists_mem_ne (s := t.1) (by rw [t.2.1]; norm_num) b
  obtain ⟨w₀, hw₀, hw₀v, hw₀b, huniv₀⟩ := t.2.exists_third hv₀ hb hv₀b
  obtain ⟨v, w, hv, hvb, hw, hwv, hwb, huniv, hvw⟩ : ∃ v w, v ∈ t.1 ∧ v ≠ b ∧ w ∈ t.1 ∧
      w ≠ v ∧ w ≠ b ∧ (∀ i ∈ t.1, i = v ∨ i = b ∨ i = w) ∧ x w ≤ x v := by
    rcases le_total (x w₀) (x v₀) with h | h
    · exact ⟨v₀, w₀, hv₀, hv₀b, hw₀, hw₀v, hw₀b, huniv₀, h⟩
    · exact ⟨w₀, v₀, hw₀, hw₀b, hv₀, hw₀v.symm, hv₀b,
        fun i hi => (huniv₀ i hi).elim (fun h => Or.inr (Or.inr h))
          fun h => h.elim (fun h => Or.inr (Or.inl h)) Or.inl, h⟩
  have he : t.1.erase v = {b, w} := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hi => (huniv i hi.2).resolve_left hi.1,
      fun hi => hi.elim (fun h => h ▸ ⟨hvb.symm, hb⟩) fun h => h ▸ ⟨hwv, hw⟩⟩
  have hsum := sum_eq_one hxK hx0
  rw [← Finset.add_sum_erase t.1 _ hv, he, Finset.sum_pair hwb.symm, hb6] at hsum
  have h6 := hx6 w hw
  refine ⟨.inr (.inl ⟨(t.1, v, b), t.2, hv, hb, hvb⟩),
    ⟨4 * (2 / 3 - x v), by linarith, by linarith⟩, funext fun i => ?_⟩
  show trianglePoint t.1 v b _ _ _ i = _
  by_cases hi : i ∈ t.1
  · rcases huniv i hi with rfl | rfl | rfl
    · rw [trianglePoint_fst hi]
      ring
    · rw [trianglePoint_snd hi hvb, hb6]
    · rw [trianglePoint_other hi hwv hwb]
      linarith
  · rw [trianglePoint_off hi, hx0 i hi]

/-- The open cell of a vertex meets no arc. -/
theorem not_cellHeight_arcPoint_lt_one {v : Fin (c.1 + 1)} {k : CutArc c} {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) (hlt : cellHeight v (arcPoint k s) < 1)
    (hb : ∀ t a, IsTriangle c t → v ∈ t → a ∈ t → a ≠ v → IsBoundarySide c t a →
      ¬ ∀ i ∉ t.erase a, arcPoint k s i = 0) : False := by
  have hkill : ∀ j ≠ v, arcPoint k s v ≤ arcPoint k s j → False := fun j hj hle => by
    linarith [sub_le_cellHeight (x := arcPoint k s) hj]
  rcases k with ⟨⟨t, b⟩, ht, hbt⟩ | ⟨⟨t, a, b⟩, ht, hat, hbt, hab⟩ |
    ⟨⟨⟨t, a, b⟩, ht, hat, hbt, hab⟩, hbd⟩
  · obtain ⟨j, hj, hjv⟩ := Finset.exists_mem_ne (s := t.erase b)
      (by rw [Finset.card_erase_of_mem hbt, ht.1]; norm_num) v
    obtain ⟨hjb, hjt⟩ := Finset.mem_erase.1 hj
    refine hkill j hjv ?_
    simp only [arcPoint, trianglePoint_other hjt hjb hjb]
    simp only [trianglePoint]
    split_ifs <;> linarith
  · rcases eq_or_ne v a with hva | hva
    · have := mul_le_cellHeight (v := v) (b := 1 / 6)
        (arcPoint_mem (.inr (.inl ⟨(t, a, b), ht, hat, hbt, hab⟩)) h0 h1) ht
        (fun i hi => trianglePoint_off hi) (hva ▸ hat) fun i hi => by
          simp only [arcPoint, trianglePoint, hi, not_true_eq_false, if_false]
          split_ifs <;> linarith
      linarith
    · refine hkill a hva.symm ?_
      simp only [arcPoint, trianglePoint_fst hat]
      simp only [trianglePoint]
      split_ifs <;> linarith
  · rcases eq_or_ne v a with hva | hva
    · refine hb t b ht (hva ▸ hat) hbt (hva ▸ hab.symm) hbd fun i hi => ?_
      by_cases hit : i ∈ t
      · have hib : i = b := by_contra fun hib => hi (Finset.mem_erase.2 ⟨hib, hit⟩)
        subst hib
        exact trianglePoint_snd hit hab
      · exact trianglePoint_off hit
    · refine hkill a hva.symm ?_
      simp only [arcPoint, trianglePoint_fst hat]
      simp only [trianglePoint]
      split_ifs <;> linarith

/-- The open inner triangles meet no arc. -/
theorem not_forall_lt_arcPoint (t : Triangle c) {k : CutArc c} {s : ℝ} (h1 : s ≤ 1) :
    ¬ ∀ i ∈ t.1, 1 / 6 < arcPoint k s i := by
  intro h6
  have hpos : ∀ i ∈ t.1, 0 < arcPoint k s i := fun i hi => by linarith [h6 i hi]
  rcases k with ⟨⟨t', b⟩, ht, hbt⟩ | ⟨⟨t', a, b⟩, ht, hat, hbt, hab⟩ |
    ⟨⟨⟨t', a, b⟩, ht, hat, hbt, hab⟩, hbd⟩ <;>
    obtain rfl := eq_of_forall_pos t.2 ht hpos (fun i hi => trianglePoint_off hi) <;>
    have := h6 b hbt
  · rw [arcPoint, trianglePoint_fst hbt] at this
    linarith
  all_goals
    rw [arcPoint, trianglePoint_snd hbt hab] at this
    linarith

/-- An arc with an inner point in the cell of a vertex lies in it. -/
theorem cellHeight_arcPoint_le_one {v : Fin (c.1 + 1)} {k : CutArc c} {s s' : ℝ} (h0 : 0 < s)
    (h1 : s < 1) (h0' : 0 ≤ s') (h1' : s' ≤ 1) (hH : cellHeight v (arcPoint k s) ≤ 1) :
    cellHeight v (arcPoint k s') ≤ 1 := by
  have hle : ∀ j, arcPoint k s j ≤ arcPoint k s v := fun j => by
    rcases eq_or_ne j v with rfl | hj
    exacts [le_rfl, by linarith [sub_le_cellHeight (x := arcPoint k s) hj]]
  have hX := arcPoint_mem k h0.le h1.le
  rcases k with ⟨⟨t, b⟩, ht, hb⟩ | ⟨⟨t, a, b⟩, ht, ha, hb, hab⟩ |
    ⟨⟨⟨t, a, b⟩, ht, ha, hb, hab⟩, hbd⟩
  · have hvt := mem_of_cellHeight_le_one hX (fun i hi => trianglePoint_off hi) hH
    obtain ⟨j, hj⟩ := Finset.card_pos.1
      (show 0 < (t.erase b).card by rw [Finset.card_erase_of_mem hb, ht.1]; norm_num)
    obtain ⟨hjb, hjt⟩ := Finset.mem_erase.1 hj
    have hvb : v ≠ b := fun hvb => by
      have := hle j
      simp only [arcPoint, trianglePoint_other hjt hjb hjb, hvb, trianglePoint_fst hb] at this
      linarith
    refine cellHeight_le_one (arcPoint_mem _ h0' h1') ht (fun i hi => trianglePoint_off hi) hvt
      (fun i hi => ?_) hb ?_
    · simp only [arcPoint, trianglePoint_other hvt hvb hvb]
      simp only [trianglePoint, hi, not_true_eq_false, if_false]
      split_ifs <;> linarith
    · simp only [arcPoint, trianglePoint_fst hb]
      linarith
  all_goals
    have hva : v = a := by
      by_contra hva
      have := hle a
      simp only [arcPoint, trianglePoint_fst ha] at this
      simp only [trianglePoint] at this
      split_ifs at this <;> linarith
    refine cellHeight_le_one (arcPoint_mem _ h0' h1') ht (fun i hi => trianglePoint_off hi)
      (hva ▸ ha) (fun i hi => ?_) hb ?_
    · simp only [hva, arcPoint, trianglePoint_fst ha]
      simp only [trianglePoint, hi, not_true_eq_false, if_false]
      split_ifs <;> linarith
    · simp only [arcPoint, trianglePoint_snd hb hab]
      linarith

/-- An arc with an inner point in an inner triangle lies in it. -/
theorem arcPoint_mem_innerTriangle (t : Triangle c) {k : CutArc c} {s s' : ℝ} (h0 : 0 < s)
    (h1 : s < 1) (h0' : 0 ≤ s') (h1' : s' ≤ 1) (hmem : arcPoint k s ∈ innerTriangle c t.1) :
    arcPoint k s' ∈ innerTriangle c t.1 := by
  obtain ⟨-, hx0, hx6⟩ := hmem
  have hpos : ∀ i ∈ t.1, 0 < arcPoint k s i := fun i hi =>
    lt_of_lt_of_le (by norm_num) (hx6 i hi)
  rcases k with ⟨⟨t', b⟩, ht, hb⟩ | ⟨⟨t', a, b⟩, ht, ha, hb, hab⟩ |
    ⟨⟨⟨t', a, b⟩, ht, ha, hb, hab⟩, hbd⟩ <;>
    obtain rfl := eq_of_forall_pos t.2 ht hpos (fun i hi => trianglePoint_off hi) <;>
    have hb6 := hx6 b hb
  · change 1 / 6 ≤ arcPoint _ _ b at hb6
    rw [arcPoint, trianglePoint_fst hb] at hb6
    linarith
  · refine ⟨arcPoint_mem _ h0' h1', fun i hi => trianglePoint_off hi, fun i hi => ?_⟩
    show 1 / 6 ≤ trianglePoint _ _ _ _ _ _ i
    simp only [trianglePoint, hi, not_true_eq_false, if_false]
    split_ifs <;> linarith
  · change 1 / 6 ≤ arcPoint _ _ b at hb6
    rw [arcPoint, trianglePoint_snd hb hab] at hb6
    linarith

end NormalSurfaces.Conjugacy
