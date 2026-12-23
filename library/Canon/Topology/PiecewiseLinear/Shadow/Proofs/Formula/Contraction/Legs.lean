/-
The legs of germs at the two ends of an edge and at the two ends of a corner.
-/
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# Opposite legs

A leg turned to the other end of its edge is the opposite leg.  The triangles of a corner follow
one another round the vertex across edges that are not singular, each of which is in two of them
at most, so orientations of the regions make the two legs at the ends of a corner opposite: at a
vertex of valence two the germs carry opposite legs, and at a true vertex the legs joined in the
planar tetrahedral graph are opposite.

## Main results

* `Geometry.SimplicialComplex.germLeg_swap`: the other end of an edge.
* `Geometry.SimplicialComplex.germLeg_eq_negLeg`: the two ends of a corner.
* `Geometry.SimplicialComplex.germLeg_pairNumbering`,
  `Geometry.SimplicialComplex.germLeg_quadNumbering`: the legs at the vertices of a frame.
-/

open TensorCat Set

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}

/-- An ordered triangle has three distinct points and is a face. -/
theorem isOrderedFace_triple {w x y : E} :
    T.IsOrderedFace ![w, x, y] ↔ w ≠ x ∧ w ≠ y ∧ x ≠ y ∧ ({w, x, y} : Finset E) ∈ T.faces := by
  have h : Finset.univ.image ![w, x, y] = ({w, x, y} : Finset E) := by
    ext u
    simp [Fin.exists_fin_succ, eq_comm]
  simp only [IsOrderedFace, h, Function.Injective]
  constructor
  · rintro ⟨hi, hf⟩
    exact ⟨fun e => absurd (@hi 0 1 e) (by decide), fun e => absurd (@hi 0 2 e) (by decide),
      fun e => absurd (@hi 1 2 e) (by decide), hf⟩
  · rintro ⟨h₁, h₂, h₃, hf⟩
    refine ⟨?_, hf⟩
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- The sign changes when the first two points change places. -/
theorem RegionOrientation.toFun_swap (ε : T.RegionOrientation) (w x y : E) :
    ε.toFun ![x, w, y] = -ε.toFun ![w, x, y] := by
  have h := ε.toFun_comp_perm ![w, x, y] (Equiv.swap 0 1)
  have e : (![w, x, y] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 1 = ![x, w, y] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e] at h
  simpa using h

/-- The sign changes when the last two points change places. -/
theorem RegionOrientation.toFun_swap_last (ε : T.RegionOrientation) (w x y : E) :
    ε.toFun ![w, y, x] = -ε.toFun ![w, x, y] := by
  have h := ε.toFun_comp_perm ![w, x, y] (Equiv.swap 1 2)
  have e : (![w, x, y] : Fin 3 → E) ∘ Equiv.swap (1 : Fin 3) 2 = ![w, y, x] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e] at h
  simpa using h

variable {ι : Type*} (ε : T.RegionOrientation) (col : Finset E → ι)

/-- A leg turned to the other end of its edge is opposite. -/
theorem germLeg_swap {w x y : E} (h : T.IsOrderedFace ![w, x, y]) :
    germLeg ε col x w y = negLeg (germLeg ε col w x y) := by
  have e := ε.toFun_swap w x y
  rcases ε.toFun_eq_one_or _ h with h' | h' <;>
    simp [germLeg, negLeg, e, h', Finset.insert_comm x w]

/-- The triangles met on leaving the triangle `w a y` at the vertex `w` through the edges that
are not singular, each with the point entered by and the point left by. -/
inductive CornerWalk (T : SimplicialComplex ℝ E) (w a y : E) : E → E → Prop
  | refl : CornerWalk T w a y a y
  | step {p q r : E} : CornerWalk T w a y p q → ¬T.IsSingularEdge w q →
      T.IsOrderedFace ![w, q, r] → r ≠ p → CornerWalk T w a y q r

variable {ε col}

/-- A walk stays on ordered triangles. -/
theorem CornerWalk.isOrderedFace {w a y p q : E} (h : CornerWalk T w a y p q)
    (h₀ : T.IsOrderedFace ![w, a, y]) : T.IsOrderedFace ![w, p, q] := by
  induction h with
  | refl => exact h₀
  | step _ _ hr _ => exact hr

/-- Along a walk the orientation of the regions is kept. -/
theorem CornerWalk.toFun_eq {w a y p q : E} (h : CornerWalk T w a y p q)
    (h₀ : T.IsOrderedFace ![w, a, y]) : ε.toFun ![w, p, q] = ε.toFun ![w, a, y] := by
  induction h with
  | refl => rfl
  | @step p q r hpq hq hr hrp e =>
    obtain ⟨hwp, hwq, hpq', hf⟩ := isOrderedFace_triple.1 (hpq.isOrderedFace h₀)
    obtain ⟨-, hwr, hqr, hf'⟩ := isOrderedFace_triple.1 hr
    have hs : T.IsOrderedFace ![p, w, q] :=
      isOrderedFace_triple.2 ⟨hwp.symm, hpq', hwq, by rwa [Finset.insert_comm]⟩
    have hr' : T.IsOrderedFace ![r, w, q] := by
      refine isOrderedFace_triple.2 ⟨hwr.symm, hqr.symm, hwq, ?_⟩
      rwa [Finset.insert_comm, Finset.pair_comm r q]
    have o := ε.opposite p r w q hrp.symm hq hs hr'
    rw [ε.toFun_swap w p q, ε.toFun_swap w r q, ε.toFun_swap_last w q r, neg_neg] at o
    omega

omit [AddCommGroup E] [Module ℝ E] in
/-- A triangle with two given vertices has a third. -/
theorem exists_third {t : Finset E} {w z : E} (ht : t.card = 3) (hw : w ∈ t) (hz : z ∈ t)
    (hwz : w ≠ z) : ∃ r, r ≠ w ∧ r ≠ z ∧ t = {w, z, r} := by
  have hc : (t \ {w, z}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hw, hz]),
      Finset.card_pair hwz, ht]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 hc
  have hm : r ∈ t \ {w, z} := hr ▸ Finset.mem_singleton_self r
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  refine ⟨r, hm.2.1, hm.2.2, ?_⟩
  symm
  refine Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hw, hz, hm.1]) ?_
  rw [ht, Finset.card_insert_of_notMem (by simp [hwz, Ne.symm hm.2.1]),
    Finset.card_pair (Ne.symm hm.2.2)]

/-- An edge that is not singular is in two triangles at most. -/
theorem eq_or_eq_of_not_isSingularEdge {w p : E} {s t u : Finset E} (hwp : w ≠ p)
    (hp : ¬T.IsSingularEdge w p) (hsu : s ≠ u)
    (hs : s ∈ T.faces ∧ s.card = 3 ∧ w ∈ s ∧ p ∈ s)
    (ht : t ∈ T.faces ∧ t.card = 3 ∧ w ∈ t ∧ p ∈ t)
    (hu : u ∈ T.faces ∧ u.card = 3 ∧ w ∈ u ∧ p ∈ u) : t = s ∨ t = u := by
  by_contra hne
  obtain ⟨hts, htu⟩ := not_or.1 hne
  refine hp ⟨hwp, le_trans ?_ (Set.encard_le_encard (s := ({s, t, u} : Set (Finset E))) ?_)⟩
  · rw [Set.encard_insert_of_notMem (by simp [Ne.symm hts, hsu]), Set.encard_pair htu]
    norm_num
  · rintro v (rfl | rfl | rfl) <;> assumption

/-- The walk reaches every triangle of the corner of its first one. -/
theorem CornerWalk.exists_of_sameCorner {w a y : E} (ha : T.IsSingularEdge w a)
    (h₀ : T.IsOrderedFace ![w, a, y]) {t : Finset E} (h : T.SameCorner w {w, a, y} t) :
    ∃ p q, CornerWalk T w a y p q ∧ t = {w, p, q} := by
  induction h with
  | refl => exact ⟨a, y, .refl, rfl⟩
  | @tail s t _ hst ih =>
    obtain ⟨p, q, hpq, rfl⟩ := ih
    obtain ⟨hs, ht, hsc, htc, z, hz, hwz, hns⟩ := hst
    have hzs : z ∈ ({w, p, q} : Finset E) ∧ z ∈ t := Finset.mem_inter.1 (hz ▸ by simp)
    have hwt : w ∈ t := (Finset.mem_inter.1 (hz ▸ by simp : w ∈ ({w, p, q} : Finset E) ∩ t)).2
    have hne : ({w, p, q} : Finset E) ≠ t := by
      rintro rfl
      rw [Finset.inter_self] at hz
      simp [hz, Finset.card_pair hwz] at hsc
    obtain ⟨hwp, hwq, hpq', -⟩ := isOrderedFace_triple.1 (hpq.isOrderedFace h₀)
    rcases Finset.mem_insert.1 hzs.1 with rfl | hz'
    · exact absurd rfl hwz
    rcases Finset.mem_insert.1 hz' with rfl | hz''
    · cases hpq with
      | refl => exact absurd ha hns
      | @step o _ _ hprev _ _ hro =>
        have ho := hprev.isOrderedFace h₀
        obtain ⟨hwo, -, hop, hf⟩ := isOrderedFace_triple.1 ho
        have hsu : ({w, z, q} : Finset E) ≠ {w, o, z} := fun e => by
          have : q ∈ ({w, o, z} : Finset E) := e ▸ by simp
          simp [hwq.symm, hro, hpq'.symm] at this
        rcases eq_or_eq_of_not_isSingularEdge hwp hns hsu ⟨hs, hsc, by simp, by simp⟩
            ⟨ht, htc, hwt, hzs.2⟩ ⟨hf, by simp [Finset.card_insert_of_notMem, hwo, hwp, hop],
              by simp, by simp⟩ with e | e
        · exact absurd e.symm hne
        · exact ⟨o, z, hprev, e⟩
    · obtain rfl : z = q := Finset.mem_singleton.1 hz''
      obtain ⟨r, hrw, hrz, rfl⟩ := exists_third htc hwt hzs.2 hwz
      refine ⟨z, r, .step hpq hns (isOrderedFace_triple.2 ⟨hwz, hrw.symm, hrz.symm, ht⟩) ?_, rfl⟩
      rintro rfl
      exact hne (by rw [Finset.pair_comm r z])

variable (ε) in
/-- **The two ends of a corner carry opposite legs.** -/
theorem germLeg_eq_negLeg (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) {w a b y y' : E}
    (ha : T.IsSingularEdge w a) (hb : T.IsSingularEdge w b) (hab : a ≠ b)
    (h₀ : T.IsOrderedFace ![w, a, y]) (h₁ : T.IsOrderedFace ![w, b, y'])
    (h : T.SameCorner w {w, a, y} {w, b, y'}) :
    germLeg ε col w b y' = negLeg (germLeg ε col w a y) := by
  obtain ⟨p, q, hw, e⟩ := CornerWalk.exists_of_sameCorner ha h₀ h
  have hf := hw.isOrderedFace h₀
  have es := hw.toFun_eq (ε := ε) h₀
  obtain ⟨hwb, hwy, hby, -⟩ := isOrderedFace_triple.1 h₁
  obtain ⟨hwp, hwq, hpq, -⟩ := isOrderedFace_triple.1 hf
  have hb' : b = p ∨ b = q := by
    have : b ∈ ({w, p, q} : Finset E) := e ▸ by simp
    simpa [hwb.symm] using this
  have hy' : y' = p ∨ y' = q := by
    have : y' ∈ ({w, p, q} : Finset E) := e ▸ by simp
    simpa [hwy.symm] using this
  rcases hb' with rfl | rfl
  · cases hw with
    | refl => exact absurd rfl hab
    | step _ hns _ _ => exact absurd hb hns
  · obtain rfl : y' = p := hy'.resolve_right hby.symm
    have hc : col {w, b, y'} = col {w, a, y} := (hcol w _ _ h).symm
    rw [ε.toFun_swap_last w b y'] at es
    rcases ε.toFun_eq_one_or _ h₀ with h' | h' <;> simp [h'] at es <;>
      simp [germLeg, negLeg, hc, h', es]
    all_goals omega

variable (ε) (F : T.GermFrame)

/-- The triangles of a frame at the germ `w x` are ordered triangles. -/
theorem GermFrame.isOrderedFace_side {w x : E} (h : T.IsSingularEdge w x) (i : Fin 3) :
    T.IsOrderedFace ![w, x, F.side w x i] :=
  ((F.side_spec w x h).2 _).2 ⟨i, rfl⟩

/-- A numbering whose range has as many members as its domain is injective. -/
theorem injective_of_range_ncard {α : Type*} {n : ℕ} (f : Fin n → α) {S : Set α}
    (h : range f = S) (hn : S.ncard = n) : Function.Injective f := by
  classical
  have : Finset.card (Finset.univ.image f) = (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, h, hn]
  exact fun i j e => (Finset.card_image_iff.1 this) (by simp) (by simp) e

/-- The two germs at a vertex of valence two carry opposite legs in opposite orders. -/
theorem germLeg_pairNumbering (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) {w : E}
    (hw : (T.branches w).ncard = 2) (j : Fin 3) :
    germLeg ε col w (F.pairNumbering w 1) (F.side w (F.pairNumbering w 1) j.rev) =
      negLeg (germLeg ε col w (F.pairNumbering w 0) (F.side w (F.pairNumbering w 0) j)) := by
  have hs : ∀ i, T.IsSingularEdge w (F.pairNumbering w i) := fun i =>
    (F.pair_spec w hw).1.subset ⟨i, rfl⟩
  exact germLeg_eq_negLeg ε hcol (hs 0) (hs 1)
    ((injective_of_range_ncard _ (F.pair_spec w hw).1 hw).ne (by decide))
    (F.isOrderedFace_side (hs 0) j) (F.isOrderedFace_side (hs 1) j.rev) ((F.pair_spec w hw).2 j)

/-- The legs joined in the planar tetrahedral graph at a true vertex are opposite. -/
theorem germLeg_quadNumbering (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) {w : E}
    (hw : (T.branches w).ncard = 4) {p q : Fin 4} {i j : Fin 3} (hp : planarTarget p i = q)
    (hq : planarTarget q j = p) :
    germLeg ε col w (F.quadNumbering w q) (F.side w (F.quadNumbering w q) j) =
      negLeg (germLeg ε col w (F.quadNumbering w p) (F.side w (F.quadNumbering w p) i)) := by
  have hs : ∀ i, T.IsSingularEdge w (F.quadNumbering w i) := fun i =>
    (F.quad_spec w hw).1.subset ⟨i, rfl⟩
  refine germLeg_eq_negLeg ε hcol (hs p) (hs q)
    ((injective_of_range_ncard _ (F.quad_spec w hw).1 hw).ne ?_) (F.isOrderedFace_side (hs p) i)
    (F.isOrderedFace_side (hs q) j) ((F.quad_spec w hw).2 p q i j hp hq)
  rintro rfl
  exact (by decide : ∀ p i, planarTarget p i ≠ p) p i hp

end Geometry.SimplicialComplex

end
