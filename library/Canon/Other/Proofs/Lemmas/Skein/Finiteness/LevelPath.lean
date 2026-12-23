import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ModelStar
import Canon.Other.Proofs.Lemmas.Topology.AvoidingHomotopy

/-!
# Paths across the levels of a graph model

A path in the middle surface that crosses the levels a finite number of times passes through stars
and middle rectangles in turn. When it stays below a point of one level as often as it crosses that
level, the list of the crossings determines it up to homotopy relative to its ends in the surface
without that point.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set

namespace Canon.Skein

open BandModel (Plane)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o) (c : Γ.Edge → ℝ) (e₀ : Γ.Edge) (a : ℝ)

/-- The rectangle of an edge less, for the edge `e₀`, its level from `a` upwards. -/
def cutDomain (e : Γ.Edge) : Set Plane :=
  ↑(Γ.middleDomain (.inr e)) ∩ {p | e = e₀ → p 0 = c e → p 1 < a}

/-- The points of a cut rectangle. -/
def cutRect (e : Γ.Edge) : Set Γ.middleSurface :=
  Γ.pieceAt (.inr e) '' Γ.cutDomain c e₀ a e

/-- On `[u, b]` the path starts in the star of `v`, crosses the levels of the listed edges in the
listed directions, `true` towards larger first coordinates, staying below the point at `a` on the
level of `e₀`, and ends in the star of `w`. -/
inductive Crosses (P : ℝ → Γ.middleSurface) :
    ℝ → ℝ → Γ.Vertex → List (Γ.Edge × Bool) → Γ.Vertex → Prop
  | nil {u b : ℝ} {v : Γ.Vertex} (hub : u ≤ b) (h : P '' Icc u b ⊆ Γ.star c v) :
      Crosses P u b v [] v
  | cons {u u₁ u₂ b : ℝ} {v w : Γ.Vertex} (x : Γ.Edge × Bool) {l : List (Γ.Edge × Bool)}
      (hu₁ : u ≤ u₁) (hu₂ : u₁ ≤ u₂) (h : P '' Icc u u₁ ⊆ Γ.star c v)
      (h₁ : P u₁ ∈ Γ.halfRect c (x.1, !x.2)) (h₂ : P u₂ ∈ Γ.halfRect c x)
      (hrect : P '' Icc u₁ u₂ ⊆ Γ.cutRect c e₀ a x.1)
      (ht : Crosses P u₂ b (Γ.endPoint x) l w) : Crosses P u b v (x :: l) w

/-- The sets through which a path with given crossings passes in turn. -/
def crossingSet : Γ.Vertex → List (Γ.Edge × Bool) → ℕ → Set Γ.middleSurface
  | v, _, 0 => Γ.star c v
  | _, x :: _, 1 => Γ.cutRect c e₀ a x.1
  | _, x :: l, n + 2 => crossingSet (Γ.endPoint x) l n
  | v, [], _ + 1 => Γ.star c v

/-- The half rectangles in which a path with given crossings passes from one set to the next. -/
def crossingGate : List (Γ.Edge × Bool) → ℕ → Set Γ.middleSurface
  | x :: _, 0 => Γ.halfRect c (x.1, !x.2)
  | x :: _, 1 => Γ.halfRect c x
  | _ :: l, n + 2 => crossingGate l n
  | [], _ => ∅

variable {Γ c e₀ a}

/-- A half rectangle lies in the star of its end. -/
lemma halfRect_subset_star (x : Γ.Edge × Bool) :
    Γ.halfRect c x ⊆ Γ.star c (Γ.endPoint x) := fun _ hy =>
  .inr (mem_iUnion.2 ⟨⟨x, rfl⟩, hy⟩)

/-- A half rectangle lies in the cut rectangle of its edge. -/
lemma halfRect_subset_cutRect (x : Γ.Edge × Bool) :
    Γ.halfRect c x ⊆ Γ.cutRect c e₀ a x.1 := by
  refine image_mono fun p hp => ⟨hp.1, fun _ h => ?_⟩
  have h' : 0 < endSign x.2 * (p 0 - c x.1) := hp.2
  rw [h, sub_self, mul_zero] at h'
  exact absurd h' (lt_irrefl 0)

/-- A half rectangle is path connected. -/
lemma isPathConnected_halfRect (hc : ∀ e, |c e| ≤ 1) (x : Γ.Edge × Bool) :
    IsPathConnected (Γ.halfRect c x) := by
  refine (Γ.isSimplyConnected_image_pieceAt ((Γ.convex_middleDomain _).inter ?_)
    ⟨!₂[endSign x.2 * (7 / 4), 0], ?_, ?_⟩ inter_subset_left).isPathConnected
  · intro p hp q hq s t hs ht hst
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    obtain rfl : t = 1 - s := by linarith
    rcases hs.eq_or_lt with rfl | hs
    · simpa using hq
    · nlinarith [mul_pos hs hp, mul_nonneg ht hq.le]
  · refine ⟨?_, ?_⟩ <;> cases x.2 <;> simp [endSign] <;> norm_num [abs_lt]
  · obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc x.1)
    cases x.2 <;> simp [endSign] <;> linarith

/-- A cut rectangle is simply connected. -/
theorem isSimplyConnected_cutRect (ha : |a| < 1) (hc : ∀ e, |c e| ≤ 1) (e : Γ.Edge) :
    IsSimplyConnected (Γ.cutRect c e₀ a e) := by
  have hU : Γ.cutDomain c e₀ a e ⊆ Γ.middleDomain (.inr e) := inter_subset_left
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc e)
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha
  set b : Plane := !₂[c e, (a - 1) / 2] with hbdef
  have hb : b ∈ Γ.cutDomain c e₀ a e :=
    ⟨⟨by show |b 0| < 2; simp [hbdef]; exact abs_lt.2 ⟨by linarith, by linarith⟩,
      by show |b 1| < 1; simp [hbdef]; exact abs_lt.2 ⟨by linarith, by linarith⟩⟩,
      fun _ _ => by simp [hbdef]; linarith⟩
  have hstar : StarConvex ℝ b (Γ.cutDomain c e₀ a e) := by
    intro p hp r t hr ht hrt
    refine ⟨(Γ.convex_middleDomain _) hb.1 hp.1 hr ht hrt, fun he h0 => ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    have hb0 : b 0 = c e := by simp [hbdef]
    have hb1 : b 1 < a := by simp [hbdef]; linarith
    rcases ht.eq_or_lt with rfl | ht
    · obtain rfl : r = 1 := by linarith
      simpa using hb1
    · have hp0 : p 0 = c e := by
        rw [hb0] at h0
        obtain rfl : r = 1 - t := by linarith
        exact mul_left_cancel₀ ht.ne' (by linarith)
      have := hp.2 he hp0
      obtain rfl : r = 1 - t := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hb1.le hr]
  have hsub' : Γ.cutDomain c e₀ a e ⊆ (Γ.middleChart (.inr e)).symm.source := by
    rw [OpenPartialHomeomorph.symm_source, Γ.middleChart_target]; exact hU
  have hemb := ((Γ.middleChart (.inr e)).symm.isOpenEmbedding_restrict).isEmbedding
  have himg : Γ.cutRect c e₀ a e = (Γ.middleChart (.inr e)).symm.source.domRestrict
      (Γ.middleChart (.inr e)).symm '' (Subtype.val ⁻¹' Γ.cutDomain c e₀ a e) := by
    rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hsub']; rfl
  rw [himg, hemb.isSimplyConnected_image,
    ← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hsub']
  have := hstar.contractibleSpace ⟨b, hb⟩
  exact (inferInstance : SimplyConnectedSpace (Γ.cutDomain c e₀ a e))

/-- The point at `a` on the level of `e₀` is in no star and no cut rectangle. -/
lemma pieceAt_notMem (hc : ∀ e, |c e| ≤ 1) (ha : |a| < 1) :
    (∀ v, Γ.pieceAt (.inr e₀) !₂[c e₀, a] ∉ Γ.star c v) ∧
      ∀ e, Γ.pieceAt (.inr e₀) !₂[c e₀, a] ∉ Γ.cutRect c e₀ a e := by
  have hm : !₂[c e₀, a] ∈ Γ.middleDomain (.inr e₀) := by
    refine ⟨?_, ?_⟩
    · simp; linarith [hc e₀]
    · simpa using ha
  refine ⟨fun v h => ?_, fun e => ?_⟩
  · obtain ⟨s, -, hs⟩ := (pieceAt_mem_star_iff hc hm).1 h
    simp at hs
  · rintro ⟨p, hp, he⟩
    rcases Γ.glued_of_pieceAt_eq hp.1 hm he with ⟨h', rfl⟩ | ⟨e', s, -, h', -⟩ | ⟨e', s, -, h', -⟩
    · cases Sum.inr.inj h'
      have := hp.2 rfl (by simp)
      simp at this
    all_goals exact absurd h' (by simp)

namespace Crosses

variable {P : ℝ → Γ.middleSurface} {u m b : ℝ} {v w z : Γ.Vertex}
  {l l' : List (Γ.Edge × Bool)}

/-- The ends of the interval are in order. -/
lemma le (h : Γ.Crosses c e₀ a P u b v l w) : u ≤ b := by
  induction h with
  | nil hub => exact hub
  | cons x hu₁ hu₂ _ _ _ _ _ ih => linarith

/-- Crossings on neighbouring intervals are appended. -/
lemma trans (h : Γ.Crosses c e₀ a P u m v l w) (h' : Γ.Crosses c e₀ a P m b w l' z) :
    Γ.Crosses c e₀ a P u b v (l ++ l') z := by
  induction h with
  | @nil u m v hub h =>
    cases h' with
    | nil hub' h'' =>
      refine .nil (hub.trans hub') ?_
      rw [← Icc_union_Icc_eq_Icc hub hub', image_union]
      exact union_subset h h''
    | cons x hu₁ hu₂ h'' h₁ h₂ hr ht =>
      refine .cons x (hub.trans hu₁) hu₂ ?_ h₁ h₂ hr ht
      rw [← Icc_union_Icc_eq_Icc hub hu₁, image_union]
      exact union_subset h h''
  | cons x hu₁ hu₂ h h₁ h₂ hr _ ih => exact .cons x hu₁ hu₂ h h₁ h₂ hr (ih h')

/-- The path starts and ends in the stars of its first and last vertices. -/
lemma mem_star_ends (h : Γ.Crosses c e₀ a P u b v l w) :
    P u ∈ Γ.star c v ∧ P b ∈ Γ.star c w := by
  induction h with
  | nil hub h => exact ⟨h ⟨_, left_mem_Icc.2 hub, rfl⟩, h ⟨_, right_mem_Icc.2 hub, rfl⟩⟩
  | cons x hu₁ _ h _ _ _ _ ih => exact ⟨h ⟨_, left_mem_Icc.2 hu₁, rfl⟩, ih.2⟩

/-- A path that crosses below the point misses it. -/
lemma ne (hc : ∀ e, |c e| ≤ 1) (ha : |a| < 1) (h : Γ.Crosses c e₀ a P u b v l w) :
    ∀ t ∈ Icc u b, P t ≠ Γ.pieceAt (.inr e₀) !₂[c e₀, a] := by
  obtain ⟨hs, hr⟩ := pieceAt_notMem (Γ := Γ) (e₀ := e₀) hc ha
  induction h with
  | nil hub h => exact fun t ht he => hs _ (he ▸ h ⟨t, ht, rfl⟩)
  | @cons u u₁ u₂ b v w x l hu₁ hu₂ h h₁ h₂ hrect _ ih =>
    intro t ht he
    rcases le_total t u₁ with h' | h'
    · exact hs _ (he ▸ h ⟨t, ⟨ht.1, h'⟩, rfl⟩)
    rcases le_total t u₂ with h'' | h''
    · exact hr _ (he ▸ hrect ⟨t, ⟨h', h''⟩, rfl⟩)
    · exact ih t ⟨h'', ht.2⟩ he

/-- Cut points of a path with given crossings. -/
lemma exists_cuts (hc : ∀ e, |c e| ≤ 1) (h : Γ.Crosses c e₀ a P u b v l w) :
    ∃ t : ℕ → ℝ, t 0 = u ∧ t (2 * l.length + 1) = b ∧ (∀ i, t i ∈ Icc u b) ∧
      (∀ i ≤ 2 * l.length,
        P '' uIcc (t i) (t (i + 1)) ⊆ Γ.crossingSet c e₀ a v l i) ∧
      ∀ i < 2 * l.length, P (t (i + 1)) ∈ Γ.crossingGate c l i ∧
        Γ.crossingGate c l i ⊆
          Γ.crossingSet c e₀ a v l i ∩ Γ.crossingSet c e₀ a v l (i + 1) ∧
        IsPathConnected (Γ.crossingGate c l i) := by
  induction h with
  | @nil u b v hub h =>
    refine ⟨fun i => if i = 0 then u else b, rfl, by simp, fun i => by
      dsimp only; split_ifs <;> simp [hub], fun i hi => ?_, fun i hi => absurd hi (by simp)⟩
    obtain rfl : i = 0 := by simpa using hi
    simpa [crossingSet, uIcc_of_le hub] using h
  | @cons u u₁ u₂ b v w x l hu₁ hu₂ h h₁ h₂ hrect ht ih =>
    obtain ⟨t, ht₀, htn, htm, hset, hgate⟩ := ih
    have hb : u₂ ≤ b := ht.le
    set t' : ℕ → ℝ := fun i => if i = 0 then u else if i = 1 then u₁ else t (i - 2) with ht'
    have ht'2 : ∀ i, t' (i + 2) = t i := fun i => by simp [ht']
    have hv : v = Γ.endPoint (x.1, !x.2) :=
      eq_of_mem_star hc (h ⟨u₁, ⟨hu₁, le_rfl⟩, rfl⟩) (halfRect_subset_star _ h₁)
    refine ⟨t', rfl, ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [List.length_cons, show 2 * (l.length + 1) + 1 = (2 * l.length + 1) + 2 by ring, ht'2, htn]
    · match i with
      | 0 => exact ⟨le_rfl, show u ≤ b by linarith⟩
      | 1 => exact ⟨hu₁, show u₁ ≤ b by linarith⟩
      | i + 2 =>
        rw [ht'2]
        exact ⟨(show u ≤ u₂ by linarith).trans (htm i).1, (htm i).2⟩
    · match i with
      | 0 => simpa [ht', crossingSet, uIcc_of_le hu₁] using h
      | 1 => simpa [ht', crossingSet, ht₀, uIcc_of_le hu₂] using hrect
      | i + 2 =>
        rw [ht'2, show i + 2 + 1 = i + 1 + 2 by ring, ht'2]
        exact hset i (by simp at hi; omega)
    · match i with
      | 0 =>
        exact ⟨by simpa [ht', crossingGate] using h₁, subset_inter
                    (by rw [hv]; exact halfRect_subset_star _)
          (halfRect_subset_cutRect _), isPathConnected_halfRect hc _⟩
      | 1 =>
        refine ⟨by simpa [ht', ht₀, crossingGate] using h₂, subset_inter (halfRect_subset_cutRect _)
                     ?_,
          isPathConnected_halfRect hc _⟩
        show _ ⊆ Γ.crossingSet c e₀ a (Γ.endPoint x) l 0
        cases l <;> exact halfRect_subset_star _
      | i + 2 =>
        obtain ⟨hp, hsub, hpc⟩ := hgate i (by simp at hi; omega)
        exact ⟨by rwa [show i + 2 + 1 = i + 1 + 2 by ring, ht'2], hsub, hpc⟩

/-- Paths with the same crossings and the same ends are homotopic relative to the ends in the
surface without the point. -/
theorem exists_homotopy {Q : ℝ → Γ.middleSurface} (hc : ∀ e, |c e| ≤ 1) (ha : |a| < 1)
    (h : Γ.Crosses c e₀ a P u b v l w) (h' : Γ.Crosses c e₀ a Q u b v l w) (hub : u < b)
    (hP : ContinuousOn P (Icc u b)) (hQ : ContinuousOn Q (Icc u b)) (he₁ : P u = Q u)
    (he₂ : P b = Q b) :
    ∃ G : ℝ × ℝ → Γ.middleSurface, ContinuousOn G (Icc 0 1 ×ˢ Icc u b) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc u b, G p ≠ Γ.pieceAt (.inr e₀) !₂[c e₀, a]) ∧
      (∀ s ∈ Icc u b, G (0, s) = P s) ∧ (∀ s ∈ Icc u b, G (1, s) = Q s) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, G (r, u) = P u) ∧ ∀ r ∈ Icc (0 : ℝ) 1, G (r, b) = P b := by
  obtain ⟨hs, hr⟩ := pieceAt_notMem (Γ := Γ) (e₀ := e₀) hc ha
  have hsets : ∀ (l : List (Γ.Edge × Bool)) v i, i ≤ 2 * l.length →
      IsSimplyConnected (Γ.crossingSet c e₀ a v l i) ∧
        Γ.pieceAt (.inr e₀) !₂[c e₀, a] ∉ Γ.crossingSet c e₀ a v l i := by
    intro l
    induction l with
    | nil =>
      intro v i hi
      obtain rfl : i = 0 := by simpa using hi
      exact ⟨isSimplyConnected_star hc v, hs v⟩
    | cons x l ih =>
      intro v i hi
      match i with
      | 0 => exact ⟨isSimplyConnected_star hc v, hs v⟩
      | 1 => exact ⟨isSimplyConnected_cutRect ha hc x.1, hr x.1⟩
      | i + 2 => exact ih (Γ.endPoint x) i (by simp at hi; omega)
  obtain ⟨t, ht₀, htn, htm, hset, hgate⟩ := h.exists_cuts hc
  obtain ⟨t', ht'₀, ht'n, ht'm, hset', hgate'⟩ := h'.exists_cuts hc
  exact exists_homotopy_avoiding hub hP hQ (h.ne hc ha) (h'.ne hc ha) he₁ he₂
    (Γ.crossingSet c e₀ a v l) (fun i hi => (hsets l v i hi).1) (fun i hi => (hsets l v i hi).2)
    t t' htm ht'm ht₀ ht'₀ htn ht'n hset hset' fun i hi =>
    ((hgate i hi).2.2.joinedIn _ (hgate i hi).1 _ (hgate' i hi).1).mono (hgate i hi).2.1

end Crosses

end GraphModel

end Canon.Skein

end
