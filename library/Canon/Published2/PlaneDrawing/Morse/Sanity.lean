/-
Tests for Morse drawings of graphs.
-/
import Canon.Lemmas.Links2.PlaneDrawing.Examples
import Canon.Lemmas.Links2.PlaneDrawing.RibbonDrawing
import Canon.Lemmas.Links3.LinkProjection.MorseDrawings
import Canon.Lemmas.RibbonGraph.CouponPair
import Canon.Published2.PlaneDrawing.Morse
import Canon.Tangle.Diagram
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for Morse drawings

* In a drawing in general position no three points of the strands are drawn at one point off the
  vertices, no extremum of the height lies on another strand, and the extrema are the points at
  which the strand is horizontal.
* Morse drawings: parallel vertical strands, one crossing, cups with minima at different heights, a
  strand that crosses itself, a round circle, three edges at a vertex, and two vertices joined by
  three edges.
* No Morse drawings: three strands through one point, two strands that touch, two minima or two
  vertices at one height, a strand that passes over a vertex, a horizontal inflection point, a cusp,
  a strand that is not smooth, a closed strand that does not close up.
* Ribbon graphs with their coupons as vertices: a coupon with one ribbon below and one above is
  drawn as a Morse drawing; a ribbon in front of a coupon, two coupons of the same heights, and a
  coupon that has the height of an extremum of a ribbon are excluded.
* For a tangle of the library, `TangleB`, the double points of its drawing lie exactly at its
  crossings `TangleB.crossings`, and a Morse drawing is a generic projection,
  `TangleB.HasGenericProjection`.
* The Morse drawings of links, `Published3.LinkProjection.IsMorseDrawing`, are the case without
  vertices and arcs.
-/

namespace Published2.PlaneDrawingSanity

open Set Published2.PlaneDrawing
open RibbonGraphB.Diagram (loopStrand loopStrand_periodic)
open Filter
open scoped ContDiff Manifold Topology

section General

variable {ι ν : Type*} {K : ι → Set ℝ} {c : ι → ℝ → ℝ × ℝ} {v : ν → Set (ℝ × ℝ)}

/-- Double points are symmetric. -/
theorem isDoublePoint_comm {a b : ι × ℝ} : IsDoublePoint K c a b ↔ IsDoublePoint K c b a := by
  rw [IsDoublePoint, IsDoublePoint]
  constructor <;> exact fun h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- **No triple points**: over a point of the plane off the vertices lie at most two points of the
strands. -/
theorem no_triple (h : IsGeneric K c v) {a b d : ι × ℝ} (hv : ∀ j, c a.1 a.2 ∉ v j)
    (hab : IsDoublePoint K c a b) (had : IsDoublePoint K c a d) : b = d :=
  ((h.pair_eq_pair hab hv had hv rfl).subset (.inr rfl)).resolve_left hab.2.2.1.symm

/-- No extremum of the height lies on another strand. -/
theorem no_extremum_on_strand (h : IsGeneric K c v) {a b : ι × ℝ} (hv : ∀ j, c a.1 a.2 ∉ v j)
    (hab : IsDoublePoint K c a b) : (deriv (c a.1) a.2).2 ≠ 0 := fun h0 ↦
  h.critical_ne_double hab.1 h0 hab hv rfl

/-- **Every vertex is a feature.** -/
theorem isFeature_vertex (j : ν) : IsFeature K c v {.inr j} :=
  .inr (.inr ⟨j, rfl⟩)

/-- **Extrema**: one point of a strand is a feature exactly when the velocity is horizontal
there. -/
theorem isFeature_singleton_iff (h : IsGeneric K c v) {a : ι × ℝ} (ha : a.2 ∈ K a.1) :
    IsFeature K c v {.inl a} ↔ (deriv (c a.1) a.2).2 = 0 := by
  refine ⟨?_, h.isFeature_critical ha⟩
  rintro (⟨b, -, hb, he⟩ | ⟨b, d, hbd, -, he⟩ | ⟨j, he⟩)
  · obtain rfl := Sum.inl_injective (singleton_injective he)
    exact (deriv_height (h.contDiffAt _ _ ha)).eq_of_nhds.symm.trans hb.deriv_eq_zero
  · have h1 : (.inl b : ι × ℝ ⊕ ν) = .inl a := he.symm.subset (.inl rfl)
    have h2 : (.inl d : ι × ℝ ⊕ ν) = .inl a := he.symm.subset (.inr rfl)
    exact (hbd.2.2.1 (Sum.inl_injective (h1.trans h2.symm))).elim
  · exact (Sum.inl_ne_inr (singleton_injective he)).elim

/-- An arc has the times `[0, 1]`, and a closed strand `[0, 1)`. -/
theorem times_eq (C : Set ι) (i : ι) :
    (i ∉ C → times C i = Icc 0 1) ∧ (i ∈ C → times C i = Ico 0 1) := by
  constructor <;> intro h <;> ext s
  · simp [times, h]
  · simp [times, h, lt_iff_le_and_ne, and_assoc]

/-- Arcs without vertices form a Morse drawing exactly when they are in general position. -/
theorem isMorse_arcs_iff : IsMorse ∅ Empty.elim c Empty.elim ↔
    IsGeneric (fun _ ↦ Icc 0 1) c (Empty.elim : Empty → Set (ℝ × ℝ)) := by
  have h1 : times (∅ : Set ι) = fun _ ↦ Icc 0 1 := funext fun i ↦ (times_eq ∅ i).1 id
  exact ⟨fun h ↦ h1 ▸ h.generic, fun h ↦ ⟨nofun, nofun, nofun, fun _ _ _ j ↦ j.elim, h1 ▸ h⟩⟩

end General

section Lines

/-- The velocity of a plane curve. -/
theorem deriv_plane {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    deriv (fun r ↦ (f r, g r)) t = (a, b) :=
  (HasDerivAt.prodMk hf hg).deriv

/-- The velocity of the graph of a function over the height. -/
theorem deriv_graph {f : ℝ → ℝ} {a t : ℝ} (hf : HasDerivAt f a t) :
    deriv (fun r ↦ (f r, r)) t = (a, 1) :=
  deriv_plane hf (hasDerivAt_id' t)

/-- A double point of strands that run upwards, each the graph of a function of the height. -/
theorem isDoublePoint_graph_iff {ι : Type*} {K : ι → Set ℝ} {f : ι → ℝ → ℝ} {a b : ι × ℝ} :
    IsDoublePoint K (fun i s ↦ (f i s, s)) a b ↔
      a.2 ∈ K a.1 ∧ b.2 ∈ K b.1 ∧ a.1 ≠ b.1 ∧ a.2 = b.2 ∧ f a.1 a.2 = f b.1 a.2 := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · obtain ⟨h3, rfl⟩ := Prod.mk.inj h2
    exact ⟨fun h4 : i = j ↦ h1 (by rw [h4]), rfl, h3⟩
  · obtain rfl : s = t := h2
    exact ⟨fun h4 ↦ h1 (Prod.mk.inj h4).1, Prod.ext h3 rfl⟩

/-- **Parallel vertical strands** form a Morse drawing exactly when they are drawn at different
places. -/
theorem isMorse_vertical_iff {ι : Type*} {x : ι → ℝ} :
    IsMorse ∅ Empty.elim (fun i s ↦ (x i, s)) Empty.elim ↔ Function.Injective x := by
  have hd : ∀ i s, deriv (fun r : ℝ ↦ (x i, r)) s = (0, 1) := fun i s ↦
    deriv_graph (hasDerivAt_const s (x i))
  rw [isMorse_arcs_iff]
  constructor
  · intro h i j hij
    by_contra hne
    have h1 := h.transverse (i, 0) (j, 0)
      (isDoublePoint_graph_iff.2 ⟨by simp, by simp, hne, rfl, hij⟩) nofun
    rw [hd, hd] at h1
    simpa using LinearIndependent.pair_iff.1 h1 1 (-1) (by simp)
  · intro hx
    refine (isGeneric_iff_of_regular (fun i s _ ↦ ?_) (fun i s _ ↦ by simp [hd])
      fun a b hab ↦ ?_).2 nofun
    · exact (contDiff_const.prodMk contDiff_id).contDiffAt
    · obtain ⟨-, -, h1, -, h2⟩ := isDoublePoint_graph_iff.1 hab
      exact (h1 (hx h2)).elim

/-- **A crossing**: two straight strands that cross at the height `1 / 2` and an isolated vertex
beside them form a Morse drawing, unless the vertex has that height. -/
theorem isMorse_crossing_iff {h : ℝ} :
    IsMorse ∅ (fun _ ↦ ∅) (fun i s ↦ (cond i s (1 - s), s)) (fun _ : Unit ↦ {(2, h)}) ↔
      h ≠ 1 / 2 := by
  have hf (i : Bool) (s : ℝ) : HasDerivAt (fun s : ℝ ↦ cond i s (1 - s)) (cond i 1 (-1)) s := by
    cases i
    · exact (hasDerivAt_id' s).const_sub 1
    · exact hasDerivAt_id' s
  have hD : ∀ a b : Bool × ℝ, IsDoublePoint (times ∅) (fun i s ↦ (cond i s (1 - s), s)) a b →
      a.2 = 1 / 2 ∧ b.2 = 1 / 2 ∧ a.1 ≠ b.1 := by
    intro a b hab
    obtain ⟨-, -, h1, h2, h3⟩ := isDoublePoint_graph_iff.1 hab
    have h4 : a.2 = 1 / 2 := by
      revert h1 h3
      cases a.1 <;> cases b.1 <;> simp <;> intro h3 <;> linarith
    exact ⟨h4, h2 ▸ h4, h1⟩
  have h0 : IsDoublePoint (times ∅) (fun i s ↦ (cond i s (1 - s), s)) (true, (1 / 2 : ℝ))
      (false, 1 / 2) := isDoublePoint_graph_iff.2 (by norm_num [times])
  have hv : ∀ (i : Bool) (s : ℝ), s ∈ times ∅ i → ∀ _ : Unit,
      ((cond i s (1 - s), s) : ℝ × ℝ) ∉ ({(2, h)} : Set _) := fun i s hs _ h1 ↦ by
    have h2 : cond i s (1 - s) = 2 := congrArg Prod.fst h1
    cases i <;> simp only [cond_true, cond_false] at h2 <;> linarith [hs.1.1, hs.1.2]
  constructor
  · exact fun h1 ↦ (h1.generic.double_ne_vertex h0 (hv _ _ h0.1) (j := ()) rfl).symm
  · intro h1
    refine ⟨nofun, fun _ _ h ↦ h.elim, fun _ ↦ isConnected_singleton,
      fun i s hs j ↦ iff_of_false (hv i s hs j) id, .of_heights (fun i s _ ↦ ?_)
      (fun i s _ ↦ by simp [deriv_graph (hf i s)])
      (fun i s _ h2 ↦ by simp [deriv_graph (hf i s)] at h2) (fun a b hab _ ↦ ?_)
      (fun a _ _ h2 ↦ by simp [deriv_graph (hf a.1 a.2)] at h2)
      (fun a _ _ _ h2 ↦ by simp [deriv_graph (hf a.1 a.2)] at h2) (fun a a' b b' ha _ hb _ _ ↦ ?_)
      (fun _ _ _ _ _ _ _ ↦ rfl) (fun a _ h2 ↦ by simp [deriv_graph (hf a.1 a.2)] at h2)
      fun a b hab _ j p hp h2 ↦ h1 ?_⟩
    · cases i
      · exact ((contDiff_const.sub contDiff_id).prodMk contDiff_id).contDiffAt
      · exact (contDiff_id.prodMk contDiff_id).contDiffAt
    · rw [deriv_graph (hf _ _), deriv_graph (hf _ _), LinearIndependent.pair_iff]
      have h2 := (hD a b hab).2.2
      intro x y hxy
      have h3 : x * cond a.1 1 (-1) + y * cond b.1 1 (-1) = 0 := congrArg Prod.fst hxy
      have h4 : x * 1 + y * 1 = 0 := congrArg Prod.snd hxy
      cases h5 : a.1 <;> cases h6 : b.1 <;> simp only [h5, h6, cond_true, cond_false, ne_eq,
        not_true_eq_false] at h2 h3 <;> constructor <;> linarith
    · obtain ⟨h2, h3, h4⟩ := hD a a' ha
      obtain ⟨h5, h6, h7⟩ := hD b b' hb
      obtain ⟨i, s⟩ := a
      obtain ⟨i', s'⟩ := a'
      obtain ⟨j, t⟩ := b
      obtain ⟨j', t'⟩ := b'
      simp only at h2 h3 h4 h5 h6 h7
      subst h2 h3 h5 h6
      cases i <;> cases i' <;> cases j <;> cases j' <;> simp [pair_comm] at h4 h7 ⊢
    · rw [show p = (2, h) from hp] at h2
      exact h2.symm.trans (hD a b hab).1

/-- **Three strands through one point** form no Morse drawing. -/
theorem not_isMorse_triple :
    ¬ IsMorse ∅ Empty.elim (fun (i : Fin 3) s ↦ ((i : ℝ) * s, s)) Empty.elim := fun h ↦ by
  have h1 := no_triple h.generic (a := (0, 0)) (b := (1, 0)) (d := (2, 0)) nofun
    (isDoublePoint_graph_iff.2 (by simp [times])) (isDoublePoint_graph_iff.2 (by simp [times]))
  simp at h1

/-- **Two strands that touch** form no Morse drawing. -/
theorem not_isMorse_tangency :
    ¬ IsMorse ∅ Empty.elim (fun (i : Bool) s ↦ (cond i (s ^ 2) (-s ^ 2), s)) Empty.elim :=
  fun h ↦ by
  have h1 := h.generic.transverse (true, 0) (false, 0)
    (isDoublePoint_graph_iff.2 (by simp [times])) nofun
  have h2 : ∀ i, deriv (fun s : ℝ ↦ (cond i (s ^ 2) (-s ^ 2), s)) 0 = (0, 1) := by
    rintro (_ | _)
    · exact deriv_graph (f := fun s ↦ -s ^ 2) (by simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_neg)
    · exact deriv_graph (by simpa using hasDerivAt_pow 2 (0 : ℝ))
  rw [h2, h2] at h1
  simpa using LinearIndependent.pair_iff.1 h1 1 (-1) (by simp)

end Lines

section Vertices

/-- **Two vertices at one height** form no Morse drawing, even without strands. -/
theorem not_isMorse_level_vertices :
    ¬ IsMorse ∅ (fun _ ↦ ∅) (Empty.elim : Empty → ℝ → ℝ × ℝ) fun b : Bool ↦ {(cond b 1 0, 0)} :=
  fun h ↦ Bool.false_ne_true (h.generic.eq_of_vertex rfl rfl rfl)

/-- **A vertex is drawn at one place**: two points are no drawing of a vertex. -/
theorem not_isMorse_two_places :
    ¬ IsMorse ∅ (fun _ ↦ ∅) (Empty.elim : Empty → ℝ → ℝ × ℝ) fun _ : Unit ↦ {(0, 0), (0, 1)} :=
  fun h ↦ by
  have h1 := ((h.isConnected_vertex ()).image Prod.snd continuous_snd.continuousOn).Icc_subset
    (a := 0) (b := 1) ⟨(0, 0), by simp, rfl⟩ ⟨(0, 1), by simp, rfl⟩
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  norm_num [image_pair] at h1

/-- **A strand that passes over a vertex** forms no Morse drawing: the vertex at the origin is the
lower end of one strand, but an inner point of the other. -/
theorem not_isMorse_over_vertex (E : Unit → Set (Bool × ℝ)) :
    ¬ IsMorse ∅ E (fun b s ↦ cond b (s, s) (0, s - 1 / 2)) fun _ ↦ {(0, 0)} := fun h ↦ by
  have h1 := h.ends () (false, 1 / 2)
    ((h.mem_vertex false (1 / 2) (by norm_num [times]) ()).1 (by simp))
  norm_num at h1

/-- **A trivalent vertex**: three straight edges that leave the origin are a Morse drawing of the
graph in which they are joined there with their ends at the time `0`, and of no other graph with one
vertex. -/
theorem isMorse_star_iff {E : Unit → Set (Fin 3 × ℝ)} :
    IsMorse ∅ E (fun i s ↦ s • (![(1, 1), (-1, 1), (0, -1)] i : ℝ × ℝ)) (fun _ ↦ {0}) ↔
      E () = {a | a.2 = 0} := by
  have hw : ∀ i, (![(1, 1), (-1, 1), (0, -1)] i : ℝ × ℝ).2 ≠ 0 := fun i ↦ by
    fin_cases i <;> simp
  have h0 : ∀ i, ∀ s : ℝ, s • (![(1, 1), (-1, 1), (0, -1)] i : ℝ × ℝ) ∈ ({0} : Set _) ↔ s = 0 :=
    fun i s ↦ smul_eq_zero.trans (or_iff_left fun h ↦ hw i (congrArg Prod.snd h))
  have hd (i : Fin 3) (s : ℝ) : deriv (fun r : ℝ ↦ r • (![(1, 1), (-1, 1), (0, -1)] i : ℝ × ℝ)) s =
      ![(1, 1), (-1, 1), (0, -1)] i := by
    simpa using ((hasDerivAt_id' s).smul_const _).deriv
  constructor
  · intro h
    ext ⟨i, s⟩
    constructor
    · intro ha
      have h1 : s ∈ times ∅ i := by
        rcases (h.ends () _ ha).2 with h1 | h1 <;> obtain rfl : s = _ := h1 <;> simp [times]
      exact (h0 i s).1 ((h.mem_vertex i s h1 ()).2 ha)
    · rintro (rfl : s = 0)
      exact (h.mem_vertex i 0 (by simp [times]) ()).1 ((h0 i 0).2 rfl)
  · intro hE
    refine ⟨nofun, fun _ a ha ↦ ⟨id, .inl (hE.subset ha)⟩, fun _ ↦ isConnected_singleton,
      fun i s _ _ ↦ (h0 i s).trans (by rw [hE]; rfl), (isGeneric_iff_of_regular (fun i s _ ↦ ?_)
        (fun i s _ ↦ by rw [hd]; exact hw i) ?_).2 fun _ _ _ _ _ _ _ ↦ rfl⟩
    · exact (contDiff_id.smul contDiff_const).contDiffAt
    · rintro ⟨i, s⟩ ⟨j, t⟩ ⟨hs, ht, hab, h⟩
      refine ⟨(), (h0 i s).2 ?_⟩
      have h1 := hs.1.1
      have h2 := ht.1.1
      simp only at h1 h2 h
      fin_cases i <;> fin_cases j <;> simp at h hab <;> first | exact (hab h).elim | linarith

/-- **A trivalent graph**: two vertices above one another and three edges from one to the other,
bent to the left, straight, and bent to the right. -/
theorem isMorse_theta :
    IsMorse ∅ (fun b ↦ {a | a.2 = cond b 1 0})
      (fun (i : Fin 3) s ↦ (((i : ℝ) - 1) * (s * (1 - s)), s)) fun b ↦ {(0, cond b 1 0)} := by
  have hv : ∀ (i : Fin 3) (s : ℝ) b, ((((i : ℝ) - 1) * (s * (1 - s)), s) : ℝ × ℝ) ∈
      ({(0, cond b 1 0)} : Set _) ↔ s = cond b 1 0 := fun i s b ↦ by
    refine ⟨fun h ↦ congrArg Prod.snd h, ?_⟩
    rintro rfl
    cases b <;> simp
  have hf : ∀ (i : Fin 3) s, HasDerivAt (fun s : ℝ ↦ ((i : ℝ) - 1) * (s * (1 - s)))
      (((i : ℝ) - 1) * (1 * (1 - s) + s * -1)) s := fun i s ↦
    ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).const_mul _
  refine ⟨nofun, fun b a ha ↦ ⟨id, ?_⟩, fun _ ↦ isConnected_singleton, fun i s _ b ↦ hv i s b,
    (isGeneric_iff_of_regular (fun i s _ ↦ ?_) (fun i s _ ↦ by simp [deriv_graph (hf i s)])
      ?_).2 ?_⟩
  · cases b
    exacts [.inl ha, .inr ha]
  · exact ContDiff.contDiffAt (by fun_prop)
  · intro a b hab
    obtain ⟨-, -, h1, -, h2⟩ := isDoublePoint_graph_iff.1 hab
    have h3 : ((a.1 : ℝ) - b.1) * (a.2 * (1 - a.2)) = 0 := by linear_combination h2
    have h4 : (a.1 : ℝ) - b.1 ≠ 0 := sub_ne_zero.2 fun h ↦ h1 (Fin.ext (by exact_mod_cast h))
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h4) with h5 | h5
    · exact ⟨false, (hv _ _ _).2 h5⟩
    · exact ⟨true, (hv _ _ _).2 (by simp; linarith)⟩
  · rintro b b' _ rfl _ rfl h
    cases b <;> cases b' <;> simp at h ⊢

end Vertices

section Extrema

/-- **Minima and maxima** of the height are features: the lowest point of a parabola and the highest
point of the reversed one. -/
theorem isFeature_parabola (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    IsFeature (fun _ : Unit ↦ univ) (fun _ s ↦ (s, ε * s ^ 2)) (Empty.elim : Empty → Set _)
      {.inl ((), 0)} := by
  refine .inl ⟨((), 0), trivial, ?_, rfl⟩
  rcases hε with rfl | rfl
  · exact .inl (Eventually.of_forall fun s ↦ by simpa using sq_nonneg s)
  · exact .inr (Eventually.of_forall fun s ↦ by simpa using sq_nonneg s)

/-- **Cups**: strands with one minimum each, drawn beside one another, form a Morse drawing exactly
when the minima have different heights. -/
theorem isMorse_cups_iff {ι : Type*} {x h : ι → ℝ} (hx : ∀ i j, i ≠ j → 1 < |x i - x j|) :
    IsMorse ∅ Empty.elim (fun i s ↦ (x i + s, h i + (s - 1 / 2) ^ 2)) Empty.elim ↔
      Function.Injective h := by
  have hd : ∀ i s, deriv (fun r : ℝ ↦ (x i + r, h i + (r - 1 / 2) ^ 2)) s =
      (1, 2 * (s - 1 / 2)) := fun i s ↦ deriv_plane ((hasDerivAt_id' s).const_add (x i))
    ((((hasDerivAt_id' s).sub_const (1 / 2)).pow 2).const_add (h i) |>.congr_deriv (by ring))
  have h0 : ∀ i s, (deriv (fun r : ℝ ↦ (x i + r, h i + (r - 1 / 2) ^ 2)) s).2 = 0 ↔ s = 1 / 2 :=
    fun i s ↦ by rw [hd, mul_eq_zero, or_iff_right two_ne_zero, sub_eq_zero]
  have hD : ∀ a b, ¬ IsDoublePoint (fun _ : ι ↦ Icc 0 1)
      (fun i s ↦ (x i + s, h i + (s - 1 / 2) ^ 2)) a b := by
    rintro ⟨i, s⟩ ⟨j, t⟩ ⟨hs, ht, hab, h1⟩
    have h2 : x i + s = x j + t := (Prod.mk.inj h1).1
    by_cases hij : i = j
    · subst hij
      exact hab (Prod.ext rfl (by simpa using h2))
    · have h3 := hx i j hij
      rw [show x i - x j = t - s by linarith] at h3
      exact not_lt.2 (abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩) h3
  rw [isMorse_arcs_iff]
  constructor
  · intro h1 i j hij
    exact congrArg Prod.fst (h1.eq_of_critical (a := (i, 1 / 2)) (b := (j, 1 / 2)) (by norm_num)
      ((h0 i _).2 rfl) (by norm_num) ((h0 j _).2 rfl) (by simp [hij]))
  · intro h1
    refine .of_heights (fun i s _ ↦ ContDiff.contDiffAt (by fun_prop))
      (fun i s _ ↦ by rw [hd]; exact fun h2 ↦ one_ne_zero (congrArg Prod.fst h2))
      (fun i s _ _ ↦ ?_) (fun a b hab ↦ (hD a b hab).elim) (fun a b _ ha _ hb hab ↦ ?_)
      (fun _ b b' _ _ hb ↦ (hD b b' hb).elim) (fun a a' _ _ ha ↦ (hD a a' ha).elim) nofun
      (fun _ _ _ j ↦ j.elim) fun _ _ _ _ j ↦ j.elim
    · have h3 : (fun r ↦ (deriv (fun r : ℝ ↦ (x i + r, h i + (r - 1 / 2) ^ 2)) r).2) =
          fun r ↦ 2 * (r - 1 / 2) := funext fun r ↦ by rw [hd]
      rw [h3, (((hasDerivAt_id' s).sub_const (1 / 2)).const_mul 2).deriv]
      norm_num
    · have ha' := (h0 _ _).1 ha
      have hb' := (h0 _ _).1 hb
      exact Prod.ext (h1 (by simpa [ha', hb'] using hab)) (ha'.trans hb'.symm)

/-- **Two minima at one height**, side by side, form no Morse drawing. -/
theorem not_isMorse_level_cups :
    ¬ IsMorse ∅ Empty.elim (fun (i : Bool) s ↦ (cond i 3 0 + s, (s - 1 / 2) ^ 2)) Empty.elim :=
  fun h ↦ by
  have h1 := (isMorse_cups_iff (x := fun i : Bool ↦ cond i 3 0) (h := fun _ ↦ 0) (by
    rintro (_ | _) (_ | _) hij <;> first | exact (hij rfl).elim | norm_num)).1 (by simpa using h)
  exact absurd (@h1 true false rfl) (by simp)

/-- **A strand may cross itself**: `u ↦ (u³ - u, u²)` for `-3 / 2 ≤ u ≤ 3 / 2` is a Morse drawing
with one minimum, at `u = 0`, and one crossing, at `u = ±1`. -/
theorem isMorse_curl : IsMorse ∅ Empty.elim (fun (_ : Unit) s ↦
    ((3 * s - 3 / 2) ^ 3 - (3 * s - 3 / 2), (3 * s - 3 / 2) ^ 2)) Empty.elim := by
  have hu (s : ℝ) : HasDerivAt (fun s : ℝ ↦ 3 * s - 3 / 2) 3 s := by
    simpa using ((hasDerivAt_id' s).const_mul 3).sub_const (3 / 2)
  have hd (s : ℝ) : deriv (fun s : ℝ ↦ ((3 * s - 3 / 2) ^ 3 - (3 * s - 3 / 2), (3 * s - 3 / 2) ^ 2))
      s = (9 * (3 * s - 3 / 2) ^ 2 - 3, 6 * (3 * s - 3 / 2)) :=
    deriv_plane (((hu s).pow 3).sub (hu s) |>.congr_deriv (by ring))
      ((hu s).pow 2 |>.congr_deriv (by ring))
  have hc (s : ℝ) (h : 6 * (3 * s - 3 / 2) = 0) : s = 1 / 2 := by linarith
  have hD (s t : ℝ) (h : s ≠ t) (h1 : (3 * s - 3 / 2) ^ 3 - (3 * s - 3 / 2) =
      (3 * t - 3 / 2) ^ 3 - (3 * t - 3 / 2)) (h2 : (3 * s - 3 / 2) ^ 2 = (3 * t - 3 / 2) ^ 2) :
      s = 1 / 6 ∧ t = 5 / 6 ∨ s = 5 / 6 ∧ t = 1 / 6 := by
    have h3 : s + t = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact (h (by linarith)).elim
      · linarith
    obtain rfl : t = 1 - s := by linarith
    have h4 : (2 * s - 1) * ((s - 1 / 6) * (s - 5 / 6)) = 0 := by linear_combination h1 / 27
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left fun h5 ↦ h (by linarith)) with h5 | h5
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  rw [isMorse_arcs_iff]
  refine .of_heights (fun _ s _ ↦ ContDiff.contDiffAt (by fun_prop)) (fun _ s _ h ↦ ?_)
    (fun _ s _ _ ↦ ?_) ?_ (fun a b _ ha _ hb _ ↦ ?_) ?_ ?_ nofun (fun _ _ _ j ↦ j.elim)
    fun _ _ _ _ j ↦ j.elim
  · rw [hd] at h
    have h1 := (Prod.mk.inj h).1
    rw [hc s (Prod.mk.inj h).2] at h1
    norm_num at h1
  · simp only [hd]
    rw [((hu s).const_mul 6).deriv]
    norm_num
  · rintro ⟨⟨⟩, s⟩ ⟨⟨⟩, t⟩ ⟨-, -, hne, h⟩ -
    simp only at h hne
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [hd]
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have h3 := congrArg Prod.fst hxy
    have h4 := congrArg Prod.snd hxy
    rcases hD s t (fun h5 ↦ hne (by rw [h5])) h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at h3 h4 <;> constructor <;> linarith
  · rw [hd] at ha hb
    exact Prod.ext rfl ((hc _ ha).trans (hc _ hb).symm)
  · rintro ⟨⟨⟩, r⟩ ⟨⟨⟩, s⟩ ⟨⟨⟩, t⟩ - hr ⟨-, -, hne, h⟩ - h0
    simp only [hd] at hr
    simp only at h hne h0
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [hc r hr] at h0
    rcases hD s t (fun h5 ↦ hne (by rw [h5])) h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at h0
  · rintro ⟨⟨⟩, s⟩ ⟨⟨⟩, t⟩ ⟨⟨⟩, s'⟩ ⟨⟨⟩, t'⟩ ⟨-, -, hne, h⟩ - ⟨-, -, hne', h'⟩ - -
    simp only at h hne h' hne'
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h1', h2'⟩ := Prod.mk.inj h'
    rcases hD s t (fun h5 ↦ hne (by rw [h5])) h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hD s' t' (fun h5 ↦ hne' (by rw [h5])) h1' h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | rfl | exact pair_comm _ _

/-- **A round circle** with an isolated vertex beside it is a Morse drawing, unless the vertex has
the height of the lowest or the highest point of the circle. -/
theorem isMorse_circle_iff {h : ℝ} :
    IsMorse univ (fun _ ↦ ∅) (fun (_ : Fin 1) s ↦ (loopStrand s).2) (fun _ : Unit ↦ {(2, h)}) ↔
      h ≠ 1 / 4 ∧ h ≠ 3 / 4 := by
  have h1 : (∀ j j' : Unit, ∀ x ∈ ({(2, h)} : Set (ℝ × ℝ)), ∀ y ∈ ({(2, h)} : Set (ℝ × ℝ)),
      x.2 = y.2 → j = j') ∧
      (∀ _ : Unit, ∀ x ∈ ({(2, h)} : Set (ℝ × ℝ)), x.2 ≠ 1 / 4 ∧ x.2 ≠ 3 / 4) ↔
      h ≠ 1 / 4 ∧ h ≠ 3 / 4 := by simp
  rw [← h1, ← RibbonExamples.isGeneric_loopStrand_iff]
  refine ⟨fun h ↦ h.generic, fun h ↦ ⟨fun _ _ s ↦ congrArg Prod.snd (loopStrand_periodic s),
    fun _ _ h ↦ h.elim, fun _ ↦ isConnected_singleton,
    fun i s _ j ↦ iff_of_false (fun h2 ↦ ?_) id, h⟩⟩
  have h3 : 1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s) = 2 := congrArg Prod.fst h2
  linarith [Real.cos_le_one (2 * Real.pi * s)]

/-- **The features of a round circle** are its highest and its lowest point. -/
theorem isFeature_circle_iff {F : Set (Fin 1 × ℝ ⊕ Empty)} :
    IsFeature (times univ) (fun _ s ↦ (loopStrand s).2) Empty.elim F ↔
      F = {.inl (0, 1 / 4)} ∨ F = {.inl (0, 3 / 4)} := by
  have h := (RibbonExamples.isGeneric_loopStrand_iff (v := Empty.elim)).2 ⟨nofun, nofun⟩
  have h1 (s : ℝ) (hs : s ∈ times univ (0 : Fin 1)) :=
    (isFeature_singleton_iff h (a := (0, s)) hs).trans
      (RibbonExamples.loopStrand_critical_iff hs.1)
  constructor
  · rintro (⟨⟨i, s⟩, hs, h2, rfl⟩ | ⟨a, b, hab, -⟩ | ⟨j, -⟩)
    · obtain rfl := Subsingleton.elim i 0
      rcases (h1 s hs).1 (.inl ⟨_, hs, h2, rfl⟩) with h3 | h3 <;> obtain rfl : s = _ := h3
      exacts [.inl rfl, .inr rfl]
    · exact (RibbonExamples.not_isDoublePoint_loopStrand a b hab).elim
    · exact j.elim
  · rintro (rfl | rfl)
    · exact (h1 _ (by norm_num [times])).2 (.inl rfl)
    · exact (h1 _ (by norm_num [times])).2 (.inr rfl)

/-- **A closed strand closes up**: a vertical segment is none. -/
theorem not_isMorse_open : ¬ IsMorse univ Empty.elim (fun (_ : Unit) s ↦ (0, s)) Empty.elim :=
  fun h ↦ by simpa using congrArg Prod.snd (h.periodic () trivial 0)

/-- A strand with an inflection point at which it is horizontal is no Morse drawing. -/
theorem not_isMorse_inflection :
    ¬ IsMorse ∅ Empty.elim (fun (_ : Unit) s ↦ (s, s ^ 3)) Empty.elim := fun h ↦ by
  have hd : ∀ s, deriv (fun r : ℝ ↦ (r, r ^ 3)) s = (1, 3 * s ^ 2) := fun s ↦
    deriv_plane (hasDerivAt_id' s) (by simpa using hasDerivAt_pow 3 s)
  refine h.generic.nondegenerate () 0 (by simp [times]) (by simp [hd]) ?_
  have h3 : (fun r ↦ (deriv (fun r : ℝ ↦ (r, r ^ 3)) r).2) = fun r ↦ 3 * r ^ 2 :=
    funext fun r ↦ by rw [hd]
  rw [h3, ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).deriv]
  simp

/-- **A strand may be horizontal** at some points: a parabola is an immersed drawing. -/
theorem isImmersed_parabola : IsImmersed (fun _ : Unit ↦ univ) fun _ s ↦ (s, s ^ 2) :=
  fun _ s _ h ↦ one_ne_zero (congrArg Prod.fst
    ((deriv_plane (hasDerivAt_id' s) (hasDerivAt_pow 2 s)).symm.trans h))

/-- A cusp is no immersed drawing. -/
theorem not_isImmersed_cusp :
    ¬ IsImmersed (fun _ : Unit ↦ Icc 0 1) fun _ s ↦ (s ^ 3, s ^ 2) := fun h ↦
  h () 0 (by simp) ((deriv_plane (hasDerivAt_pow 3 0) (hasDerivAt_pow 2 0)).trans (by simp))

/-- **A cusp** is no Morse drawing, although it is a nondegenerate minimum of the height. -/
theorem not_isMorse_cusp :
    ¬ IsMorse ∅ Empty.elim (fun (_ : Unit) s ↦ (s ^ 3, s ^ 2)) Empty.elim := fun h ↦
  not_isImmersed_cusp (isMorse_arcs_iff.1 h).immersed

/-- **The strands are smooth**: a strand whose acceleration jumps is no Morse drawing. -/
theorem not_isMorse_rough :
    ¬ IsMorse ∅ Empty.elim (fun (_ : Unit) s ↦ (s * |s|, s)) Empty.elim := fun h ↦ by
  have h1 : ContDiffAt ℝ 2 (fun s : ℝ ↦ s * |s|) 0 :=
    (h.generic.contDiffAt () 0 (by simp [times])).fst.of_le (by norm_cast)
  have h2 (s : ℝ) : HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |s|) s := by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h3 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 (2 * |0|)) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : t ≠ 0 := ht
      simp
      field_simp
    · refine ((hasDerivAt_id' s).mul (hasDerivAt_abs hs)).congr_deriv ?_
      rcases lt_or_gt_of_ne hs with h3 | h3
      · simp [h3, abs_of_neg]
        ring
      · simp [h3, abs_of_pos]
        ring
  have h3 : DifferentiableAt ℝ (deriv fun s : ℝ ↦ s * |s|) 0 :=
    ((h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  rw [funext fun s ↦ (h2 s).deriv] at h3
  exact not_differentiableAt_abs_zero (by simpa using h3.const_mul (1 / 2))

end Extrema

section Ribbons

open CategoryTheory MonoidalCategory RibbonGraphB RibbonExamples
open RibbonDrawing (annuli ends strand coupon)
open RibbonGraphB.Diagram (elementary midPlaque legStrand couponPair)

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- A flat coupon that faces the viewer is drawn as a rectangle. -/
theorem injOn_flatPlaque (o : ℝ × ℝ × ℝ) {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) (S : Set (ℝ × ℝ)) :
    InjOn (fun q ↦ (flatPlaque o w h q).2) S := fun q _ q' _ he ↦ by
  have h1 : o.2.1 + w * q.1 = o.2.1 + w * q'.1 := congrArg Prod.fst he
  have h2 : o.2.2 + h * q.2 = o.2.2 + h * q'.2 := congrArg Prod.snd he
  exact Prod.ext (mul_left_cancel₀ hw (add_left_cancel h1))
    (mul_left_cancel₀ hh (add_left_cancel h2))

/-- **The elementary ribbon graph of a morphism**, a coupon with one ribbon below and one above, is
drawn as a Morse drawing with the coupon as its vertex. -/
theorem isMorse_elementary {X Y : C} (f : X ⟶ Y) :
    IsMorse (annuli (elementary f)) (ends (elementary f)) (strand (elementary f))
      (coupon (elementary f)) := by
  have hs : ∀ r : Fin 2, legStrand r = vsegment (1 / 2, 1 / 2) (cond (r == 0) 0 (2 / 3))
      (cond (r == 0) (1 / 3) 1) := fun r ↦ by
    fin_cases r <;> rfl
  have hab : ∀ i : Fin 2, (cond (i == 0) 0 (2 / 3) : ℝ) < cond (i == 0) (1 / 3) 1 := fun i ↦ by
    fin_cases i
    · norm_num
    · change (2 / 3 : ℝ) < 1
      norm_num
  have hne : ∀ i j : Fin 2, i ≠ j → ∀ s ∈ times (annuli (elementary f)) i,
      ∀ t ∈ times (annuli (elementary f)) j,
        (vsegment (1 / 2, 1 / 2) (cond (i == 0) 0 (2 / 3)) (cond (i == 0) (1 / 3) 1) s).2 ≠
          (vsegment (1 / 2, 1 / 2) (cond (j == 0) 0 (2 / 3)) (cond (j == 0) (1 / 3) 1) t).2 := by
    intro i j hij s hs t ht h
    refine hij ?_
    have h1 := congrArg Prod.snd h
    have h2 := hs.1.1
    have h3 := hs.1.2
    have h4 := ht.1.1
    have h5 := ht.1.2
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (simp [vsegment] at h1; linarith)
  have hd : strand (elementary f) = fun (r : Fin 2) s ↦
      (vsegment (1 / 2, 1 / 2) (cond (r == 0) 0 (2 / 3)) (cond (r == 0) (1 / 3) 1) s).2 :=
    funext fun r ↦ funext fun s ↦ congrArg Prod.snd (congrFun (hs r) s)
  refine (RibbonDrawing.isMorse_iff fun _ ↦
    injOn_flatPlaque _ (by norm_num) (by norm_num) unitSquare).2 ⟨?_, fun a ha h ↦ ?_,
      fun c c' _ _ _ _ _ ↦ Subsingleton.elim (α := Fin 1) c c', fun r c s _ ⟨q, hq, h⟩ ↦
      ⟨q, hq, Prod.ext ?_ h⟩⟩
  · rw [hd]
    exact (isGeneric_vsegments_iff (p := fun _ : Fin 2 ↦ (1 / 2, 1 / 2)) hab hne).2 nofun
  · rw [hd] at h
    rcases h with h | ⟨b, h⟩
    · rw [deriv_vsegment_snd] at h
      exact ((sub_pos.2 (hab a.1)).ne' h).elim
    · exact (not_isDoublePoint_vsegments (p := fun _ : Fin 2 ↦ (1 / 2, 1 / 2)) hab hne a b h).elim
  · fin_cases r <;> rfl

/-- Two coupons of the same heights, one behind the other, form no Morse drawing. -/
theorem not_isMorse_couponPair (hA : A.pts = ∅) (hB : B.pts = ∅) (x₀ x₁ : ℝ)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1) (hne : x₀ ≠ x₁) (f₀ f₁ : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ IsMorse (annuli (couponPair hA hB x₀ x₁ hx₀ hx₁ hne f₀ f₁)) (ends _) (strand _) (coupon _) :=
  fun h ↦ zero_ne_one (h.generic.eq_of_vertex (j := (0 : Fin 2)) (j' := (1 : Fin 2))
    ⟨(0, 0), by simp [unitSquare], rfl⟩ ⟨(0, 0), by simp [unitSquare], rfl⟩ rfl)

/-- **A ribbon beside a coupon** is drawn as a Morse drawing exactly when it does not pass in front
of the coupon. -/
theorem isMorse_stripAndCoupon_iff (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) (X : C) (f : 𝟙_ C ⟶ 𝟙_ C) :
    IsMorse (annuli (stripAndCoupon y hy X f)) (ends _) (strand _) (coupon _) ↔
      y ∉ Icc (1 / 4) (3 / 4) := by
  have hs : (stripAndCoupon y hy X f).strand =
      fun _ ↦ vsegment (3 / 4, y) 0 1 := funext fun r ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) r 0
    rfl
  have hc : (stripAndCoupon y hy X f).plaque =
      fun _ ↦ flatPlaque (1 / 4, 1 / 4, 1 / 3) (1 / 2) (1 / 3) := funext fun c ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) c 0
    rfl
  have hd : strand (stripAndCoupon y hy X f) = fun _ s ↦ (vsegment (3 / 4, y) 0 1 s).2 :=
    funext fun r ↦ funext fun s ↦ congrArg Prod.snd (congrFun (congrFun hs r) s)
  have hne : ∀ i j : Fin 1, i ≠ j → ∀ s ∈ times (annuli (stripAndCoupon y hy X f)) i,
      ∀ t ∈ times (annuli (stripAndCoupon y hy X f)) j,
        (vsegment (3 / 4, y) 0 1 s).2 ≠ (vsegment (3 / 4, y) 0 1 t).2 :=
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  rw [RibbonDrawing.isMorse_iff fun _ ↦ by
    rw [hc]
    exact injOn_flatPlaque _ (by norm_num) (by norm_num) unitSquare]
  constructor
  · rintro ⟨-, -, -, h⟩ hy'
    have h1 : 1 / 4 + 1 / 2 * (2 * y - 1 / 2) = y ∧
        1 / 3 + 1 / 3 * 0 = 0 + (1 - 0) * (1 / 3 : ℝ) := by
      constructor <;> ring
    obtain ⟨q, -, h2⟩ := h (0 : Fin 1) (0 : Fin 1) (1 / 3) (by norm_num [times])
      ⟨(2 * y - 1 / 2, 0), ⟨⟨by linarith [hy'.1], by linarith [hy'.2]⟩, by simp⟩,
        Prod.ext h1.1 h1.2⟩
    have h3 : (1 / 4 : ℝ) = 3 / 4 := congrArg Prod.fst h2
    norm_num at h3
  · intro hy'
    refine ⟨?_, fun a ha h ↦ ?_, fun c c' _ _ _ _ _ ↦ Subsingleton.elim (α := Fin 1) c c',
      fun r c s _ ⟨q, hq, h⟩ ↦ ?_⟩
    · rw [hd]
      exact (isGeneric_vsegments_iff (p := fun _ ↦ (3 / 4, y)) (fun _ ↦ one_pos) hne).2 nofun
    · rw [hd] at h
      rcases h with h | ⟨b, h⟩
      · rw [deriv_vsegment_snd] at h
        norm_num at h
      · exact (not_isDoublePoint_vsegments (p := fun _ ↦ (3 / 4, y)) (fun _ ↦ one_pos) hne a b
          h).elim
    · simp only [hc, strand, hs] at h
      have h1 : 1 / 4 + 1 / 2 * q.1 = y := congrArg Prod.fst h
      exact (hy' ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩).elim

/-- **An annulus and a coupon beside it** are drawn as a Morse drawing exactly when neither the
highest nor the lowest point of the annulus has the height of a point of the coupon. -/
theorem isMorse_loopAndCoupon_iff (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) (7 / 8)) (X : C) (f : 𝟙_ C ⟶ 𝟙_ C) :
    IsMorse (annuli (loopAndCoupon h hh X f)) (ends _) (strand _) (coupon _) ↔
      3 / 4 ∉ Icc h (h + 1 / 8) ∧ 1 / 4 ∉ Icc h (h + 1 / 8) := by
  have hs : strand (loopAndCoupon h hh X f) = fun _ s ↦ (loopStrand s).2 := funext fun r ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) r 0
    rfl
  have hc : ∀ c, coupon (loopAndCoupon h hh X f) c =
      (fun q ↦ (flatPlaque (1 / 4, 7 / 8, h) (1 / 16) (1 / 8) q).2) '' unitSquare := fun c ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) c 0
    rfl
  have hT : annuli (loopAndCoupon h hh X f) = (univ : Set (Fin 1)) := eq_univ_of_forall fun r ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) r 0
    rfl
  have hout : ∀ r s c, strand (loopAndCoupon h hh X f) r s ∉ coupon (loopAndCoupon h hh X f) c := by
    intro r s c h1
    rw [hs, hc] at h1
    obtain ⟨q, hq, h2⟩ := h1
    have h3 : 7 / 8 + 1 / 16 * q.1 = 1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s) :=
      congrArg Prod.fst h2
    linarith [Real.cos_le_one (2 * Real.pi * s), hq.1.1]
  have hg := isGeneric_loopStrand_iff (v := coupon (loopAndCoupon h hh X f))
  have hV : ∀ x : ℝ, x ∈ Icc h (h + 1 / 8) ↔
      ∃ c, ∃ p ∈ coupon (loopAndCoupon h hh X f) c, p.2 = x := fun x ↦ by
    simp only [hc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(0 : Fin 1), _, ⟨(0, 8 * (x - h)), ⟨by simp, by simp only; linarith,
        by simp only; linarith⟩, rfl⟩, ?_⟩
      simp only [flatPlaque]
      ring
    · rintro ⟨-, _, ⟨q, hq, rfl⟩, rfl⟩
      have h1 := hq.2.1
      have h2 := hq.2.2
      constructor <;> simp only [flatPlaque] <;> linarith
  constructor
  · intro h1
    have h2 := h1.generic
    rw [hs, hT] at h2
    simp only [hV]
    exact ⟨fun ⟨c, p, hp, h4⟩ ↦ ((hg.1 h2).2 c p hp).2 h4,
      fun ⟨c, p, hp, h4⟩ ↦ ((hg.1 h2).2 c p hp).1 h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ ↦ RibbonDrawing.periodic_strand, fun c _ ↦ RibbonDrawing.of_mem_ends,
      RibbonDrawing.isConnected_coupon, fun r s hs' c ↦ iff_of_false (hout r s c) fun h3 ↦ ?_, ?_⟩
    · obtain ⟨q, hq, h4⟩ := (RibbonDrawing.mem_ends_iff hs'.1).1 h3
      exact hout r s c ⟨q, hq, congrArg Prod.snd h4⟩
    · rw [hs, hT]
      exact hg.2 ⟨fun c c' _ _ _ _ _ ↦ Subsingleton.elim (α := Fin 1) c c', fun c p hp ↦
        ⟨fun h3 ↦ h2 ((hV _).2 ⟨c, p, hp, h3⟩), fun h3 ↦ h1 ((hV _).2 ⟨c, p, hp, h3⟩)⟩⟩

end Ribbons

section Tangle

variable {m n : ℕ}

/-- The circles among the strands of a tangle. -/
abbrev circles (m n : ℕ) : Set (Fin m ⊕ Fin n) := range Sum.inr

/-- The times of an arc of a tangle. -/
theorem mem_times_arc {i : Fin m} {s : ℝ} : s ∈ times (circles m n) (.inl i) ↔ s ∈ Icc 0 1 := by
  rw [(times_eq _ _).1 (by simp)]

/-- The times of a circle of a tangle. -/
theorem mem_times_circle {i : Fin n} {s : ℝ} :
    s ∈ times (circles m n) (.inr i) ↔ s ∈ Ico 0 1 := by
  rw [(times_eq _ _).2 (by simp)]

/-- The strands of a tangle in space, arcs and circles. -/
def spaceStrand (T : TangleB m n) : Fin m ⊕ Fin n → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim T.arc T.circle

/-- The drawing of a tangle in the `(x, z)`-plane. -/
def drawing (T : TangleB m n) (i : Fin m ⊕ Fin n) (s : ℝ) : ℝ × ℝ :=
  TangleB.proj (spaceStrand T i s)

/-- The projected velocity is the velocity of the projection. -/
theorem deriv_drawing (T : TangleB m n) (i : Fin m ⊕ Fin n) (s : ℝ) :
    deriv (drawing T i) s = TangleB.proj (deriv (spaceStrand T i) s) := by
  have h : DifferentiableAt ℝ (spaceStrand T i) s := by
    cases i
    · exact ((T.arc_contDiff _).differentiable (by simp)) s
    · exact ((T.circle_contDiff _).differentiable (by simp)) s
  exact (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt.comp_hasDerivAt s h.hasDerivAt).deriv

/-- Distinct points of the strands are distinct points of space. -/
theorem spaceStrand_injective (T : TangleB m n) {a b : (Fin m ⊕ Fin n) × ℝ}
    (ha : a.2 ∈ times (circles m n) a.1) (hb : b.2 ∈ times (circles m n) b.1)
    (h : spaceStrand T a.1 a.2 = spaceStrand T b.1 b.2) : a = b := by
  obtain ⟨i | i, s⟩ := a <;> obtain ⟨j | j, t⟩ := b
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i j s (mem_times_arc.1 ha) t (mem_times_arc.1 hb) h
    rfl
  · exact (T.arc_ne_circle i j s (mem_times_arc.1 ha) t h).elim
  · exact (T.arc_ne_circle j i t (mem_times_arc.1 hb) s h.symm).elim
  · obtain ⟨rfl, rfl⟩ :=
      T.circle_injective i j s (mem_times_circle.1 ha) t (mem_times_circle.1 hb) h
    rfl

/-- The points of a tangle with their velocities, by the strands. -/
theorem mem_jets_iff (T : TangleB m n) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ T.jets ↔ ∃ a : (Fin m ⊕ Fin n) × ℝ, a.2 ∈ times (circles m n) a.1 ∧
      j = (spaceStrand T a.1 a.2, deriv (spaceStrand T a.1) a.2) := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
    · exact ⟨(.inl i, t), mem_times_arc.2 ht, rfl⟩
    · refine ⟨(.inr k, Int.fract t),
        mem_times_circle.2 ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
      have h : ∀ s, T.circle k (s - ⌊t⌋) = T.circle k s := fun s ↦ by
        simpa using (T.circle_periodic k).sub_int_mul_eq (x := s) ⌊t⌋
      have h1 : T.circle k (Int.fract t) = T.circle k t := h t
      have h2 : deriv (T.circle k) (Int.fract t) = deriv (T.circle k) t := by
        have h3 := deriv_comp_sub_const (f := T.circle k) (a := (⌊t⌋ : ℝ)) (x := t)
        rw [funext h] at h3
        exact h3.symm
      exact Prod.ext h1.symm h2.symm
  · rintro ⟨⟨i | i, s⟩, hs, rfl⟩
    · exact .inl ⟨i, s, mem_times_arc.1 hs, rfl⟩
    · exact .inr ⟨i, s, rfl⟩

/-- The points of a tangle, by the strands. -/
theorem mem_carrier_iff (T : TangleB m n) {p : ℝ × ℝ × ℝ} : p ∈ T.carrier ↔
    ∃ a : (Fin m ⊕ Fin n) × ℝ, a.2 ∈ times (circles m n) a.1 ∧ p = spaceStrand T a.1 a.2 := by
  have h : p ∈ T.carrier ↔ ∃ j ∈ T.jets, j.1 = p := by
    simp only [TangleB.carrier, TangleB.jets, mem_union, mem_iUnion, mem_image, mem_range,
      mem_ofPred_eq]
    constructor
    · rintro (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
      · exact ⟨_, .inl ⟨i, t, ht, rfl⟩, rfl⟩
      · exact ⟨_, .inr ⟨k, t, rfl⟩, rfl⟩
    · rintro ⟨j, ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩, rfl⟩
      · exact .inl ⟨i, t, ht, rfl⟩
      · exact .inr ⟨k, t, rfl⟩
  rw [h]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_jets_iff T).1 hj
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (mem_jets_iff T).2 ⟨a, ha, rfl⟩, rfl⟩

/-- Distinct points of a tangle over one point of the plane are a double point of its drawing. -/
theorem isDoublePoint_drawing_iff (T : TangleB m n) {a b : (Fin m ⊕ Fin n) × ℝ} :
    IsDoublePoint (times (circles m n)) (drawing T) a b ↔
      a.2 ∈ times (circles m n) a.1 ∧ b.2 ∈ times (circles m n) b.1 ∧
      spaceStrand T a.1 a.2 ≠ spaceStrand T b.1 b.2 ∧
        TangleB.proj (spaceStrand T a.1 a.2) = TangleB.proj (spaceStrand T b.1 b.2) :=
  and_congr_right fun ha ↦ and_congr_right fun hb ↦ and_congr_left' <| not_congr
    ⟨fun h ↦ by rw [h], spaceStrand_injective T ha hb⟩

/-- **The crossings of a tangle** in the library are the points of the plane at which the double
points of its drawing lie. -/
theorem crossings_eq (T : TangleB m n) :
    T.crossings = {p | ∃ a b, IsDoublePoint (times (circles m n)) (drawing T) a b ∧
      drawing T a.1 a.2 = p} := by
  ext p
  constructor
  · rintro ⟨q, hq, q', hq', hne, h, h'⟩
    obtain ⟨a, ha, rfl⟩ := (mem_carrier_iff T).1 hq
    obtain ⟨b, hb, rfl⟩ := (mem_carrier_iff T).1 hq'
    exact ⟨a, b, (isDoublePoint_drawing_iff T).2 ⟨ha, hb, hne, h.trans h'.symm⟩, h⟩
  · rintro ⟨a, b, hab, rfl⟩
    obtain ⟨ha, hb, hne, h⟩ := (isDoublePoint_drawing_iff T).1 hab
    exact ⟨_, (mem_carrier_iff T).2 ⟨a, ha, rfl⟩, _, (mem_carrier_iff T).2 ⟨b, hb, rfl⟩, hne, rfl,
      h.symm⟩

/-- **A Morse drawing of a tangle is a generic projection** in the sense of the library: it has no
cusps, no tangencies and no triple points. -/
theorem hasGenericProjection_of_isMorse (T : TangleB m n)
    (h : IsMorse (circles m n) Empty.elim (drawing T) Empty.elim) : T.HasGenericProjection := by
  refine ⟨fun j hj ↦ ?_, fun j hj j' hj' hne h1 ↦ ?_, fun p hp q hq r hr hpq hqr ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (mem_jets_iff T).1 hj
    exact deriv_drawing T _ _ ▸ h.generic.immersed a.1 a.2 ha
  · obtain ⟨a, ha, rfl⟩ := (mem_jets_iff T).1 hj
    obtain ⟨b, hb, rfl⟩ := (mem_jets_iff T).1 hj'
    have h2 := h.generic.transverse a b ((isDoublePoint_drawing_iff T).2 ⟨ha, hb, hne, h1⟩) nofun
    rw [deriv_drawing, deriv_drawing, LinearIndependent.pair_iff] at h2
    intro h3
    set u := TangleB.proj (deriv (spaceStrand T a.1) a.2)
    set v := TangleB.proj (deriv (spaceStrand T b.1) b.2)
    have h3' : u.1 * v.2 - u.2 * v.1 = 0 := h3
    have h4 := h2 v.2 (-u.2) (Prod.ext (by simp; linarith) (by simp; ring))
    have h5 := h2 v.1 (-u.1) (Prod.ext (by simp; ring) (by simp; linarith))
    exact one_ne_zero (h2 1 0 (Prod.ext (by simpa using h5.2) (by simpa using h4.2))).1
  · obtain ⟨a, ha, rfl⟩ := (mem_carrier_iff T).1 hp
    obtain ⟨b, hb, rfl⟩ := (mem_carrier_iff T).1 hq
    obtain ⟨d, hd, rfl⟩ := (mem_carrier_iff T).1 hr
    by_contra h0
    push Not at h0
    rw [no_triple h.generic nofun
      ((isDoublePoint_drawing_iff T).2 ⟨hb, ha, h0.1.symm, hpq.symm⟩)
      ((isDoublePoint_drawing_iff T).2 ⟨hb, hd, h0.2.1, hqr⟩)] at h0
    exact h0.2.2 rfl

end Tangle

/-- **Links**: the Morse drawings of links in the library are the Morse drawings of graphs without
vertices whose strands are all closed. -/
theorem isMorse_link_iff {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    IsMorse univ Empty.elim (fun i s ↦ (Published3.LinkProjection.shadow L i (2 * Real.pi * s) 0,
      Published3.LinkProjection.shadow L i (2 * Real.pi * s) 1)) Empty.elim ↔
        Published3.LinkProjection.IsMorseDrawing L :=
  (Published3.Links.MorseDrawing.isMorseDrawing_iff_isMorse L).symm

end Published2.PlaneDrawingSanity
