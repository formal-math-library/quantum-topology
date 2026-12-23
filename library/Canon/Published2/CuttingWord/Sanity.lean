/-
Tests for cutting words.
-/
import Canon.Published2.CuttingWord
import Canon.Lemmas.Links2.CuttingWord.Wheel

/-!
# Tests for cutting words

The cutting word is unique when the edges are disjoint simple arcs, and it does not depend on the
point where the closed curve starts.  The curves with the empty word are those that miss the graph.

Example: the unit circle of the plane, run through counterclockwise, crosses the `n` spokes of a
wheel in their order, each of them once, in the middle and from its right to its left.
Non-examples: a circle that touches an edge, or runs through an end point of an edge, has no cutting
word. -/

namespace Published2.CuttingWord.Test

open Module Set
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] {ι : Type*}
  {o : Manifold.Orientation I S} {e : ι → ℝ → S} {γ : ℝ → S} {w w' : Cycle (ι × ℤˣ × ℝ)}

/-- The curves with the empty cutting word are the closed curves that miss the graph. -/
theorem hasWord_nil_iff :
    HasWord o e γ Cycle.nil ↔
      Function.Periodic γ 1 ∧ ∀ s, γ s ∉ closure (⋃ i, e i '' Ioo 0 1) := by
  constructor
  · rintro ⟨hγ, t, l, hl, -, ht, h⟩
    obtain rfl : l = [] := (Cycle.coe_eq_nil _).1 hl
    obtain rfl : t = [] := List.forall₂_nil_right_iff.1 h
    refine ⟨hγ, fun s hs => ?_⟩
    have hs' : γ (Int.fract s) = γ s := by
      have := hγ.sub_int_mul_eq (x := s) ⌊s⌋
      rwa [mul_one] at this
    exact List.not_mem_nil ((ht (Int.fract s)).2
      ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, by rwa [hs']⟩)
  · rintro ⟨hγ, h⟩
    exact ⟨hγ, [], [], rfl, List.Pairwise.nil.sortedLT,
      fun s => by simpa using fun _ _ => h s, .nil⟩

/-- A closed curve with a cutting word meets the graph only where it crosses an edge. -/
theorem exists_crosses (h : HasWord o e γ w) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hG : γ s ∈ closure (⋃ i, e i '' Ioo 0 1)) : ∃ x, Crosses o e γ s x := by
  obtain ⟨-, t, l, -, -, htm, hl⟩ := h
  obtain ⟨n, rfl⟩ := List.mem_iff_get.1 ((htm s).2 ⟨hs, hG⟩)
  obtain ⟨hlen, h⟩ := List.forall₂_iff_get.1 hl
  exact ⟨_, h n n.2 (hlen ▸ n.2)⟩

/-- Two bases of a plane that begin with the same vector and go on with opposite ones have opposite
orientations. -/
theorem orientation_ne {n : ℕ} {b b' : Basis (Fin n) ℝ E} {u v : E} (hb : List.ofFn b = [u, v])
    (hb' : List.ofFn b' = [u, -v]) : b.orientation ≠ b'.orientation := by
  obtain rfl : n = 2 := by simpa using congrArg List.length hb
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at hb hb'
  rw [Ne, Basis.orientation_eq_iff_det_pos]
  have h : (b' : Fin 2 → E) = fun i => (![1, -1] : Fin 2 → ℝ) i • b i := by
    funext i
    fin_cases i
    · simpa using hb'.1.trans hb.1.symm
    · simpa using hb'.2.trans (congrArg Neg.neg hb.2.symm)
  rw [h, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ,
    AlternatingMap.coe_multilinearMap, Basis.det_self]
  simp

/-- **Uniqueness.**  If the edges are disjoint simple arcs, a closed curve has at most one cutting
word. -/
theorem hasWord_unique (he : ∀ i j, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 1,
    e i p = e j q → i = j ∧ p = q) (h : HasWord o e γ w) (h' : HasWord o e γ w') : w = w' := by
  obtain ⟨-, t, l, rfl, ht, htm, hl⟩ := h
  obtain ⟨-, t', l', rfl, ht', htm', hl'⟩ := h'
  obtain rfl := ht.eq_of_mem_iff ht' fun s => (htm s).trans (htm' s).symm
  have hu : Relator.RightUnique (Crosses o e γ) := by
    rintro s ⟨i, ε, p⟩ ⟨j, ε', q⟩ ⟨hp, hs, b, hb, hbl⟩ ⟨hq, hs', b', hb', hbl'⟩
    obtain ⟨rfl, rfl⟩ := he i j p hp q hq (hs.symm.trans hs')
    suffices ε = ε' by rw [this]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
    · rfl
    · exact absurd (hb.trans hb'.symm) (orientation_ne (by simpa using hbl) (by simpa using hbl'))
    · exact absurd (hb'.trans hb.symm) (orientation_ne (by simpa using hbl') (by simpa using hbl))
    · rfl
  rw [List.right_unique_forall₂' hu hl hl']

omit [IsManifold I 1 S] in
/-- The velocity of a curve that is run through from a later time on. -/
theorem velocity_add (a s : ℝ) : velocity I (fun u => γ (u + a)) s = velocity I γ (s + a) := by
  have hτ : ∀ c u : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun v : ℝ => v + c) u
      (ContinuousLinearMap.id ℝ ℝ) := fun c u =>
    ((hasFDerivAt_id u).add_const c).hasMFDerivAt
  by_cases h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (s + a)
  · have h' := (h.hasMFDerivAt.comp s (hτ a s)).mfderiv
    rw [velocity, velocity, show (fun u => γ (u + a)) = γ ∘ fun u => u + a from rfl, h']
    rfl
  · have h' : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u => γ (u + a)) s := fun hd => h <| by
      have hd' : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u => γ (u + a)) (s + a + -a) := by simpa using hd
      simpa [Function.comp_def] using hd'.comp (s + a) (hτ (-a) (s + a)).mdifferentiableAt
    rw [velocity, velocity, mfderiv_zero_of_not_mdifferentiableAt h,
      mfderiv_zero_of_not_mdifferentiableAt h']
    rfl

/-- A curve that is run through from a later time on crosses an edge earlier by this time. -/
theorem crosses_add_iff (a s : ℝ) (x : ι × ℤˣ × ℝ) :
    Crosses o e (fun u => γ (u + a)) s x ↔ Crosses o e γ (s + a) x := by
  simp only [Crosses, velocity_add]

/-- **The starting point.**  The cutting word does not depend on the point where the closed curve
starts. -/
theorem hasWord_add (a : ℝ) (h : HasWord o e γ w) : HasWord o e (fun u => γ (u + a)) w := by
  obtain ⟨hγ, t, l, rfl, ht, htm, hl⟩ := h
  have hγ' : ∀ u (k : ℤ), γ (u + k) = γ u := fun u k => by simpa using hγ.int_mul k u
  have hfr : (fun u => γ (u + a)) = fun u => γ (u + Int.fract a) := funext fun u => by
    rw [← hγ' (u + Int.fract a) ⌊a⌋, add_assoc, Int.fract_add_floor]
  rw [hfr]
  have h0 := Int.fract_nonneg a
  have h1 := Int.fract_lt_one a
  generalize Int.fract a = c at h0 h1
  have hsub : ∀ P : ℝ → Bool, (t.filter P).SortedLT := fun P => (ht.pairwise.filter P).sortedLT
  obtain ⟨t₁, t₂, e, hs₁, hs₂, hm₁, hm₂⟩ : ∃ t₁ t₂ : List ℝ, t = t₁ ++ t₂ ∧ t₁.SortedLT ∧
      t₂.SortedLT ∧ (∀ s, s ∈ t₁ ↔ s ∈ t ∧ s < c) ∧ ∀ s, s ∈ t₂ ↔ s ∈ t ∧ c ≤ s := by
    refine ⟨t.filter (· < c), t.filter (c ≤ ·), ht.eq_of_mem_iff ?_ fun s => ?_, hsub _, hsub _,
      fun s => by simp, fun s => by simp⟩
    · refine (List.pairwise_append.2 ⟨(hsub _).pairwise, (hsub _).pairwise, ?_⟩).sortedLT
      intro x hx y hy
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      exact hx.2.trans_le hy.2
    · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, ← and_or_left]
      exact (and_iff_left (lt_or_ge s c)).symm
  subst e
  have hf : List.Forall₂ (flip (Crosses o e γ)) l (t₁ ++ t₂) := List.Forall₂.flip hl
  refine ⟨fun u => (congrArg γ (add_right_comm u 1 c)).trans (hγ (u + c)),
    t₂.map (· - c) ++ t₁.map (· + (1 - c)),
    l.drop t₁.length ++ l.take t₁.length, ?_, ?_, fun s => ?_, ?_⟩
  · rw [Cycle.coe_eq_coe]
    simpa using List.isRotated_append (l := l.drop t₁.length) (l' := l.take t₁.length)
  · refine (List.pairwise_append.2 ⟨?_, ?_, ?_⟩).sortedLT
    · exact hs₂.pairwise.map _ fun _ _ h => sub_lt_sub_right h c
    · exact hs₁.pairwise.map _ fun _ _ h => by linarith
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      have hu' := ((htm u).1 ((hm₂ u).1 hu).1).1.2
      have hv' := ((htm v).1 ((hm₁ v).1 hv).1).1.1
      linarith
  · simp only [List.mem_append, List.mem_map, hm₁, hm₂, htm]
    constructor
    · rintro (⟨x, ⟨⟨hx, hG⟩, hc⟩, rfl⟩ | ⟨x, ⟨⟨hx, hG⟩, hc⟩, rfl⟩)
      · exact ⟨⟨by linarith, by linarith [hx.2]⟩, by simpa using hG⟩
      · refine ⟨⟨by linarith [hx.1], by linarith⟩, ?_⟩
        rw [show x + (1 - c) + c = x + 1 by ring, hγ]
        exact hG
    · rintro ⟨hs, hG⟩
      rcases lt_or_ge (s + c) 1 with h | h
      · exact Or.inl ⟨s + c, ⟨⟨⟨by linarith [hs.1], h⟩, hG⟩, by linarith [hs.1]⟩, by ring⟩
      · refine Or.inr ⟨s + c - 1, ⟨⟨⟨by linarith, by linarith [hs.2]⟩, ?_⟩, by linarith [hs.2]⟩,
          by ring⟩
        rwa [hγ.sub_eq]
  · have hR : ∀ s x, Crosses o e γ s x → Crosses o e (fun u => γ (u + c)) (s - c) x := fun s x h =>
      (crosses_add_iff c (s - c) x).2 (by rwa [sub_add_cancel])
    have hR' : ∀ s x, Crosses o e γ s x → Crosses o e (fun u => γ (u + c)) (s + (1 - c)) x := by
      intro s x h
      rw [crosses_add_iff, show s + (1 - c) + c = s + 1 by ring, ← crosses_add_iff,
        show (fun u => γ (u + 1)) = γ from funext hγ]
      exact h
    exact List.rel_append
      (List.forall₂_map_left_iff.2 ((List.forall₂_drop_append l t₁ t₂ hf).flip.imp hR))
      (List.forall₂_map_left_iff.2 ((List.forall₂_take_append l t₁ t₂ hf).flip.imp hR'))

end General

/-! ### The wheel -/

/-- In the plane a curve crosses an edge with the sign of the determinant of the two velocities. -/
theorem crosses_plane_iff {ι : Type*} {e : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s p : ℝ} {i : ι} {ε : ℤˣ} :
    Crosses (Manifold.Orientation.euclidean 2) e γ s (i, ε, p) ↔ p ∈ Ioo 0 1 ∧ γ s = e i p ∧
      0 < velocity (𝓡 2) γ s 0 * (ε • velocity (𝓡 2) (e i) p) 1 -
        velocity (𝓡 2) γ s 1 * (ε • velocity (𝓡 2) (e i) p) 0 :=
  and_congr_right fun _ => and_congr_right fun _ => exists_basis_iff (γ s) _ _

/-- **A circle around the hub of a wheel.**  The unit circle, run through counterclockwise, crosses
the `n` spokes of length `2` in their order, each of them in the middle and from its right to its
left. -/
theorem hasWord_wheel (n : ℕ) :
    HasWord (Manifold.Orientation.euclidean 2) (spoke n) circle
      ((List.finRange n).map fun k : Fin n => (k, (-1 : ℤˣ), (1 / 2 : ℝ)) : List _) := by
  refine ⟨periodic_circle, (List.finRange n).map fun k : Fin n => (k / n : ℝ), _, rfl, ?_,
    fun s => ?_, ?_⟩
  · refine (List.Pairwise.map _ (fun a b hab => ?_) (List.pairwise_lt_finRange n)).sortedLT
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (a.1.zero_le.trans_lt a.2)
    exact (div_lt_div_iff_of_pos_right hn).2 (Nat.cast_lt.2 hab)
  · simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨div_mem_Ico k, (circle_mem_iff n (div_mem_Ico k)).2 ⟨k, rfl⟩⟩
    · rintro ⟨hs, h⟩
      obtain ⟨k, rfl⟩ := (circle_mem_iff n hs).1 h
      exact ⟨k, rfl⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro k _
    exact ⟨by norm_num, by simp [spoke], exists_basis_wheel k⟩

/-- **The order matters.**  Three spokes are not crossed in the opposite order. -/
theorem not_hasWord_wheel : ¬ HasWord (Manifold.Orientation.euclidean 2) (spoke 3) circle
    ([(0, -1, 1 / 2), (2, -1, 1 / 2), (1, -1, 1 / 2)] : List (Fin 3 × ℤˣ × ℝ)) := fun h => by
  have h' := congrArg (Cycle.map Prod.fst) (hasWord_unique
    (fun i j p hp q hq => spoke_injective hp.1 hq.1) h (hasWord_wheel 3))
  revert h'
  simp only [Cycle.map_coe, List.map_cons, List.map_nil, List.map_map]
  decide

/-- **An end point.**  The circle runs through the end point of the radius to `(1, 0)`, so that it
has no cutting word along this radius. -/
theorem not_hasWord_radius (w : Cycle (Unit × ℤˣ × ℝ)) :
    ¬ HasWord (Manifold.Orientation.euclidean 2) (fun _ p => p • circle 0) circle w := fun h => by
  have hc : Continuous fun p : ℝ => p • circle 0 := by fun_prop
  have h1 : (1 : ℝ) ∈ closure (Ioo 0 1) := by simp [closure_Ioo]
  obtain ⟨x, hp, h, -⟩ := exists_crosses h (s := 0) (by simp) <| by
    simpa using hc.closure_preimage_subset _ (closure_mono (subset_preimage_image _ _) h1)
  exact hp.2.ne (eq_and_eq_of_smul_circle_eq hp.1.le one_pos (by simp) (by simp)
    (h.symm.trans (one_smul ℝ (circle 0)).symm)).1

/-- **Contact.**  The vertical segment through the point `(1, 0)` touches the unit circle, so that
the circle has no cutting word along it. -/
theorem not_hasWord_tangent (w : Cycle (Unit × ℤˣ × ℝ)) :
    ¬ HasWord (Manifold.Orientation.euclidean 2) (fun _ => tangent) circle w := fun h => by
  obtain ⟨⟨u, ε, p⟩, hx⟩ := exists_crosses h (s := 0) (by simp) <|
    subset_closure (mem_iUnion.2 ⟨(), 1 / 2, by norm_num, by simp [tangent, circle]⟩)
  have h := (crosses_plane_iff.1 hx).2.2
  rw [velocity, velocity, mfderiv_circle, mfderiv_tangent] at h
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at h

end Published2.CuttingWord.Test
