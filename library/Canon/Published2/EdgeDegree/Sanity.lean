import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Lemmas.Links2.EdgeDegree
import Canon.Published2.EdgeDegree

/-!
# Tests for the degree of an edge of a gluing of tetrahedra

The degree of an edge is the number of steps of the walk around it; both edges of the complement of
the figure-eight knot have degree six, and the edge that a 2–3 move creates has degree three. The
edges of the tetrahedra are distributed over the edges of the space, and every triangle has
degree two.
-/

namespace Published2.EdgeDegree.Sanity

universe u

variable {τ : Type u} {g : TetrahedralGluing τ}

/-- Link. The simplex with the single vertex `a` is the vertex that the library calls
`TetrahedralGluing.vertex`. -/
theorem simplex_singleton (t : τ) (a : Fin 4) : simplex g t {a} = {g.vertex t a} := by
  have hne (b : Fin 4) (hb : b ≠ a) : (Pi.single a 1 : Fin 4 → ℝ) b = 0 :=
    Pi.single_eq_of_ne hb _
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' (b : Fin 4) (hb : b ≠ a) : (x : Fin 4 → ℝ) b = 0 :=
      hx b (mt Finset.mem_singleton.1 hb)
    have hsum : ∑ b, (x : Fin 4 → ℝ) b = 1 := x.2.2
    rw [Finset.sum_eq_single a (fun b _ hb => hx' b hb)
      fun h => absurd (Finset.mem_univ a) h] at hsum
    refine congrArg (fun y => Quot.mk g.Glued ⟨t, y⟩) (Subtype.ext (funext fun b => ?_))
    rcases eq_or_ne b a with rfl | hb
    · exact hsum.trans (Pi.single_eq_same (M := fun _ => ℝ) b 1).symm
    · exact (hx' b hb).trans (hne b hb).symm
  · rintro rfl
    exact ⟨⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩,
      fun b hb => hne b (mt Finset.mem_singleton.2 hb), rfl⟩

/-- Example. In the complement of the figure-eight knot every walk around an edge returns after six
steps, and not after two. -/
theorem next_figureEight (x : Corner (Fin 2)) :
    (next FigureEightKnot.gluing)^[6] x = x ∧ (next FigureEightKnot.gluing)^[2] x ≠ x := by
  revert x
  decide

/-- Property. The degree of the edge in which the faces `a` and `b` of the tetrahedron `t` meet is
the number of steps after which the walk around this edge returns. -/
theorem degree_eq_minimalPeriod (t : τ) {a b : Fin 4} (hab : a ≠ b) :
    degree g (simplex g t {a, b}ᶜ) = Function.minimalPeriod (next g) ⟨(t, a, b), hab⟩ :=
  EdgeDegree.degree_eq_minimalPeriod (g := g) ⟨(t, a, b), hab⟩

private theorem minimalPeriod_eq {α : Type*} {f : α → α} {x : α} {n : ℕ} (hn : 0 < n)
    (h : f^[n] x = x) (h' : ∀ k, 0 < k → k < n → f^[k] x ≠ x) : Function.minimalPeriod f x = n := by
  refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hn h) (not_lt.1 fun hlt => ?_)
  exact h' _ (Function.IsPeriodicPt.minimalPeriod_pos hn h) hlt
    (Function.isPeriodicPt_minimalPeriod f x)

/-- Example. Each of the twelve edges of the two tetrahedra of the figure-eight knot complement
becomes an edge of degree six. -/
theorem degree_figureEight (t : Fin 2) {a b : Fin 4} (hab : a ≠ b) :
    degree FigureEightKnot.gluing (simplex FigureEightKnot.gluing t {a, b}ᶜ) = 6 := by
  rw [degree_eq_minimalPeriod t hab]
  refine minimalPeriod_eq (by norm_num) ?_ fun k hk hk' => ?_
  · revert t a b
    decide
  · interval_cases k <;> revert t a b <;> decide

/-- Example. A 2–3 move replaces two tetrahedra by three around a new edge of degree three, the edge
with the vertices `k` and `3` in the new tetrahedron `k`. -/
theorem degree_move23 {K : TetrahedralGluing (τ ⊕ Fin 2)} {L : TetrahedralGluing (τ ⊕ Fin 3)}
    (h : TetrahedralGluing.IsMove23 K L) (k : Fin 3) :
    degree L (simplex L (.inr k) {k.castSucc, 3}) = 3 := by
  have hstep (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hlj : l.castSucc ≠ j.castSucc) :
      next L ⟨(.inr i, l.castSucc, j.castSucc), hlj⟩ =
        ⟨(.inr j, i.castSucc, l.castSucc), fun h => hil (Fin.castSucc_injective 3 h)⟩ := by
    obtain ⟨h1, h2⟩ := h.2.2.1 i j hij
    refine Subtype.ext ?_
    simp only [next, h1, h2, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hil (Fin.castSucc_injective 3 h).symm) hlj]
  obtain ⟨l, j, hkj, hkl, hlj, hs⟩ : ∃ l j : Fin 3, k ≠ j ∧ k ≠ l ∧ l.castSucc ≠ j.castSucc ∧
      ({k.castSucc, 3} : Finset (Fin 4)) = {l.castSucc, j.castSucc}ᶜ := by
    revert k
    decide
  have hjl : j ≠ l := fun h => hlj (congrArg _ h.symm)
  have h1 := hstep k j l hkj hkl hlj
  have h2 := hstep j l k hjl hkj.symm fun h => hkl (Fin.castSucc_injective 3 h)
  have h3 := hstep l k j hkl.symm hjl.symm fun h => hkj (Fin.castSucc_injective 3 h).symm
  rw [hs, degree_eq_minimalPeriod _ hlj]
  refine minimalPeriod_eq (by norm_num) ?_ fun m hm hm' h => ?_
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one, h1, h2,
      h3]
  · interval_cases m
    · rw [Function.iterate_one, h1] at h
      exact hkj (Sum.inr_injective (congrArg (fun x : Corner _ => x.1.1) h)).symm
    · rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2] at h
      exact hkl (Sum.inr_injective (congrArg (fun x : Corner _ => x.1.1) h)).symm

/-- Property. Every triangle has degree two: it is the image of two faces of the tetrahedra. -/
theorem degree_triangle (t : τ) (a : Fin 4) : degree g (simplex g t {a}ᶜ) = 2 := by
  let F (x : τ × Fin 4) : τ × Finset (Fin 4) := (x.1, {x.2}ᶜ)
  have hF {x y : τ × Fin 4} (h : F x = F y) : x = y := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (Finset.singleton_injective (compl_injective h2))
  have hcard (x : τ × Fin 4) : (F x).2.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    norm_num
  have hpartner (x : τ × Fin 4) (e : τ × Finset (Fin 4)) :
      FaceGlued g (F x) e ↔ e = F (g.partner x) := by
    constructor
    · rintro ⟨c, hc, h1, h2⟩
      obtain rfl : c = x.2 := by simpa [F] using hc
      refine Prod.ext h1.symm (h2.trans ?_)
      ext b
      simp [F, ← g.vertexMap_self x, Equiv.symm_apply_eq]
    · rintro rfl
      refine ⟨x.2, by simp [F], rfl, ?_⟩
      ext b
      simp [F, ← g.vertexMap_self x, Equiv.symm_apply_eq]
  have hgen {e e' : τ × Finset (Fin 4)} (h : Relation.EqvGen (FaceGlued g) e e') :
      ∀ x, (e = F x → e' = F x ∨ e' = F (g.partner x)) ∧
        (e' = F x → e = F x ∨ e = F (g.partner x)) := by
    induction h with
    | rel e e' h =>
      exact fun x => ⟨fun hx => .inr ((hpartner x e').1 (hx ▸ h)),
        fun hx => .inr ((hpartner x e).1 (hx ▸ h.symm))⟩
    | refl e => exact fun x => ⟨.inl, .inl⟩
    | symm _ _ _ ih => exact fun x => (ih x).symm
    | trans e e' e'' _ _ ih ih' =>
      refine fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases (ih x).1 hx with h | h
        · exact (ih' x).1 h
        · have h1 := (ih' _).1 h
          rw [g.partner_partner] at h1
          exact h1.symm
      · rcases (ih' x).2 hx with h | h
        · exact (ih x).2 h
        · have h1 := (ih _).2 h
          rw [g.partner_partner] at h1
          exact h1.symm
  have hglued : Relation.EqvGen (FaceGlued g) (F (t, a)) (F (g.partner (t, a))) :=
    .rel _ _ ((hpartner _ _).2 rfl)
  refine Nat.card_eq_two_iff.2 ⟨⟨F (t, a), hcard _, rfl⟩,
    ⟨F (g.partner (t, a)), hcard _, (simplex_eq_of_eqvGen hglued).symm⟩, fun h => ?_, ?_⟩
  · exact g.partner_ne (t, a) (hF (congrArg Subtype.val h)).symm
  · refine Set.eq_univ_of_forall fun f => ?_
    have h1 := (simplex_eq_simplex_iff f.2.1 (hcard (t, a))).1 f.2.2
    rcases (hgen h1 (t, a)).2 rfl with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)

open scoped Classical in
/-- Property. The degrees of the edges add up to six times the number of tetrahedra. -/
theorem sum_degree [Fintype τ] :
    ∑ c ∈ ((Finset.univ : Finset τ) ×ˢ (Finset.univ : Finset (Fin 4)).powersetCard 2).image
      (fun f => simplex g f.1 f.2), degree g c = 6 * Fintype.card τ := by
  have hsix : ((Finset.univ : Finset τ) ×ˢ (Finset.univ : Finset (Fin 4)).powersetCard 2).card =
      6 * Fintype.card τ := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, mul_comm]
    rfl
  rw [← hsix, Finset.card_eq_sum_card_image fun f => simplex g f.1 f.2]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hc
  rw [degree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_powersetCard, Finset.subset_univ] at he ⊢
  have hpos {s : Finset (Fin 4)} (h : s.card = 2) : s.Nonempty :=
    Finset.card_pos.1 (h ▸ Nat.zero_lt_two)
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨hpos h.1, h.2⟩⟩
  rw [card_eq_of_eqvGen ((simplex_eq_simplex_iff h.1 (hpos he)).1 h.2), he]

end Published2.EdgeDegree.Sanity
