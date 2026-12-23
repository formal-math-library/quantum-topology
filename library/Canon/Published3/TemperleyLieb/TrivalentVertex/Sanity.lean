/-
Tests for the trivalent vertices of Temperley–Lieb recoupling theory.
-/
import Canon.Published3.TemperleyLieb.TrivalentVertex
import Canon.TemperleyLieb.JonesWenzl.Sanity
import Canon.Lemmas.TemperleyLieb.FusionStep
import Canon.Lemmas.TemperleyLieb.TensorHom
import Canon.Lemmas.TemperleyLieb.TensorUnit
import Canon.Lemmas.TemperleyLieb.Turnback

/-!
# Trivalent vertices: tests

* The triad: no strand returns to its own leg (`triad_no_return`), the strands between the two upper
  legs are nested (`triad_nested`), and the others keep their order (`triad_left`, `triad_right`).
* The vertex in terms of the numbers of strands between its legs (`vertex_eq`), and zero for a
  triple that is not admissible (`vertex_one_one_one`).
* Values: for `(1, 1, 2)` the Jones–Wenzl element on two strands (`vertex_one_one_two`,
  `covertex_one_one_two`); for `(t + 1, 1, t)` a cup next to `t` strands, between Jones–Wenzl
  elements (`vertex_succ_one`), whose composite with its reflection is `Δ (t + 1) / Δ t` times the
  Jones–Wenzl element on `t` strands (`vertex_comp_covertex_succ_one`).
* Schur's lemma: vertices with different third legs compose to zero (`vertex_comp_covertex_of_ne`).
-/

namespace Published3

namespace Recoupling

namespace TrivalentVertexSanity

open CategoryTheory TemperleyLiebB

universe u

/-! ### The triad -/

section Triad

variable {a b c : ℕ} (i j l : ℕ) (ha : i + j = a) (hb : i + l = b) (hc : j + l = c)

/-- No strand of the triad returns to its own leg: bottom points are joined to top points, and a
strand between two top points joins one of the first `a` with one of the last `b`. -/
theorem triad_no_return :
    (∀ p p', (triad i j l ha hb hc).1 (Sum.inl p) ≠ Sum.inl p') ∧
      ∀ p p', (triad i j l ha hb hc).1 (Sum.inr p) = Sum.inr p' → ((p : ℕ) < a ↔ a ≤ p') := by
  subst ha hb hc
  constructor
  · rintro ⟨p, hp⟩ p'
    simp only [triad, triadPartner]
    split_ifs <;> simp
  · rintro ⟨p, hp⟩ ⟨p', hp'⟩
    simp only [triad, triadPartner]
    split_ifs <;> simp only [false_implies, Sum.inr.injEq, Fin.mk.injEq]
    omega

/-- The strands between the first two legs are nested: the points of the first leg that are joined
to the second one are its last `i` points, and the last of them is joined to the first point of the
second leg, and so on. -/
theorem triad_nested (p : ℕ) (hp : p < i) :
    (triad i j l ha hb hc).1 (Sum.inr ⟨a - 1 - p, by omega⟩) = Sum.inr ⟨a + p, by omega⟩ := by
  subst ha hb hc
  simp only [triad, triadPartner]
  rw [dif_neg (by omega), dif_pos (by omega)]
  simp only [Sum.inr.injEq, Fin.mk.injEq]
  omega

/-- The first `j` strands of the leg `c` go to the first points of the leg `a`. -/
theorem triad_left (p : ℕ) (hp : p < j) :
    (triad i j l ha hb hc).1 (Sum.inl ⟨p, by omega⟩) = Sum.inr ⟨p, by omega⟩ := by
  subst ha hb hc
  simp [triad, triadPartner, hp]

/-- The last `l` strands of the leg `c` go to the last points of the leg `b`. -/
theorem triad_right (p : ℕ) (hp : p < l) :
    (triad i j l ha hb hc).1 (Sum.inl ⟨c - 1 - p, by omega⟩) =
      Sum.inr ⟨a + b - 1 - p, by omega⟩ := by
  subst ha hb hc
  simp only [triad, triadPartner]
  rw [if_neg (by omega)]
  simp only [Sum.inr.injEq, Fin.mk.injEq]
  omega

end Triad

/-! ### The vertices -/

section Vertex

variable (k : Type u) [CommRing k] (δ : k)

variable {a b c : ℕ}

/-- The vertex of an admissible triple whose legs are joined by `i`, `j` and `l` strands, so that
`a = i + j`, `b = i + l` and `c = j + l`: the triad composed with the Jones–Wenzl elements of the
three legs. -/
theorem vertex_eq (i j l : ℕ) (ha : i + j = a) (hb : i + l = b) (hc : j + l = c) :
    vertex k δ a b c =
      (jonesWenzl k δ c : TLCat.obj k δ c ⟶ TLCat.obj k δ c) ≫
        (Finsupp.single (triad i j l ha hb hc) 1 : TLCat.obj k δ c ⟶ TLCat.obj k δ (a + b)) ≫
        tensorHom (jonesWenzl k δ a) (jonesWenzl k δ b) := by
  have h : GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c] := by
    refine ⟨fun r => ?_, fun r => ?_, i + j + l, ?_⟩
    · fin_cases r <;> simp
    · fin_cases r <;> simp <;> omega
    · simp
      omega
  have hi : (a + b - c) / 2 = i := by omega
  have hj : (a + c - b) / 2 = j := by omega
  have hl : (b + c - a) / 2 = l := by omega
  rw [vertex, dif_pos h]
  simp only [hi, hj, hl]

/-- A vertex whose triple is not admissible is zero, for instance the one with three legs of the
colour `1`. -/
theorem vertex_one_one_one : vertex k δ 1 1 1 = 0 := by
  refine dif_neg fun h => ?_
  obtain ⟨-, -, r, hr⟩ := h
  simp at hr
  omega

/-- The reflection of the juxtaposition of two morphisms is the juxtaposition of their
reflections. -/
theorem flipLin_tensorLin {m n m' n' : ℕ} (x : Diagram m n →₀ k) (y : Diagram m' n' →₀ k) :
    flipLin (tensorLin x y) = tensorLin (flipLin x) (flipLin y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single d r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single e r' =>
      rw [tensorLin_single_single, flipLin_single, flipLin_single, flipLin_single,
        tensorLin_single_single, Diagram.flip_tensor]

/-- The triad of the triple `(t + 1, 1, t)` is a cup to the right of `t` vertical strands. -/
theorem triad_cup (t : ℕ) :
    triad 1 t 0 (Nat.add_comm 1 t) (Nat.add_zero 1) (Nat.add_zero t) =
      (Diagram.id t).tensor Diagram.cup := by
  apply Subtype.ext
  funext x
  obtain ⟨w, rfl⟩ := (tensorEquiv t t 0 2).surjective x
  refine Eq.trans ?_ (tensorPartner_apply (Diagram.id t).1 Diagram.cup.1 w).symm
  rcases w with (⟨p, hp⟩ | ⟨p, hp⟩) | (p | p)
  · have h : (Diagram.id t).1 (Sum.inl ⟨p, hp⟩) = Sum.inr ⟨p, hp⟩ := rfl
    rw [tensorEquiv_inl_inl, Sum.map_inl, h, tensorEquiv_inl_inr]
    simp [triad, triadPartner, hp]
  · have h : (Diagram.id t).1 (Sum.inr ⟨p, hp⟩) = Sum.inl ⟨p, hp⟩ := rfl
    rw [tensorEquiv_inl_inr, Sum.map_inl, h, tensorEquiv_inl_inl]
    simp [triad, triadPartner, hp]
  · exact p.elim0
  · have h : Diagram.cup.1 (Sum.inr p) = Sum.inr p.rev := rfl
    rw [tensorEquiv_inr_inr, Sum.map_inr, h, tensorEquiv_inr_inr]
    simp only [triad, triadPartner]
    rw [dif_neg (by simp), dif_pos (by simp; omega)]
    simp only [Sum.inr.injEq, Fin.ext_iff, Fin.val_natAdd, Fin.val_rev]
    omega

/-- A combination of diagrams on `t` strands followed by the triad of `(t + 1, 1, t)` is the
combination with a cup on its right. -/
theorem compose_triad_cup {t : ℕ} (w : Diagram t t →₀ k) (Z : Diagram (t + 2) (t + 2) →₀ k) :
    compose δ w (compose δ (Finsupp.single
        (triad 1 t 0 (Nat.add_comm 1 t) (Nat.add_zero 1) (Nat.add_zero t)) 1) Z) =
      compose δ (tensorLin w (Finsupp.single Diagram.cup 1)) Z := by
  rw [triad_cup, tensorLin_single_cup δ, Diagram.bend_id, compose_assoc]

/-- The vertex of the triple `(t + 1, 1, t)` is the Jones–Wenzl element on `t` strands with a cup
on its right, followed by the Jones–Wenzl element on the first `t + 1` strands. -/
theorem vertex_succ_one (t : ℕ) : vertex k δ (t + 1) 1 t = fusionCup k δ t :=
  (vertex_eq k δ 1 t 0 (Nat.add_comm 1 t) (Nat.add_zero 1) (Nat.add_zero t)).trans
    (compose_triad_cup k δ _ _)

/-- The reflection of a cup morphism is a cap morphism. -/
theorem flipLin_cup {t : ℕ} (w : Diagram t t →₀ k) (Z : Diagram (t + 1) (t + 1) →₀ k) :
    flipLin (compose δ (tensorLin w (Finsupp.single Diagram.cup 1))
        (tensorLin Z (Finsupp.single (Diagram.id 1) 1))) =
      compose δ (tensorLin (flipLin Z) (Finsupp.single (Diagram.id 1) 1))
        (tensorLin (flipLin w) (Finsupp.single Diagram.cap 1)) := by
  refine (flipLin_compose δ _ _).trans (congrArg₂ (fun x y => compose δ x y) ?_ ?_)
  · exact flipLin_tensorLin_id Z
  · rw [flipLin_tensorLin, flipLin_single]
    rfl

/-- **The value of a bubble.**  The vertex of the triple `(t + 1, 1, t)` followed by its reflection
is `Δ (t + 1) / Δ t` times the Jones–Wenzl element on `t` strands. -/
theorem vertex_comp_covertex_succ_one (t : ℕ)
    (hΔ : ∀ j : ℕ, j < t + 2 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    vertex k δ (t + 1) 1 t ≫ covertex k δ (t + 1) 1 t =
      ((Polynomial.Chebyshev.S k (t + 1)).eval δ *
          Ring.inverse ((Polynomial.Chebyshev.S k t).eval δ)) •
        (jonesWenzl k δ t : TLCat.obj k δ t ⟶ TLCat.obj k δ t) := by
  have key : ∀ (w : Diagram t t →₀ k) (Z : Diagram (t + 1) (t + 1) →₀ k), flipLin w = w →
      flipLin Z = Z → compose δ w w = w → compose δ Z Z = Z → ∀ r : k, ptrace δ t Z = r • w →
      compose δ
        (compose δ (tensorLin w (Finsupp.single Diagram.cup 1))
          (tensorLin Z (Finsupp.single (Diagram.id 1) 1)))
        (flipLin (compose δ (tensorLin w (Finsupp.single Diagram.cup 1))
          (tensorLin Z (Finsupp.single (Diagram.id 1) 1)))) = r • w := by
    intro w Z hw hZ hww hZZ r hr
    rw [flipLin_cup, hw, hZ, compose_assoc,
      ← compose_assoc δ (tensorLin Z (Finsupp.single (Diagram.id 1) 1)), compose_tensorLin, hZZ,
      compose_id_left, compose_cup_tensorLin_cap, hr, LinearMap.map_smul₂, map_smul, hww, hww]
  have h : covertex k δ (t + 1) 1 t = flipLin (fusionCup k δ t) :=
    congrArg flipLin (vertex_succ_one k δ t)
  rw [h, vertex_succ_one]
  exact key _ _ (flip_jonesWenzl fun j hj => hΔ j (by omega))
    (flip_jonesWenzl fun j hj => hΔ j (by omega)) (jonesWenzl_mul_self fun j hj => hΔ j (by omega))
    (jonesWenzl_mul_self fun j hj => hΔ j (by omega)) _
    (ptrace_jonesWenzl_succ fun j hj => hΔ j (by omega))

/-- **Value: the vertex of the triple `(1, 1, 2)`** is the Jones–Wenzl element on two strands: all
strands pass from the third leg to the other two. -/
theorem vertex_one_one_two :
    vertex k δ 1 1 2 = (jonesWenzl k δ 2 : TLCat.obj k δ 2 ⟶ TLCat.obj k δ 2) := by
  have h : triad 0 1 1 (Nat.zero_add 1) (Nat.zero_add 1) (rfl : 1 + 1 = 2) = Diagram.id 2 :=
    Subtype.ext (by decide)
  have key : ∀ w : Diagram 2 2 →₀ k, compose δ w (compose δ (Finsupp.single
      (triad 0 1 1 (Nat.zero_add 1) (Nat.zero_add 1) (rfl : 1 + 1 = 2)) (1 : k))
      (tensorLin (Finsupp.single (Diagram.id 1) 1) (Finsupp.single (Diagram.id 1) 1))) = w := by
    intro w
    rw [h, tensorLin_id_id, compose_id_left, compose_id_right]
  exact (vertex_eq k δ 0 1 1 (Nat.zero_add 1) (Nat.zero_add 1) rfl).trans (key _)

/-- The reflected vertex of the triple `(1, 1, 2)` is the Jones–Wenzl element on two strands too. -/
theorem covertex_one_one_two
    (hΔ : ∀ j : ℕ, j < 2 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    covertex k δ 1 1 2 = (jonesWenzl k δ 2 : TLCat.obj k δ 2 ⟶ TLCat.obj k δ 2) :=
  (congrArg flipLin (vertex_one_one_two k δ)).trans (flip_jonesWenzl hΔ)

/-- Every vertex begins with the Jones–Wenzl element of the leg below. -/
theorem exists_vertex_eq_comp (a b c : ℕ) :
    ∃ x : Diagram c (a + b) →₀ k,
      vertex k δ a b c = compose δ (jonesWenzl k δ c : Diagram c c →₀ k) x := by
  by_cases h : GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c]
  · exact ⟨_, dif_pos h⟩
  · exact ⟨0, (dif_neg h).trans (map_zero _).symm⟩

/-- **Schur's lemma.**  For different colours `c` and `c'` the vertex with legs `a`, `b`, `c`
followed by the reflected vertex with legs `a`, `b`, `c'` is zero. -/
theorem vertex_comp_covertex_of_ne (a b : ℕ) {c c' : ℕ} (hcc : c ≠ c')
    (hΔ : ∀ j : ℕ, j < max c c' → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    vertex k δ a b c ≫ covertex k δ a b c' = 0 := by
  have key : ∀ (n : ℕ) (_ : n ≤ max c c') (m : ℕ) (_ : m < n) (x : Diagram n m →₀ k),
      compose δ (jonesWenzl k δ n : Diagram n n →₀ k) x = 0 := by
    intro n hn m hm x
    refine compose_eq_zero_of_lt' (fun h2 => ?_) hm _ (fun i hi => ?_) x
    · simpa using hΔ 1 (by omega)
    · exact gen_mul_jonesWenzl (fun j hj => hΔ j (by omega)) i hi
  have main : ∀ (f : Diagram c c →₀ k) (f' : Diagram c' c' →₀ k) (v : Diagram c (a + b) →₀ k)
      (v' : Diagram c' (a + b) →₀ k), (c' < c → ∀ x : Diagram c c' →₀ k, compose δ f x = 0) →
      (c < c' → ∀ x : Diagram c' c →₀ k, compose δ f' x = 0) → (∃ x, v = compose δ f x) →
      (∃ x, v' = compose δ f' x) → compose δ v (flipLin v') = 0 := by
    rintro f f' v v' hf hf' ⟨x, rfl⟩ ⟨x', rfl⟩
    rcases Nat.lt_or_gt_of_ne hcc with hlt | hlt
    · have h : compose δ (compose δ f' x') (flipLin (compose δ f x)) = 0 := by
        rw [compose_assoc]
        exact hf' hlt _
      have h' := congrArg flipLin h
      rwa [flipLin_compose, flipLin_flipLin, map_zero] at h'
    · rw [compose_assoc]
      exact hf hlt _
  exact main _ _ _ _ (key c (le_max_left _ _) c') (key c' (le_max_right _ _) c)
    (exists_vertex_eq_comp k δ a b c) (exists_vertex_eq_comp k δ a b c')

end Vertex

end TrivalentVertexSanity

end Recoupling

end Published3
