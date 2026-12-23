/-
Tests for `Canon.Published2.Braid.LabelledStabilisation`.
-/
import Canon.Braid.PositiveStabilisation.Sanity
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.Braid.Perm
import Canon.Published2.Braid.LabelledStabilisation

/-!
# Tests for positive stabilisations of labelled braids

* The positive Markov move is a stabilisation at the last place, and there are stabilisations at all
  places. The closed braid of `σ₀²`, the Hopf link with the labels `a` and `b`, is stabilised to
  that of `σ₀ σ₁ σ₀` with the labels `a`, `b`, `a`.
* One more strand has the label of the strand at `p`, and the exponent sum grows by one.  So a
  negative Markov move is no positive stabilisation, and the new strand can have no other label.
* The labels are constant on the components before if and only if they are afterwards, and then `p`
  can be moved along its component.
* Without labels this is a positive Markov move between conjugates.
-/

namespace Published2.Braid.LabelledStabilisation.Sanity

open _root_.Braid

variable {n : ℕ} {ι : Type*}

/-! ### Examples -/

/-- The loop is added along the path that the braid `g` describes. -/
theorem isPositiveStabilisationAt_path (x g : BraidGroup (n + 1)) (c : Fin (n + 1) → ι) :
    IsPositiveStabilisationAt (BraidGroup.toPerm _ g (Fin.last n)) x c
      (BraidGroup.inclSucc _ x * (BraidGroup.inclSucc _ g * BraidGroup.σ (n := n + 2) (Fin.last n) *
        (BraidGroup.inclSucc _ g)⁻¹))
      (Fin.snoc c (c (BraidGroup.toPerm _ g (Fin.last n)))) := by
  refine ⟨g, BraidGroup.inclSucc _ g, by simp, ⟨Fin.last n, rfl, ?_⟩, funext fun k => ?_⟩
  · simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one]
  · induction k using Fin.lastCases with
    | last => simp [BraidGroup.toPerm_inclSucc_last]
    | cast k => simp [BraidGroup.toPerm_inclSucc_castSucc]

/-- The positive Markov move is a positive stabilisation at the last place. -/
theorem isPositiveStabilisationAt_last (x : BraidGroup (n + 1)) (c : Fin (n + 1) → ι) :
    IsPositiveStabilisationAt (Fin.last n) x c
      (BraidGroup.inclSucc _ x * BraidGroup.σ (n := n + 2) (Fin.last n))
      (Fin.snoc c (c (Fin.last n))) := by
  simpa using isPositiveStabilisationAt_path x 1 c

/-- There is a positive stabilisation at every place. -/
theorem exists_isPositiveStabilisationAt (p : Fin n) (x : BraidGroup n) (c : Fin n → ι) :
    ∃ y d, IsPositiveStabilisationAt p x c y d := by
  obtain _ | n := n
  · exact p.elim0
  obtain ⟨g, hg⟩ := BraidGroup.toPerm_surjective _ (Equiv.swap (Fin.last n) p)
  have h := isPositiveStabilisationAt_path x g c
  rw [hg, Equiv.swap_apply_left] at h
  exact ⟨_, _, h⟩

/-- **The Hopf link**, as the closed braid of `σ₀²` with the labels `a` and `b`, has a stabilisation
in its first component: the closed braid of `σ₀ σ₁ σ₀` with the labels `a`, `b`, `a`. -/
theorem isPositiveStabilisationAt_hopf (a b : ι) :
    IsPositiveStabilisationAt 0 (BraidGroup.σ (n := 2) 0 * BraidGroup.σ 0) ![a, b]
      (BraidGroup.σ (n := 3) 0 * BraidGroup.σ 1 * BraidGroup.σ 0) ![a, b, a] := by
  have h := isPositiveStabilisationAt_path (BraidGroup.σ (n := 2) 0 * BraidGroup.σ 0)
    (BraidGroup.σ 0)⁻¹ ![a, b]
  have h1 : BraidGroup.toPerm 2 (BraidGroup.σ 0)⁻¹ (Fin.last 1) = 0 := by
    rw [BraidGroup.toPerm_σ_inv]
    rfl
  have h2 : BraidGroup.inclSucc 2 (BraidGroup.σ 0) = BraidGroup.σ (n := 3) 0 :=
    BraidGroup.lift_σ _ _ _ 0
  rw [h1] at h
  simp only [map_mul, map_inv, h2] at h
  convert h using 1
  · simp [mul_assoc]
  · funext k
    fin_cases k <;> rfl

/-! ### Properties -/

variable {p : Fin n} {x : BraidGroup n} {c : Fin n → ι} {y : BraidGroup (n + 1)}
  {d : Fin (n + 1) → ι}

/-- The exponent sum grows by one. -/
theorem toAdd_exponentSum (h : IsPositiveStabilisationAt p x c y d) :
    (BraidGroup.exponentSum _ y).toAdd = (BraidGroup.exponentSum _ x).toAdd + 1 := by
  obtain ⟨g, h, -, hm, -⟩ := h
  have key := PositiveStabilisationSanity.toAdd_exponentSum_sub_of_move hm
  simp only [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv] at key
  push_cast at key
  linarith

/-- A **negative** Markov move is no positive stabilisation. -/
theorem not_isPositiveStabilisationAt_inv (i : Fin n) :
    ¬ IsPositiveStabilisationAt p x c
      (BraidGroup.inclSucc n x * (BraidGroup.σ (n := n + 1) i)⁻¹) d := by
  intro h
  have := toAdd_exponentSum h
  rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_σ_inv,
    PositiveStabilisationSanity.exponentSum_inclSucc] at this
  omega

/-- One more strand has the label of the strand at the place `p`. -/
theorem card_label [DecidableEq ι] (h : IsPositiveStabilisationAt p x c y d) (a : ι) :
    (Finset.univ.filter fun k => d k = a).card =
      (Finset.univ.filter fun k => c k = a).card + if c p = a then 1 else 0 := by
  obtain ⟨g, h, -, -, hd⟩ := h
  have h1 : (Finset.univ.filter fun k => d k = a).card =
      (Finset.univ.filter fun k => (d ∘ BraidGroup.toPerm _ h) k = a).card :=
    (Finset.card_equiv (BraidGroup.toPerm _ h) (by simp)).symm
  have h2 : (Finset.univ.filter fun k => c k = a).card =
      (Finset.univ.filter fun k => (c ∘ BraidGroup.toPerm _ g) k = a).card :=
    (Finset.card_equiv (BraidGroup.toPerm _ g) (by simp)).symm
  rw [h1, h2, hd]
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- The new strand has no other label than the strand at `p`. -/
theorem not_isPositiveStabilisationAt_label {a b : ι} (hab : a ≠ b) (y : BraidGroup 3) :
    ¬ IsPositiveStabilisationAt 0 (BraidGroup.σ (n := 2) 0 * BraidGroup.σ 0) ![a, b] y
      ![b, a, b] := by
  classical
  intro h
  have := card_label h b
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_three, Fin.sum_univ_two] at this
  simp [hab] at this

/-- A positive stabilisation is a sequence of Markov moves of labelled braids. -/
theorem lMarkovEquiv (h : IsPositiveStabilisationAt p x c y d) :
    LMarkovEquiv (⟨n, x, c⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι)) ⟨n + 1, y, d⟩ := by
  obtain ⟨g, h, hp, ⟨i, hi, hm⟩, hd⟩ := h
  have hi' : BraidGroup.toPerm n g i = p :=
    (Equiv.Perm.eq_inv_iff_eq.1 (Fin.ext (Nat.add_right_cancel (hi.trans hp.symm))))
  refine (LMarkovEquiv.conj g x c).trans
    ((LMarkovEquiv.of_move (Or.inr (Or.inl ⟨i, hi, Or.inl ?_⟩))).trans
      (LMarkovEquiv.conj h y d).symm)
  rw [hd, ← eq_of_heq (Sigma.mk.inj_iff.1 hm).2, ← hi']
  rfl

/-- The labels are constant on the components of the closed braid before the stabilisation if and
only if they are afterwards. -/
theorem forall_label_iff (h : IsPositiveStabilisationAt p x c y d) :
    (∀ k, c (BraidGroup.toPerm n x k) = c k) ↔ ∀ k, d (BraidGroup.toPerm (n + 1) y k) = d k :=
  (lMarkovEquiv h).forall_toPerm_iff

/-- The place `p` can be moved along the component of the closed braid. -/
theorem isPositiveStabilisationAt_toPerm (hc : ∀ k, c (BraidGroup.toPerm n x k) = c k) :
    IsPositiveStabilisationAt (BraidGroup.toPerm n x p) x c y d ↔
      IsPositiveStabilisationAt p x c y d := by
  constructor
  · rintro ⟨g, h, hp, hm, hd⟩
    refine ⟨x⁻¹ * g, h, by simpa using hp, by simpa [mul_assoc] using hm, hd.trans ?_⟩
    rw [hc p]
    congr 1
    funext k
    have := hc ((BraidGroup.toPerm n x)⁻¹ (BraidGroup.toPerm n g k))
    simpa using this
  · rintro ⟨g, h, hp, hm, hd⟩
    refine ⟨x * g, h, by simpa using hp, by simpa [mul_assoc] using hm, hd.trans ?_⟩
    rw [hc p]
    congr 1
    funext k
    simp [hc]

/-- **Without labels** the places play no role, and a positive stabilisation is a positive Markov
move between conjugates. -/
theorem exists_isPositiveStabilisationAt_unit :
    (∃ p, IsPositiveStabilisationAt p x (fun _ => ()) y fun _ => ()) ↔
      ∃ (x' : BraidGroup n) (y' : BraidGroup (n + 1)), IsConj x x' ∧ IsConj y y' ∧
        PositiveMarkovMove ⟨n, x'⟩ ⟨n + 1, y'⟩ := by
  constructor
  · rintro ⟨p, g, h, -, hm, -⟩
    exact ⟨_, _, isConj_iff.2 ⟨g⁻¹, by simp⟩, isConj_iff.2 ⟨h⁻¹, by simp⟩, hm⟩
  · rintro ⟨x', y', hx, hy, hm⟩
    obtain ⟨g, rfl⟩ := isConj_iff.1 hx
    obtain ⟨h, rfl⟩ := isConj_iff.1 hy
    obtain ⟨i, hi, -⟩ := id hm
    exact ⟨BraidGroup.toPerm n g⁻¹ i, g⁻¹, h⁻¹, by simpa using hi, by simpa using hm, rfl⟩

end Published2.Braid.LabelledStabilisation.Sanity
