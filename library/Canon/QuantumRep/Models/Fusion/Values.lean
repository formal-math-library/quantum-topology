/-
Values and checks for the fusion-basis model of the quantum representations of closed surfaces.
-/
import Canon.QuantumRep.Models.Fusion
import Canon.Lemmas.QuantumRep.Colour
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat

/-!
# Values and checks for the fusion-basis model

The admissible colourings of the ladder are counted at small levels and genera and compared with
the Verlinde dimensions; the positions of the four cycle edges around a chord and the edges around
a hole are listed; the matrices of the Dehn twists are tested (diagonal entries, finite order and
commutation of the meridian twists, the action of a hole twist on eigenvectors of the loop
operator, the support of the twist dual to a chord); and the image is computed at level two, where
the state space is a line.
-/

namespace QuantumRep.FusionModel

open TuraevViro QuantumGroup

section Legs

/-- In genus 2 (the theta graph) the chord meets the two cycle edges at both of its ends. -/
theorem legs_genus_two :
    legA 2 0 = 0 ∧ legB 2 0 = 1 ∧ legC 2 0 = 1 ∧ legD 2 0 = 0 := by decide

/-- In genus 3 the first chord `x_0` has `c_0, c_1` at its upper end and `c_3, c_0` at its
lower end. -/
theorem legs_genus_three_zero :
    legA 3 0 = 0 ∧ legB 3 0 = 1 ∧ legC 3 0 = 3 ∧ legD 3 0 = 0 := by decide

/-- In genus 3 the second chord `x_1` has `c_1, c_2` at its upper end and `c_2, c_3` at its
lower end. -/
theorem legs_genus_three_one :
    legA 3 1 = 1 ∧ legB 3 1 = 2 ∧ legC 3 1 = 2 ∧ legD 3 1 = 3 := by decide

/-- In genus 4 the middle chord `x_1` has `c_1, c_2` above and `c_4, c_5` below. -/
theorem legs_genus_four_one :
    legA 4 1 = 1 ∧ legB 4 1 = 2 ∧ legC 4 1 = 4 ∧ legD 4 1 = 5 := by decide

/-- Every vertex of the ladder is an end of exactly one chord, and every cycle edge has two ends:
in genus 4 the six cycle edges are each the first cycle edge of one chord end and the second of
another. -/
theorem legs_cover_genus_four :
    (Finset.univ.image (legA 4) ∪ Finset.univ.image (legC 4) = Finset.univ) ∧
      (Finset.univ.image (legB 4) ∪ Finset.univ.image (legD 4) = Finset.univ) := by decide

end Legs

section Colourings

/-- Membership: a colouring is admissible iff its colours lie in `C` and the triples at the two
ends of every chord are admissible. -/
theorem mem_ladderColourings_iff (C : Finset ℕ) (r g : ℕ)
    (σ : Fin (2 * g - 2) ⊕ Fin (g - 1) → ℕ) :
    σ ∈ ladderColourings C r g ↔ (∀ e, σ e ∈ C) ∧ ∀ i : Fin (g - 1),
      Admissible r (σ (Sum.inl (legA g i))) (σ (Sum.inl (legB g i))) (σ (Sum.inr i)) ∧
        Admissible r (σ (Sum.inl (legC g i))) (σ (Sum.inl (legD g i))) (σ (Sum.inr i)) := by
  simp [ladderColourings, Fintype.mem_piFinset]

/-- Every cycle edge of the ladder is a leg of a chord: no edge is free of vertices. -/
theorem exists_leg_eq (g : ℕ) (c : Fin (2 * g - 2)) :
    ∃ i : Fin (g - 1), legA g i = c ∨ legC g i = c := by
  have hc := c.isLt
  by_cases h : c.val < g - 1
  · exact ⟨⟨c.val, h⟩, Or.inl (Fin.ext rfl)⟩
  · refine ⟨⟨2 * g - 3 - c.val, by omega⟩, Or.inr (Fin.ext ?_)⟩
    simp only [legC, legA, Fin.val_rev, Fin.val_castLE]
    omega

/-- With all the colours of the level `r` the notion is the one of the sources: the labellings of
the edges by natural numbers that are admissible at every vertex.  The bound `0, …, r - 2` on each
label is then part of admissibility, every edge having a vertex. -/
theorem mem_ladderColourings_colours_iff (r g : ℕ) (σ : Fin (2 * g - 2) ⊕ Fin (g - 1) → ℕ) :
    σ ∈ ladderColourings (colours r) r g ↔ ∀ i : Fin (g - 1),
      Admissible r (σ (Sum.inl (legA g i))) (σ (Sum.inl (legB g i))) (σ (Sum.inr i)) ∧
        Admissible r (σ (Sum.inl (legC g i))) (σ (Sum.inl (legD g i))) (σ (Sum.inr i)) := by
  rw [mem_ladderColourings_iff]
  refine ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩
  rw [mem_colours]
  rcases e with c | i
  · obtain ⟨i, hi | hi⟩ := exists_leg_eq g c
    · rw [← hi]
      exact (h i).1.1
    · rw [← hi]
      exact (h i).2.1
  · exact (h i).1.2.2.1

/-- With the even colours the notion is the one of the SO(3) theory: the admissible labellings
all of whose labels are even. -/
theorem mem_ladderColourings_evenColours_iff (r g : ℕ)
    (σ : Fin (2 * g - 2) ⊕ Fin (g - 1) → ℕ) :
    σ ∈ ladderColourings (evenColours r) r g ↔
      σ ∈ ladderColourings (colours r) r g ∧ ∀ e, Even (σ e) := by
  rw [mem_ladderColourings_iff, mem_ladderColourings_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun e => mem_colours.2 (mem_evenColours.1 (h1 e)).2, h2⟩,
      fun e => (mem_evenColours.1 (h1 e)).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun e => mem_evenColours.2 ⟨h3 e, mem_colours.1 (h1 e)⟩, h2⟩

/-- Value: at level 2 the state space of the surface of genus 2 is a line. -/
theorem card_ladderColourings_two_two : (ladderColourings (colours 2) 2 2).card = 1 := by decide

/-- Value: the SU(2) state space of genus 2 at level 3 has dimension 4. -/
theorem card_ladderColourings_three_two : (ladderColourings (colours 3) 3 2).card = 4 := by decide

/-- Value: the SU(2) state space of genus 2 at level 4 has dimension 10. -/
theorem card_ladderColourings_four_two : (ladderColourings (colours 4) 4 2).card = 10 := by decide

/-- Value: the SU(2) state space of genus 2 at level 5 has dimension 20. -/
theorem card_ladderColourings_five_two : (ladderColourings (colours 5) 5 2).card = 20 := by decide

/-- Value: the SU(2) state space of genus 2 at level 6 has dimension 35.  The five values for
genus 2 are the Verlinde numbers `(r - 1) r (r + 1) / 6`. -/
theorem card_ladderColourings_six_two : (ladderColourings (colours 6) 6 2).card = 35 := by decide

/-- Value: the SO(3) state space of genus 2 at level 5 has dimension 5. -/
theorem card_ladderColourings_even_five_two :
    (ladderColourings (evenColours 5) 5 2).card = 5 := by decide

/-- Value: the SO(3) state space of genus 2 at level 7 has dimension 14. -/
theorem card_ladderColourings_even_seven_two :
    (ladderColourings (evenColours 7) 7 2).card = 14 := by decide

/-- Value: the SU(2) state space of genus 3 at level 3 has dimension 8. -/
theorem card_ladderColourings_three_three : (ladderColourings (colours 3) 3 3).card = 8 := by
  decide

/-- Value: the SU(2) state space of genus 3 at level 4 has dimension 36. -/
theorem card_ladderColourings_four_three : (ladderColourings (colours 4) 4 3).card = 36 := by
  decide

/-- Value: the SO(3) state space of genus 3 at level 5 has dimension 15. -/
theorem card_ladderColourings_even_five_three :
    (ladderColourings (evenColours 5) 5 3).card = 15 := by decide

/-- Value: the SU(2) state space of genus 4 at level 3 has dimension 16; at level 3 the dimension
is `2 ^ g`. -/
theorem card_ladderColourings_three_four : (ladderColourings (colours 3) 3 4).card = 16 := by
  decide

/-- Example: in genus 2 at level 4 the colouring with `c_0 = c_1 = 1` and chord colour 2 is
admissible. -/
theorem mem_ladderColourings_example :
    (Sum.elim (fun _ => 1) fun _ => 2 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) ∈
      ladderColourings (colours 4) 4 2 := by decide

/-- Non-example: the colouring with all colours 1 is not admissible, the sum at a vertex being
odd. -/
theorem not_mem_ladderColourings_const_one :
    (fun _ => 1 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) ∉ ladderColourings (colours 4) 4 2 := by
  decide

/-- Non-example: at level 4 the colouring with `c_0 = c_1 = 2` and chord colour 2 is not
admissible, the sum of the colours at a vertex exceeding `2 r - 4`. -/
theorem not_mem_ladderColourings_const_two :
    (fun _ => 2 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) ∉ ladderColourings (colours 4) 4 2 := by
  decide

/-- The colourings with even colours are among all colourings. -/
theorem ladderColourings_even_subset (r g : ℕ) :
    ladderColourings (evenColours r) r g ⊆ ladderColourings (colours r) r g := by
  intro σ hσ
  rw [mem_ladderColourings_iff] at hσ ⊢
  exact ⟨fun e => (Finset.mem_filter.1 (hσ.1 e)).1, hσ.2⟩

end Colourings

section Holes

/-- In genus 3 the middle hole is bounded by the cycle edges `c_1`, `c_3` and both chords. -/
theorem onHole_genus_three_one :
    Finset.univ.filter (OnHole 3 1) = {Sum.inl 1, Sum.inl 3, Sum.inr 0, Sum.inr 1} := by decide

/-- In genus 3 the first hole is bounded by the cycle edge `c_0` and the chord `x_0`. -/
theorem onHole_genus_three_zero :
    Finset.univ.filter (OnHole 3 0) = {Sum.inl 0, Sum.inr 0} := by decide

/-- In genus 3 the last hole is bounded by the cycle edge `c_2` and the chord `x_1`. -/
theorem onHole_genus_three_two :
    Finset.univ.filter (OnHole 3 2) = {Sum.inl 2, Sum.inr 1} := by decide

/-- Every edge of the ladder of genus 4 lies on one or two holes, and the edges on two holes are
the chords and the cycle edges other than `c_0` and `c_3`; in all the four holes have
`2 + 4 + 4 + 2` sides. -/
theorem onHole_count_genus_four :
    ∑ j ∈ Finset.range 4, (Finset.univ.filter (OnHole 4 j)).card = 12 := by decide

end Holes

section Twists

variable {K : Type*} [Field K]

/-- The meridian twist is diagonal: its entry at a colouring is the twist of the colour of the
edge. -/
theorem edgeTwist_apply_self (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (e : Fin (2 * g - 2) ⊕ Fin (g - 1))
    (σ : ladderColourings C r g) :
    edgeTwist C r g A e σ σ = twistValue (A : K) (σ.1 e) := by
  simp [edgeTwist]

/-- The meridian twist has no entries off the diagonal. -/
theorem edgeTwist_apply_ne (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (e : Fin (2 * g - 2) ⊕ Fin (g - 1))
    (σ τ : ladderColourings C r g) (h : σ ≠ τ) : edgeTwist C r g A e σ τ = 0 := by
  simp [edgeTwist, Matrix.diagonal_apply_ne _ h]

/-- Meridian twists commute, as twists about disjoint curves do. -/
theorem edgeTwist_commute (C : Finset ℕ) (r g : ℕ) (A : Kˣ)
    (e e' : Fin (2 * g - 2) ⊕ Fin (g - 1)) :
    edgeTwist C r g A e * edgeTwist C r g A e' = edgeTwist C r g A e' * edgeTwist C r g A e := by
  simp [edgeTwist, Matrix.diagonal_mul_diagonal, mul_comm]

/-- At a root of unity the meridian twists have finite order: `T ^ (2 N) = 1` when `A ^ N = 1`. -/
theorem edgeTwist_pow_eq_one (C : Finset ℕ) (r g : ℕ) (A : Kˣ) {N : ℕ} (hA : (A : K) ^ N = 1)
    (e : Fin (2 * g - 2) ⊕ Fin (g - 1)) : edgeTwist C r g A e ^ (2 * N) = 1 := by
  rw [edgeTwist, Matrix.diagonal_pow, ← Matrix.diagonal_one]
  congr 1
  funext σ
  exact twistValue_pow_eq_one hA _

/-- The meridian twist at the inverse parameter is the inverse of the meridian twist: the
left-handed twist undoes the right-handed one. -/
theorem edgeTwist_inv_mul (C : Finset ℕ) (r g : ℕ) (A : Kˣ)
    (e : Fin (2 * g - 2) ⊕ Fin (g - 1)) : edgeTwist C r g A⁻¹ e * edgeTwist C r g A e = 1 := by
  rw [edgeTwist, edgeTwist, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext σ
  rw [Units.val_inv_eq_inv_val, twistValue_inv, inv_mul_cancel₀ (twistValue_ne_zero A.ne_zero _)]

/-- The recoupling coefficients are the same at `A` and at `A⁻¹`: they are invariant under
mirror images. -/
theorem recoupling_inv (A : Kˣ) (a b i c d j : ℕ) :
    recoupling A⁻¹ a b i c d j = recoupling A a b i c d j := by
  simp only [recoupling, tet, theta, loopDim, inv_pow, qFactorial_inv, qInt_inv]

/-- The twist dual to a chord at the inverse parameter: the same recoupling coefficients, with
the inverse twists in the middle. -/
theorem dualTwist_inv_apply (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (i : Fin (g - 1))
    (τ σ : ladderColourings C r g) (h : ∀ e, e ≠ Sum.inr i → τ.1 e = σ.1 e) :
    dualTwist C r g A⁻¹ i τ σ =
      ∑ x ∈ C.filter fun x =>
          Admissible r (σ.1 (Sum.inl (legA g i))) (σ.1 (Sum.inl (legD g i))) x ∧
            Admissible r (σ.1 (Sum.inl (legB g i))) (σ.1 (Sum.inl (legC g i))) x,
        recoupling A (σ.1 (Sum.inl (legA g i))) (σ.1 (Sum.inl (legB g i))) x
            (σ.1 (Sum.inl (legC g i))) (σ.1 (Sum.inl (legD g i))) (σ.1 (Sum.inr i)) *
          (twistValue (A : K) x)⁻¹ *
          recoupling A (σ.1 (Sum.inl (legD g i))) (σ.1 (Sum.inl (legA g i))) (τ.1 (Sum.inr i))
            (σ.1 (Sum.inl (legB g i))) (σ.1 (Sum.inl (legC g i))) x := by
  rw [dualTwist, Matrix.of_apply, if_pos h]
  simp only [recoupling_inv, Units.val_inv_eq_inv_val, twistValue_inv]

/-- A polynomial in a matrix acts on an eigenvector by its value at the eigenvalue. -/
theorem aeval_mulVec_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (p : Polynomial K) (a : K) (v : n → K) (hv : M.mulVec v = a • v) :
    (Polynomial.aeval M p).mulVec v = p.eval a • v := by
  have hpow : ∀ m : ℕ, (M ^ m).mulVec v = a ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial m c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, hpow, smul_smul]

/-- The twist about a hole multiplies every eigenvector of the loop operator around the hole, of
eigenvalue `S_k (λ_c)` for a colour `c`, by the twist of `c`; the eigenvalues of distinct colours
are assumed distinct. -/
theorem holeTwist_mulVec_of_eigenvector (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (k : ℕ)
    (hν : Set.InjOn (fun c => (Polynomial.Chebyshev.S K k).eval (peripheralValue (A : K) c)) C)
    (j c : ℕ) (hc : c ∈ C) (v : ladderColourings C r g → K)
    (hv : (holeOperator C r g A k j).mulVec v =
      (Polynomial.Chebyshev.S K k).eval (peripheralValue (A : K) c) • v) :
    (holeTwist C r g A k j).mulVec v = twistValue (A : K) c • v := by
  rw [holeTwist, aeval_mulVec_of_eigenvector _ _ _ _ hv, Lagrange.eval_interpolate_at_node _ hν hc]

/-- The operator of a loop around a hole is the same at `A` and at `A⁻¹`. -/
theorem holeOperator_inv (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (k j : ℕ) :
    holeOperator C r g A⁻¹ k j = holeOperator C r g A k j := by
  simp only [holeOperator, cornerFactor, loopDim, tet, theta, inv_pow, qFactorial_inv, qInt_inv]

/-- The twist about a hole at the inverse parameter multiplies every eigenvector of the loop
operator around the hole by the inverse of the twist of its colour. -/
theorem holeTwist_inv_mulVec_of_eigenvector (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (k : ℕ)
    (hν : Set.InjOn (fun c => (Polynomial.Chebyshev.S K k).eval (peripheralValue (A : K) c)) C)
    (j c : ℕ) (hc : c ∈ C) (v : ladderColourings C r g → K)
    (hv : (holeOperator C r g A k j).mulVec v =
      (Polynomial.Chebyshev.S K k).eval (peripheralValue (A : K) c) • v) :
    (holeTwist C r g A⁻¹ k j).mulVec v = (twistValue (A : K) c)⁻¹ • v := by
  have h := holeTwist_mulVec_of_eigenvector C r g A⁻¹ k
    (by simpa only [Units.val_inv_eq_inv_val, peripheralValue_inv] using hν) j c hc v
    (by simpa only [holeOperator_inv, Units.val_inv_eq_inv_val, peripheralValue_inv] using hv)
  rwa [Units.val_inv_eq_inv_val, twistValue_inv] at h

/-- On every eigenvector of the loop operator around a hole, the left-handed twist about the hole
undoes the right-handed one. -/
theorem holeTwist_inv_mul_mulVec_of_eigenvector (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (k : ℕ)
    (hν : Set.InjOn (fun c => (Polynomial.Chebyshev.S K k).eval (peripheralValue (A : K) c)) C)
    (j c : ℕ) (hc : c ∈ C) (v : ladderColourings C r g → K)
    (hv : (holeOperator C r g A k j).mulVec v =
      (Polynomial.Chebyshev.S K k).eval (peripheralValue (A : K) c) • v) :
    (holeTwist C r g A⁻¹ k j * holeTwist C r g A k j).mulVec v = v := by
  rw [← Matrix.mulVec_mulVec, holeTwist_mulVec_of_eigenvector C r g A k hν j c hc v hv,
    Matrix.mulVec_smul, holeTwist_inv_mulVec_of_eigenvector C r g A k hν j c hc v hv, smul_smul,
    mul_inv_cancel₀ (twistValue_ne_zero A.ne_zero c), one_smul]

/-- The twist dual to a chord changes only the colour of that chord. -/
theorem dualTwist_apply_eq_zero (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (i : Fin (g - 1))
    (σ τ : ladderColourings C r g) (e : Fin (2 * g - 2) ⊕ Fin (g - 1)) (he : e ≠ Sum.inr i)
    (h : τ.1 e ≠ σ.1 e) : dualTwist C r g A i τ σ = 0 := by
  rw [dualTwist, Matrix.of_apply, if_neg]
  exact fun h' => h (h' e he)

/-- The twist dual to a chord commutes with the meridian twists of all other edges, which are
twists about curves disjoint from it. -/
theorem dualTwist_commute_edgeTwist (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (i : Fin (g - 1))
    (e : Fin (2 * g - 2) ⊕ Fin (g - 1)) (he : e ≠ Sum.inr i) :
    dualTwist C r g A i * edgeTwist C r g A e = edgeTwist C r g A e * dualTwist C r g A i := by
  ext τ σ
  rw [edgeTwist, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : τ.1 e = σ.1 e
  · rw [h, mul_comm]
  · rw [dualTwist_apply_eq_zero C r g A i σ τ e he h, zero_mul, mul_zero]

end Twists

section Values

/-- The quantum integers at the rational parameter `A = 2`, where `A ^ 2 = 4`. -/
theorem qInt_four (n : ℕ) :
    qInt ((Units.mk0 (2 : ℚ) two_ne_zero) ^ 2) (n : ℤ) = (4 ^ n - (4 : ℚ)⁻¹ ^ n) * (4 / 15) := by
  rw [qInt_eq_div _ (by norm_num)]
  simp
  norm_num
  ring

/-- The first quantum integers at `A = 2`. -/
theorem qInt_four_values :
    qInt ((Units.mk0 (2 : ℚ) two_ne_zero) ^ 2) 1 = 1 ∧
      qInt ((Units.mk0 (2 : ℚ) two_ne_zero) ^ 2) 2 = 17 / 4 ∧
      qInt ((Units.mk0 (2 : ℚ) two_ne_zero) ^ 2) 3 = 273 / 16 ∧
      qInt ((Units.mk0 (2 : ℚ) two_ne_zero) ^ 2) 4 = 4369 / 64 ∧
      qInt ((Units.mk0 (2 : ℚ) two_ne_zero) ^ 2) 5 = 69905 / 256 := by
  have h2 := qInt_four 2
  have h3 := qInt_four 3
  have h4 := qInt_four 4
  have h5 := qInt_four 5
  norm_num at h2 h3 h4 h5
  exact ⟨qInt_one _, h2, h3, h4, h5⟩

/-- Value: the loop of colour 1 is `-(A ^ 2 + A ^ (-2))`, which is `-(17 / 4)` at `A = 2`. -/
theorem loopDim_two_one : loopDim (Units.mk0 (2 : ℚ) two_ne_zero) 1 = -(17 / 4) := by
  norm_num [loopDim, qInt_four_values]

/-- Value: the loop of colour 2 is `A ^ 4 + 1 + A ^ (-4)`, which is `273 / 16` at `A = 2`. -/
theorem loopDim_two_two : loopDim (Units.mk0 (2 : ℚ) two_ne_zero) 2 = 273 / 16 := by
  norm_num [loopDim, qInt_four_values]

/-- Value: the loop of colour 0 is 1 at every parameter. -/
theorem loopDim_zero {K : Type*} [Field K] (A : Kˣ) : loopDim A 0 = 1 := by
  simp [loopDim, qInt_one]

/-- Value: the loop of colour 1 is `-(A ^ 2 + A ^ (-2))` at every parameter. -/
theorem loopDim_one {K : Type*} [Field K] (A : Kˣ) :
    loopDim A 1 = -((A : K) ^ 2 + ((A : K) ^ 2)⁻¹) := by
  have h := qInt_two (A ^ 2)
  norm_num [loopDim] at h ⊢
  rw [h]
  ring

/-- Value: the recoupling coefficient `{1 1 0; 1 1 0}` is `1 / Δ_1`, which is `-(4 / 17)` at
`A = 2`. -/
theorem recoupling_two_zero_zero :
    recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 1 1 0 = -(4 / 17) := by
  norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values]

/-- Value: the recoupling coefficient `{1 1 2; 1 1 0}` is 1: the two strands of colour 1 joined
by the colour 0 contain the colour 2 once. -/
theorem recoupling_two_two_zero :
    recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 2 1 1 0 = 1 := by
  norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values]

/-- Value: the recoupling coefficient `{1 1 0; 1 1 2}` is `Δ_2 / Δ_1 ^ 2`, which is `273 / 289`
at `A = 2`. -/
theorem recoupling_two_zero_two :
    recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 1 1 2 = 273 / 289 := by
  norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values]

/-- Value: the recoupling coefficient `{1 1 2; 1 1 2}` is `-1 / Δ_1`, which is `4 / 17` at
`A = 2`. -/
theorem recoupling_two_two_two :
    recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 2 1 1 2 = 4 / 17 := by
  norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values]

/-- The recoupling matrix of four strands of colour 1 is an involution at `A = 2`: changing the
tree twice gives the tree back. -/
theorem recoupling_two_involution :
    recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 1 1 0 *
          recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 1 1 0 +
        recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 2 1 1 0 *
          recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 1 1 2 = 1 ∧
      recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 1 1 2 *
          recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 1 1 0 +
        recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 2 1 1 2 *
          recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 1 1 2 = 0 := by
  rw [recoupling_two_zero_zero, recoupling_two_two_zero, recoupling_two_zero_two,
    recoupling_two_two_two]
  norm_num

/-- Value: a recoupling coefficient with legs of colours 1 and 2, `{1 2 2; 2 1 3} = 68 / 273` at
`A = 2`. -/
theorem recoupling_two_mixed :
    recoupling (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 2 2 1 3 = 68 / 273 := by
  norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values]

/-- Example: in genus 2 at level 4 the colourings `(c_0, c_1, x_0) = (1, 1, 0)` and `(1, 1, 2)`
are admissible. -/
theorem mem_ladderColourings_one_one (j : ℕ) (hj : j = 0 ∨ j = 2) :
    (Sum.elim (fun _ => 1) fun _ => j : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) ∈
      ladderColourings (colours 4) 4 2 := by
  rcases hj with rfl | rfl <;> decide

/-- Example: in genus 2 at level 4 the colourings `(c_0, c_1, x_0) = (1, 2, 1)` and `(2, 1, 1)`
are admissible. -/
theorem mem_ladderColourings_mixed :
    (Sum.elim ![1, 2] fun _ => 1 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) ∈
        ladderColourings (colours 4) 4 2 ∧
      (Sum.elim ![2, 1] fun _ => 1 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) ∈
        ladderColourings (colours 4) 4 2 := by
  decide

/-- Example: in genus 2 at level 5 the colourings `(c_0, c_1, x_0) = (1, 2, 1)` and `(1, 2, 3)`
are admissible. -/
theorem mem_ladderColourings_one_two (j : ℕ) (hj : j = 1 ∨ j = 3) :
    (Sum.elim ![1, 2] fun _ => j : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) ∈
      ladderColourings (colours 5) 5 2 := by
  rcases hj with rfl | rfl <;> decide

/-- Value: at `A = 2` the meridian twist of the chord multiplies the colouring `(1, 1, 2)` by the
twist `A ^ 8 = 256` of the colour 2. -/
theorem edgeTwist_two_entry :
    edgeTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) (Sum.inr 0)
      ⟨Sum.elim (fun _ => 1) fun _ => 2, by decide⟩
      ⟨Sum.elim (fun _ => 1) fun _ => 2, by decide⟩ = 256 := by
  norm_num [edgeTwist, twistValue]

/-- Value: in genus 2 at level 4 and at `A = 2`, the twist dual to the chord has the entry 60
from the colouring `(1, 1, 0)` to the colouring `(1, 1, 2)`. -/
theorem dualTwist_two_entry :
    dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 0
      ⟨Sum.elim (fun _ => 1) fun _ => 2, by decide⟩
      ⟨Sum.elim (fun _ => 1) fun _ => 0, by decide⟩ = 60 := by
  have hc : ∀ e : Fin (2 * 2 - 2) ⊕ Fin (2 - 1), e ≠ Sum.inr 0 →
      (Sum.elim (fun _ => 1) fun _ => 2 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e =
        (Sum.elim (fun _ => 1) fun _ => 0 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e := by decide
  rw [dualTwist, Matrix.of_apply, if_pos hc, Finset.sum_filter]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h0 : Admissible 4 1 1 0 := by decide
  have h1 : ¬ Admissible 4 1 1 1 := by decide
  have h2 : Admissible 4 1 1 2 := by decide
  simp only [colours, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, and_self, if_true,
    if_false]
  norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values, twistValue]

/-- In genus 2 at level 4, a colouring with both cycle edges coloured 1 has the chord coloured 0
or 2. -/
theorem chord_of_mem_ladderColourings_one_one :
    ∀ σ ∈ ladderColourings (colours 4) 4 2, σ (Sum.inl 0) = 1 → σ (Sum.inl 1) = 1 →
      σ (Sum.inr 0) = 0 ∨ σ (Sum.inr 0) = 2 := by
  decide

/-- In genus 2 at level 4, the twist dual to the chord sends the colouring `(1, 1, 0)` into the
span of `(1, 1, 0)` and `(1, 1, 2)`: a product with this twist has only two terms there. -/
theorem mul_dualTwist_two_apply
    (M : Matrix (ladderColourings (colours 4) 4 2) (ladderColourings (colours 4) 4 2) ℚ)
    (τ : ladderColourings (colours 4) 4 2) :
    (M * dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 0) τ
        ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩ =
      M τ ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩ *
          dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 0
            ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩
            ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩ +
        M τ ⟨_, mem_ladderColourings_one_one 2 (Or.inr rfl)⟩ *
          dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 0
            ⟨_, mem_ladderColourings_one_one 2 (Or.inr rfl)⟩
            ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩ := by
  have hext : ∀ (ρ : ladderColourings (colours 4) 4 2) (j : ℕ)
      (hj : (Sum.elim (fun _ => 1) fun _ => j : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) ∈
        ladderColourings (colours 4) 4 2), ρ.1 (Sum.inl 0) = 1 → ρ.1 (Sum.inl 1) = 1 →
      ρ.1 (Sum.inr 0) = j → ρ = ⟨_, hj⟩ := by
    intro ρ j hj h0 h1 hx
    refine Subtype.ext (funext fun e => ?_)
    rcases e with c | i
    · exact (Fin.forall_fin_two (p := fun c => ρ.1 (Sum.inl c) = 1)).2 ⟨h0, h1⟩ c
    · exact (Fin.forall_fin_one (p := fun i => ρ.1 (Sum.inr i) = j)).2 hx i
  have hne : (⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩ :
      ladderColourings (colours 4) 4 2) ≠ ⟨_, mem_ladderColourings_one_one 2 (Or.inr rfl)⟩ := by
    intro h
    have h' := congrFun (congrArg Subtype.val h) (Sum.inr 0)
    simp at h'
  rw [Matrix.mul_apply]
  refine Fintype.sum_eq_add _ _ hne fun ρ hρ => ?_
  by_cases h0 : ρ.1 (Sum.inl 0) = 1
  · by_cases h1 : ρ.1 (Sum.inl 1) = 1
    · rcases chord_of_mem_ladderColourings_one_one ρ.1 ρ.2 h0 h1 with h | h
      · exact absurd (hext ρ 0 _ h0 h1 h) hρ.1
      · exact absurd (hext ρ 2 _ h0 h1 h) hρ.2
    · rw [dualTwist_apply_eq_zero _ _ _ _ _ _ ρ (Sum.inl 1) (by simp) h1, mul_zero]
  · rw [dualTwist_apply_eq_zero _ _ _ _ _ _ ρ (Sum.inl 0) (by simp) h0, mul_zero]

/-- Value: in genus 2 at level 4 and at `A = 2`, the twist dual to the chord has the diagonal
entry `4112 / 17` at the colouring `(1, 1, 0)`. -/
theorem dualTwist_two_entry_diag :
    dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 0
      ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩
      ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩ = 4112 / 17 := by
  have h0 : Admissible 4 1 1 0 := by decide
  have h1 : ¬ Admissible 4 1 1 1 := by decide
  have h2 : Admissible 4 1 1 2 := by decide
  rw [dualTwist, Matrix.of_apply, if_pos fun _ _ => rfl, Finset.sum_filter]
  simp only [Sum.elim_inl, Sum.elim_inr]
  simp only [colours, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, and_self, if_true,
    if_false]
  norm_num [recoupling_two_zero_zero, recoupling_two_two_zero, recoupling_two_zero_two, twistValue]

/-- Value: in genus 2 at level 4 and at `A = 2`, the left-handed twist dual to the chord undoes
the right-handed one on the colouring `(1, 1, 0)`: the diagonal entry of the product is 1 and the
entry towards `(1, 1, 2)` is 0. -/
theorem dualTwist_two_inv_mul :
    (dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ 0 *
          dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 0)
        ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩
        ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩ = 1 ∧
      (dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ 0 *
          dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 0)
        ⟨_, mem_ladderColourings_one_one 2 (Or.inr rfl)⟩
        ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩ = 0 := by
  have hc : ∀ j j' : ℕ, ∀ e : Fin (2 * 2 - 2) ⊕ Fin (2 - 1), e ≠ Sum.inr 0 →
      (Sum.elim (fun _ => 1) fun _ => j : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e =
        (Sum.elim (fun _ => 1) fun _ => j' : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e := by
    intro j j' e he
    rcases e with c | i
    · rfl
    · exact absurd (congrArg Sum.inr ((Fin.forall_fin_one (p := fun i => i = 0)).2 rfl i)) he
  have h0 : Admissible 4 1 1 0 := by decide
  have h1 : ¬ Admissible 4 1 1 1 := by decide
  have h2 : Admissible 4 1 1 2 := by decide
  have v00 : dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ 0
      ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩
      ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩ = 257 / 4352 := by
    rw [dualTwist_inv_apply _ _ _ _ _ _ _ (hc 0 0), Finset.sum_filter]
    simp only [Sum.elim_inl, Sum.elim_inr]
    simp only [colours, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, and_self,
      if_true, if_false]
    norm_num [recoupling_two_zero_zero, recoupling_two_two_zero, recoupling_two_zero_two,
      recoupling_two_two_two, twistValue]
  have v02 : dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ 0
      ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩
      ⟨_, mem_ladderColourings_one_one 2 (Or.inr rfl)⟩ = -(4095 / 18496) := by
    rw [dualTwist_inv_apply _ _ _ _ _ _ _ (hc 0 2), Finset.sum_filter]
    simp only [Sum.elim_inl, Sum.elim_inr]
    simp only [colours, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, and_self,
      if_true, if_false]
    norm_num [recoupling_two_zero_zero, recoupling_two_two_zero, recoupling_two_zero_two,
      recoupling_two_two_two, twistValue]
  have v20 : dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ 0
      ⟨_, mem_ladderColourings_one_one 2 (Or.inr rfl)⟩
      ⟨_, mem_ladderColourings_one_one 0 (Or.inl rfl)⟩ = -(15 / 64) := by
    rw [dualTwist_inv_apply _ _ _ _ _ _ _ (hc 2 0), Finset.sum_filter]
    simp only [Sum.elim_inl, Sum.elim_inr]
    simp only [colours, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, and_self,
      if_true, if_false]
    norm_num [recoupling_two_zero_zero, recoupling_two_two_zero, recoupling_two_zero_two,
      recoupling_two_two_two, twistValue]
  have v22 : dualTwist (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ 0
      ⟨_, mem_ladderColourings_one_one 2 (Or.inr rfl)⟩
      ⟨_, mem_ladderColourings_one_one 2 (Or.inr rfl)⟩ = 257 / 272 := by
    rw [dualTwist_inv_apply _ _ _ _ _ _ _ (hc 2 2), Finset.sum_filter]
    simp only [Sum.elim_inl, Sum.elim_inr]
    simp only [colours, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, and_self,
      if_true, if_false]
    norm_num [recoupling_two_zero_zero, recoupling_two_two_zero, recoupling_two_zero_two,
      recoupling_two_two_two, twistValue]
  rw [mul_dualTwist_two_apply, mul_dualTwist_two_apply, v00, v02, v20, v22,
    dualTwist_two_entry_diag, dualTwist_two_entry]
  norm_num

/-- Value: in genus 2 at level 5 and at `A = 2`, with the cycle edges coloured 1 and 2, the twist
dual to the chord has the entry `21936 / 91` from the colouring `(1, 2, 1)` to itself. -/
theorem dualTwist_two_entry_mixed :
    dualTwist (colours 5) 5 2 (Units.mk0 (2 : ℚ) two_ne_zero) 0
      ⟨Sum.elim ![1, 2] fun _ => 1, by decide⟩
      ⟨Sum.elim ![1, 2] fun _ => 1, by decide⟩ = 21936 / 91 := by
  have hl : legA 2 0 = 0 ∧ legB 2 0 = 1 ∧ legC 2 0 = 1 ∧ legD 2 0 = 0 := by decide
  rw [dualTwist, Matrix.of_apply, if_pos fun _ _ => rfl, Finset.sum_filter]
  simp only [Sum.elim_inl, Sum.elim_inr, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h0 : Admissible 5 1 1 0 ∧ Admissible 5 2 2 0 := by decide
  have h1 : ¬ Admissible 5 1 1 1 := by decide
  have h2 : Admissible 5 1 1 2 ∧ Admissible 5 2 2 2 := by decide
  have h3 : ¬ Admissible 5 1 1 3 := by decide
  simp only [colours, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, and_self,
    false_and, if_true, if_false]
  norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values, twistValue]

/-- Value: in genus 2 at level 5 and at `A = 2`, with the cycle edges coloured 1 and 2, the twist
dual to the chord has the entry 60 from the colouring `(1, 2, 1)` to the colouring `(1, 2, 3)`. -/
theorem dualTwist_two_entry_mixed_off :
    dualTwist (colours 5) 5 2 (Units.mk0 (2 : ℚ) two_ne_zero) 0
      ⟨Sum.elim ![1, 2] fun _ => 3, by decide⟩ ⟨Sum.elim ![1, 2] fun _ => 1, by decide⟩ = 60 := by
  have hl : legA 2 0 = 0 ∧ legB 2 0 = 1 ∧ legC 2 0 = 1 ∧ legD 2 0 = 0 := by decide
  have hc : ∀ e : Fin (2 * 2 - 2) ⊕ Fin (2 - 1), e ≠ Sum.inr 0 →
      (Sum.elim ![1, 2] fun _ => 3 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e =
        (Sum.elim ![1, 2] fun _ => 1 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e := by decide
  rw [dualTwist, Matrix.of_apply, if_pos hc, Finset.sum_filter]
  simp only [Sum.elim_inl, Sum.elim_inr, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h0 : Admissible 5 1 1 0 ∧ Admissible 5 2 2 0 := by decide
  have h1 : ¬ Admissible 5 1 1 1 := by decide
  have h2 : Admissible 5 1 1 2 ∧ Admissible 5 2 2 2 := by decide
  have h3 : ¬ Admissible 5 1 1 3 := by decide
  simp only [colours, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, and_self,
    false_and, if_true, if_false]
  norm_num [recoupling, tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values, twistValue]

/-- Value: in genus 2 at level 4 and at `A = 2`, the operator of the loop of colour 1 around the
second hole has the entry `273 / 289` from the colouring `(1, 2, 1)` to the colouring
`(1, 1, 0)`. -/
theorem holeOperator_two_entry :
    holeOperator (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 1 1
      ⟨Sum.elim (fun _ => 1) fun _ => 0, by decide⟩ ⟨Sum.elim ![1, 2] fun _ => 1, by decide⟩ =
        273 / 289 := by
  have hset : Finset.univ.filter (OnHole 2 1) = {Sum.inl 1, Sum.inr 0} := by decide
  have hc : ∀ e : Fin (2 * 2 - 2) ⊕ Fin (2 - 1),
      (¬ OnHole 2 1 e → (Sum.elim (fun _ => 1) fun _ => 0 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e =
        (Sum.elim ![1, 2] fun _ => 1 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e) ∧
      (OnHole 2 1 e → Admissible 4
        ((Sum.elim ![1, 2] fun _ => 1 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e) 1
        ((Sum.elim (fun _ => 1) fun _ => 0 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e)) := by decide
  have hl : legA 2 0 = 0 ∧ legB 2 0 = 1 ∧ legC 2 0 = 1 ∧ legD 2 0 = 0 := by decide
  rw [holeOperator, Matrix.of_apply, if_pos hc, hset]
  simp [cornerFactor, hl]
  norm_num [tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values]

/-- Value: in genus 2 at level 4 and at `A = 2`, the operator of the loop of colour 1 around the
first hole has the entry `-(64 / 4641)` from the colouring `(2, 1, 1)` to the colouring
`(1, 1, 2)`. -/
theorem holeOperator_two_entry_first :
    holeOperator (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
      ⟨Sum.elim (fun _ => 1) fun _ => 2, by decide⟩ ⟨Sum.elim ![2, 1] fun _ => 1, by decide⟩ =
        -(64 / 4641) := by
  have hset : Finset.univ.filter (OnHole 2 0) = {Sum.inl 0, Sum.inr 0} := by decide
  have hc : ∀ e : Fin (2 * 2 - 2) ⊕ Fin (2 - 1),
      (¬ OnHole 2 0 e → (Sum.elim (fun _ => 1) fun _ => 2 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e =
        (Sum.elim ![2, 1] fun _ => 1 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e) ∧
      (OnHole 2 0 e → Admissible 4
        ((Sum.elim ![2, 1] fun _ => 1 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e) 1
        ((Sum.elim (fun _ => 1) fun _ => 2 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e)) := by decide
  have hl : legA 2 0 = 0 ∧ legB 2 0 = 1 ∧ legC 2 0 = 1 ∧ legD 2 0 = 0 := by decide
  rw [holeOperator, Matrix.of_apply, if_pos hc, hset]
  simp [cornerFactor, hl]
  norm_num [tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values]

/-- Value: the loop of colour 1 around the first hole, applied to the colouring with all colours
zero, gives the colouring `(1, 0, 1)` with coefficient 1: the loop itself. -/
theorem holeOperator_two_entry_unit :
    holeOperator (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
      ⟨Sum.elim ![1, 0] fun _ => 1, by decide⟩ ⟨Sum.elim (fun _ => 0) fun _ => 0, by decide⟩ =
        1 := by
  have hset : Finset.univ.filter (OnHole 2 0) = {Sum.inl 0, Sum.inr 0} := by decide
  have hc : ∀ e : Fin (2 * 2 - 2) ⊕ Fin (2 - 1),
      (¬ OnHole 2 0 e → (Sum.elim ![1, 0] fun _ => 1 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e =
        (Sum.elim (fun _ => 0) fun _ => 0 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e) ∧
      (OnHole 2 0 e → Admissible 4
        ((Sum.elim (fun _ => 0) fun _ => 0 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e) 1
        ((Sum.elim ![1, 0] fun _ => 1 : Fin (2 * 2 - 2) ⊕ Fin (2 - 1) → ℕ) e)) := by decide
  have hl : legA 2 0 = 0 ∧ legB 2 0 = 1 ∧ legC 2 0 = 1 ∧ legD 2 0 = 0 := by decide
  rw [holeOperator, Matrix.of_apply, if_pos hc, hset]
  simp [cornerFactor, hl]
  norm_num [tet, theta, loopDim, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ,
    qInt_four_values]

/-- The operator of a loop around a hole does not change the colours of the edges off the hole:
its entry between the colourings `(1, 1, 0)` and `(1, 1, 2)`, which differ on the chord but not
on `c_0`, vanishes for the first hole. -/
theorem holeOperator_two_entry_zero :
    holeOperator (colours 4) 4 2 (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
      ⟨Sum.elim (fun _ => 1) fun _ => 2, by decide⟩
      ⟨Sum.elim (fun _ => 1) fun _ => 0, by decide⟩ = 0 := by
  rw [holeOperator, Matrix.of_apply, if_neg]
  decide

end Values

section Image

variable {K : Type*} [Field K]

/-- The class of the matrix of each generating twist lies in the image. -/
theorem mk_twistMatrix_mem_twistImage (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (k : ℕ)
    (c : (Fin (2 * g - 2) ⊕ Fin (g - 1)) ⊕ Fin g ⊕ Fin (g - 1)) :
    Quotient.mk'' (twistMatrix C r g A k c) ∈ twistImage C r g A k :=
  ⟨_, Submonoid.subset_closure (Or.inl ⟨c, rfl⟩), rfl⟩

/-- The class of the identity lies in the image. -/
theorem mk_one_mem_twistImage (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (k : ℕ) :
    Quotient.mk'' 1 ∈ twistImage C r g A k :=
  ⟨1, Submonoid.one_mem _, rfl⟩

/-- The class of every left-handed twist, the twist matrix at the inverse parameter, lies in the
image. -/
theorem mk_twistMatrix_inv_mem_twistImage (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (k : ℕ)
    (c : (Fin (2 * g - 2) ⊕ Fin (g - 1)) ⊕ Fin g ⊕ Fin (g - 1)) :
    Quotient.mk'' (twistMatrix C r g A⁻¹ k c) ∈ twistImage C r g A k :=
  ⟨_, Submonoid.subset_closure (Or.inr ⟨c, rfl⟩), rfl⟩

/-- The image is closed under products: the class of the product of a right-handed and a
left-handed twist lies in the image. -/
theorem mk_mul_mem_twistImage (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (k : ℕ)
    (c c' : (Fin (2 * g - 2) ⊕ Fin (g - 1)) ⊕ Fin g ⊕ Fin (g - 1)) :
    Quotient.mk'' (twistMatrix C r g A k c * twistMatrix C r g A⁻¹ k c') ∈
      twistImage C r g A k :=
  ⟨_, Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl ⟨c, rfl⟩))
    (Submonoid.subset_closure (Or.inr ⟨c', rfl⟩)), rfl⟩

/-- The image at the inverse parameter is the same set of generators read in the other order:
the roles of the two handednesses are exchanged. -/
theorem mk_twistMatrix_mem_twistImage_inv (C : Finset ℕ) (r g : ℕ) (A : Kˣ) (k : ℕ)
    (c : (Fin (2 * g - 2) ⊕ Fin (g - 1)) ⊕ Fin g ⊕ Fin (g - 1)) :
    Quotient.mk'' (twistMatrix C r g A k c) ∈ twistImage C r g A⁻¹ k :=
  ⟨_, Submonoid.subset_closure (Or.inr ⟨c, by rw [inv_inv]⟩), rfl⟩

/-- Value: the recoupling coefficient with all colours zero is one. -/
theorem recoupling_zero (A : Kˣ) : recoupling A 0 0 0 0 0 0 = 1 := by
  simp [recoupling, tet, theta, loopDim, qFactorial, qInt_one, Fin.prod_univ_succ]

/-- If zero is the only colour, the only colouring is the one with all colours zero. -/
theorem eq_zero_of_mem_ladderColourings_singleton (r g : ℕ)
    (σ : Fin (2 * g - 2) ⊕ Fin (g - 1) → ℕ) (hσ : σ ∈ ladderColourings {0} r g) : σ = 0 := by
  funext e
  simpa using Fintype.mem_piFinset.1 (Finset.mem_filter.1 hσ).1 e

/-- Value: if zero is the only colour, every generating twist is the identity of the
one-dimensional state space. -/
theorem twistMatrix_singleton (r g : ℕ) (hr : 2 ≤ r) (A : Kˣ) (k : ℕ)
    (c : (Fin (2 * g - 2) ⊕ Fin (g - 1)) ⊕ Fin g ⊕ Fin (g - 1)) :
    twistMatrix {0} r g A k c = 1 := by
  have hsub : ∀ σ τ : ladderColourings {0} r g, σ = τ := fun σ τ =>
    Subtype.ext ((eq_zero_of_mem_ladderColourings_singleton r g _ σ.2).trans
      (eq_zero_of_mem_ladderColourings_singleton r g _ τ.2).symm)
  have hzero : ∀ (σ : ladderColourings {0} r g) (e), σ.1 e = 0 := fun σ e => by
    rw [eq_zero_of_mem_ladderColourings_singleton r g _ σ.2]; rfl
  rcases c with e | j | i
  · ext σ τ
    rw [hsub τ σ]
    simp [twistMatrix, edgeTwist, hzero, twistValue_zero]
  · simp [twistMatrix, holeTwist, twistValue_zero]
  · ext σ τ
    rw [hsub τ σ]
    have hf : (({0} : Finset ℕ).filter fun x => Admissible r 0 0 x) = {0} := by
      rw [Finset.filter_singleton, if_pos]
      refine ⟨hr, hr, hr, le_rfl, le_rfl, le_rfl, ⟨0, rfl⟩, ?_⟩
      omega
    simp only [twistMatrix, dualTwist, Matrix.of_apply, hzero, and_self, Matrix.one_apply_eq]
    rw [if_pos fun _ _ => trivial, hf, Finset.sum_singleton, recoupling_zero, twistValue_zero]
    ring

/-- If zero is the only colour, the image is the class of the identity alone. -/
theorem twistImage_singleton (C : Finset ℕ) (hC : C = {0}) (r g : ℕ) (hr : 2 ≤ r) (A : Kˣ)
    (k : ℕ) : twistImage C r g A k = {Quotient.mk'' 1} := by
  subst hC
  have hgen : (Set.range (twistMatrix {0} r g A k) ∪
      Set.range (twistMatrix {0} r g A⁻¹ k)) ⊆ {1} := by
    rintro M (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact twistMatrix_singleton r g hr A k c
    · exact twistMatrix_singleton r g hr A⁻¹ k c
  have hcl : Submonoid.closure (Set.range (twistMatrix {0} r g A k) ∪
      Set.range (twistMatrix {0} r g A⁻¹ k)) = ⊥ :=
    le_bot_iff.1 ((Submonoid.closure_mono hgen).trans Submonoid.closure_singleton_one.le)
  rw [twistImage, hcl]
  simp

/-- Value: at level 2 the SU(2) image of the mapping class group of any genus is trivial, the
state space being a line. -/
theorem su2Image_level_two (g : ℕ) (hg : 2 ≤ g) (A : Kˣ) :
    su2Image g 2 hg A = {Quotient.mk'' 1} :=
  twistImage_singleton (colours 2) (by decide) 2 g le_rfl A 1

/-- Value: at level 3 the SO(3) image of the mapping class group of any genus is trivial, the
state space being a line. -/
theorem so3Image_level_three (g : ℕ) (hg : 2 ≤ g) (A : Kˣ) :
    so3Image g 3 hg A = {Quotient.mk'' 1} :=
  twistImage_singleton (evenColours 3) (by decide) 3 g (by norm_num) A 2

/-- At level 2 the image is finite. -/
theorem su2Image_level_two_finite (g : ℕ) (hg : 2 ≤ g) (A : Kˣ) : (su2Image g 2 hg A).Finite := by
  rw [su2Image_level_two]
  exact Set.finite_singleton _

/-- The SU(2) image contains the classes of the twists of both handednesses about every
generating curve, and the class of the identity. -/
theorem mk_twistMatrix_mem_su2Image (g r : ℕ) (hg : 2 ≤ g) (A : Kˣ)
    (c : (Fin (2 * g - 2) ⊕ Fin (g - 1)) ⊕ Fin g ⊕ Fin (g - 1)) :
    Quotient.mk'' (twistMatrix (colours r) r g A 1 c) ∈ su2Image g r hg A ∧
      Quotient.mk'' (twistMatrix (colours r) r g A⁻¹ 1 c) ∈ su2Image g r hg A ∧
      Quotient.mk'' 1 ∈ su2Image g r hg A :=
  ⟨mk_twistMatrix_mem_twistImage _ _ _ _ _ c, mk_twistMatrix_inv_mem_twistImage _ _ _ _ _ c,
    mk_one_mem_twistImage _ _ _ _ _⟩

/-- The SO(3) image contains the classes of the twists of both handednesses about every
generating curve, and the class of the identity. -/
theorem mk_twistMatrix_mem_so3Image (g r : ℕ) (hg : 2 ≤ g) (A : Kˣ)
    (c : (Fin (2 * g - 2) ⊕ Fin (g - 1)) ⊕ Fin g ⊕ Fin (g - 1)) :
    Quotient.mk'' (twistMatrix (evenColours r) r g A 2 c) ∈ so3Image g r hg A ∧
      Quotient.mk'' (twistMatrix (evenColours r) r g A⁻¹ 2 c) ∈ so3Image g r hg A ∧
      Quotient.mk'' 1 ∈ so3Image g r hg A :=
  ⟨mk_twistMatrix_mem_twistImage _ _ _ _ _ c, mk_twistMatrix_inv_mem_twistImage _ _ _ _ _ c,
    mk_one_mem_twistImage _ _ _ _ _⟩

end Image

end QuantumRep.FusionModel
