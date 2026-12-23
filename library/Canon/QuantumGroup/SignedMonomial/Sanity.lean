/-
Tests for the elements `E_i 1_λ` of the idempotented quantum group.
-/
import Canon.QuantumGroup.SignedMonomial
import Canon.QuantumGroup.IdempotentedAlgebra.Sanity
import Canon.Lemmas.QuantumGroup.SignedMonomial
import Canon.RepresentationTheory.QuantumGroup.ModifiedSLn.SignedSequence

/-!
# Tests for `QuantumGroup.Udot.signedMonomial`

The idempotent `1_lam` and the generators `E_i 1_lam`, `F_i 1_lam` of the algebra `U̇` are
`Udot.idem`, `Udot.genE`, `Udot.genF` of the tests of `Canon.QuantumGroup.IdempotentedAlgebra`;
`Udot.wordElement` is the class of a word in a weight space, placed in `U̇`.

* The element of the empty sequence is `1_lam`; the elements of `(+i)` and `(-i)` are
  `E_i 1_lam` and `F_i 1_lam`; the element of a sequence is the product of the generators of its
  letters, each taken at the weight reached by the letters after it, and
  `E_{s t} 1_lam = (E_s 1_(lam + t_X)) (E_t 1_lam)`.
* Weights: `1_(lam + s_X) E_s 1_lam = E_s 1_lam = E_s 1_lam 1_lam`, while `1_mu E_s 1_lam = 0`
  for `mu ≠ lam + s_X` and `E_s 1_lam 1_mu = 0` for `mu ≠ lam`; the left weight of
  `E_i F_j 1_lam` is `lam + i_X - j_X`; products with unmatched middle weights vanish.
* Relations: `E_i F_i 1_lam - F_i E_i 1_lam = [⟨h_i, lam⟩]_i 1_lam` and
  `E_i F_j 1_lam = F_j E_i 1_lam` for `i ≠ j`.
* For a root datum `1_lam`, `E_i 1_lam` and `F_i 1_lam` are not zero, and `lam + i_X` is the
  only left weight of `E_i 1_lam`; for other families `α`, `h` every element is zero.
* The weight `s_X` is `Matrix.RootDatum.weightX` of the other definition of the same weight.
* Rank one, with weights `ℤ`, `i_X = 2` and `⟨h, lam⟩ = lam`: `E 1_lam` and `F 1_lam` are not
  zero and differ, `1_(lam + 2) E 1_lam ≠ 0`, `E F 1_lam - F E 1_lam = [lam] 1_lam`, and
  `E F 1_1 ≠ F E 1_1`: the order of the letters matters.
-/

namespace QuantumGroup

namespace Udot

section General

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] [DecidableEq X]
  (α : I → X) (h : I → X →+ ℤ)

/-- `E_s 1_lam` is the class of the word of `s` in the weight space of right weight `lam` and
left weight `mu = lam + s_X`, as an element of the algebra `U̇`. -/
theorem signedMonomial_eq_wordElement (s : List (ℤˣ × I)) (lam mu : X)
    (hw : lam + UdotOver.wt α s = mu) :
    signedMonomial C α h s lam = wordElement C α h lam mu s hw := by
  subst hw
  rfl

/-- The empty sequence gives the idempotent `1_lam`. -/
theorem signedMonomial_nil (lam : X) : signedMonomial C α h [] lam = idem C α h lam := by
  have hw : lam + UdotOver.wt α ([] : List (ℤˣ × I)) = lam := by
    rw [UdotOver.wt_nil, add_zero]
  rw [signedMonomial_eq_wordElement C α h [] lam lam hw, wordElement,
    ← one_eq_wordClass C α h lam hw]
  rfl

/-- The sequence `(+i)` gives the generator `E_i 1_lam`, of left weight `lam + i_X`. -/
theorem signedMonomial_single_pos (i : I) (lam mu : X) (hw : lam + α i = mu) :
    signedMonomial C α h [(1, i)] lam = genE C α h i lam mu hw := by
  have hw' : lam + UdotOver.wt α [((1 : ℤˣ), i)] = mu := by
    rw [← hw]
    simp [UdotOver.wt]
  rw [signedMonomial_eq_wordElement C α h _ lam mu hw', wordElement,
    ← divWord_single_eq_wordClass C α h 1 i lam mu
      ((congrArg (lam + ·) (wtDiv_E α i)).trans hw) hw']
  rfl

/-- The sequence `(-i)` gives the generator `F_i 1_lam`, of left weight `lam - i_X`. -/
theorem signedMonomial_single_neg (i : I) (lam mu : X) (hw : lam - α i = mu) :
    signedMonomial C α h [(-1, i)] lam = genF C α h i lam mu hw := by
  have hw' : lam + UdotOver.wt α [((-1 : ℤˣ), i)] = mu := by
    rw [← hw]
    simp [UdotOver.wt, sub_eq_add_neg]
  rw [signedMonomial_eq_wordElement C α h _ lam mu hw', wordElement,
    ← divWord_single_eq_wordClass C α h (-1) i lam mu
      (((congrArg (lam + ·) (wtDiv_F α i)).trans (sub_eq_add_neg lam (α i)).symm).trans hw) hw']
  rfl

/-- The element of a concatenated sequence is a product in `U̇`:
`E_{s t} 1_lam = (E_s 1_(lam + t_X)) (E_t 1_lam)`. -/
theorem signedMonomial_append (s t : List (ℤˣ × I)) (lam : X) :
    signedMonomial C α h (s ++ t) lam =
      signedMonomial C α h s (lam + UdotOver.wt α t) * signedMonomial C α h t lam := by
  have hst : lam + UdotOver.wt α (s ++ t) = lam + UdotOver.wt α t + UdotOver.wt α s := by
    rw [UdotOver.wt_append]
    abel
  rw [signedMonomial_eq_wordElement C α h (s ++ t) lam _ hst,
    signedMonomial_eq_wordElement C α h s _ _ rfl, signedMonomial_eq_wordElement C α h t _ _ rfl,
    wordElement_mul_wordElement]

/-- The element of a sequence is the product of the generators of its letters: a first letter
`(+i)` multiplies on the left by `E_i 1_mu`, at the weight `mu = lam + s_X` reached by the rest
of the sequence. -/
theorem signedMonomial_cons_pos (i : I) (s : List (ℤˣ × I)) (lam mu nu : X)
    (hs : lam + UdotOver.wt α s = mu) (hi : mu + α i = nu) :
    signedMonomial C α h ((1, i) :: s) lam =
      genE C α h i mu nu hi * signedMonomial C α h s lam := by
  subst hs
  rw [← signedMonomial_single_pos C α h i _ nu hi]
  exact signedMonomial_append C α h [(1, i)] s lam

/-- A first letter `(-i)` multiplies on the left by `F_i 1_mu`, at the weight `mu = lam + s_X`
reached by the rest of the sequence. -/
theorem signedMonomial_cons_neg (i : I) (s : List (ℤˣ × I)) (lam mu nu : X)
    (hs : lam + UdotOver.wt α s = mu) (hi : mu - α i = nu) :
    signedMonomial C α h ((-1, i) :: s) lam =
      genF C α h i mu nu hi * signedMonomial C α h s lam := by
  subst hs
  rw [← signedMonomial_single_neg C α h i _ nu hi]
  exact signedMonomial_append C α h [(-1, i)] s lam

/-- Products with unmatched middle weights vanish: `(E_s 1_mu) (E_t 1_lam) = 0` unless `mu` is
the left weight `lam + t_X` of `E_t 1_lam`. -/
theorem signedMonomial_mul_signedMonomial_of_ne (s t : List (ℤˣ × I)) (lam mu : X)
    (hne : mu ≠ lam + UdotOver.wt α t) :
    signedMonomial C α h s mu * signedMonomial C α h t lam = 0 := by
  rw [signedMonomial_eq_wordElement C α h s _ _ rfl, signedMonomial_eq_wordElement C α h t _ _ rfl]
  exact wordElement_mul_wordElement_of_ne C α h lam mu _ _ hne.symm s t rfl rfl

/-- The left weight of `E_s 1_lam` is `lam + s_X`: `1_(lam + s_X) E_s 1_lam = E_s 1_lam`. -/
theorem idem_mul_signedMonomial (s : List (ℤˣ × I)) (lam : X) :
    idem C α h (lam + UdotOver.wt α s) * signedMonomial C α h s lam =
      signedMonomial C α h s lam := by
  rw [← signedMonomial_nil]
  exact (signedMonomial_append C α h [] s lam).symm

/-- No other idempotent fixes `E_s 1_lam` on the left: `1_mu E_s 1_lam = 0` for
`mu ≠ lam + s_X`. -/
theorem idem_mul_signedMonomial_of_ne (s : List (ℤˣ × I)) (lam mu : X)
    (hne : mu ≠ lam + UdotOver.wt α s) :
    idem C α h mu * signedMonomial C α h s lam = 0 := by
  rw [← signedMonomial_nil]
  exact signedMonomial_mul_signedMonomial_of_ne C α h [] s lam mu hne

/-- The right weight of `E_s 1_lam` is `lam`: `E_s 1_lam 1_lam = E_s 1_lam`. -/
theorem signedMonomial_mul_idem (s : List (ℤˣ × I)) (lam : X) :
    signedMonomial C α h s lam * idem C α h lam = signedMonomial C α h s lam := by
  rw [← signedMonomial_nil]
  have h1 := signedMonomial_append C α h s [] lam
  rw [List.append_nil] at h1
  have h2 : signedMonomial C α h s (lam + UdotOver.wt α ([] : List (ℤˣ × I))) =
      signedMonomial C α h s lam := by
    rw [UdotOver.wt_nil, add_zero]
  rw [h2] at h1
  exact h1.symm

/-- `E_s 1_lam 1_mu = 0` for `mu ≠ lam`. -/
theorem signedMonomial_mul_idem_of_ne (s : List (ℤˣ × I)) (lam mu : X) (hne : mu ≠ lam) :
    signedMonomial C α h s lam * idem C α h mu = 0 := by
  rw [← signedMonomial_nil]
  refine signedMonomial_mul_signedMonomial_of_ne C α h s [] mu lam ?_
  rw [UdotOver.wt_nil, add_zero]
  exact hne.symm

/-- A value of the weight: the left weight of `E_i F_j 1_lam` is `lam + i_X - j_X`. -/
theorem idem_mul_signedMonomial_pos_neg (i j : I) (lam : X) :
    idem C α h (lam + α i - α j) * signedMonomial C α h [(1, i), (-1, j)] lam =
      signedMonomial C α h [(1, i), (-1, j)] lam := by
  have hw : lam + UdotOver.wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), j)] = lam + α i - α j := by
    simp [UdotOver.wt]
    abel
  rw [← hw]
  exact idem_mul_signedMonomial C α h _ lam

/-- The commutator relation: `E_i F_i 1_lam - F_i E_i 1_lam = [⟨h_i, lam⟩]_i 1_lam`, the quantum
integer taken at `q_i = q ^ d i`. -/
theorem signedMonomial_EF_sub_FE (i : I) (lam : X) :
    signedMonomial C α h [(1, i), (-1, i)] lam - signedMonomial C α h [(-1, i), (1, i)] lam =
      (qInt (indeterminate ^ C.d i) (h i lam) : RatFunc ℚ) • signedMonomial C α h [] lam := by
  have h1 : lam + UdotOver.wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam := by
    simp [UdotOver.wt]
  have h2 : lam + UdotOver.wt α [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] = lam := by
    simp [UdotOver.wt]
  have h0 : lam + UdotOver.wt α ([] : List (ℤˣ × I)) = lam := by
    rw [UdotOver.wt_nil, add_zero]
  rw [signedMonomial_eq_wordElement C α h _ lam lam h1,
    signedMonomial_eq_wordElement C α h _ lam lam h2,
    signedMonomial_eq_wordElement C α h _ lam lam h0]
  exact wordElement_EF_sub_FE C α h i lam h1 h2 h0

/-- The relation `E_i F_j 1_lam = F_j E_i 1_lam` for `i ≠ j`. -/
theorem signedMonomial_EF_eq_FE {i j : I} (hij : i ≠ j) (lam : X) :
    signedMonomial C α h [(1, i), (-1, j)] lam = signedMonomial C α h [(-1, j), (1, i)] lam := by
  have hw : lam + UdotOver.wt α [((-1 : ℤˣ), j), ((1 : ℤˣ), i)] =
      lam + UdotOver.wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), j)] := by
    simp [UdotOver.wt]
    abel
  rw [signedMonomial_eq_wordElement C α h _ lam _ rfl,
    signedMonomial_eq_wordElement C α h _ lam _ hw]
  exact wordElement_EF_eq_FE C α h hij lam _ rfl hw

/-- For a root datum, `⟨h_i, α_j⟩ = a_ij`, the element of the empty sequence is not zero. -/
theorem signedMonomial_nil_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    signedMonomial C α h [] lam ≠ 0 := by
  rw [signedMonomial_nil]
  exact idem_ne_zero_of_rootDatum C α h hα lam

/-- For a root datum the generators are not zero: `E_i 1_lam ≠ 0` and `F_i 1_lam ≠ 0`, for
every index `i` and every weight `lam`. -/
theorem signedMonomial_single_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam : X) :
    signedMonomial C α h [(1, i)] lam ≠ 0 ∧ signedMonomial C α h [(-1, i)] lam ≠ 0 := by
  rw [signedMonomial_eq_wordElement C α h _ lam _ rfl,
    signedMonomial_eq_wordElement C α h _ lam _ rfl]
  exact ⟨wordElement_E_ne_zero C α h hα i lam _ rfl, wordElement_F_ne_zero C α h hα i lam _ rfl⟩

/-- For a root datum the left weight of `E_i 1_lam` is `lam + i_X` and no other weight:
`1_mu E_i 1_lam = E_i 1_lam` exactly when `mu = lam + i_X`. -/
theorem idem_mul_signedMonomial_single_pos_iff (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I)
    (lam mu : X) :
    idem C α h mu * signedMonomial C α h [(1, i)] lam = signedMonomial C α h [(1, i)] lam ↔
      mu = lam + α i := by
  have hw : lam + UdotOver.wt α [((1 : ℤˣ), i)] = lam + α i := by
    simp [UdotOver.wt]
  constructor
  · intro heq
    by_contra hne
    rw [idem_mul_signedMonomial_of_ne C α h _ lam mu (by rw [hw]; exact hne)] at heq
    exact (signedMonomial_single_ne_zero C α h hα i lam).1 heq.symm
  · rintro rfl
    rw [← hw]
    exact idem_mul_signedMonomial C α h _ lam

/-- Outside root data, where `⟨h_i, α_j⟩ ≠ a_ij` for some `i`, `j`, the algebra `U̇` is zero and
so is every `E_s 1_lam`. -/
theorem signedMonomial_eq_zero_of_not_rootDatum (hα : ¬ ∀ i j, h i (α j) = C.cartan i j)
    (s : List (ℤˣ × I)) (lam : X) : signedMonomial C α h s lam = 0 :=
  eq_zero_of_not_rootDatum C α h hα _

end General

section WeightX

variable {ι X Y : Type*} [AddCommGroup X] [DecidableEq X] [AddCommGroup Y] {M : Matrix ι ι ℤ}

/-- The weight `s_X` of a signed sequence is `Matrix.RootDatum.weightX`: for a root datum `D` in
the sense of that definition, with simple roots `D.simpleRoot i = i_X`, the left weight of
`E_s 1_lam` is `lam + D.weightX s`. -/
theorem idem_mul_signedMonomial_weightX (C : CartanDatum ι) (D : M.RootDatum X Y)
    (h : ι → X →+ ℤ) (s : List (ℤˣ × ι)) (lam : X) :
    idem C D.simpleRoot h (lam + D.weightX s) * signedMonomial C D.simpleRoot h s lam =
      signedMonomial C D.simpleRoot h s lam :=
  idem_mul_signedMonomial C D.simpleRoot h s lam

end WeightX

section RankOne

variable (C : CartanDatum (Fin 1))

/-- Rank one: `E 1_lam ≠ 0`. -/
theorem rankOne_signedMonomial_E_ne_zero (lam : ℤ) :
    signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0)] lam ≠ 0 := by
  rw [signedMonomial_eq_wordElement C _ _ _ lam _ rfl]
  exact rankOne_wordElement_E_ne_zero C lam _ rfl

/-- Rank one: `F 1_lam ≠ 0`. -/
theorem rankOne_signedMonomial_F_ne_zero (lam : ℤ) :
    signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0)] lam ≠ 0 := by
  rw [signedMonomial_eq_wordElement C _ _ _ lam _ rfl]
  exact rankOne_wordElement_F_ne_zero C lam _ rfl

/-- Rank one: the left weight of `E 1_lam` is `lam + 2`, and `1_(lam + 2) E 1_lam` is not zero;
here `1_(lam + 2)` is the element of the empty sequence. -/
theorem rankOne_signedMonomial_nil_mul_E_ne_zero (lam : ℤ) :
    signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [] (lam + 2) *
        signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0)] lam ≠ 0 := by
  have hw : lam + UdotOver.wt (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1))] = lam + 2 := by
    simp [UdotOver.wt]
  rw [← hw, ← signedMonomial_append, List.nil_append]
  exact rankOne_signedMonomial_E_ne_zero C lam

/-- Rank one: `E 1_lam` and `F 1_lam` differ; their left weights are `lam + 2` and `lam - 2`. -/
theorem rankOne_signedMonomial_E_ne_F (lam : ℤ) :
    signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0)] lam ≠
      signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0)] lam := by
  intro heq
  have h1 : idem C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (lam + 2) *
        signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0)] lam =
      idem C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (lam + 2) *
        signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0)] lam :=
    congrArg (idem C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (lam + 2) * ·) heq
  have hw : lam + UdotOver.wt (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1))] = lam + 2 := by
    simp [UdotOver.wt]
  have hne : lam + 2 ≠ lam + UdotOver.wt (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1))] := by
    simp [UdotOver.wt]
  rw [← hw, idem_mul_signedMonomial, hw, idem_mul_signedMonomial_of_ne C _ _ _ lam _ hne] at h1
  exact rankOne_signedMonomial_E_ne_zero C lam h1

/-- Rank one: `E F 1_lam - F E 1_lam = [lam] 1_lam`, the quantum integer at `q ^ d`. -/
theorem rankOne_signedMonomial_EF_sub_FE (lam : ℤ) :
    signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0), (-1, 0)] lam -
        signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0), (1, 0)] lam =
      (qInt (indeterminate ^ C.d 0) lam : RatFunc ℚ) •
        signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [] lam :=
  signedMonomial_EF_sub_FE C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 0 lam

/-- Rank one: the order of the letters matters, `E F 1_1 ≠ F E 1_1`; their difference is
`[1] 1_1 = 1_1`. -/
theorem rankOne_signedMonomial_EF_ne_FE :
    signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, 0), (-1, 0)] 1 ≠
      signedMonomial C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, 0), (1, 0)] 1 := by
  intro heq
  have h1 := rankOne_signedMonomial_EF_sub_FE C 1
  rw [heq, sub_self, qInt_one, one_smul] at h1
  exact signedMonomial_nil_ne_zero C _ _ (UdotOver.rankOne_rootDatum C) 1 h1.symm

end RankOne

end Udot

end QuantumGroup
