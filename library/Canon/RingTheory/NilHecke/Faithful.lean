import Canon.RingTheory.NilHecke.IdempotentOperator
import Canon.RingTheory.NilHecke.PermutationElement
import Mathlib.Tactic.NoncommRing

noncomputable section

open Equiv MvPolynomial

namespace NilHeckeAlgebra

section Word

variable {A : Type*} [MonoidWithZero A] {n : ℕ} (f : Fin n → A)

/-- Far left descents `i + 1 < j` of `w`: reduced words `a` of `sᵢ w` and `b` of `sⱼ w` give
`fᵢ f_a = fⱼ f_b`, through a reduced word of `sᵢ sⱼ w`, for a family `f` with far commutation,
given the statement for shorter words (`ih`).
See more: Lauda, A categorification of quantum sl(2), §3.1, pdf p. 15 (the paragraph after
Definition 3.1: `u_w` does not depend on the reduced word).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem wordProd_meet_far (hcomm : ∀ i j : Fin n, (i : ℕ) + 1 < j → f i * f j = f j * f i)
    (m : ℕ) (ih : ∀ k < m, ∀ a b : List (Fin n), a.length = k → b.length = k →
      Perm.coxeterLength n (a.map (Perm.coxeterGen n)).prod = k →
      (a.map (Perm.coxeterGen n)).prod = (b.map (Perm.coxeterGen n)).prod →
      (a.map f).prod = (b.map f).prod)
    (i j : Fin n) (hij : (i : ℕ) + 1 < j) (w : Perm (Fin (n + 1)))
    (hw : Perm.coxeterLength n w = m)
    (hi : Perm.coxeterLength n (Perm.coxeterGen n i * w) + 1 = Perm.coxeterLength n w)
    (hj : Perm.coxeterLength n (Perm.coxeterGen n j * w) + 1 = Perm.coxeterLength n w)
    (a b : List (Fin n)) (ha : a.length + 1 = m) (hb : b.length + 1 = m)
    (hpa : (a.map (Perm.coxeterGen n)).prod = Perm.coxeterGen n i * w)
    (hpb : (b.map (Perm.coxeterGen n)).prod = Perm.coxeterGen n j * w) :
    f i * (a.map f).prod = f j * (b.map f).prod := by
  obtain ⟨c, hcl, hcp⟩ :=
    Schubert.exists_word_length n (Perm.coxeterGen n i * (Perm.coxeterGen n j * w))
  have hd := (Schubert.leaves ℤ n).desc2 i j w hij hi hj
  have e1 : ((j :: c).map (Perm.coxeterGen n)).prod = Perm.coxeterGen n i * w := by
    rw [List.map_cons, List.prod_cons, hcp, ← mul_assoc, ← Schubert.gen_comm n i j hij,
      mul_assoc, ← mul_assoc (Perm.coxeterGen n j) (Perm.coxeterGen n j) w, Schubert.gen_sq,
      one_mul]
  have e2 : ((i :: c).map (Perm.coxeterGen n)).prod = Perm.coxeterGen n j * w := by
    rw [List.map_cons, List.prod_cons, hcp, ← mul_assoc, Schubert.gen_sq, one_mul]
  have ea := ih a.length (by omega) a (j :: c) rfl (by rw [List.length_cons]; omega)
    (by rw [hpa]; omega) (by rw [hpa, e1])
  have eb := ih b.length (by omega) b (i :: c) rfl (by rw [List.length_cons]; omega)
    (by rw [hpb]; omega) (by rw [hpb, e2])
  rw [ea, eb, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc,
    ← mul_assoc, hcomm i j hij]

/-- Adjacent left descents `j = i + 1` of `w`: reduced words `a` of `sᵢ w` and `b` of `sⱼ w` give
`fᵢ f_a = fⱼ f_b`, through a reduced word of `sᵢ sⱼ sᵢ w`, for a family `f` with the braid
relation, given the statement for shorter words (`ih`).
See more: Lauda, A categorification of quantum sl(2), §3.1, pdf p. 15 (the paragraph after
Definition 3.1: `u_w` does not depend on the reduced word).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem wordProd_meet_adj
    (hbraid : ∀ i j : Fin n, (j : ℕ) = i + 1 → f i * f j * f i = f j * f i * f j)
    (m : ℕ) (ih : ∀ k < m, ∀ a b : List (Fin n), a.length = k → b.length = k →
      Perm.coxeterLength n (a.map (Perm.coxeterGen n)).prod = k →
      (a.map (Perm.coxeterGen n)).prod = (b.map (Perm.coxeterGen n)).prod →
      (a.map f).prod = (b.map f).prod)
    (i j : Fin n) (hij : (j : ℕ) = i + 1) (w : Perm (Fin (n + 1)))
    (hw : Perm.coxeterLength n w = m)
    (hi : Perm.coxeterLength n (Perm.coxeterGen n i * w) + 1 = Perm.coxeterLength n w)
    (hj : Perm.coxeterLength n (Perm.coxeterGen n j * w) + 1 = Perm.coxeterLength n w)
    (a b : List (Fin n)) (ha : a.length + 1 = m) (hb : b.length + 1 = m)
    (hpa : (a.map (Perm.coxeterGen n)).prod = Perm.coxeterGen n i * w)
    (hpb : (b.map (Perm.coxeterGen n)).prod = Perm.coxeterGen n j * w) :
    f i * (a.map f).prod = f j * (b.map f).prod := by
  obtain ⟨c, hcl, hcp⟩ := Schubert.exists_word_length n
    (Perm.coxeterGen n i * (Perm.coxeterGen n j * (Perm.coxeterGen n i * w)))
  have hd := (Schubert.leaves ℤ n).desc3 i j w hij hi hj
  have e1 : ((j :: i :: c).map (Perm.coxeterGen n)).prod = Perm.coxeterGen n i * w := by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hcp,
      ← mul_assoc (Perm.coxeterGen n i) (Perm.coxeterGen n i), Schubert.gen_sq, one_mul,
      ← mul_assoc (Perm.coxeterGen n j) (Perm.coxeterGen n j), Schubert.gen_sq, one_mul]
  have e2 : ((i :: j :: c).map (Perm.coxeterGen n)).prod = Perm.coxeterGen n j * w := by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hcp]
    simp only [← mul_assoc]
    rw [Schubert.gen_braid n i j hij, mul_assoc (Perm.coxeterGen n j * Perm.coxeterGen n i),
      Schubert.gen_sq, mul_one, mul_assoc (Perm.coxeterGen n j), Schubert.gen_sq, mul_one]
  have ea := ih a.length (by omega) a (j :: i :: c) rfl
    (by rw [List.length_cons, List.length_cons]; omega) (by rw [hpa]; omega) (by rw [hpa, e1])
  have eb := ih b.length (by omega) b (i :: j :: c) rfl
    (by rw [List.length_cons, List.length_cons]; omega) (by rw [hpb]; omega) (by rw [hpb, e2])
  rw [ea, eb]
  simp only [List.map_cons, List.prod_cons, ← mul_assoc]
  rw [hbraid i j hij]

/-- Two reduced words of one permutation, of a common length `m`, have the same product along a
family `f` with far commutation and the braid relation (Matsumoto's theorem, in the form the
print uses: `u_w` does not depend on the reduced word).
See more: Lauda, A categorification of quantum sl(2), §3.1, pdf p. 15 (the paragraph after
Definition 3.1: `u_w` does not depend on the reduced word).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem wordProd_eq_of_reduced (hcomm : ∀ i j : Fin n, (i : ℕ) + 1 < j → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin n, (j : ℕ) = i + 1 → f i * f j * f i = f j * f i * f j) (m : ℕ) :
    ∀ a b : List (Fin n), a.length = m → b.length = m →
      Perm.coxeterLength n (a.map (Perm.coxeterGen n)).prod = m →
      (a.map (Perm.coxeterGen n)).prod = (b.map (Perm.coxeterGen n)).prod →
      (a.map f).prod = (b.map f).prod := by
  have hG := (Schubert.leaves ℤ n).genMul
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a b ha hb hl hp
  match a, b, ha, hb with
  | [], [], _, _ => rfl
  | [], _ :: _, ha, hb => rw [List.length_nil] at ha; rw [List.length_cons] at hb; omega
  | _ :: _, [], ha, hb => rw [List.length_nil] at hb; rw [List.length_cons] at ha; omega
  | i :: a, j :: b, ha, hb =>
    rw [List.length_cons] at ha hb
    have hi := Schubert.desc_of_cons n hG i a (by rw [hl, List.length_cons, ha])
    have hj := Schubert.desc_of_cons n hG j b (by rw [← hp, hl, List.length_cons, hb])
    rw [← hp] at hj
    have hpa := (Schubert.gen_mul_prod_cons n i a).symm
    have hpb : (b.map (Perm.coxeterGen n)).prod =
        Perm.coxeterGen n j * ((i :: a).map (Perm.coxeterGen n)).prod := by
      rw [hp, Schubert.gen_mul_prod_cons]
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    by_cases hij : i = j
    · subst hij
      rw [ih a.length (by omega) a b rfl (by omega) (by rw [← hpa] at hi; omega)
        (by rw [hpa, hpb])]
    · have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      rcases (by omega : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i ∨ (j : ℕ) = i + 1 ∨
          (i : ℕ) = j + 1) with h | h | h | h
      · exact wordProd_meet_far f hcomm m ih i j h _ hl hi hj a b (by omega) (by omega) hpa hpb
      · exact (wordProd_meet_far f hcomm m ih j i h _ hl hj hi b a (by omega) (by omega)
          hpb hpa).symm
      · exact wordProd_meet_adj f hbraid m ih i j h _ hl hi hj a b (by omega) (by omega) hpa hpb
      · exact (wordProd_meet_adj f hbraid m ih j i h _ hl hj hi b a (by omega) (by omega)
          hpb hpa).symm

/-- A word that is not reduced has product `0` along a family `f` with `fᵢ² = 0`, far
commutation and the braid relation.
See more: Lauda, A categorification of quantum sl(2), §3.1, pdf p. 15 ((3.1): `u_i² = 0`, and the
paragraph after Definition 3.1).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem wordProd_eq_zero (hsq : ∀ i, f i * f i = 0)
    (hcomm : ∀ i j : Fin n, (i : ℕ) + 1 < j → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin n, (j : ℕ) = i + 1 → f i * f j * f i = f j * f i * f j)
    (l : List (Fin n))
    (hl : Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod ≠ l.length) :
    (l.map f).prod = 0 := by
  have hG := (Schubert.leaves ℤ n).genMul
  induction l with
  | nil => exact absurd (Schubert.coxeterLength_one n) hl
  | cons i a ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases ha : Perm.coxeterLength n (a.map (Perm.coxeterGen n)).prod = a.length
    · have hg : ((i :: a).map (Perm.coxeterGen n)).prod =
          Perm.coxeterGen n i * (a.map (Perm.coxeterGen n)).prod := by
        rw [List.map_cons, List.prod_cons]
      rw [hg, List.length_cons] at hl
      have hd : Perm.coxeterLength n (Perm.coxeterGen n i * (a.map (Perm.coxeterGen n)).prod)
          + 1 = a.length := by
        rcases hG i (a.map (Perm.coxeterGen n)).prod with h | h <;> omega
      obtain ⟨c, hcl, hcp⟩ :=
        Schubert.exists_word_length n (Perm.coxeterGen n i * (a.map (Perm.coxeterGen n)).prod)
      have hic : ((i :: c).map (Perm.coxeterGen n)).prod = (a.map (Perm.coxeterGen n)).prod := by
        rw [List.map_cons, List.prod_cons, hcp, ← mul_assoc, Schubert.gen_sq, one_mul]
      have e := wordProd_eq_of_reduced f hcomm hbraid a.length a (i :: c) rfl
        (by rw [List.length_cons]; omega) ha hic.symm
      rw [e, List.map_cons, List.prod_cons, ← mul_assoc, hsq, zero_mul]
    · rw [ih ha, mul_zero]

end Word

section U

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- `u_j² = 0` in `NH_{n+1}`.
See more: Lauda, A categorification of quantum sl(2), Definition 3.2 and (3.1), pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem u_mul_self (j : Fin n) : u R j * u R j = 0 := by
  rw [u, ← map_mul, RingQuot.mkAlgHom_rel R (Rel.u_sq j), map_zero]

/-- `u_i u_j = u_j u_i` in `NH_{n+1}` for `i + 1 < j`.
See more: Lauda, A categorification of quantum sl(2), Definition 3.2 and (3.3), pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem u_mul_u_comm (i j : Fin n) (hij : (i : ℕ) + 1 < j) : u R i * u R j = u R j * u R i := by
  rw [u, u, ← map_mul, ← map_mul, RingQuot.mkAlgHom_rel R (Rel.u_comm i j hij)]

/-- `u_i u_j u_i = u_j u_i u_j` in `NH_{n+1}` for `j = i + 1`.
See more: Lauda, A categorification of quantum sl(2), Definition 3.2 and (3.2), pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem u_braid (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    u R i * u R j * u R i = u R j * u R i * u R j := by
  rw [u, u, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    RingQuot.mkAlgHom_rel R (Rel.u_braid i j hij)]

/-- A reduced word of `w` gives `∂_w` in `NH_{n+1}`: the element `partialOfPerm R w`, built on
the chosen reduced word, is the product of the `u_j` along any reduced word of `w`.
See more: Lauda, A categorification of quantum sl(2), §3.1, pdf p. 15 (the paragraph after
Definition 3.1: `u_w` does not depend on the reduced word).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem prod_map_u_of_reduced (l : List (Fin n))
    (hl : Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod = l.length) :
    (l.map (u R)).prod = partialOfPerm R (l.map (Perm.coxeterGen n)).prod :=
  wordProd_eq_of_reduced (u R) (u_mul_u_comm R) (u_braid R) l.length l _ rfl
    (by rw [Schubert.length_reducedWord, hl]) hl (Schubert.hWordSpec n _).2.symm

/-- A word that is not reduced gives `0` in `NH_{n+1}`.
See more: Lauda, A categorification of quantum sl(2), §3.1, pdf p. 15 ((3.1) and the paragraph
after Definition 3.1).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem prod_map_u_eq_zero (l : List (Fin n))
    (hl : Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod ≠ l.length) :
    (l.map (u R)).prod = 0 :=
  wordProd_eq_zero (u R) (u_mul_self R) (u_mul_u_comm R) (u_braid R) l hl

/-- `u_j ∂_w = ∂_{sⱼ w}` if `ℓ(sⱼ w) = ℓ(w) + 1`, and `0` otherwise.
See more: Lauda, A categorification of quantum sl(2), §3.1, pdf p. 15 ((3.1) and the paragraph
after Definition 3.1).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem u_mul_partialOfPerm (j : Fin n) (w : Perm (Fin (n + 1))) :
    u R j * partialOfPerm R w =
      if Perm.coxeterLength n (Perm.coxeterGen n j * w) = Perm.coxeterLength n w + 1
      then partialOfPerm R (Perm.coxeterGen n j * w) else 0 := by
  have hw := Schubert.hWordSpec n w
  have hlen := Schubert.length_reducedWord n w
  have hprod : ((j :: Perm.reducedWord n w).map (Perm.coxeterGen n)).prod =
      Perm.coxeterGen n j * w := by
    rw [List.map_cons, List.prod_cons, hw.2]
  have hl : (j :: Perm.reducedWord n w).length = Perm.coxeterLength n w + 1 := by
    rw [List.length_cons, hlen]
  have he : u R j * partialOfPerm R w = ((j :: Perm.reducedWord n w).map (u R)).prod := by
    rw [partialOfPerm, List.map_cons, List.prod_cons]
  rw [he]
  split_ifs with h
  · rw [prod_map_u_of_reduced R _ (by rw [hprod, hl, h]), hprod]
  · exact prod_map_u_eq_zero R _ (by rw [hprod, hl]; exact h)

/-- `∂_1 = 1` in `NH_{n+1}`.
See more: Khovanov–Lauda, A diagrammatic approach to categorification of quantum groups I, p. 11,
prose.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem partialOfPerm_one : partialOfPerm R (1 : Perm (Fin (n + 1))) = 1 := by
  rw [partialOfPerm, Schubert.reducedWord_one, List.map_nil, List.prod_nil]

end U

section Poly

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The polynomial inclusion sends `Xₖ` to `xₖ`.
See more: Lauda, A categorification of quantum sl(2), §3.1, pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialInclusion_X_eq_x (k : Fin (n + 1)) :
    polynomialInclusion R n (MvPolynomial.X k) = x R k := by
  have key (m : ℕ) : ∀ (y : Fin m → NilHeckeAlgebra R n) (k : Fin m),
      (List.ofFn fun k' => y k' ^ (Finsupp.single k 1 : Fin m →₀ ℕ) k').prod = y k := by
    induction m with
    | zero => exact fun _ k => k.elim0
    | succ m ih =>
      intro y k
      rw [List.ofFn_succ, List.prod_cons]
      cases k using Fin.cases with
      | zero =>
        have h : (fun k' : Fin m => y k'.succ ^ (Finsupp.single (0 : Fin (m + 1)) 1 :
            Fin (m + 1) →₀ ℕ) k'.succ) = fun _ => 1 := funext fun k' => by
          rw [Finsupp.single_apply, if_neg (Fin.succ_ne_zero k').symm, pow_zero]
        rw [h, Finsupp.single_eq_same, pow_one, List.ofFn_const, List.prod_replicate, one_pow,
          mul_one]
      | succ k =>
        have h : (fun k' : Fin m => y k'.succ ^ (Finsupp.single k.succ 1 :
            Fin (m + 1) →₀ ℕ) k'.succ) =
              fun k' => (fun k'' : Fin m => y k''.succ) k' ^ (Finsupp.single k 1 : Fin m →₀ ℕ) k' :=
          funext fun k' => by
            simp only [Finsupp.single_apply, Fin.succ_inj]
        rw [h, Finsupp.single_apply, if_neg (Fin.succ_ne_zero k), pow_zero, one_mul]
        exact ih (fun k'' => y k''.succ) k
  have hc : (⇑(RingQuot.mkAlgHom R (Rel R n)) ∘ fun k' : Fin (n + 1) =>
      FreeAlgebra.ι R (Sum.inl k') ^ (Finsupp.single k 1 : Fin (n + 1) →₀ ℕ) k') =
        fun k' => x R k' ^ (Finsupp.single k 1 : Fin (n + 1) →₀ ℕ) k' :=
    funext fun k' => by
      rw [Function.comp_apply, map_pow, x]
  show polynomialInclusion R n (MvPolynomial.monomial (Finsupp.single k 1) 1) = x R k
  rw [polynomialInclusion, AlgHom.ofLinearMap_apply, LinearMap.comp_apply,
    ← congrFun (MvPolynomial.coe_basisMonomials (Fin (n + 1)) R) _, NilAffineHecke.ofPolynomial,
    Module.Basis.constr_basis, AlgHom.toLinearMap_apply, map_list_prod, List.map_ofFn, hc]
  exact key (n + 1) (x R) k

end Poly

section Domain

variable (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}

/-- Lauda's divided difference in the form `(xⱼ - x_{j+1}) ∂ⱼ(q) = q - sⱼ(q)`.
See more: Lauda, A categorification of quantum sl(2), §3.2, (3.10), pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem sub_mul_divDiff (j : Fin n) (q : MvPolynomial (Fin (n + 1)) R) :
    (X j.castSucc - X j.succ) * divDiff R j q = q - rename (Perm.coxeterGen n j) q := by
  rw [divDiff, LinearMap.neg_apply]
  linear_combination Schubert.demazure_spec R n j q

/-- The twisted Leibniz rule `∂ⱼ(p Xₖ) = sⱼ(p) ∂ⱼ(Xₖ) + ∂ⱼ(p) Xₖ`.
See more: Lauda, A categorification of quantum sl(2), §3.2, (3.10), pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem divDiff_mul_X (j : Fin n) (p : MvPolynomial (Fin (n + 1)) R) (k : Fin (n + 1)) :
    divDiff R j (p * X k) =
      rename (Perm.coxeterGen n j) p * divDiff R j (X k) + divDiff R j p * X k := by
  refine Schubert.divDiff_eq R n j _ _ ?_
  rw [map_mul, rename_X]
  have h1 := sub_mul_divDiff R j (X k)
  rw [rename_X] at h1
  linear_combination rename (Perm.coxeterGen n j) p * h1 + X k * sub_mul_divDiff R j p

/-- `u_j xₖ = sⱼ(xₖ) u_j + ∂ⱼ(xₖ)` in `NH_{n+1}`: the relations (3.5)–(3.7).
See more: Lauda, A categorification of quantum sl(2), Definition 3.2, (3.5)–(3.7), pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem u_mul_x (j : Fin n) (k : Fin (n + 1)) :
    u R j * x R k = polynomialInclusion R n (X (Perm.coxeterGen n j k)) * u R j +
      polynomialInclusion R n (divDiff R j (X k)) := by
  rw [polynomialInclusion_X_eq_x]
  rcases eq_or_ne k j.castSucc with rfl | h1
  · have hd : divDiff R j (X j.castSucc) = 1 := Schubert.divDiff_eq R n j _ _ (by
      rw [rename_X, Perm.coxeterGen, swap_apply_left, mul_one])
    have h := RingQuot.mkAlgHom_rel R (Rel.u_x (R := R) j)
    simp only [map_add, map_mul, map_one] at h
    rw [hd, map_one, Perm.coxeterGen, swap_apply_left]
    exact h
  rcases eq_or_ne k j.succ with rfl | h2
  · have hd : divDiff R j (X j.succ) = -1 := Schubert.divDiff_eq R n j _ _ (by
      rw [rename_X, Perm.coxeterGen, swap_apply_right]; ring)
    have h := RingQuot.mkAlgHom_rel R (Rel.x_u (R := R) j)
    simp only [map_add, map_mul, map_one] at h
    rw [hd, map_neg, map_one, Perm.coxeterGen, swap_apply_right, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq h.symm
  · have hs : Perm.coxeterGen n j k = k := by
      rw [Perm.coxeterGen]
      exact swap_apply_of_ne_of_ne h1 h2
    have hd : divDiff R j (X k) = 0 := Schubert.divDiff_eq R n j _ _ (by
      rw [rename_X, hs, mul_zero, sub_self])
    have h := RingQuot.mkAlgHom_rel R (Rel.u_x_comm (R := R) j k h1 h2)
    simp only [map_mul] at h
    rw [hd, map_zero, add_zero, hs]
    exact h

/-- `u_j f = sⱼ(f) u_j + ∂ⱼ(f)` in `NH_{n+1}` for every polynomial `f`: the rule by which the
print moves polynomials to the left in (3.9).
See more: Lauda, A categorification of quantum sl(2), Definition 3.2, (3.5)–(3.7), and (3.9),
pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem u_mul_polynomialInclusion (j : Fin n) (f : MvPolynomial (Fin (n + 1)) R) :
    u R j * polynomialInclusion R n f =
      polynomialInclusion R n (rename (Perm.coxeterGen n j) f) * u R j +
        polynomialInclusion R n (divDiff R j f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hd : divDiff R j (C a) = 0 := Schubert.divDiff_eq R n j _ _ (by
      rw [mul_zero, rename_C, sub_self])
    rw [hd, map_zero, add_zero, rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (Algebra.commutes a (u R j)).symm
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    abel
  | mul_X p k hp =>
    rw [map_mul, polynomialInclusion_X_eq_x, ← mul_assoc, hp, divDiff_mul_X, map_mul, rename_X,
      map_add, map_mul, map_mul, polynomialInclusion_X_eq_x, add_mul, mul_assoc, u_mul_x]
    simp only [map_mul, polynomialInclusion_X_eq_x]
    noncomm_ring

/-- Spanning, (3.9): every element of `NH_{n+1}` is `Σ_w f_w(x) ∂_w` for polynomials `f_w`.
See more: Lauda, A categorification of quantum sl(2), §3.1, (3.9), pdf p. 15.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem exists_eq_sum (a : NilHeckeAlgebra R n) :
    ∃ f : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R,
      a = ∑ w, polynomialInclusion R n (f w) * partialOfPerm R w := by
  classical
  let M : Submodule R (NilHeckeAlgebra R n) :=
    { carrier := {a | ∃ f : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R,
        a = ∑ w, polynomialInclusion R n (f w) * partialOfPerm R w}
      add_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨f + g, by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]⟩
      smul_mem' := by
        rintro r _ ⟨f, rfl⟩
        exact ⟨r • f, by simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum]⟩ }
  have single (p : MvPolynomial (Fin (n + 1)) R) (v : Perm (Fin (n + 1))) :
      polynomialInclusion R n p * partialOfPerm R v ∈ M := by
    refine ⟨fun w => if w = v then p else 0, ?_⟩
    rw [Finset.sum_eq_single v (fun w _ hw => by simp [hw])
      (fun h => absurd (Finset.mem_univ v) h)]
    simp
  have gen (g : NilHeckeAlgebra R n)
      (hg : ∀ p v, g * (polynomialInclusion R n p * partialOfPerm R v) ∈ M) :
      ∀ c ∈ M, g * c ∈ M := by
    rintro _ ⟨f, rfl⟩
    rw [Finset.mul_sum]
    exact Submodule.sum_mem M fun w _ => hg (f w) w
  have hx (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R) (v : Perm (Fin (n + 1))) :
      x R i * (polynomialInclusion R n p * partialOfPerm R v) ∈ M := by
    rw [← mul_assoc, ← polynomialInclusion_X_eq_x, ← map_mul]
    exact single _ _
  have hu (j : Fin n) (p : MvPolynomial (Fin (n + 1)) R) (v : Perm (Fin (n + 1))) :
      u R j * (polynomialInclusion R n p * partialOfPerm R v) ∈ M := by
    rw [← mul_assoc, u_mul_polynomialInclusion, add_mul, mul_assoc, u_mul_partialOfPerm]
    refine M.add_mem ?_ (single _ _)
    split_ifs
    · exact single _ _
    · rw [mul_zero]
      exact M.zero_mem
  have key (b : FreeAlgebra R (Fin (n + 1) ⊕ Fin n)) :
      ∀ c ∈ M, RingQuot.mkAlgHom R (Rel R n) b * c ∈ M := by
    induction b using FreeAlgebra.induction with
    | grade0 r =>
      intro c hc
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact M.smul_mem r hc
    | grade1 v =>
      rcases v with i | j
      · exact gen (x R i) (hx i)
      · exact gen (u R j) (hu j)
    | mul a b ha hb =>
      intro c hc
      rw [map_mul, mul_assoc]
      exact ha _ (hb c hc)
    | add a b ha hb =>
      intro c hc
      rw [map_add, add_mul]
      exact M.add_mem (ha c hc) (hb c hc)
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R n) a
  have h1 : (1 : NilHeckeAlgebra R n) ∈ M := by
    have h := single 1 1
    rwa [map_one, one_mul, partialOfPerm_one] at h
  have h := key b 1 h1
  rw [mul_one] at h
  exact h

/-- `u_j` acts on polynomials by Lauda's divided difference `∂ⱼ`.
See more: Lauda, A categorification of quantum sl(2), §3.2, pdf p. 16.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_u_eq_divDiff (j : Fin n) : polynomialRep R n (u R j) = divDiff R j := by
  rw [polynomialRep, u, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
    FreeAlgebra.lift_ι_apply, Sum.elim_inr]

/-- `∂_w ∈ NH_{n+1}` acts on polynomials by `∂_w = divDiffOfPerm R w`.
See more: Lauda, A categorification of quantum sl(2), §3.2, pdf p. 16 (action of `∂_w` on
polynomials).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_partialOfPerm_eq_divDiffOfPerm (w : Perm (Fin (n + 1))) :
    polynomialRep R n (partialOfPerm R w) = divDiffOfPerm R w := by
  rw [partialOfPerm, map_list_prod, List.map_map, divDiffOfPerm]
  congr 2
  funext j
  exact polynomialRep_u_eq_divDiff R j

/-- A polynomial `f ∈ NH_{n+1}` acts on polynomials by multiplication by `f`.
See more: Lauda, A categorification of quantum sl(2), §3.2, pdf p. 16 (action of polynomials on
polynomials).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_polynomialInclusion (f : MvPolynomial (Fin (n + 1)) R) :
    polynomialRep R n (polynomialInclusion R n f) = LinearMap.mulLeft R f := by
  have h : (polynomialRep R n).comp (polynomialInclusion R n) =
      Algebra.lmul R (MvPolynomial (Fin (n + 1)) R) :=
    MvPolynomial.algHom_ext fun k => by
      rw [AlgHom.comp_apply, polynomialInclusion_X_eq_x, x, polynomialRep,
        RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl]
      exact LinearMap.ext fun Q => rfl
  exact congrArg (fun φ => φ f) h

/-- `Σ_w f_w(x) ∂_w` acts on polynomials by `Σ_w f_w ∂_w`, (3.18).
See more: Lauda, A categorification of quantum sl(2), proof of Proposition 3.5, (3.18), pdf p. 17.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_sum (f : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R) :
    polynomialRep R n (∑ w, polynomialInclusion R n (f w) * partialOfPerm R w) =
      ∑ w, LinearMap.mulLeft R (f w) * divDiffOfPerm R w := by
  simp only [map_sum, map_mul, polynomialRep_polynomialInclusion,
    polynomialRep_partialOfPerm_eq_divDiffOfPerm]

/-- (3.18)–(3.21): if `Σ_w f_w ∂_w = 0` as an operator on polynomials, every `f_w` is `0`
(evaluate at the Schubert polynomial `𝔖_{v₀}` of a `v₀` of minimal length with `f_{v₀} ≠ 0`;
by (3.17) only `w = v₀` contributes, with `∂_{v₀} 𝔖_{v₀} = 𝔖_1 = 1`).
See more: Lauda, A categorification of quantum sl(2), proof of Proposition 3.5, (3.18)–(3.21),
pdf p. 17.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem eq_zero_of_sum_mulLeft_divDiffOfPerm
    (f : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R)
    (h : ∑ w, LinearMap.mulLeft R (f w) * divDiffOfPerm R w = 0) : f = 0 := by
  classical
  by_contra hf
  have hne : (Finset.univ.filter fun w => f w ≠ 0).Nonempty := by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hf
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ (Perm.coxeterLength n) hne
  rw [Finset.mem_filter] at hv
  have ht := (Schubert.leaves R n).trans
  have htop := (Schubert.leaves R n).top
  have hz := Schubert.hLenZero n
  have hS := congrArg (fun T : Module.End R (MvPolynomial (Fin (n + 1)) R) =>
    T (schubertPolynomial R v)) h
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.zero_apply] at hS
  rw [Finset.sum_eq_single v] at hS
  · rw [Schubert.divDiffOfPerm_schubertPolynomial_of_le R n ht htop hz v v le_rfl, if_pos rfl,
      mul_one] at hS
    exact hv.2 hS
  · intro w _ hwv
    by_cases hw : f w = 0
    · rw [hw, zero_mul]
    · rw [Schubert.divDiffOfPerm_schubertPolynomial_of_le R n ht htop hz w v
        (hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)), if_neg (Ne.symm hwv), mul_zero]
  · intro hv'
    exact absurd (Finset.mem_univ v) hv'

/-- Uniqueness in (3.9): `Σ_w f_w(x) ∂_w = 0` in `NH_{n+1}` only when every `f_w = 0`.
See more: Lauda, A categorification of quantum sl(2), §3.1, (3.9), pdf p. 15; proof of
Proposition 3.5, pdf p. 17.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem sum_eq_zero_iff (f : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R) :
    ∑ w, polynomialInclusion R n (f w) * partialOfPerm R w = 0 ↔ f = 0 := by
  constructor
  · intro h
    refine eq_zero_of_sum_mulLeft_divDiffOfPerm R f ?_
    rw [← polynomialRep_sum, h, map_zero]
  · rintro rfl
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]

variable (n) in
/-- Faithfulness: the polynomial representation of `NH_{n+1}` is injective (the injectivity half
of Proposition 3.5).
See more: Lauda, A categorification of quantum sl(2), Proposition 3.5 and its proof, pdf p. 17.

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem polynomialRep_injective : Function.Injective (polynomialRep R n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨f, rfl⟩ := exists_eq_sum R a
  rw [polynomialRep_sum] at ha
  exact (sum_eq_zero_iff R f).mpr (eq_zero_of_sum_mulLeft_divDiffOfPerm R f ha)

variable (n) in
/-- `e_{w0} = x^δ ∂_{w₀}` is idempotent in `NH_a` for every `a = n + 1`. The proof checks this
in the polynomial representation, which is injective.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem isIdempotentElem_idempotent : IsIdempotentElem (idempotent R n) :=
  isIdempotentElem_idempotent_of_injective R n (polynomialRep_injective R n)

variable (n) in
/-- `ψ(e) = ∂_{w₀} x^δ` is idempotent in `NH_a` for every `a = n + 1`.
See more: Lauda, A categorification of quantum sl(2), §9.1, pdf p. 74 (before Definition 9.3).

Catalogue: qt-con-canonical-objects-of-u-dot-sl2. -/
theorem isIdempotentElem_reflectedIdempotent : IsIdempotentElem (reflectedIdempotent R n) :=
  isIdempotentElem_reflectedIdempotent_of_injective R n (polynomialRep_injective R n)

end Domain

end NilHeckeAlgebra
