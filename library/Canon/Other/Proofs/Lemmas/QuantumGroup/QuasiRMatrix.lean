import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.SimpleQuasiR
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.RootVectors

/-!
# The quasi-R-matrix of a word of the longest element

For representations `π`, `π'` of the quantum group with commuting images the ordered product of
the q-exponentials of `E_β ⊗ F_β` intertwines the comultiplication with its conjugate by the bar
involution, for every reduced word of the longest element.

The q-exponential of a simple root conjugates the comultiplication into its twist by the symmetry
of that root; iterated along a word this gives its twist by the symmetry of the word, which for the
reverse of a word of the longest element is the conjugate by the bar involution on the `E j`.
-/

noncomputable section

open Finsupp MulOpposite

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {A : Type*} [Ring A] [Algebra k A]

variable (π π' : QuantumGroup D.rootLattice q →ₐ[k] A) (N : ℕ) (w : List I)

/-- The product over the word, in increasing order, of the truncated q-exponentials. -/
def quasiRMatrix : A :=
  (List.ofFn fun r => ∑ n ∈ Finset.range N, quasiRCoefficient (q ^ D.d (w.get r)) n •
    (π (rootVectorE D.rootLattice q w r ^ n) * π' (rootVectorF D.rootLattice q w r ^ n))).prod

/-- Root vectors of the word act nilpotently, of order at most `N`. -/
def IsRootNilpotent : Prop :=
  ∀ r, π (rootVectorE D.rootLattice q w r ^ N) = 0 ∧
    π' (rootVectorF D.rootLattice q w r ^ N) = 0

section Word

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

variable (D) in
/-- The automorphism `T_{i₁} ⋯ T_{iₙ}` of a word. -/
def braidWordEquiv : List I → QuantumGroup D.rootLattice q ≃ₐ[k] QuantumGroup D.rootLattice q
  | [] => AlgEquiv.refl
  | i :: u => (braidWordEquiv u).trans (braidEquiv D hq i)

@[simp] lemma braidWordEquiv_nil (x : QuantumGroup D.rootLattice q) :
    braidWordEquiv D hq [] x = x := rfl

@[simp] lemma braidWordEquiv_cons (i : I) (u : List I) (x : QuantumGroup D.rootLattice q) :
    braidWordEquiv D hq (i :: u) x = braidEquiv D hq i (braidWordEquiv D hq u x) := rfl

lemma braidWordEquiv_append (x : QuantumGroup D.rootLattice q) (v : List I) : ∀ u : List I,
    braidWordEquiv D hq (u ++ v) x = braidWordEquiv D hq u (braidWordEquiv D hq v x)
  | [] => rfl
  | i :: u => by simp [braidWordEquiv_append x v u]

lemma braidWordEquiv_mk (x : D.rootLattice.QuantumGroupFree k) : ∀ u : List I,
    braidWordEquiv D hq u (mk D.rootLattice q x) =
      mk D.rootLattice q (D.rootLattice.braidWord q u x)
  | [] => rfl
  | i :: u => by simp [braidWordEquiv_mk x u, RootDatum.braidWord]

lemma rootVectorE_eq_braidWordEquiv (r : Fin w.length) :
    rootVectorE D.rootLattice q w r = braidWordEquiv D hq (w.take r) (E (w.get r)) :=
  (braidWordEquiv_mk hq _ _).symm

lemma rootVectorF_eq_braidWordEquiv (r : Fin w.length) :
    rootVectorF D.rootLattice q w r = braidWordEquiv D hq (w.take r) (F (w.get r)) :=
  (braidWordEquiv_mk hq _ _).symm

lemma braidWordEquiv_K (γ : I →₀ ℤ) : ∀ u : List I,
    braidWordEquiv D hq u (K γ) = K (D.wordProd u γ)
  | [] => rfl
  | i :: u => by
    rw [braidWordEquiv_cons, braidWordEquiv_K γ u, braidEquiv_K, CartanDatum.wordProd_cons]
    rfl

/-- The inverse of the automorphism of a word is that of the reversed word, conjugated by the
anti-automorphism. -/
lemma braidWordEquiv_symm_apply : ∀ (u : List I) (x : QuantumGroup D.rootLattice q),
    (braidWordEquiv D hq u).symm x =
      revMap D.rootLattice q (braidWordEquiv D hq u.reverse (revMap D.rootLattice q x))
  | [], x => by simp [braidWordEquiv, revMap_revMap]
  | i :: u, x => by
    rw [List.reverse_cons, braidWordEquiv_append, braidWordEquiv_cons, braidWordEquiv_nil,
      show (braidWordEquiv D hq (i :: u)).symm x =
        (braidWordEquiv D hq u).symm ((braidEquiv D hq i).symm x) from rfl,
      braidWordEquiv_symm_apply u, braidEquiv_symm_apply, revMap_revMap]

/-- A root vector of degree a simple root is a multiple of that generator. -/
lemma exists_braidWordEquiv_eq_smul (hD : D.IsFiniteType) {a b : List I} {i l : I}
    (hu : D.IsReducedWord (a ++ i :: b)) (hroot : D.wordProd a (single i 1) = single l 1) :
    (∃ c : k, c ≠ 0 ∧ braidWordEquiv D hq a (E i) = c • E l) ∧
      ∃ c : k, c ≠ 0 ∧ braidWordEquiv D hq a (F i) = c • F l := by
  set r : Fin (a ++ i :: b).length := ⟨a.length, by simp⟩
  have htake : (a ++ i :: b).take r = a := List.take_left
  have hget : (a ++ i :: b).get r = i := by simp [r]
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hu
  have hdeg := B.mem_degree r
  rw [show D.wordRoot (a ++ i :: b) r = single l 1 by
      rw [CartanDatum.wordRoot, htake, hget, hroot],
    Pos.degreePart_single, Submodule.mem_span_singleton] at hdeg
  obtain ⟨c, hc⟩ := hdeg
  have hc0 : c ≠ 0 := fun h0 => B.vec_ne_zero r (by rw [← hc, h0, zero_smul])
  have hE : rootVectorE D.rootLattice q (a ++ i :: b) r = c • E l := by
    rw [← B.posHom_vec, ← hc, map_smul, posHom_theta]
  obtain ⟨d, hd, hF⟩ := exists_rootVectorF_eq_smul_flipHom hq hD hu r
  rw [hE, map_smul, flipHom_E, smul_smul] at hF
  rw [rootVectorE_eq_braidWordEquiv _ hq, htake, hget] at hE
  rw [rootVectorF_eq_braidWordEquiv _ hq, htake, hget] at hF
  exact ⟨⟨c, hc0, hE⟩, d * c, mul_ne_zero hd hc0, hF⟩

/-- The automorphism of the reverse of a word of the longest element sends `E j` to a multiple of
some `F l * Ki l`. -/
lemma exists_braidWordEquiv_reverse_E (hD : D.IsFiniteType) (hw : D.IsLongestWord w) (j : I) :
    ∃ (l : I) (c : k), c ≠ 0 ∧ braidWordEquiv D hq w.reverse (E j) = c • (F l * Ki l) ∧
      braidWordEquiv D hq w.reverse (K (-single j 1)) = Ki l := by
  obtain ⟨r, hr⟩ := hw.exists_wordRoot_eq hD j
  obtain ⟨l, hl⟩ := hw.exists_wordProd_reverse_eq_neg hD j
  set a := w.take r with ha
  set i := w.get r
  set b := w.drop (r + 1)
  have hwd : w = a ++ i :: b := by
    rw [ha, show i = w[(r : ℕ)] from rfl, ← List.drop_eq_getElem_cons, List.take_append_drop]
  have hroot : D.wordProd a (single i 1) = single j 1 := hr
  have hrev : w.reverse = b.reverse ++ i :: a.reverse := by
    conv_lhs => rw [hwd]
    simp
  have hroot' : D.wordProd b.reverse (single i 1) = single l 1 := by
    have e : D.wordProd a.reverse (single j 1) = single i 1 := by
      rw [← hroot]
      exact LinearEquiv.congr_fun (D.wordProd_reverse_mul a) _
    rw [hrev, CartanDatum.wordProd_append, CartanDatum.wordProd_cons, LinearEquiv.mul_apply,
      LinearEquiv.mul_apply, e, CartanDatum.simpleReflection_single_self, map_neg, neg_inj] at hl
    exact hl
  obtain ⟨⟨c, hc, hE⟩, -⟩ := exists_braidWordEquiv_eq_smul hq hD (hwd ▸ hw.1) hroot
  obtain ⟨-, d, hd, hF⟩ :=
    exists_braidWordEquiv_eq_smul hq hD (hrev ▸ hw.1.reverse) hroot'
  refine ⟨l, -(c⁻¹ * d), neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hc) hd), ?_, ?_⟩
  · have hT : braidWordEquiv D hq a.reverse (E j) = c⁻¹ • E i := by
      have h : (braidWordEquiv D hq a).symm (E j) = c⁻¹ • E i := by
        rw [AlgEquiv.symm_apply_eq, map_smul, hE, smul_smul, inv_mul_cancel₀ hc, one_smul]
      have h' := congrArg (revMap D.rootLattice q) (braidWordEquiv_symm_apply hq a (E j))
      rw [h, map_smul, revMap_E, revMap_E, revMap_revMap] at h'
      exact h'.symm
    rw [hrev, braidWordEquiv_append, braidWordEquiv_cons, hT, map_smul, map_smul, braidEquiv_E,
      braidE_self, map_neg, map_mul, hF, braidWordEquiv_K, hroot', smul_mul_assoc, smul_neg,
      smul_smul, neg_smul]
    rfl
  · rw [braidWordEquiv_K, map_neg, hl, neg_neg]
    rfl

end Word

section Iteration

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

/-- The product along a word of the q-exponentials of the simple roots, each pulled back by the
symmetry of the rest of the word. -/
private def wordQuasiR : List I → A
  | [] => 1
  | i :: u => simpleQuasiR i (π.comp (braidWordEquiv D hq u).symm.toAlgHom)
      (π'.comp (braidWordEquiv D hq u).symm.toAlgHom) N * wordQuasiR u

variable {π π' N}

private lemma wordQuasiR_mul_comulPair (hc : ∀ x y, Commute (π x) (π' y)) : ∀ u : List I,
    (∀ a i b, u = a ++ i :: b → π ((braidWordEquiv D hq b).symm (E i ^ N)) = 0 ∧
      π' ((braidWordEquiv D hq b).symm (F i ^ N)) = 0) →
    ∀ x, wordQuasiR π π' N hq u * comulPair π π' hc x =
      comulPair (π.comp (braidWordEquiv D hq u).symm.toAlgHom)
        (π'.comp (braidWordEquiv D hq u).symm.toAlgHom) (commute_comp hc _ _)
        (braidWordEquiv D hq u x) * wordQuasiR π π' N hq u
  | [], _, x => by
    rw [wordQuasiR, one_mul, mul_one, braidWordEquiv_nil]
    congr 1
  | i :: u, h, x => by
    obtain ⟨h1, h2⟩ := h [] i u rfl
    rw [wordQuasiR, mul_assoc, wordQuasiR_mul_comulPair hc u
        (fun a l b e => h (i :: a) l b (by rw [e]; rfl)),
      ← mul_assoc, simpleQuasiR_mul_comulPair hq (commute_comp hc _ _) h1 h2, mul_assoc]
    rfl

/-- A word with a last letter. -/
private lemma wordQuasiR_concat (i : I) : ∀ u : List I,
    wordQuasiR π π' N hq (u ++ [i]) =
      wordQuasiR (π.comp (braidSymmHom hq i)) (π'.comp (braidSymmHom hq i)) N hq u *
        simpleQuasiR i π π' N
  | [] => by
    rw [List.nil_append, wordQuasiR, wordQuasiR, wordQuasiR, one_mul, mul_one]
    rfl
  | l :: u => by
    have e : ∀ z, (braidWordEquiv D hq (u ++ [i])).symm z =
        braidSymmHom hq i ((braidWordEquiv D hq u).symm z) := fun z => by
      rw [AlgEquiv.symm_apply_eq, braidWordEquiv_append]
      simp
    rw [List.cons_append, wordQuasiR, wordQuasiR, wordQuasiR_concat i u, mul_assoc]
    congr 2 <;> exact AlgHom.ext fun z => congrArg _ (e z)

/-- The representation in the opposite algebra through the anti-automorphism. -/
private def oppHom (π : QuantumGroup D.rootLattice q →ₐ[k] A) :
    QuantumGroup D.rootLattice q →ₐ[k] Aᵐᵒᵖ :=
  (AlgHom.op π).comp (revHom D.rootLattice q)

private lemma oppHom_apply (x : QuantumGroup D.rootLattice q) :
    oppHom π x = op (π (revMap D.rootLattice q x)) := rfl

private lemma wordQuasiR_reverse : ∀ (w : List I)
    {π π' : QuantumGroup D.rootLattice q →ₐ[k] A}, (∀ x y, Commute (π x) (π' y)) →
    wordQuasiR (oppHom π) (oppHom π') N hq w.reverse = op (quasiRMatrix π π' N w)
  | [], π, π', _ => by simp [wordQuasiR, quasiRMatrix]
  | i :: w, π, π', hc => by
    have e : ∀ ρ : QuantumGroup D.rootLattice q →ₐ[k] A,
        (oppHom ρ).comp (braidSymmHom hq i) = oppHom (ρ.comp (braidEquiv D hq i).toAlgHom) :=
      fun ρ => AlgHom.ext fun z => by
        simp [oppHom_apply, braidEquiv_symm_apply, revMap_revMap]
    rw [List.reverse_cons, wordQuasiR_concat, e, e, wordQuasiR_reverse w (commute_comp hc _ _),
      simpleQuasiR, quasiRMatrix, quasiRMatrix, List.ofFn_succ, List.prod_cons, op_mul,
      Finset.op_sum]
    congr 1
    · congr 2
      refine congrArg List.ofFn (funext fun r => ?_)
      simp [rootVectorE_cons_succ hq, rootVectorF_cons_succ hq, map_pow]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [List.get_cons_zero, rootVectorE_cons_zero, rootVectorF_cons_zero, op_smul, map_pow,
        map_pow, map_pow, map_pow, oppHom_apply, oppHom_apply, revMap_E, revMap_F, ← op_pow,
        ← op_pow, ← op_mul, ((hc _ _).pow_pow n n).eq]

end Iteration

variable {π π' N w}

theorem quasiRMatrix_mul_E (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)
    (hw : D.IsLongestWord w) (hc : ∀ x y, Commute (π x) (π' y))
    (hN : IsRootNilpotent π π' N w) (j : I) :
    quasiRMatrix π π' N w * (π (E j) * π' (Ki j) + π' (E j)) =
      (π (E j) * π' (K (-D.rootLattice.root j)) + π' (E j)) * quasiRMatrix π π' N w := by
  have hc' : ∀ x y, Commute (oppHom π x) (oppHom π' y) := fun _ _ => (hc _ _).symm.op.symm
  have hnil : ∀ a i b, w.reverse = a ++ i :: b →
      oppHom π ((braidWordEquiv D hq b).symm (E i ^ N)) = 0 ∧
        oppHom π' ((braidWordEquiv D hq b).symm (F i ^ N)) = 0 := fun a i b e => by
    have e' : w = b.reverse ++ i :: a.reverse := by
      rw [← List.reverse_reverse (as := w), e]
      simp
    subst e'
    set r : Fin (b.reverse ++ i :: a.reverse).length := ⟨b.reverse.length, by simp⟩ with hr
    have htake : (b.reverse ++ i :: a.reverse).take r = b.reverse := List.take_left
    have hget : (b.reverse ++ i :: a.reverse).get r = i := by simp [r]
    obtain ⟨h1, h2⟩ := hN r
    rw [rootVectorE_eq_braidWordEquiv _ hq, htake, hget,
      ← map_pow (braidWordEquiv D hq b.reverse)] at h1
    rw [rootVectorF_eq_braidWordEquiv _ hq, htake, hget,
      ← map_pow (braidWordEquiv D hq b.reverse)] at h2
    exact ⟨by rw [oppHom_apply, braidWordEquiv_symm_apply, revMap_revMap,
        show revMap D.rootLattice q (E i ^ N) = E i ^ N by simp [revMap_apply, revHom],
        h1, op_zero],
      by rw [oppHom_apply, braidWordEquiv_symm_apply, revMap_revMap,
        show revMap D.rootLattice q (F i ^ N) = F i ^ N by simp [revMap_apply, revHom],
        h2, op_zero]⟩
  obtain ⟨l, c, hc0, hE, hK⟩ := exists_braidWordEquiv_reverse_E w hq hD hw j
  have key := wordQuasiR_mul_comulPair hq hc' w.reverse hnil (E j)
  rw [wordQuasiR_reverse hq w hc, comulPair_E, hE, map_smul, comulPair_F_mul_Ki] at key
  have hFK : (braidWordEquiv D hq w.reverse).symm (F l * Ki l) = c⁻¹ • E j := by
    rw [AlgEquiv.symm_apply_eq, map_smul, hE, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hK' : (braidWordEquiv D hq w.reverse).symm (Ki l) = K (-single j 1) := by
    rw [AlgEquiv.symm_apply_eq, hK]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hFK, hK', map_smul, smul_mul_assoc,
    ← smul_add, smul_smul, mul_inv_cancel₀ hc0, one_smul, oppHom_apply, revMap_E,
    revMap_K, ← op_mul, ← op_add, op_inj] at key
  simp only [Ki_eq, revMap_K, show D.rootLattice.root j = single j 1 from rfl, neg_neg] at key ⊢
  rw [(hc _ _).eq, (hc _ _).eq]
  exact key.symm

theorem quasiRMatrix_mul_F (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)
    (hw : D.IsLongestWord w) (hc : ∀ x y, Commute (π x) (π' y))
    (hN : IsRootNilpotent π π' N w) (j : I) :
    quasiRMatrix π π' N w * (π (F j) + π (K (-D.rootLattice.root j)) * π' (F j)) =
      (π (F j) + π (Ki j) * π' (F j)) * quasiRMatrix π π' N w := by
  set ω := flipHom D.rootLattice q
  choose d hd hF using exists_rootVectorF_eq_smul_flipHom (q := q) hq hD hw.1
  have hE' : ∀ r n, ω (rootVectorE D.rootLattice q w r ^ n) =
      (d r)⁻¹ ^ n • rootVectorF D.rootLattice q w r ^ n := fun r n => by
    rw [hF, smul_pow, smul_smul, ← mul_pow, inv_mul_cancel₀ (hd r), one_pow, one_smul, map_pow]
  have hF' : ∀ r n, ω (rootVectorF D.rootLattice q w r ^ n) =
      d r ^ n • rootVectorE D.rootLattice q w r ^ n := fun r n => by
    rw [hF, smul_pow, map_smul, map_pow, flipHom_flipHom]
  have hΘ : quasiRMatrix (π'.comp ω) (π.comp ω) N w = quasiRMatrix π π' N w := by
    refine congrArg List.prod (congrArg List.ofFn (funext fun r =>
      Finset.sum_congr rfl fun n _ => congrArg _ ?_))
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hE', hF', map_smul, map_smul, smul_mul_smul_comm,
      ← mul_pow, inv_mul_cancel₀ (hd r), one_pow, one_smul, (hc _ _).eq]
  have key := quasiRMatrix_mul_E (π := π'.comp ω) (π' := π.comp ω) hq hD hw
    (commute_swap_comp hc _ _)
    (fun r => ⟨by rw [AlgHom.comp_apply, hE', map_smul, (hN r).2, smul_zero],
      by rw [AlgHom.comp_apply, hF', map_smul, (hN r).1, smul_zero]⟩) j
  rw [hΘ] at key
  simp only [AlgHom.comp_apply, ω, flipHom_E, flipHom_K, Ki_eq, neg_neg,
    ← (hc _ _).eq, add_comm (π _ * π' _)] at key
  exact key

end Canon.QuantumGroup

end
