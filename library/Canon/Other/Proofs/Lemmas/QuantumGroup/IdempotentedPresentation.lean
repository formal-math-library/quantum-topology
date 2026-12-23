import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Categorification
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedPresentation.Straightening
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedPresentation.Triangular
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The integral idempotented quantum group by generators and relations

Values for the divided letters in a linear category that satisfy, on each half, the relations of
`_A f` and, between the halves, the rule for moving an `E_i^(a)` past an `F_j^(b)` extend to a
linear functor on `_A U̇`: words with all `F`s on the left span, and their only relations are those
of `_A f ⊗ _A f`.

## Main definitions

* `Canon.RootDatum.DividedFamily`: values for the divided letters.
* `Canon.RootDatum.DividedFamily.functor`: the functor on `_A U̇`.

## Main statements

* `Canon.RootDatum.monomialValue_straighten`: the straightening rule in `_A U̇`.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon

namespace RootDatum

open SignedIndex NegativeHalf

universe w w'

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X)

/-- Words in divided letters. -/
abbrev DividedWordList (I : Type*) := List (SignedIndex I × ℕ)

/-- A word of divided powers read in the `E`s. -/
def upperLetters (w : List (I × ℕ)) : DividedWordList I := w.map fun p => (pos p.1, p.2)

/-- A word of divided powers read in the `F`s. -/
def lowerLetters (w : List (I × ℕ)) : DividedWordList I := w.map fun p => (neg p.1, p.2)

/-- A word with all `F`s on the left. -/
def sortedLetters (u : List (I × ℕ) × List (I × ℕ)) : DividedWordList I :=
  lowerLetters u.1 ++ upperLetters u.2

/-- The weight of a word of divided letters. -/
abbrev lettersWeight (w : DividedWordList I) : X := R.seqWeight (expandDivided w)

open scoped Classical in
/-- The product of a word of divided powers in `1_μ (_A U̇) 1_λ`, zero if the weights differ. -/
def monomialValue (lam mu : X) (w : DividedWordList I) : R.integralForm lam mu :=
  if h : lam + R.lettersWeight w = mu then
    ⟨R.dividedMonomial w h, R.dividedMonomial_mem_integralForm w h⟩
  else 0

/-- A combination of words in `1_μ (_A U̇) 1_λ`. -/
def monomialSum (lam mu : X) :
    (DividedWordList I →₀ integralLaurent) →ₗ[integralLaurent] R.integralForm lam mu :=
  Finsupp.linearCombination _ (R.monomialValue lam mu)

lemma monomialValue_of_eq {lam mu : X} {w : DividedWordList I}
    (h : lam + R.lettersWeight w = mu) : R.monomialValue lam mu w =
      ⟨R.dividedMonomial w h, R.dividedMonomial_mem_integralForm w h⟩ :=
  dif_pos h

lemma monomialValue_of_ne {lam mu : X} {w : DividedWordList I}
    (h : lam + R.lettersWeight w ≠ mu) : R.monomialValue lam mu w = 0 :=
  dif_neg h

@[simp] lemma monomialSum_single (lam mu : X) (w : DividedWordList I) (c : integralLaurent) :
    R.monomialSum lam mu (Finsupp.single w c) = c • R.monomialValue lam mu w :=
  Finsupp.linearCombination_single _ c w

lemma monomialSum_surjective (lam mu : X) : Function.Surjective (R.monomialSum lam mu) := by
  rintro ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨Finsupp.single s 1, by rw [monomialSum_single, one_smul, monomialValue_of_eq R hs]⟩
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb iha ihb =>
    obtain ⟨c, hc⟩ := iha
    obtain ⟨c', hc'⟩ := ihb
    exact ⟨c + c', by rw [map_add, hc, hc']; rfl⟩
  | smul t a ha iha =>
    obtain ⟨c, hc⟩ := iha
    exact ⟨t • c, by rw [map_smul, hc]; rfl⟩

lemma monomialValue_append (lam ν mu : X) (v w : DividedWordList I)
    (h : lam + R.lettersWeight w = ν) :
    R.monomialValue lam mu (v ++ w) =
      R.integralMul lam ν mu (R.monomialValue ν mu v) (R.monomialValue lam ν w) := by
  by_cases hv : ν + R.lettersWeight v = mu
  · have hvw : lam + R.lettersWeight (v ++ w) = mu := by
      rw [lettersWeight, expandDivided_append, seqWeight_append, ← hv, ← h]; abel
    rw [monomialValue_of_eq R hv, monomialValue_of_eq R h, monomialValue_of_eq R hvw]
    exact Subtype.ext (R.idempotentedMul_dividedMonomial hv h).symm
  · rw [monomialValue_of_ne R hv, monomialValue_of_ne R, map_zero, LinearMap.zero_apply]
    intro hvw
    refine hv ?_
    rw [← hvw, lettersWeight, lettersWeight, expandDivided_append, seqWeight_append, ← h,
      lettersWeight]
    abel

lemma toResidue_monomialValue {lam mu : X} {w : DividedWordList I}
    (h : lam + R.lettersWeight w = mu) : R.toResidue lam mu (R.monomialValue lam mu w).1 =
      factorialInv D w • R.residue lam (word (expandDivided w)) := by
  rw [monomialValue_of_eq R h]
  exact (map_smul _ _ _).trans (congrArg _ (R.toResidue_ofSeq lam (expandDivided w) h))

/-- In `1_μ (_A U̇) 1_λ` an `E_i^(a)` moves past an `F_j^(b)` by the straightening rule. -/
lemma monomialValue_straighten (lam mu : X) (i j : I) (a b : ℕ) :
    R.monomialValue lam mu [(pos i, a), (neg j, b)] = ∑ t ∈ Finset.range (a + 1),
      R.straighteningCoeff lam i j a b t •
        R.monomialValue lam mu [(neg j, b - t), (pos i, a - t)] := by
  have hterm : ∀ t, t ≤ b ∧ (i = j ∨ t = 0) ∨ R.straighteningCoeff lam i j a b t = 0 := fun t => by
    unfold straighteningCoeff
    split_ifs <;> simp_all
  by_cases h : lam + R.lettersWeight [(pos i, a), (neg j, b)] = mu
  · refine Subtype.ext (R.toResidue_injective lam mu ?_)
    rw [toResidue_monomialValue R h, residue_straighten, Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases hterm t with ⟨htb, hij⟩ | h0
    · have hw : lam + R.lettersWeight [(neg j, b - t), (pos i, a - t)] = mu := by
        have hta := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
        obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hta
        obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le htb
        rw [← h]
        rcases hij with rfl | rfl
        · simp [lettersWeight, add_smul]; abel
        · simp [lettersWeight]; abel
      rw [← toResidue_monomialValue R hw, ← map_smul]
      rfl
    · simp [h0]
  · rw [R.monomialValue_of_ne h]
    refine (Finset.sum_eq_zero fun t ht => ?_).symm
    rcases hterm t with ⟨htb, hij⟩ | h0
    · rw [R.monomialValue_of_ne, smul_zero]
      intro hw
      apply h
      have hta := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hta
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le htb
      rw [← hw]
      rcases hij with rfl | rfl
      · simp [lettersWeight, add_smul]; abel
      · simp [lettersWeight]; abel
    · simp [h0]

/-- Values in a category for the weights and the divided letters. -/
structure DividedFamily (𝒞 : Type w) [Category.{w'} 𝒞] where
  /-- The object of a weight. -/
  obj : X → 𝒞
  /-- The value of `E_s^(a) 1_λ`. -/
  hom : ∀ (lam mu : X) (s : SignedIndex I) (a : ℕ),
    lam + R.seqWeight (List.replicate a s) = mu → (obj lam ⟶ obj mu)

namespace DividedFamily

variable {R} {𝒞 : Type w} [Category.{w'} 𝒞] [Preadditive 𝒞] (G : R.DividedFamily 𝒞)

open scoped Classical in
/-- The value of a word of divided letters, zero if the weights differ. -/
def value (lam : X) : (mu : X) → DividedWordList I → (G.obj lam ⟶ G.obj mu)
  | mu, [] => if h : lam = mu then eqToHom (congrArg G.obj h) else 0
  | mu, (s, a) :: w => value lam (mu - R.seqWeight (List.replicate a s)) w ≫
      G.hom _ mu s a (by abel)

lemma value_nil (lam : X) : G.value lam lam [] = 𝟙 _ := by simp [value]

lemma value_of_ne {lam mu : X} : ∀ {w : DividedWordList I},
    lam + R.lettersWeight w ≠ mu → G.value lam mu w = 0
  | [], h => by
    have h' : lam ≠ mu := fun e => h (by simp [lettersWeight, e])
    simp [value, h']
  | (s, a) :: w, h => by
    rw [value, value_of_ne (w := w), Limits.zero_comp]
    intro hw
    refine h ?_
    rw [lettersWeight, expandDivided_cons, seqWeight_append, ← add_assoc,
      add_comm lam, add_assoc]
    rw [lettersWeight] at hw
    rw [hw]; abel

lemma value_single (lam mu : X) (s : SignedIndex I) (a : ℕ)
    (h : lam + R.seqWeight (List.replicate a s) = mu) :
    G.value lam mu [(s, a)] = G.hom lam mu s a h := by
  obtain rfl : lam = mu - R.seqWeight (List.replicate a s) := by rw [← h]; abel
  simp [value]

lemma value_append (lam ν : X) (w : DividedWordList I) (h : lam + R.lettersWeight w = ν) :
    ∀ (mu : X) (v : DividedWordList I),
      G.value lam mu (v ++ w) = G.value lam ν w ≫ G.value ν mu v
  | mu, [] => by
    by_cases hmu : ν = mu
    · subst hmu; simp [value]
    · rw [List.nil_append, G.value_of_ne (by rwa [h])]
      simp [value, hmu]
  | mu, (s, a) :: v => by
    rw [List.cons_append, value, value, value_append lam ν w h _ v, Category.assoc]

variable [Linear integralLaurent 𝒞]

/-- The value of a combination of words. -/
def valueSum (lam mu : X) :
    (DividedWordList I →₀ integralLaurent) →ₗ[integralLaurent] (G.obj lam ⟶ G.obj mu) :=
  Finsupp.linearCombination _ (G.value lam mu)

@[simp] lemma valueSum_single (lam mu : X) (w : DividedWordList I) (c : integralLaurent) :
    G.valueSum lam mu (Finsupp.single w c) = c • G.value lam mu w :=
  Finsupp.linearCombination_single _ c w

/-- A Laurent polynomial as an element of `ℤ[q, q⁻¹] ⊆ ℚ(q)`. -/
abbrev laurentScalar : LaurentPolynomial ℤ →+* integralLaurent := integralLaurentHom.rangeRestrict

/-- The relations: each half satisfies those of `_A f`, and an `E` moves past an `F` by the rule
of `U̇`. -/
structure Respects : Prop where
  upper : ∀ c : List (I × ℕ) →₀ LaurentPolynomial ℤ, KLR.wordsToForm D c = 0 → ∀ lam mu,
    c.sum (fun w t => laurentScalar t • G.value lam mu (upperLetters w)) = 0
  lower : ∀ c : List (I × ℕ) →₀ LaurentPolynomial ℤ, KLR.wordsToForm D c = 0 → ∀ lam mu,
    c.sum (fun w t => laurentScalar t • G.value lam mu (lowerLetters w)) = 0
  straighten : ∀ (lam mu : X) (i j : I) (a b : ℕ),
    G.value lam mu [(pos i, a), (neg j, b)] = ∑ t ∈ Finset.range (a + 1),
      R.straighteningCoeff lam i j a b t • G.value lam mu [(neg j, b - t), (pos i, a - t)]

/-- The combinations that vanish both in `_A U̇` and in the values. -/
def commonKernel (lam mu : X) : Submodule integralLaurent (DividedWordList I →₀ integralLaurent) :=
  LinearMap.ker (R.monomialSum lam mu) ⊓ LinearMap.ker (G.valueSum lam mu)

variable (I) in
/-- The combinations of words with all `F`s on the left. -/
def sortedSpan : Submodule integralLaurent (DividedWordList I →₀ integralLaurent) :=
  LinearMap.range (Finsupp.lmapDomain integralLaurent integralLaurent (sortedLetters (I := I)))

lemma single_mem_sortedSpan (u : List (I × ℕ) × List (I × ℕ)) :
    Finsupp.single (sortedLetters u) 1 ∈ sortedSpan I :=
  ⟨Finsupp.single u 1, Finsupp.mapDomain_single⟩

lemma prefix_mem_commonKernel {lam mu : X} (v : DividedWordList I)
    {c : DividedWordList I →₀ integralLaurent}
    (hc : c ∈ G.commonKernel lam (mu - R.lettersWeight v)) :
    Finsupp.lmapDomain integralLaurent integralLaurent (v ++ ·) c ∈ G.commonKernel lam mu := by
  set ν := mu - R.lettersWeight v
  obtain ⟨h1, h2⟩ := hc
  have hM : R.monomialSum lam mu ∘ₗ Finsupp.lmapDomain integralLaurent integralLaurent (v ++ ·) =
      R.integralMul lam ν mu (R.monomialValue ν mu v) ∘ₗ R.monomialSum lam ν := by
    refine Finsupp.lhom_ext fun w t => ?_
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      monomialSum_single, map_smul]
    by_cases hw : lam + R.lettersWeight w = ν
    · rw [R.monomialValue_append lam ν mu v w hw]
    · rw [R.monomialValue_of_ne hw, map_zero, R.monomialValue_of_ne]
      intro h
      exact hw (by simp only [ν, ← h, lettersWeight, expandDivided_append, seqWeight_append]; abel)
  have hL : G.valueSum lam mu ∘ₗ Finsupp.lmapDomain integralLaurent integralLaurent (v ++ ·) =
      (Linear.rightComp integralLaurent _ (G.value ν mu v)) ∘ₗ G.valueSum lam ν := by
    refine Finsupp.lhom_ext fun w t => ?_
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      valueSum_single, Linear.rightComp_apply, Linear.smul_comp]
    by_cases hw : lam + R.lettersWeight w = ν
    · rw [G.value_append lam ν w hw]
    · rw [G.value_of_ne hw, Limits.zero_comp, G.value_of_ne]
      intro h
      exact hw (by simp only [ν, ← h, lettersWeight, expandDivided_append, seqWeight_append]; abel)
  refine ⟨?_, ?_⟩
  · show (R.monomialSum lam mu ∘ₗ Finsupp.lmapDomain integralLaurent integralLaurent (v ++ ·)) c = 0
    rw [hM, LinearMap.comp_apply, LinearMap.mem_ker.1 h1, map_zero]
  · show (G.valueSum lam mu ∘ₗ Finsupp.lmapDomain integralLaurent integralLaurent (v ++ ·)) c = 0
    rw [hL, LinearMap.comp_apply, LinearMap.mem_ker.1 h2, map_zero]

lemma prefix_mem_sup {lam mu : X} (v : List (I × ℕ)) {c : DividedWordList I →₀ integralLaurent}
    (hc : c ∈ sortedSpan I ⊔ G.commonKernel lam (mu - R.lettersWeight (lowerLetters v))) :
    Finsupp.lmapDomain integralLaurent integralLaurent (lowerLetters v ++ ·) c ∈
      sortedSpan I ⊔ G.commonKernel lam mu := by
  obtain ⟨_, ⟨d, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right (G.prefix_mem_commonKernel _ hk))
  refine ⟨Finsupp.lmapDomain integralLaurent integralLaurent (fun u => (v ++ u.1, u.2)) d, ?_⟩
  simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext u
  simp [sortedLetters, lowerLetters]

variable (hG : G.Respects)
include hG

lemma straighten_mem_commonKernel (lam mu : X) (i j : I) (a b : ℕ) :
    Finsupp.single [(pos i, a), (neg j, b)] 1 - ∑ t ∈ Finset.range (a + 1),
        R.straighteningCoeff lam i j a b t • Finsupp.single [(neg j, b - t), (pos i, a - t)] 1 ∈
      G.commonKernel lam mu := by
  refine ⟨?_, ?_⟩
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sum, map_smul, monomialSum_single,
      one_smul, sub_eq_zero]
    exact R.monomialValue_straighten lam mu i j a b
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sum, map_smul, valueSum_single,
      one_smul, sub_eq_zero]
    exact hG.straighten lam mu i j a b

omit hG in
lemma suffix_mem_commonKernel {lam mu : X} (w : DividedWordList I)
    {c : DividedWordList I →₀ integralLaurent}
    (hc : c ∈ G.commonKernel (lam + R.lettersWeight w) mu) :
    Finsupp.lmapDomain integralLaurent integralLaurent (· ++ w) c ∈ G.commonKernel lam mu := by
  obtain ⟨h1, h2⟩ := hc
  have hM : R.monomialSum lam mu ∘ₗ Finsupp.lmapDomain integralLaurent integralLaurent (· ++ w) =
      (R.integralMul lam _ mu).flip (R.monomialValue lam _ w) ∘ₗ
        R.monomialSum (lam + R.lettersWeight w) mu :=
    Finsupp.lhom_ext fun v t => by simp [R.monomialValue_append lam _ mu v w rfl]
  have hL : G.valueSum lam mu ∘ₗ Finsupp.lmapDomain integralLaurent integralLaurent (· ++ w) =
      (Linear.leftComp integralLaurent _ (G.value lam (lam + R.lettersWeight w) w)) ∘ₗ
        G.valueSum _ mu :=
    Finsupp.lhom_ext fun v t => by simp [G.value_append lam _ w rfl]
  refine ⟨?_, ?_⟩
  · show (R.monomialSum lam mu ∘ₗ Finsupp.lmapDomain integralLaurent integralLaurent (· ++ w)) c = 0
    rw [hM, LinearMap.comp_apply, LinearMap.mem_ker.1 h1, map_zero]
  · show (G.valueSum lam mu ∘ₗ Finsupp.lmapDomain integralLaurent integralLaurent (· ++ w)) c = 0
    rw [hL, LinearMap.comp_apply, LinearMap.mem_ker.1 h2, map_zero]

/-- An `E` in front of a sorted word straightens. -/
lemma pos_cons_mem (u v : List (I × ℕ)) : ∀ (lam mu : X) (i : I) (a : ℕ),
    Finsupp.single ((pos i, a) :: sortedLetters (u, v)) (1 : integralLaurent) ∈
      sortedSpan I ⊔ G.commonKernel lam mu := by
  induction u with
  | nil => exact fun lam mu i a => Submodule.mem_sup_left (single_mem_sortedSpan ([], (i, a) :: v))
  | cons p u ih =>
    intro lam mu i a
    obtain ⟨j, b⟩ := p
    set rest := sortedLetters (u, v)
    have hrule := G.suffix_mem_commonKernel (mu := mu) rest
      (G.straighten_mem_commonKernel hG (lam + R.lettersWeight rest) mu i j a b)
    rw [map_sub, map_sum] at hrule
    simp only [map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hrule
    refine (Submodule.sub_mem_iff_left _ ?_).1 (Submodule.mem_sup_right hrule)
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    have h := G.prefix_mem_sup (mu := mu) [(j, b - t)]
      (ih lam (mu - R.lettersWeight (lowerLetters [(j, b - t)])) i (a - t))
    simpa [Finsupp.lmapDomain_apply, lowerLetters] using h

/-- Every word straightens. -/
lemma single_mem_sup (lam : X) : ∀ (w : DividedWordList I) (mu : X),
    Finsupp.single w (1 : integralLaurent) ∈ sortedSpan I ⊔ G.commonKernel lam mu
  | [], _ => Submodule.mem_sup_left (single_mem_sortedSpan ([], []))
  | (neg j, b) :: w, mu => by
    simpa [Finsupp.lmapDomain_apply, lowerLetters] using
      G.prefix_mem_sup (mu := mu) [(j, b)] (single_mem_sup lam w _)
  | (pos i, a) :: w, mu => by
    obtain ⟨_, ⟨d, rfl⟩, k, hk, e⟩ :=
      Submodule.mem_sup.1 (single_mem_sup lam w (mu - R.lettersWeight [(pos i, a)]))
    have h := congrArg (Finsupp.lmapDomain integralLaurent integralLaurent ([(pos i, a)] ++ ·)) e
    rw [map_add, Finsupp.lmapDomain_apply _ _ _ (Finsupp.single w 1),
      Finsupp.mapDomain_single] at h
    rw [← List.singleton_append, ← h]
    refine add_mem ?_ (Submodule.mem_sup_right (G.prefix_mem_commonKernel _ hk))
    clear h e
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | single u c =>
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ c (G.pos_cons_mem hG u.1 u.2 lam mu i a)

omit hG in
/-- A product of divided powers as a multiple of a product of generators. -/
lemma dividedWord_eq (σ : I → SignedIndex I) (hσ : ∀ i, (σ i).index = i) (w : List (I × ℕ)) :
    dividedWord D w = factorialInv D (w.map fun p => (σ p.1, p.2)) •
      ((expandDivided (w.map fun p => (σ p.1, p.2))).map fun s => theta s.index).prod := by
  induction w with
  | nil => simp [factorialInv]
  | cons p w ih =>
    rw [dividedWord_cons, ih, NegativeHalf.dividedPower, smul_mul_smul_comm]
    simp [factorialInv, hσ]

/-- A combination of sorted words that vanishes in `_A U̇` has value zero. -/
lemma valueSum_eq_zero_of_sorted {lam mu : X}
    (d : List (I × ℕ) × List (I × ℕ) →₀ integralLaurent)
    (hd : R.monomialSum lam mu (Finsupp.mapDomain sortedLetters d) = 0) :
    G.valueSum lam mu (Finsupp.mapDomain sortedLetters d) = 0 := by
  classical
  have := free_integralForm D
  let φ : LaurentPolynomial ℤ →+* integralLaurent := laurentScalar
  let _ : Module (LaurentPolynomial ℤ) (G.obj lam ⟶ G.obj mu) := Module.compHom _ φ
  have hsmul : ∀ (c : LaurentPolynomial ℤ) (x : G.obj lam ⟶ G.obj mu), c • x = φ c • x :=
    fun _ _ => rfl
  let W := KLR.wordsToForm D
  -- the bilinear map of the values of sorted words
  let b : (List (I × ℕ) →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ]
      (List (I × ℕ) →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] (G.obj lam ⟶ G.obj mu) :=
    Finsupp.linearCombination _ fun u =>
      Finsupp.linearCombination _ fun v => G.value lam mu (sortedLetters (u, v))
  have hleft : ∀ c v, W c = 0 → b c (Finsupp.single v 1) = 0 := fun c v hc => by
    have hb : b c (Finsupp.single v 1) = c.sum fun u t =>
        φ t • G.value lam mu (sortedLetters (u, v)) := by
      simp [b, Finsupp.linearCombination_apply, Finsupp.sum, hsmul]
    rw [hb]
    simp only [sortedLetters, G.value_append lam _ (upperLetters v) rfl, ← Linear.comp_smul]
    rw [Finsupp.sum, ← Preadditive.comp_sum]
    exact (congrArg _ (hG.lower c hc _ mu)).trans Limits.comp_zero
  have hright : ∀ u c, W c = 0 → b (Finsupp.single u 1) c = 0 := fun u c hc => by
    set ν := mu - R.lettersWeight (lowerLetters u)
    have hv : ∀ v, G.value lam mu (sortedLetters (u, v)) =
        G.value lam ν (upperLetters v) ≫ G.value ν mu (lowerLetters u) := fun v => by
      by_cases h : lam + R.lettersWeight (upperLetters v) = ν
      · exact G.value_append lam ν _ h mu _
      · rw [G.value_of_ne h, Limits.zero_comp, G.value_of_ne]
        intro h'
        exact h (by
          simp only [ν, ← h', sortedLetters, lettersWeight, expandDivided_append, seqWeight_append]
          abel)
    simp only [b, Finsupp.linearCombination_single, one_smul]
    simp only [Finsupp.linearCombination_apply, hsmul, hv, ← Linear.smul_comp]
    rw [Finsupp.sum, ← Preadditive.sum_comp]
    exact (congrArg (· ≫ _) (hG.upper c hc lam ν)).trans Limits.zero_comp
  let e := (W.quotKerEquivOfSurjective KLR.wordsToForm_surjective).symm.toLinearMap
  have he : ∀ c, e (W c) = Submodule.Quotient.mk c := fun c =>
    (W.quotKerEquivOfSurjective KLR.wordsToForm_surjective).symm_apply_eq.2 rfl
  let b₁ := (LinearMap.ker W).liftQ b (fun c hc => by
    refine LinearMap.mem_ker.2 (Finsupp.lhom_ext fun v t => ?_)
    rw [← Finsupp.smul_single_one, map_smul, hleft c v hc, smul_zero]
    rfl) ∘ₗ e
  let b₂ := (LinearMap.ker W).liftQ b₁.flip (fun c hc => by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun x => ?_)
    obtain ⟨d', rfl⟩ := KLR.wordsToForm_surjective x
    simp only [LinearMap.flip_apply, LinearMap.zero_apply, b₁, LinearMap.comp_apply]
    induction d' using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single u t =>
      rw [← Finsupp.smul_single_one]
      simp only [map_smul, LinearMap.smul_apply,
        show ∀ z, e (KLR.wordsToForm D z) = Submodule.Quotient.mk z from he, Submodule.liftQ_apply,
          hright u c hc,
        smul_zero])
    ∘ₗ e
  let B := TensorProduct.lift b₂.flip
  have hB : ∀ u v, B (W (Finsupp.single u 1) ⊗ₜ W (Finsupp.single v 1)) =
      G.value lam mu (sortedLetters (u, v)) := fun u v => by
    simp [B, b₂, b₁, he, b]
  choose c hc using fun p => (d p).2
  let ok : List (I × ℕ) × List (I × ℕ) → Prop := fun p =>
    lam + R.lettersWeight (sortedLetters p) = mu
  let T : NegativeHalf.integralForm D ⊗[LaurentPolynomial ℤ] NegativeHalf.integralForm D :=
    ∑ p ∈ d.support with ok p, c p • W (Finsupp.single p.1 1) ⊗ₜ W (Finsupp.single p.2 1)
  have hT : T = 0 := by
    refine integralTensorInclusion_injective ?_
    obtain ⟨Φ, hΦ⟩ := R.exists_sortedRetraction lam
    have hval : ∀ p, ok p →
        Φ (R.toResidue lam mu (R.monomialValue lam mu (sortedLetters p)).1) =
          dividedWord D p.1 ⊗ₜ dividedWord D p.2 := fun p hp => by
      have hu : ∀ (σ : I → SignedIndex I) (w : List (I × ℕ)),
          expandDivided (w.map fun q => (σ q.1, q.2)) =
            (w.flatMap fun q => List.replicate q.2 q.1).map σ := fun σ w => by
        induction w with
        | nil => rfl
        | cons q w ih => simp [ih]
      rw [toResidue_monomialValue R hp, map_smul, sortedLetters, expandDivided_append,
        lowerLetters, upperLetters, hu neg, hu pos, hΦ, dividedWord_eq neg (fun _ => rfl) p.1,
        dividedWord_eq pos (fun _ => rfl) p.2, hu neg, hu pos,
        TensorProduct.smul_tmul_smul]
      simp [factorialInv, SignedIndex.index, Function.comp_def]
    have h0 : Φ (R.toResidue lam mu
        (R.monomialSum lam mu (Finsupp.mapDomain sortedLetters d)).1) = 0 := by simp [hd]
    rw [map_zero, ← h0]
    rw [monomialSum, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, Submodule.coe_sum, map_sum, T]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rw [integralTensorInclusion_smul, integralTensorInclusion_tmul, Function.comp_apply,
        SetLike.val_smul, Subring.smul_def, map_smul, map_smul, hval p hp, hc]
      simp [W, KLR.coe_wordsToForm]
    · simp [R.monomialValue_of_ne hp]
  have hval' : G.valueSum lam mu (Finsupp.mapDomain sortedLetters d) = B T := by
    rw [valueSum, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, Function.comp_apply, T, map_sum, map_smul, hB, hsmul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · exact congrArg (· • _) (Subtype.ext (hc p).symm)
    · simp [G.value_of_ne hp]
  rw [hval', hT, map_zero]

/-- The values vanish on the relations of `_A U̇`. -/
lemma ker_monomialSum_le (lam mu : X) :
    LinearMap.ker (R.monomialSum lam mu) ≤ LinearMap.ker (G.valueSum lam mu) := by
  intro x hx
  have hx' : x ∈ sortedSpan I ⊔ G.commonKernel lam mu := by
    rw [← Finsupp.sum_single x]
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem _ _ (G.single_mem_sup hG lam w mu)
  obtain ⟨_, ⟨d, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 hx'
  rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 hk.2, add_zero]
  rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 hk.1, add_zero] at hx
  exact G.valueSum_eq_zero_of_sorted hG d hx

/-- The value of an element of `1_μ (_A U̇) 1_λ`. -/
def mapForm (lam mu : X) : R.integralForm lam mu →ₗ[integralLaurent] (G.obj lam ⟶ G.obj mu) :=
  (LinearMap.ker (R.monomialSum lam mu)).liftQ (G.valueSum lam mu) (G.ker_monomialSum_le hG lam mu)
    ∘ₗ ((R.monomialSum lam mu).quotKerEquivOfSurjective
      (R.monomialSum_surjective lam mu)).symm.toLinearMap

lemma mapForm_monomialSum (lam mu : X) (c : DividedWordList I →₀ integralLaurent) :
    G.mapForm hG lam mu (R.monomialSum lam mu c) = G.valueSum lam mu c := by
  rw [mapForm, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ((R.monomialSum lam mu).quotKerEquivOfSurjective _).symm_apply_eq.2
      (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ c).symm, Submodule.liftQ_apply]

lemma mapForm_monomial {lam mu : X} (w : DividedWordList I) (h : lam + R.lettersWeight w = mu) :
    G.mapForm hG lam mu ⟨R.dividedMonomial w h, R.dividedMonomial_mem_integralForm w h⟩ =
      G.value lam mu w := by
  simpa [R.monomialValue_of_eq h] using G.mapForm_monomialSum hG lam mu (Finsupp.single w 1)

lemma mapForm_integralMul (lam ν mu : X) (g : R.integralForm ν mu) (f : R.integralForm lam ν) :
    G.mapForm hG lam mu (R.integralMul lam ν mu g f) =
      G.mapForm hG lam ν f ≫ G.mapForm hG ν mu g := by
  obtain ⟨c, rfl⟩ := R.monomialSum_surjective ν mu g
  obtain ⟨c', rfl⟩ := R.monomialSum_surjective lam ν f
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v t =>
    induction c' using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, Preadditive.add_comp]
    | single w t' =>
      simp only [monomialSum_single, map_smul, LinearMap.smul_apply, Linear.smul_comp,
        Linear.comp_smul]
      by_cases hw : lam + R.lettersWeight w = ν
      · have hval : ∀ {a b : X} (z : DividedWordList I),
            G.mapForm hG a b (R.monomialValue a b z) = G.value a b z := fun {a b} z => by
          simpa using G.mapForm_monomialSum hG a b (Finsupp.single z 1)
        rw [← R.monomialValue_append lam ν mu v w hw, hval, hval, hval,
          G.value_append lam ν w hw mu v, smul_comm]
      · simp [R.monomialValue_of_ne hw]

/-- The functor on `_A U̇` of a family that satisfies the relations. -/
def functor : IntegralIdempotentedQuantumGroup R ⥤ 𝒞 where
  obj lam := G.obj lam
  map {lam mu} f := G.mapForm hG lam mu f
  map_id (lam : X) := by
    show G.mapForm hG lam lam ⟨R.idempotent lam, R.idempotent_mem_integralForm lam⟩ = _
    have h := G.mapForm_monomial hG (lam := lam) (mu := lam) [] (by simp [lettersWeight])
    rw [G.value_nil] at h
    convert h using 3
    simp [dividedMonomial, idempotent]
  map_comp {lam ν mu} f g := G.mapForm_integralMul hG lam ν mu g f

lemma functor_additive : (G.functor hG).Additive where
  map_add {lam mu} _ _ := map_add (G.mapForm hG lam mu) _ _

lemma functor_linear [(G.functor hG).Additive] : (G.functor hG).Linear integralLaurent where
  map_smul {lam mu} f t := map_smul (G.mapForm hG lam mu) t f

/-- The functor sends a divided power to its value. -/
lemma functor_map_integralDividedPower (lam mu : X) (s : SignedIndex I) (r : ℕ)
    (h : lam + R.seqWeight (List.replicate r s) = mu) :
    (G.functor hG).map (X := lam) (Y := mu) (R.integralDividedPower s r h) =
      G.hom lam mu s r h :=
  (G.mapForm_monomial hG [(s, r)] (by simpa [lettersWeight] using h)).trans
    (G.value_single lam mu s r h)

end DividedFamily

end RootDatum

end Canon

end
