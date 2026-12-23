import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Enveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedEnveloping.Straightening
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedEnveloping.Triangular
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedPresentation
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Module

/-!
# The integral idempotented enveloping algebra by generators and relations

Values for the divided letters in a preadditive category that satisfy, on each half, the relations
of the algebra on divided powers and, between the halves, the rule for moving an `E_i^(a)` past an
`F_j^(b)` extend to an additive functor on the integral idempotented enveloping algebra, as soon as
the algebra on divided powers embeds in the positive part of the enveloping algebra: words with
all `F`s on the left span, and their only relations are those of the two halves.

## Main definitions

* `Canon.GeneralizedRootDatum.DividedFamily`: values for the divided letters.
* `Canon.GeneralizedRootDatum.DividedFamily.functor`: the functor.

## Main statements

* `Canon.GeneralizedRootDatum.DividedFamily.functor_map_envelopingDividedPower`: its values on
  the divided powers.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct nonZeroDivisors

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I}

namespace DividedPresentation

variable (C) in
/-- The product of a word of divided letters. -/
def letterWord : (List (I × ℕ) →₀ ℤ) →ₗ[ℤ] DividedPresentation C ℤ :=
  Finsupp.linearCombination ℤ fun w => (w.map fun p => x p.1 p.2).prod

@[simp] lemma letterWord_single (w : List (I × ℕ)) (t : ℤ) :
    letterWord C (Finsupp.single w t) = t • (w.map fun p => x p.1 p.2).prod :=
  Finsupp.linearCombination_single _ t w

lemma letterWord_surjective : Function.Surjective (letterWord C) := fun u => by
  have hu := (span_words (C := C) ℤ).ge (Submodule.mem_top (x := u))
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl⟩ := hu
    exact ⟨Finsupp.single w.1 1, by simp⟩
  | zero => exact ⟨0, map_zero _⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact ⟨a + b, map_add _ _ _⟩
  | smul r u _ hu =>
    obtain ⟨a, rfl⟩ := hu
    exact ⟨r • a, by rw [map_zsmul]; exact (int_smul_eq_zsmul _ r _).symm⟩

/-- Two copies of the algebra on divided powers embed in two of the enveloping algebra as soon as
one does. -/
lemma exists_tensorInclusion (h : Function.Injective (toEnveloping C)) :
    ∃ ι : DividedPresentation C ℤ ⊗[ℤ] DividedPresentation C ℤ →ₗ[ℤ]
        PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C,
      Function.Injective ι ∧ ∀ a b, ι (a ⊗ₜ b) = toEnveloping C a ⊗ₜ toEnveloping C b := by
  have : IsAddTorsionFree (PositiveEnvelopingAlgebra C) := IsAddTorsionFree.of_module_rat _
  have : Module.IsTorsionFree ℤ (DividedPresentation C ℤ) :=
    h.moduleIsTorsionFree _ (map_smul _)
  have := IsLocalization.tensorProduct_compatibleSMul ℤ⁰ ℚ (PositiveEnvelopingAlgebra C)
    (PositiveEnvelopingAlgebra C)
  let j : DividedPresentation C ℤ →ₗ[ℤ] PositiveEnvelopingAlgebra C :=
    (toEnveloping C).toAddMonoidHom.toIntLinearMap
  let e := TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (PositiveEnvelopingAlgebra C)
    (PositiveEnvelopingAlgebra C)
  refine ⟨e.symm.toLinearMap ∘ₗ TensorProduct.map j j, e.symm.injective.comp ?_, fun a b => rfl⟩
  rw [← LinearMap.rTensor_comp_lTensor]
  exact (Module.Flat.rTensor_preserves_injective_linearMap j h).comp
    (Module.Flat.lTensor_preserves_injective_linearMap j h)

end DividedPresentation

namespace GeneralizedRootDatum

open SignedIndex DividedPresentation
open RootDatum (DividedWordList upperLetters lowerLetters sortedLetters)

universe w w'

variable {X : Type*} [AddCommGroup X] (R : GeneralizedRootDatum C X)

/-- The weight of a word of divided letters. -/
abbrev lettersWeight (w : DividedWordList I) : X := R.seqWeight (expandDivided w)

open scoped Classical in
/-- The product of a word of divided powers in the form over `ℤ` of `1_μ U 1_λ`, zero if the
weights differ. -/
def monomialValue (lam mu : X) (w : DividedWordList I) : R.integralEnvelopingForm lam mu :=
  if h : lam + R.lettersWeight w = mu then
    ⟨R.envelopingMonomial w h, R.envelopingMonomial_mem w h⟩
  else 0

/-- A combination of words in the form over `ℤ` of `1_μ U 1_λ`. -/
def monomialSum (lam mu : X) :
    (DividedWordList I →₀ ℤ) →ₗ[ℤ] R.integralEnvelopingForm lam mu :=
  Finsupp.linearCombination _ (R.monomialValue lam mu)

lemma monomialValue_of_eq {lam mu : X} {w : DividedWordList I}
    (h : lam + R.lettersWeight w = mu) : R.monomialValue lam mu w =
      ⟨R.envelopingMonomial w h, R.envelopingMonomial_mem w h⟩ :=
  dif_pos h

lemma monomialValue_of_ne {lam mu : X} {w : DividedWordList I}
    (h : lam + R.lettersWeight w ≠ mu) : R.monomialValue lam mu w = 0 :=
  dif_neg h

@[simp] lemma monomialSum_single (lam mu : X) (w : DividedWordList I) (c : ℤ) :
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
      R.integralEnvelopingMul lam ν mu (R.monomialValue ν mu v) (R.monomialValue lam ν w) := by
  by_cases hv : ν + R.lettersWeight v = mu
  · have hvw : lam + R.lettersWeight (v ++ w) = mu := by
      rw [lettersWeight, expandDivided_append, seqWeight_append, ← hv, ← h]; abel
    rw [monomialValue_of_eq R hv, monomialValue_of_eq R h, monomialValue_of_eq R hvw]
    exact Subtype.ext (R.envelopingMul_envelopingMonomial hv h).symm
  · rw [monomialValue_of_ne R hv, monomialValue_of_ne R, map_zero, LinearMap.zero_apply]
    intro hvw
    refine hv ?_
    rw [← hvw, lettersWeight, lettersWeight, expandDivided_append, seqWeight_append, ← h,
      lettersWeight]
    abel

/-- An element of the form over `ℤ` in the quotient of all words. -/
def formResidue (lam mu : X) : R.integralEnvelopingForm lam mu →ₗ[ℤ]
    RationalWord I ⧸ R.envelopingRelationSpan lam :=
  ((Submodule.mapQ ((R.envelopingRelationSpan lam).comap (R.rationalWordSpan lam mu).subtype)
      (R.envelopingRelationSpan lam) (R.rationalWordSpan lam mu).subtype
      le_rfl).toAddMonoidHom.comp
    (R.integralEnvelopingForm lam mu).subtype.toAddMonoidHom).toIntLinearMap

lemma formResidue_injective (lam mu : X) : Function.Injective (R.formResidue lam mu) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨x, hx⟩ h => Subtype.ext ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  exact R.toEnvelopingHom_eq_zero.2 ((Submodule.Quotient.mk_eq_zero _).1 h)

/-- The inverse factorials of a word of divided letters. -/
def invFactorials (w : DividedWordList I) : ℚ :=
  (w.map fun p => ((p.2.factorial : ℕ) : ℚ)⁻¹).prod

lemma formResidue_monomialValue {lam mu : X} {w : DividedWordList I}
    (h : lam + R.lettersWeight w = mu) : R.formResidue lam mu (R.monomialValue lam mu w) =
      invFactorials w • Submodule.Quotient.mk (rationalWord (expandDivided w)) := by
  rw [monomialValue_of_eq R h]
  rfl

/-- Values in a category for the weights and the divided letters. -/
structure DividedFamily (𝒞 : Type w) [Category.{w'} 𝒞] where
  /-- The object of a weight. -/
  obj : X → 𝒞
  /-- The value of `e_s^(a) 1_λ`. -/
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

/-- The value of a combination of words. -/
def valueSum (lam mu : X) : (DividedWordList I →₀ ℤ) →ₗ[ℤ] (G.obj lam ⟶ G.obj mu) :=
  Finsupp.linearCombination _ (G.value lam mu)

@[simp] lemma valueSum_single (lam mu : X) (w : DividedWordList I) (c : ℤ) :
    G.valueSum lam mu (Finsupp.single w c) = c • G.value lam mu w :=
  Finsupp.linearCombination_single _ c w

/-- The relations: each half satisfies those of the algebra on divided powers, and an `E` moves
past an `F` by the rule of `U(g)`. -/
structure Respects : Prop where
  upper : ∀ c : List (I × ℕ) →₀ ℤ, letterWord C c = 0 → ∀ lam mu,
    c.sum (fun w t => t • G.value lam mu (upperLetters w)) = 0
  lower : ∀ c : List (I × ℕ) →₀ ℤ, letterWord C c = 0 → ∀ lam mu,
    c.sum (fun w t => t • G.value lam mu (lowerLetters w)) = 0
  straighten : ∀ (lam mu : X) (i j : I) (a b : ℕ),
    G.value lam mu [(pos i, a), (neg j, b)] = ∑ t ∈ Finset.range (a + 1),
      R.straighteningCoeff lam i j a b t • G.value lam mu [(neg j, b - t), (pos i, a - t)]

/-- The combinations that vanish both in the form over `ℤ` and in the values. -/
def commonKernel (lam mu : X) : Submodule ℤ (DividedWordList I →₀ ℤ) :=
  LinearMap.ker (R.monomialSum lam mu) ⊓ LinearMap.ker (G.valueSum lam mu)

variable (I) in
/-- The combinations of words with all `F`s on the left. -/
def sortedSpan : Submodule ℤ (DividedWordList I →₀ ℤ) :=
  LinearMap.range (Finsupp.lmapDomain ℤ ℤ (sortedLetters (I := I)))

lemma single_mem_sortedSpan (u : List (I × ℕ) × List (I × ℕ)) :
    Finsupp.single (sortedLetters u) 1 ∈ sortedSpan I :=
  ⟨Finsupp.single u 1, Finsupp.mapDomain_single⟩

lemma prefix_mem_commonKernel {lam mu : X} (v : DividedWordList I)
    {c : DividedWordList I →₀ ℤ} (hc : c ∈ G.commonKernel lam (mu - R.lettersWeight v)) :
    Finsupp.lmapDomain ℤ ℤ (v ++ ·) c ∈ G.commonKernel lam mu := by
  set ν := mu - R.lettersWeight v
  obtain ⟨h1, h2⟩ := hc
  have hM : R.monomialSum lam mu ∘ₗ Finsupp.lmapDomain ℤ ℤ (v ++ ·) =
      R.integralEnvelopingMul lam ν mu (R.monomialValue ν mu v) ∘ₗ R.monomialSum lam ν := by
    refine Finsupp.lhom_ext fun w t => ?_
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      monomialSum_single, map_smul]
    by_cases hw : lam + R.lettersWeight w = ν
    · rw [R.monomialValue_append lam ν mu v w hw]
    · rw [R.monomialValue_of_ne hw, map_zero, R.monomialValue_of_ne]
      intro h
      exact hw (by simp only [ν, ← h, lettersWeight, expandDivided_append, seqWeight_append]; abel)
  have hL : G.valueSum lam mu ∘ₗ Finsupp.lmapDomain ℤ ℤ (v ++ ·) =
      (Linear.rightComp ℤ _ (G.value ν mu v)) ∘ₗ G.valueSum lam ν := by
    refine Finsupp.lhom_ext fun w t => ?_
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      valueSum_single, Linear.rightComp_apply, Preadditive.zsmul_comp]
    by_cases hw : lam + R.lettersWeight w = ν
    · rw [G.value_append lam ν w hw]
    · rw [G.value_of_ne hw, Limits.zero_comp, G.value_of_ne]
      intro h
      exact hw (by simp only [ν, ← h, lettersWeight, expandDivided_append, seqWeight_append]; abel)
  refine ⟨?_, ?_⟩
  · show (R.monomialSum lam mu ∘ₗ Finsupp.lmapDomain ℤ ℤ (v ++ ·)) c = 0
    rw [hM, LinearMap.comp_apply, LinearMap.mem_ker.1 h1, map_zero]
  · show (G.valueSum lam mu ∘ₗ Finsupp.lmapDomain ℤ ℤ (v ++ ·)) c = 0
    rw [hL, LinearMap.comp_apply, LinearMap.mem_ker.1 h2, map_zero]

lemma suffix_mem_commonKernel {lam mu : X} (w : DividedWordList I)
    {c : DividedWordList I →₀ ℤ} (hc : c ∈ G.commonKernel (lam + R.lettersWeight w) mu) :
    Finsupp.lmapDomain ℤ ℤ (· ++ w) c ∈ G.commonKernel lam mu := by
  obtain ⟨h1, h2⟩ := hc
  have hM : R.monomialSum lam mu ∘ₗ Finsupp.lmapDomain ℤ ℤ (· ++ w) =
      (R.integralEnvelopingMul lam _ mu).flip (R.monomialValue lam _ w) ∘ₗ
        R.monomialSum (lam + R.lettersWeight w) mu :=
    Finsupp.lhom_ext fun v t => by simp [R.monomialValue_append lam _ mu v w rfl]
  have hL : G.valueSum lam mu ∘ₗ Finsupp.lmapDomain ℤ ℤ (· ++ w) =
      (Linear.leftComp ℤ _ (G.value lam (lam + R.lettersWeight w) w)) ∘ₗ G.valueSum _ mu :=
    Finsupp.lhom_ext fun v t => by simp [G.value_append lam _ w rfl]
  refine ⟨?_, ?_⟩
  · show (R.monomialSum lam mu ∘ₗ Finsupp.lmapDomain ℤ ℤ (· ++ w)) c = 0
    rw [hM, LinearMap.comp_apply, LinearMap.mem_ker.1 h1, map_zero]
  · show (G.valueSum lam mu ∘ₗ Finsupp.lmapDomain ℤ ℤ (· ++ w)) c = 0
    rw [hL, LinearMap.comp_apply, LinearMap.mem_ker.1 h2, map_zero]

lemma prefix_mem_sup {lam mu : X} (v : List (I × ℕ)) {c : DividedWordList I →₀ ℤ}
    (hc : c ∈ sortedSpan I ⊔ G.commonKernel lam (mu - R.lettersWeight (lowerLetters v))) :
    Finsupp.lmapDomain ℤ ℤ (lowerLetters v ++ ·) c ∈ sortedSpan I ⊔ G.commonKernel lam mu := by
  obtain ⟨_, ⟨d, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right (G.prefix_mem_commonKernel _ hk))
  refine ⟨Finsupp.lmapDomain ℤ ℤ (fun u => (v ++ u.1, u.2)) d, ?_⟩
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
  have hterm : ∀ t, t ≤ b ∧ (i = j ∨ t = 0) ∨ R.straighteningCoeff lam i j a b t = 0 := fun t => by
    unfold straighteningCoeff
    split_ifs <;> simp_all
  have hweight : ∀ t ≤ a, t ≤ b → (i = j ∨ t = 0) →
      R.lettersWeight [(pos i, a), (neg j, b)] =
        R.lettersWeight [(neg j, b - t), (pos i, a - t)] := fun t hta htb hij => by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hta
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le htb
    rcases hij with rfl | rfl
    · simp [lettersWeight, seqWeight, add_smul]; abel
    · simp [lettersWeight, seqWeight]; abel
  refine ⟨?_, ?_⟩
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sum, map_smul, monomialSum_single,
      one_smul, sub_eq_zero]
    by_cases h : lam + R.lettersWeight [(pos i, a), (neg j, b)] = mu
    · refine R.formResidue_injective lam mu ?_
      rw [formResidue_monomialValue R h, map_sum,
        show invFactorials [(pos i, a), (neg j, b)] = (a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹ by
          simp [invFactorials],
        residue_straighten]
      refine Finset.sum_congr rfl fun t ht => ?_
      rcases hterm t with ⟨htb, hij⟩ | h0
      · have hw : lam + R.lettersWeight [(neg j, b - t), (pos i, a - t)] = mu := by
          rw [← hweight t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)) htb hij, h]
        rw [map_zsmul, formResidue_monomialValue R hw, Int.cast_smul_eq_zsmul]
        simp [invFactorials]
      · simp [h0]
    · rw [R.monomialValue_of_ne h]
      refine (Finset.sum_eq_zero fun t ht => ?_).symm
      rcases hterm t with ⟨htb, hij⟩ | h0
      · rw [R.monomialValue_of_ne, smul_zero]
        rwa [← hweight t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)) htb hij]
      · simp [h0]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sum, map_smul, valueSum_single,
      one_smul, sub_eq_zero]
    exact hG.straighten lam mu i j a b

/-- An `E` in front of a sorted word straightens. -/
lemma pos_cons_mem (u v : List (I × ℕ)) : ∀ (lam mu : X) (i : I) (a : ℕ),
    Finsupp.single ((pos i, a) :: sortedLetters (u, v)) (1 : ℤ) ∈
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
    Finsupp.single w (1 : ℤ) ∈ sortedSpan I ⊔ G.commonKernel lam mu
  | [], _ => Submodule.mem_sup_left (single_mem_sortedSpan ([], []))
  | (neg j, b) :: w, mu => by
    simpa [Finsupp.lmapDomain_apply, lowerLetters] using
      G.prefix_mem_sup (mu := mu) [(j, b)] (single_mem_sup lam w _)
  | (pos i, a) :: w, mu => by
    obtain ⟨_, ⟨d, rfl⟩, k, hk, e⟩ :=
      Submodule.mem_sup.1 (single_mem_sup lam w (mu - R.lettersWeight [(pos i, a)]))
    have h := congrArg (Finsupp.lmapDomain ℤ ℤ ([(pos i, a)] ++ ·)) e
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
lemma toEnveloping_letters (σ : I → SignedIndex I) (w : List (I × ℕ)) :
    toEnveloping C (w.map fun p => x p.1 p.2).prod =
      invFactorials (w.map fun p => (σ p.1, p.2)) •
        ((w.flatMap fun q => List.replicate q.2 q.1).map PositiveEnvelopingAlgebra.e).prod := by
  induction w with
  | nil => simp [invFactorials]
  | cons p w ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
      List.prod_append, map_mul, toEnveloping_x, ih, PositiveEnvelopingAlgebra.dividedPower,
      invFactorials, List.map_replicate, List.prod_replicate, smul_mul_smul_comm]

/-- A combination of sorted words that vanishes in the form over `ℤ` has value zero. -/
lemma valueSum_eq_zero_of_sorted (hinj : Function.Injective (toEnveloping C)) {lam mu : X}
    (d : List (I × ℕ) × List (I × ℕ) →₀ ℤ)
    (hd : R.monomialSum lam mu (Finsupp.mapDomain sortedLetters d) = 0) :
    G.valueSum lam mu (Finsupp.mapDomain sortedLetters d) = 0 := by
  classical
  let W := letterWord C
  -- the bilinear map of the values of sorted words
  let b : (List (I × ℕ) →₀ ℤ) →ₗ[ℤ] (List (I × ℕ) →₀ ℤ) →ₗ[ℤ] (G.obj lam ⟶ G.obj mu) :=
    Finsupp.linearCombination _ fun u =>
      Finsupp.linearCombination _ fun v => G.value lam mu (sortedLetters (u, v))
  have hleft : ∀ c v, W c = 0 → b c (Finsupp.single v 1) = 0 := fun c v hc => by
    have hb : b c (Finsupp.single v 1) = c.sum fun u t =>
        t • G.value lam mu (sortedLetters (u, v)) := by
      simp [b, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hb]
    simp only [sortedLetters, G.value_append lam _ (upperLetters v) rfl, ← Preadditive.comp_zsmul]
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
    simp only [Finsupp.linearCombination_apply, hv, ← Preadditive.zsmul_comp]
    rw [Finsupp.sum, ← Preadditive.sum_comp]
    exact (congrArg (· ≫ _) (hG.upper c hc lam ν)).trans Limits.zero_comp
  let e := (W.quotKerEquivOfSurjective letterWord_surjective).symm.toLinearMap
  have he : ∀ c, e (W c) = Submodule.Quotient.mk c := fun c =>
    (W.quotKerEquivOfSurjective letterWord_surjective).symm_apply_eq.2 rfl
  let b₁ := (LinearMap.ker W).liftQ b (fun c hc => by
    refine LinearMap.mem_ker.2 (Finsupp.lhom_ext fun v t => ?_)
    rw [← Finsupp.smul_single_one, map_smul, hleft c v hc, smul_zero]
    rfl) ∘ₗ e
  let b₂ := (LinearMap.ker W).liftQ b₁.flip (fun c hc => by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun x => ?_)
    obtain ⟨d', rfl⟩ := letterWord_surjective x
    simp only [LinearMap.flip_apply, LinearMap.zero_apply, b₁, LinearMap.comp_apply]
    induction d' using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single u t =>
      rw [← Finsupp.smul_single_one]
      simp only [map_smul, LinearMap.smul_apply,
        show ∀ z, e (letterWord C z) = Submodule.Quotient.mk z from he, Submodule.liftQ_apply,
        hright u c hc, smul_zero]) ∘ₗ e
  let B := TensorProduct.lift b₂.flip
  have hB : ∀ u v, B (W (Finsupp.single u 1) ⊗ₜ W (Finsupp.single v 1)) =
      G.value lam mu (sortedLetters (u, v)) := fun u v => by
    simp [B, b₂, b₁, he, b]
  obtain ⟨ι, hι, hι'⟩ := exists_tensorInclusion hinj
  obtain ⟨Φ, hΦ⟩ := R.exists_sortedRetraction lam
  let pair : List (I × ℕ) × List (I × ℕ) → DividedPresentation C ℤ ⊗[ℤ] DividedPresentation C ℤ :=
    fun p => if lam + R.lettersWeight (sortedLetters p) = mu then
      W (Finsupp.single p.1 1) ⊗ₜ W (Finsupp.single p.2 1) else 0
  have hT : Finsupp.linearCombination ℤ pair d = 0 := by
    refine hι ?_
    have hval : ∀ p, ι (pair p) =
        Φ (R.formResidue lam mu (R.monomialValue lam mu (sortedLetters p))) := fun p => by
      by_cases hp : lam + R.lettersWeight (sortedLetters p) = mu
      · have hu : ∀ (σ : I → SignedIndex I) (w : List (I × ℕ)),
            expandDivided (w.map fun q => (σ q.1, q.2)) =
              (w.flatMap fun q => List.replicate q.2 q.1).map σ := fun σ w => by
          induction w with
          | nil => rfl
          | cons q w ih => simp [ih]
        simp only [pair, if_pos hp, hι', W, letterWord_single, one_smul]
        rw [toEnveloping_letters neg p.1, toEnveloping_letters pos p.2,
          formResidue_monomialValue R hp, map_smul, sortedLetters, expandDivided_append,
          lowerLetters, upperLetters, hu neg, hu pos, hΦ, TensorProduct.smul_tmul_smul]
        simp [invFactorials]
      · simp [pair, hp, R.monomialValue_of_ne hp]
    rw [map_zero, Finsupp.apply_linearCombination ℤ ι pair d]
    have h0 : Φ (R.formResidue lam mu
        (R.monomialSum lam mu (Finsupp.mapDomain sortedLetters d))) = 0 := by simp [hd]
    rw [← h0, monomialSum, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, map_sum, map_zsmul, Function.comp_apply, hval]
  have hval' : G.valueSum lam mu (Finsupp.mapDomain sortedLetters d) =
      B (Finsupp.linearCombination ℤ pair d) := by
    refine Eq.trans ?_ (Finsupp.apply_linearCombination ℤ B pair d).symm
    rw [valueSum, Finsupp.linearCombination_mapDomain]
    refine DFunLike.congr_fun (congrArg _ (funext fun p => ?_)) d
    by_cases hp : lam + R.lettersWeight (sortedLetters p) = mu
    · simp only [Function.comp_apply, pair, if_pos hp, hB]
    · simp [pair, hp, G.value_of_ne hp]
  rw [hval', hT, map_zero]

variable (hinj : Function.Injective (toEnveloping C))
include hinj

/-- The values vanish on the relations of the form over `ℤ`. -/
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
  exact G.valueSum_eq_zero_of_sorted hG hinj d hx

/-- The value of an element of the form over `ℤ` of `1_μ U 1_λ`. -/
def mapForm (lam mu : X) : R.integralEnvelopingForm lam mu →ₗ[ℤ] (G.obj lam ⟶ G.obj mu) :=
  (LinearMap.ker (R.monomialSum lam mu)).liftQ (G.valueSum lam mu)
      (G.ker_monomialSum_le hG hinj lam mu)
    ∘ₗ ((R.monomialSum lam mu).quotKerEquivOfSurjective
      (R.monomialSum_surjective lam mu)).symm.toLinearMap

lemma mapForm_monomialSum (lam mu : X) (c : DividedWordList I →₀ ℤ) :
    G.mapForm hG hinj lam mu (R.monomialSum lam mu c) = G.valueSum lam mu c := by
  rw [mapForm, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ((R.monomialSum lam mu).quotKerEquivOfSurjective _).symm_apply_eq.2
      (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ c).symm, Submodule.liftQ_apply]

lemma mapForm_monomial {lam mu : X} (w : DividedWordList I) (h : lam + R.lettersWeight w = mu) :
    G.mapForm hG hinj lam mu ⟨R.envelopingMonomial w h, R.envelopingMonomial_mem w h⟩ =
      G.value lam mu w := by
  simpa [R.monomialValue_of_eq h] using
    G.mapForm_monomialSum hG hinj lam mu (Finsupp.single w 1)

lemma mapForm_integralEnvelopingMul (lam ν mu : X) (g : R.integralEnvelopingForm ν mu)
    (f : R.integralEnvelopingForm lam ν) :
    G.mapForm hG hinj lam mu (R.integralEnvelopingMul lam ν mu g f) =
      G.mapForm hG hinj lam ν f ≫ G.mapForm hG hinj ν mu g := by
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
      simp only [monomialSum_single, map_zsmul, LinearMap.smul_apply, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul]
      by_cases hw : lam + R.lettersWeight w = ν
      · have hval : ∀ {a b : X} (z : DividedWordList I),
            G.mapForm hG hinj a b (R.monomialValue a b z) = G.value a b z := fun {a b} z => by
          simpa using G.mapForm_monomialSum hG hinj a b (Finsupp.single z 1)
        rw [← R.monomialValue_append lam ν mu v w hw, hval, hval, hval,
          G.value_append lam ν w hw mu v, smul_comm]
      · simp [R.monomialValue_of_ne hw]

/-- The functor on the integral idempotented enveloping algebra of a family that satisfies the
relations. -/
def functor : IntegralIdempotentedEnvelopingAlgebra R ⥤ 𝒞 where
  obj lam := G.obj lam
  map {lam mu} f := G.mapForm hG hinj lam mu f
  map_id (lam : X) := by
    show G.mapForm hG hinj lam lam
      ⟨R.envelopingMonomial [] (by simp), R.envelopingMonomial_mem _ _⟩ = _
    exact (G.mapForm_monomial hG hinj [] (by simp [lettersWeight])).trans (G.value_nil lam)
  map_comp {lam ν mu} f g := G.mapForm_integralEnvelopingMul hG hinj lam ν mu g f

lemma functor_additive : (G.functor hG hinj).Additive where
  map_add {lam mu} _ _ := map_add (G.mapForm hG hinj lam mu) _ _

/-- The functor takes the given values on the divided powers. -/
theorem functor_map_envelopingDividedPower {lam mu : X} (s : SignedIndex I) (a : ℕ)
    (h : lam + R.seqWeight (List.replicate a s) = mu) :
    (G.functor hG hinj).map (X := lam) (Y := mu) (R.envelopingDividedPower s a h) =
      G.hom lam mu s a h := by
  have h' : lam + R.lettersWeight [(s, a)] = mu := by simpa [lettersWeight] using h
  exact (G.mapForm_monomial hG hinj [(s, a)] h').trans (G.value_single lam mu s a h)

end DividedFamily

end GeneralizedRootDatum

end Canon

end
