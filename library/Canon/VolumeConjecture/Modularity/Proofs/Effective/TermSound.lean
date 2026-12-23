import Canon.VolumeConjecture.Modularity.Proofs.Effective.PackedDigits

/-!
# The symbols in the evaluation of a compiled plane

The sweep over the symbols carries totals, a constant and packed coefficients of the displacement
from the centre of the box.  Each step chooses an affine bound of one height by the interval of its
argument and adds it, or on the real line a constant where the argument crosses an integer; so the
totals stay above the sum of the parts of the symbols.

## Main results

* `PlaneProgram.addTerm_adds`, `PlaneProgram.addReal_adds`: one symbol.
* `PlaneProgram.scanTerms_adds`: all symbols.
-/

open Finset VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

/-! ### The height in grid units -/

/-- The height is even in the imaginary part. -/
theorem scaledHeight_abs {A : ℝ} (h₀ : 0 ≤ A) (h₁ : A ≤ 256) (B : ℝ) :
    scaledHeight A |B| = scaledHeight A B := by
  rcases le_total 0 B with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, scaledHeight, neg_div,
      termHeight_neg ⟨by positivity, by linarith⟩, scaledHeight]

/-- The height changes sign under the reflection at `128`. -/
theorem scaledHeight_reflect {A : ℝ} (h₀ : 0 ≤ A) (h₁ : A ≤ 256) (B : ℝ) :
    scaledHeight (256 - A) B = -scaledHeight A B := by
  rw [scaledHeight, sub_div, div_self (by norm_num : (256 : ℝ) ≠ 0),
    termHeight_one_sub ⟨by positivity, by linarith⟩, scaledHeight, neg_mul]

/-- On the real line the height has period `256`. -/
theorem scaledHeight_add_int (A : ℝ) (k : ℤ) :
    scaledHeight (A + 256 * k) 0 = scaledHeight A 0 := by
  simp only [scaledHeight, zero_div, termHeight_zero_right]
  rw [show π * ((A + 256 * k) / 256) = π * (A / 256) + k * π by ring]
  exact congrArg (· / π * 2 ^ 46)
    ((Function.Periodic.int_mul Hyperbolic.lobachevsky_add_pi k) (π * (A / 256)))

/-- On the real line the height is odd. -/
theorem scaledHeight_neg_left (A : ℝ) : scaledHeight (-A) 0 = -scaledHeight A 0 := by
  simp only [scaledHeight, zero_div, termHeight_zero_right, neg_div, mul_neg]
  rw [show Canon.lobachevsky (-(π * (A / 256))) = -Canon.lobachevsky (π * (A / 256)) from
    Hyperbolic.lobachevsky_neg _, neg_div, neg_mul]

namespace PlaneProgram

variable {n : ℕ}

/-! ### The totals -/

/-- The bound that the totals state at the displacement `E` from the centre. -/
noncomputable def totalAt (E : Fin n → ℝ) (tP tN : ℕ) (cP cN : Fin n → ℕ) : ℝ :=
  (tP : ℝ) - tN + ∑ i, ((cP i : ℝ) - cN i) * E i

/-- The continuation passes on totals that exceed the given ones by at least `F`, their digits
grown by at most `N`. -/
def Adds (E : Fin n → ℝ) (F : ℝ) (N tP tN : ℕ) (cP cN : Fin n → ℕ) (k : TermCont) : Prop :=
  ∃ tP' tN' cP' cN', k tP' tN' (packWide cP') (packWide cN') = true ∧
    (∀ i, cP' i ≤ cP i + N ∧ cN' i ≤ cN i + N) ∧
    F ≤ totalAt E tP' tN' cP' cN' - totalAt E tP tN cP cN

/-- The constants of a symbol hold small coefficients `c` of the argument and `e` of the height. -/
structure Packs (T : TermData) (c e : Fin n → ℤ) : Prop where
  /-- The positive parts of the argument. -/
  argPos : T.argPos = packWide fun i => (c i).toNat
  /-- The negative parts of the argument. -/
  argNeg : T.argNeg = packWide fun i => (-c i).toNat
  /-- The positive parts of the height. -/
  dirPos : T.dirPos = packWide fun i => (e i).toNat
  /-- The negative parts of the height. -/
  dirNeg : T.dirNeg = packWide fun i => (-e i).toNat
  /-- The coefficients are small. -/
  small : ∀ i, (c i).natAbs ≤ 2 ^ 20 ∧ (e i).natAbs ≤ 2 ^ 20

/-- The sign of a Boolean. -/
noncomputable def boolSign (b : Bool) : ℝ := cond b 1 (-1)

/-- The linear form with the given coefficients at the displacement. -/
noncomputable def formAt (c : Fin n → ℤ) (E : Fin n → ℝ) : ℝ := ∑ i, (c i : ℝ) * E i

theorem cast_toNat_sub (z : ℤ) : (z : ℝ) = ((z.toNat : ℕ) : ℝ) - ((-z).toNat : ℕ) := by
  exact_mod_cast (Int.toNat_sub_toNat_neg z).symm

theorem addSigned_packWide (a : Fin n → ℕ) (u v : ℕ) (f g : Fin n → ℕ) :
    addSigned (packWide a) u v (packWide f) (packWide g) =
      packWide fun i => a i + (u * f i + v * g i) := by
  simp only [addSigned, Nat.add_eq, Nat.mul_eq, mul_packWide, ← packWide_add]

variable {T : TermData} {c e : Fin n → ℤ} {E : Fin n → ℝ} {F : ℝ}
  {tP tN : ℕ} {cP cN : Fin n → ℕ} {k : TermCont}

theorem adds_of_increments (hT : Packs T c e) {u v mP mN sP sN : ℕ}
    (hsmall : mP + mN + (sP + sN) ≤ 2 ^ 70)
    (hF : F ≤ (u : ℝ) - v + (((mP : ℝ) - mN) * formAt c E + ((sP : ℝ) - sN) * formAt e E))
    (h : k (tP + u) (tN + v)
      (addSigned (addSigned (packWide cP) mP mN T.argPos T.argNeg) sP sN T.dirPos T.dirNeg)
      (addSigned (addSigned (packWide cN) mN mP T.argPos T.argNeg) sN sP T.dirPos T.dirNeg) =
        true) :
    Adds E F (2 ^ 90) tP tN cP cN k := by
  rw [hT.argPos, hT.argNeg, hT.dirPos, hT.dirNeg, addSigned_packWide, addSigned_packWide,
    addSigned_packWide, addSigned_packWide] at h
  refine ⟨_, _, _, _, h, fun i => ?_, hF.trans (le_of_eq ?_)⟩
  · have hc := (hT.small i).1
    have he := (hT.small i).2
    have key : ∀ a b : ℕ, ∀ z : ℤ, z.natAbs ≤ 2 ^ 20 →
        a * z.toNat + b * (-z).toNat ≤ (a + b) * 2 ^ 20 := fun a b z hz => by
      rw [add_mul]
      exact add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    have := key mP mN _ hc
    have := key mN mP _ hc
    have := key sP sN _ he
    have := key sN sP _ he
    have := Nat.mul_le_mul_right (2 ^ 20) hsmall
    constructor <;> linarith
  · simp only [totalAt, formAt, Nat.cast_add, Nat.cast_mul, cast_toNat_sub, mul_sum,
      ← sum_add_distrib]
    rw [add_sub_add_comm, add_sub_add_comm, ← sum_sub_distrib]
    · congr 1
      · ring
      · exact sum_congr rfl fun i _ => by ring

theorem addLine_adds (hT : Packs T c e) {positive flip up : Bool} {θref gP gN mP mN θ : ℕ}
    (hF : F ≤ T.weight * (boolSign positive * ((gP : ℝ) + θref - gN +
      ((mP : ℝ) - mN) * (boolSign (!flip) * formAt c E) +
      θ * (boolSign up * formAt e E))))
    (h : addLine T positive flip up θref tP tN (packWide cP) (packWide cN) k gP gN mP mN θ = true) :
    Adds E F (2 ^ 90) tP tN cP cN k := by
  simp only [addLine, natForce_eq] at h
  rcases hg : Nat.ble (Nat.add (Nat.add (Nat.mul T.weight mP) (Nat.mul T.weight mN))
      (Nat.mul T.weight θ)) 1180591620717411303424 with _ | _ <;> rw [hg] at h
  · simp at h
  have hg' : T.weight * mP + T.weight * mN + T.weight * θ ≤ 2 ^ 70 := Nat.le_of_ble_eq_true hg
  cases positive <;> cases flip <;> cases up <;>
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel, Nat.sub_self, Nat.sub_zero, boolSign, Bool.not_false, Bool.not_true,
      cond_true, cond_false] at h hF <;>
    refine adds_of_increments hT (by omega) (hF.trans (le_of_eq ?_)) h <;> push_cast <;> ring

/-- The part of one symbol: the height on the oriented argument, on the real line beyond `128` for
the majorant. -/
noncomputable def termTarget (major positive : Bool) (A B : ℝ) : ℝ :=
  scaledHeight (cond positive A (256 - A))
    (if major = true ∧ 128 < cond positive A (256 - A) then 0 else B)

theorem termTarget_reflect (major positive : Bool) (A B : ℝ) :
    termTarget major (!positive) (256 - A) B = termTarget major positive A B := by
  cases positive <;> simp [termTarget]

theorem addSide_adds (hT : Packs T c e) {positive flip up exact major : Bool}
    {p q aPos aNeg a off y₁ y₂ : ℕ} {A B : ℝ} (hA : (p : ℝ) ≤ A) (hA' : A ≤ q) (hq : q ≤ 128)
    (hmid : A = (aPos : ℝ) - aNeg + boolSign (!flip) * formAt c E)
    (hB₁ : (y₁ : ℝ) ≤ |B|) (hB₂ : |B| ≤ y₂) (hy₂ : y₂ ≤ 655360)
    (hex : exact = true → y₁ + off ≤ a ∧ (a : ℝ) - off + boolSign up * formAt e E ≤ |B| ∧
      |B| ≤ a + off + boolSign up * formAt e E)
    (h : addSide T positive flip up exact major p q aPos aNeg a off y₁ y₂ tP tN (packWide cP)
      (packWide cN) k = true) :
    Adds E (T.weight * termTarget major positive A B) (2 ^ 90) tP tN cP cN k := by
  have hA₀ : 0 ≤ A := (Nat.cast_nonneg p).trans hA
  have hq' : (q : ℝ) ≤ 128 := Nat.cast_le_ofNat.2 hq
  cases positive <;> simp only [addSide] at h
  · obtain ⟨gP, gN, mP, mN, θ, he, hθ, hb⟩ := lowerLine_spec (p := p) (aPos := aPos)
      (aNeg := aNeg) (y₁ := y₁) (y₂ := y₂) hq (!major && exact) fun gP gN mP mN θ =>
        addLine T false flip up (Nat.mul θ (Nat.sub (Nat.sub a off) y₁)) tP tN (packWide cP)
          (packWide cN) k gP gN mP mN θ
    rw [he] at h
    refine addLine_adds hT (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h
    simp only [termTarget, cond_false]
    rw [scaledHeight_reflect hA₀ (by linarith), ← scaledHeight_abs hA₀ (by linarith)]
    set B' := if major = true ∧ 128 < 256 - A then 0 else B
    have hb' := hb A |B'| hA hA' (abs_nonneg _) <| by
      cases major
      · exact Or.inr (by simp [B', hB₁, hB₂])
      · exact Or.inl (by simp)
    rw [← scaledHeight, show A - ((aPos : ℝ) - aNeg) = boolSign (!flip) * formAt c E by
      rw [hmid]; ring] at hb'
    have hθ' : (θ : ℝ) * ((Nat.sub (Nat.sub a off) y₁ : ℕ) : ℝ) +
        θ * (boolSign up * formAt e E) ≤ θ * (|B'| - y₁) := by
      rcases Nat.eq_zero_or_pos θ with h0 | h0
      · simp [h0]
      obtain ⟨hmaj, hex'⟩ : major = false ∧ exact = true := by
        cases major <;> cases exact <;>
          first | exact ⟨rfl, rfl⟩ | exact absurd (hθ rfl) (by omega)
      obtain ⟨h1, h2, -⟩ := hex hex'
      rw [Nat.sub_eq, Nat.sub_eq, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg θ)
      simp only [B', hmaj, Bool.false_eq_true, false_and, if_false]
      linarith
    simp only [Nat.mul_eq, Nat.cast_mul, show boolSign false = -1 from rfl]
    linarith
  · obtain ⟨gP, gN, mP, mN, θ, he, hθ, hb⟩ := upperLine_spec (p := p) (aPos := aPos)
      (aNeg := aNeg) (y₁ := y₁) hq hy₂ (exact && Nat.blt y₁ y₂) fun gP gN mP mN θ =>
        addLine T true flip up (Nat.mul θ (Nat.sub (Nat.add a off) y₁)) tP tN (packWide cP)
          (packWide cN) k gP gN mP mN θ
    rw [he] at h
    refine addLine_adds hT (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h
    simp only [termTarget, cond_true]
    rw [if_neg (fun hh => absurd hh.2 (by linarith)), ← scaledHeight_abs hA₀ (by linarith)]
    have hb' := hb A |B| hA hA' hB₁ hB₂
    rw [← scaledHeight, show A - ((aPos : ℝ) - aNeg) = boolSign (!flip) * formAt c E by
      rw [hmid]; ring] at hb'
    have hθ' : (θ : ℝ) * (|B| - y₁) ≤ θ * ((Nat.sub (Nat.add a off) y₁ : ℕ) : ℝ) +
        θ * (boolSign up * formAt e E) := by
      rcases Nat.eq_zero_or_pos θ with h0 | h0
      · simp [h0]
      have hex' : exact = true := by
        cases exact
        · exact absurd (hθ rfl) (by omega)
        · rfl
      obtain ⟨-, -, h2⟩ := hex hex'
      have e1 := le_cast_sub (a + off) y₁
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg θ)
      simp only [Nat.sub_eq, Nat.add_eq]
      push_cast at e1
      linarith
    simp only [Nat.mul_eq, Nat.cast_mul, show boolSign true = 1 from rfl, one_mul]
    linarith

theorem addRange_adds (hT : Packs T c e) {up exact major : Bool}
    {p q midP midN a off y₁ y₂ : ℕ} {A B : ℝ} (hA : (p : ℝ) ≤ A) (hA' : A ≤ q) (hq : q ≤ 256)
    (hmid : A = (midP : ℝ) - midN + formAt c E)
    (hB₁ : (y₁ : ℝ) ≤ |B|) (hB₂ : |B| ≤ y₂) (hy₂ : y₂ ≤ 655360)
    (hex : exact = true → y₁ + off ≤ a ∧ (a : ℝ) - off + boolSign up * formAt e E ≤ |B| ∧
      |B| ≤ a + off + boolSign up * formAt e E)
    (h : addRange T up exact major p q midP midN a off y₁ y₂ tP tN (packWide cP) (packWide cN) k =
      true) :
    Adds E (T.weight * termTarget major T.positive A B) (2 ^ 90) tP tN cP cN k := by
  have hA₀ : 0 ≤ A := (Nat.cast_nonneg p).trans hA
  have hpq : p ≤ q := Nat.cast_le.1 (hA.trans hA')
  have hsub : ∀ r : ℕ, r ≤ 256 → ((Nat.sub 256 r : ℕ) : ℝ) = 256 - r := fun r hr => by
    rw [Nat.sub_eq, Nat.cast_sub hr]; norm_num
  have hflip : 256 - A = ((Nat.add 256 midN : ℕ) : ℝ) - midP + boolSign (!true) * formAt c E := by
    simp only [Nat.add_eq, Nat.cast_add, Nat.cast_ofNat, boolSign, Bool.not_true, cond_false, hmid]
    ring
  have hnf : A = (midP : ℝ) - midN + boolSign (!false) * formAt c E := by
    simp [boolSign, hmid]
  simp only [addRange] at h
  rcases h128 : Nat.ble q 128 with _ | _ <;> rw [h128] at h <;> simp only [] at h
  swap
  · exact addSide_adds hT hA hA' (Nat.le_of_ble_eq_true h128) hnf hB₁ hB₂ hy₂ hex h
  have h128' : 128 < q := by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (not_lt.1 hc)] at h128
    cases h128
  rcases hp : Nat.ble 128 p with _ | _ <;> rw [hp] at h <;> simp only [] at h
  swap
  · rw [← termTarget_reflect]
    refine addSide_adds hT ?_ ?_ ?_ hflip hB₁ hB₂ hy₂ hex h
    · rw [hsub q hq]; linarith
    · rw [hsub p (hpq.trans hq)]; linarith
    · have := Nat.le_of_ble_eq_true hp
      simp only [Nat.sub_eq]; omega
  have hp' : p < 128 := by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (not_lt.1 hc)] at hp
    cases hp
  set y₁' := (Bool.rec y₁ 0 major : ℕ) with hy
  have hmiddle : ∀ {flip : Bool} {p' q' u v : ℕ} {A' : ℝ}, p' < 128 → 128 < q' → q' ≤ 256 →
      (p' : ℝ) ≤ A' → A' ≤ q' → 0 ≤ A' → A' ≤ 256 →
      A' = (u : ℝ) - v + boolSign (!flip) * formAt c E →
      addMiddle T flip p' q' u v y₁' y₂ tP tN (packWide cP) (packWide cN) k = true →
      Adds E (T.weight * scaledHeight A' (if major = true ∧ 128 < A' then 0 else B))
        (2 ^ 90) tP tN cP cN k := by
    intro flip p' q' u v A' h₁ h₂ h₃ hA₁ hA₂ hA₃ hA₄ hm h
    obtain ⟨gP, gN, mP, mN, he, hb⟩ := middleLine_spec (aPos := u) (aNeg := v) (y₁ := y₁')
      h₁ h₂ h₃ hy₂ (addLine T true flip true 0 tP tN (packWide cP) (packWide cN) k)
    rw [addMiddle, he] at h
    refine addLine_adds hT (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h
    rw [← scaledHeight_abs hA₃ hA₄]
    refine (hb A' _ hA₁ hA₂ ?_ ?_).trans (le_of_eq ?_)
    · cases major
      · simpa [hy] using hB₁
      · simp [hy, abs_nonneg]
    · split_ifs
      · simp
      · exact hB₂
    · simp only [boolSign, cond_true, Nat.cast_zero, hm]; ring
  rcases hpos : T.positive with _ | _ <;> rw [hpos] at h <;> simp only [] at h
  · have := hmiddle (show Nat.sub 256 q < 128 by simp only [Nat.sub_eq]; omega)
      (show 128 < Nat.sub 256 p by simp only [Nat.sub_eq]; omega) (Nat.sub_le _ _)
      (by rw [hsub q hq]; linarith) (by rw [hsub p (hpq.trans hq)]; linarith)
      (by have : (q : ℝ) ≤ 256 := Nat.cast_le_ofNat.2 hq; linarith) (by linarith) hflip h
    simpa [termTarget] using this
  · have := hmiddle hp' h128' hq hA hA' hA₀
      (hA'.trans (Nat.cast_le_ofNat.2 hq)) hnf h
    simpa [termTarget] using this

/-- The part of one symbol on a box and a plane. -/
theorem addTerm_adds (hT : Packs T c e) {major : Bool}
    {loP loN hiP hiN midP midN yP yN yHi yOff : ℕ} {A B : ℝ}
    (hlo : (T.lo : ℝ) ≤ A) (hhi : A ≤ T.hi) (hA : (loP : ℝ) - loN ≤ A)
    (hA' : A ≤ (hiP : ℝ) - hiN) (hmid : A = (midP : ℝ) - midN + formAt c E)
    (hform : |formAt e E| ≤ yHi) {o : ℝ} (ho : 0 ≤ o) (ho' : o ≤ yOff)
    (hB : B = (yP : ℝ) - yN + o + formAt e E)
    (h : addTerm T major loP loN hiP hiN midP midN yP yN yHi yOff tP tN (packWide cP)
      (packWide cN) k = true) :
    Adds E (T.weight * termTarget major T.positive A B) (2 ^ 90) tP tN cP cN k ∧
      (T.weight = 0 ∨ A ≤ 256) := by
  simp only [addTerm, natForce_eq, natMax_eq, natMin_eq, Nat.sub_eq, Nat.add_eq] at h
  set p := max T.lo (loP - loN)
  set q := min T.hi (hiP - hiN)
  set a := yP - yN + (yN - yP)
  have hA₀ : 0 ≤ A := (Nat.cast_nonneg T.lo).trans hlo
  have hh : hiN ≤ hiP := Nat.cast_le.1 (show (hiN : ℝ) ≤ hiP by linarith)
  have hp : (p : ℝ) ≤ A := by
    rw [Nat.cast_max]
    refine max_le hlo ?_
    rcases le_total loN loP with h | h
    · rw [Nat.cast_sub h]; exact hA
    · rw [Nat.sub_eq_zero_of_le h]; simpa using hA₀
  have hq : A ≤ q := by
    rw [Nat.cast_min, Nat.cast_sub hh]
    exact le_min hhi hA'
  rw [Nat.ble_eq_true_of_le (Nat.cast_le.1 (hp.trans hq)), Nat.ble_eq_true_of_le hh] at h
  simp only [Bool.and_self] at h
  rcases hw : Nat.beq T.weight 0 with _ | _ <;> rw [hw] at h <;> simp only [] at h
  swap
  · exact ⟨⟨tP, tN, cP, cN, h, fun i => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
      by rw [Nat.eq_of_beq_eq_true hw]; simp⟩, Or.inl (Nat.eq_of_beq_eq_true hw)⟩
  rcases hy : (Nat.ble (a + (yHi + yOff)) 655360 && Nat.ble q 256) with _ | _ <;>
    rw [hy] at h <;> simp only [] at h
  · cases h
  simp only [Bool.and_eq_true] at hy
  have ha : (a : ℝ) = |(yP : ℝ) - yN| := by
    rcases le_total yN yP with h | h
    · simp only [a, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
      exact (abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))).symm
    · simp only [a, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
      rw [abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 h)), neg_sub]
  obtain ⟨hf₁, hf₂⟩ := abs_le.1 hform
  have hdev : |B - ((yP : ℝ) - yN)| ≤ (yHi + yOff : ℕ) := by
    push_cast
    rw [hB, abs_le]; constructor <;> linarith
  refine ⟨addRange_adds hT hp hq (Nat.le_of_ble_eq_true hy.2) hmid ?_ ?_
    (Nat.le_of_ble_eq_true hy.1) ?_ h,
    Or.inr (hq.trans (Nat.cast_le_ofNat.2 (Nat.le_of_ble_eq_true hy.2)))⟩
  · rcases le_total (yHi + yOff) a with h' | h'
    · rw [Nat.cast_sub h', ha]
      linarith [abs_sub_abs_le_abs_sub ((yP : ℝ) - yN) B, abs_sub_comm B ((yP : ℝ) - yN)]
    · rw [Nat.sub_eq_zero_of_le h']; simp
  · rw [Nat.cast_add a, ha]
    linarith [abs_sub_abs_le_abs_sub B ((yP : ℝ) - yN)]
  · intro hex
    have hr : yHi + yOff ≤ a := Nat.le_of_ble_eq_true hex
    have hr' : ((yHi : ℝ) + yOff) ≤ |(yP : ℝ) - yN| := by
      rw [← ha]; exact_mod_cast hr
    refine ⟨by omega, ?_⟩
    rw [ha, hB]
    rcases hu : Nat.ble yN yP with _ | _
    · have h' : ((yP : ℝ) - yN) ≤ 0 := by
        refine sub_nonpos.2 (Nat.cast_le.2 ?_)
        by_contra hc
        rw [Nat.ble_eq_true_of_le (le_of_not_ge hc)] at hu
        cases hu
      rw [abs_of_nonpos h'] at hr' ⊢
      rw [abs_of_nonpos (show (yP : ℝ) - yN + o + formAt e E ≤ 0 by linarith)]
      simp only [boolSign, cond_false]
      constructor <;> linarith
    · have h' : 0 ≤ ((yP : ℝ) - yN) :=
        sub_nonneg.2 (Nat.cast_le.2 (Nat.le_of_ble_eq_true hu))
      rw [abs_of_nonneg h'] at hr' ⊢
      rw [abs_of_nonneg (show 0 ≤ (yP : ℝ) - yN + o + formAt e E by linarith)]
      simp only [boolSign, cond_true]
      constructor <;> linarith

theorem addJump_adds {u : ℕ} (hu : u ≤ 128) {t : ℝ} (ht : -128 ≤ t) (ht' : t ≤ u)
    (h : addJump T u tP tN (packWide cP) (packWide cN) k = true) :
    Adds E (T.weight * scaledHeight t 0) (2 ^ 90) tP tN cP cN k := by
  obtain ⟨gP, gN, mP, mN, θ, he, -, hb⟩ := upperLine_spec (p := 0) (q := u) (aPos := 0)
    (aNeg := 0) (y₁ := 0) (y₂ := 0) hu (Nat.zero_le _) false fun gPos gNeg mPos mNeg _ =>
      natForce (Nat.add tP (Nat.mul T.weight (natMax (Nat.sub gPos gNeg)
        (Nat.sub (Nat.add gPos (Nat.mul mPos u)) (Nat.add gNeg (Nat.mul mNeg u))))))
        fun totPos => k totPos tN (packWide cP) (packWide cN)
  rw [addJump, he, natForce_eq] at h
  refine ⟨_, _, _, _, h, fun i => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩, ?_⟩
  simp only [totalAt, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, natMax_eq, Nat.cast_add, Nat.cast_mul,
    Nat.cast_max]
  set M := max ((gP - gN : ℕ) : ℝ) ((gP + mP * u - (gN + mN * u) : ℕ) : ℝ)
  suffices scaledHeight t 0 ≤ M by
    linarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg T.weight)]
  have h₁ : ((gP : ℝ) - gN) ≤ M := (le_cast_sub gP gN).trans (le_max_left _ _)
  have h₂ : ((gP : ℝ) + mP * u - (gN + mN * u)) ≤ M := by
    refine le_trans ?_ (le_max_right _ _)
    exact_mod_cast le_cast_sub (gP + mP * u) (gN + mN * u)
  rcases le_total 0 t with ht₀ | ht₀
  · have hb' := hb t 0 (by simpa using ht₀) ht' (by simp) (by simp)
    rw [← scaledHeight] at hb'
    simp only [Nat.cast_zero, sub_zero] at hb'
    refine hb'.trans ?_
    rcases le_total (mP : ℝ) mN with hm | hm
    · nlinarith [sub_nonpos.2 hm]
    · nlinarith [sub_nonneg.2 hm]
  · have h := scaledHeight_neg_left (-t)
    rw [neg_neg] at h
    have h0 : 0 ≤ scaledHeight (-t) 0 := mul_nonneg (termHeight_nonneg
      (mem_half (by linarith) (by linarith)) _) (by positivity)
    have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (le_max_left _ _)
    linarith

theorem termTarget_add_int (positive : Bool) (A : ℝ) (j : ℤ) :
    termTarget false positive (A + 256 * j) 0 = termTarget false positive A 0 := by
  cases positive <;> simp only [termTarget, cond_true, cond_false, ite_self]
  · rw [show 256 - (A + 256 * (j : ℝ)) = 256 - A + 256 * ((-j : ℤ) : ℝ) by push_cast; ring,
      scaledHeight_add_int]
  · rw [scaledHeight_add_int]

/-- The part of one symbol on the real line, the argument taken modulo one. -/
theorem addReal_adds (hT : Packs T c e) {loP loN hiP hiN midP midN : ℕ} {A : ℝ}
    (hA : (loP : ℝ) - loN ≤ A) (hA' : A ≤ (hiP : ℝ) - hiN)
    (hmid : A = (midP : ℝ) - midN + formAt c E)
    (h : addReal T loP loN hiP hiN midP midN tP tN (packWide cP) (packWide cN) k = true) :
    Adds E (T.weight * termTarget false T.positive A 0) (2 ^ 90) tP tN cP cN k := by
  simp only [addReal, natForce_eq, natDiv_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at h
  rcases hw : Nat.beq T.weight 0 with _ | _ <;> rw [hw] at h <;> simp only [] at h
  swap
  · exact ⟨tP, tN, cP, cN, h, fun i => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
      by rw [Nat.eq_of_beq_eq_true hw]; simp⟩
  rcases hlo : Nat.ble loN (loP + 4096) with _ | _ <;> rw [hlo] at h <;> simp only [] at h
  · cases h
  obtain ⟨d, hd⟩ : ∃ d, (loP + 4096 - loN) / 256 = d := ⟨_, rfl⟩
  rw [hd] at h
  set m := 256 * d with hm
  set p := loP + 4096 - loN - m with hp
  set q := hiP + 4096 - hiN - m with hq
  have hlo' := Nat.le_of_ble_eq_true hlo
  have hlo'' : (loN : ℝ) ≤ loP + 4096 := by exact_mod_cast hlo'
  have hhi : hiN ≤ hiP + 4096 :=
    Nat.cast_le.1 (show (hiN : ℝ) ≤ ((hiP + 4096 : ℕ) : ℝ) by push_cast; linarith)
  have hm₁ : m ≤ loP + 4096 - loN := by omega
  have hm₁' : (m : ℝ) ≤ loP + 4096 - loN := by
    have := Nat.cast_le (α := ℝ).2 hm₁
    rw [Nat.cast_sub hlo'] at this
    push_cast at this
    exact this
  have hm₂ : m ≤ hiP + 4096 - hiN := Nat.cast_le.1
    (show (m : ℝ) ≤ ((hiP + 4096 - hiN : ℕ) : ℝ) by rw [Nat.cast_sub hhi]; push_cast; linarith)
  set A' := A + 4096 - m with hA''
  have hpA : (p : ℝ) ≤ A' := by
    rw [hp, Nat.cast_sub hm₁, Nat.cast_sub hlo']; push_cast; linarith
  have hqA : A' ≤ q := by
    rw [hq, Nat.cast_sub hm₂, Nat.cast_sub hhi]; push_cast; linarith
  rw [← termTarget_add_int T.positive A (16 - (d : ℤ)),
    show A + 256 * ((16 - (d : ℤ) : ℤ) : ℝ) = A' by
      simp only [hA'', hm]; push_cast; ring]
  rcases hq' : Nat.ble q 256 with _ | _ <;> rw [hq'] at h <;> simp only [] at h
  swap
  · exact addRange_adds hT (major := false) hpA hqA (Nat.le_of_ble_eq_true hq')
      (by simp only [hA'', hmid]; push_cast; ring) (by simp) (by simp) (Nat.zero_le _)
      (by simp) h
  rcases hj : (Nat.ble q 384 && Nat.ble 128 p) with _ | _ <;> rw [hj] at h <;> simp only [] at h
  · cases h
  simp only [Bool.and_eq_true] at hj
  have hq₁ := Nat.le_of_ble_eq_true hj.1
  have hp₁ := Nat.le_of_ble_eq_true hj.2
  have hq₂ : 256 < q := by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (not_lt.1 hc)] at hq'
    cases hq'
  have hp₂ : p < 256 := by omega
  have hp₁' : (128 : ℝ) ≤ p := Nat.ofNat_le_cast.2 hp₁
  have hq₁' : (q : ℝ) ≤ 384 := Nat.cast_le_ofNat.2 hq₁
  rcases hpos : T.positive with _ | _ <;> rw [hpos] at h <;> simp only [] at h
  · simp only [termTarget, cond_false, ite_self]
    refine addJump_adds (u := 256 - p) (by omega) (by linarith) ?_ h
    rw [Nat.cast_sub hp₂.le]; push_cast; linarith
  · simp only [termTarget, cond_true, ite_self]
    rw [show A' = A' - 256 + 256 * ((1 : ℤ) : ℝ) by push_cast; ring, scaledHeight_add_int]
    refine addJump_adds (u := q - 256) (by omega) (by linarith) ?_ h
    rw [Nat.cast_sub hq₂.le]; push_cast; linarith

/-! ### The sweep over the symbols -/

/-- The sweep adds the parts of all symbols. -/
theorem scanTerms_adds {real major : Bool} {loP loN hiP hiN midP midN yP yN yW yOff : ℕ} :
    ∀ {m : ℕ} (Ts : Fin m → TermData) (F : Fin m → ℝ) (s : ℕ),
      (∀ (j : Fin m) (tP tN : ℕ) (cP cN : Fin n → ℕ) (k : TermCont),
        scanTerms real major [Ts j] loP loN hiP hiN midP midN yP yN yW yOff k (s + 96 * j) tP tN
            (packWide cP) (packWide cN) = true → Adds E (F j) (2 ^ 90) tP tN cP cN k) →
      ∀ (tP tN : ℕ) (cP cN : Fin n → ℕ) (k : TermCont),
        scanTerms real major (List.ofFn Ts) loP loN hiP hiN midP midN yP yN yW yOff k s tP tN
            (packWide cP) (packWide cN) = true →
          Adds E (∑ j, F j) (m * 2 ^ 90) tP tN cP cN k
  | 0, _, _, _, _, tP, tN, cP, cN, k, h => ⟨tP, tN, cP, cN, by simpa [scanTerms] using h,
      fun i => by simp, by simp⟩
  | m + 1, Ts, F, s, hstep, tP, tN, cP, cN, k, h => by
    have h' : scanTerms real major [Ts 0] loP loN hiP hiN midP midN yP yN yW yOff
        (scanTerms real major (List.ofFn fun j => Ts j.succ) loP loN hiP hiN midP midN yP yN yW
          yOff k (s + 96)) s tP tN (packWide cP) (packWide cN) = true := by
      rw [List.ofFn_succ] at h
      simp only [scanTerms, natForce_eq] at h ⊢
      exact h
    obtain ⟨tP', tN', cP', cN', h₁, hd₁, hF₁⟩ := hstep 0 tP tN cP cN _ (by simpa using h')
    obtain ⟨tP'', tN'', cP'', cN'', h₂, hd₂, hF₂⟩ := scanTerms_adds (fun j => Ts j.succ)
      (fun j => F j.succ) (s + 96) (fun j tP tN cP cN k h => hstep j.succ tP tN cP cN k (by
        rwa [show s + 96 * ((j.succ : Fin (m + 1)) : ℕ) = s + 96 + 96 * (j : ℕ) by
          rw [Fin.val_succ]; ring])) tP' tN' cP' cN' k h₁
    refine ⟨tP'', tN'', cP'', cN'', h₂, fun i => ?_, ?_⟩
    · have := hd₁ i
      have := hd₂ i
      rw [add_mul, one_mul]
      omega
    · rw [Fin.sum_univ_succ]
      linarith

end PlaneProgram

end VolumeConjecture.ModularityAux
