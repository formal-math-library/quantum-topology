import Canon.Other.Proofs.Skein.BasedQuantumTorus
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.FiniteType
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.OreLocalization.OreSet

/-!
# Based quantum tori over domains

Over a domain a based quantum torus has no zero divisors (compare coefficients at a uniquely
represented sum of exponents) and satisfies the Ore condition (otherwise two elements would
generate a free algebra, of exponential growth inside an algebra of polynomial growth).
-/

namespace Canon.BasedQuantumTorus

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] (u : Rˣ) (L : Matrix ι ι ℤ)

theorem sum_repr_smul_monomial (x : BasedQuantumTorus u L) :
    ∑ a ∈ ((basis u L).repr x).support, (basis u L).repr x a • monomial u L a = x := by
  conv_rhs => rw [← (basis u L).linearCombination_repr x, Finsupp.linearCombination_apply]
  simp [Finsupp.sum]

theorem repr_mul (x y : BasedQuantumTorus u L) (c : ι → ℤ) :
    (basis u L).repr (x * y) c =
      ∑ a ∈ ((basis u L).repr x).support, ∑ b ∈ ((basis u L).repr y).support,
        if a + b = c then (basis u L).repr x a * (basis u L).repr y b *
          ((u ^ (a ⬝ᵥ L.mulVec b) : Rˣ) : R) else 0 := by
  classical
  conv_lhs => rw [← sum_repr_smul_monomial u L x, ← sum_repr_smul_monomial u L y]
  simp [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial, smul_smul, Finsupp.single_apply,
    Finsupp.finsetSum_apply, mul_comm, mul_left_comm]
  rw [Finset.sum_comm]

instance instNoZeroDivisors [IsDomain R] : NoZeroDivisors (BasedQuantumTorus u L) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    classical
    by_contra! hxy
    have hx : ((basis u L).repr x).support.Nonempty := by simp [hxy.1]
    have hy : ((basis u L).repr y).support.Nonempty := by simp [hxy.2]
    obtain ⟨a, ha, b, hb, hu⟩ := UniqueSums.uniqueAdd_of_nonempty hx hy
    have hc : (basis u L).repr (x * y) (a + b) = (basis u L).repr x a *
        (basis u L).repr y b * ((u ^ (a ⬝ᵥ L.mulVec b) : Rˣ) : R) := by
      rw [repr_mul, Finset.sum_eq_single a, Finset.sum_eq_single b, if_pos rfl]
      · exact fun b' hb' hne => if_neg fun h => hne (hu ha hb' h).2
      · exact fun hb' => absurd hb hb'
      · exact fun a' ha' hne => Finset.sum_eq_zero fun b' hb' =>
          if_neg fun h => hne (hu ha' hb' h).1
      · exact fun ha' => absurd ha ha'
    rw [h] at hc
    simp_all

instance instIsDomain [IsDomain R] : IsDomain (BasedQuantumTorus u L) :=
  NoZeroDivisors.to_isDomain _

/-- The elements whose monomials have all exponents in `[-n, n]`. -/
def InBox (n : ℕ) (x : BasedQuantumTorus u L) : Prop :=
  ∀ a, (basis u L).repr x a ≠ 0 → ∀ i, |a i| ≤ n

theorem exists_inBox (x : BasedQuantumTorus u L) : ∃ n, InBox u L n x := by
  classical
  refine ⟨((basis u L).repr x).support.sup fun a => Finset.univ.sup fun i => (a i).natAbs,
    fun a ha i => ?_⟩
  rw [Int.abs_eq_natAbs, Int.ofNat_le]
  exact (Finset.le_sup (f := fun i => (a i).natAbs) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (a i).natAbs)
      (by simpa using ha))

variable {u L}

theorem InBox.mul {m n : ℕ} {x y : BasedQuantumTorus u L} (hx : InBox u L m x)
    (hy : InBox u L n y) : InBox u L (m + n) (x * y) := by
  classical
  intro c hc i
  rw [repr_mul] at hc
  obtain ⟨a, ha, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨b, hb, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hab : a + b = c := by by_contra h; simp [h] at hc
  have h₁ := hx a (by simpa using ha) i
  have h₂ := hy b (by simpa using hb) i
  subst hab
  push_cast
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem inBox_one : InBox u L 0 1 := by
  classical
  intro a ha i
  rw [← monomial_zero u L, basis_repr_monomial, Finsupp.single_apply] at ha
  by_cases h : (0 : ι → ℤ) = a
  · simp [← h]
  · simp [h] at ha

theorem card_le_of_inBox [Nontrivial R] {α : Type*} [Fintype α] {n : ℕ}
    {v : α → BasedQuantumTorus u L} (hv : LinearIndependent R v) (hb : ∀ k, InBox u L n (v k)) :
    Fintype.card α ≤ (2 * n + 1) ^ Fintype.card ι := by
  classical
  set box : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n
  let w : α → box → R := fun k p => (basis u L).repr (v k) p
  have hw : LinearIndependent R w := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg
    refine hv g ((basis u L).repr.injective ?_)
    ext a
    by_cases ha : a ∈ box
    · simpa [w, Finsupp.finsetSum_apply] using congrFun hg ⟨a, ha⟩
    · have : ∀ k, (basis u L).repr (v k) a = 0 := fun k => by
        by_contra h
        exact ha (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp (hb k a h i)))
      simp [Finsupp.finsetSum_apply, this]
  have := hw.fintype_card_le_finrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, box, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Int.card_Icc] at this
  convert this using 2
  omega

theorem exists_mul_eq_mul [IsDomain R] {x y : BasedQuantumTorus u L} (hy : y ≠ 0) :
    ∃ r s, s ≠ 0 ∧ s * x = r * y := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, 1, one_ne_zero, by simp⟩
  by_contra! hno
  have hfree : ∀ f g : BasedQuantumTorus u L, f * x + g * y = 0 → f = 0 ∧ g = 0 := by
    intro f g h
    have hf : f = 0 := by
      by_contra hf
      exact hno (-g) f hf (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h)
    subst hf
    simp_all
  let word : (n : ℕ) → (Fin n → Bool) → BasedQuantumTorus u L := fun n =>
    Nat.rec (fun _ => 1) (fun _ p w => p (Fin.tail w) * if w 0 then x else y) n
  have hind : ∀ n, LinearIndependent R (word n) := by
    intro n
    induction n with
    | zero =>
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have : g i • (1 : BasedQuantumTorus u L) = 0 := by simpa [word, Unique.eq_default] using hg
      rw [← monomial_zero u L] at this
      simpa [-monomial_zero] using congrArg (fun z => (basis u L).repr z 0) this
    | succ n ih =>
      rw [Fintype.linearIndependent_iff] at ih ⊢
      intro g hg w
      have hs : (∑ t, g (Fin.cons true t) • word n t) * x +
          (∑ t, g (Fin.cons false t) • word n t) * y = 0 := by
        rw [← hg, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
          Fintype.sum_bool, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> exact Finset.sum_congr rfl fun t _ => by simp [word, Fin.consEquiv]
      obtain ⟨h₁, h₂⟩ := hfree _ _ hs
      rw [← Fin.cons_self_tail w]
      cases w 0
      · exact ih _ h₂ _
      · exact ih _ h₁ _
  obtain ⟨cx, hcx⟩ := exists_inBox u L x
  obtain ⟨cy, hcy⟩ := exists_inBox u L y
  have hbox : ∀ n w, InBox u L (n * (cx + cy)) (word n w) := by
    intro n
    induction n with
    | zero => intro w; simpa [word] using inBox_one
    | succ n ih =>
      intro w
      refine fun a ha i => ((ih (Fin.tail w)).mul (n := cx + cy) ?_ a ha i).trans_eq (by grind)
      split_ifs
      · exact fun a ha i => (hcx a ha i).trans (by simp)
      · exact fun a ha i => (hcy a ha i).trans (by simp)
  have hcard : ∀ n, 2 ^ n ≤ ((2 * (cx + cy) + 1) * (n + 1)) ^ Fintype.card ι := fun n =>
    (by simpa using card_le_of_inBox (hind n) (hbox n) :
      2 ^ n ≤ (2 * (n * (cx + cy)) + 1) ^ Fintype.card ι).trans
      (Nat.pow_le_pow_left (by ring_nf; omega) _)
  set d := Fintype.card ι
  set C : ℝ := ((2 * (cx + cy) + 1 : ℕ) : ℝ) ^ d
  have hlim : Filter.Tendsto (fun n : ℕ => C * 2 * ((n : ℝ) ^ d / 2 ^ n)) Filter.atTop
      (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ)) (by norm_num)).const_mul
      (C * 2)
  obtain ⟨n, hn⟩ := ((hlim.comp (Filter.tendsto_add_atTop_nat 1)).eventually
    (eventually_lt_nhds (zero_lt_one' ℝ))).exists
  have h := hcard n
  rw [← Nat.cast_le (α := ℝ)] at h
  push_cast [C] at h hn
  simp only [Function.comp_apply, mul_pow, pow_succ, Nat.cast_add, Nat.cast_one] at h hn
  rw [mul_div_assoc', div_lt_one (by positivity)] at hn
  linarith

theorem nonempty_oreSet [IsDomain R] :
    Nonempty (OreLocalization.OreSet (nonZeroDivisors (BasedQuantumTorus u L))) :=
  OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr fun x y =>
    let ⟨r, s, hs, h⟩ := exists_mul_eq_mul (x := x) (nonZeroDivisors.ne_zero y.2)
    ⟨r, ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩, h⟩

end Canon.BasedQuantumTorus
