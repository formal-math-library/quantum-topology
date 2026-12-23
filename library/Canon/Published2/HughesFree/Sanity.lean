import Canon.Published2.HughesFree
import Canon.Lemmas.GroupTheory.BiOrder.MalcevNeumannField
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Coset.Basic

/-!
# Tests for strongly Hughes-free embeddings

The division closures of subgroups, injectivity, the condition of Hughes on powers, the embedding of
the group ring of a bi-ordered group in the division ring of Malcev–Neumann series, and the
augmentation, which is not strongly Hughes-free.
-/

namespace Published2.HughesFree.Sanity

open MonoidAlgebra

section General

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D] {φ : MonoidAlgebra K G →+* D}

/-- The elements of `K[H]` lie in the division closure. -/
theorem single_mem (φ : MonoidAlgebra K G →+* D) {H : Subgroup G} {h : G} (hh : h ∈ H) (k : K) :
    φ (single h k) ∈ divisionClosure φ H := by
  refine Subfield.subset_closure ⟨_, fun g hg => ?_, rfl⟩
  rw [Finset.mem_coe, coeff_single] at hg
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hg) ▸ hh

/-- The division closure grows with the subgroup. -/
theorem divisionClosure_mono {H H' : Subgroup G} (h : H ≤ H') :
    divisionClosure φ H ≤ divisionClosure φ H' :=
  Subfield.closure_mono (Set.image_mono fun _ hx _ hg => h (hx hg))

/-- The condition for a family of group elements. -/
theorem eq_zero (hφ : IsStronglyHughesFree φ) {ι : Type*} {H : Subgroup G}
    {s : Finset ι} {g : ι → G} {a : ι → D} (hg : Set.InjOn (fun i => (g i : G ⧸ H)) s)
    (ha : ∀ i ∈ s, a i ∈ divisionClosure φ H) (h : ∑ i ∈ s, φ (single (g i) 1) * a i = 0)
    {i : ι} (hi : i ∈ s) : a i = 0 := by
  classical
  have hinj : Set.InjOn g s := fun i hi j hj h => hg hi hj (congrArg _ h)
  let b : G → D := fun x => if h : ∃ i ∈ s, g i = x then a h.choose else 0
  have hb : ∀ i ∈ s, b (g i) = a i := fun i hi => by
    have h : ∃ j ∈ s, g j = g i := ⟨i, hi, rfl⟩
    rw [show b (g i) = a h.choose from dif_pos h,
      hinj h.choose_spec.1 hi h.choose_spec.2]
  rw [← hb i hi]
  refine hφ H (s.image g) b ?_ ?_ ?_ (g i) (Finset.mem_image_of_mem g hi)
  · rw [Finset.coe_image]
    exact Set.InjOn.image_of_comp hg
  · simp only [Finset.forall_mem_image]
    exact fun i hi => (hb i hi).symm ▸ ha i hi
  · rw [Finset.sum_image hinj, ← h]
    exact Finset.sum_congr rfl fun i hi => by rw [hb i hi]

/-- A strongly Hughes-free homomorphism is injective: this is the condition for the trivial
subgroup. -/
theorem injective (hφ : IsStronglyHughesFree φ) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext g
  by_contra hg
  refine hg ((map_eq_zero (φ.comp singleOneRingHom)).mp ?_)
  refine hφ ⊥ x.coeff.support (fun g => φ (single 1 (x.coeff g))) ?_
    (fun g _ => single_mem φ (one_mem _) _) ?_ g (Finsupp.mem_support_iff.mpr hg)
  · intro g _ h _ hgh
    simpa [QuotientGroup.eq, inv_mul_eq_one] using hgh
  · rw [← hx]
    conv_rhs => rw [← sum_coeff_single x, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [← map_mul, single_mul_single, mul_one, one_mul]

/-- The condition of Hughes: if no power `t ^ n` with `n > 0` lies in the subgroup `N`, then the
powers of `t` are independent over the division closure of `K[N]`. -/
theorem eq_zero_of_powers (hφ : IsStronglyHughesFree φ) {N : Subgroup G}
    {t : G} (ht : ∀ n > 0, t ^ n ∉ N) {n : ℕ} {a : ℕ → D} (ha : ∀ i, a i ∈ divisionClosure φ N)
    (h : ∑ i ∈ Finset.range n, φ (single t 1) ^ i * a i = 0) {i : ℕ} (hi : i < n) : a i = 0 := by
  have key : ∀ i j, i < j → (↑(t ^ i) : G ⧸ N) ≠ ↑(t ^ j) := by
    intro i j hij hN
    rw [QuotientGroup.eq] at hN
    refine ht (j - i) (Nat.sub_pos_of_lt hij) ?_
    rwa [pow_sub _ hij.le, ← (Commute.pow_pow_self t i j).inv_left.eq]
  refine eq_zero hφ (g := fun i => t ^ i) (s := Finset.range n) ?_ (fun i _ => ha i) ?_
    (Finset.mem_range.mpr hi)
  · intro i _ j _ hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_pow, single_pow, one_pow]

end General

section MalcevNeumann

open Group.BiOrder

variable (G K : Type*) [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] [DivisionRing K]

/-- The embedding of the group ring of a bi-ordered group in the division ring of Malcev–Neumann
series: the formal sums of group elements with coefficients in `K` and well-ordered support. -/
noncomputable def malcevNeumann : MonoidAlgebra K G →+* Series G K :=
  liftNCRingHom Series.constHom Series.ofGroup fun k g => by
    change Series.single 1 k * Series.single g 1 = Series.single g 1 * Series.single 1 k
    simp [Series.single_mul_single]

theorem malcevNeumann_single (g : G) (k : K) :
    malcevNeumann G K (single g k) = Series.single g k := by
  refine (liftNC_single _ _ _ _).trans ?_
  change Series.single 1 k * Series.single g 1 = Series.single g k
  rw [Series.single_mul_single, one_mul, mul_one]

variable {G K} in
/-- The division closure of `K[H]` consists of series supported in `H`. -/
theorem divisionClosure_le (H : Subgroup G) :
    divisionClosure (malcevNeumann G K) H ≤ Series.subfield H := by
  refine Subfield.closure_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← sum_coeff_single x, Finsupp.sum, map_sum]
  refine sum_mem fun g hg b hb => ?_
  rw [malcevNeumann_single] at hb
  obtain rfl : b = g := by_contra fun h => hb (Series.coeff_single_of_ne _ h)
  exact hx hg

/-- **Example.** The embedding of the group ring of a bi-ordered group, such as a free group, in the
division ring of Malcev–Neumann series is strongly Hughes-free. -/
theorem isStronglyHughesFree_malcevNeumann : IsStronglyHughesFree (malcevNeumann G K) := by
  intro H s a hinj ha h
  refine Series.eq_zero_of_sum_mul (H := H) (g := fun g : G => g)
    (fun g hg h hh hgh => hinj hg hh (QuotientGroup.eq.mpr hgh))
    (fun g hg => divisionClosure_le H (ha g hg)) ?_
  simpa only [malcevNeumann_single, Series.ofGroup_apply] using h

end MalcevNeumann

/-- The embedding of the rational Laurent polynomials in the field of Laurent series is strongly
Hughes-free. -/
theorem isStronglyHughesFree_int :
    IsStronglyHughesFree (malcevNeumann (Multiplicative ℤ) ℚ) :=
  isStronglyHughesFree_malcevNeumann _ _

/-- The augmentation, which sends all group elements to `1`, is not strongly Hughes-free. -/
theorem not_isStronglyHughesFree_augmentation :
    ¬ IsStronglyHughesFree (lift ℚ ℚ (Multiplicative ℤ) 1).toRingHom := by
  intro h
  have h1 : (single (Multiplicative.ofAdd 1) 1 : MonoidAlgebra ℚ (Multiplicative ℤ)) = 1 :=
    injective h (by simp)
  have h2 := DFunLike.congr_fun (congrArg coeff h1) 1
  rw [one_def, coeff_single, coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide)] at h2
  exact zero_ne_one h2

end Published2.HughesFree.Sanity
