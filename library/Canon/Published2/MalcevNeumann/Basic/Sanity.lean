import Canon.Published2.MalcevNeumann.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Units
import Mathlib.Algebra.Ring.AddAut
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Tactic.NormNum
import Canon.Lemmas.Links2.MalcevNeumann.Coeff
import Canon.Lemmas.OrderedGroup.Cone

/-!
# Tests for the ring of Malcev–Neumann series

The group algebra embeds in the ring of series, and for a commutative ordered group the ring is the
ring of Hahn series of Mathlib.
-/

namespace Published2.MalcevNeumannTests

open Published2.MalcevNeumann

variable {G : Type*} [Group G] {r : G → G → Prop} (h : Group.IsBiOrdering r) (k : Type*) [Ring k]

/-- The coefficient of a constant series at the neutral element is the constant. -/
theorem coeff_constant_one (a : k) : (constant h k a).coeff 1 = a :=
  Set.indicator_of_mem (Set.mem_singleton (1 : G)) fun _ => a

/-- The other coefficients of a constant series vanish. -/
theorem coeff_constant_of_ne (a : k) (g : G) (hg : g ≠ 1) : (constant h k a).coeff g = 0 :=
  Set.indicator_of_notMem hg fun _ => a

/-- The coefficient at `g` of the series of the element `g` is one. -/
theorem coeff_ofGroup_self (g : G) : (ofGroup h k g : Series h k).coeff g = 1 :=
  Set.indicator_of_mem (Set.mem_singleton g) fun _ => 1

/-- The series of an element of the group has no other term. -/
theorem coeff_ofGroup_of_ne (g g' : G) (hg : g' ≠ g) : (ofGroup h k g : Series h k).coeff g' = 0 :=
  Set.indicator_of_notMem hg fun _ => 1

/-- The constants commute with the elements of the group. -/
theorem commute_constant_ofGroup (a : k) (g : G) :
    Commute (constant h k a) (ofGroup h k g : Series h k) := by
  ext x
  rw [coeff_constant_mul, coeff_ofGroup_mul]
  rcases eq_or_ne x g with rfl | hx
  · rw [coeff_ofGroup_self, inv_mul_cancel, coeff_constant_one, mul_one]
  · rw [coeff_ofGroup_of_ne h k g x hx, coeff_constant_of_ne, mul_zero]
    exact fun e => hx (inv_mul_eq_one.1 e).symm

/-- The group algebra is a subring: its elements are series with finitely many terms. -/
theorem exists_ringHom_monoidAlgebra : ∃ f : MonoidAlgebra k G →+* Series h k,
    (∀ x g, (f x).coeff g = x.coeff g) ∧ (∀ a, f (.single 1 a) = constant h k a) ∧
      ∀ g, f (.of k G g) = ofGroup h k g := by
  have comm (a : k) (g : G) :
      Commute (constant h k a) (((Units.coeHom (Series h k)).comp (ofGroup h k)) g) :=
    commute_constant_ofGroup h k a g
  refine ⟨MonoidAlgebra.liftNCRingHom (constant h k) _ comm, fun x g => ?_, fun a => ?_,
    fun g => ?_⟩
  · induction x using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero]
      rfl
    | add x y hx hy =>
      rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ← hx, ← hy]
      rfl
    | single g' a =>
      rw [MonoidAlgebra.liftNCRingHom_single, coeff_constant_mul]
      rcases eq_or_ne g g' with rfl | hg
      · exact (congrArg _ (coeff_ofGroup_self h k g)).trans (by simp)
      · exact (congrArg _ (coeff_ofGroup_of_ne h k g' g hg)).trans (by simp [hg])
  · rw [MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
  · rw [MonoidAlgebra.of_apply, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
    rfl

/-- For the integers the sum of all nonnegative powers of `t` is inverse to `1 - t`. -/
theorem exists_one_sub_mul_eq_one : ∃ x : Series (isBiOrdering_lt (Multiplicative ℤ)) ℚ,
    (∀ n : ℤ, x.coeff (.ofAdd n) = if 0 ≤ n then 1 else 0) ∧
      (1 - (ofGroup (isBiOrdering_lt (Multiplicative ℤ)) ℚ (.ofAdd 1) : Series _ ℚ)) * x = 1 := by
  have wf : Set.WellFoundedOn {n : ℤ | 0 ≤ n} (· < ·) := BddBelow.wellFoundedOn_lt ⟨0, fun _ h => h⟩
  refine ⟨⟨fun g => if 0 ≤ g.toAdd then 1 else 0, wf.subset fun g hg =>
    by_contra fun hg' => hg (if_neg hg')⟩, fun _ => rfl, ?_⟩
  rw [sub_mul, one_mul]
  ext g
  refine (congrArg _ (coeff_ofGroup_mul _ _ g)).trans ?_
  have h₁ : (0 : ℤ) ≤ -1 + g.toAdd ↔ 0 ≤ g.toAdd ∧ g ≠ 1 := by
    rw [Ne, ← toAdd_eq_zero]
    omega
  change (if 0 ≤ g.toAdd then (1 : ℚ) else 0) - (if (0 : ℤ) ≤ -1 + g.toAdd then 1 else 0) =
    Set.indicator {1} 1 g
  rcases eq_or_ne g 1 with rfl | hg
  · simp
  · simp [h₁, hg]

/-- For a commutative ordered group the ring of series is the ring of Hahn series. -/
theorem exists_ringEquiv_hahnSeries (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] :
    ∃ e : Series (isBiOrdering_lt (Multiplicative Γ)) k ≃+* HahnSeries Γ k,
      (∀ a, e (constant _ k a) = HahnSeries.C a) ∧
        ∀ g, e (ofGroup (isBiOrdering_lt (Multiplicative Γ)) k (.ofAdd g)) =
          HahnSeries.single g 1 := by
  classical
  refine ⟨{
    toFun := fun x => ⟨fun g => x.coeff (.ofAdd g), Set.isPWO_iff_isWF.2 x.2⟩
    invFun := fun x => ⟨fun g => x.coeff g.toAdd, x.isWF_support⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun x y => ?_ }, fun a => ?_, fun g => ?_⟩
  · ext g
    rw [HahnSeries.coeff_mul]
    set A := Finset.antidiagonal _ _ g with hA
    have hg (p : Γ × Γ) (hp : p ∈ A) : -p.1 + g = p.2 := by
      rw [← (Finset.mem_antidiagonal.1 hp).2.2, neg_add_cancel_left]
    refine (finsum_eq_sum_of_support_subset (s := A.image fun p => Multiplicative.ofAdd p.1) _
      fun a ha => ?_).trans ((Finset.sum_image fun p hp q hq e => ?_).trans
        (Finset.sum_congr rfl fun p hp => ?_))
    · refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a.toAdd, -a.toAdd + g), ?_, rfl⟩)
      exact Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul ha, right_ne_zero_of_mul ha,
        add_neg_cancel_left _ _⟩
    · exact Prod.ext e ((hg p hp).symm.trans ((congrArg (-· + g) e).trans (hg q hq)))
    · exact congrArg (x.coeff (.ofAdd p.1) * y.coeff ·) (hg p hp)
  · ext g
    rcases eq_or_ne g 0 with rfl | hg
    · exact (coeff_constant_one (isBiOrdering_lt (Multiplicative Γ)) k a).trans (by simp)
    · exact (coeff_constant_of_ne (isBiOrdering_lt (Multiplicative Γ)) k a (.ofAdd g) hg).trans
        (by simp [hg])
  · ext g'
    rcases eq_or_ne g' g with rfl | hg
    · exact (coeff_ofGroup_self (isBiOrdering_lt (Multiplicative Γ)) k (.ofAdd g')).trans (by simp)
    · exact (coeff_ofGroup_of_ne (isBiOrdering_lt (Multiplicative Γ)) k (.ofAdd g) (.ofAdd g')
        hg).trans (by simp [hg])

/-- The ring of series is not commutative in general: the affine transformations `x ↦ a * x + b` of
the line with `a` positive form a bi-ordered group, compared first by `a` and then by `b`. -/
theorem exists_not_commute : ∃ (G : Type) (_ : Group G) (r : G → G → Prop)
    (h : Group.IsBiOrdering r) (x y : Series h ℚ), x * y ≠ y * x := by
  let φ : Units.posSubgroup ℚ →* MulAut (Multiplicative ℚ) :=
    (MulAutMultiplicative ℚ).symm.toMonoidHom.comp
      (AddAut.mulLeft.comp (Units.posSubgroup ℚ).subtype)
  have hφ (u : Units.posSubgroup ℚ) (a : Multiplicative ℚ) :
      (φ u a).toAdd = ((u : ℚˣ) : ℚ) * a.toAdd := rfl
  let r (x y : Multiplicative ℚ ⋊[φ] Units.posSubgroup ℚ) : Prop :=
    ((x.right : ℚˣ) : ℚ) < (y.right : ℚˣ) ∨ x.right = y.right ∧ x.left.toAdd < y.left.toAdd
  have h : Group.IsBiOrdering r := by
    refine ⟨⟨LeftInvariantOrder.isStrictTotalOrder_of _ ?_ ?_ ?_, ?_⟩, ?_⟩
    · rintro x (h | h)
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h.2
    · rintro x y z (h | h) (h' | h')
      · exact Or.inl (h.trans h')
      · exact Or.inl (h'.1 ▸ h)
      · exact Or.inl (h.1 ▸ h')
      · exact Or.inr ⟨h.1.trans h'.1, h.2.trans h'.2⟩
    · intro x y
      rcases lt_trichotomy ((x.right : ℚˣ) : ℚ) (y.right : ℚˣ) with h | h | h
      · exact Or.inl (Or.inl h)
      · have hr : x.right = y.right := Subtype.ext (Units.ext h)
        rcases lt_trichotomy x.left.toAdd y.left.toAdd with h' | h' | h'
        · exact Or.inl (Or.inr ⟨hr, h'⟩)
        · exact Or.inr (Or.inl (SemidirectProduct.ext h' hr))
        · exact Or.inr (Or.inr (Or.inr ⟨hr.symm, h'⟩))
      · exact Or.inr (Or.inr (Or.inl h))
    · rintro f x y (h | h)
      · exact Or.inl (mul_lt_mul_of_pos_left h f.right.2)
      · exact Or.inr ⟨congrArg (f.right * ·) h.1,
          add_lt_add_right (mul_lt_mul_of_pos_left h.2 f.right.2) _⟩
    · rintro f x y (h | h)
      · exact Or.inl (mul_lt_mul_of_pos_right h f.right.2)
      · refine Or.inr ⟨congrArg (· * f.right) h.1, ?_⟩
        change x.left.toAdd + _ < y.left.toAdd + _
        rw [h.1]
        exact add_lt_add_left h.2 _
  set g : Multiplicative ℚ ⋊[φ] Units.posSubgroup ℚ := ⟨.ofAdd 1, 1⟩
  set g' : Multiplicative ℚ ⋊[φ] Units.posSubgroup ℚ := ⟨.ofAdd 0, Units.mk0 2 two_ne_zero,
    (Units.mem_posSubgroup _).2 two_pos⟩
  refine ⟨_, _, r, h, ofGroup h ℚ g, ofGroup h ℚ g', fun e => ?_⟩
  rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul] at e
  have hne : g * g' ≠ g' * g := fun e => by
    have := congrArg (fun x => x.left.toAdd) e
    change (1 : ℚ) + 1 * 0 = 0 + 2 * 1 at this
    norm_num at this
  exact one_ne_zero ((coeff_ofGroup_self h ℚ (g * g')).symm.trans
    ((congrArg (Series.coeff · (g * g')) e).trans (coeff_ofGroup_of_ne h ℚ _ _ hne)))

end Published2.MalcevNeumannTests
