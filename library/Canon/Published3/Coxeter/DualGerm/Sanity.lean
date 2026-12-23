import Canon.GarsideBaxter.CoxeterInterval.Sanity
import Canon.Lemmas.Links3.Garside.IntervalGerm
import Canon.Published3.Coxeter.DualGerm

/-!
# Tests for the dual germ of a Coxeter group

* The product, and divisibility, which is the absolute order.
* Below a reflection there is only the product with the unit.
* Rank two: the interval below an element of reflection length two is a lattice, and its germ is a
  Garside germ.
* The infinite dihedral group: neighbouring reflections have the product `r 1` in one order, and no
  product in the other.
-/

namespace Published3.DualGermSanity

open Published3.Coxeter GarsideBaxter GarsideBaxter.CoxeterIntervalSanity DihedralGroup

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w : W}

/-- Value. The product of two elements of the interval is that of the Coxeter group where reflection
lengths add up. -/
theorem mul_eq_some_iff (u v x : reflectionInterval cs w) : (dualGerm cs w).mul u v = some x ↔
    (u : W) * v = x ∧ reflectionLength cs x = reflectionLength cs u + reflectionLength cs v := by
  refine (Links.IntervalGerm.mul_eq_some_iff _ _ _ u v x).trans ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h2 ▸ h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1 ▸ h2, h1⟩

/-- Property. Divisibility in the germ is the absolute order. -/
theorem leftDvd_iff (u v : reflectionInterval cs w) :
    (dualGerm cs w).LeftDvd u v ↔ (u : W) ∈ reflectionInterval cs (v : W) :=
  Links.IntervalGerm.leftDvd_iff _ _ _ u v

/-- Value. No reflection has a square in the germ, although it has one in the Coxeter group. -/
theorem mul_self (t : reflectionInterval cs w) (ht : cs.IsReflection t) :
    (dualGerm cs w).mul t t = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun x hx => ?_
  obtain ⟨h1, h2⟩ := (mul_eq_some_iff cs t t x).1 hx
  rw [← h1, ht.mul_self, reflectionLength_one, reflectionLength_of_isReflection cs ht] at h2
  omega

/-- Example. Below an element of reflection length two, for instance a Coxeter element of a dihedral
group, the dual germ is a Garside germ. -/
theorem isGarside_of_two (hw : reflectionLength cs w = 2) :
    (dualGerm cs w).IsGarside ⟨w, self_mem_reflectionInterval cs w⟩ := by
  have h0 (x : W) (hx : reflectionLength cs x = 0) : x = 1 :=
    eq_one_of_reflectionLength_eq_zero cs hx
  have h1 (x : W) : PrefixLE (reflectionLength cs) 1 x := one_mem_reflectionInterval cs x
  have h2 (x : W) : PrefixLE (reflectionLength cs) x x := self_mem_reflectionInterval cs x
  refine Links.IntervalGerm.isGarside (reflectionLength_one cs) (reflectionLength_mul_le cs) h0
    (Links.IntervalGerm.isBalancedLattice_of_meet (reflectionLength_one cs)
      (reflectionLength_mul_le cs) h0 (isBalancedInterval_reflectionLength cs w) ?_)
  rintro x y ⟨hx, hy⟩
  have key {a b : W} (hab : PrefixLE (reflectionLength cs) a b)
      (h : reflectionLength cs b ≤ reflectionLength cs a) : a = b := by
    refine (inv_mul_eq_one.1 (h0 _ ?_))
    have h3 : reflectionLength cs a + reflectionLength cs (a⁻¹ * b) = reflectionLength cs b := hab
    omega
  have hx2 : reflectionLength cs x + reflectionLength cs (x⁻¹ * w) = 2 := hw ▸ hx
  have hy2 : reflectionLength cs y + reflectionLength cs (y⁻¹ * w) = 2 := hw ▸ hy
  by_cases hxw : 2 ≤ reflectionLength cs x
  · obtain rfl := key hx (hw ▸ hxw)
    exact ⟨y, hy, h2 y, fun c hc => hc.2⟩
  by_cases hyw : 2 ≤ reflectionLength cs y
  · obtain rfl := key hy (hw ▸ hyw)
    exact ⟨x, h2 x, hx, fun c hc => hc.1⟩
  by_cases hxy : x = y
  · subst hxy
    exact ⟨x, h2 x, h2 x, fun c hc => hc.1⟩
  refine ⟨1, h1 x, h1 y, fun c hc => ?_⟩
  by_cases hc0 : reflectionLength cs c = 0
  · rw [h0 c hc0]
    exact h1 1
  · exact absurd ((key hc.1 (by omega)).symm.trans (key hc.2 (by omega))) hxy

/-- The reflection `sr i` of the infinite dihedral group, as an element of the interval. -/
private def reflection (i : ZMod 0) : reflectionInterval infiniteDihedral (r 1) :=
  ⟨sr i, (mem_interval_infiniteDihedral _).2 (.inr (.inr ⟨i, rfl⟩))⟩

/-- Value. In the infinite dihedral group two neighbouring reflections have the product `r 1` in the
germ. -/
theorem mul_infiniteDihedral (i : ZMod 0) :
    (dualGerm infiniteDihedral (r 1)).mul (reflection i) (reflection (i + 1)) =
      some ⟨r 1, self_mem_reflectionInterval _ _⟩ := by
  refine (mul_eq_some_iff _ _ _ _).2 ⟨?_, ?_⟩
  · simp [reflection]
  · simp [reflection, reflectionLength_sr, reflectionLength_r]

/-- Non-example. In the other order they have no product in the germ: `r (-1)` is not in the
interval. -/
theorem mul_infiniteDihedral' (i : ZMod 0) :
    (dualGerm infiniteDihedral (r 1)).mul (reflection (i + 1)) (reflection i) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun x hx => ?_
  have h := ((mul_eq_some_iff _ _ _ _).1 hx).1
  have h2 := (mem_interval_infiniteDihedral _).1 x.2
  rw [← h] at h2
  simp [reflection, one_def, -r_zero] at h2

end Published3.DualGermSanity
