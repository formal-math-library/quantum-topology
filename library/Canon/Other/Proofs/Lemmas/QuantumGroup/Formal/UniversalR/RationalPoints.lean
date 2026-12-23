import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.DrinfeldJimbo
import Canon.Other.Proofs.Lemmas.QuantumGroup.ComponentDatum
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.Defs

/-!
# The universal ring of symmetrisers of a Cartan datum

Scalings `d` with `d i * a i j = d j * a j i` in a `ℚ`-algebra are those of the datum times a unit
on each component of the Dynkin diagram. So they all come from scalings in the Laurent polynomials
over `ℚ` with a variable for each component, whose rational points at positive integers detect
zero and are the doubled symmetrisers of rescaled data.

## Main definitions

* `Canon.CartanDatum.rescale`: the datum with the symmetrisers multiplied on each component.
* `Canon.CartanDatum.ScalingRing`, `scalingUnit`, `scalingPoint`: the universal ring, its
  scalings and its points.

## Main results

* `Canon.CartanDatum.IsFiniteType.rescale`
* `Canon.CartanDatum.eq_zero_of_scalingPoint`, `exists_ringHom_scalingUnit`
-/

open Finsupp

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- The datum with the symmetrisers multiplied by `c + 1` on each component. -/
def rescale (c : D.Component → ℕ) : CartanDatum I where
  a := D.a
  d i := (c (D.component i) + 1) * D.d i
  d_pos i := Nat.mul_pos (Nat.succ_pos _) (D.d_pos i)
  a_self := D.a_self
  a_nonpos := D.a_nonpos
  symmetrizable i j := by
    by_cases h : D.a i j = 0
    · simp [h, D.a_eq_zero_symm h]
    · push_cast
      rw [D.component_eq h, mul_assoc, mul_assoc, D.symmetrizable i j]

variable {D}

/-- Rescaling does not change the reduced words of the longest element. -/
theorem IsLongestWord.rescale {w : List I} (h : D.IsLongestWord w) (c : D.Component → ℕ) :
    (D.rescale c).IsLongestWord w := h

/-- Being a reduced word of the longest element depends on the Cartan matrix alone. -/
theorem IsLongestWord.congr {E : CartanDatum I} {w : List I} (ha : E.a = D.a)
    (h : E.IsLongestWord w) : D.IsLongestWord w := by
  obtain ⟨a, d, h₁, h₂, h₃, h₄⟩ := E
  obtain rfl : a = D.a := ha
  exact h

theorem form_eq_sum [Fintype I] (E : CartanDatum I) (x y : I →₀ ℤ) :
    E.form x y = ∑ i, ∑ j, x i * (y j * E.dot i j) := by
  conv_lhs => rw [← Finsupp.univ_sum_single x, ← Finsupp.univ_sum_single y]
  simp only [map_sum, LinearMap.sum_apply, form_single]
  exact Finset.sum_comm

/-- Rescaling keeps finite type. -/
theorem IsFiniteType.rescale (hD : D.IsFiniteType) (c : D.Component → ℕ) :
    (D.rescale c).IsFiniteType := by
  classical
  obtain ⟨hI, hpos⟩ := hD
  refine ⟨hI, fun x hx ↦ ?_⟩
  have := Fintype.ofFinite I
  have hdot : ∀ i j, (D.rescale c).dot i j = ((c (D.component i) : ℤ) + 1) * D.dot i j :=
    fun i j ↦ by
    simp only [dot, CartanDatum.rescale]
    push_cast
    ring
  have key : (D.rescale c).form x x = ∑ v ∈ Finset.univ.image D.component,
      ((c v : ℤ) + 1) * D.form (x.filter (D.component · = v)) (x.filter (D.component · = v)) := by
    simp only [form_eq_sum, hdot, Finset.mul_sum, Finsupp.filter_apply]
    conv_rhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (D.component i)]
    · by_cases h : D.component j = D.component i
      · simp only [h, if_true]
        ring
      · have : D.a i j = 0 := by_contra fun h' ↦ h (D.component_eq h').symm
        simp [dot, this]
    · intro v _ hv
      simp [Ne.symm hv]
    · exact fun hv ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hv
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Finsupp.ext h)
  rw [key]
  refine Finset.sum_pos' (fun v _ ↦ mul_nonneg (by positivity) ?_)
    ⟨D.component i, Finset.mem_image_of_mem _ (Finset.mem_univ i), mul_pos (by positivity) ?_⟩
  · rcases eq_or_ne (x.filter (D.component · = v)) 0 with h | h
    · simp [h]
    · exact (hpos _ h).le
  · exact hpos _ fun h ↦ hi (by simpa using DFunLike.congr_fun h i)

variable (D)

/-- The submonoid of the products of the variables. -/
def variableProducts : Submonoid (MvPolynomial D.Component ℚ) :=
  Submonoid.closure (Set.range MvPolynomial.X)

/-- The Laurent polynomials over `ℚ` with a variable for each component. -/
abbrev ScalingRing := Localization D.variableProducts

/-- A map of polynomials that makes the variables units makes their products units. -/
theorem isUnit_variableProducts {k : Type*} [CommRing k] (g : MvPolynomial D.Component ℚ →+* k)
    (hg : ∀ v, IsUnit (g (MvPolynomial.X v))) (s : D.variableProducts) :
    IsUnit (g (s : MvPolynomial D.Component ℚ)) :=
  (show D.variableProducts ≤ (IsUnit.submonoid k).comap g.toMonoidHom from
    Submonoid.closure_le.2 (Set.range_subset_iff.2 fun v ↦ hg v)) s.2

/-- The universal scalings `2 d_i X_v`, `v` the component of `i`. -/
def scalingUnit (i : I) : D.ScalingRingˣ :=
  D.doubledScaling D.ScalingRing i *
    (IsLocalization.map_units D.ScalingRing (⟨MvPolynomial.X (D.component i),
      Submonoid.subset_closure ⟨_, rfl⟩⟩ : D.variableProducts)).unit

theorem scalingUnit_coe (i : I) : (D.scalingUnit i : D.ScalingRing) =
    algebraMap ℚ D.ScalingRing (2 * D.d i) *
      algebraMap (MvPolynomial D.Component ℚ) D.ScalingRing (MvPolynomial.X (D.component i)) :=
  rfl

/-- The rational point of the universal ring at which the variable of `v` is `c v + 1`. -/
def scalingPoint (c : D.Component → ℕ) : D.ScalingRing →+* ℚ :=
  IsLocalization.lift (M := D.variableProducts)
    (g := MvPolynomial.eval fun v ↦ (c v : ℚ) + 1)
    (D.isUnit_variableProducts _ fun v ↦ by
      rw [MvPolynomial.eval_X, isUnit_iff_ne_zero]
      positivity)

theorem scalingPoint_scalingUnit (c : D.Component → ℕ) (i : I) :
    D.scalingPoint c (D.scalingUnit i) = ((D.rescale c).doubledScaling ℚ i : ℚ) := by
  rw [scalingUnit_coe, map_mul, scalingPoint, IsLocalization.lift_eq, MvPolynomial.eval_X,
    RingHom.map_rat_algebraMap]
  simp [doubledScaling, CartanDatum.rescale]
  ring

/-- The rational points detect zero. -/
theorem eq_zero_of_scalingPoint {p : D.ScalingRing} (h : ∀ c, D.scalingPoint c p = 0) : p = 0 := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq D.variableProducts p
  suffices a = 0 by rw [this, IsLocalization.mk'_zero]
  refine MvPolynomial.funext_set (fun _ ↦ Set.range fun m : ℕ ↦ (m : ℚ) + 1)
    (fun _ ↦ Set.infinite_range_of_injective fun m n e ↦ by simpa using e) fun x hx ↦ ?_
  choose c hc using fun v ↦ hx v trivial
  obtain rfl : x = fun v ↦ (c v : ℚ) + 1 := funext fun v ↦ (hc v).symm
  rw [map_zero]
  have := h c
  rw [scalingPoint, IsLocalization.lift_mk', mul_comm, Units.mul_right_eq_zero] at this
  exact this

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- Every symmetrising family of units comes from the universal scalings. -/
theorem exists_ringHom_scalingUnit {d : I → kˣ}
    (hd : ∀ i j, (d i : k) * D.a i j = d j * D.a j i) :
    ∃ f : D.ScalingRing →+* k, ∀ i, f (D.scalingUnit i) = d i := by
  let c₀ : I → kˣ := fun i ↦ d i * (D.doubledScaling k i)⁻¹
  have hc : ∀ i j, D.a i j ≠ 0 → c₀ i = c₀ j := fun i j h ↦ by
    have hu : IsUnit (algebraMap ℚ k (D.a i j : ℚ)) :=
      (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 h)).map _
    have hcoe : ∀ l, (D.doubledScaling k l : k) = algebraMap ℚ k (2 * (D.d l : ℚ)) := fun l ↦ rfl
    have key : (d i : k) * D.doubledScaling k j = d j * D.doubledScaling k i := by
      refine hu.mul_right_cancel ?_
      have e : algebraMap ℚ k (2 * (D.d j : ℚ)) * algebraMap ℚ k (D.a j i : ℚ) =
          algebraMap ℚ k (2 * (D.d i : ℚ)) * algebraMap ℚ k (D.a i j : ℚ) := by
        rw [← map_mul, ← map_mul]
        have h : ((D.d i : ℚ) * D.a i j) = D.d j * D.a j i := by
          exact_mod_cast D.symmetrizable i j
        congr 1
        linear_combination (-2 : ℚ) * h
      have h' : (d i : k) * algebraMap ℚ k (D.a i j : ℚ) = d j * algebraMap ℚ k (D.a j i : ℚ) := by
        simpa using hd i j
      rw [hcoe, hcoe]
      linear_combination algebraMap ℚ k (2 * (D.d j : ℚ)) * h' + (d j : k) * e
    simp only [c₀]
    rw [mul_inv_eq_iff_eq_mul, mul_comm (d j), mul_assoc, eq_inv_mul_iff_mul_eq, mul_comm _ (d i)]
    refine Units.ext ?_
    simpa [mul_comm] using key
  let c : D.Component → kˣ := Quotient.lift c₀ fun i j h ↦ by
    induction h with
    | rel x y h => exact hc x y h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  let g : MvPolynomial D.Component ℚ →+* k :=
    MvPolynomial.eval₂Hom (algebraMap ℚ k) fun v ↦ (c v : k)
  refine ⟨IsLocalization.lift (M := D.variableProducts) (g := g)
    (D.isUnit_variableProducts _ fun v ↦ by simp [g]), fun i ↦ ?_⟩
  rw [scalingUnit_coe, map_mul, IsLocalization.lift_eq, RingHom.map_rat_algebraMap]
  simp only [g, MvPolynomial.eval₂Hom_X']
  show _ * (c₀ i : k) = _
  rw [show algebraMap ℚ k (2 * D.d i) = (D.doubledScaling k i : k) from rfl, ← Units.val_mul]
  simp only [c₀, mul_left_comm (D.doubledScaling k i), mul_inv_cancel, mul_one]

end Canon.CartanDatum

end
