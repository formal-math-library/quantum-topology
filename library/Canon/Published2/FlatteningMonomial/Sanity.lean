import Canon.KnotResurgence.NeumannZagier
import Canon.KnotResurgence.OneLoopInvariant
import Canon.Published2.FlatteningMonomial

/-!
# Tests for the flattening monomial

* It is the last factor of the 1-loop invariant.
* It is multiplicative in the flattening.
* Up to a sign it is the inverse of the denominator in the symmetric form of the 1-loop invariant.
* It is computed for one tetrahedron and for regular tetrahedra.
-/

namespace Published2.FlatteningMonomial.Sanity

open Matrix

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The 1-loop invariant of a triangulation depends on the flattening through the monomial alone,
and is proportional to it. -/
theorem oneLoopInvariant_eq {M κ : Type*} [TopologicalSpace M] (T : TuraevViro.GluedTetrahedra M)
    (e : T.Tet ≃ T.Edge) (r : κ ↪ T.Tet) (L : κ → T.CuspLoop) (z : T.Tet → ℂ)
    (f g : T.Tet → Fin 3 → ℤ) : T.oneLoopInvariant e r L z f * flatteningMonomial z g =
      T.oneLoopInvariant e r L z g * flatteningMonomial z f := by
  simp only [TuraevViro.GluedTetrahedra.oneLoopInvariant, flatteningMonomial, one_div]
  ring

/-- The 1-loop invariant of a Neumann–Zagier datum is half a determinant times the flattening
monomial. -/
theorem oneLoop_eq [DecidableEq ι] (D : NeumannZagierDatum ι) : D.oneLoop =
    (D.A.map (Int.cast : ℤ → ℂ) * diagonal (fun j => 1 - (D.z j)⁻¹) +
        D.B.map (Int.cast : ℤ → ℂ) * diagonal (fun j => (D.z j)⁻¹)).det *
      flatteningMonomial D.z (fun j => ![D.f j, 1 - D.f j - D.f'' j, D.f'' j]) / 2 := by
  simp [NeumannZagierDatum.oneLoop, flatteningMonomial]

/-- The monomial is multiplicative in the flattening. -/
theorem flatteningMonomial_add {z : ι → K} (hz : ∀ i, z i ≠ 0 ∧ z i ≠ 1) (f g : ι → Fin 3 → ℤ) :
    flatteningMonomial z (f + g) = flatteningMonomial z f * flatteningMonomial z g := by
  simp only [flatteningMonomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : 1 - (z i)⁻¹ ≠ 0 := sub_ne_zero.2 fun h => (hz i).2 (inv_eq_one.1 h.symm)
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, zpow_add₀ (hz i).1, neg_add, zpow_add₀ h]
  ring

/-- The symmetric form of the 1-loop invariant has the denominator `∏ ζ^f ζ'^f' ζ''^f''`. -/
theorem flatteningMonomial_mul {z : ι → K} (hz : ∀ i, z i ≠ 0 ∧ z i ≠ 1) {f : ι → Fin 3 → ℤ}
    (hf : ∀ i, f i 0 + f i 1 + f i 2 = 1) :
    flatteningMonomial z f * ∏ i, (z i)⁻¹ ^ f i 0 * (1 - z i)⁻¹ ^ f i 1 *
      (z i * (z i - 1))⁻¹ ^ f i 2 = ∏ i, (-1) ^ (f i 0 + f i 2) * (1 - z i)⁻¹ := by
  simp only [flatteningMonomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨h0, h1⟩ := hz i
  have hw : 1 - z i ≠ 0 := sub_ne_zero.2 h1.symm
  have e1 : 1 - (z i)⁻¹ = -1 * (1 - z i) * (z i)⁻¹ := by field_simp; ring
  have e2 : (z i * (z i - 1))⁻¹ = (-1) * (z i)⁻¹ * (1 - z i)⁻¹ := by
    rw [← neg_sub 1 (z i)]
    field_simp
  have e3 : f i 1 = 1 - (f i 0 + f i 2) := by linarith [hf i]
  have e4 : 1 = ((-1 : K) ^ f i 0) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    simp
  rw [e1, e2, e3, zpow_sub₀ (inv_ne_zero hw), zpow_one, zpow_add₀ (inv_ne_zero hw),
    zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
  simp only [mul_zpow, inv_zpow, zpow_neg]
  have h2 := zpow_ne_zero (f i 0) h0
  have h3 := zpow_ne_zero (f i 2) h0
  have h4 := zpow_ne_zero (f i 0) hw
  have h5 := zpow_ne_zero (f i 2) hw
  generalize z i ^ f i 0 = A at *
  generalize z i ^ f i 2 = B at *
  generalize (1 - z i) ^ f i 0 = C at *
  generalize (1 - z i) ^ f i 2 = D at *
  field_simp
  exact e4

/-- One tetrahedron with the shape `3`, so that `z'' = 2 / 3`. -/
theorem flatteningMonomial_three (f : Unit → Fin 3 → ℤ) :
    flatteningMonomial (fun _ => (3 : ℚ)) f = 3 ^ f () 2 * (3 / 2) ^ f () 0 := by
  rw [flatteningMonomial, Fintype.prod_unique, show 1 - (3 : ℚ)⁻¹ = (3 / 2)⁻¹ by norm_num,
    inv_zpow', neg_neg]

/-- Regular tetrahedra. -/
theorem flatteningMonomial_regular {z : K} (hz : z ^ 2 - z + 1 = 0) (f : ι → Fin 3 → ℤ) :
    flatteningMonomial (fun _ => z) f = z ^ ∑ i, (f i 2 - f i 0) := by
  have h0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have h1 : 1 - z⁻¹ = z := by
    field_simp
    linear_combination -hz
  rw [flatteningMonomial, h1]
  have h2 : ∀ s : Finset ι, ∏ i ∈ s, z ^ f i 2 * z ^ (-f i 0) = z ^ ∑ i ∈ s, (f i 2 - f i 0) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ h0, ih, ← zpow_add₀ h0,
        sub_eq_add_neg]
  exact h2 _

end Published2.FlatteningMonomial.Sanity
