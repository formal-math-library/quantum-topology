import Canon.RepresentationTheory.Hecke.Iwahori
import Canon.RepresentationTheory.Hecke.KazhdanLusztig
import Canon.GroupTheory.Coxeter.Bruhat
import Canon.GroupTheory.Coxeter.AffineWeyl
import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Basis

noncomputable section

namespace CoxeterSystem

open LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/--
`v^{ℓ(w)} T_w` at any parameters `p`
(the same formula as the helper `iwahoriHeckeLengthScaled`). -/
def iwahoriHeckeNormalisedStandardOld (p : M.HeckeParameters ℤ[T;T⁻¹]) (w : W) :
    cs.iwahoriHeckeAlgebra p :=
  (T (cs.length w) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeStandard p w

end CoxeterSystem

namespace CoxeterSystem.KLBasisOldBody

open LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- As it stood:
The chosen reduced word of `1` is empty. -/
theorem chosen_one : Classical.choose (cs.exists_isReduced (1 : W)) = [] := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (1 : W))
  generalize Classical.choose (cs.exists_isReduced (1 : W)) = ω at hred hprod ⊢
  rw [IsReduced, ← hprod, length_one] at hred
  cases ω with
  | nil => rfl
  | cons a l => simp at hred

/-- As it stood:
The chosen reduced word of `s_i` is a single letter `j` with `s_j = s_i`. -/
theorem chosen_simple (i : B) : ∃ j, Classical.choose (cs.exists_isReduced (cs.simple i)) = [j] ∧
    cs.simple j = cs.simple i := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  generalize Classical.choose (cs.exists_isReduced (cs.simple i)) = ω at hred hprod ⊢
  have hlen : ω.length = 1 := by rw [IsReduced, ← hprod, length_simple] at hred; exact hred.symm
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨j, rfl, by rw [hprod, wordProd_singleton]⟩

section Params

variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

/-- As it stood:
Two letters with the same reflection and the same parameters give the same generator. -/
theorem generator_congr {i j : B} (h : cs.simple j = cs.simple i) (ha : p.a j = p.a i)
    (hb : p.b j = p.b i) : cs.iwahoriHeckeGenerator p j = cs.iwahoriHeckeGenerator p i := by
  apply Subtype.ext
  show cs.iwahoriHeckeOperator p j = cs.iwahoriHeckeOperator p i
  simp only [iwahoriHeckeOperator, IsLeftDescent, h, ha, hb]
  congr 1
  funext w
  by_cases hc : cs.length (cs.simple i * w) < cs.length w <;> simp [hc]

/-- As it stood:
`T_1 = 1`. -/
theorem standard_one : cs.iwahoriHeckeStandard p 1 = 1 := by
  simp [iwahoriHeckeStandard, iwahoriHeckeWord, chosen_one]

/-- As it stood:
`T_{s_i}` is the generator at `i`, for parameters constant on `S`. -/
theorem standard_simple (i : B) (ha : ∀ j, p.a j = p.a i) (hb : ∀ j, p.b j = p.b i) :
    cs.iwahoriHeckeStandard p (cs.simple i) = cs.iwahoriHeckeGenerator p i := by
  obtain ⟨j, hj, hs⟩ := chosen_simple cs i
  rw [iwahoriHeckeStandard, hj, iwahoriHeckeWord, List.map_singleton, List.prod_singleton]
  exact generator_congr cs p hs (ha j) (hb j)

/-- As it stood:
The generator at `i` on `δ_w` when `s_i` is not a left descent of `w`. -/
theorem generator_apply {i : B} {w : W} (hw : ¬cs.IsLeftDescent w i) (r : R) :
    (cs.iwahoriHeckeGenerator p i : Module.End R (W →₀ R)) (Finsupp.single w r) =
      Finsupp.single (cs.simple i * w) r := by
  simp [iwahoriHeckeGenerator, iwahoriHeckeOperator, hw]

/-- As it stood:
The generator at `i` on `δ_w` when `s_i` is a left descent of `w`. -/
theorem generator_apply_of_descent {i : B} {w : W} (hw : cs.IsLeftDescent w i) (r : R) :
    (cs.iwahoriHeckeGenerator p i : Module.End R (W →₀ R)) (Finsupp.single w r) =
      Finsupp.single w (p.a i * r) + Finsupp.single (cs.simple i * w) (p.b i * r) := by
  simp [iwahoriHeckeGenerator, iwahoriHeckeOperator, hw, mul_comm]

/-- As it stood:
The quadratic relation `T_s² = a_s T_s + b_s`, computed in the regular module. -/
theorem generator_mul_self (i : B) :
    cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p i =
      p.a i • cs.iwahoriHeckeGenerator p i + p.b i • 1 := by
  apply Subtype.ext
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  by_cases hw : cs.IsLeftDescent w i
  · have h' : ¬cs.IsLeftDescent (cs.simple i * w) i :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hw
    simp [generator_apply_of_descent cs p hw, generator_apply cs p h',
      cs.simple_mul_simple_cancel_left, mul_comm]
  · have h' : cs.IsLeftDescent (cs.simple i * w) i := by
      rwa [cs.isLeftDescent_iff_not_isLeftDescent_mul, not_not] at hw
    simp [generator_apply cs p hw, generator_apply_of_descent cs p h',
      cs.simple_mul_simple_cancel_left, mul_comm]

end Params

/-- As it stood:
Soergel's/Fiebig's `T`-normalisation `T_s² = v⁻² + (v⁻² − 1) T_s` (a specific parameter
family, used only as an example). -/
def fiebigParams (M : CoxeterMatrix B) : M.HeckeParameters ℤ[T;T⁻¹] :=
  ⟨fun _ ↦ T (-2) - 1, fun _ ↦ T (-2), fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- As it stood:
Degenerate: `T̃_1 = T_1 = 1`. -/
theorem normalisedStandard_one_old (p : M.HeckeParameters ℤ[T;T⁻¹]) :
    cs.iwahoriHeckeNormalisedStandardOld p 1 = 1 := by
  simp [iwahoriHeckeNormalisedStandardOld, standard_one]

/-- As it stood:
`T̃_s = v T_s` satisfies Soergel's relation `T̃_s² = 1 + (v⁻¹ − v) T̃_s` (Soergel §1, 5.6). -/
theorem normalisedStandard_simple_mul_self_old (i : B) :
    cs.iwahoriHeckeNormalisedStandardOld (fiebigParams M) (cs.simple i) *
        cs.iwahoriHeckeNormalisedStandardOld (fiebigParams M) (cs.simple i) =
      1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) •
        cs.iwahoriHeckeNormalisedStandardOld (fiebigParams M) (cs.simple i) := by
  have hq := generator_mul_self cs (fiebigParams M) i
  have ha : (fiebigParams M).a i = T (-2) - 1 := rfl
  have hb : (fiebigParams M).b i = T (-2) := rfl
  rw [ha, hb] at hq
  have h1 : (T 1 * T 1 * T (-2) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add, ← T_add]; simp
  have h2 : (T (-1) * T 1 : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  rw [iwahoriHeckeNormalisedStandardOld, length_simple,
    standard_simple cs _ i (fun _ ↦ rfl) (fun _ ↦ rfl), Nat.cast_one, smul_mul_smul_comm, hq]
  match_scalars <;> first | ring1 | linear_combination h1 |
    linear_combination h1 - h2

end CoxeterSystem.KLBasisOldBody
