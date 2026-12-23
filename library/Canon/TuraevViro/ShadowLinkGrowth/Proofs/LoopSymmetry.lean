/-
The symmetry of the eigenfunctions of the loops.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Modular
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Transfer
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LinkedThetasLoops
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasis

/-!
# The symmetry of the eigenfunctions

In `PSU(2)_k` the linked theta graphs are eigenfunctions of the loops with the eigenvalues of the
colours of the other graph, so they are multiples of `loopVec`.  Exchanging the graphs inverts the
twists, as complex conjugation does at `q = exp (πi/r)`, where `loopVec` is real; so `loopVec` is
symmetric, and automorphisms of `ℂ` and the sign of `q` carry this to every parameter.

Route: the symmetry is read from a link of two theta graphs in `PSU(2)_k`, not from the `6j`
symbols alone.

## Main results

* `TuraevViro.ShadowLink.hopfSum_twist`: the Hopf link is the S-matrix.
* `TuraevViro.ShadowLink.loopVec_eq_linkedThetas`: `loopVec` as linked graphs.
* `TuraevViro.ShadowLink.triInv_mul_loopVec_comm`: the symmetry.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset
open Canon Canon.StateSum Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ}

/-! ### The Hopf link -/

open Classical in
/-- A sum of steps of two over the colours of a product telescopes. -/
theorem sum_admissible_sub {M : Type*} [AddCommGroup M] (G : ℕ → M) (p s : Colour r) :
    (∑ u : Colour r, if IsAdmissibleTriple r p.1 u.1 s.1 then G (u.1 + 2) - G u.1 else 0) =
      G (min (p.1 + s.1) (2 * (r - 2) - (p.1 + s.1)) + 2) - G ((p.1 - s.1) + (s.1 - p.1)) := by
  obtain ⟨hple, hpe⟩ := colour_le_and_even p
  obtain ⟨hsle, hse⟩ := colour_le_and_even s
  rw [Nat.even_iff] at hpe hse
  set a := (p.1 - s.1) + (s.1 - p.1) with ha
  set b := min (p.1 + s.1) (2 * (r - 2) - (p.1 + s.1)) with hb
  rw [← sum_filter]
  calc _ = ∑ n ∈ range ((b - a) / 2 + 1), (G (a + 2 * (n + 1)) - G (a + 2 * n)) := by
        refine sum_nbij (fun u => (u.1 - a) / 2) (fun u hu => ?_) (fun u hu u' hu' e => ?_)
          (fun n hn => ?_) fun u hu => ?_
        · simp only [mem_filter, mem_univ, true_and, IsAdmissibleTriple, Nat.even_iff] at hu
          simp only [mem_range]
          omega
        · simp only [coe_filter, mem_univ, true_and, IsAdmissibleTriple, Nat.even_iff,
            Set.mem_ofPred_eq] at hu hu'
          exact Subtype.ext (by simp only at e; omega)
        · simp only [coe_range, Set.mem_Iio] at hn
          refine ⟨⟨a + 2 * n, by simp [Nat.even_iff]; omega⟩, ?_, by simp⟩
          simp [IsAdmissibleTriple, Nat.even_iff]
          omega
        · simp only [mem_filter, mem_univ, true_and, IsAdmissibleTriple, Nat.even_iff] at hu
          have : a + 2 * ((u.1 - a) / 2) = u.1 := by omega
          simp only [mul_add, mul_one, ← add_assoc, this]
    _ = _ := by
        rw [sum_range_sub fun n => G (a + 2 * n), mul_zero, add_zero,
          show a + 2 * ((b - a) / 2 + 1) = b + 2 by omega]

/-- The twists of the colours with a square root `ζ` of the parameter. -/
def rootTwist (ζ : ℂˣ) (a : Colour r) : ℂ :=
  (ζ : ℂ) ^ ((a.1 : ℤ) * (a.1 + 2))

/-- **The Hopf link is the S-matrix.** -/
theorem hopfSum_twist (hr : 3 ≤ r) {ζ : ℂˣ} (hζ : IsPrimitiveRoot (((ζ ^ 2 : ℂˣ) : ℂ) ^ 2) r)
    (a p : Colour r) : hopfSum (ζ ^ 2) (rootTwist ζ) a p = sMat (ζ ^ 2) a p := by
  classical
  refine mul_left_cancel₀ (sub_inv_ne_zero hr hζ) ?_
  rw [sMat, sub_mul_qNat_eq, hopfSum, mul_sum]
  have h4 : (ζ : ℂ) ^ (4 * (r : ℤ)) = 1 := by
    have := hζ.pow_eq_one
    rw [Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, ← mul_assoc] at this
    rw [show (4 * (r : ℤ)) = ((2 * 2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast, this]
  have hz0 := ζ.ne_zero
  have hsq : ∀ n : ℤ, ((ζ ^ 2 : ℂˣ) : ℂ) ^ n = (ζ : ℂ) ^ (2 * n) := fun n => by
    rw [Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
  let G : ℕ → ℂ := fun n =>
    (ζ : ℂ) ^ ((n : ℤ) * n - a.1 * (a.1 + 2) - p.1 * (p.1 + 2) - 2)
  have hterm : ∀ e : Colour r,
      (((ζ ^ 2 : ℂˣ) : ℂ) - ((ζ ^ 2 : ℂˣ) : ℂ)⁻¹) *
        (if IsAdmissibleTriple r a.1 e.1 p.1 then colorWeight (ζ ^ 2) e.1 *
          (rootTwist ζ e / (rootTwist ζ a * rootTwist ζ p)) else 0) =
      if IsAdmissibleTriple r a.1 e.1 p.1 then G (e.1 + 2) - G e.1 else 0 := fun e => by
    split_ifs
    swap
    · rw [mul_zero]
    rw [colorWeight, (colour_le_and_even e).2.neg_one_pow, one_mul, qInt_natCast, ← mul_assoc,
      sub_mul_qNat_eq, hsq, hsq]
    simp only [rootTwist, G, ← zpow_add₀ hz0, ← zpow_sub₀ hz0, sub_mul]
    push_cast
    ring_nf
  rw [sum_congr rfl fun e _ => hterm e, sum_admissible_sub G]
  obtain ⟨hale, -⟩ := colour_le_and_even a
  obtain ⟨hple, -⟩ := colour_le_and_even p
  simp only [G, hsq]
  congr 1
  · rcases le_total (a.1 + p.1) (2 * (r - 2) - (a.1 + p.1)) with h | h
    · rw [min_eq_left h]
      push_cast
      ring_nf
    · rw [min_eq_right h, show ((2 * (r - 2) - (a.1 + p.1) + 2 : ℕ) : ℤ) =
        2 * r - (a.1 + p.1 + 2) by omega, show ((2 : ℤ) * r - (a.1 + p.1 + 2)) *
          (2 * r - (a.1 + p.1 + 2)) - a.1 * (a.1 + 2) - p.1 * (p.1 + 2) - 2 =
          4 * r * (r - (a.1 + p.1 + 2)) + (2 * (a.1 + 1) * (p.1 + 1)) by ring,
        zpow_add₀ hz0, zpow_mul, h4, one_zpow, one_mul]
      push_cast
      ring_nf
  · rw [show ∀ n : ℕ, ((n : ℤ) * n) = ((n : ℤ)) ^ 2 from fun n => by ring,
      show (((a.1 - p.1) + (p.1 - a.1) : ℕ) : ℤ) ^ 2 = ((a.1 : ℤ) - p.1) ^ 2 by
        rcases le_total a.1 p.1 with h | h
        · rw [show (((a.1 - p.1) + (p.1 - a.1) : ℕ) : ℤ) = -((a.1 : ℤ) - p.1) by omega, neg_sq]
        · rw [show (((a.1 - p.1) + (p.1 - a.1) : ℕ) : ℤ) = (a.1 : ℤ) - p.1 by omega]]
    push_cast
    ring_nf

/-! ### The parameters -/

variable {q : ℂˣ}

/-- The trihedral coefficients do not see the inversion of the parameter. -/
theorem triangleInv_inv_param (a b c : ℕ) : triangleInv r q⁻¹ a b c = triangleInv r q a b c := by
  simp only [triangleInv, thetaCoefficient, qFactorial_inv]

/-- The tetrahedral coefficients do not see the inversion of the parameter. -/
theorem tetrahedronTerm_inv_param (a b c d e f : ℕ) :
    tetrahedronTerm r q⁻¹ a b c d e f = tetrahedronTerm r q a b c d e f := by
  simp only [tetrahedronTerm, tetrahedralCoefficient, quantumSixJ, qFactorial_inv]

/-- The weights do not see the inversion of the parameter. -/
theorem colorWeight_inv_param (a : ℕ) : colorWeight q⁻¹ a = colorWeight q a := by
  simp only [colorWeight, qInt_inv]

/-- The eigenfunctions do not see the inversion of the parameter. -/
theorem loopVec_inv_param (i x : Fin 3 → Colour r) : loopVec q⁻¹ i x = loopVec q i x := by
  have e : ∀ j p, loopOp (r := r) q⁻¹ j p = loopOp q j p := fun j p => by
    funext f y
    simp only [loopOp, colorWeight_inv_param, triangleInv_inv_param, tetrahedronTerm_inv_param]
  simp only [loopVec, sMat, qNat_inv, e]

section Map

variable (σ : ℂ →+* ℂ)

open Classical in
/-- The trihedral coefficients under an endomorphism of `ℂ`. -/
theorem map_triangleInv (a b c : ℕ) :
    σ (triangleInv r q a b c) = triangleInv r (Units.map (σ : ℂ →* ℂ) q) a b c := by
  simp [triangleInv, apply_ite σ, map_thetaCoefficient]

open Classical in
/-- The tetrahedral coefficients under an endomorphism of `ℂ`. -/
theorem map_tetrahedronTerm (a b c d e f : ℕ) :
    σ (tetrahedronTerm r q a b c d e f) =
      tetrahedronTerm r (Units.map (σ : ℂ →* ℂ) q) a b c d e f := by
  simp [tetrahedronTerm, apply_ite σ, map_tetrahedralCoefficient]

/-- The eigenfunctions under an endomorphism of `ℂ`. -/
theorem map_loopVec (i x : Fin 3 → Colour r) :
    σ (loopVec q i x) = loopVec (Units.map (σ : ℂ →* ℂ) q) i x := by
  have hop : ∀ j p (f f' : (Fin 3 → Colour r) → ℂ), (∀ y, σ (f y) = f' y) →
      ∀ y, σ (loopOp q j p f y) = loopOp (Units.map (σ : ℂ →* ℂ) q) j p f' y :=
    fun j p f f' hf y => by
      simp only [loopOp, map_sum, map_mul, map_pow, map_colorWeight, map_triangleInv,
        map_tetrahedronTerm, hf]
  have hu : ∀ y, σ (unitVec (r := r) y) = unitVec y := fun y => by
    simp only [unitVec, apply_ite σ, map_one, map_zero]
  simp only [loopVec, sMat, map_sum, map_mul, map_qNat]
  refine sum_congr rfl fun p _ => sum_congr rfl fun s _ => sum_congr rfl fun u _ => ?_
  rw [hop 0 p _ _ (hop 1 s _ _ (hop 2 u _ _ hu))]

/-- The linked graphs under an endomorphism of `ℂ`. -/
theorem map_linkedThetas (t : Colour r → ℂ) (i x : Fin 3 → Colour r) :
    σ (linkedThetas q t i x) =
      linkedThetas (Units.map (σ : ℂ →* ℂ) q) (fun a => σ (t a)) i x := by
  simp only [linkedThetas, map_sum, map_mul, map_pow, map_div₀, map_colorWeight, map_triangleInv,
    map_tetrahedronTerm]

end Map

/-- The linked graphs do not see the inversion of the parameter. -/
theorem linkedThetas_inv_param (t : Colour r → ℂ) (i x : Fin 3 → Colour r) :
    linkedThetas q⁻¹ t i x = linkedThetas q t i x := by
  simp only [linkedThetas, colorWeight_inv_param, triangleInv_inv_param,
    tetrahedronTerm_inv_param]

/-- The sign exponent of a triangle under `q ↦ -q`: half the sum of its colours. -/
def halfSum (a b c : Colour r) : ℕ :=
  a.1 / 2 + b.1 / 2 + c.1 / 2

/-- The weights do not see the sign of the parameter. -/
theorem colorWeight_neg_param (a : Colour r) : colorWeight (-q) a.1 = colorWeight q a.1 := by
  rw [colorWeight, colorWeight, qInt_neg_unit, Nat.add_sub_cancel,
    (colour_le_and_even a).2.neg_one_pow, one_mul, one_mul]

open Classical in
/-- The trihedral coefficients under the change of the sign of the parameter. -/
theorem triangleInv_neg_param (a b c : Colour r) :
    triangleInv r (-q) a.1 b.1 c.1 = (-1) ^ halfSum a b c * triangleInv r q a.1 b.1 c.1 := by
  unfold triangleInv
  split_ifs with h
  swap
  · rw [mul_zero]
  obtain ⟨-, ha⟩ := colour_le_and_even a
  obtain ⟨-, hb⟩ := colour_le_and_even b
  obtain ⟨-, hc⟩ := colour_le_and_even c
  simp only [IsAdmissibleTriple, Nat.even_iff] at h ha hb hc
  have key := thetaCoefficient_neg_unit q (b.1 / 2 + c.1 / 2 - a.1 / 2)
    (a.1 / 2 + c.1 / 2 - b.1 / 2) (a.1 / 2 + b.1 / 2 - c.1 / 2)
  rw [show a.1 / 2 + c.1 / 2 - b.1 / 2 + (a.1 / 2 + b.1 / 2 - c.1 / 2) = a.1 by omega,
    show b.1 / 2 + c.1 / 2 - a.1 / 2 + (a.1 / 2 + b.1 / 2 - c.1 / 2) = b.1 by omega,
    show b.1 / 2 + c.1 / 2 - a.1 / 2 + (a.1 / 2 + c.1 / 2 - b.1 / 2) = c.1 by omega,
    show c.1 + (a.1 / 2 + b.1 / 2 - c.1 / 2) = halfSum a b c by unfold halfSum; omega] at key
  rw [key, mul_inv, ← inv_pow, inv_neg_one]

/-- The squares of the tetrahedral coefficients do not see the sign of the parameter. -/
theorem tetrahedronTerm_sq_neg_param (a b c d e f : Colour r) :
    tetrahedronTerm r (-q) a.1 b.1 c.1 d.1 e.1 f.1 ^ 2 =
      tetrahedronTerm r q a.1 b.1 c.1 d.1 e.1 f.1 ^ 2 := by
  unfold tetrahedronTerm
  split_ifs with h
  swap
  · rfl
  obtain ⟨u, hu⟩ := even_iff_two_dvd.1 (colour_le_and_even a).2
  obtain ⟨v, hv⟩ := even_iff_two_dvd.1 (colour_le_and_even b).2
  obtain ⟨w, hw⟩ := even_iff_two_dvd.1 (colour_le_and_even c).2
  obtain ⟨x, hx⟩ := even_iff_two_dvd.1 (colour_le_and_even d).2
  obtain ⟨y, hy⟩ := even_iff_two_dvd.1 (colour_le_and_even e).2
  obtain ⟨z, hz⟩ := even_iff_two_dvd.1 (colour_le_and_even f).2
  simp only [IsAdmissibleSextuple, IsAdmissibleTriple, hu, hv, hw, hx, hy, hz] at h
  simp only [hu, hv, hw, hx, hy, hz]
  rw [tetrahedralCoefficient_neg_unit q (by omega) (by omega) (by omega) (by omega), mul_pow,
    ← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]

/-- The sign of a triple under the change of the sign of the parameter. -/
theorem triInv_neg_unit (x : Fin 3 → Colour r) :
    triInv (-q) x = (-1) ^ halfSum (x 0) (x 1) (x 2) * triInv q x :=
  triangleInv_neg_param _ _ _

/-- The eigenfunctions change under the sign of the parameter as the triangle of their argument
does. -/
theorem loopVec_neg_unit (i x : Fin 3 → Colour r) :
    loopVec (-q) i x = (-1) ^ halfSum (x 0) (x 1) (x 2) * loopVec q i x := by
  let e : (Fin 3 → Colour r) → ℂ := fun y => (-1) ^ halfSum (y 0) (y 1) (y 2)
  have h2 : ∀ n : ℕ, ((-1 : ℂ) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  have h3 : ∀ n : ℕ, ((-1 : ℂ) ^ n) ^ 3 = (-1) ^ n := fun n => by rw [pow_succ, h2, one_mul]
  have h4 : ∀ n : ℕ, ((-1 : ℂ) ^ n) ^ 4 = 1 := fun n => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, one_pow]
  have hop : ∀ j p (f f' : (Fin 3 → Colour r) → ℂ), (∀ y, f' y = e y * f y) →
      ∀ y, loopOp (-q) j p f' y = e y * loopOp q j p f y := fun j p f f' hf y => by
    simp only [loopOp, mul_sum, colorWeight_neg_param, triangleInv_neg_param,
      tetrahedronTerm_sq_neg_param, hf]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    simp only [e, halfSum, pow_add, mul_pow]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add, Fin.reduceAdd,
        Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true] <;>
      ring_nf <;>
      simp only [pow_mul, h2, h3, h4, mul_one]
  have hu : ∀ y, unitVec (r := r) y = e y * unitVec y := fun y => by
    by_cases hy : y = fun _ => zeroColour
    · simp [e, hy, halfSum]
    · simp [unitVec, hy]
  have hs : ∀ a b : Colour r, sMat (-q) a b = sMat q a b := fun a b => by
    have h := qInt_neg_unit q ((a.1 + 1) * (b.1 + 1))
    rw [qInt_natCast, qInt_natCast, Even.neg_one_pow, one_mul] at h
    · exact h
    · have ha := (colour_le_and_even a).2
      have hb := (colour_le_and_even b).2
      rw [show (a.1 + 1) * (b.1 + 1) - 1 = a.1 * b.1 + a.1 + b.1 by
        rw [add_mul, mul_add]; omega]
      exact ((ha.mul_right _).add ha).add hb
  simp only [loopVec, hs, mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun s _ => sum_congr rfl fun u _ => ?_
  rw [hop 0 p _ _ (hop 1 s _ _ (hop 2 u _ _ hu))]
  ring

/-! ### The linked graphs are the eigenfunctions -/

section Family

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFiniteSemisimpleSpherical ℂ C] {J : Colour r → C}
  {x : ∀ a b c, triangleSpace (J a) (J b) (J c)}
  {y : ∀ a b c, dualTriangleSpace (J a) (J b) (J c)}

/-- **`loopVec` as linked graphs**, for twists whose Hopf links give the S-matrix. -/
theorem loopVec_eq_linkedThetas (hodd : Odd r) (hr : 3 ≤ r)
    (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r) (h : IsVertexFamily q J x y) {t : Colour r → ℂ}
    (ht : ∀ a, (RibbonCategory.twist (J a)).hom = t a • 𝟙 (J a)) (ι : J zeroColour ≅ 𝟙_ C)
    (hs : ∀ a p, hopfSum q t a p = sMat q a p) (hs' : ∀ a p, hopfSum q t⁻¹ a p = sMat q a p)
    (i z : Fin 3 → Colour r) :
    loopVec q i z = vertexFactor q r * triInv q i * linkedThetas q t i z := by
  classical
  have hz := qInt_ne_zero_of_root hq
  have hsupp : ∀ w : Fin 3 → Colour r, ¬IsAdmTriple w → linkedThetas q t i w = 0 := fun w hw => by
    rw [← linkValue_vertex h ht, (h.eq_zero (a := w 2) (b := w 1) (c := w 0) fun hadm => hw (by
      simp only [IsAdmTriple, IsAdmissibleTriple, Nat.even_iff] at hadm ⊢
      omega)).1, ← zero_smul ℂ (x (w 2) (w 1) (w 0)), linkValue_smul_left, zero_mul]
  have hfun := eq_smul_loopVec hodd hr hq i (linkedThetas q t i) hsupp fun j p => by
    rw [loopOp_linkedThetas h ht (by omega) hz ι]
    fin_cases j <;> simp [hs, hs']
  rw [linkedThetas_zeroColour (by omega) hz (h.twist_ne_zero ht)] at hfun
  by_cases hadm : IsAdmTriple i
  · change IsAdmissibleTriple r (i 0).1 (i 1).1 (i 2).1 at hadm
    rw [if_pos hadm] at hfun
    have hθ := thetaCoefficient_ne_zero (q := q) (by omega) hz hadm
    have := vertexFactor_ne_zero hr hq
    rw [congrFun hfun z, Pi.smul_apply, smul_eq_mul, triInv, triangleInv, if_pos hadm]
    field_simp
  · rw [loopVec_eq_zero hodd hr hq hadm,
      not_ne_iff.1 fun e => hadm ((triInv_ne_zero_iff hr hq i).1 e)]
    simp

/-- **The symmetry, from a vertex family**, for a parameter and twists that an endomorphism of
`ℂ` inverts. -/
theorem triInv_mul_loopVec_comm_of_family (hodd : Odd r) (hr : 3 ≤ r)
    (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r) (h : IsVertexFamily q J x y) {t : Colour r → ℂ}
    (ht : ∀ a, (RibbonCategory.twist (J a)).hom = t a • 𝟙 (J a)) (ι : J zeroColour ≅ 𝟙_ C)
    (hs : ∀ a p, hopfSum q t a p = sMat q a p) (hs' : ∀ a p, hopfSum q t⁻¹ a p = sMat q a p)
    (σ : ℂ →+* ℂ) (hσ : Units.map (σ : ℂ →* ℂ) q = q⁻¹) (hσt : ∀ a, σ (t a) = (t a)⁻¹)
    (i z : Fin 3 → Colour r) :
    triInv q z * loopVec q i z = triInv q i * loopVec q z i := by
  have e := loopVec_eq_linkedThetas hodd hr hq h ht ι hs hs'
  have hK : σ (vertexFactor q r) = vertexFactor q r := by
    rw [vertexFactor, map_inv₀, so3TuraevViroEta_sq_eq, map_div₀, map_neg, map_pow, map_sub,
      map_natCast]
    have hu : ∀ u : ℂˣ, σ (u : ℂ) = (Units.map (σ : ℂ →* ℂ) u : ℂˣ) := fun u => rfl
    rw [hu, hu, map_inv, hσ, inv_inv, sub_sq_comm]
  have hflip : loopVec q i z = vertexFactor q r * triInv q i * linkedThetas q t z i := by
    have := congrArg σ (e i z)
    rw [map_loopVec, map_mul, map_mul, hK, triInv, map_triangleInv, map_linkedThetas, hσ,
      loopVec_inv_param, triangleInv_inv_param, linkedThetas_inv_param,
      show (fun a => σ (t a)) = t⁻¹ from funext hσt] at this
    rw [linkedThetas_symm t z i, triInv]
    exact this
  rw [hflip, e z i]
  ring

end Family

/-! ### The symmetry at every root -/

open Sl2Level in
/-- **The symmetry of the eigenfunctions.** -/
theorem triInv_mul_loopVec_comm (hodd : Odd r) (hr : 3 ≤ r)
    (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r) (i x : Fin 3 → Colour r) :
    triInv q x * loopVec q i x = triInv q i * loopVec q x i := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ
    (C := (integer k).prop.FullSubcategory)
  set ζ : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * (k + 2))))
    (Complex.exp_ne_zero _) with hζ
  have hA2 : ζ ^ 2 = param k := by
    rw [← levelRoot_sq k]
    congr 1
    ext
    rw [CartanDatum.levelRoot, hζ, Units.val_mk0, Units.val_mk0,
      NaturalModule.weightDenominator_A1]
    push_cast
    ring_nf
  have hp := isPrimitiveRoot_param_sq (k := k)
  have ht : ∀ a : Colour (k + 2), (RibbonCategory.twist (colourObj a)).hom =
      rootTwist ζ a • 𝟙 (colourObj a) := fun a => by
    have e : twistValue k (2 * (colourIndexEquiv k a : ℕ)) = rootTwist ζ a := by
      rw [two_mul_colourIndexEquiv, twistValue, rootTwist, hζ, Units.val_mk0,
        ← Complex.exp_int_mul]
      push_cast
      congr 1
      ring
    rw [← e]
    exact ObjectProperty.hom_ext _ (twist_simpleObj _)
  have hinv : ∀ a p : Colour (k + 2),
      hopfSum (param k) (rootTwist ζ)⁻¹ a p = sMat (param k) a p := fun a p => by
    have e := hopfSum_twist hr (ζ := ζ⁻¹) (by
      rw [inv_pow, hA2, Units.val_inv_eq_inv_val, inv_pow]
      exact hp.inv) a p
    rw [inv_pow, hA2, sMat, qNat_inv] at e
    rw [sMat, ← e]
    simp only [hopfSum, colorWeight_inv_param, rootTwist, Pi.inv_apply, Units.val_inv_eq_inv_val,
      inv_zpow']
    simp only [zpow_neg]
  have hconj : starRingEnd ℂ (ζ : ℂ) = (ζ : ℂ)⁻¹ := by
    rw [hζ, Units.val_mk0, ← Complex.exp_conj, ← Complex.exp_neg]
    simp [neg_div, map_ofNat]
  have key : ∀ i x : Fin 3 → Colour (k + 2),
      triInv (param k) x * loopVec (param k) i x = triInv (param k) i * loopVec (param k) x i :=
    triInv_mul_loopVec_comm_of_family hodd hr hp isVertexFamily_colourVertex ht
      ((eqToIso (congrArg integerObj (Fin.ext (by simp [colourIndexEquiv])))) ≪≫
        (integerObj_zero_iso_unit k).some)
      (fun a p => by rw [← hA2]; exact hopfSum_twist hr (by rw [hA2]; exact hp) a p)
      hinv (starRingEnd ℂ)
      (by
        ext
        rw [Units.coe_map, ← hA2, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
        simp [hconj])
      fun a => by rw [rootTwist, map_zpow₀, hconj, inv_zpow]
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_apply_eq_of_isPrimitiveRoot (by omega) hp hq
  set q₁ : ℂˣ := Units.map ((σ : ℂ →+* ℂ) : ℂ →* ℂ) (param k)
  have h₁ : (q₁ : ℂ) ^ 2 = (q : ℂ) ^ 2 := by
    rw [← hσ, map_pow]
    rfl
  have key₁ : triInv q₁ x * loopVec q₁ i x = triInv q₁ i * loopVec q₁ x i := by
    have := congrArg (σ : ℂ →+* ℂ) (key i x)
    simpa only [map_mul, triInv, map_triangleInv, map_loopVec] using this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h₁ with h | h
  · rwa [← show q₁ = q from Units.ext h]
  · rw [show q = -q₁ from Units.ext (by simp [h])]
    simp only [triInv_neg_unit, loopVec_neg_unit]
    have hsign : ∀ (n : ℕ) (u v : ℂ), (-1) ^ n * u * ((-1) ^ n * v) = u * v := fun n u v => by
      rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rwa [hsign, hsign]

end TuraevViro.ShadowLink

end
