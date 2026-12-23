/-
Tests for the standard representation of the dihedral group of order six.
-/
import Canon.Published2.DihedralRep
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Irreducible

/-!
# Tests for the standard representation of the dihedral group of order six

* The group permutes the vertices of the triangle.
* The character, and faithfulness.
* The representation is irreducible over a field exactly when the characteristic is not three.
* Over a field with a primitive third root of unity it is the representation of Serre's book, in
  which the rotation is diagonal.
-/

namespace Published2.DihedralRep.Sanity

open Matrix

/-- The vectors from the centre of the triangle to its vertices. -/
def vertex : ZMod 3 → Fin 2 → ℤ :=
  ![![1, 0], ![0, 1], ![-1, -1]]

/-- Value. The rotation `r i` sends the vertex `j` to the vertex `i + j`. -/
theorem standardMatrix_r_mulVec (i j : ZMod 3) :
    standardMatrix (.r i) *ᵥ vertex j = vertex (i + j) := by
  decide +revert

/-- Value. The reflection `sr i` sends the vertex `j` to the vertex `1 - (i + j)`. -/
theorem standardMatrix_sr_mulVec (i j : ZMod 3) :
    standardMatrix (.sr i) *ᵥ vertex j = vertex (1 - (i + j)) := by
  decide +revert

/-- Property. Different symmetries have different matrices. -/
theorem injective_standardMatrix : Function.Injective standardMatrix := by
  decide

/-- Link. The representation is the action of the matrices on column vectors. -/
theorem standardRep_apply (k : Type*) [CommRing k] (g : DihedralGroup 3) (v : Fin 2 → k) :
    standardRep k g v = (standardMatrix g).map (Int.cast : ℤ → k) *ᵥ v :=
  rfl

/-- Value. The character is `2` at the identity, `-1` at the other rotations and `0` at the
reflections. -/
theorem trace_standardRep (k : Type*) [CommRing k] (i : ZMod 3) :
    LinearMap.trace k _ (standardRep k (.r i)) = (if i = 0 then 2 else -1) ∧
      LinearMap.trace k _ (standardRep k (.sr i)) = 0 := by
  have h (g : DihedralGroup 3) :
      LinearMap.trace k _ (standardRep k g) = ((standardMatrix g).trace : k) :=
    (Matrix.trace_toLin'_eq _).trans (AddMonoidHom.map_trace (Int.castRingHom k) _).symm
  have h1 : ∀ i : ZMod 3, (standardMatrix (.r i)).trace = (if i = 0 then 2 else -1) ∧
    (standardMatrix (.sr i)).trace = 0 := by decide
  rw [h, h, (h1 i).1, (h1 i).2]
  refine ⟨?_, Int.cast_zero⟩
  split_ifs <;> norm_num

/-- Value. The rotation `r 1` in coordinates. -/
theorem standardRep_r_one {k : Type*} [CommRing k] (x y : k) :
    standardRep k (.r 1) ![x, y] = ![-y, x - y] := by
  rw [standardRep_apply, show standardMatrix (.r 1) = !![0, -1; 1, -1] by decide]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]

/-- Value. The reflection `sr 0` in coordinates. -/
theorem standardRep_sr_zero {k : Type*} [CommRing k] (x y : k) :
    standardRep k (.sr 0) ![x, y] = ![y, x] := by
  rw [standardRep_apply, show standardMatrix (.sr 0) = !![0, 1; 1, 0] by decide]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Property. Over a field the representation is irreducible exactly when `3` is not zero. -/
theorem isIrreducible_standardRep_iff (k : Type*) [Field k] :
    (standardRep k).IsIrreducible ↔ (3 : k) ≠ 0 := by
  refine ⟨fun h h3 => ?_, fun h3 => ?_⟩
  · let S : Submodule k (Fin 2 → k) :=
      LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : Fin 2 => k) 0 + LinearMap.proj 1)
    have hS (v : Fin 2 → k) : v ∈ S ↔ v 0 + v 1 = 0 := Iff.rfl
    have h1 : ∀ (g : DihedralGroup 3) (j : Fin 2),
        standardMatrix g 0 j + standardMatrix g 1 j =
          1 + 3 * ((standardMatrix g 0 j + standardMatrix g 1 j) / 3) := by decide
    let L : Subrepresentation (standardRep k) :=
      { toSubmodule := S
        apply_mem_toSubmodule := fun g v hv => by
          rw [hS] at hv ⊢
          have h2 (j : Fin 2) : (standardMatrix g 0 j : k) + standardMatrix g 1 j = 1 := by
            have h4 := congrArg (Int.cast : ℤ → k) (h1 g j)
            push_cast at h4
            rw [h4, h3, zero_mul, add_zero]
          simp only [standardRep_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.map_apply]
          linear_combination hv + v 0 * h2 0 + v 1 * h2 1 }
    rcases eq_bot_or_eq_top L with hL | hL
    · have h5 : ![1, -1] ∈ L := (hS _).2 (by simp)
      rw [hL] at h5
      exact one_ne_zero (congrFun ((Submodule.mem_bot k).1 h5) 0)
    · have h5 : ![1, 0] ∈ L := hL ▸ Submodule.mem_top
      simpa using (hS _).1 h5
  · have : Nontrivial (Subrepresentation (standardRep k)) :=
      ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
    refine ⟨fun W => or_iff_not_imp_left.2 fun hW => ?_⟩
    let S := W.toSubmodule
    have hr {x y : k} (h : ![x, y] ∈ S) : ![-y, x - y] ∈ S :=
      standardRep_r_one x y ▸ W.apply_mem_toSubmodule (.r 1) h
    have hs {x y : k} (h : ![x, y] ∈ S) : ![y, x] ∈ S :=
      standardRep_sr_zero x y ▸ W.apply_mem_toSubmodule (.sr 0) h
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff S).1 fun h =>
      hW (Subrepresentation.toSubmodule_injective h)
    obtain ⟨x, y, rfl⟩ : ∃ x y, v = ![x, y] :=
      ⟨v 0, v 1, funext fun i => by fin_cases i <;> rfl⟩
    have h10 : ![(1 : k), 0] ∈ S := by
      by_cases hxy : x = y
      · subst hxy
        have hx : x ≠ 0 := fun h => hv0 (by simp [h])
        convert S.smul_mem (-x)⁻¹ (hr hv) using 1
        ext i
        fin_cases i <;> simp [hx]
      · have h1 : ![(1 : k), -1] ∈ S := by
          convert S.smul_mem (x - y)⁻¹ (S.sub_mem hv (hs hv)) using 1
          ext i
          fin_cases i
          · simp [sub_ne_zero.2 hxy]
          · change -1 = (x - y)⁻¹ * (y - x)
            rw [← neg_sub x y, mul_neg, inv_mul_cancel₀ (sub_ne_zero.2 hxy)]
        apply hs
        convert S.smul_mem (3 : k)⁻¹ (S.sub_mem (hr h1) h1) using 1
        ext i
        fin_cases i
        · simp
        · simp
          field_simp
          norm_num
    have h01 : ![(0 : k), 1] ∈ S := hs h10
    refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun v _ => ?_)
    convert S.add_mem (S.smul_mem (v 0) h10) (S.smul_mem (v 1) h01) using 1
    ext i
    fin_cases i <;> simp

/-- Property. Let `w` be a primitive third root of unity. In a suitable basis the rotation `r 1` is
the diagonal matrix with the entries `w`, `w⁻¹`, and the reflection `sr 0` exchanges the basis
vectors. -/
theorem exists_diagonal (k : Type*) [Field k] (h3 : (3 : k) ≠ 0) {w : k} (hw : w ^ 2 + w + 1 = 0) :
    ∃ b : Module.Basis (Fin 2) k (Fin 2 → k), standardRep k (.r 1) (b 0) = w • b 0 ∧
      standardRep k (.r 1) (b 1) = w⁻¹ • b 1 ∧ standardRep k (.sr 0) (b 0) = b 1 ∧
        standardRep k (.sr 0) (b 1) = b 0 := by
  have hw0 : w⁻¹ = -w - 1 := by
    have : w ≠ 0 := fun h => by simp [h] at hw
    field_simp
    linear_combination hw
  have hli : LinearIndependent k ![![1, -w], ![-w, 1]] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Pi.zero_apply] at h0 h1
    have ht : t = 0 := by
      refine (mul_eq_zero.1 (?_ : 3 * t = 0)).resolve_left h3
      linear_combination (1 - w) * (h1 + w * h0) + (t * (2 - w)) * hw
    exact ⟨by simpa [ht] using h0, ht⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨(standardRep_r_one _ _).trans ?_, (standardRep_r_one _ _).trans ?_,
    standardRep_sr_zero _ _, standardRep_sr_zero _ _⟩
  · ext i
    fin_cases i
    · simp
    · simp
      linear_combination hw
  · rw [hw0]
    ext i
    fin_cases i
    · simp
      linear_combination hw
    · simp

end Published2.DihedralRep.Sanity
