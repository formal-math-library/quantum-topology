/-
Tests for the automorphisms of a group von Neumann algebra given by characters.
-/
import Canon.Published2.GroupVonNeumann.Algebra.Sanity
import Canon.Published2.GroupVonNeumann.Character

/-!
# Tests for the automorphisms given by characters

Their values on the elements of the group and on matrix coefficients, the trace, the fixed points, and when
they are inner.
-/

namespace Published2.GroupVonNeumann.CharacterSanity

open _root_.GroupVonNeumann (GroupL2 delta groupTrace)

variable {G : Type*} [Group G]

/-- Value. The character `χ` multiplies the matrix coefficient of an operator at `r` and `s` by
`χ (r * s⁻¹)`. -/
theorem characterAut_delta (χ : G →* Circle) (x : (algebra G).toStarSubalgebra) (r s : G) :
    (characterAut χ x : GroupL2 G →L[ℂ] GroupL2 G) (delta s) r =
      χ (r * s⁻¹) * (x : GroupL2 G →L[ℂ] GroupL2 G) (delta s) r := by
  have h : (star (mulUnitary χ : GroupL2 G →L[ℂ] GroupL2 G)) (delta s) = (χ s : ℂ)⁻¹ • delta s := by
    rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv]
    ext k
    rw [mulUnitary_apply]
    obtain rfl | hk := eq_or_ne k s
    · simp
    · simp [_root_.GroupVonNeumann.delta_apply_ne hk]
  show (χ r : ℂ) * (x : GroupL2 G →L[ℂ] GroupL2 G)
    (star (mulUnitary χ : GroupL2 G →L[ℂ] GroupL2 G) (delta s)) r = _
  rw [h, map_smul, map_mul, map_inv]
  simp [mul_assoc]

/-- Value. The character `χ` multiplies the element `g` of the group by `χ g`. -/
theorem characterAut_ofGroup (χ : G →* Circle) (g : G) :
    characterAut χ (ofGroup G g : (algebra G).toStarSubalgebra) =
      (χ g : ℂ) • (ofGroup G g : (algebra G).toStarSubalgebra) := by
  refine Subtype.ext (_root_.GroupVonNeumann.ext_delta fun s => ?_)
  ext r
  rw [characterAut_delta]
  show _ * (leftRegular G g).1 (delta s) r = χ g * (leftRegular G g).1 (delta s) r
  rw [RegularSanity.leftRegular_delta]
  obtain rfl | h := eq_or_ne r (g * s)
  · rw [mul_inv_cancel_right]
  · rw [_root_.GroupVonNeumann.delta_apply_ne h, mul_zero, mul_zero]

/-- Example. For numbers `z a` of absolute value `1` the von Neumann algebra of a free group has an
automorphism that multiplies every letter `a` by `z a`. -/
theorem characterAut_freeGroup {α : Type*} (z : α → Circle) (a : α) :
    characterAut (FreeGroup.lift z) (ofGroup _ (FreeGroup.of a) : (algebra (FreeGroup α)).toStarSubalgebra) =
      (z a : ℂ) • (ofGroup _ (FreeGroup.of a) : (algebra (FreeGroup α)).toStarSubalgebra) := by
  rw [characterAut_ofGroup, FreeGroup.lift_apply_of]

/-- Property. Different characters give different automorphisms. -/
theorem characterAut_injective : Function.Injective (characterAut (G := G)) := fun χ χ' h => by
  ext g
  have h₁ := (characterAut_ofGroup χ g).symm.trans
    ((DFunLike.congr_fun h _).trans (characterAut_ofGroup χ' g))
  exact smul_left_injective ℂ (AlgebraSanity.linearIndependent_ofGroup.ne_zero g) h₁

/-- Property. The automorphisms preserve the trace. -/
theorem groupTrace_characterAut (χ : G →* Circle) (x : (algebra G).toStarSubalgebra) :
    groupTrace (characterAut χ x : GroupL2 G →L[ℂ] GroupL2 G) =
      groupTrace (x : GroupL2 G →L[ℂ] GroupL2 G) := by
  rw [_root_.GroupVonNeumann.groupTrace_eq, _root_.GroupVonNeumann.groupTrace_eq, characterAut_delta]
  simp

/-- Property. The fixed points of the automorphism given by `χ` are the von Neumann algebra of the kernel
of `χ`. -/
theorem characterAut_eq_self_iff (χ : G →* Circle) (x : (algebra G).toStarSubalgebra) :
    characterAut χ x = x ↔ (x : GroupL2 G →L[ℂ] GroupL2 G) ∈ subgroupAlgebra χ.ker := by
  obtain ⟨F, hF⟩ := AlgebraSanity.mem_algebra_iff_exists.1 x.2
  rw [AlgebraSanity.mem_subgroupAlgebra_iff x.2]
  constructor
  · intro h g hg
    have h₁ := characterAut_delta χ x g 1
    rw [h, inv_one, mul_one] at h₁
    by_contra h₂
    exact hg (Circle.ext ((mul_eq_right₀ h₂).1 h₁.symm))
  · intro h
    refine Subtype.ext (_root_.GroupVonNeumann.ext_delta fun s => ?_)
    ext r
    rw [characterAut_delta, hF]
    by_cases hr : r * s⁻¹ ∈ χ.ker
    · rw [MonoidHom.mem_ker.1 hr, Circle.coe_one, one_mul]
    · have h₁ := h _ hr
      rw [hF, inv_one, mul_one] at h₁
      rw [h₁, mul_zero]

/-- Property. For an ICC group only the trivial character gives an inner automorphism. -/
theorem eq_one_of_isICC (hG : IsICC G) {χ : G →* Circle} {u : unitary (algebra G).toStarSubalgebra}
    (h : characterAut χ = Unitary.conjStarAlgAut ℂ _ u) : χ = 1 := by
  obtain ⟨F, hF⟩ := AlgebraSanity.mem_algebra_iff_exists.1 (u : (algebra G).toStarSubalgebra).2
  have key : ∀ g k, F (g * k * g⁻¹) = χ g * F k := fun g k => by
    have h₁ : (χ g : ℂ) • (ofGroup G g * u : (algebra G).toStarSubalgebra) = u * ofGroup G g := by
      rw [← smul_mul_assoc, ← characterAut_ofGroup, h, Unitary.conjStarAlgAut_apply, mul_assoc,
        Unitary.coe_star_mul_self, mul_one]
    have h₂ : (χ g : ℂ) * (leftRegular G g).1 ((u : (algebra G).toStarSubalgebra).1 (delta 1)) (g * k) =
        (u : (algebra G).toStarSubalgebra).1 ((leftRegular G g).1 (delta 1)) (g * k) :=
      congrArg (fun x : (algebra G).toStarSubalgebra => x.1 (delta 1) (g * k)) h₁
    rw [RegularSanity.leftRegular_delta, RegularSanity.leftRegular_apply, hF, hF] at h₂
    simpa using h₂.symm
  have h0 : ∀ k, k ≠ 1 → F k = 0 := fun k hk => by
    by_contra h₀
    have h₁ := ((lp.memℓp ((u : (algebra G).toStarSubalgebra).1 (delta 1))).summable
      (by norm_num)).tendsto_cofinite_zero
    have h₂ := h₁.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (norm_pos_iff.2 h₀) (ENNReal.toReal 2)))
    refine hG k hk ((Filter.eventually_cofinite.1 h₂).subset fun b hb => ?_)
    obtain ⟨c, rfl⟩ := isConj_iff.1 hb
    rw [Set.mem_ofPred_eq, hF, inv_one, mul_one, key, norm_mul, Circle.norm_coe, one_mul]
    exact lt_irrefl _
  have h1 : F 1 ≠ 0 := fun h₁ => by
    have h₂ : (u : (algebra G).toStarSubalgebra) = 0 :=
      Subtype.ext (_root_.GroupVonNeumann.ext_delta fun s => by
        ext r
        rw [hF]
        obtain h₃ | h₃ := eq_or_ne (r * s⁻¹) 1
        · rw [h₃, h₁]; rfl
        · rw [h0 _ h₃]; rfl)
    have h₃ := Unitary.coe_star_mul_self u
    rw [h₂, mul_zero] at h₃
    exact zero_ne_one ((congrArg (fun x : (algebra G).toStarSubalgebra => x.1 (delta 1) 1) h₃).trans
      (_root_.GroupVonNeumann.delta_apply_self 1))
  ext g
  have h₁ := key g 1
  rw [mul_one, mul_inv_cancel] at h₁
  exact (mul_eq_right₀ h1).1 h₁.symm

/-- Non-example. The conjugation by an element `h` of the group that is not central is not given by a
character. -/
theorem characterAut_ne {h : G} (hh : h ∉ Subgroup.center G) (χ : G →* Circle) :
    characterAut χ ≠ Unitary.conjStarAlgAut ℂ _ (ofGroup G h) := fun H => by
  refine hh (Subgroup.mem_center_iff.2 fun g => ?_)
  by_contra hg
  have h₁ := (characterAut_ofGroup χ g).symm.trans (DFunLike.congr_fun H _)
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv,
    ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← map_mul, ← map_mul] at h₁
  have h₂ : (χ g : ℂ) * (leftRegular G g).1 (delta 1) g = (leftRegular G (h * g * h⁻¹)).1 (delta 1) g :=
    congrArg (fun x : (algebra G).toStarSubalgebra => x.1 (delta 1) g) h₁
  rw [RegularSanity.leftRegular_delta, RegularSanity.leftRegular_delta, mul_one, mul_one,
    _root_.GroupVonNeumann.delta_apply_self, _root_.GroupVonNeumann.delta_apply_ne fun e => hg
      (eq_mul_inv_iff_mul_eq.1 e), mul_one] at h₂
  exact Circle.coe_ne_zero _ h₂

end Published2.GroupVonNeumann.CharacterSanity
