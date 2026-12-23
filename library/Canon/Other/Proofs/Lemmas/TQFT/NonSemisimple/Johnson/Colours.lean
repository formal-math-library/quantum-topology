import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TraceNondegenerate
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.WeightAdditive
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Simple
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DualPair
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.WeightShift
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TensorDecomposition

/-!
# Colours and coupons for states with non-vanishing values

A module `V_a`, with `a` irrational, maps to its products with a loop `V_j ⊗ V_j*` through every
shift of the parameter by an even integer of absolute value less than `2 r - 1`, and with any
further non-zero module of degree zero once a periodicity module is allowed beside it. These maps
split, so their contractions with the retractions have modified trace `d(a) ≠ 0`.

## Main results

* `Canon.UnrolledWeightModule.exists_hom_loop`: the shifts through a loop.
* `Canon.UnrolledWeightModule.exists_periodicity_shift`: one periodicity module for all shifts.
* `Canon.UnrolledWeightModule.exists_contraction`: coupons with non-zero contraction.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {a b c j : ℂ} {X Y Z : UnrolledWeightModule r}

/-! ### Irrational parameters -/

omit [r.AtLeastTwo] in
/-- An irrational parameter is no integer. -/
lemma ne_intCast_of_irrational (ha : ∀ t : ℚ, a ≠ t) (n : ℤ) : a ≠ n := fun h =>
  ha n (by rw [h]; simp)

omit [r.AtLeastTwo] in
/-- Rational shifts of an irrational parameter are irrational. -/
lemma irrational_add (ha : ∀ t : ℚ, a ≠ t) (q : ℚ) : ∀ t : ℚ, a + q ≠ t := fun t h =>
  ha (t - q) (by push_cast; linear_combination h)

/-! ### Non-zero morphisms -/

/-- A module that is not zero has a non-zero vector. -/
lemma nontrivial_of_not_isZero (hX : ¬ IsZero X) : Nontrivial X.obj := by
  by_contra h
  have : Subsingleton X.obj := not_nontrivial_iff_subsingleton.1 h
  exact hX ((IsZero.iff_id_eq_zero _).2 (eq_of_linearMap_eq (LinearMap.ext fun x =>
    Subsingleton.elim _ _)))

/-- Tensoring a non-zero vector with a highest one gives a highest vector. -/
lemma isHighest_tmul {v : X.obj} {w : Y.obj} {k l : ℂ} (hv : IsHighest X k v)
    (hw : IsHighest Y l w) : IsHighest (X ⊗ Y) (k + l) (v ⊗ₜ[ℂ] w) := by
  refine ⟨tmul_mem_weightSpace hv.1 hw.1, fun h => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ X.obj, φ v ≠ 0 := by
      by_contra! h0
      exact hv.2.1 ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h0)
    have := congrArg (fun t => TensorProduct.lid ℂ Y.obj (TensorProduct.map φ LinearMap.id t)) h
    simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_zero, smul_eq_zero,
      LinearMap.id_apply] at this
    exact this.elim hφ hw.2.1
  · rw [action_E_tmul, hv.2.2, hw.2.2, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]

/-- A module with a non-zero vector is not zero. -/
lemma not_isZero_of_isHighest {v : X.obj} {l : ℂ} (hv : IsHighest X l v) : ¬ IsZero X := fun h =>
  hv.2.1 (congrArg (fun f : X ⟶ X => linearMap f v) ((IsZero.iff_id_eq_zero X).1 h))

/-- A product of modules that are not zero is not zero. -/
theorem not_isZero_tensor (hX : ¬ IsZero X) (hY : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) :=
  have ⟨_, _, hv⟩ := exists_isHighest (nontrivial_of_not_isZero hX)
  have ⟨_, _, hw⟩ := exists_isHighest (nontrivial_of_not_isZero hY)
  not_isZero_of_isHighest (isHighest_tmul hv hw)

/-- A highest vector of weight `a + r - 1` gives a non-zero morphism out of `V_a`. -/
lemma exists_hom_of_isHighest {v : X.obj} {l : ℂ} (hv : IsHighest X l v)
    (hl : l = a + r - 1) : ∃ f : highestWeightModule r a ⟶ X, f ≠ 0 := by
  have hw : v ∈ weightSpace X.obj (hwWeight r a (0 : ℕ)) := by
    rw [show hwWeight r a (0 : ℕ) = l by rw [hl, hwWeight]; push_cast; ring]
    exact hv.1
  refine ⟨highestMap v hw hv.2.2, fun h => hv.2.1 ?_⟩
  have := highestMap_single v hw hv.2.2 ⟨0, NeZero.pos r⟩
  rw [h] at this
  refine Eq.trans ?_ (this.symm.trans rfl)
  simp

/-- The highest vector of `V_a`. -/
lemma isHighest_single_zero (a : ℂ) :
    IsHighest (highestWeightModule r a) (a + r - 1)
      (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · rw [show a + r - 1 = hwWeight r a (0 : ℕ) by simp [hwWeight]]
    exact single_mem_weightSpace a ⟨0, NeZero.pos r⟩
  · exact one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin r => ℂ) _ 1).symm.trans
      (congrFun h ⟨0, NeZero.pos r⟩))
  · exact (highestWeightModule_E _).trans (hwE_single_zero (NeZero.pos r))

/-- The product of `V_a` with a module of highest weight `l` receives `V_(a + l)`. -/
theorem exists_hom_tensor_highest (a : ℂ) {w : Y.obj} {l : ℂ} (hw : IsHighest Y l w) :
    ∃ f : highestWeightModule r (a + l) ⟶ highestWeightModule r a ⊗ Y, f ≠ 0 :=
  exists_hom_of_isHighest (isHighest_tmul (isHighest_single_zero a) hw) (by ring)

/-- `V_a ⊗ V_b` receives `V_(a + b + r - 1 - 2 i)` for each `i < r`. -/
theorem exists_hom_tensor_typical (a b : ℂ) {i : ℕ} (hi : i < r) :
    ∃ f : highestWeightModule r (a + b + (r - 1) - 2 * i) ⟶
      highestWeightModule r a ⊗ highestWeightModule r b, f ≠ 0 :=
  have ⟨_, h0, hw, hE⟩ := exists_highest_tensor a b hi
  exists_hom_of_isHighest ⟨hw, h0, hE⟩ (by simp only [hwWeight]; push_cast; ring)

/-- A morphism out of `V_b`, non-zero, composed with a non-zero morphism into a product of `V_b`
is non-zero. -/
theorem exists_hom_trans (hb : ∀ n : ℤ, b ≠ n)
    (f : highestWeightModule r b ⟶ highestWeightModule r a ⊗ Y) (hf : f ≠ 0)
    (g : highestWeightModule r c ⟶ highestWeightModule r b ⊗ Z) (hg : g ≠ 0) :
    ∃ h : highestWeightModule r c ⟶ highestWeightModule r a ⊗ (Y ⊗ Z), h ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_retraction hb hf
  refine ⟨g ≫ f ▷ Z ≫ (α_ _ _ _).hom, fun h => hg ?_⟩
  have := congrArg (· ≫ (α_ _ _ _).inv ≫ p ▷ Z) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, hp, id_whiskerRight,
    Category.comp_id, zero_comp] at this
  exact this

/-- The dual of `V_j` is `V_(-j)`. -/
theorem nonempty_iso_rightDual (hj : ∀ n : ℤ, j ≠ n) :
    Nonempty (highestWeightModule r (-j) ≅
      ((highestWeightModule r j)ᘁ : UnrolledWeightModule r)) := by
  set o : Fin r := ⟨r - 1, by have := NeZero.pos r; omega⟩
  set D : UnrolledWeightModule r := (highestWeightModule r j)ᘁ
  have hv : IsHighest D (-j + r - 1) (LinearMap.proj o : Module.Dual ℂ (Fin r → ℂ)) := by
    refine ⟨mem_weightSpace.2 (LinearMap.ext fun (v : Fin r → ℂ) => ?_), fun h => ?_,
      LinearMap.ext fun (v : Fin r → ℂ) => ?_⟩
    · show hwDualAction r j H (LinearMap.proj o) v = _
      rw [hwDualAction_apply, antipode_H, map_neg, hwAction_H]
      simp [hwDiag_apply, hwWeight, o, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne r))]
      show _ = (-j + (r : ℂ) - 1) * v ⟨r - 1, _⟩
      ring
    · simpa using LinearMap.congr_fun (show (LinearMap.proj o : Module.Dual ℂ (Fin r → ℂ)) = 0
        from h) (Pi.single o 1)
    · show hwDualAction r j E (LinearMap.proj o) v = 0
      rw [hwDualAction_apply, antipode_E, map_neg, map_mul, hwAction_E, LinearMap.neg_apply,
        Module.End.mul_apply, map_neg, LinearMap.proj_apply,
        hwE_apply_last _ _ _ (by simp [o]; omega), neg_zero]
  obtain ⟨f, hf⟩ := exists_hom_of_isHighest (a := -j) hv rfl
  have hinj := injective_of_ne_zero (.inl fun n h => hj (-n) (by
    push_cast; linear_combination -h)) hf
  have hbij : Function.Bijective (linearMap f) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℂ (Fin r → ℂ) = Module.finrank ℂ (Module.Dual ℂ (Fin r → ℂ)) from
        Subspace.dual_finrank_eq.symm)).1 hinj⟩
  have := isIso_of_bijective hbij
  exact ⟨asIso f⟩

/-- Through a loop `V_j ⊗ V_j*` the parameter `a` shifts by `2 s` for every `|s| < r`. -/
theorem exists_hom_loop (ha : ∀ t : ℚ, a ≠ t) (hj : ∀ n : ℤ, j ≠ n) {s : ℤ} (hs : |s| < r) :
    ∃ f : highestWeightModule r (a + 2 * s) ⟶ highestWeightModule r a ⊗
      (highestWeightModule r j ⊗ ((highestWeightModule r j)ᘁ : UnrolledWeightModule r)),
      f ≠ 0 := by
  obtain ⟨e⟩ := nonempty_iso_rightDual (r := r) hj
  obtain ⟨i, i', hi, hi', hsum⟩ : ∃ i i' : ℕ, i < r ∧ i' < r ∧
      ((i : ℤ) + i') = (r : ℤ) - 1 - s := by
    rw [abs_lt] at hs
    exact ⟨min (r - 1) ((r : ℤ) - 1 - s).toNat,
      ((r : ℤ) - 1 - s).toNat - min (r - 1) ((r : ℤ) - 1 - s).toNat,
      by omega, by omega, by omega⟩
  have hsum' : (i : ℂ) + i' = (r : ℂ) - 1 - s := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hsum
  have shift : ∀ b : ℂ, (∀ n : ℤ, a + b ≠ n) →
      ∃ f : highestWeightModule r (a + 2 * s) ⟶ highestWeightModule r a ⊗
        (highestWeightModule r b ⊗ highestWeightModule r (-b)), f ≠ 0 := fun b hb => by
    obtain ⟨f, hf⟩ := exists_hom_tensor_typical (r := r) a b hi
    obtain ⟨g, hg⟩ := exists_hom_tensor_typical (r := r) (a + b + (r - 1) - 2 * i) (-b) hi'
    obtain ⟨h, hh⟩ := exists_hom_trans
      (fun n h => hb (n - r + 1 + 2 * i) (by push_cast; linear_combination h)) f hf g hg
    exact (show a + b + ((r : ℂ) - 1) - 2 * i + -b + ((r : ℂ) - 1) - 2 * i' = a + 2 * s by
      linear_combination -2 * hsum') ▸ ⟨h, hh⟩
  by_cases hp : ∀ n : ℤ, a + j ≠ n
  · obtain ⟨f, hf⟩ := shift j hp
    refine ⟨f ≫ _ ◁ (_ ◁ e.hom), fun h => hf ?_⟩
    rwa [← cancel_mono (highestWeightModule r a ◁ (highestWeightModule r j ◁ e.hom)), zero_comp]
  · push Not at hp
    obtain ⟨m, hm⟩ := hp
    obtain ⟨f, hf⟩ : ∃ f : highestWeightModule r (a + 2 * s) ⟶ highestWeightModule r a ⊗
        (highestWeightModule r (-j) ⊗ highestWeightModule r j), f ≠ 0 := by
      have := shift (-j) fun n h =>
        ha ((n + m) / 2) (by push_cast; linear_combination (h + hm) / 2)
      rwa [neg_neg] at this
    refine ⟨f ≫ _ ◁ ((β_ _ _).hom ≫ _ ◁ e.hom), fun h => hf ?_⟩
    rwa [← cancel_mono (highestWeightModule r a ◁
      ((β_ (highestWeightModule r (-j)) (highestWeightModule r j)).hom ≫
        highestWeightModule r j ◁ e.hom)), zero_comp]

/-- One periodicity module beside a module of degree zero lets a loop realise every shift of the
parameter by `0` and `± 2`. -/
theorem exists_periodicity_shift (hr : 3 ≤ r) (hX : ¬ IsZero X)
    (hX0 : weightDegree (r := r) 0 X) :
    ∃ n : ℤ, ∀ {a j : ℂ}, (∀ t : ℚ, a ≠ t) → (∀ n : ℤ, j ≠ n) → ∀ s : ℤ, |s| ≤ 1 →
      ∃ f : highestWeightModule r (a + 2 * s) ⟶ highestWeightModule r a ⊗
        ((X ⊗ (periodicity r).obj ⟨n⟩) ⊗
          (highestWeightModule r j ⊗ ((highestWeightModule r j)ᘁ : UnrolledWeightModule r))),
        f ≠ 0 := by
  obtain ⟨l, w, hw⟩ := exists_isHighest (nontrivial_of_not_isZero hX)
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, l = 2 * t := by
    have := hX0 l ((Submodule.ne_bot_iff _).2 ⟨w, hw.1, hw.2.1⟩)
    obtain ⟨t, ht⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff l).1 this)
    exact ⟨t, by rw [← ht, zsmul_eq_mul, mul_comm]⟩
  have hpos : 0 < halfOrder r ∧ halfOrder r ≤ r := by
    rw [halfOrder]; split_ifs with h
    · obtain ⟨k, hk⟩ := h; omega
    · omega
  set h : ℤ := (halfOrder r : ℤ) with hh
  set n : ℤ := -((2 * t + h) / (2 * h))
  refine ⟨n, fun {a j} ha hj s hs => ?_⟩
  obtain ⟨f₁, hf₁⟩ := exists_hom_tensor_highest (r := r) a hw
  have hline : IsHighest ((periodicity r).obj ⟨n⟩) (2 * ((h * n : ℤ) : ℂ)) (show ℂ from 1) := by
    refine ⟨?_, one_ne_zero (α := ℂ), ?_⟩
    · rw [hh, ← periodicity_weight]
      exact mem_weightSpace_lineModule _ _
    · refine (lineModule_action _ E (1 : ℂ)).trans ?_
      rw [lineCharacter, lift_E]
      exact zero_smul ℂ _
  obtain ⟨f₂, hf₂⟩ := exists_hom_tensor_highest (r := r) (a + 2 * (t : ℂ)) hline
  have ha₁ : ∀ q : ℚ, a + 2 * (t : ℂ) ≠ q := by
    simpa using irrational_add ha (2 * t : ℚ)
  obtain ⟨f₁₂, hf₁₂⟩ := exists_hom_trans (ne_intCast_of_irrational ha₁) f₁ hf₁ f₂ hf₂
  have ha₂ : ∀ q : ℚ, a + 2 * (t : ℂ) + 2 * ((h * n : ℤ) : ℂ) ≠ q := by
    simpa using irrational_add ha₁ (2 * (h * n) : ℚ)
  have hu : |s - (t + h * n)| < r := by
    have h1 := Int.emod_add_mul_ediv (2 * t + h) (2 * h)
    have h2 := Int.emod_nonneg (2 * t + h) (show 2 * h ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (2 * t + h) (show 0 < 2 * h by omega)
    have h4 : h * n * 2 = -(2 * h * ((2 * t + h) / (2 * h))) := by simp only [n]; ring
    rw [abs_le] at hs
    rw [abs_lt]
    omega
  obtain ⟨f₃, hf₃⟩ := exists_hom_loop (r := r) ha₂ hj hu
  obtain ⟨f, hf⟩ := exists_hom_trans (ne_intCast_of_irrational ha₂) f₁₂ hf₁₂ f₃ hf₃
  exact (show a + 2 * (t : ℂ) + 2 * ((h * n : ℤ) : ℂ) + 2 * ((s - (t + h * n) : ℤ) : ℂ) =
    a + 2 * s by push_cast; ring) ▸ ⟨f, hf⟩

/-! ### Contractions -/

/-- Tensoring on the left keeps surjective maps surjective. -/
lemma epi_whiskerLeft (A : UnrolledWeightModule r) {f : X ⟶ Y}
    (hf : Function.Surjective (linearMap f)) : Epi (A ◁ f) :=
  epi_of_surjective (LinearMap.lTensor_surjective A.obj hf)

/-- Tensoring on the left keeps injective maps injective. -/
lemma mono_whiskerLeft (A : UnrolledWeightModule r) {f : X ⟶ Y}
    (hf : Function.Injective (linearMap f)) : Mono (A ◁ f) :=
  mono_of_injective (Module.Flat.lTensor_preserves_injective_linearMap _ hf)

/-- A non-zero morphism out of `V_a` lifts along an epimorphism and prolongs along a monomorphism
to coupons whose contraction is the identity. -/
theorem exists_contraction (ha : ∀ n : ℤ, a ≠ n) {A B C : UnrolledWeightModule r}
    {g : highestWeightModule r a ⟶ A} (hg : g ≠ 0) (e : B ⟶ A) [Epi e] (m : A ⟶ C) [Mono m] :
    ∃ (Ψ : highestWeightModule r a ⟶ B) (Ψ' : C ⟶ highestWeightModule r a),
      Ψ ≫ e = g ∧ Ψ ≫ e ≫ m ≫ Ψ' = 𝟙 _ := by
  have := projective_highestWeightModule (r := r) ha
  obtain ⟨Ψ', h⟩ := exists_retraction ha (f := g ≫ m) fun h =>
    hg ((cancel_mono m).1 (h.trans zero_comp.symm))
  exact ⟨Projective.factorThru g e, Ψ', Projective.factorThru_comp _ _,
    by rw [← Category.assoc, Projective.factorThru_comp, ← Category.assoc, h]⟩

/-! ### Twists -/

end Canon.UnrolledWeightModule

end
