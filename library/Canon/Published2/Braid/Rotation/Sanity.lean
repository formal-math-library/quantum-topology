import Canon.Published2.Braid.Rotation
import Canon.Braid.Representative
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.Generators
import Canon.Lemmas.Braid.Geometric

/-!
# Tests of the rotation of braids

The rotation about the vertical axis is computed on generators and words.  It is an involution,
it is conjugation by the Garside element, it keeps the exponent sum and reverses the numbering of
the strands, and it is what a half turn of space does to geometric braids.
-/

namespace Published2.RotationSanity

open _root_.Braid Published2.Braid
open scoped ContDiff

variable {n : ℕ}

/-! ### Values -/

/-- The generators are taken in the opposite order. -/
theorem rotation_σ_rev (i : Fin (n - 1)) :
    rotation n (BraidGroup.σ i) = BraidGroup.σ i.rev :=
  BraidGroup.lift_σ _ _ _ i

/-- The generator `σ i` goes to `σ (n - 2 - i)`. -/
theorem rotation_σ (i : Fin (n - 1)) :
    rotation n (BraidGroup.σ i) = BraidGroup.σ ⟨n - 2 - i.val, by omega⟩ :=
  (rotation_σ_rev i).trans
    (congrArg BraidGroup.σ (Fin.ext (by rw [Fin.val_rev]; simp only; omega)))

/-- On four strands the first and the last generator are exchanged, and signs are kept. -/
theorem rotation_four :
    rotation 4 (BraidGroup.σ 0 * BraidGroup.σ 1 * (BraidGroup.σ 2)⁻¹) =
      BraidGroup.σ 2 * BraidGroup.σ 1 * (BraidGroup.σ 0)⁻¹ := by
  rw [map_mul, map_mul, map_inv, rotation_σ, rotation_σ, rotation_σ]
  rfl

/-- The rotation of the braid of a word is the braid of the word with the opposite places. -/
theorem rotation_mk (w : List (Fin (n - 1) × Bool)) :
    rotation n (BraidGroup.mk n (FreeGroup.mk w)) =
      BraidGroup.mk n (FreeGroup.mk (w.map (Prod.map Fin.rev id))) := by
  have h : (rotation n).comp (BraidGroup.mk n) = (BraidGroup.mk n).comp (FreeGroup.map Fin.rev) :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of, BraidGroup.mk_of,
        BraidGroup.mk_of, rotation_σ_rev]
  exact (DFunLike.congr_fun h (FreeGroup.mk w)).trans
    (congrArg (BraidGroup.mk n) FreeGroup.map.mk)

/-- The rotation is the only homomorphism with its values on the generators. -/
theorem eq_rotation (φ : BraidGroup n →* BraidGroup n)
    (h : ∀ i : Fin (n - 1), φ (BraidGroup.σ i) = BraidGroup.σ i.rev) : φ = rotation n :=
  BraidGroup.hom_ext fun i => (h i).trans (rotation_σ_rev i).symm

/-- On at most two strands nothing changes. -/
theorem rotation_of_le_two (hn : n ≤ 2) (β : BraidGroup n) : rotation n β = β := by
  refine DFunLike.congr_fun (eq_rotation (MonoidHom.id _) fun i => ?_).symm β
  rw [MonoidHom.id_apply]
  exact congrArg BraidGroup.σ (Fin.ext (by rw [Fin.val_rev]; omega))

/-- On three or more strands the rotation moves the first generator. -/
theorem rotation_ne (hn : 3 ≤ n) :
    rotation n (BraidGroup.σ ⟨0, by omega⟩) ≠ BraidGroup.σ ⟨0, by omega⟩ := by
  rw [rotation_σ]
  intro h
  have := congrArg Fin.val (BraidGroup.σ_injective n h)
  simp only at this
  omega

/-! ### Properties -/

/-- The rotation is an involution. -/
theorem rotation_rotation (β : BraidGroup n) : rotation n (rotation n β) = β := by
  have h : (rotation n).comp (rotation n) = MonoidHom.id (BraidGroup n) :=
    BraidGroup.hom_ext fun i => by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, rotation_σ_rev, rotation_σ_rev, Fin.rev_rev]
  exact DFunLike.congr_fun h β

/-- The rotation is conjugation by the Garside element. -/
theorem rotation_eq_conj (β : BraidGroup n) : rotation n β = (garside n)⁻¹ * β * garside n := by
  have h : rotation n = (MulAut.conj (garside n)⁻¹).toMonoidHom :=
    (eq_rotation _ fun i => by
      rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv]
      exact Braid.garside_inv_mul_σ_mul_garside i).symm
  rw [h, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, inv_inv]

/-- The rotation keeps the exponent sum. -/
theorem exponentSum_rotation (β : BraidGroup n) :
    BraidGroup.exponentSum n (rotation n β) = BraidGroup.exponentSum n β := by
  rw [rotation_eq_conj, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]

/-- The rotation reverses the numbering of the strands. -/
theorem toPerm_rotation (β : BraidGroup n) (k : Fin n) :
    BraidGroup.toPerm n (rotation n β) k.rev = (BraidGroup.toPerm n β k).rev := by
  rw [rotation_eq_conj, map_mul, map_mul, map_inv, toPerm_garside, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev, Equiv.Perm.inv_def, Fin.revPerm_symm,
    Fin.revPerm_apply]

/-! ### The half turn of space -/

/-- The half turn of space about the vertical axis through the middle of the points
`0, …, n - 1`. -/
noncomputable def turn (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[n - 1 - p 0, -p 1, p 2]

/-- The place opposite to `k` is `n - 1 - k`. -/
theorem coe_rev (k : Fin n) : (k.rev.val : ℂ) = n - 1 - k.val := by
  have h : k.rev.val + k.val + 1 = n := by rw [Fin.val_rev]; omega
  have h' : (k.rev.val : ℂ) + k.val + 1 = n := by exact_mod_cast h
  linear_combination h'

/-- The half turn of the letter at the opposite place, seen from the other side. -/
theorem halfTurn_rev (a : Fin (n - 1) × Bool) (k : Fin n) (s : ℝ) :
    halfTurn (Prod.map Fin.rev id a) k.rev s = n - 1 - halfTurn a k s := by
  obtain ⟨i, b⟩ := a
  have hn : ((n - 1 : ℕ) : ℂ) = n - 1 := Nat.cast_pred (by have := i.isLt; omega)
  have hi := coe_rev i
  rw [hn] at hi
  by_cases h0 : k.val = i.val
  · rw [halfTurn_left (i, b) h0, halfTurn_right _ (by simp [Fin.val_rev]; omega)]
    simp only [Prod.map_apply, id_eq]
    rw [hi]
    ring
  · by_cases h1 : k.val = i.val + 1
    · rw [halfTurn_right (i, b) h1, halfTurn_left _ (by simp [Fin.val_rev]; omega)]
      simp only [Prod.map_apply, id_eq]
      rw [hi]
      ring
    · rw [halfTurn_other (i, b) h0 h1, halfTurn_other _ (by simp [Fin.val_rev]; omega)
        (by simp [Fin.val_rev]; omega), coe_rev k]

/-- The strands of the word with the opposite places, seen from the other side. -/
theorem strand_map_rev (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    strand (w.map (Prod.map Fin.rev id)) k.rev t = n - 1 - strand w k t := by
  induction w generalizing k t with
  | nil => exact coe_rev k
  | cons a w ih =>
    rw [List.map_cons, strand_cons, strand_cons]
    split_ifs
    · exact halfTurn_rev a k t
    · have h := toPerm_rotation (BraidGroup.σ a.1) k
      rw [rotation_σ_rev, BraidGroup.toPerm_σ, BraidGroup.toPerm_σ] at h
      rw [← ih]
      exact congrArg (fun j => strand _ j (t - 1)) h

/-- The half turn of a union of graphs of curves over the height. -/
theorem image_turn_graphs (f : Fin n → ℝ → ℂ) :
    turn n '' {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ p = !₂[(f k s).re, (f k s).im, 1 - s]} =
      {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(n - 1 - f k.rev s).re, (n - 1 - f k.rev s).im, 1 - s]} := by
  have key : ∀ (k : Fin n) (s : ℝ), turn n !₂[(f k s).re, (f k s).im, 1 - s] =
      !₂[(n - 1 - f k s).re, (n - 1 - f k s).im, 1 - s] := by
    intro k s
    simp [turn]
  ext p
  constructor
  · rintro ⟨q, ⟨k, s, h0, h1, rfl⟩, rfl⟩
    exact ⟨k.rev, s, h0, h1, by rw [Fin.rev_rev, key]⟩
  · rintro ⟨k, s, h0, h1, rfl⟩
    exact ⟨_, ⟨k.rev, s, h0, h1, rfl⟩, key _ _⟩

/-- The half turn of the geometric braid of a word is the geometric braid of the word with the
opposite places. -/
theorem image_turn_geometricBraid (w : List (Fin (n - 1) × Bool)) :
    turn n '' geometricBraid w = geometricBraid (w.map (Prod.map Fin.rev id)) := by
  refine (image_turn_graphs fun k s => strand w k (w.length * s)).trans ?_
  unfold geometricBraid
  simp only [← strand_map_rev, Fin.rev_rev, List.length_map]

/-- **The rotation is the half turn of space.**  When `S` is a geometric braid of the class `β`,
the half turn of `S` about the vertical axis through the middle of its strands is a geometric
braid of the class `rotation n β`. -/
theorem isGeometricBraidOf_rotation {β : BraidGroup n} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsGeometricBraidOf β S) : IsGeometricBraidOf (rotation n β) (turn n '' S) := by
  obtain ⟨w, Γ, hb, hΓ, hend, hinj, hbd, h0, h1⟩ := h
  refine ⟨w.map (Prod.map Fin.rev id), fun v k s => n - 1 - Γ v k.rev s, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [← hb, rotation_mk]
  · exact fun k => contDiff_const.sub (hΓ k.rev)
  · intro v hv k
    refine ⟨?_, ?_⟩
    · show (n : ℂ) - 1 - Γ v k.rev 0 = k.val
      rw [(hend v hv k.rev).1, coe_rev]
      ring
    · show (n : ℂ) - 1 - Γ v k.rev 1 = n - 1 - Γ 0 k.rev 1
      rw [(hend v hv k.rev).2]
  · intro v hv s hs a a' haa'
    exact Fin.rev_injective (hinj v hv s hs (sub_right_injective haa'))
  · intro v hv s hs k
    obtain ⟨h1, h2, h3⟩ := hbd v hv s hs k.rev
    show -1 / 2 < ((n : ℂ) - 1 - Γ v k.rev s).re ∧ ((n : ℂ) - 1 - Γ v k.rev s).re < n - 1 / 2 ∧
      |((n : ℂ) - 1 - Γ v k.rev s).im| < 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
      Complex.one_re, Complex.one_im, zero_sub, sub_zero, abs_neg]
    exact ⟨by linarith, by linarith, h3⟩
  · rw [← image_turn_geometricBraid, h0, image_turn_graphs]
  · rw [h1, image_turn_graphs]

end Published2.RotationSanity
