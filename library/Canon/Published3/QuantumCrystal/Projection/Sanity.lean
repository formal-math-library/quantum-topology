/-
Tests for the projection from the crystal of the negative part to the crystal of a module.
-/
import Canon.Published3.QuantumCrystal.Projection
import Canon.Crystal.Infinity.Sanity

/-!
# Tests for `u_∞`, `u_λ` and the projection `B(∞) → B(λ) ⊔ {0}`

The element `u_∞` is the only one of weight `0`, and it goes to `u_λ`. The class of a monomial
`f̃_{i₁} ⋯ f̃_{iᵣ} 1` goes to the class of `f̃_{i₁} ⋯ f̃_{iᵣ} u_λ`. The projection is onto `B(λ)`
and injective on the elements that do not go to `0`.
-/

namespace Published3.QuantumCrystalProjectionSanity

open _root_.QuantumGroup QuantumCrystal

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The element `u_∞` is the only element of `B(∞)` that is the class of an element of weight `0`.
-/
theorem eq_infinityElement (b : LusztigAlgebraB.crystal C) (x : LusztigAlgebraB.crystalLattice C)
    (hx : (x : LusztigAlgebraB C) ∈ LusztigAlgebraB.weightSpace C 0)
    (hb : b.1 = Submodule.Quotient.mk x) : b = infinityElement C :=
  Subtype.ext <| hb.trans (CrystalInfinitySanity.mk_eq_mk_one_of_mem_crystal C x hx (hb ▸ b.2))

/-- The map induced by `P ↦ P u_lam` sends `B(∞)` into `B(lam) ∪ {0}`. -/
theorem residueMap_mem_or (b : LusztigAlgebraB.crystal C) :
    residueMap W lam hlam b ∈ IntegrableModule.crystal W lam hlam ∨
      residueMap W lam hlam b = 0 := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rcases (IntegrableModule.RootForm.loopOutput C).mk_smul_vector_mem_or
    (IntegrableModule.labels W lam) ((LusztigAlgebraB.mk_mem_crystal_iff C x).mp hb) with h | h
  · exact Or.inl ((IntegrableModule.mk_mem_crystal_iff W lam hlam (latticeMap W lam hlam x)).mpr h)
  · exact Or.inr ((IntegrableModule.mk_eq_zero_iff W lam hlam (latticeMap W lam hlam x)).mpr h)

/-- An element of `B(∞)` goes to `0` exactly when the map induced by `P ↦ P u_lam` sends it to the
class zero. -/
theorem projection_eq_none_iff (b : LusztigAlgebraB.crystal C) :
    projection W lam hlam b = none ↔ residueMap W lam hlam b = 0 := by
  unfold projection
  split_ifs with h
  · exact iff_of_false not_false h.1
  · exact iff_of_true rfl ((residueMap_mem_or W lam hlam b).resolve_left h)

/-- An element `b` of `B(∞)` goes to the element `c` of `B(lam)` exactly when the map induced by
`P ↦ P u_lam` sends the class `b` to the class `c`. -/
theorem projection_eq_some_iff (b : LusztigAlgebraB.crystal C)
    (c : IntegrableModule.crystal W lam hlam) :
    projection W lam hlam b = some c ↔ residueMap W lam hlam b = c := by
  unfold projection
  split_ifs with h
  · rw [Option.some_inj, Subtype.ext_iff]
  · exact iff_of_false not_false fun h' => h (h' ▸ c.2)

/-- The element `u_∞` goes to `u_lam`. -/
theorem projection_infinityElement :
    projection W lam hlam (infinityElement C) = some (highestWeightElement W lam hlam) :=
  (projection_eq_some_iff W lam hlam _ _).mpr <|
    congrArg Submodule.Quotient.mk (Subtype.ext (one_smul (LusztigAlgebraB C) _))

/-- The class of a monomial `f̃_{i₁} ⋯ f̃_{iᵣ} 1` goes to the class of `f̃_{i₁} ⋯ f̃_{iᵣ} u_lam`. -/
theorem residueMap_monomial (w : List I) (x : LusztigAlgebraB.crystalLattice C)
    (hx : (x : LusztigAlgebraB C) = (w.map (LusztigAlgebraB.kashiwaraF C)).prod 1)
    (y : IntegrableModule.crystalLattice W lam hlam)
    (hy : (y : IntegrableModule W lam hlam) =
      (w.map (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam))).prod (IntegrableModule.vector W lam hlam)) :
    residueMap W lam hlam (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  refine (IntegrableModule.mk_eq_mk_iff W lam hlam (latticeMap W lam hlam x) y).mpr
    ((Submodule.Quotient.eq _).mpr ?_)
  rw [hy, IntegrableModule.kashiwaraF_eq]
  exact congrArg (· • IntegrableModule.vector W lam hlam - _) hx ▸
    (IntegrableModule.RootForm.loopOutput C).mono_smul_vector_sub_mem
      (IntegrableModule.labels W lam) w

/-- Every element of `B(lam)` is the image of an element of `B(∞)`. -/
theorem exists_projection_eq (c : IntegrableModule.crystal W lam hlam) :
    ∃ b, projection W lam hlam b = some c := by
  obtain ⟨c, hc0, w, y, hy, rfl⟩ := c
  exact ⟨⟨_, CrystalInfinitySanity.mk_monomial_mem_crystal C w⟩,
    (projection_eq_some_iff W lam hlam _ _).mpr (residueMap_monomial W lam hlam w _ rfl y hy)⟩

/-- Two elements of `B(∞)` with the same image in `B(lam)` are equal. -/
theorem eq_of_projection_eq (b b' : LusztigAlgebraB.crystal C)
    (c : IntegrableModule.crystal W lam hlam) (h : projection W lam hlam b = some c)
    (h' : projection W lam hlam b' = some c) : b = b' := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨b', hb'⟩ := b'
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ b'
  rw [projection_eq_some_iff] at h h'
  refine Subtype.ext ((Crystal.mk_eq_mk_iff x x').mpr
    ((IntegrableModule.RootForm.loopOutput C).mk_eq_of_mk_smul_vector_eq
      (IntegrableModule.labels W lam) ((LusztigAlgebraB.mk_mem_crystal_iff C x).mp hb)
      ((LusztigAlgebraB.mk_mem_crystal_iff C x').mp hb') (fun h0 => c.2.1 ?_) ?_))
  · exact h.symm.trans ((IntegrableModule.mk_eq_zero_iff W lam hlam (latticeMap W lam hlam x)).mpr h0)
  · exact (IntegrableModule.mk_eq_mk_iff W lam hlam (latticeMap W lam hlam x)
      (latticeMap W lam hlam x')).mp (h.trans h'.symm)

/-- For `n = ⟨h_i, lam⟩`, the class of the divided power `θ_i^(k)` goes to `0` exactly when
`k > n`. -/
theorem projection_dividedPower_eq_none_iff (i : I) (k : ℕ) (b : LusztigAlgebraB.crystal C)
    (x : LusztigAlgebraB.crystalLattice C)
    (hx : (x : LusztigAlgebraB C) = dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (LusztigAlgebraB.theta C i) k)
    (hb : b.1 = Submodule.Quotient.mk x) :
    projection W lam hlam b = none ↔ W.coroot i lam < k := by
  have h0 : residueMap W lam hlam b = 0 ↔
      (Submodule.Quotient.mk (dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) k • IntegrableModule.vector W lam hlam) :
        IntegrableModule.RootForm C (IntegrableModule.labels W lam) ⧸ (RatFunc.X : RatFunc ℚ) •
          IntegrableModule.RootForm.crystalLattice C (IntegrableModule.labels W lam)) = 0 := by
    rw [hb, ← hx]
    exact IntegrableModule.mk_eq_zero_iff W lam hlam (latticeMap W lam hlam x)
  rw [projection_eq_none_iff, h0]
  refine ⟨fun h => not_le.mp fun hk => ?_, fun hk => ?_⟩
  · exact (IntegrableModule.RootForm.mk_dividedPower_theta_smul_vector_mem_crystalImage C _ i
      ((IntegrableModule.le_labels_iff W hlam i k).mpr hk)).1 h
  · exact (congrArg Submodule.Quotient.mk
      (IntegrableModule.RootForm.dividedPower_theta_smul_vector_eq_zero C
        (IntegrableModule.labels W lam) i (not_le.mp fun h =>
          hk.not_ge ((IntegrableModule.le_labels_iff W hlam i k).mp h)))).trans
        (Submodule.Quotient.mk_zero _)

end Published3.QuantumCrystalProjectionSanity
