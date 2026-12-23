import Canon.Other.Proofs.Lemmas.Subfactor.FrameIndex
import Canon.Other.Proofs.Subfactor.HigherRelativeCommutant
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The union of a Jones tower

The algebraic union of the algebras of a Jones tower, with its faithful trace and the images of
the higher relative commutants.
-/

noncomputable section

open scoped ComplexOrder

universe u

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

instance : DirectedSystem T.obj (fun _ _ h => T.inclLE h) where
  map_self _ x := by rw [T.inclLE_self]; rfl
  map_map _ _ _ h h' x := by rw [← T.inclLE_trans h h']; rfl

/-- The union of the algebras of a tower. -/
abbrev Union : Type u :=
  DirectLimit T.obj (fun _ _ h => T.inclLE h)

/-- The inclusion of an algebra of a tower in the union. -/
def toUnion (n : ℕ) : T.obj n →⋆ₐ[ℂ] T.Union where
  __ := DirectLimit.Algebra.of T.obj (fun _ _ h => T.inclLE h) n
  map_star' x := (DirectLimit.star_def n x).symm

theorem toUnion_inclLE {m n : ℕ} (h : m ≤ n) (x : T.obj m) :
    T.toUnion n (T.inclLE h x) = T.toUnion m x :=
  DirectLimit.Algebra.of_f (f := fun _ _ h => T.inclLE h) h x

theorem toUnion_incl (n : ℕ) (x : T.obj n) : T.toUnion (n + 1) (T.incl n x) = T.toUnion n x := by
  conv_rhs => rw [← T.toUnion_inclLE n.le_succ x]
  rw [T.inclLE_succ le_rfl, T.inclLE_self, StarAlgHom.comp_id]

theorem exists_toUnion (x : T.Union) : ∃ n X, T.toUnion n X = x := by
  induction x using DirectLimit.induction with
  | _ n X => exact ⟨n, X, rfl⟩

/-- The trace on the union. -/
def unionTr : T.Union →ₗ[ℂ] ℂ :=
  DirectLimit.Module.lift ℂ ℕ T.obj (fun _ _ h => T.inclLE h) (fun n => tr (M := T.obj n))
    fun _ _ h x => T.tr_inclLE h x

theorem unionTr_toUnion (n : ℕ) (x : T.obj n) : T.unionTr (T.toUnion n x) = tr x :=
  rfl

theorem toUnion_injective (n : ℕ) : Function.Injective (T.toUnion n) :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    refine eq_zero_of_trace_star_mul_self_re_le_zero ?_
    rw [← T.unionTr_toUnion, map_mul, hx, mul_zero, map_zero]
    simp

theorem unionTr_one : T.unionTr 1 = 1 := by
  rw [← map_one (T.toUnion 0), T.unionTr_toUnion, tr_one]

theorem unionTr_mul_comm (x y : T.Union) : T.unionTr (x * y) = T.unionTr (y * x) := by
  obtain ⟨m, X, rfl⟩ := T.exists_toUnion x
  obtain ⟨n, Y, rfl⟩ := T.exists_toUnion y
  rw [← T.toUnion_inclLE (le_max_left m n) X, ← T.toUnion_inclLE (le_max_right m n) Y, ← map_mul,
    ← map_mul, T.unionTr_toUnion, T.unionTr_toUnion, tr_mul_comm]

theorem unionTr_star_mul_self_pos (x : T.Union) (hx : x ≠ 0) : 0 < T.unionTr (star x * x) := by
  obtain ⟨n, X, rfl⟩ := T.exists_toUnion x
  rw [← map_star, ← map_mul, T.unionTr_toUnion]
  exact tr_star_mul_self_pos X fun h => hx (by rw [h, map_zero])

/-- Elements of a subalgebra with the same trace against all of it are equal. -/
theorem eq_of_unionTr_mul_eq {S : StarSubalgebra ℂ T.Union} {x y : T.Union} (hx : x ∈ S)
    (hy : y ∈ S) (h : ∀ z ∈ S, T.unionTr (z * x) = T.unionTr (z * y)) : x = y := by
  by_contra hne
  have h0 := T.unionTr_star_mul_self_pos (x - y) (sub_ne_zero.2 hne)
  rw [mul_sub, map_sub, h _ (star_mem (sub_mem hx hy)), sub_self] at h0
  exact lt_irrefl _ h0

/-- The higher relative commutant `P_i′ ∩ P_j` in the union; `ℂ` for `j < i`. -/
def commutantRegion (i j : ℕ) : StarSubalgebra ℂ T.Union :=
  if h : i ≤ j then (T.higherRelativeCommutant h).map (T.toUnion j) else ⊥

theorem mem_commutantRegion {i j : ℕ} (h : i ≤ j) {x : T.Union} :
    x ∈ T.commutantRegion i j ↔ ∃ X ∈ T.higherRelativeCommutant h, T.toUnion j X = x := by
  rw [commutantRegion, dif_pos h]
  exact Iff.rfl

theorem toUnion_mem_commutantRegion_iff {i j : ℕ} (h : i ≤ j) {X : T.obj j} :
    T.toUnion j X ∈ T.commutantRegion i j ↔ X ∈ T.higherRelativeCommutant h := by
  rw [T.mem_commutantRegion h]
  exact ⟨fun ⟨Y, hY, hYX⟩ => T.toUnion_injective j hYX ▸ hY, fun hX => ⟨X, hX, rfl⟩⟩

theorem mem_higherRelativeCommutant_mono {i i' j j' : ℕ} (h : i ≤ j) (hi : i' ≤ i) (hj : j ≤ j')
    {X : T.obj j} (hX : X ∈ T.higherRelativeCommutant h) :
    T.inclLE hj X ∈ T.higherRelativeCommutant ((hi.trans h).trans hj) := by
  rw [T.mem_higherRelativeCommutant_iff] at hX ⊢
  intro a
  rw [← T.inclLE_trans (hi.trans h) hj, ← T.inclLE_trans hi h, StarAlgHom.comp_apply,
    StarAlgHom.comp_apply, ← map_mul, ← map_mul, hX]

theorem commutantRegion_mono {i i' j j' : ℕ} (hi : i' ≤ i) (hj : j ≤ j') :
    T.commutantRegion i j ≤ T.commutantRegion i' j' := by
  by_cases h : i ≤ j
  · intro x hx
    obtain ⟨X, hX, rfl⟩ := (T.mem_commutantRegion h).1 hx
    rw [← T.toUnion_inclLE hj]
    exact (T.toUnion_mem_commutantRegion_iff _).2 (T.mem_higherRelativeCommutant_mono h hi hj hX)
  · rw [commutantRegion, dif_neg h]
    exact bot_le

theorem commutantRegion_eq_bot {i j : ℕ} (h : j ≤ i) : T.commutantRegion i j = ⊥ := by
  by_cases h' : i ≤ j
  · obtain rfl := le_antisymm h h'
    refine le_bot_iff.1 fun x hx => ?_
    obtain ⟨X, hX, rfl⟩ := (T.mem_commutantRegion h').1 hx
    have hc : X ∈ Set.center (T.obj j) := Semigroup.mem_center_iff.2 fun a => by
      simpa using (T.mem_higherRelativeCommutant_iff le_rfl X).1 hX a
    rw [IIOneFactor.center_eq] at hc
    obtain ⟨c, rfl⟩ := hc
    rw [AlgHomClass.commutes]
    exact algebraMap_mem _ c
  · rw [commutantRegion, dif_neg h']

/-- `P_i′ ∩ P_j` and `P_k′ ∩ P_l` commute for `j ≤ k`. -/
theorem commute_commutantRegion {i j k l : ℕ} (h : j ≤ k) {x y : T.Union}
    (hx : x ∈ T.commutantRegion i j) (hy : y ∈ T.commutantRegion k l) : Commute x y := by
  by_cases hkl : k ≤ l
  · obtain ⟨Y, hY, rfl⟩ := (T.mem_commutantRegion hkl).1 hy
    obtain ⟨X, rfl⟩ : ∃ X, T.toUnion j X = x := by
      by_cases hij : i ≤ j
      · obtain ⟨X, -, rfl⟩ := (T.mem_commutantRegion hij).1 hx
        exact ⟨X, rfl⟩
      · rw [commutantRegion, dif_neg hij] at hx
        obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hx
        exact ⟨algebraMap ℂ _ c, AlgHomClass.commutes _ c⟩
    rw [← T.toUnion_inclLE (h.trans hkl)]
    refine Commute.map ?_ (T.toUnion l)
    rw [← T.inclLE_trans h hkl, StarAlgHom.comp_apply]
    exact (T.mem_higherRelativeCommutant_iff hkl Y).1 hY _
  · rw [commutantRegion, dif_neg hkl] at hy
    obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hy
    exact (Algebra.commutes c x).symm

end Canon.Subfactor.JonesTower

end
