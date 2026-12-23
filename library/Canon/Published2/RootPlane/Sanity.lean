import Canon.Lemmas.Links2.RootPlane.Rotations
import Canon.Published2.RootPlane
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Tests of root planes

On the Lie algebra of a compact group there is an invariant inner product, and then a root plane is
a plane that the torus turns. For the rotations of space about an axis the plane orthogonal to the
axis is a root plane, but neither the axis nor all of space is one.
-/

namespace Published2.RootPlaneSanity

open RootPlane

/-! ### The rotations of space -/

/-- The horizontal plane is a root plane of the rotations about the vertical axis. -/
theorem isRootPlane_plane : IsRootPlane axis plane := by
  have : Nontrivial plane := ⟨⟨![1, 0, 0], rfl⟩, 0, fun h => one_ne_zero (α := ℝ)
    (congrFun (congrArg Subtype.val h) 0)⟩
  refine ⟨.mk fun N hN => ?_, fun h => ?_⟩
  · obtain ⟨v, hv, hv0⟩ : ∃ v ∈ N, v ≠ 0 := by
      by_contra! h
      exact hN ((LieSubmodule.eq_bot_iff N).2 h)
    have hw : ⁅axisVector, v⁆ ∈ N := N.lie_mem hv
    have hwv : (⁅axisVector, v⁆ : plane).1 = ![-v.1 1, v.1 0, 0] := lie_axisVector v.1
    have hpos : v.1 0 ^ 2 + v.1 1 ^ 2 ≠ 0 := fun h => hv0 <| Subtype.ext <| funext fun i => by
      have h0 : v.1 0 = 0 := by nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
      have h1 : v.1 1 = 0 := by nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
      fin_cases i
      exacts [h0, h1, v.2]
    refine eq_top_iff.2 fun y _ => ?_
    have hy : y = ((y.1 0 * v.1 0 + y.1 1 * v.1 1) / (v.1 0 ^ 2 + v.1 1 ^ 2)) • v +
        ((y.1 1 * v.1 0 - y.1 0 * v.1 1) / (v.1 0 ^ 2 + v.1 1 ^ 2)) • ⁅axisVector, v⁆ := by
      refine Subtype.ext (funext fun i => ?_)
      change y.1 i = (y.1 0 * v.1 0 + y.1 1 * v.1 1) / (v.1 0 ^ 2 + v.1 1 ^ 2) * v.1 i +
        (y.1 1 * v.1 0 - y.1 0 * v.1 1) / (v.1 0 ^ 2 + v.1 1 ^ 2) * (⁅axisVector, v⁆ : plane).1 i
      rw [hwv]
      fin_cases i
      · change y.1 0 = _ / _ * v.1 0 + _ / _ * -v.1 1
        field_simp
        ring
      · change y.1 1 = _ / _ * v.1 1 + _ / _ * v.1 0
        field_simp
        ring
      · change y.1 2 = _ / _ * v.1 2 + _ / _ * 0
        rw [show y.1 2 = 0 from y.2, show v.1 2 = 0 from v.2, mul_zero, mul_zero, add_zero]
    rw [hy]
    exact N.add_mem (N.smul_mem _ hv) (N.smul_mem _ hw)
  · have := congrArg Subtype.val (h.trivial axisVector ⟨![1, 0, 0], rfl⟩)
    have h1 := congrFun ((lie_axisVector ![1, 0, 0]).symm.trans this) 1
    exact one_ne_zero h1

/-- The axis itself is no root plane: its action on itself is zero. -/
theorem not_isRootPlane_axisSpace : ¬IsRootPlane axis axisSpace := fun h =>
  h.not_isTrivial ⟨fun x y => Subtype.ext <| by
    change ⁅(x : Rotations), (y : Rotations)⁆ = 0
    rw [lie_eq, x.2.1, x.2.2, y.2.1, y.2.2]
    funext i
    fin_cases i <;> simp <;> rfl⟩

/-- All of space is no root plane: it is not irreducible. -/
theorem not_isRootPlane_top : ¬IsRootPlane axis (⊤ : LieSubmodule ℝ axis Rotations) := fun h => by
  have := h.isIrreducible
  rcases eq_bot_or_eq_top (plane.comap (LieSubmodule.incl ⊤)) with h' | h'
  · have hmem : (⟨![1, 0, 0], trivial⟩ : (⊤ : LieSubmodule ℝ axis Rotations)) ∈
        plane.comap (LieSubmodule.incl ⊤) := (rfl : (0 : ℝ) = 0)
    rw [h', LieSubmodule.mem_bot] at hmem
    exact one_ne_zero (α := ℝ) (congrFun (congrArg Subtype.val hmem) 0)
  · have hmem : (⟨![0, 0, 1], trivial⟩ : (⊤ : LieSubmodule ℝ axis Rotations)) ∈
        plane.comap (LieSubmodule.incl ⊤) := h' ▸ LieSubmodule.mem_top _
    exact one_ne_zero (α := ℝ) hmem

/-! ### Compact Lie algebras -/

section Compact

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {t : LieSubalgebra ℝ L}
  {P : LieSubmodule ℝ t L} (B : LinearMap.BilinForm ℝ L)

include B in
/-- Over the reals, an operator on an irreducible subspace that is symmetric for an inner product
and commutes with the action is a number. -/
theorem exists_eq_smul (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    [LieModule.IsIrreducible ℝ t P] (T : P →ₗ[ℝ] P) (hT : ∀ x y : P, B (T x) y = B x (T y))
    (hcomm : ∀ (x : t) (y : P), T ⁅x, y⁆ = ⁅x, T y⁆) : ∃ c : ℝ, ∀ y, T y = c • y := by
  let core : InnerProductSpace.Core ℝ P :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => hsymm y x
      re_inner_nonneg := fun x => by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · exact (hpos x fun h => hx (Subtype.ext h)).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra h
        exact (hpos x fun h' => h (Subtype.ext h')).ne' hx }
  let : NormedAddCommGroup P := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ P := InnerProductSpace.ofCore core.toCore
  have hsym : T.IsSymmetric := hT
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Module.End.eigenspace T c ≠ ⊥ := by
    by_contra! h
    have := hsym.subsingleton_of_no_eigenvalue_finiteDimensional h
    exact bot_ne_top (α := LieSubmodule ℝ t P) (Subsingleton.elim _ _)
  let N : LieSubmodule ℝ t P :=
    { Module.End.eigenspace T c with
      lie_mem := fun {x y} hy => by
        have hy' : T y = c • y := Module.End.mem_eigenspace_iff.1 hy
        refine Module.End.mem_eigenspace_iff.2 ?_
        rw [hcomm, hy', lie_smul] }
  have hN : N = ⊤ := (eq_bot_or_eq_top N).resolve_left fun h => hc (congrArg (·.toSubmodule) h)
  refine ⟨c, fun y => Module.End.mem_eigenspace_iff.1 ?_⟩
  exact (hN ▸ LieSubmodule.mem_top y : y ∈ N)

/-- For an inner product that is invariant, as on the Lie algebra of a compact group, and an abelian
subalgebra `t`, a root plane is a plane. The elements of `t` turn it, and `α` is the root. -/
theorem exists_rotation (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hinv : ∀ x y z : L, B ⁅x, y⁆ z = -B y ⁅x, z⁆) (habel : ∀ x y : t, ⁅x, y⁆ = 0)
    (hP : IsRootPlane t P) : Module.finrank ℝ P = 2 ∧ ∃ α : t →ₗ[ℝ] ℝ, α ≠ 0 ∧
      ∀ (x : t) (v : P), ⁅x, ⁅x, v⁆⁆ = -(α x ^ 2) • v := by
  have := hP.isIrreducible
  obtain ⟨b, hb⟩ : ∃ b : P →ₗ[ℝ] P →ₗ[ℝ] ℝ, ∀ v w, b v w = B v w :=
    ⟨B.domRestrict₁₂ P.toSubmodule P.toSubmodule, fun _ _ => rfl⟩
  have hcomm : ∀ (x y : t) (v : P), ⁅x, ⁅y, v⁆⁆ = ⁅y, ⁅x, v⁆⁆ := fun x y v => by
    rw [leibniz_lie, habel, zero_lie, zero_add]
  have hskew : ∀ (x : t) (v w : P), b ⁅x, v⁆ w = -b v ⁅x, w⁆ := fun x v w => by
    rw [hb, hb]
    exact hinv x v w
  have hposb : ∀ v : P, v ≠ 0 → 0 < b v v := fun v hv => by
    rw [hb]
    exact hpos v fun h => hv (Subtype.ext h)
  -- operators that commute with the action and are symmetric are numbers
  have hschur : ∀ T : P →ₗ[ℝ] P, (∀ v w, b (T v) w = b v (T w)) →
      (∀ (x : t) (v : P), T ⁅x, v⁆ = ⁅x, T v⁆) → ∃ c : ℝ, ∀ v, T v = c • v := fun T hT hTx =>
    exists_eq_smul B hsymm hpos T (fun v w => by rw [← hb, ← hb, hT]) hTx
  obtain ⟨x₀, v₀, h₀⟩ : ∃ (x : t) (v : P), ⁅x, v⁆ ≠ 0 := by
    by_contra! h
    exact hP.not_isTrivial ⟨h⟩
  have hv₀ : v₀ ≠ 0 := fun h => h₀ (by rw [h, lie_zero])
  -- the square of the action of `x₀` is a negative number
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ v : P, ⁅x₀, ⁅x₀, v⁆⁆ = c • v := by
    refine hschur (LieModule.toEnd ℝ t P x₀ ∘ₗ LieModule.toEnd ℝ t P x₀) (fun v w => ?_)
      fun x v => ?_
    · change b ⁅x₀, ⁅x₀, v⁆⁆ w = b v ⁅x₀, ⁅x₀, w⁆⁆
      rw [hskew, hskew, neg_neg]
    · change ⁅x₀, ⁅x₀, ⁅x, v⁆⁆⁆ = ⁅x, ⁅x₀, ⁅x₀, v⁆⁆⁆
      rw [hcomm x₀ x, hcomm x₀ x]
  have hc0 : c < 0 := by
    have h := hposb _ h₀
    rw [hskew, hc, map_smul, smul_eq_mul] at h
    have h' := hposb _ hv₀
    by_contra! hc'
    nlinarith [mul_nonneg hc' h'.le]
  obtain ⟨r, hr, hrc⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = -c :=
    ⟨√(-c), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  -- the rotation by a right angle
  let J : P →ₗ[ℝ] P := r⁻¹ • LieModule.toEnd ℝ t P x₀
  have hJ : ∀ v, J v = r⁻¹ • ⁅x₀, v⁆ := fun _ => rfl
  have hJJ : ∀ v, J (J v) = -v := fun v => by
    rw [hJ, hJ, lie_smul, hc, smul_smul, smul_smul]
    have : r⁻¹ * r⁻¹ * c = -1 := by
      field_simp
      linarith
    rw [this, neg_one_smul]
  have hJskew : ∀ v w, b (J v) w = -b v (J w) := fun v w => by
    simp only [hJ, map_smul, LinearMap.smul_apply, hskew, smul_neg]
  have hJx : ∀ (x : t) (v : P), J ⁅x, v⁆ = ⁅x, J v⁆ := fun x v => by
    rw [hJ, hJ, lie_smul, hcomm]
  have hJ₀ : J v₀ ≠ 0 := fun h => hv₀ (neg_eq_zero.1 ((hJJ v₀).symm.trans (by rw [h, map_zero])))
  -- every element of `t` acts as a multiple of it
  have hrot : ∀ x : t, ∃ a : ℝ, ∀ v : P, ⁅x, v⁆ = a • J v := fun x => by
    obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ v : P, ⁅x, J v⁆ = a • v := by
      refine hschur (LieModule.toEnd ℝ t P x ∘ₗ J) (fun v w => ?_) fun y v => ?_
      · change b ⁅x, J v⁆ w = b v ⁅x, J w⁆
        rw [hskew, hJskew, neg_neg, hJx]
      · change ⁅x, J ⁅y, v⁆⁆ = ⁅y, ⁅x, J v⁆⁆
        rw [hJx, hcomm]
    refine ⟨-a, fun v => ?_⟩
    rw [neg_smul, ← ha, hJJ, lie_neg, neg_neg]
  choose a ha using hrot
  refine ⟨?_, { toFun := a, map_add' := fun x y => ?_, map_smul' := fun s x => ?_ }, fun h => ?_,
    fun x v => ?_⟩
  · let N : LieSubmodule ℝ t P :=
      { Submodule.span ℝ {v₀, J v₀} with
        lie_mem := fun {x m} hm => by
          obtain ⟨s, u, rfl⟩ := Submodule.mem_span_pair.1 hm
          refine Submodule.mem_span_pair.2 ⟨-(a x * u), a x * s, ?_⟩
          rw [ha, map_add, map_smul, map_smul, hJJ, smul_add, smul_smul, smul_neg, smul_neg,
            smul_smul, neg_smul, add_comm] }
    have hN : N = ⊤ := (eq_bot_or_eq_top N).resolve_left fun h => hv₀ <| by
      have : v₀ ∈ N := Submodule.subset_span (Set.mem_insert _ _)
      rwa [h, LieSubmodule.mem_bot] at this
    have hli : LinearIndependent ℝ ![v₀, J v₀] := LinearIndependent.pair_iff.2 fun s u h => by
      have h0 : b (J v₀) v₀ = 0 := by
        have h1 := hJskew v₀ v₀
        have h2 : b v₀ (J v₀) = b (J v₀) v₀ := by rw [hb, hb, hsymm]
        linarith
      have hs : s = 0 := by
        have h3 := congrArg (fun w => b w v₀) h
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h0, map_zero,
          LinearMap.zero_apply, smul_eq_mul, mul_zero, add_zero] at h3
        exact (mul_eq_zero.1 h3).resolve_right (hposb v₀ hv₀).ne'
      refine ⟨hs, ?_⟩
      rw [hs, zero_smul, zero_add] at h
      exact (smul_eq_zero.1 h).resolve_right hJ₀
    have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![v₀, J v₀]) := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union]
      exact fun v _ => (hN ▸ LieSubmodule.mem_top v : v ∈ N)
    exact Module.finrank_eq_card_basis (Module.Basis.mk hli hspan)
  · refine smul_left_injective ℝ hJ₀ ?_
    change a (x + y) • J v₀ = (a x + a y) • J v₀
    rw [add_smul, ← ha, ← ha, ← ha, add_lie]
  · refine smul_left_injective ℝ hJ₀ ?_
    change a (s • x) • J v₀ = (s * a x) • J v₀
    rw [mul_smul, ← ha, ← ha, smul_lie]
  · have h0 : a x₀ = 0 := DFunLike.congr_fun h x₀
    exact h₀ (by rw [ha, h0, zero_smul])
  · change ⁅x, ⁅x, v⁆⁆ = -(a x ^ 2) • v
    rw [ha x v, lie_smul, ha, hJJ, smul_neg, smul_neg, smul_smul, neg_smul, sq]

end Compact

end Published2.RootPlaneSanity
