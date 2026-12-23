import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.Lemmas.VonNeumann.SimpleFactor
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.CharZero.Infinite

/-!
# A subfactor of index two from a subgroup of index two

Let `Λ` be a subgroup of index two of a group `G`. The operator on `ℓ²(G)` that changes the sign
of the coordinates outside `Λ` (`GroupVonNeumann.signOp`) is a self-adjoint unitary, and
conjugation by it is an automorphism of order two of the group von Neumann algebra `L(G)`, which
changes the sign of the left translations by the elements outside `Λ`. Its fixed points form a
von Neumann algebra (`GroupVonNeumann.fixedVN`) that contains `L(Λ)`.

When every nontrivial element of `G` has infinitely many conjugates under `Λ`, both `L(G)` and
the fixed point algebra `N` are factors of type II₁, and `L(G)` is the crossed product of `N` by
the group with two elements, in the following algebraic form: a left translation `u` by an
element outside `Λ` is a unit that normalises `N` and is not in `N`, `L(G) = N + N u`, and only
the scalars of `L(G)` commute with `N`.

The example is the affine group of the rational line, with the subgroup of the maps
`x ↦ a x + b` with `a > 0`.

The file only provides examples and lemmas; it defines no notion of the library.

## Main results

* `GroupVonNeumann.isIIOneFactor_fixedVN`: the fixed point algebra is a factor of type II₁.
* `GroupVonNeumann.exists_unit_comap_fixedVN`: the crossed product structure.
* `GroupVonNeumann.infinite_conj_posAffine`: conjugacy classes in the affine group of `ℚ`.
* `GroupVonNeumann.exists_unit_comap_fixedVN_posAffine` and the theorems next to it: the example.
-/

open scoped ENNReal ComplexConjugate InnerProductSpace

namespace GroupVonNeumann

section Sign

variable {G : Type*} [Group G]

/-- Cutting down to a set of indices is a self-adjoint operator. -/
theorem star_restrictProj {ι : Type*} (S : Set ι) : star (restrictProj S) = restrictProj S := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr (fun i => ?_)
  by_cases hi : i ∈ S
  · rw [restrictProj_apply_of_mem _ hi, restrictProj_apply_of_mem _ hi]
  · rw [restrictProj_apply_of_notMem _ hi, restrictProj_apply_of_notMem _ hi, inner_zero_left,
      inner_zero_right]

/-- The operator on `ℓ²(G)` that keeps the coordinates in the subgroup `Λ` and changes the sign
of the others. -/
noncomputable def signOp (Λ : Subgroup G) : GroupL2 G →L[ℂ] GroupL2 G :=
  (2 : ℂ) • restrictProj (Λ : Set G) - 1

/-- The sign operator keeps the coordinates in `Λ`. -/
theorem signOp_apply_of_mem (Λ : Subgroup G) (f : GroupL2 G) {k : G} (hk : k ∈ Λ) :
    signOp Λ f k = f k := by
  show ((2 : ℂ) • restrictProj (Λ : Set G) f - f) k = f k
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    restrictProj_apply_of_mem f (show k ∈ (Λ : Set G) from hk), smul_eq_mul]
  ring

/-- The sign operator changes the sign of the coordinates outside `Λ`. -/
theorem signOp_apply_of_notMem (Λ : Subgroup G) (f : GroupL2 G) {k : G} (hk : k ∉ Λ) :
    signOp Λ f k = -f k := by
  show ((2 : ℂ) • restrictProj (Λ : Set G) f - f) k = -f k
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    restrictProj_apply_of_notMem f (show k ∉ (Λ : Set G) from hk), smul_eq_mul]
  ring

/-- The sign operator is an involution. -/
theorem signOp_mul_signOp (Λ : Subgroup G) : signOp Λ * signOp Λ = 1 := by
  ext f k
  show signOp Λ (signOp Λ f) k = f k
  by_cases hk : k ∈ Λ
  · rw [signOp_apply_of_mem Λ _ hk, signOp_apply_of_mem Λ _ hk]
  · rw [signOp_apply_of_notMem Λ _ hk, signOp_apply_of_notMem Λ _ hk, neg_neg]

/-- The sign operator is self-adjoint. -/
theorem star_signOp (Λ : Subgroup G) : star (signOp Λ) = signOp Λ := by
  unfold signOp
  rw [star_sub, star_smul, star_one, star_restrictProj]
  simp

/-- The sign operator commutes with the left translations by elements of `Λ`. -/
theorem signOp_mul_leftRegular_of_mem (Λ : Subgroup G) {g : G} (hg : g ∈ Λ) :
    signOp Λ * leftRegular G g = leftRegular G g * signOp Λ := by
  ext f k
  show signOp Λ (leftRegular G g f) k = leftRegular G g (signOp Λ f) k
  rw [leftRegular_apply]
  by_cases hk : k ∈ Λ
  · have hk' : g⁻¹ * k ∈ Λ := Λ.mul_mem (Λ.inv_mem hg) hk
    rw [signOp_apply_of_mem Λ _ hk, signOp_apply_of_mem Λ _ hk', leftRegular_apply]
  · have hk' : g⁻¹ * k ∉ Λ := by
      intro h
      apply hk
      have h1 := Λ.mul_mem hg h
      rwa [mul_inv_cancel_left] at h1
    rw [signOp_apply_of_notMem Λ _ hk, signOp_apply_of_notMem Λ _ hk', leftRegular_apply]

/-- If `Λ` has index at most two, the sign operator anticommutes with the left translations by
elements outside `Λ`. -/
theorem signOp_mul_leftRegular_of_notMem (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) :
    signOp Λ * leftRegular G g = -(leftRegular G g * signOp Λ) := by
  have hg' : g⁻¹ ∉ Λ := fun h => hg (by simpa using Λ.inv_mem h)
  ext f k
  show signOp Λ (leftRegular G g f) k = -(leftRegular G g (signOp Λ f) k)
  rw [leftRegular_apply]
  by_cases hk : k ∈ Λ
  · have hk' : g⁻¹ * k ∉ Λ := by
      intro h
      apply hg'
      have h1 := Λ.mul_mem h (Λ.inv_mem hk)
      rwa [mul_inv_cancel_right] at h1
    rw [signOp_apply_of_mem Λ _ hk, signOp_apply_of_notMem Λ _ hk', leftRegular_apply, neg_neg]
  · have hk' : g⁻¹ * k ∈ Λ := h2 _ _ hg' hk
    rw [signOp_apply_of_notMem Λ _ hk, signOp_apply_of_mem Λ _ hk', leftRegular_apply]

/-- If `Λ` has index at most two, the sign operator commutes with every left translation up to
a sign. -/
theorem exists_signOp_mul_leftRegular (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) (g : G) :
    ∃ ε : ℂ, ε * ε = 1 ∧ signOp Λ * leftRegular G g = ε • (leftRegular G g * signOp Λ) := by
  by_cases hg : g ∈ Λ
  · exact ⟨1, one_mul 1, by rw [one_smul]; exact signOp_mul_leftRegular_of_mem Λ hg⟩
  · exact ⟨-1, by norm_num, by
      rw [neg_one_smul]; exact signOp_mul_leftRegular_of_notMem Λ h2 hg⟩

/-- If `Λ` has index at most two, conjugation by the sign operator maps `L(G)` to itself. -/
theorem signOp_mul_mul_signOp_mem (Λ : Subgroup G) (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ)
    {x : GroupL2 G →L[ℂ] GroupL2 G} (hx : x ∈ groupVN (⊤ : Subgroup G)) :
    signOp Λ * x * signOp Λ ∈ groupVN (⊤ : Subgroup G) := by
  rw [mem_groupVN_iff] at hx ⊢
  intro y hy
  have hs := signOp_mul_signOp Λ
  have hs' : ∀ t : GroupL2 G →L[ℂ] GroupL2 G, signOp Λ * (signOp Λ * t) = t := fun t => by
    rw [← mul_assoc, hs, one_mul]
  have hy' : ∀ h ∈ (⊤ : Subgroup G), leftRegular G h * (signOp Λ * y * signOp Λ) =
      signOp Λ * y * signOp Λ * leftRegular G h := by
    intro h hh
    obtain ⟨ε, hε, e⟩ := exists_signOp_mul_leftRegular Λ h2 h
    have e' : leftRegular G h * signOp Λ = ε • (signOp Λ * leftRegular G h) := by
      rw [e, smul_smul, hε, one_smul]
    calc leftRegular G h * (signOp Λ * y * signOp Λ)
        = (leftRegular G h * signOp Λ) * y * signOp Λ := by simp only [mul_assoc]
      _ = ε • (signOp Λ * (leftRegular G h * y) * signOp Λ) := by
        rw [e']
        simp only [smul_mul_assoc, mul_assoc]
      _ = ε • (signOp Λ * y * (leftRegular G h * signOp Λ)) := by
        rw [hy h hh]
        simp only [mul_assoc]
      _ = signOp Λ * y * signOp Λ * leftRegular G h := by
        rw [e', mul_smul_comm, smul_smul, hε, one_smul]
        simp only [mul_assoc]
  have h1 := hx _ hy'
  have h3 := congrArg (fun t => signOp Λ * t * signOp Λ) h1
  simp only [mul_assoc, hs', hs, mul_one] at h3
  simpa only [mul_assoc] using h3

end Sign

section Fixed

variable {G : Type*} [Group G]

/-- The fixed points in `L(G)` of the conjugation by the sign operator of the subgroup `Λ`:
the operators of `L(G)` that commute with the sign operator. It is a von Neumann algebra that
contains `L(Λ)`. When `Λ` has index two, conjugation by the sign operator is the automorphism of
`L(G)` of order two that changes the sign of the translations outside `Λ`. -/
noncomputable def fixedVN (Λ : Subgroup G) : VonNeumannAlgebra (GroupL2 G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (Set.centralizer (leftRegular G '' ((⊤ : Subgroup G) : Set G)) ∪ {signOp Λ})
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

/-- An operator is in the fixed point algebra exactly when it is in `L(G)` and commutes with the
sign operator. -/
theorem mem_fixedVN_iff {Λ : Subgroup G} {x : GroupL2 G →L[ℂ] GroupL2 G} :
    x ∈ fixedVN Λ ↔ x ∈ groupVN (⊤ : Subgroup G) ∧ signOp Λ * x = x * signOp Λ := by
  show x ∈ StarSubalgebra.centralizer ℂ
      (Set.centralizer (leftRegular G '' ((⊤ : Subgroup G) : Set G)) ∪ {signOp Λ}) ↔
    x ∈ StarSubalgebra.centralizer ℂ
      (Set.centralizer (leftRegular G '' ((⊤ : Subgroup G) : Set G))) ∧ _
  rw [StarSubalgebra.mem_centralizer_iff, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨fun y hy => h y (Or.inl hy), (h (signOp Λ) (Or.inr rfl)).1⟩
  · rintro ⟨h1, h2⟩ y (hy | hy)
    · exact h1 y hy
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨h2, by rw [star_signOp]; exact h2⟩

/-- The fixed point algebra is contained in `L(G)`. -/
theorem fixedVN_le (Λ : Subgroup G) : fixedVN Λ ≤ groupVN (⊤ : Subgroup G) := fun _ hx =>
  (mem_fixedVN_iff.1 hx).1

/-- The left translations by the elements of `Λ` are in the fixed point algebra. -/
theorem leftRegular_mem_fixedVN (Λ : Subgroup G) {h : G} (hh : h ∈ Λ) :
    leftRegular G h ∈ fixedVN Λ :=
  mem_fixedVN_iff.2 ⟨leftRegular_mem_groupVN (Subgroup.mem_top h),
    signOp_mul_leftRegular_of_mem Λ hh⟩

/-- The algebra `L(Λ)` is contained in the fixed point algebra. -/
theorem groupVN_le_fixedVN (Λ : Subgroup G) : groupVN Λ ≤ fixedVN Λ := by
  intro x hx
  refine mem_fixedVN_iff.2 ⟨groupVN_mono le_top hx, ?_⟩
  rw [mem_groupVN_iff] at hx
  exact hx (signOp Λ) (fun h hh => (signOp_mul_leftRegular_of_mem Λ hh).symm)

/-- An operator that commutes with the right translations and with the left translations by
the elements of `Λ` is a scalar, when every nontrivial element of `G` has infinitely many
conjugates under `Λ`. -/
theorem exists_eq_smul_one_of_comm (Λ : Subgroup G)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite)
    {z : GroupL2 G →L[ℂ] GroupL2 G} (hρ : ∀ g, z * rightRegular G g = rightRegular G g * z)
    (hl : ∀ h ∈ Λ, leftRegular G h * z = z * leftRegular G h) :
    ∃ c : ℂ, z = c • (1 : GroupL2 G →L[ℂ] GroupL2 G) := by
  have hconj : ∀ h ∈ Λ, ∀ k, z (delta 1) (h * k * h⁻¹) = z (delta 1) k := by
    intro h hh k
    have h2 : leftRegular G h (z (delta 1)) = z (leftRegular G h (delta 1)) :=
      congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta 1)) (hl h hh)
    have hL : leftRegular G h (z (delta 1)) (h * k) = z (delta 1) k := by
      rw [leftRegular_apply, inv_mul_cancel_left]
    have hR : z (leftRegular G h (delta 1)) (h * k) = z (delta 1) (h * k * h⁻¹) := by
      rw [leftRegular_delta, mul_one, apply_delta_of_comm hρ]
    rw [← hR, ← h2, hL]
  have hvanish : ∀ k, k ≠ 1 → z (delta 1) k = 0 := by
    intro k hk
    refine eq_zero_of_infinite_of_forall_eq (z (delta 1)) (hICC k hk) ?_
    rintro _ ⟨h, hh, rfl⟩
    exact hconj h hh k
  refine ⟨z (delta 1) 1, ?_⟩
  have hsub : ∀ g, (z - (z (delta 1) 1) • (1 : GroupL2 G →L[ℂ] GroupL2 G)) * rightRegular G g
      = rightRegular G g * (z - (z (delta 1) 1) • (1 : GroupL2 G →L[ℂ] GroupL2 G)) := by
    intro g
    rw [sub_mul, mul_sub, hρ g, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have h0 : (z - (z (delta 1) 1) • (1 : GroupL2 G →L[ℂ] GroupL2 G)) (delta 1) = 0 := by
    ext k
    show (z (delta 1) - (z (delta 1) 1) • (delta 1 : GroupL2 G)) k = (0 : GroupL2 G) k
    rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = 1
    · subst hk
      rw [delta_apply_self, mul_one, sub_self]
      rfl
    · rw [hvanish k hk, delta_apply_ne hk, mul_zero, sub_zero]
      rfl
  exact sub_eq_zero.mp (eq_zero_of_comm_of_apply_delta_one hsub h0)

end Fixed

section Subfactor

variable {G : Type*} [Group G]

/-- If `Λ` is not trivial and every nontrivial element of `G` has infinitely many conjugates
under `Λ`, the fixed point algebra is a factor of type II₁. -/
theorem isIIOneFactor_fixedVN (Λ : Subgroup G) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    (fixedVN Λ).IsIIOneFactor := by
  refine ⟨?_, ?_, groupTrace, ?_⟩
  · intro z hz hz'
    exact exists_eq_smul_one_of_comm Λ hICC
      (mul_rightRegular_of_mem_groupVN (fixedVN_le Λ hz))
      (fun h hh => (VonNeumannAlgebra.mem_commutant_iff.mp hz') _ (leftRegular_mem_fixedVN Λ hh))
  · intro hfin
    obtain ⟨g, hg, hg1⟩ := hne
    have hinf : (Λ : Set G).Infinite := by
      refine (hICC g hg1).mono ?_
      rintro _ ⟨h, hh, rfl⟩
      exact Λ.mul_mem (Λ.mul_mem hh hg) (Λ.inv_mem hh)
    have : Infinite Λ := Set.infinite_coe_iff.mpr hinf
    apply not_finiteDimensional_groupVN Λ
    let incl : (groupVN Λ).toStarSubalgebra →ₗ[ℂ] (fixedVN Λ).toStarSubalgebra :=
      { toFun := fun x => ⟨x.1, groupVN_le_fixedVN Λ x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective incl (fun x y h =>
      Subtype.ext (congrArg (fun t : (fixedVN Λ).toStarSubalgebra =>
        (t : GroupL2 G →L[ℂ] GroupL2 G)) h))
  · obtain ⟨⟨ξ, hξ, hsum⟩, h1, htr, hf⟩ := isTrace_groupVN (⊤ : Subgroup G)
    exact ⟨⟨ξ, hξ, fun x hx => hsum x (fixedVN_le Λ hx)⟩, h1,
      fun x hx y hy => htr x (fixedVN_le Λ hx) y (fixedVN_le Λ hy),
      fun x hx => hf x (fixedVN_le Λ hx)⟩

/-- If `Λ` is not trivial and every nontrivial element of `G` has infinitely many conjugates
under `Λ`, then `L(G)` is a factor of type II₁. -/
theorem isIIOneFactor_groupVN_top_of_subgroup (Λ : Subgroup G) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    (groupVN (⊤ : Subgroup G)).IsIIOneFactor := by
  obtain ⟨g, -, hg⟩ := hne
  refine isIIOneFactor_groupVN ⊤ ⟨g, Subgroup.mem_top g, hg⟩ (fun k _ hk => (hICC k hk).mono ?_)
  rintro _ ⟨h, -, rfl⟩
  exact ⟨h, Subgroup.mem_top h, rfl⟩

/-- In a ring, an element that anticommutes with `a` and `b` and commutes with `x` commutes with
`a * x * b`. -/
theorem mul_mul_comm_of_anticomm {R : Type*} [Ring R] {s a x b : R} (ha : s * a = -(a * s))
    (hb : s * b = -(b * s)) (hx : s * x = x * s) : s * (a * x * b) = a * x * b * s := by
  calc s * (a * x * b) = (s * a) * x * b := by simp only [mul_assoc]
    _ = -(a * (s * x) * b) := by
      rw [ha]
      simp only [neg_mul, mul_assoc]
    _ = -(a * x * (s * b)) := by
      rw [hx]
      simp only [mul_assoc]
    _ = a * x * b * s := by
      rw [hb]
      simp only [mul_neg, neg_neg, mul_assoc]

/-- The algebraic form of the crossed product structure of `L(G)` over the fixed point algebra
of a subgroup `Λ` of index two: a left translation `u` by an element outside `Λ` is a unit of
`L(G)` that normalises the fixed point algebra `N` and is not in it, `L(G) = N + N u`, and the
centraliser of `N` in `L(G)` consists of the scalars when every nontrivial element of `G` has
infinitely many conjugates under `Λ`. -/
theorem exists_unit_comap_fixedVN (Λ : Subgroup G) (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ)
    {g : G} (hg : g ∉ Λ)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ∃ u : (↥(groupVN (⊤ : Subgroup G)).toSubalgebra)ˣ,
      (∀ n ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
          (fixedVN Λ).toSubalgebra,
        ↑u * n * ↑u⁻¹ ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
          (fixedVN Λ).toSubalgebra) ∧
      (∀ n ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
          (fixedVN Λ).toSubalgebra,
        ↑u⁻¹ * n * ↑u ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
          (fixedVN Λ).toSubalgebra) ∧
      (∀ m : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra,
        ∃ a ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
          (fixedVN Λ).toSubalgebra,
        ∃ b ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
          (fixedVN Λ).toSubalgebra, m = a + b * ↑u) ∧
      (↑u : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) ∉
        Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val (fixedVN Λ).toSubalgebra ∧
      ∀ m : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra,
        (∀ n ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
          (fixedVN Λ).toSubalgebra, m * n = n * m) →
        ∃ c : ℂ, m = c • (1 : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra) := by
  have hg' : g⁻¹ ∉ Λ := fun h => hg (by simpa using Λ.inv_mem h)
  have hs := signOp_mul_signOp Λ
  have e1 := signOp_mul_leftRegular_of_notMem Λ h2 hg
  have e2 := signOp_mul_leftRegular_of_notMem Λ h2 hg'
  have hmem : ∀ k : G, leftRegular G k ∈ (groupVN (⊤ : Subgroup G)).toSubalgebra := fun k =>
    leftRegular_mem_groupVN (Subgroup.mem_top k)
  have hmemB : ∀ n : ↥(groupVN (⊤ : Subgroup G)).toSubalgebra,
      n ∈ Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (fixedVN Λ).toSubalgebra ↔
      signOp Λ * (n : GroupL2 G →L[ℂ] GroupL2 G) = n * signOp Λ := by
    intro n
    rw [Subalgebra.mem_comap]
    show (n : GroupL2 G →L[ℂ] GroupL2 G) ∈ fixedVN Λ ↔ _
    rw [mem_fixedVN_iff]
    exact ⟨fun h => h.2, fun h => ⟨n.2, h⟩⟩
  have hgg : leftRegular G g * leftRegular G g⁻¹ = 1 := by
    rw [← leftRegular_mul, mul_inv_cancel, leftRegular_one]
  have hgg' : leftRegular G g⁻¹ * leftRegular G g = 1 := by
    rw [← leftRegular_mul, inv_mul_cancel, leftRegular_one]
  refine ⟨⟨⟨leftRegular G g, hmem g⟩, ⟨leftRegular G g⁻¹, hmem g⁻¹⟩, Subtype.ext hgg,
    Subtype.ext hgg'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [hmemB] at hn ⊢
    exact mul_mul_comm_of_anticomm e1 e2 hn
  · intro n hn
    rw [hmemB] at hn ⊢
    exact mul_mul_comm_of_anticomm e2 e1 hn
  · intro m
    have hθ : signOp Λ * (m : GroupL2 G →L[ℂ] GroupL2 G) * signOp Λ ∈
        (groupVN (⊤ : Subgroup G)).toSubalgebra := signOp_mul_mul_signOp_mem Λ h2 m.2
    have e2' : leftRegular G g⁻¹ * signOp Λ = -(signOp Λ * leftRegular G g⁻¹) := by
      rw [e2, neg_neg]
    refine ⟨⟨(1 / 2 : ℂ) • ((m : GroupL2 G →L[ℂ] GroupL2 G) + signOp Λ * m * signOp Λ),
        Subalgebra.smul_mem _ (Subalgebra.add_mem _ m.2 hθ) _⟩, ?_,
      ⟨(1 / 2 : ℂ) • (((m : GroupL2 G →L[ℂ] GroupL2 G) - signOp Λ * m * signOp Λ) *
        leftRegular G g⁻¹),
        Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ m.2 hθ) (hmem g⁻¹)) _⟩,
      ?_, ?_⟩
    · rw [hmemB]
      show signOp Λ * ((1 / 2 : ℂ) • ((m : GroupL2 G →L[ℂ] GroupL2 G) + signOp Λ * m * signOp Λ)) =
        ((1 / 2 : ℂ) • ((m : GroupL2 G →L[ℂ] GroupL2 G) + signOp Λ * m * signOp Λ)) * signOp Λ
      rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
      congr 1
      rw [← mul_assoc, ← mul_assoc, hs, one_mul, mul_assoc (signOp Λ * ↑m), hs, mul_one, add_comm]
    · rw [hmemB]
      show signOp Λ * ((1 / 2 : ℂ) • (((m : GroupL2 G →L[ℂ] GroupL2 G) -
          signOp Λ * m * signOp Λ) * leftRegular G g⁻¹)) =
        ((1 / 2 : ℂ) • (((m : GroupL2 G →L[ℂ] GroupL2 G) - signOp Λ * m * signOp Λ) *
          leftRegular G g⁻¹)) * signOp Λ
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      have hs' : ∀ t : GroupL2 G →L[ℂ] GroupL2 G, signOp Λ * (signOp Λ * t) = t := fun t => by
        rw [← mul_assoc, hs, one_mul]
      simp only [mul_assoc, mul_sub, sub_mul, e2', mul_neg, hs']
      abel
    · apply Subtype.ext
      show (m : GroupL2 G →L[ℂ] GroupL2 G) =
        (1 / 2 : ℂ) • ((m : GroupL2 G →L[ℂ] GroupL2 G) + signOp Λ * m * signOp Λ) +
        ((1 / 2 : ℂ) • (((m : GroupL2 G →L[ℂ] GroupL2 G) - signOp Λ * m * signOp Λ) *
          leftRegular G g⁻¹)) * leftRegular G g
      rw [smul_mul_assoc, mul_assoc (_ - _) (leftRegular G g⁻¹) (leftRegular G g), hgg', mul_one,
        ← smul_add]
      have e : (m : GroupL2 G →L[ℂ] GroupL2 G) + signOp Λ * m * signOp Λ +
          ((m : GroupL2 G →L[ℂ] GroupL2 G) - signOp Λ * m * signOp Λ) =
          (2 : ℂ) • (m : GroupL2 G →L[ℂ] GroupL2 G) := by
        rw [two_smul]
        abel
      rw [e, smul_smul]
      norm_num
  · intro hu
    rw [hmemB] at hu
    have h3 : leftRegular G g * signOp Λ = -(leftRegular G g * signOp Λ) := hu.symm.trans e1
    have h4 : leftRegular G g * signOp Λ = 0 := by
      have h4' : (2 : ℂ) • (leftRegular G g * signOp Λ) = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h3]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h4').resolve_left two_ne_zero
    have h5 : (1 : GroupL2 G →L[ℂ] GroupL2 G) = 0 := by
      have h6 := congrArg (fun t => leftRegular G g⁻¹ * t * signOp Λ) h4
      simp only [mul_zero, zero_mul] at h6
      rw [← mul_assoc, hgg', one_mul, hs] at h6
      exact h6
    have h7 : (delta 1 : GroupL2 G) = 0 :=
      congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta 1)) h5
    have h8 := norm_delta (1 : G)
    rw [h7, norm_zero] at h8
    exact zero_ne_one h8
  · intro m hm
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_comm Λ hICC (mul_rightRegular_of_mem_groupVN m.2)
      (fun h hh => by
        have h3 := hm ⟨leftRegular G h, hmem h⟩
          ((hmemB _).2 (signOp_mul_leftRegular_of_mem Λ hh))
        exact (congrArg Subtype.val h3).symm)
    exact ⟨c, Subtype.ext hc⟩

/-- The fixed point algebra, seen as a subalgebra of the algebra `L(G)`, is a simple ring when it
is a factor of type II₁. -/
theorem isSimpleRing_comap_fixedVN (Λ : Subgroup G) (h : (fixedVN Λ).IsIIOneFactor) :
    IsSimpleRing ↥(Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
      (fixedVN Λ).toSubalgebra) := by
  have h1 : IsSimpleRing ↥(fixedVN Λ).toSubalgebra := h.isSimpleRing
  exact IsSimpleRing.of_ringEquiv
    ({ toFun := fun x => ⟨⟨x.1, fixedVN_le Λ x.2⟩, x.2⟩
       invFun := fun y => ⟨y.1.1, y.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_mul' := fun _ _ => rfl
       map_add' := fun _ _ => rfl } :
      ↥(fixedVN Λ).toSubalgebra ≃+* ↥(Subalgebra.comap (groupVN (⊤ : Subgroup G)).toSubalgebra.val
        (fixedVN Λ).toSubalgebra)) h1

end Subfactor

section Affine

/-- An affine map of the rational line is `x ↦ a x + b`, with `a` its linear part at `1` and `b`
its value at `0`. -/
theorem affine_apply (σ : ℚ ≃ᵃ[ℚ] ℚ) (x : ℚ) : σ x = σ.linear 1 * x + σ 0 := by
  have h1 : σ (x +ᵥ (0 : ℚ)) = σ.linear x +ᵥ σ 0 := σ.map_vadd 0 x
  have h2 : σ.linear x = x • σ.linear 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [vadd_eq_add, add_zero, h2, vadd_eq_add, smul_eq_mul] at h1
  rw [h1, mul_comm]

/-- The linear part of a product of affine maps of the rational line. -/
theorem affine_linear_mul (σ τ : ℚ ≃ᵃ[ℚ] ℚ) :
    (σ * τ).linear 1 = σ.linear 1 * τ.linear 1 := by
  have h1 : (σ * τ).linear 1 = σ.linear (τ.linear 1) := rfl
  have h2 : σ.linear (τ.linear 1) = τ.linear 1 • σ.linear 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h1, h2, smul_eq_mul, mul_comm]

/-- The affine maps `x ↦ a x + b` of the rational line with `a > 0`. -/
def posAffine : Subgroup (ℚ ≃ᵃ[ℚ] ℚ) where
  carrier := {σ | 0 < σ.linear 1}
  mul_mem' := by
    intro σ τ hσ hτ
    show 0 < (σ * τ).linear 1
    rw [affine_linear_mul]
    exact mul_pos hσ hτ
  one_mem' := by
    show (0 : ℚ) < (1 : ℚ ≃ᵃ[ℚ] ℚ).linear 1
    exact zero_lt_one
  inv_mem' := by
    intro σ hσ
    show 0 < (σ⁻¹).linear 1
    have h1 : (σ⁻¹).linear 1 * σ.linear 1 = 1 := by
      rw [← affine_linear_mul, inv_mul_cancel]
      rfl
    have hσ' : 0 < σ.linear 1 := hσ
    by_contra hneg
    have h2 : (σ⁻¹).linear 1 * σ.linear 1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hσ'.le
    rw [h1] at h2
    exact absurd h2 (by norm_num)

/-- Membership in `posAffine`. -/
theorem mem_posAffine_iff {σ : ℚ ≃ᵃ[ℚ] ℚ} : σ ∈ posAffine ↔ 0 < σ.linear 1 :=
  Iff.rfl

/-- The linear part of an affine map of the rational line is not zero. -/
theorem affine_linear_ne_zero (σ : ℚ ≃ᵃ[ℚ] ℚ) : σ.linear 1 ≠ 0 := by
  intro h
  have h1 : (σ⁻¹).linear 1 * σ.linear 1 = 1 := by
    rw [← affine_linear_mul, inv_mul_cancel]
    rfl
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- The subgroup `posAffine` has index at most two. -/
theorem mul_mem_posAffine_of_notMem {σ τ : ℚ ≃ᵃ[ℚ] ℚ} (hσ : σ ∉ posAffine)
    (hτ : τ ∉ posAffine) : σ * τ ∈ posAffine := by
  rw [mem_posAffine_iff] at hσ hτ ⊢
  rw [affine_linear_mul]
  exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp hσ) (affine_linear_ne_zero σ))
    (lt_of_le_of_ne (not_lt.mp hτ) (affine_linear_ne_zero τ))

/-- The translations are in `posAffine`. -/
theorem constVAdd_mem_posAffine (d : ℚ) : AffineEquiv.constVAdd ℚ ℚ d ∈ posAffine := by
  rw [mem_posAffine_iff]
  show (0 : ℚ) < 1
  exact zero_lt_one

/-- The homothety of centre `0` and ratio `c`, evaluated at a point. -/
theorem homothety_zero_apply (c : ℚˣ) (x : ℚ) :
    AffineEquiv.homothetyUnitsMulHom (0 : ℚ) c x = c * x := by
  rw [AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply]
  simp

/-- The linear part of the homothety of centre `0` and ratio `c`. -/
theorem homothety_zero_linear (c : ℚˣ) :
    (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) c).linear 1 = c := by
  have h := affine_apply (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) c) 1
  rw [homothety_zero_apply, homothety_zero_apply, mul_one, mul_one, mul_zero, add_zero] at h
  exact h.symm

/-- Every nontrivial affine map of the rational line has infinitely many conjugates under
`posAffine`: under the translations when its linear part is not the identity, and under the
homotheties of centre `0` with positive ratio when it is a translation. -/
theorem infinite_conj_posAffine (σ : ℚ ≃ᵃ[ℚ] ℚ) (hσ : σ ≠ 1) :
    {k : ℚ ≃ᵃ[ℚ] ℚ | ∃ h ∈ posAffine, k = h * σ * h⁻¹}.Infinite := by
  by_cases ha : σ.linear 1 = 1
  · have hb : σ 0 ≠ 0 := by
      intro hb
      apply hσ
      ext x
      rw [affine_apply σ x, ha, hb, one_mul, add_zero]
      rfl
    have key : ∀ c : ℚˣ, (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) c * σ *
        (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) c)⁻¹) 0 = c * σ 0 := by
      intro c
      rw [AffineEquiv.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, Function.comp_apply,
        ← map_inv, homothety_zero_apply, homothety_zero_apply, mul_zero]
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ =>
      AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 ((n : ℚ) + 1) (by positivity)) * σ *
        (AffineEquiv.homothetyUnitsMulHom (0 : ℚ)
          (Units.mk0 ((n : ℚ) + 1) (by positivity)))⁻¹) ?_ ?_
    · intro n n' h
      have h1 := congrArg (fun τ : ℚ ≃ᵃ[ℚ] ℚ => τ 0) h
      simp only [key, Units.val_mk0] at h1
      have h2 : (n : ℚ) + 1 = n' + 1 := mul_right_cancel₀ hb h1
      exact_mod_cast add_right_cancel h2
    · intro n
      refine ⟨_, ?_, rfl⟩
      rw [mem_posAffine_iff, homothety_zero_linear, Units.val_mk0]
      positivity
  · have key : ∀ d : ℚ, (AffineEquiv.constVAdd ℚ ℚ d * σ * (AffineEquiv.constVAdd ℚ ℚ d)⁻¹) 0 =
        (1 - σ.linear 1) * d + σ 0 := by
      intro d
      rw [AffineEquiv.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, Function.comp_apply,
        AffineEquiv.inv_def, AffineEquiv.constVAdd_symm, AffineEquiv.constVAdd_apply,
        AffineEquiv.constVAdd_apply, affine_apply σ]
      simp only [vadd_eq_add, add_zero]
      ring
    refine Set.infinite_of_injective_forall_mem (f := fun d : ℚ =>
      AffineEquiv.constVAdd ℚ ℚ d * σ * (AffineEquiv.constVAdd ℚ ℚ d)⁻¹) ?_ ?_
    · intro d d' h
      have h1 := congrArg (fun τ : ℚ ≃ᵃ[ℚ] ℚ => τ 0) h
      simp only [key] at h1
      have h2 : (1 - σ.linear 1) * d = (1 - σ.linear 1) * d' := add_right_cancel h1
      exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ha)) h2
    · intro d
      exact ⟨_, constVAdd_mem_posAffine d, rfl⟩

/-- The translation by `1` is a nontrivial element of `posAffine`. -/
theorem exists_mem_posAffine_ne_one : ∃ g ∈ posAffine, g ≠ 1 := by
  refine ⟨AffineEquiv.constVAdd ℚ ℚ 1, constVAdd_mem_posAffine 1, fun h => ?_⟩
  have h1 := congrArg (fun τ : ℚ ≃ᵃ[ℚ] ℚ => τ 0) h
  simp at h1

/-- The map `x ↦ -x` is not in `posAffine`. -/
theorem homothety_neg_one_notMem_posAffine :
    AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ) ∉ posAffine := by
  rw [mem_posAffine_iff, homothety_zero_linear]
  norm_num

/-- The fixed point algebra of the affine group of the rational line is a factor of
type II₁. -/
theorem isIIOneFactor_fixedVN_posAffine : (fixedVN posAffine).IsIIOneFactor :=
  isIIOneFactor_fixedVN posAffine exists_mem_posAffine_ne_one infinite_conj_posAffine

/-- The von Neumann algebra of the affine group of the rational line is a factor of
type II₁. -/
theorem isIIOneFactor_groupVN_affine :
    (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).IsIIOneFactor :=
  isIIOneFactor_groupVN_top_of_subgroup posAffine exists_mem_posAffine_ne_one
    infinite_conj_posAffine

/-- The fixed point algebra of the affine group of the rational line, as a subalgebra of the
group von Neumann algebra, is a simple ring. -/
theorem isSimpleRing_comap_fixedVN_posAffine :
    IsSimpleRing ↥(Subalgebra.comap (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra.val
      (fixedVN posAffine).toSubalgebra) :=
  isSimpleRing_comap_fixedVN posAffine isIIOneFactor_fixedVN_posAffine

/-- The crossed product structure of the von Neumann algebra of the affine group of the
rational line over its fixed point algebra. -/
theorem exists_unit_comap_fixedVN_posAffine :
    ∃ u : (↥(groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra)ˣ,
      (∀ n ∈ Subalgebra.comap (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra.val
          (fixedVN posAffine).toSubalgebra,
        ↑u * n * ↑u⁻¹ ∈ Subalgebra.comap (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra.val
          (fixedVN posAffine).toSubalgebra) ∧
      (∀ n ∈ Subalgebra.comap (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra.val
          (fixedVN posAffine).toSubalgebra,
        ↑u⁻¹ * n * ↑u ∈ Subalgebra.comap (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra.val
          (fixedVN posAffine).toSubalgebra) ∧
      (∀ m : ↥(groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra,
        ∃ a ∈ Subalgebra.comap (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra.val
          (fixedVN posAffine).toSubalgebra,
        ∃ b ∈ Subalgebra.comap (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra.val
          (fixedVN posAffine).toSubalgebra, m = a + b * ↑u) ∧
      (↑u : ↥(groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra) ∉
        Subalgebra.comap (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra.val
          (fixedVN posAffine).toSubalgebra ∧
      ∀ m : ↥(groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra,
        (∀ n ∈ Subalgebra.comap (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra.val
          (fixedVN posAffine).toSubalgebra, m * n = n * m) →
        ∃ c : ℂ, m = c • (1 : ↥(groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra) :=
  exists_unit_comap_fixedVN posAffine (fun _ _ ha hb => mul_mem_posAffine_of_notMem ha hb)
    homothety_neg_one_notMem_posAffine infinite_conj_posAffine

end Affine

end GroupVonNeumann
