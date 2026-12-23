import Canon.Subfactor.Factor
import Canon.Lemmas.VonNeumann.EllTwoReindex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.GroupTheory.Perm.Basic

/-!
# Group von Neumann algebras as factors of type II₁

For a group `G` and a subgroup `Λ` we realise the group von Neumann algebra `L(Λ)` on the
Hilbert space `ℓ²(G)` as the double commutant of the left translations by the elements of `Λ`
(`GroupVonNeumann.groupVN`).  The vector state at the basis vector of the identity
(`GroupVonNeumann.groupTrace`) is a normal faithful tracial state on it, and `L(Λ)` is a factor
as soon as all nontrivial conjugacy classes of `Λ` are infinite.  This gives concrete factors of
type II₁ in the sense of `VonNeumannAlgebra.IsIIOneFactor`, for instance for the group of all
permutations of the natural numbers (`GroupVonNeumann.isIIOneFactor_groupVN_perm_nat`).

The file only provides examples and lemmas; it defines no notion of the library.

## Main results

* `GroupVonNeumann.isTrace_groupVN`: the canonical trace is a trace in the sense of
  `VonNeumannAlgebra.IsTrace`;
* `GroupVonNeumann.isFactor_groupVN`: factoriality from infinite conjugacy classes;
* `GroupVonNeumann.isFactor_groupVN_top_iff`: `L(G)` is a factor exactly when all nontrivial
  conjugacy classes of `G` are infinite; in particular the group von Neumann algebra of a
  nontrivial commutative group is not a factor
  (`GroupVonNeumann.not_isFactor_groupVN_top_of_comm`);
* `GroupVonNeumann.isIIOneFactor_groupVN`: `L(Λ)` is a factor of type II₁ for a nontrivial
  subgroup `Λ` with infinite conjugacy classes;
* `GroupVonNeumann.groupVN_mono`: `L(Λ₁) ≤ L(Λ₂)` for `Λ₁ ≤ Λ₂`, so that inclusions of such
  subgroups give subfactors.
-/

open scoped ENNReal ComplexConjugate InnerProductSpace

namespace GroupVonNeumann

section Regular

variable {G : Type*} [Group G]

variable (G) in
/-- The left regular representation of `G` on `ℓ²(G)`: `(λ_g f)(h) = f(g⁻¹h)`,
so that `λ_g δ_h = δ_{gh}`. -/
noncomputable def leftRegular (g : G) : GroupL2 G →L[ℂ] GroupL2 G :=
  ((lpReindex (Equiv.mulLeft g)).toContinuousLinearEquiv : GroupL2 G →L[ℂ] GroupL2 G)

variable (G) in
/-- The right regular representation of `G` on `ℓ²(G)`: `(ρ_g f)(h) = f(hg)`,
so that `ρ_g δ_h = δ_{hg⁻¹}`. -/
noncomputable def rightRegular (g : G) : GroupL2 G →L[ℂ] GroupL2 G :=
  ((lpReindex (Equiv.mulRight g⁻¹)).toContinuousLinearEquiv : GroupL2 G →L[ℂ] GroupL2 G)

/-- Coordinates of a left translate. -/
theorem leftRegular_apply (g : G) (f : GroupL2 G) (h : G) :
    leftRegular G g f h = f (g⁻¹ * h) := rfl

/-- Coordinates of a right translate. -/
theorem rightRegular_apply (g : G) (f : GroupL2 G) (h : G) :
    rightRegular G g f h = f (h * g) := by
  show f ((Equiv.mulRight g⁻¹).symm h) = f (h * g)
  simp

/-- Left translation by `g` sends the basis vector at `h` to the one at `g * h`. -/
theorem leftRegular_delta (g h : G) : leftRegular G g (delta h) = delta (g * h) := by
  ext k
  rw [leftRegular_apply]
  by_cases hk : k = g * h
  · subst hk
    rw [inv_mul_cancel_left, delta_apply_self, delta_apply_self]
  · have hk' : g⁻¹ * k ≠ h := fun h' => hk (by rw [← h']; simp)
    rw [delta_apply_ne hk', delta_apply_ne hk]

/-- Right translation by `g` sends the basis vector at `h` to the one at `h * g⁻¹`. -/
theorem rightRegular_delta (g h : G) : rightRegular G g (delta h) = delta (h * g⁻¹) := by
  ext k
  rw [rightRegular_apply]
  by_cases hk : k = h * g⁻¹
  · subst hk
    rw [inv_mul_cancel_right, delta_apply_self, delta_apply_self]
  · have hk' : k * g ≠ h := fun h' => hk (by rw [← h']; simp)
    rw [delta_apply_ne hk', delta_apply_ne hk]

/-- Left translation by the identity is the identity operator. -/
theorem leftRegular_one : leftRegular G 1 = 1 := by
  ext f h
  rw [leftRegular_apply]; simp

/-- Left translation is multiplicative. -/
theorem leftRegular_mul (g h : G) : leftRegular G (g * h) = leftRegular G g * leftRegular G h := by
  ext f k
  show leftRegular G (g * h) f k = leftRegular G g (leftRegular G h f) k
  rw [leftRegular_apply, leftRegular_apply, leftRegular_apply]
  simp [mul_assoc]

/-- Left translations commute with right translations. -/
theorem leftRegular_mul_rightRegular (g h : G) :
    leftRegular G g * rightRegular G h = rightRegular G h * leftRegular G g := by
  ext f k
  show leftRegular G g (rightRegular G h f) k = rightRegular G h (leftRegular G g f) k
  rw [leftRegular_apply, rightRegular_apply, rightRegular_apply, leftRegular_apply]
  simp [mul_assoc]

/-- The adjoint of the left translation by `g` is the left translation by `g⁻¹`. -/
theorem star_leftRegular (g : G) : star (leftRegular G g) = leftRegular G g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  unfold leftRegular
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  ext f k
  show f ((Equiv.mulLeft g) k) = f ((Equiv.mulLeft g⁻¹).symm k)
  simp

/-- The projection onto the functions supported in a subgroup commutes with the left
translations by elements of that subgroup. -/
theorem leftRegular_mul_restrictProj (Λ : Subgroup G) {h : G} (hh : h ∈ Λ) :
    leftRegular G h * restrictProj (Λ : Set G) = restrictProj (Λ : Set G) * leftRegular G h := by
  ext f k
  show leftRegular G h (restrictProj (Λ : Set G) f) k
    = restrictProj (Λ : Set G) (leftRegular G h f) k
  rw [leftRegular_apply]
  by_cases hk : k ∈ (Λ : Set G)
  · have hk' : h⁻¹ * k ∈ (Λ : Set G) := Λ.mul_mem (Λ.inv_mem hh) hk
    rw [restrictProj_apply_of_mem _ hk', restrictProj_apply_of_mem _ hk, leftRegular_apply]
  · have hk' : h⁻¹ * k ∉ (Λ : Set G) := by
      intro h'
      apply hk
      have := Λ.mul_mem hh h'
      simpa using this
    rw [restrictProj_apply_of_notMem _ hk', restrictProj_apply_of_notMem _ hk]

/-- The basis vector at the identity is supported in every subgroup. -/
theorem restrictProj_delta_one (Λ : Subgroup G) :
    restrictProj (Λ : Set G) (delta (1 : G)) = delta 1 := by
  ext k
  by_cases hk : k ∈ (Λ : Set G)
  · rw [restrictProj_apply_of_mem _ hk]
  · rw [restrictProj_apply_of_notMem _ hk, delta_apply_ne]
    intro h
    exact hk (h ▸ Λ.one_mem)

end Regular

section GroupVN

variable {G : Type*} [Group G]

/-- The von Neumann algebra `L(Λ)` of a subgroup `Λ` of `G`, acting on `ℓ²(G)`: the double
commutant of the left translations `λ_h`, `h ∈ Λ`. For `Λ = ⊤` this is the group von Neumann
algebra `L(G)`. -/
noncomputable def groupVN (Λ : Subgroup G) : VonNeumannAlgebra (GroupL2 G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (Set.centralizer (leftRegular G '' (Λ : Set G)))
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

/-- An operator lies in `L(Λ)` exactly when it commutes with every operator that commutes
with the left translations by `Λ`. -/
theorem mem_groupVN_iff {Λ : Subgroup G} {x : GroupL2 G →L[ℂ] GroupL2 G} :
    x ∈ groupVN Λ ↔ ∀ y : GroupL2 G →L[ℂ] GroupL2 G,
      (∀ h ∈ Λ, leftRegular G h * y = y * leftRegular G h) → y * x = x * y := by
  have key : ∀ y : GroupL2 G →L[ℂ] GroupL2 G,
      y ∈ Set.centralizer (leftRegular G '' (Λ : Set G)) ↔
        ∀ h ∈ Λ, leftRegular G h * y = y * leftRegular G h := by
    intro y
    rw [Set.mem_centralizer_iff]
    constructor
    · intro hy h hh
      exact hy _ ⟨h, hh, rfl⟩
    · rintro hy _ ⟨h, hh, rfl⟩
      exact hy h hh
  show x ∈ StarSubalgebra.centralizer ℂ (Set.centralizer (leftRegular G '' (Λ : Set G))) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro hx y hy
    exact (hx y ((key y).mpr hy)).1
  · intro hx y hy
    refine ⟨hx y ((key y).mp hy), hx (star y) ?_⟩
    intro h hh
    have h1 := (key y).mp hy h⁻¹ (Λ.inv_mem hh)
    have h2 := congrArg star h1
    rw [star_mul, star_mul, star_leftRegular, inv_inv] at h2
    exact h2.symm

/-- The left translations by elements of `Λ` lie in `L(Λ)`. -/
theorem leftRegular_mem_groupVN {Λ : Subgroup G} {h : G} (hh : h ∈ Λ) :
    leftRegular G h ∈ groupVN Λ := by
  rw [mem_groupVN_iff]
  intro y hy
  exact (hy h hh).symm

/-- `L(Λ)` grows with the subgroup `Λ`. -/
theorem groupVN_mono {Λ₁ Λ₂ : Subgroup G} (h : Λ₁ ≤ Λ₂) : groupVN Λ₁ ≤ groupVN Λ₂ := by
  intro x hx
  rw [mem_groupVN_iff] at hx ⊢
  intro y hy
  exact hx y (fun k hk => hy k (h hk))

/-- Every element of `L(Λ)` commutes with all right translations. -/
theorem mul_rightRegular_of_mem_groupVN {Λ : Subgroup G} {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : x ∈ groupVN Λ) (g : G) : x * rightRegular G g = rightRegular G g * x := by
  rw [mem_groupVN_iff] at hx
  exact (hx (rightRegular G g) (fun h _ => leftRegular_mul_rightRegular h g)).symm

/-- An operator commuting with the right translations is determined by the image `ξ` of `δ_1`:
it sends `δ_g` to the right translate `k ↦ ξ(k g⁻¹)`. -/
theorem apply_delta_of_comm {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : ∀ g, x * rightRegular G g = rightRegular G g * x) (g k : G) :
    x (delta g) k = x (delta 1) (k * g⁻¹) := by
  have h1 : (delta g : GroupL2 G) = rightRegular G g⁻¹ (delta 1) := by
    rw [rightRegular_delta]; simp
  have h2 : x (rightRegular G g⁻¹ (delta 1)) = rightRegular G g⁻¹ (x (delta 1)) :=
    congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta 1)) (hx g⁻¹)
  rw [h1, h2, rightRegular_apply]

/-- An operator commuting with the right translations that kills `δ_1` is zero. -/
theorem eq_zero_of_comm_of_apply_delta_one {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : ∀ g, x * rightRegular G g = rightRegular G g * x) (h0 : x (delta 1) = 0) : x = 0 := by
  refine ext_delta (fun g => ?_)
  ext k
  rw [apply_delta_of_comm hx, h0]
  simp

/-- For `x ∈ L(Λ)` the vector `x δ_1` is supported in `Λ`. -/
theorem apply_delta_one_eq_zero_of_notMem {Λ : Subgroup G} {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : x ∈ groupVN Λ) {g : G} (hg : g ∉ Λ) : x (delta 1) g = 0 := by
  rw [mem_groupVN_iff] at hx
  have h1 := hx (restrictProj (Λ : Set G)) (fun h hh => leftRegular_mul_restrictProj Λ hh)
  have h2 : restrictProj (Λ : Set G) (x (delta 1)) = x (restrictProj (Λ : Set G) (delta 1)) :=
    congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta 1)) h1
  rw [restrictProj_delta_one] at h2
  rw [← h2]
  exact restrictProj_apply_of_notMem _ hg

end GroupVN

section Trace

variable {G : Type*} [Group G]

/-- The canonical trace of the group von Neumann algebra: the vector state at `δ_1`. -/
noncomputable def groupTrace (x : GroupL2 G →L[ℂ] GroupL2 G) : ℂ :=
  ⟪(delta 1 : GroupL2 G), x (delta 1)⟫_ℂ

/-- The canonical trace of `x` is the coordinate of `x δ_1` at the identity. -/
theorem groupTrace_eq (x : GroupL2 G →L[ℂ] GroupL2 G) : groupTrace x = x (delta 1) 1 :=
  inner_delta_left _ _

/-- The canonical trace is normalised. -/
theorem groupTrace_one : groupTrace (1 : GroupL2 G →L[ℂ] GroupL2 G) = 1 := by
  rw [groupTrace_eq]
  exact delta_apply_self 1

/-- Coordinates of the image of `δ_1` under the adjoint of an operator commuting with the right
translations. -/
theorem star_apply_delta_one {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : ∀ g, x * rightRegular G g = rightRegular G g * x) (h : G) :
    (star x) (delta 1) h = conj (x (delta 1) h⁻¹) := by
  rw [← inner_delta_left h ((star x) (delta 1)), ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_delta_left,
    apply_delta_of_comm hx, one_mul]

/-- The trace of a product as a convolution sum. -/
theorem groupTrace_mul {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : ∀ g, x * rightRegular G g = rightRegular G g * x) (y : GroupL2 G →L[ℂ] GroupL2 G) :
    groupTrace (x * y) = ∑' h, x (delta 1) h⁻¹ * y (delta 1) h := by
  have h1 : groupTrace (x * y) = ⟪(star x) (delta 1), y (delta 1)⟫_ℂ := by
    unfold groupTrace
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [h1, lp.inner_eq_tsum]
  refine tsum_congr (fun h => ?_)
  rw [RCLike.inner_apply, star_apply_delta_one hx, RingHomCompTriple.comp_apply, mul_comm]
  simp

/-- The canonical trace is tracial on operators commuting with the right translations. -/
theorem groupTrace_mul_comm {x y : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : ∀ g, x * rightRegular G g = rightRegular G g * x)
    (hy : ∀ g, y * rightRegular G g = rightRegular G g * y) :
    groupTrace (x * y) = groupTrace (y * x) := by
  rw [groupTrace_mul hx, groupTrace_mul hy]
  rw [← (Equiv.inv G).tsum_eq (fun h => y (delta 1) h⁻¹ * x (delta 1) h)]
  refine tsum_congr (fun h => ?_)
  simp [mul_comm]

/-- The canonical trace of `x⋆ x` is the squared norm of `x δ_1`. -/
theorem groupTrace_star_mul_self (x : GroupL2 G →L[ℂ] GroupL2 G) :
    groupTrace (star x * x) = ((‖x (delta 1)‖ : ℝ) : ℂ) ^ 2 := by
  have h1 : groupTrace (star x * x) = ⟪x (delta 1), x (delta 1)⟫_ℂ := by
    unfold groupTrace
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right x (delta 1) (x (delta 1))
  rw [h1, inner_self_eq_norm_sq_to_K]
  rfl

/-- The canonical trace is faithful on operators commuting with the right translations. -/
theorem eq_zero_of_groupTrace_star_mul_self {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : ∀ g, x * rightRegular G g = rightRegular G g * x)
    (h : groupTrace (star x * x) = 0) : x = 0 := by
  rw [groupTrace_star_mul_self] at h
  have h2 : ‖x (delta 1)‖ = 0 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h
    exact_mod_cast this
  exact eq_zero_of_comm_of_apply_delta_one hx (norm_eq_zero.mp h2)

/-- The canonical trace is a normal faithful tracial state on `L(Λ)`. -/
theorem isTrace_groupVN (Λ : Subgroup G) : (groupVN Λ).IsTrace groupTrace := by
  refine ⟨⟨fun n => if n = 0 then delta 1 else 0, ?_, ?_⟩, groupTrace_one, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    have hn' : n ≠ 0 := by simpa using hn
    simp [hn']
  · intro x _
    rw [tsum_eq_single 0]
    · simp only [if_true]; rfl
    · intro n hn
      simp [hn]
  · intro x hx y hy
    exact groupTrace_mul_comm (mul_rightRegular_of_mem_groupVN hx)
      (mul_rightRegular_of_mem_groupVN hy)
  · intro x hx h
    exact eq_zero_of_groupTrace_star_mul_self (mul_rightRegular_of_mem_groupVN hx) h

end Trace

section Factor

variable {G : Type*} [Group G]

/-- A square-summable function that takes one value `c` on an infinite set has `c = 0`. -/
theorem eq_zero_of_infinite_of_forall_eq {ι : Type*} (f : GroupL2 ι) {S : Set ι}
    (hS : S.Infinite) {c : ℂ} (h : ∀ i ∈ S, f i = c) : c = 0 := by
  by_contra hc
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : Summable (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal) := (lp.memℓp f).summable hp
  have hpos : (0 : ℝ) < ‖c‖ ^ (2 : ℝ≥0∞).toReal := Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) _
  have hev : ∀ᶠ i in Filter.cofinite, ‖f i‖ ^ (2 : ℝ≥0∞).toReal < ‖c‖ ^ (2 : ℝ≥0∞).toReal :=
    hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
  rw [Filter.eventually_cofinite] at hev
  refine hS (hev.subset ?_)
  intro i hi
  show ¬ (‖f i‖ ^ (2 : ℝ≥0∞).toReal < ‖c‖ ^ (2 : ℝ≥0∞).toReal)
  rw [h i hi]
  exact lt_irrefl _

/-- `L(Λ)` is a factor when every nontrivial conjugacy class of the group `Λ` is infinite. -/
theorem isFactor_groupVN (Λ : Subgroup G)
    (hICC : ∀ g ∈ Λ, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    (groupVN Λ).IsFactorB := by
  intro z hz hz'
  have hρ : ∀ g, z * rightRegular G g = rightRegular G g * z :=
    mul_rightRegular_of_mem_groupVN hz
  have hconj : ∀ h ∈ Λ, ∀ k, z (delta 1) (h * k * h⁻¹) = z (delta 1) k := by
    intro h hh k
    have h1 : leftRegular G h * z = z * leftRegular G h :=
      (VonNeumannAlgebra.mem_commutant_iff.mp hz') _ (leftRegular_mem_groupVN hh)
    have h2 : leftRegular G h (z (delta 1)) = z (leftRegular G h (delta 1)) :=
      congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta 1)) h1
    have hL : leftRegular G h (z (delta 1)) (h * k) = z (delta 1) k := by
      rw [leftRegular_apply, inv_mul_cancel_left]
    have hR : z (leftRegular G h (delta 1)) (h * k) = z (delta 1) (h * k * h⁻¹) := by
      rw [leftRegular_delta, mul_one, apply_delta_of_comm hρ]
    rw [← hR, ← h2, hL]
  have hvanish : ∀ k, k ≠ 1 → z (delta 1) k = 0 := by
    intro k hk
    by_cases hkΛ : k ∈ Λ
    · refine eq_zero_of_infinite_of_forall_eq (z (delta 1)) (hICC k hkΛ hk) ?_
      rintro _ ⟨h, hh, rfl⟩
      exact hconj h hh k
    · exact apply_delta_one_eq_zero_of_notMem hz hkΛ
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

/-- **A finite conjugacy class obstructs factoriality.** If a nontrivial element of `G` has a
finite conjugacy class, the sum of the left translations over this class is a central element of
`L(G)` that is not a scalar, so `L(G)` is not a factor. -/
theorem not_isFactor_groupVN_top_of_finite {g : G} (hg : g ≠ 1)
    (hfin : {k : G | ∃ h : G, k = h * g * h⁻¹}.Finite) :
    ¬ (groupVN (⊤ : Subgroup G)).IsFactorB := by
  classical
  intro hfac
  have hmem : ∀ k, k ∈ hfin.toFinset ↔ ∃ h : G, k = h * g * h⁻¹ := fun k => hfin.mem_toFinset
  have hzM : ∑ k ∈ hfin.toFinset, leftRegular G k ∈ groupVN (⊤ : Subgroup G) :=
    sum_mem (fun k _ => leftRegular_mem_groupVN (Subgroup.mem_top k))
  have hcomm : ∀ h : G, leftRegular G h * ∑ k ∈ hfin.toFinset, leftRegular G k
      = (∑ k ∈ hfin.toFinset, leftRegular G k) * leftRegular G h := by
    intro h
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_nbij' (fun k => h * k * h⁻¹) (fun k => h⁻¹ * k * h) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨a, rfl⟩ := (hmem k).mp hk
      exact (hmem _).mpr ⟨h * a, by group⟩
    · intro k hk
      obtain ⟨a, rfl⟩ := (hmem k).mp hk
      exact (hmem _).mpr ⟨h⁻¹ * a, by group⟩
    · intro k _
      group
    · intro k _
      group
    · intro k _
      rw [← leftRegular_mul, ← leftRegular_mul]
      congr 1
      group
  have hzM' : ∑ k ∈ hfin.toFinset, leftRegular G k ∈ (groupVN (⊤ : Subgroup G)).commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro x hx
    exact ((mem_groupVN_iff.mp hx) _ (fun h _ => hcomm h)).symm
  obtain ⟨c, hc⟩ := hfac _ hzM hzM'
  have hgC : g ∈ hfin.toFinset := (hmem g).mpr ⟨1, by group⟩
  have h1 : (∑ k ∈ hfin.toFinset, leftRegular G k) (delta 1) g = 1 := by
    rw [sum_apply, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem g hgC]
    · rw [leftRegular_delta, mul_one, delta_apply_self]
    · intro k _ hk
      rw [leftRegular_delta, mul_one, delta_apply_ne (Ne.symm hk)]
  have h2 : (∑ k ∈ hfin.toFinset, leftRegular G k) (delta 1) g = 0 := by
    rw [hc, smul_apply, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply, delta_apply_ne hg,
      smul_zero]
  exact one_ne_zero (h1.symm.trans h2)

/-- **`L(G)` is a factor exactly when `G` has infinite conjugacy classes**: every nontrivial
element of `G` has infinitely many conjugates. -/
theorem isFactor_groupVN_top_iff :
    (groupVN (⊤ : Subgroup G)).IsFactorB ↔
      ∀ g : G, g ≠ 1 → {k : G | ∃ h : G, k = h * g * h⁻¹}.Infinite := by
  constructor
  · intro hfac g hg hfin
    exact not_isFactor_groupVN_top_of_finite hg hfin hfac
  · intro h
    refine isFactor_groupVN ⊤ (fun g _ hg => ?_)
    have h1 : {k : G | ∃ h ∈ (⊤ : Subgroup G), k = h * g * h⁻¹}
        = {k : G | ∃ h : G, k = h * g * h⁻¹} := by
      ext k
      constructor
      · rintro ⟨a, -, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a, Subgroup.mem_top a, rfl⟩
    rw [h1]
    exact h g hg

/-- The group von Neumann algebra of a nontrivial commutative group is not a factor. -/
theorem not_isFactor_groupVN_top_of_comm {A : Type*} [CommGroup A] [Nontrivial A] :
    ¬ (groupVN (⊤ : Subgroup A)).IsFactorB := by
  obtain ⟨g, hg⟩ := exists_ne (1 : A)
  refine not_isFactor_groupVN_top_of_finite hg ((Set.finite_singleton g).subset ?_)
  rintro _ ⟨h, rfl⟩
  show h * g * h⁻¹ = g
  rw [mul_comm h g, mul_inv_cancel_right]

/-- The left translations by the elements of `Λ` are linearly independent in `L(Λ)`. -/
theorem linearIndependent_leftRegular (Λ : Subgroup G) :
    LinearIndependent ℂ (fun h : Λ =>
      (⟨leftRegular G h, leftRegular_mem_groupVN h.2⟩ : (groupVN Λ).toStarSubalgebra)) := by
  let ev : (groupVN Λ).toStarSubalgebra →ₗ[ℂ] GroupL2 G :=
    { toFun := fun x => (x : GroupL2 G →L[ℂ] GroupL2 G) (delta 1)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  refine LinearIndependent.of_comp ev ?_
  have h1 : (ev ∘ fun h : Λ =>
      (⟨leftRegular G h, leftRegular_mem_groupVN h.2⟩ : (groupVN Λ).toStarSubalgebra))
      = (delta : G → GroupL2 G) ∘ (Subtype.val : Λ → G) := by
    funext h
    show leftRegular G h (delta 1) = delta (h : G)
    rw [leftRegular_delta, mul_one]
  rw [h1]
  exact (orthonormal_delta.linearIndependent).comp _ Subtype.val_injective

/-- `L(Λ)` is infinite-dimensional when `Λ` is infinite. -/
theorem not_finiteDimensional_groupVN (Λ : Subgroup G) [Infinite Λ] :
    ¬ FiniteDimensional ℂ (groupVN Λ).toStarSubalgebra := by
  intro hfin
  have := (linearIndependent_leftRegular Λ).finite
  exact not_finite Λ

/-- **The group von Neumann algebra of an ICC group is a factor of type II₁.** More generally,
for a subgroup `Λ` of `G` that is not trivial and all of whose nontrivial conjugacy classes
(under conjugation by `Λ`) are infinite, `L(Λ)` acting on `ℓ²(G)` is a factor of type II₁. -/
theorem isIIOneFactor_groupVN (Λ : Subgroup G) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g ∈ Λ, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    (groupVN Λ).IsIIOneFactor := by
  refine ⟨isFactor_groupVN Λ hICC, ?_, groupTrace, isTrace_groupVN Λ⟩
  obtain ⟨g, hg, hg1⟩ := hne
  have hinf : (Λ : Set G).Infinite := by
    refine (hICC g hg hg1).mono ?_
    rintro _ ⟨h, hh, rfl⟩
    exact Λ.mul_mem (Λ.mul_mem hh hg) (Λ.inv_mem hh)
  have : Infinite Λ := Set.infinite_coe_iff.mpr hinf
  exact not_finiteDimensional_groupVN Λ

end Factor

section PermExample

/-- In the group of all permutations of an infinite set every nontrivial conjugacy class is
infinite. -/
theorem perm_conjClass_infinite {α : Type*} [Infinite α] (σ : Equiv.Perm α) (hσ : σ ≠ 1) :
    {τ : Equiv.Perm α | ∃ ρ ∈ (⊤ : Subgroup (Equiv.Perm α)), τ = ρ * σ * ρ⁻¹}.Infinite := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra h
    refine hσ (Equiv.ext (fun x => ?_))
    by_contra hx
    exact h ⟨x, hx⟩
  have hfin : ({a, σ a} : Set α).Finite := Set.toFinite _
  have hinf : Infinite ↥(({a, σ a} : Set α)ᶜ) := Set.infinite_coe_iff.mpr hfin.infinite_compl
  refine Set.infinite_of_injective_forall_mem
    (f := fun c : ↥(({a, σ a} : Set α)ᶜ) =>
      Equiv.swap (σ a) (c : α) * σ * (Equiv.swap (σ a) (c : α))⁻¹) ?_ ?_
  · intro c d hcd
    have hc : (c : α) ≠ a ∧ (c : α) ≠ σ a := by
      have := c.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
      exact this
    have hd : (d : α) ≠ a ∧ (d : α) ≠ σ a := by
      have := d.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
      exact this
    have key : ∀ e : α, e ≠ a → e ≠ σ a →
        (Equiv.swap (σ a) e * σ * (Equiv.swap (σ a) e)⁻¹) a = e := by
      intro e he1 he2
      rw [Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm he1), Equiv.swap_apply_left]
    have h1 := congrArg (fun τ : Equiv.Perm α => τ a) hcd
    simp only at h1
    rw [key _ hc.1 hc.2, key _ hd.1 hd.2] at h1
    exact Subtype.ext h1
  · intro c
    exact ⟨Equiv.swap (σ a) (c : α), Subgroup.mem_top _, rfl⟩

/-- A concrete factor of type II₁: the group von Neumann algebra of the group of all
permutations of the natural numbers. -/
theorem isIIOneFactor_groupVN_perm_nat :
    (groupVN (⊤ : Subgroup (Equiv.Perm ℕ))).IsIIOneFactor := by
  refine isIIOneFactor_groupVN ⊤ ⟨Equiv.swap 0 1, Subgroup.mem_top _, ?_⟩
    (fun g _ hg => perm_conjClass_infinite g hg)
  intro h
  have := congrArg (fun τ : Equiv.Perm ℕ => τ 0) h
  simp at this

end PermExample

end GroupVonNeumann
