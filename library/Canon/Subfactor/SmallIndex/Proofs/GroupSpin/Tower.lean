import Canon.Lemmas.Subfactor.FixedTower
import Canon.Lemmas.Subfactor.FixedPoint.Index
import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.TensorTower.Permutation
import Canon.Subfactor.Witnesses.JonesTowerAmplification
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.VonNeumann.TraceStarEquiv

/-!
# The Jones tower of a group–subgroup subfactor

Let `α` be an outer action of a finite group `G` on a factor `R` of type II₁, `S` the stabiliser
of a point for a transitive action `ρ` of `G` on `Fin n`, and `P`, `Q` the fixed points of `G` and
`S`. The fixed points of `ρ ⊗ α` in the spin tower amplified by `R` are a Jones tower of
`P ⊆ Q`: the level `1` is the algebra of the equivariant families `(α g x)_{g S}`, `x ∈ Q`.

## Main definitions

* `Subfactor.GroupSpin.action`: the action `ρ ⊗ α`.
* `Subfactor.GroupSpin.level`, `Subfactor.GroupSpin.jones`, `Subfactor.GroupSpin.jonesTrace`: the
  tower.

## Main results

* `Subfactor.GroupSpin.isJonesTower`: it is a Jones tower of `P ⊆ Q`.
-/

open scoped TensorProduct

universe u v

namespace Subfactor

namespace GroupSpin

open TensorTower JonesAmplification

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type v} [Group G] {n : ℕ} (R : VonNeumannAlgebra H)

/-- The spins tensored with `R`, in which the tower lives. -/
abbrev Ambient (n : ℕ) : Type u := TensorTower n ⊗[ℂ] R.toStarSubalgebra

variable {R} (ρ : G →* Equiv.Perm (Fin n))
  (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra))

/-- The action `ρ ⊗ α` on the spins tensored with `R`. -/
noncomputable def action (g : G) : Ambient R n →⋆ₐ[ℂ] Ambient R n where
  toAlgHom := Algebra.TensorProduct.map (permute (ρ g)).toAlgHom
    (α g : R.toStarSubalgebra →⋆ₐ[ℂ] R.toStarSubalgebra).toAlgHom
  map_star' x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t a => simp [map_star]
    | add x y hx hy =>
      refine (congrArg _ (star_add x y)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans ((star_add _ _).symm.trans ?_)))
      exact congrArg star (map_add _ _ _).symm

/-- The action on a pure tensor. -/
theorem action_tmul (g : G) (t : TensorTower n) (a : R.toStarSubalgebra) :
    action ρ α g (t ⊗ₜ[ℂ] a) = permute (ρ g) t ⊗ₜ[ℂ] α g a := rfl

/-- The spin level amplified by `R`. -/
noncomputable def fullLevel (R : VonNeumannAlgebra H) (n k : ℕ) :
    StarSubalgebra ℂ (Ambient R n) :=
  ampLevel R.toStarSubalgebra (spinLevel n k)

/-- The level `k` of the tower: the fixed points of the action in the amplified spin level. -/
noncomputable def level (k : ℕ) : StarSubalgebra ℂ (Ambient R n) :=
  FixedTower.level (action ρ α) (fullLevel R n k)

/-- The Jones projections of the tower. -/
noncomputable def jones (R : VonNeumannAlgebra H) (n k : ℕ) : Ambient R n :=
  spinJones n k ⊗ₜ[ℂ] 1

/-- The trace of the tower. -/
noncomputable def jonesTrace {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) (n : ℕ) [NeZero n] :
    Ambient R n →ₗ[ℂ] ℂ :=
  ampTr TensorTower.tr (traceFunctional hτ)

/-- The action fixes the Jones projections. -/
theorem action_jones (g : G) (k : ℕ) : action ρ α g (jones R n k) = jones R n k := by
  rw [jones, action_tmul, permute_spinJones, map_one]

/-- The action preserves the amplified spin levels. -/
theorem action_mem_fullLevel (g : G) (k : ℕ) {x : Ambient R n} (hx : x ∈ fullLevel R n k) :
    action ρ α g x ∈ fullLevel R n k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, a, rfl⟩ := hx
    rw [action_tmul]
    exact tmul_mem_ampLevel (permute_mem_spinLevel _ ht) _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact SMulMemClass.smul_mem c hx

/-- A spin level lies in a local algebra. -/
theorem spinLevel_le_loc (k : ℕ) : spinLevel n k ≤ loc n (Finset.range (k / 2 + 1)) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [spinLevel_even, Nat.mul_div_cancel_left m two_pos]
    exact level_mono m
  · rw [show (2 * m + 1) / 2 = m by omega]
    exact fun _ hz => (mem_spinLevel_odd.1 hz).1

/-- The spin tower amplified by `R` is an algebraic Jones tower. -/
theorem isAlgebraicJonesTower_fullLevel [NeZero n] {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) :
    IsAlgebraicJonesTower (fullLevel R n) (jones R n) (jonesTrace hτ n) :=
  isAlgebraicJonesTower_ampLevel isAlgebraicJonesTower_spin (traceFunctional_one hτ)
    (traceFunctional_mul_comm hτ) fun k _ hx hx0 =>
      exists_pos_ampTr_star_mul_self_of_mem_loc (exists_pos_traceFunctional hτ)
        (ampLevel_mono (spinLevel_le_loc k) hx) hx0

/-- The coefficient of a tensor at a functional of the spins. -/
noncomputable def slice (f : TensorTower n →ₗ[ℂ] ℂ) : Ambient R n →ₗ[ℂ] R.toStarSubalgebra :=
  (TensorProduct.lid ℂ R.toStarSubalgebra).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id

/-- The coefficient of a pure tensor. -/
theorem slice_tmul (f : TensorTower n →ₗ[ℂ] ℂ) (t : TensorTower n) (a : R.toStarSubalgebra) :
    slice f (t ⊗ₜ[ℂ] a) = f t • a := by
  simp [slice]

/-- The functional that reads the diagonal coefficient at the first site. -/
noncomputable def coord [NeZero n] (i : Fin n) : TensorTower n →ₗ[ℂ] ℂ :=
  (n : ℂ) • TensorTower.tr ∘ₗ LinearMap.mulLeft ℂ (siteUnit 0 i i)

/-- The diagonal coefficients of the diagonal matrix units. -/
theorem coord_siteUnit [NeZero n] (i j : Fin n) :
    coord i (siteUnit (n := n) 0 j j) = if i = j then 1 else 0 := by
  show (n : ℂ) * TensorTower.tr (siteUnit (n := n) 0 i i * siteUnit 0 j j) = _
  rw [siteUnit_mul_siteUnit]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl, ← mul_one (siteUnit 0 i i),
      tr_siteUnit_mul (T := ∅) (Finset.notMem_empty 0) i i (one_mem _), if_pos rfl,
      TensorTower.tr_one, mul_one, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n))]
  · rw [if_neg h, if_neg h, map_zero, mul_zero]

/-- The diagonal family of the first site with coefficients `r`. -/
noncomputable def diagonal (r : Fin n → R.toStarSubalgebra) : Ambient R n :=
  ∑ i, siteUnit 0 i i ⊗ₜ[ℂ] r i

/-- The coefficients of a diagonal family. -/
theorem slice_coord_diagonal [NeZero n] (r : Fin n → R.toStarSubalgebra) (i : Fin n) :
    slice (coord i) (diagonal r) = r i := by
  simp [diagonal, map_sum, slice_tmul, coord_siteUnit, ite_smul]

/-- A diagonal family lies in the first level. -/
theorem diagonal_mem_fullLevel (r : Fin n → R.toStarSubalgebra) :
    diagonal r ∈ fullLevel R n 1 :=
  sum_mem fun i _ => tmul_mem_ampLevel (siteUnit_diag_mem_spinLevel 0 i) _

/-- The elements of the first amplified level are the diagonal families. -/
theorem exists_eq_diagonal {x : Ambient R n} (hx : x ∈ fullLevel R n 1) :
    ∃ r, x = diagonal r := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, a, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := exists_eq_sum_of_mem_spinLevel_odd (m := 0) ht
    have hy' : ∀ i, ∃ c : ℂ, y i = c • (1 : TensorTower n) := fun i => by
      have h := hy i
      rw [level_zero, StarSubalgebra.mem_bot] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
    choose c hc using hy'
    refine ⟨fun i => c i • a, ?_⟩
    rw [diagonal, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i, smul_mul_assoc, one_mul, TensorProduct.smul_tmul]
  | zero => exact ⟨0, by simp [diagonal]⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, by simp [diagonal, TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  | smul c x _ hx =>
    obtain ⟨r, rfl⟩ := hx
    exact ⟨c • r, by simp [diagonal, Finset.smul_sum, TensorProduct.tmul_smul]⟩

/-- Diagonal families multiply entrywise. -/
theorem diagonal_mul (r s : Fin n → R.toStarSubalgebra) :
    diagonal r * diagonal s = diagonal fun i => r i * s i := by
  unfold diagonal
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_same]
  · intro j _ hj
    rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_of_ne 0 (Ne.symm hj),
      TensorProduct.zero_tmul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The constant family is a pure tensor. -/
theorem diagonal_const (a : R.toStarSubalgebra) :
    diagonal (fun _ => a) = (1 : TensorTower n) ⊗ₜ[ℂ] a := by
  rw [diagonal, ← TensorProduct.sum_tmul, sum_siteUnit_diag]

/-- The action permutes and twists the coefficients of a diagonal family. -/
theorem action_diagonal (g : G) (r : Fin n → R.toStarSubalgebra) :
    action ρ α g (diagonal r) = diagonal fun i => α g (r ((ρ g)⁻¹ i)) := by
  simp only [diagonal, map_sum, action_tmul, permute_siteUnit]
  refine Fintype.sum_equiv (ρ g) _ _ fun i => ?_
  simp

variable (x₀ : Fin n) (hρ : ∀ i, ∃ g, ρ g x₀ = i)

/-- A chosen element of the group that carries the base point to `i`. -/
noncomputable def rep (i : Fin n) : G := (hρ i).choose

/-- The chosen element carries the base point to `i`. -/
theorem rho_rep (i : Fin n) : ρ (rep ρ x₀ hρ i) x₀ = i := (hρ i).choose_spec

/-- The equivariant family of `x`. -/
noncomputable def family (x : R.toStarSubalgebra) : Ambient R n :=
  diagonal fun i => α (rep ρ x₀ hρ i) x

variable {ρ α x₀ hρ} {S : Subgroup G} (hS : ∀ g, g ∈ S ↔ ρ g x₀ = x₀)

include hS in
/-- On a fixed point of the stabiliser the action depends on the image of the base point only. -/
theorem apply_eq_of_rho_eq {x : R.toStarSubalgebra} (hx : ∀ s ∈ S, α s x = x) {g h : G}
    (hgh : ρ g x₀ = ρ h x₀) : α g x = α h x := by
  have hmem : h⁻¹ * g ∈ S := (hS _).2 (by
    simp [map_mul, hgh])
  calc α g x = α (h * (h⁻¹ * g)) x := by rw [mul_inv_cancel_left]
    _ = α h x := by rw [action_mul_apply, hx _ hmem]

include hS in
/-- The family of a fixed point of the stabiliser is fixed by the action. -/
theorem family_mem_level {x : R.toStarSubalgebra} (hx : ∀ s ∈ S, α s x = x) :
    family ρ α x₀ hρ x ∈ level ρ α 1 := by
  refine FixedTower.mem_level.2 ⟨diagonal_mem_fullLevel _, fun g => ?_⟩
  rw [family, action_diagonal]
  congr 1
  funext i
  rw [← action_mul_apply]
  refine apply_eq_of_rho_eq hS hx ?_
  simp [map_mul, rho_rep]

include hS in
/-- The first level consists of the families of the fixed points of the stabiliser. -/
theorem exists_eq_family [NeZero n] {z : Ambient R n} (hz : z ∈ level ρ α 1) :
    ∃ x, (∀ s ∈ S, α s x = x) ∧ z = family ρ α x₀ hρ x := by
  obtain ⟨hzf, hzg⟩ := FixedTower.mem_level.1 hz
  obtain ⟨r, rfl⟩ := exists_eq_diagonal hzf
  have hr : ∀ g i, α g (r ((ρ g)⁻¹ i)) = r i := fun g i => by
    have h := congrArg (slice (coord i)) (hzg g)
    rwa [action_diagonal, slice_coord_diagonal, slice_coord_diagonal] at h
  refine ⟨r x₀, fun s hs => ?_, ?_⟩
  · have h := hr s x₀
    rwa [show (ρ s)⁻¹ x₀ = x₀ from Equiv.Perm.inv_eq_iff_eq.2 ((hS s).1 hs).symm] at h
  · unfold family
    congr 1
    funext i
    have h := hr (rep ρ x₀ hρ i) i
    rw [show (ρ (rep ρ x₀ hρ i))⁻¹ i = x₀ from
      Equiv.Perm.inv_eq_iff_eq.2 (rho_rep ρ x₀ hρ i).symm] at h
    exact h.symm

/-- The zeroth level consists of the fixed points of the group. -/
theorem exists_eq_one_tmul [NeZero n] {z : Ambient R n} (hz : z ∈ level ρ α 0) :
    ∃ a, (∀ g, α g a = a) ∧ z = (1 : TensorTower n) ⊗ₜ[ℂ] a := by
  obtain ⟨hzf, hzg⟩ := FixedTower.mem_level.1 hz
  have hz0 : z ∈ ampLevel R.toStarSubalgebra (⊥ : StarSubalgebra ℂ (TensorTower n)) := by
    rw [← level_zero, ← spinLevel_even]
    exact hzf
  obtain ⟨a, rfl⟩ := exists_eq_one_tmul_of_mem_ampLevel_bot hz0
  refine ⟨a, fun g => ?_, rfl⟩
  have h := congrArg (slice TensorTower.tr) (hzg g)
  rwa [action_tmul, map_one, slice_tmul, slice_tmul, TensorTower.tr_one, one_smul, one_smul] at h

/-- A fixed point of the group gives an element of the zeroth level. -/
theorem one_tmul_mem_level {a : R.toStarSubalgebra} (ha : ∀ g, α g a = a) :
    (1 : TensorTower n) ⊗ₜ[ℂ] a ∈ level ρ α 0 :=
  FixedTower.mem_level.2 ⟨tmul_mem_ampLevel (one_mem _) a, fun g => by
    rw [action_tmul, map_one, ha g]⟩

include hS in
/-- The fixed point families of a Galois basis turn a spin operator `t` into its diagonal part at
the first site, times `n`. -/
theorem exists_family_sandwich [Fintype G] [NeZero n] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hρ : ∀ i, ∃ g, ρ g x₀ = i) :
    ∃ (m : ℕ) (u v : Fin m → Ambient R n), (∀ i, u i ∈ level ρ α 1) ∧
      (∀ i, v i ∈ level ρ α 1) ∧ ∀ t : TensorTower n, ∑ i, u i * (t ⊗ₜ[ℂ] 1) * v i =
        ((n : ℂ) • ∑ p, siteUnit 0 p p * t * siteUnit 0 p p) ⊗ₜ[ℂ] 1 := by
  classical
  obtain ⟨m, a, b, ha, hb, hab⟩ := hα.exists_galoisBasis_subgroup hR S
  refine ⟨m, fun i => family ρ α x₀ hρ ((n : ℂ) • a i), fun i => family ρ α x₀ hρ (b i),
    fun i => family_mem_level hS fun s hs => by rw [map_smul, ha s hs],
    fun i => family_mem_level hS fun s hs => hb s hs i, fun t => ?_⟩
  have key : ∀ p q : Fin n, ∑ i, α (rep ρ x₀ hρ p) ((n : ℂ) • a i) * α (rep ρ x₀ hρ q) (b i) =
      if p = q then (n : ℂ) • (1 : R.toStarSubalgebra) else 0 := by
    intro p q
    have h1 : ∀ i, α (rep ρ x₀ hρ p) ((n : ℂ) • a i) * α (rep ρ x₀ hρ q) (b i) =
        (n : ℂ) • α (rep ρ x₀ hρ q)
          (α ((rep ρ x₀ hρ q)⁻¹ * rep ρ x₀ hρ p) (a i) * b i) := fun i => by
      rw [map_smul, smul_mul_assoc, map_mul, ← action_mul_apply, mul_inv_cancel_left]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.smul_sum, ← map_sum, hab]
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos (by rw [inv_mul_cancel]; exact S.one_mem), if_pos rfl, map_one]
    · rw [if_neg, if_neg hpq, map_zero, smul_zero]
      intro hmem
      refine hpq ?_
      have h := (hS _).1 hmem
      rw [map_mul, Equiv.Perm.mul_apply, rho_rep, map_inv, Equiv.Perm.inv_eq_iff_eq,
        rho_rep] at h
      exact h
  calc ∑ i, family ρ α x₀ hρ ((n : ℂ) • a i) * (t ⊗ₜ[ℂ] 1) * family ρ α x₀ hρ (b i)
      = ∑ p, ∑ q, (siteUnit 0 p p * t * siteUnit 0 q q) ⊗ₜ[ℂ]
          ∑ i, α (rep ρ x₀ hρ p) ((n : ℂ) • a i) * α (rep ρ x₀ hρ q) (b i) := by
        simp only [family, diagonal, Finset.sum_mul, Finset.mul_sum,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.tmul_sum]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun q _ => Finset.sum_comm).trans ?_
        exact Finset.sum_comm
    _ = ((n : ℂ) • ∑ p, siteUnit 0 p p * t * siteUnit 0 p p) ⊗ₜ[ℂ]
          (1 : R.toStarSubalgebra) := by
        rw [Finset.smul_sum, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · rw [key, if_pos rfl, TensorProduct.smul_tmul]
        · intro q _ hq
          rw [key, if_neg (Ne.symm hq), TensorProduct.tmul_zero]
        · intro h
          exact absurd (Finset.mem_univ p) h

include hS in
/-- The first step has a basis of fixed points. -/
theorem exists_basis_level_one [Fintype G] [NeZero n] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hρ : ∀ i, ∃ g, ρ g x₀ = i) :
    ∃ (m : ℕ) (u v : Fin m → Ambient R n), (∀ i, u i ∈ level ρ α 1) ∧
      (∀ i, v i ∈ level ρ α 1) ∧ ∑ i, u i * jones R n 1 * v i = 1 := by
  obtain ⟨m, u, v, hu, hv, huv⟩ := exists_family_sandwich hS hα hR hρ
  refine ⟨m, u, v, hu, hv, ?_⟩
  have hsand : ∀ p q : Fin n, siteUnit (n := n) 0 p p * spinJones n 1 * siteUnit 0 q q =
      (n : ℂ)⁻¹ • siteUnit 0 p q := by
    intro p q
    have h := siteUnit_eq_smul_avgProj (n := n) 0 p q
    rw [show spinJones n 1 = avgProj 0 from spinJones_even 0, h, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_smul]
  rw [jones, huv, Finset.sum_congr rfl fun p _ => hsand p p, ← Finset.smul_sum,
    sum_siteUnit_diag, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), one_smul,
    Algebra.TensorProduct.one_def]

include hS in
/-- The fixed points in the amplified spin tower are an algebraic Jones tower. -/
theorem isAlgebraicJonesTower [Fintype G] [NeZero n] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ)
    (hρ : ∀ i, ∃ g, ρ g x₀ = i) :
    IsAlgebraicJonesTower (level ρ α) (jones R n) (jonesTrace hτ n) := by
  obtain ⟨m, u, v, hu, hv, huv⟩ := exists_basis_level_one hS hα hR hρ
  exact FixedTower.isAlgebraicJonesTower (isAlgebraicJonesTower_fullLevel hτ)
    (fun g k x hx => action_mem_fullLevel ρ α g k hx) (fun g k => action_jones ρ α g k) hu hv huv

variable {P Q : VonNeumannAlgebra H}

/-- An element of the fixed point algebra of `S`, as an element of `R`. -/
def incl' (hQ : IsFixedPointAlgebra R α (S : Set G) Q) (x : Q.toStarSubalgebra) :
    R.toStarSubalgebra :=
  ⟨x, hQ.1 x.2⟩

/-- An element of the fixed point algebra of `S` is fixed by `S`. -/
theorem apply_incl' (hQ : IsFixedPointAlgebra R α (S : Set G) Q) (x : Q.toStarSubalgebra) :
    ∀ s ∈ S, α s (incl' hQ x) = incl' hQ x :=
  fun s hs => (hQ.2 (incl' hQ x)).1 x.2 s hs

/-- The equivariant families as a star-homomorphism of the fixed point algebra of `S` into the
first level. -/
noncomputable def levelOneHom (hQ : IsFixedPointAlgebra R α (S : Set G) Q)
    (hS : ∀ g, g ∈ S ↔ ρ g x₀ = x₀) (hρ : ∀ i, ∃ g, ρ g x₀ = i) :
    Q.toStarSubalgebra →⋆ₐ[ℂ] level ρ α 1 :=
    { toFun := fun x => ⟨family ρ α x₀ hρ (incl' hQ x), family_mem_level hS (apply_incl' hQ x)⟩
      map_one' := Subtype.ext (by
        show family ρ α x₀ hρ (incl' hQ 1) = 1
        rw [family, show incl' hQ 1 = 1 from rfl]
        simp only [map_one, diagonal_const, Algebra.TensorProduct.one_def])
      map_mul' := fun x y => Subtype.ext (by
        show family ρ α x₀ hρ (incl' hQ (x * y)) = family ρ α x₀ hρ (incl' hQ x) * family ρ α x₀ hρ (incl' hQ y)
        rw [family, family, family, diagonal_mul, show incl' hQ (x * y) = incl' hQ x * incl' hQ y from rfl]
        simp only [map_mul])
      map_zero' := Subtype.ext (by
        show family ρ α x₀ hρ (incl' hQ 0) = 0
        rw [family, show incl' hQ 0 = 0 from rfl]
        simp [diagonal])
      map_add' := fun x y => Subtype.ext (by
        show family ρ α x₀ hρ (incl' hQ (x + y)) = family ρ α x₀ hρ (incl' hQ x) + family ρ α x₀ hρ (incl' hQ y)
        rw [family, family, family, show incl' hQ (x + y) = incl' hQ x + incl' hQ y from rfl]
        simp only [map_add, diagonal, TensorProduct.tmul_add, Finset.sum_add_distrib])
      commutes' := fun c => Subtype.ext (by
        show family ρ α x₀ hρ (incl' hQ (algebraMap ℂ _ c)) = algebraMap ℂ (Ambient R n) c
        rw [family, show incl' hQ (algebraMap ℂ _ c) = algebraMap ℂ _ c from rfl]
        simp only [AlgHomClass.commutes, diagonal_const]
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def])
      map_star' := fun x => Subtype.ext (by
        show family ρ α x₀ hρ (incl' hQ (star x)) = star (family ρ α x₀ hρ (incl' hQ x))
        rw [family, family, show incl' hQ (star x) = star (incl' hQ x) from rfl]
        simp only [diagonal, star_sum, TensorProduct.star_tmul, star_siteUnit, map_star]) }


/-- The coefficients of an equivariant family of the first level. -/
theorem slice_coord_levelOneHom [NeZero n] (hQ : IsFixedPointAlgebra R α (S : Set G) Q)
    (hS : ∀ g, g ∈ S ↔ ρ g x₀ = x₀) (hρ : ∀ i, ∃ g, ρ g x₀ = i) (x : Q.toStarSubalgebra)
    (i : Fin n) :
    slice (coord i) (levelOneHom hQ hS hρ x : Ambient R n) =
      α (rep ρ x₀ hρ i) (incl' hQ x) :=
  slice_coord_diagonal _ i

/-- The first level is a copy of the fixed point algebra of `S`. -/
theorem levelOneHom_bijective [NeZero n] (hQ : IsFixedPointAlgebra R α (S : Set G) Q)
    (hS : ∀ g, g ∈ S ↔ ρ g x₀ = x₀) (hρ : ∀ i, ∃ g, ρ g x₀ = i) :
    Function.Bijective (levelOneHom hQ hS hρ) := by
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · have h := slice_coord_levelOneHom hQ hS hρ x x₀
    rw [hxy, slice_coord_levelOneHom hQ hS hρ y x₀] at h
    exact Subtype.ext (congrArg Subtype.val (EquivLike.injective (α _) h.symm) :)
  · obtain ⟨x, hx, hzx⟩ := exists_eq_family hS (hρ := hρ) z.2
    exact ⟨⟨x, (hQ.2 x).2 hx⟩, Subtype.ext hzx.symm⟩

/-- The zeroth level is the image of the fixed point algebra of the group. -/
theorem levelOneHom_mem_level_zero_iff [NeZero n]
    (hP : IsFixedPointAlgebra R α Set.univ P) (hQ : IsFixedPointAlgebra R α (S : Set G) Q)
    (hS : ∀ g, g ∈ S ↔ ρ g x₀ = x₀) (hρ : ∀ i, ∃ g, ρ g x₀ = i) (x : Q.toStarSubalgebra) :
    (levelOneHom hQ hS hρ x : Ambient R n) ∈ level ρ α 0 ↔ (x : H →L[ℂ] H) ∈ P := by
  constructor
  · intro hx
    obtain ⟨a, ha, hxa⟩ := exists_eq_one_tmul hx
    have h := slice_coord_levelOneHom hQ hS hρ x x₀
    rw [hxa, ← diagonal_const a, slice_coord_diagonal,
      apply_eq_of_rho_eq hS (apply_incl' hQ x) (h := 1) (by rw [rho_rep, map_one]; rfl),
      action_one_apply] at h
    refine (hP.2 (incl' hQ x)).2 fun g _ => ?_
    rw [← h]
    exact ha g
  · intro hx
    have hall : ∀ g, α g (incl' hQ x) = incl' hQ x := fun g =>
      (hP.2 (incl' hQ x)).1 hx g trivial
    show family ρ α x₀ hρ (incl' hQ x) ∈ level ρ α 0
    rw [family]
    simp only [hall, diagonal_const]
    exact one_tmul_mem_level hall

/-- The trace of an equivariant family is the trace of its element. -/
theorem trace_levelOneHom [NeZero n] {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) (hR : R.IsFactorB)
    (hQ : IsFixedPointAlgebra R α (S : Set G) Q)
    (hS : ∀ g, g ∈ S ↔ ρ g x₀ = x₀) (hρ : ∀ i, ∃ g, ρ g x₀ = i) (x : Q.toStarSubalgebra) :
    jonesTrace hτ n (levelOneHom hQ hS hρ x : Ambient R n) = τ x := by
  have hQt : ∀ g, traceFunctional hτ (α g (incl' hQ x)) = τ x := fun g =>
    hτ.apply_starAlgEquiv hR hτ (α g) (incl' hQ x)
  have hu : ∀ i : Fin n, TensorTower.tr (siteUnit (n := n) 0 i i) = (n : ℂ)⁻¹ := fun i => by
    rw [← mul_one (siteUnit 0 i i), tr_siteUnit_mul (T := ∅) (Finset.notMem_empty 0) i i
      (one_mem _), if_pos rfl, TensorTower.tr_one, mul_one]
  show ampTr TensorTower.tr (traceFunctional hτ) (family ρ α x₀ hρ (incl' hQ x)) = τ x
  rw [family, diagonal, map_sum]
  simp only [ampTr_tmul, hu, hQt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n) : (n : ℂ) ≠ 0),
    one_mul]

include hS in
/-- **The fixed points in the amplified spin tower are a Jones tower of the group–subgroup
subfactor.** -/
theorem isJonesTower [Fintype G] [NeZero n] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) (hρ : ∀ i, ∃ g, ρ g x₀ = i)
    (hP : IsFixedPointAlgebra R α Set.univ P) (hQ : IsFixedPointAlgebra R α (S : Set G) Q) :
    IsJonesTower P Q (level ρ α) (jones R n) (jonesTrace hτ n) := by
  have hQf := hP.isIIOneFactor hα hR hQ
  refine isJonesTower_of_isAlgebraicJonesTower (hP.isIIOneFactor_univ hα hR) hQf
    (hP.le_of_univ hQ) ?_ (isAlgebraicJonesTower hS hα hR hτ hρ)
    ⟨StarAlgEquiv.ofBijective (levelOneHom hQ hS hρ) (levelOneHom_bijective hQ hS hρ),
      fun x => levelOneHom_mem_level_zero_iff hP hQ hS hρ x, fun τ' hτ' x => ?_⟩
  · rw [hP.jonesIndex_eq_index hα hR hQ]
    exact ENNReal.natCast_ne_top _
  · rw [VonNeumannAlgebra.IsTrace.eq_of_isFactor hQf.1 (hτ.of_le hQ.1) hτ' x.2]
    exact trace_levelOneHom hτ hR.1 hQ hS hρ x

end GroupSpin

end Subfactor
