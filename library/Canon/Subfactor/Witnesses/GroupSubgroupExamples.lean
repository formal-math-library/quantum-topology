import Canon.Lemmas.Subfactor.OuterFixedPoints
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.VonNeumann.Witnesses.FinitaryPermutations
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Group–subgroup subfactors of every finite group and subgroup

A finite group `G` embeds in the permutations of `ℕ ≃ ℕ × G` by translation of the second
factor; these permutations normalise the finitary ones and, but for the identity, are not
finitary. Conjugation by their left translations is an outer action of `G` on `L(S_∞)`. So every
subgroup `S` gives a group–subgroup subfactor of index `[G : S]`, proper when `S ≠ G`.

## Main results

* `GroupVonNeumann.exists_isOuterAction_groupVN_finitaryPerm`
* `GroupVonNeumann.exists_isGroupSubgroupSubfactor_index`
* `GroupVonNeumann.exists_isGroupSubgroupSubfactor_three_ne`
-/

open Subfactor

namespace GroupVonNeumann

variable {G : Type} [Group G]

/-- The fixed points of a family of unitary conjugations form a von Neumann algebra. -/
theorem exists_isFixedPointAlgebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H}
    (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)) (U : G →* (H →L[ℂ] H))
    (hU : ∀ g, star (U g) = U g⁻¹) (hα : ∀ g x, (α g x : H →L[ℂ] H) = U g * x * U g⁻¹)
    (S : Set G) : ∃ P, IsFixedPointAlgebra R α S P := by
  let P : VonNeumannAlgebra H :=
    { toStarSubalgebra :=
        StarSubalgebra.centralizer ℂ ((R.commutant : Set (H →L[ℂ] H)) ∪ U '' S)
      centralizer_centralizer' := Set.centralizer_centralizer_centralizer _ }
  have hinv : ∀ g, U g⁻¹ * U g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have hinv' : ∀ g, U g * U g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have hmem : ∀ x, x ∈ P ↔ x ∈ R ∧ ∀ g ∈ S, U g * x = x * U g := fun x => by
    change x ∈ StarSubalgebra.centralizer ℂ _ ↔ _
    rw [StarSubalgebra.mem_centralizer_iff]
    constructor
    · intro h
      refine ⟨?_, fun g hg => (h _ (Or.inr ⟨g, hg, rfl⟩)).1⟩
      rw [← VonNeumannAlgebra.commutant_commutant R, VonNeumannAlgebra.mem_commutant_iff]
      exact fun y hy => (h y (Or.inl hy)).1
    · rintro ⟨hx, hS⟩ y (hy | ⟨g, hg, rfl⟩)
      · rw [← VonNeumannAlgebra.commutant_commutant R, VonNeumannAlgebra.mem_commutant_iff] at hx
        exact ⟨hx y hy, hx _ (star_mem hy)⟩
      · refine ⟨hS g hg, ?_⟩
        rw [hU]
        calc U g⁻¹ * x = U g⁻¹ * (x * U g) * U g⁻¹ := by
              rw [mul_assoc, mul_assoc, hinv', mul_one]
          _ = x * U g⁻¹ := by rw [← hS g hg, ← mul_assoc, hinv, one_mul]
  refine ⟨P, fun x hx => ((hmem x).1 hx).1, fun x => ⟨fun hx g hg => Subtype.ext ?_, fun hx => ?_⟩⟩
  · rw [hα, ((hmem _).1 hx).2 g hg, mul_assoc, hinv', mul_one]
  · refine (hmem _).2 ⟨x.2, fun g hg => ?_⟩
    have e := congrArg Subtype.val (hx g hg)
    rw [hα] at e
    conv_rhs => rw [← e]
    rw [mul_assoc, mul_assoc, hinv, mul_one]

/-- The action of a group by unitary conjugations that keep an algebra. -/
noncomputable def conjAction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : VonNeumannAlgebra H} (U : G →* (H →L[ℂ] H))
    (hU : ∀ g, star (U g) = U g⁻¹) (hR : ∀ g, ∀ x ∈ R, U g * x * U g⁻¹ ∈ R) :
    G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra) :=
  let c (g : G) (x : R.toStarSubalgebra) : R.toStarSubalgebra := ⟨_, hR g x x.2⟩
  have hc : ∀ g h x, c g (c h x) = c (g * h) x := fun g h x => Subtype.ext (by
    show U g * (U h * x * U h⁻¹) * U g⁻¹ = U (g * h) * x * U (g * h)⁻¹
    simp only [mul_inv_rev, map_mul, mul_assoc])
  have hone : ∀ x, c 1 x = x := fun x => Subtype.ext (by
    show U 1 * x * U 1⁻¹ = x
    rw [inv_one, map_one, one_mul, mul_one])
  { toFun := fun g =>
      { toFun := c g
        invFun := c g⁻¹
        left_inv := fun x => by rw [hc, inv_mul_cancel, hone]
        right_inv := fun x => by rw [hc, mul_inv_cancel, hone]
        map_mul' := fun x y => Subtype.ext (by
          show U g * (x * y) * U g⁻¹ = U g * x * U g⁻¹ * (U g * y * U g⁻¹)
          simp only [mul_assoc]
          rw [← mul_assoc (U g⁻¹) (U g), ← map_mul, inv_mul_cancel, map_one, one_mul])
        map_add' := fun x y => Subtype.ext (by
          show U g * (x + y) * U g⁻¹ = U g * x * U g⁻¹ + U g * y * U g⁻¹
          rw [mul_add, add_mul])
        map_star' := fun x => Subtype.ext (by
          show U g * star (x : H →L[ℂ] H) * U g⁻¹ = star (U g * x * U g⁻¹)
          rw [star_mul, star_mul, hU, hU, inv_inv, mul_assoc])
        map_smul' := fun a x => Subtype.ext (by
          show U g * (a • (x : H →L[ℂ] H)) * U g⁻¹ = a • (U g * x * U g⁻¹)
          rw [mul_smul_comm, smul_mul_assoc]) }
    map_one' := StarAlgEquiv.ext hone
    map_mul' := fun g h => StarAlgEquiv.ext fun x => (hc g h x).symm }

/-- A finite group acts on `ℕ` so that every element but the identity moves every number. -/
theorem exists_hom_perm_nat_ne (G : Type) [Group G] [Finite G] :
    ∃ π : G →* Equiv.Perm ℕ, ∀ g, g ≠ 1 → ∀ x, π g x ≠ x := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ × G) (β := ℕ)
  refine ⟨{ toFun := fun g => e.permCongr (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.mulLeft g))
            map_one' := by ext x; simp
            map_mul' := fun g h => by ext x; simp [Prod.map] }, fun g hg x hx => hg ?_⟩
  have h := congrArg (fun y => (e.symm y).2) hx
  simpa using h

/-- The finitary permutations are normal. -/
theorem conj_mem_finitaryPerm (σ : Equiv.Perm ℕ) {τ : Equiv.Perm ℕ} (hτ : τ ∈ finitaryPerm) :
    σ * τ * σ⁻¹ ∈ finitaryPerm := by
  rw [mem_finitaryPerm_iff_finite] at hτ ⊢
  refine (hτ.image σ).subset fun x hx => ⟨σ⁻¹ x, fun h => hx ?_, by simp⟩
  show σ (τ (σ⁻¹ x)) = x
  rw [h]
  simp

/-- Conjugation by the left translation of any permutation keeps `L(S_∞)`. -/
theorem leftRegular_conj_mem (σ : Equiv.Perm ℕ) {x : GroupL2 (Equiv.Perm ℕ) →L[ℂ] _}
    (hx : x ∈ groupVN finitaryPerm) :
    leftRegular _ σ * x * leftRegular _ σ⁻¹ ∈ groupVN finitaryPerm := by
  rw [mem_groupVN_iff] at hx ⊢
  intro y hy
  have h1 : leftRegular _ σ * leftRegular _ σ⁻¹ = 1 := by
    rw [← leftRegular_mul, mul_inv_cancel, leftRegular_one]
  have h2 : leftRegular _ σ⁻¹ * leftRegular _ σ = 1 := by
    rw [← leftRegular_mul, inv_mul_cancel, leftRegular_one]
  have e := hx (leftRegular _ σ⁻¹ * y * leftRegular _ σ) fun h hh => by
    have e₁ : leftRegular _ h * leftRegular _ σ⁻¹ =
        leftRegular _ σ⁻¹ * leftRegular _ (σ * h * σ⁻¹) := by
      rw [← leftRegular_mul, ← leftRegular_mul]; group
    have e₂ : leftRegular _ (σ * h * σ⁻¹) * leftRegular _ σ =
        leftRegular _ σ * leftRegular _ h := by
      rw [← leftRegular_mul, ← leftRegular_mul]; group
    rw [← mul_assoc, ← mul_assoc, e₁, mul_assoc (leftRegular _ σ⁻¹) _ y,
      hy _ (conj_mem_finitaryPerm σ hh), mul_assoc, mul_assoc, e₂]
    simp only [mul_assoc]
  calc y * (leftRegular _ σ * x * leftRegular _ σ⁻¹)
      = leftRegular _ σ * (leftRegular _ σ⁻¹ * y * leftRegular _ σ * x) * leftRegular _ σ⁻¹ := by
        simp only [← mul_assoc, h1, one_mul]
    _ = leftRegular _ σ * x * leftRegular _ σ⁻¹ * y := by
        rw [e]
        simp only [mul_assoc, h1, mul_one]

/-- The translations by the images of the elements of a group. -/
noncomputable def permUnitary (π : G →* Equiv.Perm ℕ) :
    G →* (GroupL2 (Equiv.Perm ℕ) →L[ℂ] GroupL2 (Equiv.Perm ℕ)) where
  toFun g := leftRegular _ (π g)
  map_one' := by rw [map_one, leftRegular_one]
  map_mul' g h := by rw [map_mul, leftRegular_mul]

/-- The action on `L(S_∞)` of a group of permutations of `ℕ`. -/
noncomputable def permAction (π : G →* Equiv.Perm ℕ) :
    G →* ((groupVN finitaryPerm).toStarSubalgebra ≃⋆ₐ[ℂ]
      (groupVN finitaryPerm).toStarSubalgebra) :=
  conjAction (permUnitary π)
    (fun g => by
      show star (leftRegular _ (π g)) = leftRegular _ (π g⁻¹)
      rw [star_leftRegular, map_inv])
    fun g x hx => by
      show leftRegular _ (π g) * x * leftRegular _ (π g⁻¹) ∈ _
      rw [map_inv]
      exact leftRegular_conj_mem (π g) hx

/-- The action of a permutation on an operator. -/
theorem coe_permAction (π : G →* Equiv.Perm ℕ) (g : G)
    (x : (groupVN finitaryPerm).toStarSubalgebra) :
    (permAction π g x).1 = permUnitary π g * x.1 * permUnitary π g⁻¹ :=
  rfl

/-- A group of permutations none of which but the identity is finitary acts outerly. -/
theorem isOuterAction_permAction (π : G →* Equiv.Perm ℕ)
    (hπ : ∀ g, g ≠ 1 → π g ∉ finitaryPerm) :
    IsOuterAction (groupVN finitaryPerm) (permAction π) := by
  intro g hg ⟨u, hu, hu', e⟩
  let z : GroupL2 (Equiv.Perm ℕ) →L[ℂ] _ := star u.1 * leftRegular _ (π g)
  have huu : star u.1 * u.1 = 1 := congrArg Subtype.val hu
  have huu' : u.1 * star u.1 = 1 := congrArg Subtype.val hu'
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_comm finitaryPerm
    (fun τ hτ => finitaryPerm_conjClass_infinite τ hτ) (z := z) (fun τ => by
      rw [mul_assoc, leftRegular_mul_rightRegular, ← mul_assoc,
        mul_rightRegular_of_mem_groupVN (star_mem u.2), mul_assoc]) fun τ hτ => by
      have h := congrArg Subtype.val (e ⟨_, leftRegular_mem_groupVN hτ⟩)
      rw [coe_permAction] at h
      change leftRegular _ (π g) * leftRegular _ τ * leftRegular _ (π g⁻¹) =
        u.1 * leftRegular _ τ * star u.1 at h
      rw [map_inv] at h
      have hl : leftRegular _ (π g)⁻¹ * leftRegular _ (π g) = 1 := by
        rw [← leftRegular_mul, inv_mul_cancel, leftRegular_one]
      calc leftRegular _ τ * z
          = star u.1 * (u.1 * leftRegular _ τ * star u.1) * leftRegular _ (π g) := by
            simp only [z, ← mul_assoc, huu, one_mul]
        _ = z * leftRegular _ τ := by
            rw [← h]
            simp only [z, mul_assoc, hl, mul_one]
  have h1 : leftRegular _ (π g) = c • u.1 := by
    calc leftRegular _ (π g) = u.1 * z := by simp only [z, ← mul_assoc, huu', one_mul]
      _ = c • u.1 := by rw [hc, mul_smul_comm, mul_one]
  have hm : leftRegular _ (π g) ∈ groupVN finitaryPerm :=
    h1 ▸ SMulMemClass.smul_mem (s := (groupVN finitaryPerm).toStarSubalgebra) c u.2
  have h0 := apply_delta_one_eq_zero_of_notMem hm (hπ g hg)
  rw [leftRegular_delta, mul_one, delta_apply_self] at h0
  exact one_ne_zero h0

/-- Every finite group has an outer action on the hyperfinite factor `L(S_∞)` of type II₁ with
fixed point algebras for all its subsets. -/
theorem exists_isOuterAction_groupVN_finitaryPerm (G : Type) [Group G] [Finite G] :
    ∃ α : G →* ((groupVN finitaryPerm).toStarSubalgebra ≃⋆ₐ[ℂ]
        (groupVN finitaryPerm).toStarSubalgebra),
      IsOuterAction (groupVN finitaryPerm) α ∧
        ∀ S : Set G, ∃ P, IsFixedPointAlgebra (groupVN finitaryPerm) α S P := by
  obtain ⟨π, hπ⟩ := exists_hom_perm_nat_ne G
  refine ⟨permAction π, isOuterAction_permAction π fun g hg h => ?_, fun S =>
    exists_isFixedPointAlgebra _ (permUnitary π) (fun g => ?_) (fun g x => ?_) S⟩
  · obtain ⟨n, hn⟩ := h
    exact hπ g hg n (hn n le_rfl)
  · show star (leftRegular _ (π g)) = leftRegular _ (π g⁻¹)
    rw [star_leftRegular, map_inv]
  · exact coe_permAction π g x

/-- For every finite group `G` and subgroup `S` there is a group–subgroup subfactor of index
`[G : S]`, which is proper exactly when `S` is a proper subgroup. -/
theorem exists_isGroupSubgroupSubfactor_index (G : Type) [Group G] [Finite G] (S : Subgroup G) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H),
      IsGroupSubgroupSubfactor N M S.index ∧ (N = M ↔ S = ⊤) := by
  obtain ⟨α, hα, hfix⟩ := exists_isOuterAction_groupVN_finitaryPerm G
  obtain ⟨P, hP⟩ := hfix Set.univ
  obtain ⟨Q, hQ⟩ := hfix S
  have hPQ : P ≤ Q := fun x hx => (hQ.2 ⟨x, hP.1 hx⟩).2 fun g _ =>
    (hP.2 ⟨x, hP.1 hx⟩).1 hx g trivial
  have hfac := isIIOneFactor_groupVN_finitaryPerm
  have hgs : IsGroupSubgroupSubfactor P Q S.index :=
    ⟨hPQ, G, inferInstance, inferInstance, S, _, inferInstance, inferInstance, inferInstance,
      _, P, Q, α, rfl, hfac,
      ⟨_, groupSpan_permBelow_mono, finiteDimensional_groupSpan_permBelow,
        image_ofCLM_groupVN_finitaryPerm⟩, hα, hP, hQ, ⟨StarAlgEquiv.refl ℂ _, fun _ => Iff.rfl⟩⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, P, Q, hgs, fun h => ?_, ?_⟩
  · subst h
    exact Subgroup.index_eq_one.1 hgs.eq_one_of_self
  · rintro rfl
    exact le_antisymm hPQ fun x hx => (hP.2 ⟨x, hQ.1 hx⟩).2 fun g _ =>
      (hQ.2 ⟨x, hQ.1 hx⟩).1 hx g (Subgroup.mem_top g)

/-- The symmetric group on three letters and a subgroup of order two give a proper group–subgroup
subfactor of index three. -/
theorem exists_isGroupSubgroupSubfactor_three_ne :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsGroupSubgroupSubfactor N M 3 ∧ N ≠ M := by
  let S := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  have hc := S.card_mul_index
  rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hc
  have h3 : S.index = 3 := by
    have : Nat.factorial 3 = 6 := rfl
    omega
  obtain ⟨H, i₁, i₂, i₃, N, M, h, hNM⟩ := exists_isGroupSubgroupSubfactor_index _ S
  exact ⟨H, i₁, i₂, i₃, N, M, h3 ▸ h, fun e => by
    have := Subgroup.index_eq_one.2 (hNM.1 e)
    omega⟩

end GroupVonNeumann
