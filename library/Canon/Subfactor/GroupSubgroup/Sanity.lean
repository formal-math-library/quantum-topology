import Canon.Lemmas.Subfactor.OuterFixedPoints
import Canon.Subfactor.GroupSubgroup
import Canon.Subfactor.Witnesses.EvenPermutations
import Canon.Subfactor.Witnesses.FiniteGroupFixedPoints
import Canon.Subfactor.Witnesses.GroupSubgroupExamples
import Canon.VonNeumann.Hyperfinite.Sanity

/-!
# Tests of group–subgroup subfactors
-/

namespace Subfactor.GroupSubgroupSanity

open GroupVonNeumann

/-- For every finite group there is an outer action on a factor of type II₁ whose fixed point
algebra has the order of the group as index. -/
theorem exists_outer_fixedPoints (Q : Type) [Group Q] [Fintype Q] :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K)
      (α : Q →* (M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra)),
      IsOuterAction M α ∧ IsFixedPointAlgebra M α Set.univ N ∧ N.IsIIOneFactor ∧
        VonNeumannAlgebra.jonesIndex N M = Fintype.card Q := by
  obtain ⟨K, i₁, i₂, i₃, N, M, W, hN, -, h1, hmul, hstar, hmem, hout, hfix, hidx⟩ :=
    exists_isIIOneFactor_fixedPoints Q
  have hinv : ∀ q, W q * W q⁻¹ = 1 := fun q => by rw [← hmul, mul_inv_cancel, h1]
  have hinv' : ∀ q, W q⁻¹ * W q = 1 := fun q => by rw [← hmul, inv_mul_cancel, h1]
  let c : Q → (M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra) := fun q =>
    { toFun := fun x => ⟨W q * x * W q⁻¹, hmem q _ x.2⟩
      invFun := fun x => ⟨W q⁻¹ * x * W q, by simpa using hmem q⁻¹ _ x.2⟩
      left_inv := fun x => Subtype.ext (by
        show W q⁻¹ * (W q * x * W q⁻¹) * W q = x
        simp only [← mul_assoc, hinv', one_mul]
        simp only [mul_assoc, hinv', mul_one])
      right_inv := fun x => Subtype.ext (by
        show W q * (W q⁻¹ * x * W q) * W q⁻¹ = x
        simp only [← mul_assoc, hinv, one_mul]
        simp only [mul_assoc, hinv, mul_one])
      map_mul' := fun x y => Subtype.ext (by
        show W q * (x * y) * W q⁻¹ = W q * x * W q⁻¹ * (W q * y * W q⁻¹)
        simp only [mul_assoc]
        rw [← mul_assoc (W q⁻¹) (W q), hinv', one_mul])
      map_add' := fun x y => Subtype.ext (by
        show W q * (x + y) * W q⁻¹ = W q * x * W q⁻¹ + W q * y * W q⁻¹
        rw [mul_add, add_mul])
      map_star' := fun x => Subtype.ext (by
        show W q * star (x : K →L[ℂ] K) * W q⁻¹ = star (W q * x * W q⁻¹)
        rw [star_mul, star_mul, hstar, hstar, inv_inv, mul_assoc])
      map_smul' := fun a x => Subtype.ext (by
        show W q * (a • (x : K →L[ℂ] K)) * W q⁻¹ = a • (W q * x * W q⁻¹)
        rw [mul_smul_comm, smul_mul_assoc]) }
  let α : Q →* (M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra) :=
    { toFun := c
      map_one' := StarAlgEquiv.ext fun x => Subtype.ext (by
        show W 1 * x * W 1⁻¹ = x
        rw [inv_one, h1, one_mul, mul_one])
      map_mul' := fun p q => StarAlgEquiv.ext fun x => Subtype.ext (by
        show W (p * q) * x * W (p * q)⁻¹ = W p * (W q * x * W q⁻¹) * W p⁻¹
        rw [mul_inv_rev, hmul, hmul]
        simp only [mul_assoc]) }
  refine ⟨K, i₁, i₂, i₃, N, M, α, fun g hg ⟨u, hu, hu', h⟩ => ?_,
    ⟨fun x hx => ((hfix x).1 hx).1, fun x => ⟨fun hx g _ => ?_, fun hx => ?_⟩⟩, hN, hidx⟩
  · exact hout g hg ⟨u, u.2, congrArg Subtype.val hu, congrArg Subtype.val hu',
      fun x hx => congrArg Subtype.val (h ⟨x, hx⟩)⟩
  · refine Subtype.ext ?_
    show W g * x * W g⁻¹ = x
    rw [((hfix _).1 hx).2 g, mul_assoc, hinv, mul_one]
  · refine (hfix _).2 ⟨x.2, fun g => ?_⟩
    have e : W g * x * W g⁻¹ = x := congrArg Subtype.val (hx g trivial)
    calc W g * x = W g * x * (W g⁻¹ * W g) := by rw [hinv', mul_one]
      _ = W g * x * W g⁻¹ * W g := by simp only [mul_assoc]
      _ = x * W g := by rw [e]

/-- A nontrivial group acting trivially does not act by an outer action. -/
theorem not_isOuterAction_trivial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : VonNeumannAlgebra H) {G : Type*} [Group G] {g : G} (hg : g ≠ 1) :
    ¬ IsOuterAction R (1 : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)) := fun h =>
  h g hg ⟨1, by simp, by simp, fun x => by simp⟩

/-- The fixed point algebra is determined by the action, and grows as the set shrinks. -/
theorem fixedPoints_anti {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R P Q : VonNeumannAlgebra H} {G : Type*} [Group G]
    {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)} {S T : Set G} (hST : S ⊆ T)
    (hP : IsFixedPointAlgebra R α T P) (hQ : IsFixedPointAlgebra R α S Q) : P ≤ Q :=
  fun x hx => (hQ.2 ⟨x, hP.1 hx⟩).2 fun g hg => (hP.2 ⟨x, hP.1 hx⟩).1 hx g (hST hg)

/-- The algebra fixed by the empty set is the whole algebra. -/
theorem fixedPoints_empty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : VonNeumannAlgebra H) {G : Type*} [Group G]
    (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)) :
    IsFixedPointAlgebra R α ∅ R :=
  ⟨le_rfl, fun x => ⟨fun _ g hg => (Set.notMem_empty g hg).elim, fun _ => x.2⟩⟩

/-- The hyperfinite factor in itself is the group–subgroup subfactor of the trivial group. -/
theorem isGroupSubgroupSubfactor_one :
    IsGroupSubgroupSubfactor (groupVN finitaryPerm) (groupVN finitaryPerm) 1 := by
  refine ⟨le_rfl, Unit, inferInstance, inferInstance, ⊤, _, inferInstance, inferInstance,
    inferInstance, groupVN finitaryPerm, groupVN finitaryPerm, groupVN finitaryPerm, 1,
    Subgroup.index_top, isIIOneFactor_groupVN_finitaryPerm,
    VonNeumannAlgebra.isHyperfinite_groupVN_finitaryPerm,
    fun g hg => absurd (Subsingleton.elim g 1) hg, ⟨le_rfl, fun x => ?_⟩, ⟨le_rfl, fun x => ?_⟩,
    ⟨StarAlgEquiv.refl ℂ _, fun x => Iff.rfl⟩⟩
  · exact ⟨fun _ g _ => rfl, fun _ => x.2⟩
  · exact ⟨fun _ g _ => rfl, fun _ => x.2⟩

/-- No group–subgroup subfactor has a subgroup of index zero. -/
theorem not_isGroupSubgroupSubfactor_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H) :
    ¬ IsGroupSubgroupSubfactor N M 0 := by
  rintro ⟨-, G, hG, hfin, S, K, i₁, i₂, i₃, R, P, Q, α, hS, -⟩
  exact Subgroup.index_ne_zero_of_finite hS

/-- The operators on a space of dimension two are not the algebra that nothing moves in the
scalars. -/
theorem not_isFixedPointAlgebra_allOperators :
    ¬ IsFixedPointAlgebra (VonNeumannAlgebra.scalarOperators (H := EuclideanSpace ℂ (Fin 2)))
      (1 : Unit →* _) ∅
      (VonNeumannAlgebra.allOperators (EuclideanSpace ℂ (Fin 2))) := by
  intro h
  let x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_scalarOperators.1
    (h.1 (VonNeumannAlgebra.mem_allOperators x))
  have h0 := congrArg (fun T => T (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0) hc
  have h1 := congrArg (fun T => T (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1) hc
  simp [x, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left] at h0 h1
  exact one_ne_zero (h0.trans h1.symm)

/-- The larger algebra of a group–subgroup subfactor is the second one. -/
theorem le_of_isGroupSubgroupSubfactor :
    ∀ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (n : ℕ), IsGroupSubgroupSubfactor N M n → N ≤ M :=
  fun _ _ _ _ _ _ _ h => h.1

/-! ### The sign automorphism of the hyperfinite factor -/

/-- Conjugation by a symmetry `w` that keeps `R`. -/
noncomputable def symmetryAut {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : VonNeumannAlgebra H) (w : H →L[ℂ] H) (hw : w * w = 1) (hw' : star w = w)
    (hmem : ∀ x ∈ R, w * x * w ∈ R) :
    R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra :=
  let c (x : R.toStarSubalgebra) : R.toStarSubalgebra := ⟨w * x * w, hmem x x.2⟩
  have hc : ∀ x, c (c x) = x := fun x => Subtype.ext (by
    show w * (w * x * w) * w = x
    simp only [← mul_assoc, hw, one_mul]
    rw [mul_assoc, hw, mul_one])
  { toFun := c
    invFun := c
    left_inv := hc
    right_inv := hc
    map_mul' := fun x y => Subtype.ext (by
      show w * (x * y) * w = w * x * w * (w * y * w)
      simp only [mul_assoc]
      rw [← mul_assoc w w, hw, one_mul])
    map_add' := fun x y => Subtype.ext (by
      show w * (x + y) * w = w * x * w + w * y * w
      rw [mul_add, add_mul])
    map_star' := fun x => Subtype.ext (by
      show w * star (x : H →L[ℂ] H) * w = star (w * x * w)
      rw [star_mul, star_mul, hw', mul_assoc])
    map_smul' := fun a x => Subtype.ext (by
      show w * (a • (x : H →L[ℂ] H)) * w = a • (w * x * w)
      rw [mul_smul_comm, smul_mul_assoc]) }

/-- The action of the group of two elements by conjugation by a symmetry. -/
noncomputable def symmetryAction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : VonNeumannAlgebra H) (w : H →L[ℂ] H) (hw : w * w = 1) (hw' : star w = w)
    (hmem : ∀ x ∈ R, w * x * w ∈ R) :
    ℤˣ →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra) where
  toFun ε := if ε = 1 then 1 else symmetryAut R w hw hw' hmem
  map_one' := if_pos rfl
  map_mul' ε δ := by
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
    all_goals simp only [one_mul, mul_one, neg_mul_neg, if_neg hne, if_pos]
    refine StarAlgEquiv.ext fun x => Subtype.ext ?_
    show (x : H →L[ℂ] H) = w * (w * x * w) * w
    simp only [← mul_assoc, hw, one_mul]
    rw [mul_assoc, hw, mul_one]

theorem symmetryAction_neg_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : VonNeumannAlgebra H) (w : H →L[ℂ] H) (hw : w * w = 1)
    (hw' : star w = w) (hmem : ∀ x ∈ R, w * x * w ∈ R) (x : R.toStarSubalgebra) :
    (symmetryAction R w hw hw' hmem (-1) x).1 = w * x.1 * w := by
  show ((if (-1 : ℤˣ) = 1 then (1 : R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)
    else symmetryAut R w hw hw' hmem) x).1 = _
  rw [if_neg (by decide)]
  rfl

/-- The elements fixed by the action are those that commute with the symmetry. -/
theorem isFixedPointAlgebra_symmetryAction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R P : VonNeumannAlgebra H) (w : H →L[ℂ] H)
    (hw : w * w = 1) (hw' : star w = w) (hmem : ∀ x ∈ R, w * x * w ∈ R)
    (hP : ∀ x, x ∈ P ↔ x ∈ R ∧ w * x = x * w) :
    IsFixedPointAlgebra R (symmetryAction R w hw hw' hmem) Set.univ P ∧
      IsFixedPointAlgebra R (symmetryAction R w hw hw' hmem) ((⊥ : Subgroup ℤˣ) : Set ℤˣ) R := by
  refine ⟨⟨fun x hx => ((hP x).1 hx).1, fun x => ⟨fun hx g _ => ?_, fun hx => ?_⟩⟩,
    le_rfl, fun x => ⟨fun _ g hg => by rw [Subgroup.mem_bot.1 hg, map_one]; rfl, fun _ => x.2⟩⟩
  · rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one]; rfl
    · refine Subtype.ext ?_
      rw [symmetryAction_neg_one, ((hP x).1 hx).2, mul_assoc, hw, mul_one]
  · refine (hP x).2 ⟨x.2, ?_⟩
    have e := congrArg Subtype.val (hx (-1) trivial)
    rw [symmetryAction_neg_one] at e
    calc w * x.1 = w * x.1 * w * w := by rw [mul_assoc _ w, hw, mul_one]
      _ = x.1 * w := by rw [e]

/-- A symmetry gives an outer action when no unitary of `R` implements it. -/
theorem isOuterAction_symmetryAction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : VonNeumannAlgebra H) (w : H →L[ℂ] H)
    (hw : w * w = 1) (hw' : star w = w) (hmem : ∀ x ∈ R, w * x * w ∈ R)
    (h : ∀ u ∈ R, star u * u = 1 → u * star u = 1 →
      ¬ ∀ x ∈ R, w * x * w = u * x * star u) :
    IsOuterAction R (symmetryAction R w hw hw' hmem) := by
  intro g hg
  obtain rfl := (Int.units_eq_one_or g).resolve_left hg
  rintro ⟨u, hu, hu', e⟩
  refine h u.1 u.2 (congrArg Subtype.val hu) (congrArg Subtype.val hu') fun x hx => ?_
  rw [← symmetryAction_neg_one R w hw hw' hmem ⟨x, hx⟩, e ⟨x, hx⟩]
  rfl

/-- The sign automorphism of the hyperfinite factor of the finitary permutations, as an action
of the group of two elements. -/
noncomputable def signAction : ℤˣ →* ((groupVN (⊤ : Subgroup ↥finitaryPerm)).toStarSubalgebra
    ≃⋆ₐ[ℂ] (groupVN (⊤ : Subgroup ↥finitaryPerm)).toStarSubalgebra) :=
  symmetryAction _ (signOp evenFinitaryPerm) (signOp_mul_signOp _) (star_signOp _) fun _ hx =>
    signOp_mul_mul_signOp_mem evenFinitaryPerm
      (fun _ _ ha hb => mul_mem_evenFinitaryPerm_of_notMem ha hb) hx

/-- The sign automorphism of the hyperfinite factor is outer: a unitary implementing it would
commute with the even permutations and so be a scalar, but odd permutations change their sign. -/
theorem isOuterAction_signAction :
    IsOuterAction (groupVN (⊤ : Subgroup ↥finitaryPerm)) signAction := by
  refine isOuterAction_symmetryAction _ _ _ _ _ fun u hu hs hs' e => ?_
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_comm evenFinitaryPerm infinite_conj_evenFinitaryPerm
    (z := u) (mul_rightRegular_of_mem_groupVN hu) fun k hk => by
      have h1 := e _ (leftRegular_mem_groupVN (Subgroup.mem_top k))
      rw [signOp_mul_leftRegular_of_mem evenFinitaryPerm hk, mul_assoc, signOp_mul_signOp,
        mul_one] at h1
      calc leftRegular _ k * u = u * leftRegular _ k * star u * u := by rw [← h1]
        _ = u * leftRegular _ k := by rw [mul_assoc _ (star u), hs, mul_one]
  have hodd := swap_notMem_evenFinitaryPerm (a := 0) (b := 1) (by decide)
  have h1 := e _ (leftRegular_mem_groupVN
    (Subgroup.mem_top (⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1⟩ : ↥finitaryPerm)))
  rw [signOp_mul_leftRegular_of_notMem evenFinitaryPerm
      (fun _ _ ha hb => mul_mem_evenFinitaryPerm_of_notMem ha hb) hodd, neg_mul, mul_assoc,
    signOp_mul_signOp, mul_one] at h1
  have h3 : -(leftRegular (↥finitaryPerm) ⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1⟩) =
      leftRegular (↥finitaryPerm) ⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1⟩ := by
    refine h1.trans ?_
    rw [show ∀ x, u * x = x * u from fun x => by
      rw [hc, smul_mul_assoc, one_mul, mul_smul_comm, mul_one], mul_assoc, hs', mul_one]
  have h4 := congrArg (fun T : GroupL2 ↥finitaryPerm →L[ℂ] GroupL2 ↥finitaryPerm => T (delta 1)
    (⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1⟩)) h3
  simp [leftRegular_delta, delta_apply_self] at h4
  norm_num at h4

/-- One outer element does not make an action outer: in the product of two groups of two elements
the first factor acts by the sign automorphism, an outer action, and the second trivially, so that
the element `(1, -1)` is inner. -/
theorem exists_mixed_action_not_isOuterAction :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : VonNeumannAlgebra H)
      (α : ℤˣ × ℤˣ →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)),
      IsOuterAction R (α.comp (MonoidHom.inl ℤˣ ℤˣ)) ∧ ¬ IsOuterAction R α := by
  refine ⟨_, inferInstance, inferInstance, inferInstance, groupVN ⊤,
    signAction.comp (MonoidHom.fst ℤˣ ℤˣ), isOuterAction_signAction, fun h => ?_⟩
  refine h (1, -1) (by decide) ⟨1, by simp, by simp, fun x => ?_⟩
  simp

/-- An inner action that moves elements is not outer: conjugation by the translation of a
transposition of the hyperfinite factor. -/
theorem exists_inner_action_not_isOuterAction :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : VonNeumannAlgebra H) (α : ℤˣ →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)),
      (∃ x, α (-1) x ≠ x) ∧ ¬ IsOuterAction R α := by
  let σ : ↥finitaryPerm := ⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1⟩
  let τ : ↥finitaryPerm := ⟨Equiv.swap 1 2, swap_mem_finitaryPerm 1 2⟩
  have hσ : σ⁻¹ = σ := Subtype.ext (Equiv.swap_inv 0 1)
  have hm : ∀ g : ↥finitaryPerm, leftRegular _ g ∈ groupVN (⊤ : Subgroup ↥finitaryPerm) :=
    fun g => leftRegular_mem_groupVN (Subgroup.mem_top g)
  have hw : leftRegular (↥finitaryPerm) σ * leftRegular _ σ = 1 := by
    rw [← leftRegular_mul, show σ * σ = 1 from by nth_rw 1 [← hσ]; exact inv_mul_cancel σ,
      leftRegular_one]
  have hw' : star (leftRegular (↥finitaryPerm) σ) = leftRegular _ σ := by
    rw [star_leftRegular, hσ]
  refine ⟨_, inferInstance, inferInstance, inferInstance, groupVN ⊤,
    symmetryAction _ _ hw hw' fun x hx => mul_mem (mul_mem (hm σ) hx) (hm σ),
    ⟨⟨_, hm τ⟩, fun h => ?_⟩, fun ho => ho (-1) (by decide)
      ⟨⟨_, hm σ⟩, Subtype.ext ?_, Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩
  · have h1 := congrArg Subtype.val h
    rw [symmetryAction_neg_one, ← leftRegular_mul, ← leftRegular_mul] at h1
    have h2 := congrArg (fun T : GroupL2 ↥finitaryPerm →L[ℂ] GroupL2 ↥finitaryPerm =>
      T (delta 1) τ) h1
    have hne : τ ≠ σ * τ * σ := fun h3 => by
      have := congrArg (fun g : ↥finitaryPerm => (g : Equiv.Perm ℕ) 0) h3
      simp [σ, τ, Equiv.swap_apply_of_ne_of_ne] at this
    simp [leftRegular_delta, delta_apply_self, delta_apply_ne hne] at h2
  · show star (leftRegular (↥finitaryPerm) σ) * leftRegular _ σ = 1
    rw [hw', hw]
  · show leftRegular (↥finitaryPerm) σ * star (leftRegular _ σ) = 1
    rw [hw', hw]
  · rw [symmetryAction_neg_one]
    show _ = leftRegular (↥finitaryPerm) σ * x.1 * star (leftRegular _ σ)
    rw [hw']

/-- An outer action may be implemented by unitaries outside the algebra: the sign automorphism
is conjugation by the sign operator. -/
theorem exists_isOuterAction_spatial :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : VonNeumannAlgebra H) (α : ℤˣ →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra))
      (w : H →L[ℂ] H), star w * w = 1 ∧ w * star w = 1 ∧
        (∀ x, (α (-1) x : H →L[ℂ] H) = w * x * star w) ∧ IsOuterAction R α := by
  refine ⟨_, inferInstance, inferInstance, inferInstance, groupVN (⊤ : Subgroup ↥finitaryPerm),
    signAction, signOp evenFinitaryPerm, ?_, ?_, fun x => ?_, isOuterAction_signAction⟩
  · rw [star_signOp, signOp_mul_signOp]
  · rw [star_signOp, signOp_mul_signOp]
  · rw [star_signOp]
    exact symmetryAction_neg_one _ _ _ _ _ x

/-- An odd permutation is not fixed by the sign automorphism. -/
theorem not_mem_fixedVN_swap :
    leftRegular (↥finitaryPerm) ⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1⟩ ∉
      fixedVN evenFinitaryPerm := by
  intro h
  have h1 := (mem_fixedVN_iff.1 h).2
  rw [signOp_mul_leftRegular_of_notMem evenFinitaryPerm
      (fun _ _ ha hb => mul_mem_evenFinitaryPerm_of_notMem ha hb)
      (swap_notMem_evenFinitaryPerm (by decide))] at h1
  have h2 := congrArg (fun T : GroupL2 ↥finitaryPerm →L[ℂ] GroupL2 ↥finitaryPerm =>
    (T * signOp evenFinitaryPerm) (delta 1) ⟨Equiv.swap 0 1, swap_mem_finitaryPerm 0 1⟩) h1
  rw [neg_mul, mul_assoc, signOp_mul_signOp, mul_one] at h2
  simp [leftRegular_delta, delta_apply_self] at h2
  norm_num at h2

/-- The fixed points of the sign automorphism of the hyperfinite factor form a group–subgroup
subfactor of index two: the group of two elements and its trivial subgroup. -/
theorem isGroupSubgroupSubfactor_two :
    IsGroupSubgroupSubfactor (fixedVN evenFinitaryPerm) (groupVN (⊤ : Subgroup ↥finitaryPerm))
      2 := by
  have hfix := isFixedPointAlgebra_symmetryAction (groupVN (⊤ : Subgroup ↥finitaryPerm))
    (fixedVN evenFinitaryPerm) (signOp evenFinitaryPerm) (signOp_mul_signOp _) (star_signOp _)
    (fun _ hx => signOp_mul_mul_signOp_mem evenFinitaryPerm
      (fun _ _ ha hb => mul_mem_evenFinitaryPerm_of_notMem ha hb) hx) fun _ => mem_fixedVN_iff
  refine ⟨fixedVN_le _, ℤˣ, inferInstance, inferInstance, ⊥, _, inferInstance, inferInstance,
    inferInstance, _, fixedVN evenFinitaryPerm, _, signAction, ?_,
    isIIOneFactor_groupVN_top_finitaryPerm,
    ⟨_, groupSpan_subgroupOf_permBelow_mono, finiteDimensional_groupSpan_subgroupOf_permBelow,
      image_ofCLM_groupVN_top_finitaryPerm⟩,
    isOuterAction_signAction, hfix.1, hfix.2, ⟨StarAlgEquiv.refl ℂ _, fun x => Iff.rfl⟩⟩
  rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
  rfl

/-- The same subfactor is not one of index one: `[G : S] = 1` leaves the factor in itself. -/
theorem not_isGroupSubgroupSubfactor_one :
    ¬ IsGroupSubgroupSubfactor (fixedVN evenFinitaryPerm) (groupVN (⊤ : Subgroup ↥finitaryPerm))
      1 := by
  rintro ⟨-, G, hG, hfin, S, K, i₁, i₂, i₃, R, P, Q, α, hS, -, -, -, hP, hQ, θ, hθ⟩
  obtain rfl := Subgroup.index_eq_one.1 hS
  have hle : ∀ x ∈ groupVN (⊤ : Subgroup ↥finitaryPerm), x ∈ fixedVN evenFinitaryPerm :=
    fun x hx => (hθ ⟨x, hx⟩).1
      ((hP.2 ⟨θ ⟨x, hx⟩, hQ.1 (θ ⟨x, hx⟩).2⟩).2 fun g _ =>
        (hQ.2 ⟨θ ⟨x, hx⟩, hQ.1 (θ ⟨x, hx⟩).2⟩).1 (θ ⟨x, hx⟩).2 g trivial)
  exact not_mem_fixedVN_swap (hle _ (leftRegular_mem_groupVN (Subgroup.mem_top _)))

/-- Some group–subgroup subfactor of index two is a proper inclusion. -/
theorem exists_isGroupSubgroupSubfactor_two_ne :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsGroupSubgroupSubfactor N M 2 ∧ N ≠ M :=
  ⟨_, inferInstance, inferInstance, inferInstance, _, _, isGroupSubgroupSubfactor_two,
    fun h => not_mem_fixedVN_swap (h ▸ leftRegular_mem_groupVN (Subgroup.mem_top _))⟩

/-! ### Proper subgroups, and the index -/

/-- Every finite group `G` with a subgroup `S` gives a group–subgroup subfactor whose number is
the index of `S`, not the order of `G`, and the inclusion is proper exactly when `S` is proper. -/
theorem exists_isGroupSubgroupSubfactor_index :
    ∀ (G : Type) [Group G] [Finite G] (S : Subgroup G),
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (N M : VonNeumannAlgebra H),
        IsGroupSubgroupSubfactor N M S.index ∧ (N = M ↔ S = ⊤) :=
  GroupVonNeumann.exists_isGroupSubgroupSubfactor_index

/-- The symmetric group on three letters and a subgroup of two elements, which is neither trivial
nor normal, give a proper group–subgroup subfactor of index three. -/
theorem exists_isGroupSubgroupSubfactor_three_ne :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsGroupSubgroupSubfactor N M 3 ∧ N ≠ M :=
  GroupVonNeumann.exists_isGroupSubgroupSubfactor_three_ne

/-- An algebra in itself has index one and no other: neither the order of a group nor a multiple
of the index will do. -/
theorem eq_one_of_isGroupSubgroupSubfactor_self :
    ∀ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N : VonNeumannAlgebra H) (n : ℕ), IsGroupSubgroupSubfactor N N n → n = 1 :=
  fun _ _ _ _ _ _ h => h.eq_one_of_self

/-- A group–subgroup subfactor of index one is no proper inclusion. -/
theorem eq_of_isGroupSubgroupSubfactor_one :
    ∀ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsGroupSubgroupSubfactor N M 1 → N = M := by
  rintro H _ _ _ N M ⟨hle, G, hG, hfin, S, K, i₁, i₂, i₃, R, P, Q, α, hS, -, -, -, hP, hQ, θ, hθ⟩
  obtain rfl := Subgroup.index_eq_one.1 hS
  exact le_antisymm hle fun x hx => (hθ ⟨x, hx⟩).1
    ((hP.2 ⟨θ ⟨x, hx⟩, hQ.1 (θ ⟨x, hx⟩).2⟩).2 fun g _ =>
      (hQ.2 ⟨θ ⟨x, hx⟩, hQ.1 (θ ⟨x, hx⟩).2⟩).1 (θ ⟨x, hx⟩).2 g trivial)

end Subfactor.GroupSubgroupSanity
