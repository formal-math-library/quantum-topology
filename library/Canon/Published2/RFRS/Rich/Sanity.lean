import Canon.Lemmas.Links2.RFRS.GenericCharacter
import Canon.Published2.RFRS.Rich
import Canon.Published2.RFRS.Sanity
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational

/-!
# Tests for rich sets of characters
-/

namespace Published2.RFRS.RichSanity

attribute [local instance] characterTopology

section Irrational

variable {H : Type*} [Group H]

/-- A character is irrational if and only if it vanishes only at the elements at which all real
characters vanish. -/
theorem isIrrational_iff_forall {φ : H →* Multiplicative ℝ} :
    IsIrrational φ ↔ ∀ h, φ h = 1 → ∀ ψ : H →* Multiplicative ℝ, ψ h = 1 := by
  simp only [IsIrrational, Sanity.rationalKernel_eq_iInf_ker, SetLike.le_def, MonoidHom.mem_ker,
    Subgroup.mem_iInf]

/-- The irrational characters of a countable group are dense. -/
theorem dense_isIrrational [Countable H] :
    Dense {φ : H →* Multiplicative ℝ | IsIrrational φ} := by
  refine (dense_character_forall_ne_one (S := {h : H | ∃ ψ : H →* Multiplicative ℝ, ψ h ≠ 1})
    fun _ h => h).mono fun φ hφ => isIrrational_iff_forall.2 fun h h0 ψ => ?_
  by_contra h1
  exact hφ h ⟨ψ, h1⟩ h0

/-- The only character of a finite group is irrational. -/
theorem isIrrational_of_finite [Finite H] (φ : H →* Multiplicative ℝ) : IsIrrational φ := by
  rw [IsIrrational, Sanity.rationalKernel_eq_top isOfFinOrder_of_finite]
  exact le_top

/-- The character of `ℤ²` with the values `1` and `√2` at the basis vectors is irrational. -/
theorem isIrrational_sqrt_two {φ : Multiplicative (ℤ × ℤ) →* Multiplicative ℝ}
    (h1 : φ (.ofAdd (1, 0)) = .ofAdd 1) (h2 : φ (.ofAdd (0, 1)) = .ofAdd √2) :
    IsIrrational φ := by
  intro a ha
  have h : φ a = φ (.ofAdd (1, 0)) ^ a.toAdd.1 * φ (.ofAdd (0, 1)) ^ a.toAdd.2 := by
    rw [← map_zpow φ, ← map_zpow φ, ← map_mul]
    exact congrArg φ (Multiplicative.toAdd.injective (by ext <;> simp))
  have h3 : (a.toAdd.1 : ℝ) + a.toAdd.2 * √2 = 0 := by
    have h4 := congrArg Multiplicative.toAdd (h.symm.trans ha)
    simpa [h1, h2] using h4
  have h5 : a.toAdd.2 = 0 := by
    by_contra h5
    refine irrational_sqrt_two ⟨-a.toAdd.1 / a.toAdd.2, ?_⟩
    push_cast
    rw [div_eq_iff (Int.cast_ne_zero.2 h5)]
    linarith
  rw [h5, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h3
  rw [show a = 1 from Multiplicative.toAdd.injective (Prod.ext h3 h5)]
  exact one_mem _

/-- Non-example: the first coordinate of `ℤ²` is not irrational. -/
theorem not_isIrrational_fst : ¬ IsIrrational (AddMonoidHom.toMultiplicative
    ((Int.castAddHom ℝ).comp (AddMonoidHom.fst ℤ ℤ))) := by
  intro h
  have h1 := isIrrational_iff_forall.1 h (.ofAdd (0, 1)) (by simp) (AddMonoidHom.toMultiplicative
    ((Int.castAddHom ℝ).comp (AddMonoidHom.snd ℤ ℤ)))
  simp at h1

end Irrational

section General

variable {G : Type*} [Group G] {F : ℕ → Subgroup G} {hF : ∀ i, F (i + 1) ≤ F i}

theorem continuous_comp {H K : Type*} [Group H] [Group K] (f : H →* K) :
    Continuous fun φ : K →* Multiplicative ℝ => φ.comp f :=
  continuous_induced_rng.2 <| continuous_pi fun h => continuous_character_apply (f h)

/-- Rich sets are open. -/
theorem isOpen_of_isRich {n : ℕ} {U : Set (F n →* Multiplicative ℝ)} (hU : IsRich hF n U) :
    IsOpen U := by
  cases n with
  | zero => exact hU.1
  | succ n => exact hU.1

/-- The set of all characters is rich. -/
theorem isRich_univ (n : ℕ) : IsRich hF n Set.univ := by
  induction n with
  | zero => exact ⟨isOpen_univ, fun _ _ => trivial⟩
  | succ n ih => exact ⟨isOpen_univ, by simpa using ih⟩

/-- An open set that contains a rich set is rich. -/
theorem isRich_mono {n : ℕ} {U V : Set (F n →* Multiplicative ℝ)} (hV : IsOpen V) (h : U ⊆ V)
    (hU : IsRich hF n U) : IsRich hF n V := by
  induction n with
  | zero => exact ⟨hV, fun φ hφ => h (hU.2 φ hφ)⟩
  | succ n ih =>
    exact ⟨hV, ih (isOpen_interior.preimage (continuous_comp (Subgroup.inclusion (hF n))))
      (fun _ hφ => interior_mono (closure_mono h) hφ) hU.2⟩

theorem interior_closure_inter {X : Type*} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) :
    interior (closure U) ∩ interior (closure V) ⊆ interior (closure (U ∩ V)) := by
  have hW := (isOpen_interior (s := closure U)).inter (isOpen_interior (s := closure V))
  refine interior_maximal (fun x hx => closure_minimal (fun y hy => ?_) isClosed_closure
    (hW.inter_closure ⟨hx, interior_subset hx.1⟩)) hW
  exact hU.inter_closure ⟨hy.2, interior_subset hy.1.2⟩

/-- The intersection of two rich sets is rich. -/
theorem isRich_inter {n : ℕ} {U V : Set (F n →* Multiplicative ℝ)} (hU : IsRich hF n U)
    (hV : IsRich hF n V) : IsRich hF n (U ∩ V) := by
  induction n with
  | zero => exact ⟨hU.1.inter hV.1, fun φ hφ => ⟨hU.2 φ hφ, hV.2 φ hφ⟩⟩
  | succ n ih =>
    exact ⟨hU.1.inter hV.1, isRich_mono (n := n)
      (isOpen_interior.preimage (continuous_comp (Subgroup.inclusion (hF n))))
      (fun φ hφ => interior_closure_inter hU.1 hφ) (ih hU.2 hV.2)⟩

/-- An open set of characters of a term of the chain is rich if it contains the restrictions of the
characters in a rich set of the term before. -/
theorem isRich_succ {n : ℕ} {U : Set (F n →* Multiplicative ℝ)}
    {V : Set (F (n + 1) →* Multiplicative ℝ)} (hV : IsOpen V) (hU : IsRich hF n U)
    (h : ∀ φ ∈ U, φ.comp (Subgroup.inclusion (hF n)) ∈ V) : IsRich hF (n + 1) V :=
  ⟨hV, isRich_mono (n := n)
    (isOpen_interior.preimage (continuous_comp (Subgroup.inclusion (hF n))))
    (fun φ hφ => interior_maximal subset_closure hV (h φ hφ)) hU⟩

/-- The irrational characters of the first term are limits of characters in a rich set, once they
are restricted. -/
theorem comp_mem_closure {n : ℕ} {U : Set (F n →* Multiplicative ℝ)} (hU : IsRich hF n U)
    (h : F n ≤ F 0) {φ : F 0 →* Multiplicative ℝ} (hφ : IsIrrational φ) :
    φ.comp (Subgroup.inclusion h) ∈ closure U := by
  induction n with
  | zero => exact subset_closure (hU.2 φ hφ)
  | succ n ih =>
    have h0 := map_mem_closure (continuous_comp (Subgroup.inclusion (hF n)))
      (ih hU.2 (antitone_nat_of_succ_le hF n.zero_le)) fun _ hψ => hψ
    exact closure_minimal interior_subset isClosed_closure h0

/-- In a countable group the empty set is not rich. -/
theorem not_isRich_empty [Countable G] (n : ℕ) : ¬ IsRich hF n ∅ := fun h => by
  obtain ⟨φ, hφ⟩ := (dense_isIrrational (H := F 0)).nonempty
  simpa using comp_mem_closure h (antitone_nat_of_succ_le hF n.zero_le) hφ

/-- A dense open set of characters of a later term of the chain is rich. -/
theorem isRich_of_dense {n : ℕ} {U : Set (F (n + 1) →* Multiplicative ℝ)} (hU : IsOpen U)
    (hU' : Dense U) : IsRich hF (n + 1) U :=
  ⟨hU, by simpa [hU'.closure_eq] using isRich_univ n⟩

/-- If the group is countable, then a set which is rich for the chain `F 1 ⊇ F 2 ⊇ ⋯` is also rich
for the chain `F 0 ⊇ F 1 ⊇ ⋯`. -/
theorem isRich_of_tail [Countable G] {n : ℕ} {U : Set (F (n + 1) →* Multiplicative ℝ)}
    (hU : IsRich (F := fun i => F (i + 1)) (fun i => hF (i + 1)) n U) : IsRich hF (n + 1) U := by
  induction n with
  | zero => exact isRich_of_dense hU.1 ((dense_isIrrational (H := F 1)).mono hU.2)
  | succ n ih => exact ⟨hU.1, ih hU.2⟩

end General

section Integers

/-- The real multiples of a character. -/
def smul {H : Type*} [Group H] (ψ : H →* Multiplicative ℝ) (t : ℝ) : H →* Multiplicative ℝ :=
  (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft t)).comp ψ

theorem continuous_smul {H : Type*} [Group H] (ψ : H →* Multiplicative ℝ) :
    Continuous (smul ψ) :=
  continuous_induced_rng.2 <| continuous_pi fun _ => continuous_id.mul continuous_const

/-- The subgroups `2 ^ i ℤ` of the integers. -/
abbrev intChain (i : ℕ) : Subgroup (Multiplicative ℤ) := .zpowers (.ofAdd (2 ^ i))

/-- The generator of the subgroup `2 ^ m ℤ`. -/
abbrev gen (m : ℕ) : intChain m := ⟨_, Subgroup.mem_zpowers _⟩

/-- The inclusion of the subgroup `2 ^ m ℤ` into the real numbers. -/
abbrev incl (m : ℕ) : intChain m →* Multiplicative ℝ :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)).comp (Subgroup.subtype _)

theorem smul_incl_gen (m : ℕ) (t : ℝ) : (smul (incl m) t (gen m)).toAdd = t * 2 ^ m := by
  change t * ((2 ^ m : ℤ) : ℝ) = t * 2 ^ m
  norm_cast

/-- The characters of the subgroup `2 ^ m ℤ` are the multiples of its inclusion. -/
theorem smul_incl {m : ℕ} (φ : intChain m →* Multiplicative ℝ) :
    smul (incl m) ((φ (gen m)).toAdd / 2 ^ m) = φ := by
  have h0 : smul (incl m) ((φ (gen m)).toAdd / 2 ^ m) (gen m) = φ (gen m) :=
    (smul_incl_gen m _).trans (div_mul_cancel₀ _ (by positivity))
  refine MonoidHom.ext fun ⟨_, k, hk⟩ => ?_
  rw [show (⟨_, k, hk⟩ : intChain m) = gen m ^ k from Subtype.ext hk.symm, map_zpow, map_zpow, h0]

/-- The irrational characters of the subgroup `2 ^ m ℤ` are those that are not trivial. -/
theorem isIrrational_int_iff {m : ℕ} {φ : intChain m →* Multiplicative ℝ} :
    IsIrrational φ ↔ φ (gen m) ≠ 1 := by
  refine ⟨fun h h0 => ?_, fun h => isIrrational_iff_forall.2 fun ⟨_, k, hk⟩ h0 ψ => ?_⟩
  · have h1 : ((2 ^ m : ℤ) : ℝ) = 0 := isIrrational_iff_forall.1 h _ h0 (incl m)
    exact pow_ne_zero m two_ne_zero (Int.cast_eq_zero.1 h1)
  · rw [show (⟨_, k, hk⟩ : intChain m) = gen m ^ k from Subtype.ext hk.symm, map_zpow] at h0 ⊢
    obtain rfl : k = 0 := by
      by_contra hk0
      exact h ((IsMulTorsionFree.zpow_eq_one_iff_left hk0).1 h0)
    exact zpow_zero _

/-- Example: for the filtration of the integers by the subgroups `2 ^ i ℤ`, the set of the
characters that are not trivial is rich at every level. -/
theorem isRich_int (n : ℕ) :
    IsRich (F := intChain) Sanity.isFiltration_int.succ_le n {φ | φ (gen n) ≠ 1} := by
  have ho : IsOpen {φ : intChain n →* Multiplicative ℝ | φ (gen n) ≠ 1} :=
    isOpen_ne.preimage (continuous_character_apply _)
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  cases n with
  | zero => exact ⟨ho, fun φ => isIrrational_int_iff.1⟩
  | succ n =>
    exact isRich_of_dense ho (dense_isIrrational.mono fun φ => isIrrational_int_iff.1)

/-- The set of the characters of the subgroup `2 ^ n ℤ` which do not send its generator to `1` is
rich at every level but the first, where it lacks an irrational character. -/
theorem isRich_ne_one_iff (n : ℕ) :
    IsRich (F := intChain) Sanity.isFiltration_int.succ_le n {φ | φ (gen n) ≠ .ofAdd 1} ↔
      n ≠ 0 := by
  have ho : IsOpen {φ : intChain n →* Multiplicative ℝ | φ (gen n) ≠ .ofAdd 1} :=
    isOpen_ne.preimage (continuous_character_apply _)
  cases n with
  | zero =>
    have h1 : smul (incl 0) 1 (gen 0) = .ofAdd 1 :=
      Multiplicative.toAdd.injective ((smul_incl_gen 0 1).trans (by simp))
    refine iff_of_false (fun h => h.2 (smul (incl 0) 1) (isIrrational_int_iff.2 fun h0 => ?_) h1)
      (not_not.2 rfl)
    exact one_ne_zero (α := ℝ) (h1.symm.trans h0)
  | succ n =>
    refine iff_of_true (isRich_of_dense ho fun φ => ?_) n.succ_ne_zero
    rw [← smul_incl φ]
    refine map_mem_closure (continuous_smul (incl _)) (dense_compl_singleton (1 / 2 ^ (n + 1)) _)
      fun t ht h => ht ?_
    have h1 := congrArg Multiplicative.toAdd h
    rw [smul_incl_gen] at h1
    exact eq_div_of_mul_eq (by positivity) h1

/-- Non-example: the open set of the positive characters of the subgroup `2 ^ n ℤ` is not rich. -/
theorem not_isRich_pos (n : ℕ) :
    ¬ IsRich (F := intChain) Sanity.isFiltration_int.succ_le n
      {φ | 0 < (φ (gen n)).toAdd} := by
  intro h
  have h1 := closure_minimal (fun φ hφ => le_of_lt hφ)
    (isClosed_le continuous_const (continuous_toAdd.comp (continuous_character_apply (gen n))))
    (comp_mem_closure h (antitone_nat_of_succ_le Sanity.isFiltration_int.succ_le n.zero_le)
      (φ := smul (incl 0) (-1)) (isIrrational_int_iff.2 fun h0 => by
        have h1 := (smul_incl_gen 0 (-1)).symm.trans (congrArg Multiplicative.toAdd h0)
        norm_num at h1))
  have h2 : (-1 : ℝ) * ((2 ^ n : ℤ) : ℝ) < 0 := by
    rw [neg_one_mul, neg_lt_zero]
    positivity
  exact h2.not_ge h1

/-- The rational characters of the subgroup `2 ^ n ℤ` are dense. -/
theorem dense_rational (n : ℕ) :
    Dense {φ : intChain n →* Multiplicative ℝ | ∃ q : ℚ, (φ (gen n)).toAdd = q} := by
  intro φ
  rw [← smul_incl φ]
  refine map_mem_closure (continuous_smul (incl n)) (Rat.denseRange_cast _) ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨q * 2 ^ n, (smul_incl_gen n q).trans (by push_cast; rfl)⟩

/-- Non-example: the rational characters of the subgroup `2 ^ n ℤ`, which are dense, do not form a
rich set, since they do not form an open set. -/
theorem not_isRich_rational (n : ℕ) :
    ¬ IsRich (F := intChain) Sanity.isFiltration_int.succ_le n
      {φ | ∃ q : ℚ, (φ (gen n)).toAdd = q} := by
  intro h
  obtain ⟨x, ⟨q, hq⟩, hx⟩ := dense_irrational.inter_open_nonempty _
    ((isOpen_of_isRich h).preimage (continuous_smul (incl n)))
    ⟨0, 0, (smul_incl_gen n 0).trans (by simp)⟩
  rw [smul_incl_gen] at hq
  exact hx ⟨q / 2 ^ n, by push_cast; rw [← hq, mul_div_cancel_right₀ _ (by positivity)]⟩

end Integers

section Dihedral

open DihedralGroup

/-- The character that sends the rotation by `i` to `i`. -/
noncomputable def rotation : Subgroup.zpowers (r 1 : DihedralGroup 0) →* Multiplicative ℝ :=
  .mk' (fun x => .ofAdd (match x.1 with
    | r i => Int.cast i
    | sr _ => 0)) fun ⟨_, i, hi⟩ ⟨_, j, hj⟩ => by
    obtain rfl := hi
    obtain rfl := hj
    simp only [r_one_zpow, r_mul_r, Subgroup.coe_mul]
    exact congrArg Multiplicative.ofAdd (Int.cast_add _ _)

/-- The real characters of the infinite dihedral group are trivial. -/
theorem dihedral_character_eq_one {H : Subgroup (DihedralGroup 0)} (hH : H = ⊤)
    (φ : H →* Multiplicative ℝ) : φ = 1 := by
  have h (i : ZMod 0) : φ ⟨sr i, hH ▸ trivial⟩ = 1 := by
    have h1 : φ ⟨sr i, hH ▸ trivial⟩ ^ 2 = 1 := by
      rw [← map_pow, ← map_one φ]
      exact congrArg φ (Subtype.ext ((pow_two _).trans (sr_mul_self i)))
    exact (pow_eq_one_iff_left two_ne_zero).1 h1
  ext ⟨g, hg⟩
  rcases g with i | i
  · have h1 := congrArg φ (Subtype.ext (sr_mul_sr (0 : ZMod 0) i) :
      (⟨sr 0, hH ▸ trivial⟩ * ⟨sr i, hH ▸ trivial⟩ : H) = ⟨r (i - 0), hH ▸ trivial⟩)
    rw [map_mul, h, h, mul_one] at h1
    simpa using h1.symm
  · exact h i

/-- Non-example: in the infinite dihedral group, whose real characters are trivial, the open set of
the positive characters of the subgroup of rotations is not rich. The trivial character lies in its
closure, but not in the interior. -/
theorem not_isRich_dihedral {F : ℕ → Subgroup (DihedralGroup 0)} (hF : ∀ i, F (i + 1) ≤ F i)
    (h0 : F 0 = ⊤) (h1 : F 1 = .zpowers (r 1)) :
    ¬ IsRich hF 1 {φ | 0 < (φ ⟨r 1, h1.ge (Subgroup.mem_zpowers _)⟩).toAdd} := by
  intro h
  let ψ : F 1 →* Multiplicative ℝ := rotation.comp (MulEquiv.subgroupCongr h1).toMonoidHom
  have hψ (t : ℝ) : (smul ψ t ⟨r 1, h1.ge (Subgroup.mem_zpowers _)⟩).toAdd = t :=
    (congrArg (t * ·) Int.cast_one).trans (mul_one t)
  have h2 := h.2.2 1 (isIrrational_iff_forall.2 fun x _ φ => by
    rw [dihedral_character_eq_one h0 φ, MonoidHom.one_apply])
  have h3 := (isOpen_interior.preimage (continuous_smul ψ)).mem_nhds (x := (0 : ℝ)) (by
    rwa [Set.mem_preimage, show smul ψ 0 = 1 from MonoidHom.ext fun x => zero_mul (ψ x).toAdd])
  obtain ⟨t, ht, ht0⟩ := ((Filter.Eventually.and_frequently h3
    (frequently_lt_nhds (0 : ℝ)))).exists
  have h4 : 0 ≤ (smul ψ t ⟨r 1, h1.ge (Subgroup.mem_zpowers _)⟩).toAdd :=
    closure_minimal (fun φ hφ => le_of_lt hφ) (isClosed_le continuous_const
      (continuous_toAdd.comp (continuous_character_apply _))) (interior_subset ht)
  rw [hψ] at h4
  exact ht0.not_ge h4

end Dihedral

end Published2.RFRS.RichSanity
