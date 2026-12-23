/-
Tests for residually finite rationally solvable groups.
-/
import Canon.Lemmas.GroupTheory.RFRS.RightAngledArtin
import Canon.Lemmas.Links2.RFRS.RationalKernel
import Canon.Published2.RFRS
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Solvable

/-!
# Tests for residually finite rationally solvable groups

* The kernel of `G → H₁(G; ℤ) / torsion`: its elements, its description by homomorphisms to `ℝ`,
  torsion groups and torsion-free abelian groups.
* The condition on a filtration in its printed form, by a factorisation.
* The integers, free groups and right-angled Artin groups are RFRS; subgroups and products of RFRS
  groups are RFRS.
* RFRS groups are torsion free and residually finite; finite groups other than the trivial one
  and groups with a non-trivial central commutator, such as the nilpotent groups that are not
  abelian, are not RFRS.
-/

namespace Published2.RFRS.Sanity

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Value. An element lies in the kernel of `G → H₁(G; ℤ) / torsion` exactly when a positive
power of it lies in the commutator subgroup. -/
theorem mem_rationalKernel_iff (g : G) :
    g ∈ rationalKernel G ↔ ∃ n : ℕ, 0 < n ∧ g ^ n ∈ commutator G := by
  rw [rationalKernel, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [← map_pow, ← MonoidHom.mem_ker, Abelianization.ker_of]

/-- Value. The kernel of `G → H₁(G; ℤ) / torsion` consists of the elements on which all
homomorphisms from `G` to the real numbers vanish. -/
theorem rationalKernel_eq_iInf_ker :
    rationalKernel G = ⨅ f : G →* Multiplicative ℝ, f.ker := by
  ext g
  simp only [Links.RFRS.mem_rationalKernel_iff, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- Value. A group all of whose elements have finite order is its own rational kernel. -/
theorem rationalKernel_eq_top (h : ∀ g : G, IsOfFinOrder g) : rationalKernel G = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g => (mem_rationalKernel_iff g).2 ?_
  obtain ⟨n, hn, h1⟩ := (h g).exists_pow_eq_one
  exact ⟨n, hn, h1 ▸ one_mem _⟩

/-- Value. The rational kernel of the group of order two is the whole group. -/
theorem rationalKernel_zmod_two : rationalKernel (Multiplicative (ZMod 2)) = ⊤ :=
  rationalKernel_eq_top isOfFinOrder_of_finite

/-- Value. The rational kernel of an abelian group is its torsion subgroup. -/
theorem rationalKernel_eq_torsion (A : Type*) [CommGroup A] :
    rationalKernel A = CommGroup.torsion A := by
  ext a
  rw [mem_rationalKernel_iff, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one,
    (commutator_eq_bot_iff_center_eq_top A).2 CommGroup.center_eq_top]
  rfl

/-- Property. A homomorphism sends the rational kernel into the rational kernel. -/
theorem map_mem_rationalKernel {H : Type*} [Group H] (f : G →* H) {g : G}
    (hg : g ∈ rationalKernel G) : f g ∈ rationalKernel H := by
  obtain ⟨n, hn, h⟩ := (mem_rationalKernel_iff g).1 hg
  refine (mem_rationalKernel_iff _).2 ⟨n, hn, ?_⟩
  have h1 := Abelianization.commutator_subset_ker ((Abelianization.of : H →* _).comp f) h
  rwa [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, Abelianization.ker_of,
    map_pow] at h1

/-- Link. The condition on consecutive terms of a filtration, in its printed form: the map
`F i → F i / F (i + 1)` factors through `F i → H₁(F i; ℤ) / torsion`. -/
theorem rationalKernel_le_iff_factors (H K : Subgroup G) [(K.subgroupOf H).Normal] :
    rationalKernel H ≤ K.subgroupOf H ↔
      ∃ q : Abelianization H ⧸ CommGroup.torsion (Abelianization H) →* H ⧸ K.subgroupOf H,
        (q.comp (QuotientGroup.mk' _)).comp Abelianization.of =
          QuotientGroup.mk' (K.subgroupOf H) := by
  constructor
  · intro h
    have hs : Function.Surjective ((QuotientGroup.mk' (CommGroup.torsion (Abelianization H))).comp
        (Abelianization.of : H →* _)) :=
      (QuotientGroup.mk'_surjective _).comp Quot.mk_surjective
    refine ⟨MonoidHom.liftOfSurjective _ hs
      ⟨QuotientGroup.mk' (K.subgroupOf H), h.trans (QuotientGroup.ker_mk' _).ge⟩, ?_⟩
    rw [MonoidHom.comp_assoc]
    exact MonoidHom.liftOfRightInverse_comp _ _ _ _
  · rintro ⟨q, hq⟩ g hg
    rw [← QuotientGroup.ker_mk' (K.subgroupOf H), MonoidHom.mem_ker, ← hq]
    have h1 : QuotientGroup.mk' (CommGroup.torsion (Abelianization H)) (Abelianization.of g) = 1 :=
      hg
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h1, map_one]

/-- Example. The multiples of `2 ^ i` form an RFRS filtration of the integers. -/
theorem isFiltration_int :
    IsFiltration fun i : ℕ => Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ i)) := by
  refine ⟨?_, fun i => ?_, ?_, fun _ => inferInstance, fun i => ⟨?_⟩, fun i => ?_⟩
  · rw [pow_zero, Subgroup.eq_top_iff']
    exact fun a => ⟨Multiplicative.toAdd a, by simp [← ofAdd_zsmul]⟩
  · rw [Subgroup.zpowers_le]
    exact ⟨2, congrArg Multiplicative.ofAdd ((mul_comm _ _).trans (pow_succ (2 : ℤ) i).symm)⟩
  · rw [eq_bot_iff]
    intro a ha
    have h : ∀ i : ℕ, (2 : ℤ) ^ i ∣ Multiplicative.toAdd a := fun i => by
      obtain ⟨m, hm⟩ := Subgroup.mem_iInf.1 ha i
      exact ⟨m, by rw [← hm]; simp [← ofAdd_zsmul, mul_comm]⟩
    by_contra h0
    have h1 : Multiplicative.toAdd a ≠ 0 := h0
    have h2 := Int.natAbs_dvd_natAbs.2 (h (Multiplicative.toAdd a).natAbs)
    rw [Int.natAbs_pow] at h2
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 h1) h2) (not_le.2 Nat.lt_two_pow_self)
  · have h := Int.index_zmultiples ((2 : ℤ) ^ i)
    exact fun h0 => absurd (h.symm.trans h0) (Int.natAbs_pos.2 (pow_ne_zero i two_ne_zero)).ne'
  · rw [rationalKernel_eq_torsion, CommGroup.isMulTorsionFree_iff_torsion_eq_bot.1 inferInstance]
    exact bot_le

/-- Non-example. With the terms `1` and `2` exchanged, the same subgroups of the integers are no
filtration. -/
theorem not_isFiltration_swap :
    ¬ IsFiltration fun i : ℕ =>
      Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ Equiv.swap 1 2 i)) := by
  intro h
  have h1 := h.succ_le 1
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Subgroup.zpowers_le] at h1
  obtain ⟨m, hm⟩ := h1
  have h2 : m * 2 ^ 2 = 2 ^ 1 := hm
  omega

/-- Example. The infinite cyclic group is RFRS. -/
theorem isRFRS_int : IsRFRS (Multiplicative ℤ) :=
  ⟨_, isFiltration_int⟩

/-- Property. A group that embeds in an RFRS group, such as a subgroup, is RFRS. -/
theorem isRFRS_of_injective {H : Type*} [Group H] (f : H →* G) (hf : Function.Injective f)
    (h : IsRFRS G) : IsRFRS H := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun i => (F i).comap f, ?_, fun i => Subgroup.comap_mono (hF.succ_le i), ?_,
    fun i => ?_, fun i => ?_, fun i g hg => ?_⟩
  · rw [hF.zero, Subgroup.comap_top]
  · rw [← Subgroup.comap_iInf, hF.iInf_eq_bot, MonoidHom.comap_bot, MonoidHom.ker_eq_bot_iff]
    exact hf
  · have := hF.normal i
    infer_instance
  · refine ⟨fun h0 => (hF.finiteIndex i).index_ne_zero ?_⟩
    rw [Subgroup.index_comap] at h0
    exact Subgroup.index_eq_zero_of_relIndex_eq_zero h0
  · exact hF.rationalKernel_le i (map_mem_rationalKernel (f.subgroupComap (F i)) hg)

/-- Property. The product of two RFRS groups is RFRS. -/
theorem isRFRS_prod {H : Type*} [Group H] (hG : IsRFRS G) (hH : IsRFRS H) : IsRFRS (G × H) := by
  obtain ⟨F, hF⟩ := hG
  obtain ⟨F', hF'⟩ := hH
  refine ⟨fun i => (F i).prod (F' i), ?_, fun i => Subgroup.prod_mono (hF.succ_le i)
    (hF'.succ_le i), ?_, fun i => ?_, fun i => ?_, fun i g hg => ⟨?_, ?_⟩⟩
  · rw [hF.zero, hF'.zero, Subgroup.top_prod_top]
  · rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_iInf] at hg
    have h1 : g.1 ∈ ⨅ i, F i := Subgroup.mem_iInf.2 fun i => (hg i).1
    have h2 : g.2 ∈ ⨅ i, F' i := Subgroup.mem_iInf.2 fun i => (hg i).2
    rw [hF.iInf_eq_bot] at h1
    rw [hF'.iInf_eq_bot] at h2
    exact Prod.ext h1 h2
  · have := hF.normal i
    have := hF'.normal i
    infer_instance
  · rw [Subgroup.finiteIndex_iff, Subgroup.index_prod]
    exact mul_ne_zero (hF.finiteIndex i).index_ne_zero (hF'.finiteIndex i).index_ne_zero
  · exact hF.rationalKernel_le i (map_mem_rationalKernel
      (((MonoidHom.fst G H).comp ((F i).prod (F' i)).subtype).codRestrict (F i) fun x => x.2.1) hg)
  · exact hF'.rationalKernel_le i (map_mem_rationalKernel
      (((MonoidHom.snd G H).comp ((F i).prod (F' i)).subtype).codRestrict (F' i)
        fun x => x.2.2) hg)

/-- Example. Right-angled Artin groups with finitely many generators are RFRS. -/
theorem isRFRS_rightAngledArtinGroup {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    IsRFRS Γ.RightAngledArtinGroup := by
  obtain ⟨F, h0, hanti, hn, hfin, hsep, hstep⟩ :=
    SimpleGraph.RightAngledArtinGroup.hasRationalChain (G := Γ)
  refine ⟨F, h0, fun i => hanti i.le_succ, (Subgroup.eq_bot_iff_forall _).2 fun x hx =>
    hsep x (Subgroup.mem_iInf.1 hx), hn, hfin, fun i x hx => hstep i x fun χ => ?_⟩
  rw [rationalKernel_eq_iInf_ker, Subgroup.mem_iInf] at hx
  exact hx χ

/-- Example. Free groups of finite rank are RFRS. -/
theorem isRFRS_freeGroup {X : Type*} [Finite X] : IsRFRS (FreeGroup X) := by
  let Γ : SimpleGraph X := ⊥
  let F : Γ.RightAngledArtinGroup →* FreeGroup X :=
    PresentedGroup.toGroup (f := FreeGroup.of) fun r ⟨_, _, h, _⟩ => h.elim
  refine isRFRS_of_injective (FreeGroup.lift Γ.artinGenerator)
    (Function.LeftInverse.injective (g := F) fun x => ?_) (isRFRS_rightAngledArtinGroup Γ)
  refine DFunLike.congr_fun (FreeGroup.ext_hom (F.comp (FreeGroup.lift _)) (MonoidHom.id _)
    fun a => ?_) x
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  exact PresentedGroup.toGroup.of _

/-- Property. An RFRS group has no elements of finite order other than `1`. -/
theorem eq_one_of_isOfFinOrder (h : IsRFRS G) {g : G} (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨F, hF⟩ := h
  have key : ∀ i, g ∈ F i := by
    intro i
    induction i with
    | zero => exact hF.zero ▸ Subgroup.mem_top g
    | succ i ih =>
      obtain ⟨n, hn, h1⟩ := hg.exists_pow_eq_one
      exact hF.rationalKernel_le i ((mem_rationalKernel_iff (⟨g, ih⟩ : F i)).2
        ⟨n, hn, (Subtype.ext h1 : (⟨g, ih⟩ : F i) ^ n = 1) ▸ one_mem _⟩)
  have h1 : g ∈ ⨅ i, F i := Subgroup.mem_iInf.2 key
  rwa [hF.iInf_eq_bot, Subgroup.mem_bot] at h1

/-- Non-example. A finite group with more than one element is not RFRS. -/
theorem not_isRFRS_of_finite [Finite G] [Nontrivial G] : ¬ IsRFRS G := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (eq_one_of_isOfFinOrder h (isOfFinOrder_of_finite g))

/-- Non-example. The group of order two is not RFRS. -/
theorem not_isRFRS_zmod_two : ¬ IsRFRS (Multiplicative (ZMod 2)) :=
  not_isRFRS_of_finite

/-- Property. RFRS groups are residually finite solvable: every element other than `1` stays
non-trivial in a finite solvable quotient. -/
theorem exists_finite_solvable_quotient (h : IsRFRS G) {g : G} (hg : g ≠ 1) :
    ∃ (N : Subgroup G) (_ : N.Normal), N.FiniteIndex ∧ Group.IsSolvable (G ⧸ N) ∧ g ∉ N := by
  obtain ⟨F, hF⟩ := h
  have h1 : g ∉ ⨅ i, F i := by rwa [hF.iInf_eq_bot, Subgroup.mem_bot]
  rw [Subgroup.mem_iInf, not_forall] at h1
  obtain ⟨i, hi⟩ := h1
  have := hF.normal i
  refine ⟨F i, this, hF.finiteIndex i, ⟨i, ?_⟩, hi⟩
  have key : ∀ j, derivedSeries G j ≤ F j := by
    intro j
    induction j with
    | zero => exact hF.zero ▸ le_top
    | succ j ih =>
      refine (Subgroup.commutator_mono ih ih).trans (Subgroup.commutator_le.2 fun a ha b hb => ?_)
      refine hF.rationalKernel_le j ((mem_rationalKernel_iff
        (⁅(⟨a, ha⟩ : F j), ⟨b, hb⟩⁆ : F j)).2 ⟨1, one_pos, ?_⟩)
      rw [pow_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (F i)), eq_bot_iff,
    Subgroup.map_le_iff_le_comap, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  exact key i

/-- Non-example. A group with two elements whose commutator is central and not `1` is not RFRS.
So a nilpotent group that is not abelian is not RFRS, even if it is torsion free and residually
finite, as the group of upper unitriangular integral matrices of size three. -/
theorem not_isRFRS_of_central_commutator (x y : G) (hz : ⁅x, y⁆ ∈ Subgroup.center G)
    (h1 : ⁅x, y⁆ ≠ 1) : ¬ IsRFRS G := by
  rintro ⟨F, hF⟩
  have hc : ∀ (k : ℕ) (g : G), g * ⁅x, y⁆ ^ k * g⁻¹ = ⁅x, y⁆ ^ k := fun k g => by
    rw [Subgroup.mem_center_iff.1 (pow_mem hz k) g, mul_inv_cancel_right]
  have e1 : ∀ m : ℕ, ⁅x ^ m, y⁆ = ⁅x, y⁆ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hc 1 (x ^ m)
      rw [pow_one] at h
      rw [pow_succ, commutatorElement_mul_left_eq_conj_mul, h, ih, pow_succ']
  have e2 : ∀ m n : ℕ, ⁅x ^ m, y ^ n⁆ = ⁅x, y⁆ ^ (m * n) := by
    intro m n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, commutatorElement_mul_right_eq_mul_conj, ih, e1, mul_assoc _ (y ^ n),
        mul_assoc, hc, ← pow_add, Nat.mul_succ]
  have key : ∀ i, ⁅x, y⁆ ∈ F i := by
    intro i
    induction i with
    | zero => exact hF.zero ▸ Subgroup.mem_top _
    | succ i ih =>
      obtain ⟨m, hm, -, hx⟩ :=
        Subgroup.exists_pow_mem_of_index_ne_zero (hF.finiteIndex i).index_ne_zero x
      obtain ⟨n, hn, -, hy⟩ :=
        Subgroup.exists_pow_mem_of_index_ne_zero (hF.finiteIndex i).index_ne_zero y
      refine hF.rationalKernel_le i ((mem_rationalKernel_iff (⟨⁅x, y⁆, ih⟩ : F i)).2
        ⟨m * n, Nat.mul_pos hm hn, ?_⟩)
      have h : (⟨⁅x, y⁆, ih⟩ : F i) ^ (m * n) = ⁅(⟨x ^ m, hx⟩ : F i), ⟨y ^ n, hy⟩⁆ :=
        Subtype.ext (e2 m n).symm
      rw [h]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h2 : ⁅x, y⁆ ∈ ⨅ i, F i := Subgroup.mem_iInf.2 key
  rw [hF.iInf_eq_bot, Subgroup.mem_bot] at h2
  exact h1 h2

end Published2.RFRS.Sanity
