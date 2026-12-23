/-
Tests for the data of Wajnryb's presentation.
-/
import Canon.Surface.Wajnryb
import Canon.Braid.Basic
import Canon.Lemmas.Surface.ChainModel
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.PlanarPieces
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Surface.RegularNeighbourhood
import Canon.Surface.Torus
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Surface.WajnrybExamples
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the data of Wajnryb's presentation

* `MonoidHom.IsPresentation`: the quotient by any relators, the induced isomorphism, the cyclic
  group of order `n` and `ℤ × ℤ`; cyclic groups as non-examples and a normal closure that is larger
  than the generated subgroup.
* `Surface.braidRelators`: the relators of one and of two curves, of curves that meet twice or
  touch, the chain of `n` curves, whose relators are Artin's, and Humphries' curves.
* `Surface.IsChainNeighbourhood`: the torus with two holes in a surface with a tube between
  them, around a chain of three curves; the symmetries of the configuration, the disjointness
  of the boundary from the curves, and the outer curves, which part the neighbourhood together;
  curves in the wrong order, a chain that leaves the torus, equal boundary circles and an annulus
  are non-examples.
* `Surface.IsLanternPiece`, `Surface.IsPantsCut`: the unit disc with three holes and a circle
  around two of them, also as a surface by itself, and every lantern is homeomorphic to it; in a
  surface without boundary the boundary is the frontier; a cut leaves a sphere with four holes and
  separates it; wrong or grouped frontiers, three circles, a cut into two annuli, cuts of an
  unbounded set or along the boundary are non-examples.
* `Surface.IsNamedConjugate` and `Surface.HomeoMod.FixesCurve`: generators, a shear of the torus,
  and the independence of the representative.
-/

namespace Surface.WajnrybSanity

open Function Set Topology WajnrybExamples
open FreeGroup (of)
open scoped commutatorElement Manifold ContDiff

/-! ### Presentations -/

/-- The quotient map by any set of relators presents the presented group. -/
theorem isPresentation_mk {ι : Type} (R : Set (FreeGroup ι)) :
    (PresentedGroup.mk R).IsPresentation R :=
  ⟨QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk' _⟩

/-- A presentation identifies the presented group with the target. -/
theorem nonempty_mulEquiv {ι : Type} {G : Type} [Group G] {φ : FreeGroup ι →* G}
    {R : Set (FreeGroup ι)} (h : φ.IsPresentation R) : Nonempty (PresentedGroup R ≃* G) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq h.2.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ h.1)⟩

/-- The free group is presented by no relators. -/
theorem isPresentation_id (ι : Type) :
    (MonoidHom.id (FreeGroup ι)).IsPresentation (∅ : Set (FreeGroup ι)) :=
  ⟨fun x => ⟨x, rfl⟩, by simp [MonoidHom.ker_id]⟩

/-- The cyclic group of order `n` is presented by one generator `x` and the relator `x ^ n`. -/
theorem isPresentation_cyclic (n : ℕ) :
    (FreeGroup.lift fun _ : Unit => Multiplicative.ofAdd (1 : ZMod n)).IsPresentation
      {of () ^ n} := by
  set φ := FreeGroup.lift fun _ : Unit => Multiplicative.ofAdd (1 : ZMod n) with hφ
  have hφz : ∀ k : ℤ, φ (of () ^ k) = Multiplicative.ofAdd (k : ZMod n) := fun k => by
    rw [map_zpow, hφ, FreeGroup.lift_apply_of, ← ofAdd_zsmul, zsmul_one]
  have hcyc : ∀ w : FreeGroup Unit, ∃ k : ℤ, of () ^ k = w := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, zpow_zero _⟩
    | of u => exact ⟨1, zpow_one _⟩
    | inv_of u _ => exact ⟨-1, zpow_neg_one _⟩
    | mul u v hu hv =>
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hu hv
      exact ⟨a + b, zpow_add _ a b⟩
  refine ⟨fun a => ?_, le_antisymm (fun w hw => ?_) (Subgroup.normalClosure_le_normal ?_)⟩
  · obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd a)
    exact ⟨of () ^ k, by rw [hφz, hk, ofAdd_toAdd]⟩
  · obtain ⟨k, rfl⟩ := hcyc w
    rw [MonoidHom.mem_ker, hφz, ← ofAdd_zero,
      Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
    obtain ⟨m, rfl⟩ := hw
    rw [zpow_mul, zpow_natCast]
    exact zpow_mem (Subgroup.subset_normalClosure (mem_singleton _)) m
  · rintro _ rfl
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← zpow_natCast, hφz]
    simp

/-- The group `ℤ × ℤ` is presented by two generators and their commutator. -/
theorem isPresentation_int_prod :
    (FreeGroup.lift ![Multiplicative.ofAdd ((1, 0) : ℤ × ℤ),
      Multiplicative.ofAdd (0, 1)]).IsPresentation {⁅of (0 : Fin 2), of 1⁆} := by
  set φ := FreeGroup.lift ![Multiplicative.ofAdd ((1, 0) : ℤ × ℤ), Multiplicative.ofAdd (0, 1)]
  set R : Set (FreeGroup (Fin 2)) := {⁅of (0 : Fin 2), of (1 : Fin 2)⁆} with hR
  set q := PresentedGroup.mk R
  have hxy : Commute (q (of 0)) (q (of 1)) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure (hR ▸ mem_singleton _))
  let g : Multiplicative (ℤ × ℤ) →* PresentedGroup R :=
    { toFun := fun m => q (of 0) ^ m.toAdd.1 * q (of 1) ^ m.toAdd.2
      map_one' := by simp
      map_mul' := fun m k => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact ((hxy.symm.zpow_zpow m.toAdd.2 k.toAdd.1).mul_mul_mul_comm _ _).symm }
  have hg : g.comp φ = q := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i <;> simp [φ, g]
  refine ⟨fun m => ⟨of 0 ^ m.toAdd.1 * of 1 ^ m.toAdd.2, ?_⟩, le_antisymm (fun w hw => ?_)
    (Subgroup.normalClosure_le_normal ?_)⟩
  · simp only [φ, map_mul, map_zpow, FreeGroup.lift_apply_of]
    refine Multiplicative.toAdd.injective ?_
    simp
  · refine (QuotientGroup.eq_one_iff w).1 ?_
    show q w = 1
    rw [← hg, MonoidHom.comp_apply, hw, map_one]
  · rintro _ rfl
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _

/-- The trivial map does not present a group of two elements, for any relators. -/
theorem not_isPresentation_one (R : Set (FreeGroup Unit)) :
    ¬ (1 : FreeGroup Unit →* Multiplicative (ZMod 2)).IsPresentation R := by
  rintro ⟨h, -⟩
  obtain ⟨x, hx⟩ := h (Multiplicative.ofAdd 1)
  rw [MonoidHom.one_apply] at hx
  revert hx
  decide

/-- One generator with relator `x⁴` does not present the group of two elements. -/
theorem not_isPresentation_order_four :
    ¬ (FreeGroup.lift fun _ : Unit => Multiplicative.ofAdd (1 : ZMod 2)).IsPresentation
      {of () ^ 4} := by
  rintro ⟨-, hk⟩
  have hx : of () ^ 2 ∈ (FreeGroup.lift fun _ : Unit => Multiplicative.ofAdd (1 : ZMod 2)).ker := by
    rw [MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of]
    decide
  rw [hk] at hx
  have hle : Subgroup.normalClosure {of () ^ 4} ≤
      (FreeGroup.lift fun _ : Unit => Multiplicative.ofAdd (1 : ZMod 4)).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ rfl
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of]
    decide
  have := hle hx
  rw [MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of] at this
  revert this
  decide

/-- The kernel is the normal closure: with relator `x` on two letters the conjugate `y x y⁻¹` is
in the kernel, and it is not in the subgroup generated by `x`. -/
theorem conjugate_mem_ker {G : Type} [Group G] {φ : FreeGroup Bool →* G}
    (h : φ.IsPresentation {of true}) :
    of false * of true * (of false)⁻¹ ∈ φ.ker ∧
      of false * of true * (of false)⁻¹ ∉ Subgroup.closure {of true} := by
  refine ⟨?_, fun hm => ?_⟩
  · rw [h.2]
    exact Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (mem_singleton _)) _
  let f : FreeGroup Bool →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun b => if b then Equiv.swap 0 1 else Equiv.swap 1 2
  obtain ⟨n, hn⟩ := Subgroup.mem_closure_singleton.1 hm
  have h2 := congrArg f hn
  rw [map_zpow, map_mul, map_mul, map_inv] at h2
  simp only [f, FreeGroup.lift_apply_of, if_true, Bool.false_eq_true, if_false] at h2
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [zpow_mul, show Equiv.swap (0 : Fin 3) 1 ^ (2 : ℤ) = 1 by decide, one_zpow] at h2
    revert h2; decide
  · rw [zpow_add, zpow_mul, show Equiv.swap (0 : Fin 3) 1 ^ (2 : ℤ) = 1 by decide, one_zpow,
      one_mul, zpow_one] at h2
    revert h2; decide

/-! ### Braid relators -/

section Relators

variable {X : Type} [TopologicalSpace X]

/-- A single curve has no relators, also when it is empty. -/
theorem braidRelators_unit (c : Unit → Set X) : braidRelators c = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨i, j, hij, _⟩ => hij (Subsingleton.elim i j)

/-- Two disjoint curves give their two commutators. -/
theorem braidRelators_disjoint {a b : Set X} (h : Disjoint a b) :
    braidRelators ![a, b] =
      ({⁅(of 0 : FreeGroup (Fin 2)), of 1⁆, ⁅(of 1 : FreeGroup (Fin 2)), of 0⁆} : Set _) := by
  ext r
  constructor
  · rintro ⟨i, j, hij, ⟨-, rfl⟩ | ⟨hc, -⟩⟩
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact Or.inl rfl | exact Or.inr rfl
    · fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | exact absurd hc (not_crossOnce_of_disjoint (by simpa using h))
          | exact absurd hc (not_crossOnce_of_disjoint (by simpa using h.symm))
  · rintro (rfl | rfl)
    exacts [⟨0, 1, by decide, Or.inl ⟨h, rfl⟩⟩, ⟨1, 0, by decide, Or.inl ⟨h.symm, rfl⟩⟩]

/-- Two curves that cross once give the two braid relators. -/
theorem braidRelators_crossOnce {a b : Set X} (h : CrossOnce a b) :
    braidRelators ![a, b] = {of 0 * of 1 * of 0 * (of 1 * of 0 * of 1)⁻¹,
      of 1 * of 0 * of 1 * (of 0 * of 1 * of 0)⁻¹} := by
  ext r
  constructor
  · rintro ⟨i, j, hij, ⟨hd, -⟩ | ⟨-, rfl⟩⟩
    · fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | exact absurd h (not_crossOnce_of_disjoint (by simpa using hd))
          | exact absurd h.symm (not_crossOnce_of_disjoint (by simpa using hd))
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact Or.inl rfl | exact Or.inr rfl
  · rintro (rfl | rfl)
    exacts [⟨0, 1, by decide, Or.inr ⟨h, rfl⟩⟩, ⟨1, 0, by decide, Or.inr ⟨h.symm, rfl⟩⟩]

/-- Two torus curves that meet in two points give no relator. -/
theorem braidRelators_double :
    braidRelators ![({x | x.2 = 1} : Set (Circle × Circle)),
      {x : Circle × Circle | x.2 = x.1 ^ 2}] = ∅ := by
  have h1 : ({x | x.2 = 1} : Set (Circle × Circle)) ∩ {x | x.2 = x.1 ^ 2} ⊇
      {((1, 1) : Circle × Circle), (Circle.exp Real.pi, 1)} := by
    rintro _ (rfl | rfl)
    exacts [⟨rfl, (one_pow 2).symm⟩,
      ⟨rfl, (by rw [sq, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi] :
        (1 : Circle) = Circle.exp Real.pi ^ 2)⟩]
  have hne : (1 : Circle) ≠ Circle.exp Real.pi := fun e => by
    have h3 : ((Circle.exp Real.pi : Circle) : ℂ) = 1 := by rw [← e]; rfl
    rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h3
    norm_num at h3
  have hd : ¬ Disjoint ({x | x.2 = 1} : Set (Circle × Circle)) {x | x.2 = x.1 ^ 2} := fun h => by
    have := h1 (Or.inl rfl)
    rw [h.inter_eq] at this
    exact this
  have hc : ¬ CrossOnce ({x | x.2 = 1} : Set (Circle × Circle)) {x | x.2 = x.1 ^ 2} := fun h => by
    obtain ⟨φ, -, hab, -, -⟩ := h
    rw [hab] at h1
    exact hne (congrArg Prod.fst ((h1 (Or.inl rfl)).trans (h1 (Or.inr rfl)).symm))
  refine eq_empty_of_forall_notMem ?_
  rintro r ⟨i, j, hij, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> fin_cases i <;> fin_cases j <;> simp_all
  all_goals first | exact hd h.symm | exact hc h.symm

open Metric in
/-- Two circles of the plane that touch in one point do not cross there, and give no relator. -/
theorem braidRelators_tangent : braidRelators ![sphere (0 : ℂ) 1, sphere 2 1] = ∅ := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 ∩ sphere 2 1 := by norm_num [Complex.dist_eq]
  have hc : ¬ CrossOnce (sphere (0 : ℂ) 1) (sphere 2 1) := by
    rintro ⟨φ, hφ, hi, ha, hb⟩
    have hn : ∀ p, ‖φ p‖ = 1 ↔ p.2 = 0 := fun p => by
      simpa using Set.ext_iff.1 ha p
    have hout : ∀ s : ℝ, s ≠ 0 → 1 < ‖φ (0, s)‖ := fun s hs => by
      have h := Set.ext_iff.1 hb (0, s)
      have h2 : ‖φ (0, s) - 2‖ = 1 := by simpa [dist_eq_norm] using h
      refine lt_of_le_of_ne ?_ fun e => hs ((hn (0, s)).1 e.symm)
      have := norm_sub_norm_le (2 : ℂ) (2 - φ (0, s))
      rw [sub_sub_cancel, norm_sub_rev, h2] at this
      norm_num at this
      linarith
    have hle : ∀ p, 1 ≤ ‖φ p‖ := fun p => by
      by_contra! hp
      have hp0 : p.2 ≠ 0 := fun e => hp.ne ((hn p).2 e)
      obtain ⟨q, hq, e⟩ := (convex_segment p (0, p.2)).isPreconnected.intermediate_value
        (left_mem_segment ℝ p (0, p.2)) (right_mem_segment ℝ p (0, p.2))
        hφ.continuous.norm.continuousOn ⟨hp.le, (hout _ hp0).le⟩
      obtain ⟨s, t, -, -, hst, rfl⟩ := hq
      have := (hn _).1 e
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← add_mul, hst, one_mul] at this
      exact hp0 this
    have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ) * φ (0, 0)) (𝓝[<] 1) (𝓝 (φ (0, 0))) :=
      ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * φ (0, 0)).tendsto' 1 _
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨⟨q, hq⟩, ht1⟩, ht0⟩ := (((ht.eventually (hφ.isOpen_range.mem_nhds ⟨_, rfl⟩)).and
      self_mem_nhdsWithin).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    have h := hle q
    rw [hq, norm_mul, (hn (0, 0)).2 rfl, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.1.le]
      at h
    exact h.not_gt ht1
  have hd : ¬ Disjoint (sphere (0 : ℂ) 1) (sphere 2 1) := fun h => disjoint_left.1 h h1.1 h1.2
  refine eq_empty_of_forall_notMem ?_
  rintro r ⟨i, j, hij, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> fin_cases i <;> fin_cases j
  exacts [hij rfl, hd h, hd h.symm, hij rfl, hij rfl, hc h, hc h.symm, hij rfl]

/-- The relators of a chain of `n` curves and Artin's relators on `n + 1` strands have the same
normal closure. -/
theorem normalClosure_braidRelators_chain {n : ℕ} {c : Fin n → Set X} (h : IsCurveChain c) :
    Subgroup.normalClosure (braidRelators c) =
      (Subgroup.normalClosure (Braid.artinRelators (n + 1)) : Subgroup (FreeGroup (Fin n))) := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_mono ?_)
  · rintro _ ⟨i, j, hij, ⟨hd, rfl⟩ | ⟨hc, rfl⟩⟩
    · have hni : ∀ a b : Fin n, (b : ℕ) = a + 1 → ¬ Disjoint (c a) (c b) := fun a b e hab =>
        not_crossOnce_of_disjoint hab (h.crossOnce a b e)
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · refine Subgroup.subset_normalClosure (Or.inl ⟨i, j, ?_, ?_⟩)
        · rcases Nat.eq_or_lt_of_le hlt with e | e
          · exact absurd hd (hni i j e.symm)
          · exact e
        · rw [commutatorElement_def, mul_inv_rev, mul_assoc (of i * of j)]
      · rw [← commutatorElement_inv]
        refine inv_mem (Subgroup.subset_normalClosure (Or.inl ⟨j, i, ?_, ?_⟩))
        · rcases Nat.eq_or_lt_of_le hlt with e | e
          · exact absurd hd.symm (hni j i e.symm)
          · exact e
        · rw [commutatorElement_def, mul_inv_rev, mul_assoc (of j * of i)]
    · have key : ∀ a b : Fin n, (a : ℕ) < b → CrossOnce (c a) (c b) → (a : ℕ) + 1 = b := by
        intro a b hab hcr
        by_contra hne
        exact not_crossOnce_of_disjoint (h.disjoint a b (by omega)) hcr
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact Subgroup.subset_normalClosure (Or.inr ⟨i, j, key i j hlt hc, rfl⟩)
      · rw [show of i * of j * of i * (of j * of i * of j)⁻¹ =
          (of j * of i * of j * (of i * of j * of i)⁻¹)⁻¹ by group]
        exact inv_mem (Subgroup.subset_normalClosure (Or.inr ⟨j, i, key j i hlt hc.symm, rfl⟩))
  · rintro _ (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · refine ⟨i, j, fun e => by rw [e] at hij; omega, Or.inl ⟨h.disjoint i j hij, ?_⟩⟩
      rw [commutatorElement_def, mul_inv_rev, mul_assoc (of i * of j)]
    · exact ⟨i, j, fun e => by rw [e] at hij; omega, Or.inr ⟨h.crossOnce i j hij.symm, rfl⟩⟩

/-- Humphries' curves: a chain `c 1, …, c n` and a curve `c 0` that misses all of it but `c 4`,
which it crosses once.  The relators are braid relators for the neighbours in this pattern and
commutators for all other pairs, and no others. -/
theorem braidRelators_humphries {n : ℕ} {c : Fin (n + 1) → Set X}
    (h : IsCurveChain fun i : Fin n => c i.succ)
    (h0 : ∀ i : Fin (n + 1), (i : ℕ) ≠ 0 → (i : ℕ) ≠ 4 → Disjoint (c 0) (c i))
    (h4 : ∀ i : Fin (n + 1), (i : ℕ) = 4 → CrossOnce (c 0) (c i)) :
    let Adj := fun i j : Fin (n + 1) =>
      (i : ℕ) ≠ 0 ∧ (j : ℕ) = i + 1 ∨ (i : ℕ) = 0 ∧ (j : ℕ) = 4
    braidRelators c = {r | ∃ i j, i ≠ j ∧
      ((¬ (Adj i j ∨ Adj j i) ∧ r = ⁅of i, of j⁆) ∨
        ((Adj i j ∨ Adj j i) ∧ r = of i * of j * of i * (of j * of i * of j)⁻¹))} := by
  intro Adj
  have hadj : ∀ i j : Fin (n + 1), Adj i j → CrossOnce (c i) (c j) := by
    rintro i j (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun e => hi (congrArg Fin.val e)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun (e : j = 0) => by simp [e] at hj
      simp only [Fin.val_succ] at hj
      exact h.crossOnce i j (by omega)
    · obtain rfl : i = 0 := Fin.ext hi
      exact h4 j hj
  have hfar : ∀ i j : Fin (n + 1), (i : ℕ) < j → ¬ Adj i j → Disjoint (c i) (c j) := by
    intro i j hij hna
    by_cases hi : (i : ℕ) = 0
    · obtain rfl : i = 0 := Fin.ext hi
      exact h0 j (by omega) fun hj => hna (Or.inr ⟨rfl, hj⟩)
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun e => hi (congrArg Fin.val e)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun (e : j = 0) => by simp [e] at hij
      have : ¬ ((j.succ : Fin (n + 1)) : ℕ) = i.succ + 1 := fun e => hna (Or.inl ⟨hi, e⟩)
      simp only [Fin.val_succ] at hij this
      exact h.disjoint i j (by omega)
  have hd : ∀ i j, i ≠ j → (Disjoint (c i) (c j) ↔ ¬ (Adj i j ∨ Adj j i)) := by
    refine fun i j hij => ⟨fun hdis => ?_, fun hna => ?_⟩
    · rintro (ha | ha)
      exacts [not_crossOnce_of_disjoint hdis (hadj i j ha),
        not_crossOnce_of_disjoint hdis.symm (hadj j i ha)]
    · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      exacts [hfar i j hlt fun ha => hna (Or.inl ha),
        (hfar j i hlt fun ha => hna (Or.inr ha)).symm]
  have hc : ∀ i j, i ≠ j → (CrossOnce (c i) (c j) ↔ Adj i j ∨ Adj j i) := by
    refine fun i j hij => ⟨fun hcr => ?_, fun ha => ha.elim (hadj i j) fun ha => (hadj j i ha).symm⟩
    by_contra hna
    exact not_crossOnce_of_disjoint ((hd i j hij).2 hna) hcr
  ext r
  constructor
  · rintro ⟨i, j, hij, ⟨h', e⟩ | ⟨h', e⟩⟩
    exacts [⟨i, j, hij, Or.inl ⟨(hd i j hij).1 h', e⟩⟩, ⟨i, j, hij, Or.inr ⟨(hc i j hij).1 h', e⟩⟩]
  · rintro ⟨i, j, hij, ⟨h', e⟩ | ⟨h', e⟩⟩
    exacts [⟨i, j, hij, Or.inl ⟨(hd i j hij).2 h', e⟩⟩, ⟨i, j, hij, Or.inr ⟨(hc i j hij).2 h', e⟩⟩]

end Relators

section Planar

open Metric Skein

/-- The disc with three holes as an intersection. -/
theorem disc3_eq :
    disc3 = closedBall 0 1 ∩ ⋂ i, (ball (centres i) (radii i))ᶜ := by
  rw [disc3, discWithHoles, sdiff_eq, compl_iUnion]

/-- The interior of the disc with three holes. -/
theorem interior_disc3 :
    interior disc3 = ball 0 1 ∩ ⋂ i, (closedBall (centres i) (radii i))ᶜ := by
  rw [disc3_eq, interior_inter, interior_closedBall _ one_ne_zero, interior_iInter_of_finite]
  congr 1
  refine iInter_congr fun i => ?_
  rw [interior_compl, closure_ball _ (by norm_num [radii] : radii i ≠ 0)]

/-- The disc with three holes is compact. -/
theorem isCompact_disc3 : IsCompact disc3 :=
  (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)

/-- Its frontier consists of the four circles. -/
theorem frontier_disc3 : frontier disc3 = ⋃ k, circles k := by
  have hcfg := isHoleConfiguration_centres
  rw [frontier, isCompact_disc3.isClosed.closure_eq, interior_disc3]
  ext z
  simp only [mem_sdiff, mem_inter_iff, mem_iInter, mem_compl_iff, mem_closedBall, mem_ball,
    not_and, not_forall, not_not, disc3_eq, not_lt, mem_iUnion]
  constructor
  · rintro ⟨⟨hz, hh⟩, h⟩
    rcases hz.lt_or_eq with hlt | he
    · obtain ⟨i, hi⟩ := h hlt
      have hd : dist z (centres i) = radii i := le_antisymm hi (hh i)
      exact ⟨i.succ, by simpa [circles, dist_eq_norm] using hd⟩
    · exact ⟨0, by simpa [circles] using he⟩
  · rintro ⟨k, hk⟩
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ k
    · have he : dist z 0 = 1 := by simpa [circles] using hk
      refine ⟨⟨he.le, fun i => ?_⟩, fun h => absurd he h.ne⟩
      by_contra hlt
      have := (hcfg.1 i).2 (mem_closedBall.2 (not_le.1 hlt).le)
      rw [mem_ball] at this
      exact this.ne he
    · have hd : dist z (centres i) = radii i := by simpa [circles, dist_eq_norm] using hk
      have hin := mem_ball.1 ((hcfg.1 i).2 (mem_closedBall.2 hd.le))
      refine ⟨⟨hin.le, fun j => ?_⟩, fun _ => ⟨i, hd.le⟩⟩
      rcases eq_or_ne j i with rfl | hji
      · exact hd.ge
      · by_contra hlt
        exact Set.disjoint_left.1 (hcfg.2 hji) (mem_closedBall.2 (not_le.1 hlt).le)
          (mem_closedBall.2 hd.le)

/-- The four circles are disjoint simple closed curves. -/
theorem circles_spec :
    (∀ k, IsSimpleClosedCurve (circles k)) ∧ Pairwise (Disjoint on circles) := by
  refine ⟨fun k => Fin.cases (isSimpleClosedCurve_sphere _ one_pos)
    (fun i => isSimpleClosedCurve_sphere _ (by norm_num [radii])) k, ?_⟩
  have hcfg := isHoleConfiguration_centres
  have h0 : ∀ i : Fin 3, Disjoint (sphere (0 : ℂ) 1) (sphere (centres i) (radii i)) := fun i =>
    Set.disjoint_left.2 fun z h1 h2 => by
      have := mem_ball.1 ((hcfg.1 i).2 (sphere_subset_closedBall h2))
      exact this.ne (mem_sphere.1 h1)
  have h1 : ∀ i j : Fin 3, i ≠ j → Disjoint (sphere (centres i) (radii i))
      (sphere (centres j) (radii j)) := fun i j hij =>
    (hcfg.2 hij).mono sphere_subset_closedBall sphere_subset_closedBall
  intro k l hkl
  show Disjoint (circles k) (circles l)
  induction k using Fin.cases with
  | zero =>
    induction l using Fin.cases with
    | zero => exact absurd rfl hkl
    | succ j => simpa [circles] using h0 j
  | succ i =>
    induction l using Fin.cases with
    | zero => simpa [circles] using (h0 i).symm
    | succ j => simpa [circles] using h1 i j fun e => hkl (congrArg Fin.succ e)

/-- The disc with three holes is a sphere with four holes. -/
theorem isLanternPiece_disc3 : IsLanternPiece disc3 circles :=
  ⟨isCompact_disc3, isOfType_discWithHoles isHoleConfiguration_centres, circles_spec.1,
    circles_spec.2, (image_not_isPlanarAt_eq_frontier isCompact_disc3.isClosed
      fun z _ => isPlanarAt_complex z).trans frontier_disc3⟩

/-- **Every lantern is homeomorphic to the disc with three holes**: it is connected and planar. -/
theorem nonempty_homeomorph_disc3 {X : Type} [TopologicalSpace X] {P : Set X}
    {b : Fin 4 → Set X} (h : IsLanternPiece P b) : Nonempty (P ≃ₜ disc3) :=
  nonempty_homeomorph_of_isOfType h.2.1 (isOfType_discWithHoles isHoleConfiguration_centres)

/-- In a surface without boundary the four curves make up the frontier. -/
theorem frontier_of_isLanternPiece {X : Type} [TopologicalSpace X] [T2Space X] {P : Set X}
    {b : Fin 4 → Set X} (h : IsLanternPiece P b) (hX : ∀ x ∈ P, IsPlanarAt x) :
    frontier P = ⋃ k, b k :=
  (image_not_isPlanarAt_eq_frontier h.1.isClosed hX).symm.trans h.2.2.2.2

/-- The disc with three holes, as a surface by itself, is a lantern whose curves are its four
boundary circles, though its frontier there is empty. -/
theorem isLanternPiece_univ :
    IsLanternPiece (univ : Set disc3) (fun k => Subtype.val ⁻¹' circles k) ∧
      frontier (univ : Set disc3) = ∅ := by
  have hsub : ∀ k, circles k ⊆ range (Subtype.val : disc3 → ℂ) := fun k z hz => by
    rw [Subtype.range_coe]
    exact isCompact_disc3.isClosed.frontier_subset (frontier_disc3 ▸ mem_iUnion.2 ⟨k, hz⟩)
  have : CompactSpace disc3 := isCompact_iff_compactSpace.1 isCompact_disc3
  refine ⟨⟨isCompact_univ, (isOfType_discWithHoles isHoleConfiguration_centres).of_homeomorph
    (Homeomorph.Set.univ disc3).symm, fun k => ?_,
    fun i j hij => (circles_spec.2 hij).preimage _, ?_⟩, frontier_univ⟩
  · obtain ⟨γ, hγ, hr⟩ := circles_spec.1 k
    have hm : ∀ z, γ z ∈ disc3 := fun z => by
      simpa [Subtype.range_coe] using hsub k (hr ▸ mem_range_self z)
    refine ⟨fun z => ⟨γ z, hm z⟩, hγ.codRestrict disc3 hm, ?_⟩
    show _ = Subtype.val ⁻¹' circles k
    rw [← hr]
    ext z
    simp [Subtype.ext_iff]
  · have key : ∀ x : (univ : Set disc3), IsPlanarAt x ↔ IsPlanarAt x.1 := fun x =>
      (isPlanarAt_homeomorph_iff (Homeomorph.Set.univ disc3)).symm
    ext x
    simp only [mem_iUnion, mem_preimage]
    rw [← mem_iUnion (s := circles), ← isLanternPiece_disc3.2.2.2.2]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, fun h => hy ((key y).2 h), rfl⟩
    · rintro ⟨y, hy, e⟩
      exact ⟨⟨x, trivial⟩, fun h => hy ((Subtype.ext e : y = x) ▸ (key _).1 h), rfl⟩

/-- With the circle around two holes in place of a hole's circle, the frontier is wrong. -/
theorem not_isLanternPiece_wrong_frontier :
    ¬ IsLanternPiece disc3
      ![sphere 0 1, sphere (-1 / 2) (1 / 10), sphere (-1 / 6) (1 / 10), cutCircle] := by
  rintro ⟨-, -, -, -, h⟩
  rw [image_not_isPlanarAt_eq_frontier isCompact_disc3.isClosed fun z _ => isPlanarAt_complex z]
    at h
  have hz : ((3 / 5 : ℝ) : ℂ) ∈ frontier disc3 := by
    rw [frontier_disc3]
    exact mem_iUnion.2 ⟨Fin.succ 2, show _ ∈ sphere (1 / 2 : ℂ) (1 / 10) by
      norm_num [dist_eq_norm]⟩
  rw [h, mem_iUnion] at hz
  obtain ⟨k, hk⟩ := hz
  fin_cases k <;> norm_num [cutCircle, dist_eq_norm] at hk

/-- A disc with two holes is no sphere with four holes. -/
theorem not_isLanternPiece_two_holes {c : Fin 2 → ℂ} {r : Fin 2 → ℝ}
    (h : IsHoleConfiguration c r) (b : Fin 4 → Set ℂ) :
    ¬ IsLanternPiece (discWithHoles c r) b := fun hb =>
  absurd (hb.2.1.boundaryCount_unique (isOfType_discWithHoles h)) (by norm_num)

/-- Non-example. The whole frontier is one set of four circles, and the empty set is no curve. -/
theorem not_isLanternPiece_grouped :
    ¬ IsLanternPiece disc3 ![frontier disc3, ∅, ∅, ∅] := fun h => by
  obtain ⟨γ, -, hγ⟩ := h.2.2.1 1
  have h1 : γ 1 ∈ (![frontier disc3, ∅, ∅, ∅] : Fin 4 → Set ℂ) 1 := hγ ▸ mem_range_self 1
  exact h1

/-- The circle around two holes cuts the disc with three holes into two pairs of pants. -/
theorem isPantsCut_disc3 : IsPantsCut disc3 cutCircle := by
  refine ⟨isSimpleClosedCurve_sphere _ (by norm_num),
    Subset.trans (?_ : cutCircle ⊆ interior disc3)
      (image_isPlanarAt_eq_interior fun z _ => isPlanarAt_complex z).symm.subset,
    closedBall (-1 / 3) (1 / 2) \ (ball (-1 / 2) (1 / 10) ∪ ball (-1 / 6) (1 / 10)),
    closedBall 0 1 \ (ball (-1 / 3) (1 / 2) ∪ ball (1 / 2) (1 / 10)),
    isClosed_closedBall.sdiff (isOpen_ball.union isOpen_ball),
    isClosed_closedBall.sdiff (isOpen_ball.union isOpen_ball), ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [interior_disc3]
    have hz' : dist z (-1 / 3) = 1 / 2 := hz
    refine ⟨?_, mem_iInter.2 fun i => ?_⟩
    · rw [mem_ball]
      calc dist z 0 ≤ dist z (-1 / 3) + dist (-1 / 3 : ℂ) 0 := dist_triangle _ _ _
        _ < 1 := by rw [hz']; norm_num
    · rw [mem_compl_iff, mem_closedBall, not_le]
      have h1 := dist_triangle z (centres i) (-1 / 3 : ℂ)
      have h2 := dist_triangle (centres i) z (-1 / 3 : ℂ)
      rw [dist_comm (centres i) z] at h2
      fin_cases i <;> norm_num [centres, radii, dist_eq_norm] at h1 h2 hz' ⊢ <;> linarith
  · ext z
    rw [disc3_eq]
    simp only [mem_union, mem_sdiff, mem_closedBall, mem_ball, mem_inter_iff, mem_iInter,
      mem_compl_iff, not_or, not_lt, Fin.forall_fin_succ, centres, radii, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    have ha := dist_triangle z (-1 / 3 : ℂ) 0
    have hb := dist_triangle z (-1 / 2 : ℂ) (-1 / 3)
    have hc := dist_triangle z (-1 / 6 : ℂ) (-1 / 3)
    have hd := dist_triangle (1 / 2 : ℂ) z (-1 / 3)
    rw [dist_comm (1 / 2 : ℂ) z] at hd
    norm_num at ha hb hc hd ⊢
    have e1 : dist (1 / 2 : ℂ) (1 / 3) = 1 / 6 := by norm_num [dist_eq_norm]
    have e2 : dist (1 / 6 : ℂ) (1 / 3) = 1 / 6 := by norm_num [dist_eq_norm]
    have e3 : dist (1 / 2 : ℂ) (-(1 / 3)) = 5 / 6 := by norm_num [dist_eq_norm]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by linarith, h2, h3, by linarith⟩
      · exact ⟨h1, by linarith, by linarith, h3⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_total (dist z (-1 / 3 : ℂ)) (1 / 2) with h | h
      · exact Or.inl ⟨by linarith, h2, h3⟩
      · exact Or.inr ⟨h1, by linarith, h4⟩
  · ext z
    simp only [cutCircle, mem_inter_iff, mem_sdiff, mem_closedBall, mem_union, mem_ball, not_or,
      not_lt, mem_sphere]
    have ha := dist_triangle z (-1 / 3 : ℂ) 0
    have hb := dist_triangle z (-1 / 2 : ℂ) (-1 / 3)
    have hc := dist_triangle z (-1 / 6 : ℂ) (-1 / 3)
    have hd := dist_triangle (1 / 2 : ℂ) z (-1 / 3)
    rw [dist_comm (1 / 2 : ℂ) z] at hd
    norm_num at ha hb hc hd ⊢
    have e1 : dist (1 / 2 : ℂ) (1 / 3) = 1 / 6 := by norm_num [dist_eq_norm]
    have e2 : dist (1 / 6 : ℂ) (1 / 3) = 1 / 6 := by norm_num [dist_eq_norm]
    have e3 : dist (1 / 2 : ℂ) (-(1 / 3)) = 5 / 6 := by norm_num [dist_eq_norm]
    constructor
    · rintro ⟨⟨h1, -⟩, -, h2, -⟩
      linarith
    · intro h
      exact ⟨⟨h.le, by linarith, by linarith⟩, by linarith, h.ge, by linarith⟩
  · refine isOfType_disc_holes (-1 / 3) (R := 1 / 2) (by norm_num) (c := ![-1 / 3, 1 / 3])
      (r := fun _ => 1 / 5) ⟨fun i => ⟨by norm_num, closedBall_subset_ball' ?_⟩,
        fun i j hij => closedBall_disjoint_closedBall ?_⟩ fun z => ?_
    · fin_cases i <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [dist_eq_norm]
    · simp [Fin.forall_fin_two]
      norm_num
  · refine isOfType_disc_holes 0 (R := 1) one_pos (c := ![-1 / 3, 1 / 2])
      (r := ![1 / 2, 1 / 10]) ⟨fun i => ⟨?_, closedBall_subset_ball' ?_⟩,
        fun i j hij => closedBall_disjoint_closedBall ?_⟩ fun z => ?_
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [dist_eq_norm]
    · simp [Fin.forall_fin_two]

/-- Non-example. The empty set cuts nothing. -/
theorem not_isPantsCut_empty {X : Type} [TopologicalSpace X] (P : Set X) : ¬ IsPantsCut P ∅ :=
  fun h => by
    obtain ⟨γ, -, hγ⟩ := h.1
    have h1 : γ 1 ∈ (∅ : Set X) := hγ ▸ mem_range_self 1
    exact h1

/-- A boundary circle is no cut: it is not in the interior. -/
theorem not_isPantsCut_boundary : ¬ IsPantsCut disc3 (sphere 0 1) := by
  rintro ⟨-, h, -⟩
  have := h (show (1 : ℂ) ∈ sphere 0 1 by simp)
  rw [image_isPlanarAt_eq_interior fun z _ => isPlanarAt_complex z, interior_disc3] at this
  simpa using this.1

/-- In a surface without boundary the cut lies in the topological interior. -/
theorem subset_interior_of_isPantsCut {X : Type} [TopologicalSpace X] {P c : Set X}
    (h : IsPantsCut P c) (hX : ∀ x ∈ P, IsPlanarAt x) : c ⊆ interior P :=
  image_isPlanarAt_eq_interior hX ▸ h.2.1

/-- A set cut into two pairs of pants is a compact sphere with four holes. -/
theorem isOfType_of_isPantsCut {X : Type} [TopologicalSpace X] [T2Space X] {P c : Set X}
    (h : IsPantsCut P c) : IsCompact P ∧ IsOfType P 0 4 0 := by
  obtain ⟨⟨γ, hγ, rfl⟩, hint, A, B, -, -, rfl, hI, hA, hB⟩ := h
  refine ⟨(isCompact_iff_compactSpace.2 hA.compactSpace).union
    (isCompact_iff_compactSpace.2 hB.compactSpace), ?_⟩
  have hp : ∀ (z : X) (hz : z ∈ A ∪ B), z ∈ range γ → IsPlanarAt (⟨z, hz⟩ : ↥(A ∪ B)) := by
    intro z hz hzγ
    obtain ⟨y, hy, e⟩ := hint hzγ
    exact (Subtype.ext e : y = ⟨z, hz⟩) ▸ hy
  refine hA.union_of_inter_eq_range (n₁ := 2) (n₂ := 2) hB hγ.continuous hγ.injective hI
    (fun x hx => hB.not_isPlanarAt_of_union hγ.continuous hγ.injective hI hx (hp _ _ hx))
    fun x hx => hA.not_isPlanarAt_of_union hγ.continuous hγ.injective
      ((inter_comm B A).trans hI) hx ?_
  exact (isPlanarAt_homeomorph_iff (Homeomorph.setCongr (union_comm A B))).2
    (hp x (Or.inr x.2) hx)

/-- A cut separates. -/
theorem not_isPreconnected_of_isPantsCut {X : Type} [TopologicalSpace X] [T2Space X]
    {P c : Set X} (h : IsPantsCut P c) : ¬ IsPreconnected (P \ c) := by
  obtain ⟨⟨γ, hγ, rfl⟩, -, A, B, hAc, hBc, rfl, hI, hA, hB⟩ := h
  intro hP
  have off : ∀ C : Set X, IsOfType ↥C 0 3 0 → range γ ⊆ C → (C \ range γ).Nonempty :=
    fun C hC hγC => by
      have := hC.nonempty_diff_range hγ.continuous hγ.injective hγC isOpen_univ
        ⟨γ 1, trivial, hγC (mem_range_self 1)⟩
      rwa [univ_inter] at this
  obtain ⟨a, haA, ha⟩ := off A hA (hI ▸ inter_subset_left)
  obtain ⟨b, hbB, hb⟩ := off B hB (hI ▸ inter_subset_right)
  obtain ⟨z, hz, hzAB⟩ := isPreconnected_closed_iff.1 hP A B hAc hBc sdiff_subset
    ⟨a, ⟨Or.inl haA, ha⟩, haA⟩ ⟨b, ⟨Or.inr hbB, hb⟩, hbB⟩
  exact hz.2 (hI ▸ hzAB)

/-- The plane is not cut into two pairs of pants by a circle, as these are compact. -/
theorem not_isPantsCut_plane : ¬ IsPantsCut (univ : Set ℂ) (sphere 0 1) := by
  rintro ⟨-, -, A, B, -, -, hAB, -, hA, hB⟩
  have := hA.compactSpace
  have := hB.compactSpace
  exact noncompact_univ ℂ (hAB ▸ (isCompact_iff_compactSpace.2 ‹CompactSpace A›).union
    (isCompact_iff_compactSpace.2 ‹CompactSpace B›))

/-- The unit circle cuts the annulus `1/2 ≤ |z| ≤ 2` into two annuli, which are no pairs of
pants. -/
theorem not_isPantsCut_annulus :
    ¬ IsPantsCut {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} (sphere 0 1) := by
  rintro ⟨-, -, A, B, hAc, hBc, hAB, hI, hA, hB⟩
  have hring : ∀ a b : ℝ, 0 ≤ a → IsPreconnected {z : ℂ | ‖z‖ ∈ Ico a b} := by
    intro a b ha
    have himg : {z : ℂ | ‖z‖ ∈ Ico a b} =
        (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ico a b ×ˢ univ) := by
      ext z
      constructor
      · intro hz
        exact ⟨(‖z‖, Complex.arg z), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
        simpa [abs_of_nonneg (ha.trans hr.1)] using hr
    rw [himg]
    exact (isPreconnected_Ico.prod isPreconnected_univ).image _
      (by fun_prop :
        Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)).continuousOn
  have hring' : IsPreconnected {z : ℂ | ‖z‖ ∈ Ioc (1 : ℝ) 2} := by
    have himg : {z : ℂ | ‖z‖ ∈ Ioc (1 : ℝ) 2} =
        (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioc 1 2 ×ˢ univ) := by
      ext z
      constructor
      · intro hz
        exact ⟨(‖z‖, Complex.arg z), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
        simpa [abs_of_nonneg (zero_le_one.trans hr.1.le)] using hr
    rw [himg]
    exact (isPreconnected_Ioc.prod isPreconnected_univ).image _
      (by fun_prop :
        Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)).continuousOn
  have hsplit : ∀ T : Set ℂ, IsPreconnected T → T ⊆ A ∪ B → Disjoint T (sphere 0 1) →
      T ⊆ A ∨ T ⊆ B := fun T hT hsub hd =>
    isPreconnected_iff_subset_of_disjoint_closed.1 hT A B hAc hBc hsub
      (by rw [hI, hd.inter_eq])
  have hin := hsplit _ (hring (1 / 2) 1 (by norm_num))
    (fun z hz => by rw [hAB]; exact ⟨hz.1, hz.2.le.trans one_le_two⟩)
    (Set.disjoint_left.2 fun z hz hs => by
      rw [mem_sphere_zero_iff_norm] at hs; exact hz.2.ne hs)
  have hout := hsplit _ hring'
    (fun z hz => by rw [hAB]; exact ⟨by linarith [hz.1], hz.2⟩)
    (Set.disjoint_left.2 fun z hz hs => by
      rw [mem_sphere_zero_iff_norm] at hs; exact hz.1.ne' hs)
  have hP : ∀ z, z ∈ A ∪ B ↔ 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := fun z => by rw [hAB]; rfl
  have hS : ∀ z, z ∈ A → z ∈ B → ‖z‖ = 1 := fun z h1 h2 => by
    simpa using (hI ▸ ⟨h1, h2⟩ : z ∈ sphere (0 : ℂ) 1)
  have hsA : ∀ z, ‖z‖ = 1 → z ∈ A ∧ z ∈ B := fun z hz => by
    have : z ∈ A ∩ B := by rw [hI]; simpa using hz
    exact this
  have no : ∀ (C : Set ℂ) (a b : ℝ), IsOfType C 0 3 0 → 0 < a → a < b →
      (∀ z, z ∈ C ↔ a ≤ ‖z‖ ∧ ‖z‖ ≤ b) → False := by
    intro C a b hC ha hab hmem
    obtain rfl : C = {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := ext hmem
    exact absurd (hC.boundaryCount_unique (isOfType_round_annulus ha hab)) (by norm_num)
  rcases hin with hi | hi <;> rcases hout with ho | ho
  · refine no A (1 / 2) 2 hA (by norm_num) (by norm_num) fun z =>
      ⟨fun hz => (hP z).1 (Or.inl hz), fun hz => ?_⟩
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    exacts [hi ⟨hz.1, h⟩, (hsA z h).1, ho ⟨h, hz.2⟩]
  · refine no A (1 / 2) 1 hA (by norm_num) (by norm_num) fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · refine ⟨((hP z).1 (Or.inl hz)).1, le_of_not_gt fun h => ?_⟩
      exact h.ne' (hS z hz (ho ⟨h, ((hP z).1 (Or.inl hz)).2⟩))
    · rcases hz.2.lt_or_eq with h | h
      exacts [hi ⟨hz.1, h⟩, (hsA z h).1]
  · refine no A 1 2 hA one_pos (by norm_num) fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · refine ⟨le_of_not_gt fun h => ?_, ((hP z).1 (Or.inl hz)).2⟩
      exact h.ne (hS z hz (hi ⟨((hP z).1 (Or.inl hz)).1, h⟩))
    · rcases hz.1.lt_or_eq with h | h
      exacts [ho ⟨h, hz.2⟩, (hsA z h.symm).1]
  · refine no B (1 / 2) 2 hB (by norm_num) (by norm_num) fun z =>
      ⟨fun hz => (hP z).1 (Or.inr hz), fun hz => ?_⟩
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    exacts [hi ⟨hz.1, h⟩, (hsA z h).2, ho ⟨h, hz.2⟩]

end Planar

/-! ### Named conjugates and fixed curves -/

section Named

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S}

/-- A generator names its own curve. -/
theorem isNamedConjugate_of {ι : Type} (c : ι → Set S)
    (φ : FreeGroup ι →* HomeoMod o (∅ : Set S)) (i : ι) :
    IsNamedConjugate o c φ (c i) (of i) :=
  ⟨1, i, 1, by simp, by simp, by
    rw [show ⇑((1 : homeoGroup o (∅ : Set S)) : S ≃ₜ S) = id from rfl, image_id]
    exact IsotopicWithCompactSupport.refl _⟩

/-- A named conjugate has exponent sum one. -/
theorem exponentSum_of_isNamedConjugate {ι : Type} {c : ι → Set S}
    {φ : FreeGroup ι →* HomeoMod o (∅ : Set S)} {a : Set S} {u : FreeGroup ι}
    (h : IsNamedConjugate o c φ a u) :
    FreeGroup.lift (fun _ : ι => Multiplicative.ofAdd (1 : ℤ)) u = Multiplicative.ofAdd 1 := by
  obtain ⟨w, i, -, rfl, -⟩ := h
  simp

/-- The trivial class fixes every curve. -/
theorem fixesCurve_one (a : Set S) : HomeoMod.FixesCurve (1 : HomeoMod o (∅ : Set S)) a :=
  ⟨1, rfl, by
    rw [show ⇑((1 : homeoGroup o (∅ : Set S)) : S ≃ₜ S) = id from rfl, image_id]
    exact IsotopicWithCompactSupport.refl _⟩

/-- On a compact surface two representatives of one class carry a curve to isotopic curves. -/
theorem isotopic_image_of_mk_eq [CompactSpace S] {f g : homeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) = QuotientGroup.mk g) (a : Set S) :
    IsotopicWithCompactSupport ((f : S ≃ₜ S) '' a) ((g : S ≃ₜ S) '' a) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 h)
  choose k hk hkF using hF
  refine ⟨fun t => (f : S ≃ₜ S).symm.trans (k t), ?_, ?_, ⟨univ, isCompact_univ,
    fun _ x hx => absurd (mem_univ x) hx⟩, ?_⟩
  · have : Continuous fun p : unitInterval × S => F (p.1, (f : S ≃ₜ S).symm p.2) := by fun_prop
    exact this.congr fun p => (hkF p.1 _).symm
  · ext x
    change k 0 ((f : S ≃ₜ S).symm x) = x
    rw [hkF, h0, Homeomorph.apply_symm_apply]
  · ext x
    simp only [mem_image, exists_exists_and_eq_and, Homeomorph.trans_apply,
      Homeomorph.symm_apply_apply, hkF, h1]

/-- A class fixes a curve exactly when each representative carries it to an isotopic curve. -/
theorem fixesCurve_mk_iff [CompactSpace S] (f : homeoGroup o (∅ : Set S)) (a : Set S) :
    HomeoMod.FixesCurve (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) a ↔
      IsotopicWithCompactSupport ((f : S ≃ₜ S) '' a) a :=
  ⟨fun ⟨_, hg, hi⟩ => (isotopic_image_of_mk_eq hg.symm a).trans hi, fun h => ⟨f, rfl, h⟩⟩

end Named

section Torus

/-- The shear fixes the vertical circle and does not fix the horizontal one. -/
theorem fixesCurve_shear :
    HomeoMod.FixesCurve (QuotientGroup.mk shear :
        HomeoMod torusOrientation (∅ : Set (Circle × Circle))) vertical ∧
      ¬ HomeoMod.FixesCurve (QuotientGroup.mk shear :
        HomeoMod torusOrientation (∅ : Set (Circle × Circle))) horizontal := by
  rw [fixesCurve_mk_iff, fixesCurve_mk_iff, shear_image.1, shear_image.2]
  exact ⟨IsotopicWithCompactSupport.refl _, not_isotopic_horizontal.2⟩

/-- If the second generator is sent to the shear, the conjugate `x₁ x₀ x₁⁻¹` names the image of
the first curve, the diagonal. -/
theorem isNamedConjugate_shear :
    IsNamedConjugate torusOrientation ![horizontal, vertical]
      (FreeGroup.lift ![1, QuotientGroup.mk shear])
      (range fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ))) (of 1 * of 0 * (of 1)⁻¹) :=
  ⟨of 1, 0, shear, rfl, by simp, by
    simpa [shear_image.1] using IsotopicWithCompactSupport.refl _⟩

/-- Under the trivial map the first generator names the horizontal circle and not the vertical
one. -/
theorem isNamedConjugate_trivial :
    IsNamedConjugate torusOrientation ![horizontal, vertical] 1 horizontal (of 0) ∧
      ¬ IsNamedConjugate torusOrientation ![horizontal, vertical] 1 vertical (of 0) := by
  refine ⟨isNamedConjugate_of (o := torusOrientation) ![horizontal, vertical] 1 0, ?_⟩
  rintro ⟨w, i, h, hu, hφ, hiso⟩
  let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun j => Multiplicative.ofAdd (if j = 0 then 1 else 0)
  have hi : i = 0 := by
    have := congrArg f hu
    fin_cases i
    · rfl
    · simp [f] at this
  subst hi
  have h1 := isotopic_image_of_mk_eq (o := torusOrientation) (f := 1) (g := h)
    (by rw [← hφ]; rfl) horizontal
  rw [show ⇑((1 : homeoGroup torusOrientation (∅ : Set (Circle × Circle))) :
    Circle × Circle ≃ₜ Circle × Circle) = id from rfl, image_id] at h1
  exact not_isotopic_horizontal.1 (h1.trans hiso).symm

end Torus

/-! ### The neighbourhood of three curves -/

section Chain

open ChainModel

/-- The torus with two holes is a neighbourhood of the chain of three curves on it. -/
theorem isChainNeighbourhood_sheet : IsChainNeighbourhood one two three rimR rimL sheet where
  isCurveChain := by
    obtain ⟨h1, h2, h3⟩ := isSimpleClosedCurve_grid
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · fin_cases i
      exacts [h1, h2, h3]
    · fin_cases i <;> fin_cases j <;> simp at hij
      exacts [crossOnce_one_two, crossOnce_two_three]
    · fin_cases i <;> fin_cases j <;> simp at hij
      exact disjoint_curves.1
  isRegularNeighbourhood := isRegularNeighbourhood_sheet
  isOfType := isOfType_sheet
  isSimpleClosedCurve_fst := isSimpleClosedCurve_rims.1
  isSimpleClosedCurve_snd := isSimpleClosedCurve_rims.2
  disjoint_boundary := disjoint_rims
  frontier_eq := frontier_sheet

/-- In genus two the same torus has Wajnryb's properties for a chain of four curves: it meets
the fourth in an arc crossing the third once, and each boundary circle crosses the fourth once. -/
theorem isChainNeighbourhood_sheet_four :
    (IsCurveChain ![one, two, three, four] ∧ IsChainNeighbourhood one two three rimR rimL sheet) ∧
      Nonempty ((sheet ∩ four : Set carrier) ≃ₜ unitInterval) ∧ CrossOnce three (sheet ∩ four) ∧
      CrossOnce rimR four ∧ CrossOnce rimL four := by
  refine ⟨⟨⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩, isChainNeighbourhood_sheet⟩,
    nonempty_arc_homeo, crossOnce_three_four.2, crossOnce_rimR_four, crossOnce_rimL_four⟩
  · obtain ⟨h1, h2, h3⟩ := isSimpleClosedCurve_grid
    fin_cases i
    exacts [h1, h2, h3, isSimpleClosedCurve_four]
  · fin_cases i <;> fin_cases j <;> simp at hij
    exacts [crossOnce_one_two, crossOnce_two_three, crossOnce_three_four.1]
  · obtain ⟨d13, d14, d24⟩ := disjoint_curves
    fin_cases i <;> fin_cases j <;> simp at hij
    exacts [d13, d14, d24]

/-- Non-example. The same three curves in the order `one, three, two` form no chain. -/
theorem not_isChainNeighbourhood_order :
    ¬ IsChainNeighbourhood one three two rimR rimL sheet := fun h =>
  not_crossOnce_of_disjoint disjoint_curves.1 (h.isCurveChain.crossOnce 0 1 rfl)

/-- Non-example. The chain `two, three, four` leaves the torus with two holes. -/
theorem not_isChainNeighbourhood_four :
    ¬ IsChainNeighbourhood two three four rimR rimL sheet := fun h => by
  obtain ⟨φ, -, he, -, -⟩ := crossOnce_rimR_four
  have hx : φ (0, 0) ∈ rimR ∩ four := he ▸ mem_singleton _
  exact disjoint_left.1 disjoint_interior_frontier
    (h.isRegularNeighbourhood.2.1 (Or.inr hx.2)) (frontier_sheet ▸ Or.inl hx.1)

/-- An annulus of the torus is no such neighbourhood, with its core for the first and third
curves and a circle across it for the second: it has genus zero. -/
theorem not_isChainNeighbourhood_band :
    ¬ IsChainNeighbourhood {p : Circle × Circle | p.2 = 1} {p | p.1 = 1} {p | p.2 = 1}
      {p | p.2 = Circle.exp (Real.pi / 2)} {p | p.2 = Circle.exp (-(Real.pi / 2))}
      NeighbourhoodExamples.band := fun h => by
  let f : Circle × unitInterval → NeighbourhoodExamples.band := fun q =>
    ⟨(q.1, Circle.exp (Real.pi * ((q.2 : ℝ) - 1 / 2))), by
      show 0 ≤ ((Circle.exp (Real.pi * ((q.2 : ℝ) - 1 / 2)) : Circle) : ℂ).re
      rw [NeighbourhoodExamples.re_exp]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, q.2.2.1], by nlinarith [Real.pi_pos, q.2.2.2]⟩⟩
  have hinj : Function.Injective f := fun p q e => by
    have e1 : p.1 = q.1 := congrArg (fun z => z.1.1) e
    have e2 := congrArg (fun z => Complex.arg (z.1.2 : ℂ)) e
    simp only [f] at e2
    rw [Circle.arg_exp (by nlinarith [Real.pi_pos, p.2.2.1]) (by nlinarith [Real.pi_pos, p.2.2.2]),
      Circle.arg_exp (by nlinarith [Real.pi_pos, q.2.2.1]) (by nlinarith [Real.pi_pos, q.2.2.2])]
      at e2
    exact Prod.ext e1 (Subtype.ext (by nlinarith [Real.pi_pos]))
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨z, w⟩, hw⟩
    have ha := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (w : ℂ).re from hw))
    have hπ := Real.pi_pos
    refine ⟨(z, ⟨Complex.arg (w : ℂ) / Real.pi + 1 / 2, ?_, ?_⟩), Subtype.ext (Prod.ext rfl ?_)⟩
    · have : -1 / 2 ≤ Complex.arg (w : ℂ) / Real.pi := (le_div_iff₀ hπ).2 (by linarith)
      linarith
    · have : Complex.arg (w : ℂ) / Real.pi ≤ 1 / 2 := (div_le_iff₀ hπ).2 (by linarith)
      linarith
    · show Circle.exp (Real.pi * (Complex.arg (w : ℂ) / Real.pi + 1 / 2 - 1 / 2)) = w
      rw [add_sub_cancel_right, mul_div_cancel₀ _ hπ.ne', Circle.exp_arg]
  have e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)
    (Continuous.subtype_mk (by fun_prop) _)
  exact absurd (h.isOfType.genus_unique (isOfType_cylinder.of_homeomorph e)) (by norm_num)


variable {X : Type} [TopologicalSpace X] {a b c d e N : Set X}

/-- The two boundary circles may be exchanged. -/
theorem isChainNeighbourhood_swap (h : IsChainNeighbourhood a b c d e N) :
    IsChainNeighbourhood a b c e d N where
  isCurveChain := h.isCurveChain
  isRegularNeighbourhood := h.isRegularNeighbourhood
  isOfType := h.isOfType
  isSimpleClosedCurve_fst := h.isSimpleClosedCurve_snd
  isSimpleClosedCurve_snd := h.isSimpleClosedCurve_fst
  disjoint_boundary := h.disjoint_boundary.symm
  frontier_eq := h.frontier_eq.trans (union_comm _ _)

/-- The chain may be read backwards. -/
theorem isChainNeighbourhood_reverse (h : IsChainNeighbourhood a b c d e N) :
    IsChainNeighbourhood c b a d e N :=
  { h with
    isCurveChain := by
      refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
      · fin_cases i
        exacts [h.isCurveChain.isSimpleClosedCurve 2, h.isCurveChain.isSimpleClosedCurve 1,
          h.isCurveChain.isSimpleClosedCurve 0]
      · fin_cases i <;> fin_cases j <;> simp at hij
        exacts [(h.isCurveChain.crossOnce 1 2 rfl).symm, (h.isCurveChain.crossOnce 0 1 rfl).symm]
      · fin_cases i <;> fin_cases j <;> simp at hij
        exact (h.isCurveChain.disjoint 0 2 le_rfl).symm
    isRegularNeighbourhood := by
      have := h.isRegularNeighbourhood
      rwa [show a ∪ b ∪ c = c ∪ b ∪ a by ac_rfl] at this }

/-- The boundary circles miss the three curves. -/
theorem disjoint_boundary_chain (h : IsChainNeighbourhood a b c d e N) :
    Disjoint (d ∪ e) (a ∪ b ∪ c) := by
  rw [← h.frontier_eq]
  exact (disjoint_interior_frontier.mono_left h.isRegularNeighbourhood.2.1).symm

/-- **The outer curves of the chain together part the neighbourhood**, as they need not do in a
Klein bottle with two holes. -/
theorem not_isPreconnected_diff_outer (h : IsChainNeighbourhood a b c d e N) :
    ¬ IsPreconnected (interior N \ (a ∪ c)) := fun hpre => by
  obtain ⟨eN⟩ := nonempty_homeomorph_of_isOfType h.isOfType ChainModel.isOfType_base
  have hY : ∀ y : interior N, IsPlanarAt y := fun y =>
    (isPlanarAt_subtype_iff isOpen_interior).1
      (h.isRegularNeighbourhood.2.2.2.2.2 y (interior_subset y.2))
  -- the interior as an open part of the torus
  let ι : interior N → Circle × Circle := fun y => (eN ⟨y, interior_subset y.2⟩).1
  have hι : IsOpenEmbedding ι := by
    have h1 : IsEmbedding ι := IsEmbedding.subtypeVal.comp
      (eN.isEmbedding.comp (IsEmbedding.inclusion interior_subset))
    exact .of_continuous_injective_isOpenMap h1.continuous h1.injective <|
      Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)) rfl (ι := id) continuous_id injective_id hY
        isPlanarAt_circle_prod_circle h1.continuous h1.injective
  have hsub : ∀ x ∈ a ∪ b ∪ c, x ∈ interior N := h.isRegularNeighbourhood.2.1
  have hcurve : ∀ s : Set X, IsSimpleClosedCurve s → s ⊆ a ∪ b ∪ c →
      IsSimpleClosedCurve (Subtype.val ⁻¹' s : Set (interior N)) := by
    rintro _ ⟨γ, hγ, rfl⟩ hs
    refine ⟨fun z => ⟨γ z, hsub _ (hs (mem_range_self z))⟩, hγ.codRestrict _ _, ?_⟩
    ext y
    simp [Subtype.ext_iff]
  have himage : ∀ s : Set (interior N), IsSimpleClosedCurve s → IsSimpleClosedCurve (ι '' s) := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨ι ∘ γ, hι.isEmbedding.comp hγ, range_comp ι γ⟩
  have ha := hcurve a (h.isCurveChain.isSimpleClosedCurve 0) fun x hx => Or.inl (Or.inl hx)
  have hb := hcurve b (h.isCurveChain.isSimpleClosedCurve 1) fun x hx => Or.inl (Or.inr hx)
  have hc := hcurve c (h.isCurveChain.isSimpleClosedCurve 2) fun x hx => Or.inr hx
  have hac : Disjoint a c := h.isCurveChain.disjoint 0 2 le_rfl
  -- the first curve does not part the torus, so the torus without it lies in a sphere
  have hA : ¬ BoundsDisk (ι '' (Subtype.val ⁻¹' a)) := fun hd => by
    have hcross := ((crossOnce_preimage_iff isOpen_interior.isOpenEmbedding_subtypeVal
      (by rw [Subtype.range_coe]; exact fun x hx => hsub x (Or.inl (Or.inl hx.1)))).2
        (h.isCurveChain.crossOnce 0 1 rfl)).image hι
    refine hd.not_isPreconnected_compl_torus (isPreconnected_compl_of_crossOnce (fun p => ?_)
      (himage _ ha) (himage _ hb) hcross)
    obtain ⟨e, he⟩ := isPlanarAt_circle_prod_circle p
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
      by simpa using he⟩
  obtain ⟨e, he⟩ := (himage _ ha).exists_homeomorph_image_torus hA
  obtain ⟨g, hg⟩ := exists_isEmbedding_compl_meridian
  have hK : ∀ y : {y : interior N | y.1 ∉ a}, e.symm (ι y.1) ∈ {p : Circle × Circle | p.2 = 1}ᶜ :=
    fun y hy => by
      have h1 : ι y.1 ∈ ι '' (Subtype.val ⁻¹' a) := he ▸ ⟨_, hy, e.apply_symm_apply _⟩
      exact y.2 ((hι.injective.mem_set_image).1 h1)
  have := hι.isEmbedding.t2Space
  refine not_isEmbedding_sphere_of_isPreconnected_diff hY (K := {y : interior N | y.1 ∉ a})
    ha.isCompact.isClosed.isOpen_compl hc (fun y hy hya => disjoint_left.1 hac hya hy) ?_
    (fun y => g ⟨e.symm (ι y.1), hK y⟩) ?_
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert hpre using 1
    ext x
    constructor
    · rintro ⟨y, ⟨hya, hyc⟩, rfl⟩
      exact ⟨y.2, fun hx => hx.elim hya hyc⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, ⟨fun hxa => hn (Or.inl hxa), fun hxc => hn (Or.inr hxc)⟩, rfl⟩
  · exact hg.comp ((e.symm.isEmbedding.comp (hι.isEmbedding.comp IsEmbedding.subtypeVal)).codRestrict
      _ hK)

/-- The two boundary circles are different. -/
theorem not_isChainNeighbourhood_self : ¬ IsChainNeighbourhood a b c d d N := fun h => by
  obtain ⟨γ, -, hγ⟩ := h.isSimpleClosedCurve_fst
  exact Set.disjoint_left.1 h.disjoint_boundary (hγ ▸ Set.mem_range_self 1)
    (hγ ▸ Set.mem_range_self 1)

end Chain

end Surface.WajnrybSanity
