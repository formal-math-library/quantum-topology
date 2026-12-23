import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Verma
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Weights
import Mathlib.Data.Finsupp.Interval

/-!
# The pairing on the half of a quantum group is nondegenerate

For `q` not a root of unity and any Cartan datum. By induction on the degree `ν` an element of the
radical is killed by all skew derivations; it is then a singular vector of the Verma module of
weight zero, where the Casimir operator only uses lower degrees. Its eigenvalue shows that `ν` has
positive norm, and in such degrees the element vanishes.

## Main statements

* `Canon.QuantumGroup.isNondegenerateAt`: the pairing is nondegenerate in every degree.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

namespace Verma

variable {l : I → ℤ}

lemma vermaE_mem {μ : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q μ) (i : I) :
    vermaE D q l i y ∈ Pos.degreePart D q (μ - single i 1) := by
  rw [vermaE_apply, Pos.twist_of_mem (Pos.leftDeriv_mem hy i)]
  exact Submodule.smul_mem _ _ (sub_mem
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Pos.leftDeriv_mem hy i)))
    (Submodule.smul_mem _ _ (Pos.rightDeriv_mem hy i)))

/-- An element of `U⁺` of degree `η` lowers the degree by `η`. -/
lemma posHom_smul_mk {μ η : I →₀ ℤ} {x y : Pos D q} (hx : x ∈ Pos.degreePart D q η)
    (hy : y ∈ Pos.degreePart D q μ) :
    (mk D q l).symm (posHom D q x • mk D q l y) ∈ Pos.degreePart D q (μ - η) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simpa using hy
    | cons i w ih =>
      obtain ⟨z, hz⟩ := (mk D q l).surjective
        (posHom D q (w.map (theta D q)).prod • mk D q l y)
      rw [← hz, LinearEquiv.symm_apply_apply] at ih
      rw [List.map_cons, List.prod_cons, map_mul, posHom_theta, mul_smul, ← hz, E_smul,
        LinearEquiv.symm_apply_apply, Pos.wordDegree_cons, add_comm (single i 1), ← sub_sub]
      exact vermaE_mem ih i
  | zero => simp
  | add a b _ _ ha hb => simpa [add_smul] using add_mem ha hb
  | smul c a _ ha => simpa [smul_assoc] using Submodule.smul_mem _ c ha

lemma posHom_smul_mk_eq_zero {μ η : I →₀ ℤ} {x y : Pos D q} (hx : x ∈ Pos.degreePart D q η)
    (hy : y ∈ Pos.degreePart D q μ) (h : ¬η ≤ μ) : posHom D q x • mk D q l y = 0 := by
  have h' := posHom_smul_mk (l := l) hx hy
  rwa [Pos.degreePart_eq_bot (by simpa using h), Submodule.mem_bot,
    LinearEquiv.map_eq_zero_iff] at h'

lemma isPositivelyBounded : IsPositivelyBounded D q (Verma D q l) := by
  classical
  intro v
  induction mem_iSup_image v using Submodule.iSup_induction' with
  | mem μ v hv =>
    obtain ⟨y, hy, rfl⟩ := hv
    refine (Set.finite_Icc 0 μ).subset ?_
    rintro η ⟨x, hx, hne⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      rw [Pos.degreePart_eq_bot h, Submodule.mem_bot] at hx
      simp [hx] at hne
    · by_contra h
      exact hne (posHom_smul_mk_eq_zero hx hy h)
  | zero => simp
  | add a b _ _ ha hb =>
    refine (ha.union hb).subset fun η hη => ?_
    obtain ⟨x, hx, hne⟩ := hη
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hc
    exact hne (by rw [smul_add, hc.1 x hx, hc.2 x hx, add_zero])

/-- The elements without constant term form a submodule of the Verma module of weight zero. -/
lemma counit_vermaE (i : I) (y : Pos D q) : Pos.counit D q (vermaE D q 0 i y) = 0 := by
  simp [vermaE_apply, Pos.counit_rightDeriv]

/-- An element of `U⁺` of degree `μ ≠ 0` kills the part of degree `μ` in weight zero. -/
lemma posHom_smul_mk_eq_zero_of_eq {μ : I →₀ ℤ} {x y : Pos D q}
    (hx : x ∈ Pos.degreePart D q μ) (hy : y ∈ Pos.degreePart D q μ) (h0 : μ ≠ 0) :
    posHom D q x • mk D q 0 y = 0 := by
  have hc : Pos.counit D q ((mk D q 0).symm (posHom D q x • mk D q 0 y)) = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl, rfl⟩ := hx
      cases w with
      | nil => simp at h0
      | cons i w =>
        obtain ⟨z, hz⟩ := (mk D q 0).surjective
          (posHom D q (w.map (theta D q)).prod • mk D q 0 y)
        rw [List.map_cons, List.prod_cons, map_mul, posHom_theta, mul_smul, ← hz, E_smul,
          LinearEquiv.symm_apply_apply, counit_vermaE]
    | zero => simp
    | add a b _ _ ha hb => simp [add_smul, ha, hb]
    | smul c a _ ha => simp [smul_assoc, ha]
  have h := posHom_smul_mk (l := 0) hx hy
  rw [sub_self, Pos.degreePart_zero, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc'⟩ := h
  rw [← hc'] at hc
  simp only [map_smul, map_one, smul_eq_mul, mul_one] at hc
  rw [← LinearEquiv.map_eq_zero_iff (mk D q 0).symm, ← hc', hc, zero_smul]

end Verma

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq

/-- When the pairing is nondegenerate below `ν`, the Casimir operator acts on the parts of degree
at most `ν` of the Verma module of weight zero by the level exponent. -/
lemma casimir_mk {ν : I →₀ ℤ} (hν : ∀ i, ν ≠ single i 1)
    (hN : ∀ η, η ≤ ν → η ≠ ν → Pos.IsNondegenerateAt D q η) (w : List I)
    (hw : Pos.wordDegree w ≤ ν) :
    casimir Verma.isPositivelyBounded (Verma.mk D q 0 (w.map (theta D q)).prod) =
      ((q ^ (-D.levelExponent 0 (Pos.wordDegree w)) : kˣ) : k) •
        Verma.mk D q 0 (w.map (theta D q)).prod := by
  induction w with
  | nil =>
    simp [casimir_eq_self _ Verma.mk_one_mem_weightSpace Verma.E_smul_mk_one]
  | cons j w ih =>
    rw [Pos.wordDegree_cons] at hw
    have hw' : Pos.wordDegree w ≤ ν :=
      le_trans (le_add_of_nonneg_left (single_nonneg.2 zero_le_one)) hw
    have hy := Pos.word_mem_degreePart (D := D) (q := q) w
    have hjy := Pos.mul_mem_degreePart (Pos.theta_mem_degreePart j) hy
    rw [List.map_cons, List.prod_cons, ← Verma.F_smul,
      casimir_F hq _ (Verma.mk_mem_weightSpace hy) j, ih hw', smul_algebra_smul, smul_smul,
      ← Units.val_mul, ← zpow_add, Pos.wordDegree_cons, add_comm (single j 1),
      D.levelExponent_add, D.levelExponent_single, neg_add, add_comm]
    intro η
    rw [Verma.F_smul]
    by_cases hle : η ≤ Pos.wordDegree w
    · rcases eq_or_ne (η + single j 1) ν with he | he
      · have hwη : η = Pos.wordDegree w := by
          refine le_antisymm hle fun i => ?_
          have h1 := hw i
          rw [← he] at h1
          simp only [coe_add, Pi.add_apply] at h1
          omega
        subst hwη
        have h0 : Pos.wordDegree w ≠ 0 := fun h => hν j (by rw [← he, h, zero_add])
        refine .inr ⟨fun x hx => Verma.posHom_smul_mk_eq_zero_of_eq hx hy h0, fun x hx => ⟨?_, ?_⟩⟩
        · exact Verma.posHom_smul_mk_eq_zero hx hy fun h => by simpa using h j
        · rw [add_comm] at hx
          refine Verma.posHom_smul_mk_eq_zero_of_eq hx hjy fun h => ?_
          have h1 := DFunLike.congr_fun h j
          have h2 := Pos.wordDegree_nonneg w j
          simp only [coe_add, Pi.add_apply, single_eq_same, coe_zero, Pi.zero_apply] at h1 h2
          omega
      · refine .inl ⟨hN η (hle.trans hw') fun h => ?_, hN _ (fun i => ?_) he⟩
        · have h1 := hle j
          have h2 := hw j
          simp only [h, coe_add, Pi.add_apply, single_eq_same] at h1 h2
          omega
        · have h1 := hle i
          have h2 := hw i
          simp only [coe_add, Pi.add_apply] at h1 h2 ⊢
          omega
    · refine .inr ⟨fun x hx => Verma.posHom_smul_mk_eq_zero hx hy hle, fun x hx => ⟨?_, ?_⟩⟩
      · exact Verma.posHom_smul_mk_eq_zero hx hy fun h =>
          hle (le_trans (le_add_of_nonneg_right (single_nonneg.2 zero_le_one)) h)
      · exact Verma.posHom_smul_mk_eq_zero hx hjy fun h => hle fun i => by
          have h1 := h i
          simp only [coe_add, Pi.add_apply] at h1
          omega

/-- The pairing on the half is nondegenerate in every degree. -/
theorem isNondegenerateAt (ν : I →₀ ℤ) : Pos.IsNondegenerateAt D q ν := by
  classical
  induction hn : (ν.sum fun _ n => n).toNat using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
  by_cases hν : 0 ≤ ν
  swap
  · exact Pos.isNondegenerateAt_of_not_nonneg hν
  rcases eq_or_ne ν 0 with rfl | h0
  · exact Pos.isNondegenerateAt_zero
  have hN : ∀ η, η ≤ ν → η ≠ ν → Pos.IsNondegenerateAt D q η := fun η hle hne => by
    by_cases hη : 0 ≤ η
    swap
    · exact Pos.isNondegenerateAt_of_not_nonneg hη
    refine ih _ ?_ η rfl
    obtain ⟨j, hj⟩ : ∃ j, η j ≠ ν j := by
      by_contra! h
      exact hne (Finsupp.ext h)
    have hsub : η.support ⊆ ν.support := fun i hi => by
      rw [mem_support_iff] at hi ⊢
      have := hle i
      have := hη i
      simp at *
      omega
    have hlt : (η.sum fun _ n => n) < ν.sum fun _ n => n := by
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_subset hsub fun i _ hi => by simpa using hi]
      refine Finset.sum_lt_sum (fun i _ => hle i) ⟨j, ?_, lt_of_le_of_ne (hle j) hj⟩
      rw [mem_support_iff]
      have := hle j
      have := hη j
      simp at *
      omega
    have : 0 ≤ η.sum fun _ n => n := Finset.sum_nonneg fun i _ => hη i
    omega
  intro x hx hrad
  have hd : ∀ i, Pos.leftDeriv D q i x = 0 ∧ Pos.rightDeriv D q i x = 0 := fun i =>
    Pos.deriv_eq_zero_of_pairing_eq_zero (hN _ (by simp) fun h => by simp at h) hx hrad
  by_contra hne
  by_cases hs : ∃ i, ν = single i 1
  · obtain ⟨i, rfl⟩ := hs
    rw [Pos.degreePart_single, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    have := (hd i).1
    simp [Pos.leftDeriv_theta] at this
    simp [this] at hne
  simp only [not_exists] at hs
  have hlevel : D.levelExponent 0 ν = 0 := by
    have hE : ∀ i, (E i : QuantumGroup D.rootLattice q) • Verma.mk D q 0 x = 0 := fun i => by
      simp [Verma.E_smul, vermaE_apply, (hd i).1, (hd i).2]
    have e : casimir Verma.isPositivelyBounded (Verma.mk D q 0 x) =
        ((q ^ (-D.levelExponent 0 ν) : kˣ) : k) • Verma.mk D q 0 x := by
      clear hrad hd hne hE
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, rfl, rfl⟩ := hy
        exact casimir_mk hq hs hN w le_rfl
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, ha, hb, smul_add]
      | smul c a _ ha => rw [map_smul, map_smul, ha, smul_comm]
    rw [casimir_eq_self _ (Verma.mk_mem_weightSpace hx) hE, eq_comm, ← sub_eq_zero,
      ← map_smul, ← map_sub, LinearEquiv.map_eq_zero_iff] at e
    have e' : (((q ^ (-D.levelExponent 0 ν) : kˣ) : k) - 1) • x = 0 := by
      rw [sub_smul, one_smul]; exact e
    have h1 := (smul_eq_zero.1 e').resolve_right hne
    rw [sub_eq_zero, Units.val_eq_one] at h1
    by_contra hl
    rcases Int.natAbs_eq (D.levelExponent 0 ν) with h | h <;>
      rw [h] at h1 <;> simp only [zpow_neg, inv_eq_one, neg_neg, zpow_natCast] at h1 <;>
      exact hq _ (Int.natAbs_pos.2 hl) h1
  have hpos : 0 < D.form ν ν := by
    have := D.weightPairing_pos (μ := D.weylVector)
        (fun i => by simp [CartanDatum.weylVector]) hν h0
    simp only [CartanDatum.levelExponent, zero_add] at hlevel
    omega
  exact hne (Pos.eq_zero_of_form_pos hq hx hpos (fun i => (hd i).1) fun i => (hd i).2)

end Canon.QuantumGroup

end
