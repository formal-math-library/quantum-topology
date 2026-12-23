import Canon.Other.Proofs.Algebra.CompletedQuasiHopf
import Canon.Other.Proofs.Lemmas.Algebra.CompletedPowerMap
import Canon.Other.Proofs.Lemmas.Algebra.NilpotentSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series
import Canon.Other.Proofs.Lemmas.QuantumGroup.FormalModuleBraided
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.Module
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix
import Mathlib.RingTheory.Congruence.Hom

/-!
# Transport of structure along an isomorphism of the quantum group

An isomorphism of `U_ℏ` with `A[[ℏ]]` identifies the relations in every completed tensor power with
the kernel of its power. So one which exchanges comultiplications and counits shows that these
respect the relations, and one which also exchanges R-matrices carries the axioms back to the
symbols.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

universe u

variable {I : Type} {k : Type u} [CommRing k] [Algebra ℚ k]
  {a : I → I → ℤ} {d : I → kˣ} {A : Type*} [Ring A] [Algebra k A]

variable {e : FormalQuantumGroup a d ≃ₐ[k] PowerSeries A}
  (he : ∀ u, e (mk a d u) = HAdic.extend (symbolMap e) u)

include he in
/-- Every series is a value of the map given on the symbols. -/
theorem extend_symbolMap_surjective : Function.Surjective (HAdic.extend (symbolMap e)) := by
  intro v
  obtain ⟨u, hu⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) (e.symm v)
  refine ⟨u, (he u).symm.trans ?_⟩
  rw [show mk a d u = e.symm v from hu, AlgEquiv.apply_symm_apply]

include he in
/-- The relators are killed. -/
theorem extend_symbolMap_rel {r : PowerSeries (Free I k)} (hr : Rel d a r) :
    HAdic.extend (symbolMap e) r = 0 := by
  rw [← he, show mk a d r = 0 from ?_, map_zero]
  rw [← map_zero (mk a d), mk_eq_mk_iff, sub_zero]
  exact HAdic.subset_closedSpan _ hr

include he in
/-- The relations in the completed tensor powers of the symbols are the kernel of the power of the
isomorphism. -/
theorem extend_powerMap_eq_zero_iff {n : ℕ} {x : PowerSeries (⨂[k] _ : Fin n, Free I k)} :
    HAdic.extend (powerMap (symbolMap e) n) x = 0 ↔ x ∈ relationIdeal d a n := by
  refine ⟨fun hx ↦ (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_, fun hx ↦
    HAdic.extend_powerMap_eq_zero (S := {r | Rel d a r}) _
      (fun _ hr ↦ extend_symbolMap_rel he hr) hx⟩
  set J := TwoSidedIdeal.span ({y : PowerSeries (⨂[k] _ : Fin n, Free I k) |
    ∃ (i : Fin n) (r : _), Rel d a r ∧ legSeries i r = y} ∪ {X ^ N})
  let Q := J.ringCon.Quotient
  let π : PowerSeries (⨂[k] _ : Fin n, Free I k) →ₐ[k] Q := J.ringCon.mkₐ k
  have hπ : ∀ y ∈ J, π y = 0 := fun y hy ↦
    (J.ringCon.eq.2 ((TwoSidedIdeal.rel_iff J y 0).2 (by simpa using hy))).trans (map_zero π)
  have hXN : π X ^ N = 0 := by
    rw [← map_pow]
    exact hπ _ (TwoSidedIdeal.subset_span (Or.inr rfl))
  -- The quantum group acts in each leg of the quotient.
  have hle : ∀ i, (definingIdeal a d).ringCon ≤ RingCon.ker (π.comp (legSeries i)).toRingHom := by
    intro i u v huv
    have hmem : u - v ∈ TwoSidedIdeal.span ({z | Rel d a z} ∪ {X ^ N}) :=
      (TwoSidedIdeal.mem_iInf _).1 ((TwoSidedIdeal.rel_iff _ u v).1 huv) N
    change π (legSeries i u) = π (legSeries i v)
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    change (π.comp (legSeries i)).toRingHom (u - v) = 0
    refine (TwoSidedIdeal.mem_ker _).1 (TwoSidedIdeal.span_le.2 (fun z hz ↦ ?_) hmem :
      u - v ∈ TwoSidedIdeal.ker (π.comp (legSeries i)).toRingHom)
    refine (TwoSidedIdeal.mem_ker _).2 ?_
    rcases hz with hz | rfl
    · exact hπ _ (TwoSidedIdeal.subset_span (Or.inl ⟨i, z, hz, rfl⟩))
    · refine (congrArg π ?_).trans (hπ _ (TwoSidedIdeal.subset_span (Or.inr rfl)))
      rw [map_pow]
      refine congrArg (· ^ N) ?_
      simp [legSeries, mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply]
  let f (i : Fin n) : FormalQuantumGroup a d →ₐ[k] Q :=
    (definingIdeal a d).ringCon.liftₐ (π.comp (legSeries i)) (hle i)
  have hf : ∀ i u, f i (mk a d u) = π (legSeries i u) := fun _ _ ↦ rfl
  let β (i : Fin n) : A →ₐ[k] Q := (f i).comp (e.symm.toAlgHom.comp (constSeries k A))
  have hβ : ∀ i j, i ≠ j → ∀ y z, Commute (β i y) (β j z) := by
    intro i j hij y z
    obtain ⟨u, hu⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon)
      (e.symm (constSeries k A y))
    obtain ⟨v, hv⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon)
      (e.symm (constSeries k A z))
    simp only [β, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hu, ← hv]
    refine (Commute.map (HAdic.commute_of_coeff fun p q ↦ ?_) π : Commute (π (legSeries i u))
      (π (legSeries j v)))
    simp only [legSeries, mapAlgHom_apply, coeff_map]
    exact commute_singleAlgHom hij _ _
  let E : PowerSeries (⨂[k] _ : Fin n, A) →ₐ[k] Q :=
    nilpotentEval (tensorPowerLift β hβ) (π X)
      (fun b ↦ by
        refine (commute_tensorPowerLift _ _ (fun i y ↦ ?_) b).symm
        obtain ⟨u, hu⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon)
          (e.symm (constSeries k A y))
        simp only [β, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hu]
        exact (PowerSeries.commute_X (legSeries i u)).map π) hXN
  have hsymmX : e.symm X = mk a d X := by
    rw [AlgEquiv.symm_apply_eq, he, HAdic.extend_X]
  have hEleg : ∀ i w, E (legSeries i w) = f i (e.symm w) := fun i ↦ DFunLike.congr_fun
    (algHom_ext_of_nilpotent (ψ := E.comp (legSeries i))
      (ψ' := (f i).comp e.symm.toAlgHom) (N := N)
      (by
        rw [AlgHom.comp_apply, show legSeries (k := k) (A := A) i X = X from map_X _,
          nilpotentEval_X, hXN])
      (fun y ↦ by
        simp only [AlgHom.comp_apply, legSeries, mapAlgHom_apply, map_C]
        exact (nilpotentEval_C _).trans (tensorPowerLift_single _ _ i y))
      (by
        rw [AlgHom.comp_apply, show legSeries (k := k) (A := A) i X = X from map_X _,
          nilpotentEval_X]
        change π X = f i (e.symm X)
        rw [hsymmX, hf, show legSeries (k := k) (A := Free I k) i X = X from map_X _]))
  have hEπ : E.comp (HAdic.extend (powerMap (symbolMap e) n)) = π := by
    refine algHom_ext_of_nilpotent (N := N) ?_ (fun y ↦ ?_) ?_
    · rw [AlgHom.comp_apply, HAdic.extend_X, nilpotentEval_X, hXN]
    · rw [AlgHom.comp_apply, HAdic.extend_apply_C]
      refine DFunLike.congr_fun (PiTensorProduct.algHom_ext (f := E.comp (powerMap (symbolMap e) n))
        (g := π.comp (constSeries k _)) fun i ↦ AlgHom.ext fun x ↦ ?_) y
      simp only [AlgHom.comp_apply, powerMap, tensorPowerLift_single]
      change E (legSeries i (symbolMap e x)) = π (C _)
      rw [hEleg, symbolMap]
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
      rw [hf]
      exact congrArg π (by simp [legSeries, mapAlgHom_apply, constSeries])
    · rw [AlgHom.comp_apply, HAdic.extend_X, nilpotentEval_X]
  have := DFunLike.congr_fun hEπ x
  rw [AlgHom.comp_apply, hx, map_zero] at this
  simpa [TwoSidedIdeal.rel_iff] using J.ringCon.eq.1 (this.symm.trans (map_zero π).symm)

include he in
/-- Congruence modulo the relations is equality of the images. -/
theorem sub_mem_relationIdeal_iff {n : ℕ} {u v : PowerSeries (⨂[k] _ : Fin n, Free I k)} :
    u - v ∈ relationIdeal d a n ↔
      HAdic.extend (powerMap (symbolMap e) n) u = HAdic.extend (powerMap (symbolMap e) n) v := by
  rw [← extend_powerMap_eq_zero_iff he, map_sub, sub_eq_zero]

include he in
/-- An isomorphism exchanging comultiplications and counits shows that those of the symbols
respect the relations. -/
theorem isCompatible_of_iso {Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)} {ε : A →ₐ[k]
    PowerSeries k}
    (hΔ : PreservesComul d (symbolMap e) Δ) (hε : PreservesCounit (symbolMap e) ε) :
    IsCompatible a d :=
  ⟨fun x hx ↦ (extend_powerMap_eq_zero_iff he).1 (by
      rw [hΔ, extend_symbolMap_rel he hx, map_zero]),
    fun x hx ↦ by rw [← hε, extend_symbolMap_rel he hx, map_zero]⟩

variable {Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)} {s : Free I k →ₐ[k] PowerSeries A}

/-- A map preserving comultiplications preserves them in the first of two legs. -/
theorem extend_powerMap_comulFirst (hΔ : PreservesComul d s Δ)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    HAdic.extend (powerMap s 3) (HAdic.extend (comulFirst (comul d)) u) =
      HAdic.extend (comulFirst Δ) (HAdic.extend (powerMap s 2) u) :=
  HAdic.extend_powerMap_comulFirst s (fun x ↦ by simpa only [HAdic.extend_apply_C] using hΔ (C x)) u

/-- A map preserving comultiplications preserves them in the second of two legs. -/
theorem extend_powerMap_comulSecond (hΔ : PreservesComul d s Δ)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    HAdic.extend (powerMap s 3) (HAdic.extend (comulSecond (comul d)) u) =
      HAdic.extend (comulSecond Δ) (HAdic.extend (powerMap s 2) u) :=
  HAdic.extend_powerMap_comulSecond s (fun x ↦ by simpa only [HAdic.extend_apply_C] using hΔ (C x))
    u

include he in
/-- Every series in several legs is a value of the power of the isomorphism. -/
theorem extend_powerMap_surjective (n : ℕ) :
    Function.Surjective (HAdic.extend (powerMap (symbolMap e) n)) := by
  set Φ := HAdic.extend (powerMap (symbolMap e) n)
  have hC : ∀ b, ∃ p, Φ p = C b := by
    intro b
    induction b using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      suffices ∀ g : Fin n → A, ∃ p, Φ p = C (PiTensorProduct.tprod k g) by
        obtain ⟨p, hp⟩ := this f
        exact ⟨r • p, by rw [map_smul, hp]; exact (map_smul (constSeries k _) r _).symm⟩
      intro g
      have hg : PiTensorProduct.tprod k g = (List.ofFn fun i ↦
          PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i (g i)).prod := by
        have h := DFunLike.congr_fun (show tensorPowerLift
            (fun i ↦ PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i)
            (fun i j h ↦ commute_singleAlgHom h) = AlgHom.id k _ from
          PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun y ↦ by
            rw [AlgHom.comp_apply, tensorPowerLift_single]; rfl)
          (PiTensorProduct.tprod k g)
        simpa [-PiTensorProduct.singleAlgHom_apply, tensorPowerLift] using h.symm
      choose p hp using fun i ↦ extend_symbolMap_surjective he (C (g i))
      refine ⟨(List.ofFn fun i ↦ legSeries i (p i)).prod, ?_⟩
      rw [hg, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      congr 2
      funext i
      simp only [Function.comp_apply, Φ]
      rw [HAdic.extend_powerMap_legSeries, hp, legSeries_C_apply]
    | add x y hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by rw [map_add, hp, hq, map_add]⟩
  choose g hg using hC
  intro u
  refine ⟨PowerSeries.mk (R := ⨂[k] _ : Fin n, Free I k) fun m ↦
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff q.2
      (g (PowerSeries.coeff q.1 u)), ?_⟩
  refine PowerSeries.ext fun m ↦ ?_
  rw [HAdic.coeff_extend]
  simp only [coeff_mk, map_sum, Finset.sum_sigma']
  have hg' : ∀ b j, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j,
      coeff q.2 (powerMap (symbolMap e) n (coeff q.1 (g b))) = if j = 0 then b else 0 :=
    fun b j ↦ by rw [← HAdic.coeff_extend]; exact (congrArg (coeff j) (hg b)).trans (coeff_C j b)
  trans ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, if p.2 = 0 then coeff p.1 u else 0
  · simp only [← hg', Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨_, j⟩, ⟨i, l⟩⟩ ↦ ⟨(i, l + j), (l, j)⟩)
      (fun ⟨⟨i, _⟩, ⟨l, j⟩⟩ ↦ ⟨(i + l, j), (i, l)⟩) <;>
      aesop (add simp [add_assoc])
  · rw [Finset.sum_eq_single (m, 0)]
    · simp
    · intro p hp hne
      exact if_neg fun h ↦
        hne (Prod.ext (by simpa [h] using Finset.HasAntidiagonal.mem_antidiagonal.1 hp) h)
    · simp

include he in
/-- An isomorphism exchanging comultiplications and R-matrices carries the axioms of a universal
R-matrix back to the symbols. -/
theorem isUniversalRMatrix_of_iso (hΔ : PreservesComul d (symbolMap e) Δ)
    {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hR : HAdic.IsUniversalRMatrix (fun _ ↦ ⊥) Δ
      (HAdic.extend (powerMap (symbolMap e) 2) R)) :
    HAdic.IsUniversalRMatrix (relationIdeal d a) (comul d) R := by
  have hsub : ∀ {n} {x y : PowerSeries (⨂[k] _ : Fin n, A)},
      x - y ∈ (⊥ : TwoSidedIdeal _) → x = y :=
    fun {n x y} h ↦ sub_eq_zero.1 ((TwoSidedIdeal.mem_bot _).1 h)
  obtain ⟨R', h₁, h₂⟩ := hR.isUnit
  obtain ⟨R'', rfl⟩ := extend_powerMap_surjective he 2 R'
  refine ⟨⟨R'', ?_, ?_⟩, fun x ↦ ?_, ?_, ?_⟩ <;> rw [sub_mem_relationIdeal_iff he]
  · rw [map_mul, map_one, hsub h₁]
  · rw [map_mul, map_one, hsub h₂]
  · have hC : HAdic.extend (powerMap (symbolMap e) 2) (comul d x) =
        HAdic.extend Δ (symbolMap e x) := by
      simpa only [HAdic.extend_apply_C] using hΔ (C x)
    rw [map_mul, map_mul, HAdic.flip, HAdic.extend_powerMap_placeLegs, hC, ← HAdic.extend_map_left]
    set P := HAdic.extend (powerMap (symbolMap e) 2) R
    set Q := HAdic.extend (powerMap (symbolMap e) 2) R''
    have key : ∀ y, (mapAlgHom (placeLegs ⟨![1, 0], by decide⟩)).comp Δ y = P * Δ y * Q :=
      fun y ↦ by
        rw [← hsub (hR.flip_comul_mul y), mul_assoc, hsub h₁, mul_one]
        rfl
    rw [HAdic.extend_conj Δ _ P Q key, mul_assoc, hsub h₂, mul_one]
  · rw [map_mul, extend_powerMap_comulFirst hΔ, HAdic.leg13, HAdic.leg23,
      HAdic.extend_powerMap_placeLegs, HAdic.extend_powerMap_placeLegs]
    exact hsub hR.comul_first
  · rw [map_mul, extend_powerMap_comulSecond hΔ, HAdic.leg13, HAdic.leg12,
      HAdic.extend_powerMap_placeLegs, HAdic.extend_powerMap_placeLegs]
    exact hsub hR.comul_second

end Canon.FormalQuantumGroup

end
