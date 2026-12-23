import Canon.Other.Proofs.Lemmas.HopfAlgebra.ModuleTrace
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedConnected
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AdInvariant.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadValueColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.OverturnedStates
import Canon.Other.Proofs.QuantumInvariant.Hennings.Basic
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# The weighted colouring sum as an evaluation by an ad-invariant functional

A closed diagram labelled by its components has, turned over, states that close one circle of each
label. So its morphism in coloured modules is the sum over these states of the products of traces,
and the sum over colourings by simple modules weighted by dimensions is the evaluation by the
functional whose circle value is that combination of traces.

## Main results

* `Canon.SlicedTangle.IsComponentLabelled.exists_circleWords`
* `Canon.SlicedTangle.IsComponentLabelled.pow_mul_sum_eval`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon

open SlicedTangle BeadCalculus FinDimModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v)

/-- A change of colours keeps the evaluation by an ad-invariant functional. -/
theorem adInvariantEvaluation_colourStrands {κ κ' : Type} {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ)
    (f : κ → κ') (d : SlicedTangle κ (NoCoupon κ) [] []) :
    adInvariantEvaluation hv χ hχ (d.colourStrands f : SlicedTangle κ' (NoCoupon κ') [] []) =
      adInvariantEvaluation hv χ hχ d := by
  rw [← value_eq_adInvariantEvaluation hv hχ, ← value_eq_adInvariantEvaluation hv hχ]
  exact value_colourStrands hv _ f _ _ _

namespace SlicedTangle.IsComponentLabelled

variable {m : ℕ} {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}

/-- The circles closed by the states of a diagram labelled by its components are one of each
label. -/
theorem exists_circleEquiv (hd : d.IsComponentLabelled) {L : NamedLine} {π : ℕ → ℕ}
    {C : List (Fin m)} {S : List (BeadState k H × List H)}
    (hS : IsOverturnedStates hv d.slices d.isPath L π C S) :
    ∃ e : Fin C.length ≃ Fin m, ∀ j, e j = C.get j := by
  have hL : L = [] := List.map_eq_nil_iff.1 hS.dirs
  have hsurj : Function.Surjective C.get := fun i => by
    obtain ⟨x, hx, a, ha, rfl⟩ := hd.2 i
    obtain h | h := hS.covers x hx a ha
    · exact List.mem_iff_get.1 h
    · simp at h
  refine ⟨Equiv.ofBijective C.get ⟨fun i j hij => ?_, hsurj⟩, fun _ => rfl⟩
  let cs : List (Fin m × Fin C.length) := (List.finRange C.length).map fun j => (C.get j, j)
  obtain ⟨v, hp, hrec, hocc⟩ := hS.lifts (Prod.fst : Fin m × Fin C.length → Fin m)
    (fun _ => (C.get i, i)) cs (by simp [hL])
    (by simp [cs, List.map_map, Function.comp_def]) (by simp [hL])
  rw [hL] at hp
  obtain ⟨x, hx, a, ha, e⟩ := hocc (C.get i, i) (by simp [cs])
  obtain ⟨y, hy, b, hb, e'⟩ := hocc (C.get j, j) (by simp [cs])
  have h := hd.colourConnected Prod.fst v hp hrec x hx a ha y hy b hb (by rw [e, e']; exact hij)
  rw [e, e'] at h
  exact (Prod.ext_iff.1 h).2

/-- The morphism of a diagram labelled by its components, coloured by modules, and the value of the
diagram turned over are sums over the same states: the products over the labels of the traces,
respectively of the functional, of one word for each label. -/
theorem exists_circleWords (hd : d.IsComponentLabelled) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    ∃ S : List (k × (Fin m → H)),
      (∀ X : Fin m → FinDimModule k H, ((d.eval X (noCouponMap _)).hom.hom.hom (1 : k) : k) =
        (S.map fun s => s.1 * ∏ i, moduleTrace (X i) (s.2 i)).sum) ∧
      ∀ μ : H →ₗ[k] k, value hv μ (overturnWord d.slices) [] ⟨_root_.id, fun _ => 1, 1⟩ =
        (S.map fun s => s.1 * ∏ i, μ (s.2 i)).sum := by
  obtain hm | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty (Fin m)
  · have hd₀ : d.slices = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => by
      obtain ⟨l, g, r⟩ := x
      cases g with
      | coupon box => exact nomatch box
      | crossing a b o => exact hm.elim a.1
      | cup a => exact hm.elim a.1
      | cap a => exact hm.elim a.1
    obtain ⟨w, hw⟩ := d
    subst hd₀
    exact ⟨[(1, fun _ => 0)], fun X => by simp; rfl, fun μ => by simp [overturnWord, value]⟩
  obtain ⟨L, π, C, S, hS, -, -⟩ := exists_overturnedStates hv d.slices d.isPath
    (StrandTrace.initial ([] : List (TangleEnd (Fin m))))
  obtain rfl : L = [] := List.map_eq_nil_iff.1 hS.dirs
  obtain ⟨e, he⟩ := hd.exists_circleEquiv hv hS
  let word : List H → Fin m → H := fun us i => us.getD (e.symm i) 0
  have key : ∀ (φ : Fin m → H → k) (us : List H), us.length = C.length →
      (List.zipWith φ C us).prod = ∏ i, φ i (word us i) := fun φ us hus => by
    have hzip : List.zipWith φ C us =
        List.ofFn fun j : Fin C.length => φ (C.get j) (us.getD j 0) := by
      refine List.ext_getElem (by simp [hus]) fun n h₁ h₂ => ?_
      simp only [List.getElem_zipWith, List.getElem_ofFn]
      simp [List.getD, List.getElem?_eq_getElem (show n < us.length by simp [hus] at h₁; omega)]
    rw [hzip, List.prod_ofFn]
    exact Fintype.prod_equiv e _ _ fun j => by simp only [word, e.symm_apply_apply]; rw [← he]
  refine ⟨S.map fun s => (s.1.scalar, word s.2), fun X => ?_, fun μ => ?_⟩
  · refine ((hS.eval_eq X (fun _ => i₀) rfl (fun _ _ => (0, 0))).trans ?_)
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    rw [key _ _ (hS.length s hs)]
    simp [BeadState.weight, starts, mul_comm]
  · rw [← List.append_nil (overturnWord d.slices), hS.value_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    have h : s.2.map μ = List.zipWith (fun _ u => μ u) C s.2 := by
      refine List.ext_getElem (by simp [hS.length s hs]) fun n h₁ h₂ => by simp
    rw [h, key _ _ (hS.length s hs)]
    simp [value, mul_comm]

/-- If an ad-invariant functional `χ` has the circle value `c` times the traces in a finite family
of modules weighted by scalars `d`, its evaluation is `c ^ m` times the sum over colourings by the
family of the products of weights times the scalar of the coloured morphism. -/
theorem pow_mul_sum_eval (hd : d.IsComponentLabelled) {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ)
    {ι : Type*} [Fintype ι] (X : ι → FinDimModule k H) (q : ι → k) (c : k)
    (hμ : ∀ z, χ (HopfAlgebra.antipode k (balancedElement hv) * z) =
      c * ∑ t, q t * moduleTrace (X t) z) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    c ^ m * ∑ f : Fin m → ι,
        (show k from (∏ i, q (f i)) *
          (show k from (d.eval (fun i => X (f i)) (noCouponMap _)).hom.hom.hom (1 : k))) =
      adInvariantEvaluation hv χ hχ d := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  classical
  obtain ⟨S, heval, hval⟩ := hd.exists_circleWords hv
  obtain ⟨_, h', hiso⟩ := wordIsotopic_overturn d.isPath
  rw [adInvariantEvaluation_eq_of_equivalent hv hχ (d' := ⟨_, h'⟩) hiso,
    ← value_eq_adInvariantEvaluation hv hχ]
  refine Eq.trans ?_ (hval _).symm
  simp only [heval, ← List.sum_map_mul_left, sum_map_sum]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hμ, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

end SlicedTangle.IsComponentLabelled

end Canon

end
