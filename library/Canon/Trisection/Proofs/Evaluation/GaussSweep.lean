/-
The value in modules of a sweep as the bead value of the signed Gauss words.
-/
import Canon.Bridge.Proofs.Hennings.HalfTurns
import Canon.Bridge.Proofs.Hennings.SweepBracket
import Canon.Trisection.Proofs.Evaluation.GaussBeads
import Canon.Trisection.Proofs.Evaluation.SweepModules

/-!
# The value of a sweep as a bead value of signed Gauss words

For an antipode of order two and a balanced element `1`, the evaluation in modules of the word of
a sweep is the bead value of the passages of the curves at the crossings, a crossing being
positive exactly if its left strand is over and both strands point to one side of the height, or
neither holds.

## Main results

* `HandleCalculus.exists_linearMap_prod_words`: words are linear in a bead that occurs once.
* `HandleCalculus.sum_piFinset_words_eq_gaussValue`: only the tensors at the crossings matter.
* `HandleCalculus.evalPath_sweep_eq_gaussValue`: the value of a sweep.
-/

noncomputable section

open Finset Function
open scoped TensorProduct

namespace HandleCalculus

universe u v

section Words

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A] {C I : Type*}
  [Fintype I] [DecidableEq C] (μ : I → A →ₗ[k] k) (L : I → List (C × Bool))

/-- The product over the components of the forms at their words of beads is linear in the bead of
a passage that occurs once. -/
theorem exists_linearMap_prod_words (β : C × Bool → A) (q : C × Bool)
    (hq : ∑ i, (L i).count q = 1) :
    ∃ Λ : A →ₗ[k] k, ∀ x, ∏ i, μ i ((L i).map (update β q x)).reverse.prod = Λ x := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, q ∈ L i := by
    by_contra h
    push Not at h
    simp [List.count_eq_zero.2 (h _)] at hq
  have hsum := hq
  rw [← Finset.add_sum_erase _ _ (mem_univ i₀)] at hsum
  have hpos : 0 < (L i₀).count q := List.count_pos_iff.2 hi₀
  have hone : (L i₀).count q = 1 := by omega
  have hrest : ∀ i ≠ i₀, q ∉ L i := fun i hi hmem => by
    have h1 : 0 < (L i).count q := List.count_pos_iff.2 hmem
    have h2 := Finset.single_le_sum (f := fun j => (L j).count q) (fun _ _ => Nat.zero_le _)
      (mem_erase.2 ⟨hi, mem_univ i⟩)
    omega
  obtain ⟨s, t, hst⟩ := List.append_of_mem hi₀
  have hs : q ∉ s ∧ q ∉ t := by
    rw [hst, List.count_append, List.count_cons_self] at hone
    exact ⟨List.count_eq_zero.1 (by omega), List.count_eq_zero.1 (by omega)⟩
  have keep : ∀ (l : List (C × Bool)) (x : A), q ∉ l → l.map (update β q x) = l.map β :=
    fun l x h => List.map_congr_left fun p hp => update_of_ne (fun e : p = q => h (e ▸ hp)) _ _
  refine ⟨(∏ i ∈ Finset.univ.erase i₀, μ i ((L i).map β).reverse.prod) •
    (μ i₀ ∘ₗ LinearMap.mulLeft k (t.map β).reverse.prod ∘ₗ
      LinearMap.mulRight k (s.map β).reverse.prod), fun x => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (mem_univ i₀), mul_comm]
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_) ?_
  · rw [keep _ x (hrest i (ne_of_mem_erase hi))]
  · rw [hst]
    simp [keep _ x hs.1, keep _ x hs.2]

/-- The product over the components of the forms at their words is linear in the tensor of the
two beads of a crossing that is passed once over and once under. -/
theorem exists_linearMap_pair_words (c : C) (hc : ∀ o, ∑ i, (L i).count (c, o) = 1)
    (g : C → A × A) :
    ∃ Λ : A ⊗[k] A →ₗ[k] k, ∀ x y,
      ∏ i, μ i ((L i).map fun p => if p.2 then (update g c (x, y) p.1).1
        else (update g c (x, y) p.1).2).reverse.prod = Λ (x ⊗ₜ y) := by
  set Φ : A → A → k := fun x y => ∏ i, μ i ((L i).map fun p =>
    if p.2 then (update g c (x, y) p.1).1 else (update g c (x, y) p.1).2).reverse.prod with hΦ
  have split : ∀ x y, (fun p : C × Bool =>
      if p.2 then (update g c (x, y) p.1).1 else (update g c (x, y) p.1).2) =
      update (update (fun p : C × Bool => if p.2 then (g p.1).1 else (g p.1).2) (c, true) x)
        (c, false) y := by
    intro x y
    funext p
    obtain ⟨c', o⟩ := p
    by_cases e : c' = c
    · subst e
      cases o <;> simp
    · cases o <;> simp [e, update_of_ne]
  have hy : ∀ x, ∃ Λ : A →ₗ[k] k, ∀ y, Φ x y = Λ y := fun x => by
    obtain ⟨Λ, hΛ⟩ := exists_linearMap_prod_words μ L
      (update (fun p : C × Bool => if p.2 then (g p.1).1 else (g p.1).2) (c, true) x) (c, false)
      (hc false)
    exact ⟨Λ, fun y => by rw [← hΛ y, hΦ]; simp only [split]⟩
  have hx : ∀ y, ∃ Λ : A →ₗ[k] k, ∀ x, Φ x y = Λ x := fun y => by
    obtain ⟨Λ, hΛ⟩ := exists_linearMap_prod_words μ L
      (update (fun p : C × Bool => if p.2 then (g p.1).1 else (g p.1).2) (c, false) y) (c, true)
      (hc true)
    exact ⟨Λ, fun x => by
      rw [← hΛ x, hΦ]
      simp only [split, update_comm (show ((c, true) : C × Bool) ≠ (c, false) by simp)]⟩
  refine ⟨TensorProduct.lift (LinearMap.mk₂ k Φ
    (fun x x' y => by obtain ⟨Λ, hΛ⟩ := hx y; simp [hΛ])
    (fun r x y => by obtain ⟨Λ, hΛ⟩ := hx y; simp [hΛ])
    (fun x y y' => by obtain ⟨Λ, hΛ⟩ := hy x; simp [hΛ])
    (fun r x y => by obtain ⟨Λ, hΛ⟩ := hy x; simp [hΛ])), fun x y => ?_⟩
  rw [TensorProduct.lift.tmul]
  rfl

end Words

section Gauss

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [HopfAlgebra k A] {J C I : Type*}
  [Fintype J] [Fintype C] [DecidableEq C] [Fintype I]

/-- Legs with the tensors of the signed crossings give the bead value. -/
theorem sum_piFinset_words_eq_gaussValue (ρ : J → A × A) (ε : C → Bool)
    (L : I → List (C × Bool)) (μ : I → A →ₗ[k] k)
    (hL : ∀ c o, ∑ i, (L i).count (c, o) = 1) (g : C → A × A → A × A) (T : C → Finset (A × A))
    (hT : ∀ c, ∑ e ∈ T c, (g c e).1 ⊗ₜ[k] (g c e).2 =
      ∑ j, (if ε c then (ρ j).1 else HopfAlgebra.antipode k (ρ j).1) ⊗ₜ[k] (ρ j).2) :
    ∑ f ∈ Fintype.piFinset T, ∏ i, μ i ((L i).map fun p =>
        if p.2 then (g p.1 (f p.1)).1 else (g p.1 (f p.1)).2).reverse.prod =
      gaussValue ρ ε L μ := by
  classical
  let G : C → (A × A) ⊕ J → A × A := fun c => Sum.elim (g c) fun j =>
    (if ε c then (ρ j).1 else HopfAlgebra.antipode k (ρ j).1, (ρ j).2)
  let T₁ : C → Finset ((A × A) ⊕ J) := fun c => (T c).map ⟨Sum.inl, Sum.inl_injective⟩
  let T₂ : C → Finset ((A × A) ⊕ J) := fun _ => univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have key := Hennings.sum_piFinset_eq_of_tensor (k := k) (C := C) (κ := (A × A) ⊕ J)
    (fun h : C → A × A => ∏ i, μ i ((L i).map fun p =>
      if p.2 then (h p.1).1 else (h p.1).2).reverse.prod)
    (fun c h => exists_linearMap_pair_words μ L c (hL c) h) G T₁ T₂ fun c => by
      simp only [T₁, T₂, sum_map, Embedding.coeFn_mk, G, Sum.elim_inl, Sum.elim_inr]
      exact hT c
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_nbij (fun f c => Sum.inl (f c)) (fun f hf => by simpa [T₁] using hf)
      (fun f _ f' _ e => funext fun c => Sum.inl_injective (congrFun e c)) (fun f hf => ?_)
      fun f _ => rfl
    simp only [Finset.mem_coe, Fintype.mem_piFinset, T₁, Finset.mem_map,
      Embedding.coeFn_mk] at hf
    choose j hj hj' using hf
    exact ⟨j, by simpa using hj, funext hj'⟩
  · refine (Finset.sum_nbij (fun f c => Sum.inr (f c)) (fun f _ => by simp [T₂])
      (fun f _ f' _ e => funext fun c => Sum.inr_injective (congrFun e c)) (fun f hf => ?_)
      fun f _ => ?_).symm
    · simp only [Finset.mem_coe, Fintype.mem_piFinset, T₂, Finset.mem_map, Finset.mem_univ,
        true_and, Embedding.coeFn_mk] at hf
      choose j hj using hf
      exact ⟨j, by simp, funext hj⟩
    · refine Finset.prod_congr rfl fun i _ => ?_
      refine congrArg (fun l : List A => μ i l.reverse.prod) (List.map_congr_left fun p _ => ?_)
      rfl

end Gauss

section Sweep

open CategoryTheory MonoidalCategory Canon Canon.SlicedTangle Canon.BeadCalculus
  Canon.BeadCalculus.Sweep Canon.FinDimModule

variable {n : ℕ} {N : Fin n → ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- The passages of a curve at the crossings, along it. -/
def curvePassages (P : Picture N C) (i : Fin n) : List (C × Bool) :=
  (List.finRange (N i)).filterMap fun q => P.kind ⟨i, q⟩

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The evaluation of the word of a sweep is the bead value of the passages of the curves. -/
theorem evalPath_sweep_eq_gaussValue (hv : Canon.IsRibbonElement R v)
    (hb : balancedElement hv = 1)
    (hS : ∀ x : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = x)
    {P : Picture N C} {w : List (Slice (Fin n) (NoCoupon (Fin n)))}
    (h : Steps P w [] univ univ) (hN : ∀ i, 0 < N i)
    (honce : ∀ c o, ∑ i, (curvePassages P i).count (c, o) = 1)
    (ε : C → Bool)
    (hε : ∀ p q c, P.kind p = some (c, true) → P.kind q = some (c, false) →
      ε c = (P.leftOver c == (P.up p == P.up q)))
    {J : Type*} [Fintype J] (ρ : J → H × H) (hρ : ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2 = R)
    (X : Fin n → FinDimModule k H) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    (evalPath X (noCouponMap _) w h.isPath).hom.hom.hom (1 : k) =
      gaussValue ρ ε (curvePassages P) fun i =>
        LinearMap.trace k (X i) ∘ₗ (X i).action.toLinearMap := by
  classical
  have hev : ∀ c o, ∃ p, P.kind p = some (c, o) := fun c o => by
    by_contra hne
    push Not at hne
    have h0 : ∀ i, (curvePassages P i).count (c, o) = 0 := fun i => List.count_eq_zero.2 fun hm =>
      let ⟨q, _, hq⟩ := List.mem_filterMap.1 hm
      hne _ hq
    have := honce c o
    simp [h0] at this
  have huniq : ∀ c o p p', P.kind p = some (c, o) → P.kind p' = some (c, o) → p = p' := by
    intro c o p p' hp hp'
    have hfe : ∀ i, (curvePassages P i).count (c, o) =
        (univ.filter fun q : Fin (N i) => P.kind ⟨i, q⟩ = some (c, o)).card := fun i => by
      have hs : (univ.filter fun q : Fin (N i) => P.kind ⟨i, q⟩ = some (c, o)) =
          ((List.finRange (N i)).filter fun q => decide (P.kind ⟨i, q⟩ = some (c, o))).toFinset :=
        by ext q; simp
      rw [hs, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
        ← List.countP_eq_length_filter, curvePassages, List.count_eq_countP,
        List.countP_filterMap]
      refine List.countP_congr fun q _ => ?_
      cases P.kind ⟨i, q⟩ <;> simp
    have h1 : ∑ i, (univ.filter fun q : Fin (N i) => P.kind ⟨i, q⟩ = some (c, o)).card = 1 :=
      (Finset.sum_congr rfl fun i _ => (hfe i).symm).trans (honce c o)
    rw [← Finset.card_sigma] at h1
    exact Finset.card_le_one.1 h1.le p (by simp [hp]) p' (by simp [hp'])
  choose ev hev using hev
  let g : C → H × H → H × H := fun c e =>
    (if P.up (ev c true) then e.1 else HopfAlgebra.antipode k e.1,
      if P.up (ev c false) then e.2 else HopfAlgebra.antipode k e.2)
  have hbead : ∀ f : C → H × H, ∀ p, moduleBead (k := k) P f p =
      (P.kind p).elim 1 fun co => if co.2 then (g co.1 (f co.1)).1 else (g co.1 (f co.1)).2 := by
    intro f p
    cases hp : P.kind p with
    | none => simp [moduleBead, hp]
    | some co =>
      obtain ⟨c, o⟩ := co
      obtain rfl : p = ev c o := huniq c o p _ hp (hev c o)
      cases o <;> simp [moduleBead, hp, g]
  refine (evalPath_sweep_closed hv hb hN h).trans ?_
  show (_ : k) = _
  refine Eq.trans (Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun i _ => ?_)
    (sum_piFinset_words_eq_gaussValue ρ ε (curvePassages P) _ honce g _ fun c => ?_)
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    refine congrArg _ ?_
    rw [map_list_prod]
    rw [List.ofFn_eq_map, ← List.map_reverse]
    have hrev : (List.finRange (N i)).map (fun q => (X i).action
        (moduleBead (k := k) P f ⟨i, Fin.rev q⟩)) =
        (((List.finRange (N i)).map fun q => moduleBead (k := k) P f ⟨i, q⟩).reverse).map
          (X i).action := by
      rw [← List.map_reverse, List.finRange_reverse, List.map_map, List.map_map]
      rfl
    rw [hrev, ← map_list_prod, ← map_list_prod]
    refine congrArg _ ?_
    rw [← List.map_reverse, Hennings.prod_map_eq_prod_filterMap
      (fun q => P.kind ⟨i, q⟩) (fun p => if p.2 then (g p.1 (f p.1)).1 else (g p.1 (f p.1)).2)
      _ (fun q => hbead f _), List.filterMap_reverse]
    simp [curvePassages, List.map_reverse]
  · have key : ∑ e ∈ crossingLegs hv (P.leftOver c), (g c e).1 ⊗ₜ[k] (g c e).2 =
        TensorProduct.map
          (if P.up (ev c true) then LinearMap.id else HopfAlgebra.antipode k)
          (if P.up (ev c false) then LinearMap.id else HopfAlgebra.antipode k)
          (crossingElement hv (P.leftOver c)) := by
      rw [crossingElement_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      cases h1 : P.up (ev c true) <;> cases h2 : P.up (ev c false) <;> simp [g, h1, h2]
    rw [key, hε _ _ c (hev c true) (hev c false)]
    have hneg : crossingElement hv false = (HopfAlgebra.antipode k).rTensor H R := by
      simp only [crossingElement, Bool.false_eq_true, if_false]
      exact Units.inv_eq_of_mul_eq_one_right
        (by rw [IsUnit.unit_spec]; exact hv.isUniversalRMatrix.mul_antipode_rTensor)
    replace hneg := hneg.trans (congrArg _ hρ.symm)
    have hpos : crossingElement hv true = ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2 := hρ.symm
    have hSS := hv.isUniversalRMatrix.map_antipode_antipode
    rw [congrArg (TensorProduct.map _ _) hρ.symm, ← hρ] at hSS
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.map_tmul] at hneg hSS
    have hS' : ∑ j, (ρ j).1 ⊗ₜ[k] HopfAlgebra.antipode k (ρ j).2 =
        ∑ j, HopfAlgebra.antipode k (ρ j).1 ⊗ₜ[k] (ρ j).2 := by
      have := congrArg (TensorProduct.map (LinearMap.id) (HopfAlgebra.antipode k)) hSS
      simpa [map_sum, hS] using this.symm
    cases P.up (ev c true) <;> cases P.up (ev c false) <;> cases P.leftOver c <;>
      simp [hneg, hpos, map_sum, hS, hSS, hS']

end Sweep

end HandleCalculus

end
