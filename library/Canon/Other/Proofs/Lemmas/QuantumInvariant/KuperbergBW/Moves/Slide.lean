import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Moves.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Basic

/-!
# Sliding one circle over another

A circle that is extended by a parallel copy of another circle of its family, with every new
crossing next to the one it copies, has the same contraction: the tensor of a circle is the
iterated coproduct of a two-sided integral, which absorbs the copy.
-/

open Module Coalgebra Function
open Canon.CrossingCode (withCopy)

namespace Canon.Kuperberg

noncomputable section

open InvolutoryHopf

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]
  {ι : Type*} [Fintype ι] (b : Basis ι k H) {g g' n n₁ : ℕ}

section Coordinates

variable [Module.Finite k H]

omit [Module.Finite k H] in
/-- An ordered product of functionals in coordinates. -/
theorem sum_smul_prod_ofFn :
    ∀ {m : ℕ} (η : Fin m → DualHopf k H), ∑ h : Fin m → ι,
      (∏ t, DualHopf.toDual (η t) (b (h t))) •
        (List.ofFn fun t => DualHopf.toDual.symm (b.coord (h t))).prod = (List.ofFn η).prod
  | 0, η => by simp
  | m + 1, η => by
    classical
    have h₀ : ∑ i, DualHopf.toDual (η 0) (b i) • DualHopf.toDual.symm (b.coord i) = η 0 := by
      refine DualHopf.toDual.injective ?_
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      exact b.ext fun i => by simp
    rw [List.ofFn_succ, List.prod_cons, ← sum_smul_prod_ofFn (fun t => η t.succ), ← h₀,
      Finset.sum_mul_sum, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun h => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.prod_cons, DualHopf.smul_mul_eq, DualHopf.mul_smul_eq, smul_smul,
      mul_comm]

omit [Module.Finite k H] in
/-- The same product evaluated at an element. -/
theorem sum_mul_toDual_prod_ofFn {m : ℕ} (ψ : Fin m → H →ₗ[k] k) (y : H) :
    ∑ h : Fin m → ι, (∏ t, ψ t (b (h t))) *
        DualHopf.toDual (List.ofFn fun t => DualHopf.toDual.symm (b.coord (h t))).prod y =
      DualHopf.toDual (List.ofFn fun t => DualHopf.toDual.symm (ψ t)).prod y := by
  conv_rhs => rw [← sum_smul_prod_ofFn b (fun t => DualHopf.toDual.symm (ψ t))]
  simp [LinearMap.sum_apply]

/-- The antipode turns an ordered product round. -/
theorem antipode_list_prod {A : Type*} [Ring A] [HopfAlgebra k A] (l : List A) :
    HopfAlgebra.antipode k l.prod = (l.map (HopfAlgebra.antipode k)).reverse.prod := by
  induction l with
  | nil => simp [HopfAlgebra.antipode_one]
  | cons a l ih =>
    rw [List.prod_cons, HopfAlgebra.antipode_mul_antidistrib, ih, List.map_cons, List.reverse_cons,
      List.prod_append]
    simp

/-- A reversed copy, read with the antipode, evaluates the antipode of the element. -/
theorem sum_mul_toDual_prod_ofFn_antipode {m : ℕ} (ψ : Fin m → H →ₗ[k] k) (rev : Bool) (y : H) :
    ∑ h : Fin m → ι, (∏ t, ψ t (signedElement k H (!rev) (b (h t)))) *
        DualHopf.toDual (bif rev then (List.ofFn fun t =>
          DualHopf.toDual.symm (b.coord (h t))).reverse
          else List.ofFn fun t => DualHopf.toDual.symm (b.coord (h t))).prod y =
      DualHopf.toDual (List.ofFn fun t => DualHopf.toDual.symm (ψ t)).prod
        (signedElement k H (!rev) y) := by
  cases rev
  · simpa [signedElement] using sum_mul_toDual_prod_ofFn b ψ y
  · simp only [Bool.not_true, signedElement, cond_false, cond_true]
    have hr : ∀ {A : Type _} (f : Fin m → A),
        (List.ofFn f).reverse = List.ofFn fun t => f t.rev :=
      fun f => List.ext_getElem (by simp) fun t h₁ h₂ => by
        simp only [List.getElem_reverse, List.getElem_ofFn]
        congr 1
        ext
        simp only [List.length_ofFn, Fin.val_rev]
        omega
    rw [← DualHopf.toDual_antipode, antipode_list_prod, List.map_ofFn, hr]
    simp only [hr, Function.comp_def]
    rw [← (Fin.revPerm.arrowCongr (Equiv.refl ι)).sum_comp]
    refine Eq.trans (Fintype.sum_congr _ _ fun h => ?_)
      ((sum_mul_toDual_prod_ofFn b (fun t => ψ t.rev ∘ₗ HopfAlgebra.antipode k) y).trans ?_)
    · rw [← Equiv.prod_comp (Fin.revPerm (n := m))]
      simp [Equiv.arrowCongr, Function.comp_def]
    · refine congrArg (fun z => DualHopf.toDual (List.ofFn z).prod y)
        (funext fun t => DualHopf.toDual_ext fun a => ?_)
      simp [DualHopf.toDual_antipode]

end Coordinates

/-- A sum over functions in which only those agreeing with `g` off the image of an injection
count. -/
theorem sum_eq_sum_extend {P M : Type*} [Fintype P] [DecidableEq P] [AddCommMonoid M] {m : ℕ}
    {e : Fin m → P} (he : Injective e) (g : P → ι) (Φ : (P → ι) → M)
    (h : ∀ f, ∀ p, p ∉ Set.range e → f p ≠ g p → Φ f = 0) :
    ∑ f, Φ f = ∑ a : Fin m → ι, Φ (extend e a g) := by
  classical
  refine (Fintype.sum_of_injective (fun a => extend e a g) (fun a a' haa => funext fun t => ?_)
    _ _ (fun f hf => ?_) fun a => rfl).symm
  · simpa [he.extend_apply] using congrFun haa (e t)
  · by_contra hne
    refine hf ⟨f ∘ e, funext fun p => ?_⟩
    by_cases hp : p ∈ Set.range e
    · obtain ⟨t, rfl⟩ := hp
      simp [he.extend_apply]
    · simp only
      rw [extend_apply' _ _ _ (by simpa using hp)]
      by_contra hpg
      exact hne (h f p hp (Ne.symm hpg))

variable [Module.Finite k H] [IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

omit [Module.Finite k H] [IsInvolutoryHopf k H] [NeZero (finrank k H : k)] in
/-- The counit of a functional hit on an element is the value of the functional. -/
theorem counit_coregular (φ : Dual k H) (x : H) :
    counit (R := k) (coregular φ x) = φ x := by
  rw [coregular_apply, ← (ℛ k x).eq]
  conv_rhs => rw [← sum_smul_counit (R := k) x]
  simp [mul_comm]

/-- Sliding a lower circle `c` over another lower circle `j`, on either side and in either
direction, keeps the contraction. -/
theorem circleContraction_slide_lower {upper : Fin g → List (Fin n)}
    {lower : Fin g' → List (Fin n)} {s : Fin n → Bool} {upper₁ : Fin g → List (Fin n₁)}
    {lower₁ : Fin g' → List (Fin n₁)} {s₁ : Fin n₁ → Bool}
    (hu : ∀ i, (upper i).Nodup) (hu' : ∀ p, ∃! i, p ∈ upper i) (hl : ∀ i, (lower i).Nodup)
    (hl' : ∀ p, ∃! i, p ∈ lower i) {c j : Fin g'} (hcj : c ≠ j) (left rev : Bool)
    (old mate : Fin n → Fin n₁)
    (hbij : Bijective (Sum.elim old fun p : {p // p ∈ lower j} => mate p))
    {u v : List (Fin n)} (hc : lower c = u ++ v)
    (hupper : ∀ i, upper₁ i = (upper i).flatMap (withCopy old mate s (lower j) left))
    (hlower_c : lower₁ c = u.map old ++
      ((bif rev then (lower j).reverse else lower j).map mate ++ v.map old))
    (hlower : ∀ i, i ≠ c → lower₁ i = (lower i).map old)
    (hs_old : ∀ p, s₁ (old p) = s p) (hs_mate : ∀ p ∈ lower j, s₁ (mate p) = (s p ^^ rev)) :
    circleContraction k H b upper₁ lower₁ s₁ = circleContraction k H b upper lower s := by
  classical
  set m := (lower j).length
  set e : Fin m → Fin n := (lower j).get with he
  have hei : Injective e := (hl j).injective_get
  have hmem : ∀ p, p ∈ lower j ↔ p ∈ Set.range e := fun p => List.mem_iff_get
  let E : Fin n ⊕ Fin m ≃ Fin n₁ :=
    ((Equiv.refl _).sumCongr ((hl j).getEquiv (lower j))).trans (Equiv.ofBijective _ hbij)
  have hE : ∀ p, E (Sum.inl p) = old p := fun p => rfl
  have hE' : ∀ t, E (Sum.inr t) = mate (e t) := fun t => rfl
  let T := signedElement k H (!rev)
  let X : (Fin n → ι) → (Fin m → ι) → Fin n → H := fun f h => extend e
    (fun t => bif left then b (f (e t)) * T (b (h t)) else T (b (h t)) * b (f (e t)))
    fun p => b (f p)
  let F : MultilinearMap k (fun _ : Fin n => H) k :=
    (circleTensor upper hu hu' (regularTrace k H)).compLinearMap
      fun p => signedElement k H (s p)
  let D : ι → DualHopf k H := fun i => DualHopf.toDual.symm (b.coord i)
  let τ := regularTrace k (DualHopf k H)
  let R : (Fin n → ι) → k := fun f =>
    ∏ i ∈ ({c, j}ᶜ : Finset (Fin g')), τ ((lower i).map fun p => D (f p)).prod
  let L : (Fin n → ι) → (Fin m → ι) → k := fun f h =>
    τ ((u.map fun p => D (f p)).prod *
      ((bif rev then (List.ofFn fun t => D (h t)).reverse else List.ofFn fun t => D (h t)).prod *
        (v.map fun p => D (f p)).prod)) * (τ (List.ofFn fun t => D (f (e t))).prod * R f)
  -- the split of the new crossings
  have hsplit : circleContraction k H b upper₁ lower₁ s₁ =
      ∑ f : Fin n → ι, ∑ h : Fin m → ι, F (X f h) * L f h := by
    rw [circleContraction, ← (E.arrowCongr (Equiv.refl ι)).sum_comp,
      ← (Equiv.sumArrowEquivProdArrow _ _ ι).symm.sum_comp, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun f => Fintype.sum_congr _ _ fun h => ?_
    set f₁ := E.arrowCongr (Equiv.refl ι) ((Equiv.sumArrowEquivProdArrow _ _ ι).symm (f, h))
    have hf : ∀ p, f₁ (old p) = f p := fun p => by simp [f₁, ← hE p, Equiv.arrowCongr]
    have hh : ∀ t, f₁ (mate (e t)) = h t := fun t => by simp [f₁, ← hE' t, Equiv.arrowCongr]
    have hZ : ∀ p, ((withCopy old mate s (lower j) left p).map fun q =>
        signedElement k H (s₁ q) (b (f₁ q))).prod = signedElement k H (s p) (X f h p) := fun p => by
      by_cases hp : p ∈ lower j
      · obtain ⟨t, rfl⟩ := (hmem p).1 hp
        simp only [withCopy, if_pos hp, X, hei.extend_apply]
        cases left <;> cases hst : s (e t) <;> cases rev <;>
          simp [T, hs_old, hs_mate _ hp, hst, hf, hh, signedElement,
            HopfAlgebra.antipode_mul_antidistrib, IsInvolutoryHopf.antipode_antipode]
      · simp only [withCopy, if_neg hp, X, extend_apply' _ _ _ (by simpa [hmem] using hp)]
        simp [hs_old, hf]
    congr 1
    · simp only [F, MultilinearMap.compLinearMap_apply, circleTensor_apply]
      refine Fintype.prod_congr _ _ fun i => congrArg _ ?_
      rw [hupper, List.map_flatMap]
      simp only [List.flatMap, List.prod_flatten, List.map_map, Function.comp_def, hZ]
    · rw [← Finset.prod_mul_prod_compl {c, j}, Finset.prod_pair hcj, hlower_c,
        hlower j hcj.symm, mul_assoc]
      simp only [L, R, τ, List.map_append, List.map_map, List.prod_append, Function.comp_def, hf]
      have hj : ((lower j).map fun p => DualHopf.toDual.symm (b.coord (f p))) =
          List.ofFn fun t => D (f (e t)) := by
        conv_lhs => rw [← List.ofFn_get (lower j), List.map_ofFn]
        rfl
      have hm : (bif rev then (lower j).reverse else lower j).map
          (fun p => DualHopf.toDual.symm (b.coord (f₁ (mate p)))) =
          bif rev then (List.ofFn fun t => D (h t)).reverse else List.ofFn fun t => D (h t) := by
        cases rev <;>
        · simp only [cond_true, cond_false, List.map_reverse]
          rw [← List.ofFn_get (lower j), List.map_ofFn]
          simp [Function.comp_def, hh, D, ← he]
          rfl
      rw [hj, hm]
      refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i hi => ?_))
      have hic : i ≠ c := by
        rintro rfl
        simp at hi
      rw [hlower i hic, List.map_map]
      simp [Function.comp_def, hf, D]
  -- expansion of the merged slots in the basis
  have hexp : ∀ f h, F (X f h) =
      ∑ q : Fin n → ι, (∏ p, b.coord (q p) (X f h p)) * F fun p => b (q p) := fun f h => by
    conv_lhs => rw [show X f h = fun p => ∑ i, b.coord i (X f h p) • b i from
      funext fun p => (b.sum_repr _).symm, MultilinearMap.map_sum]
    refine Fintype.sum_congr _ _ fun q => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rw [hsplit, circleContraction]
  simp only [hexp, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  refine Fintype.sum_congr _ _ fun q => ?_
  have hq : F (fun p => b (q p)) =
      ∏ i, regularTrace k H
        ((upper i).map fun p => signedElement k H (s p) (b (q p))).prod := by
    simp [F]
  refine Eq.trans (Fintype.sum_congr _ _ fun f => (Finset.sum_congr rfl fun h _ =>
    (mul_right_comm _ _ _).trans (mul_comm _ _)).trans (Finset.mul_sum _ _ _).symm) ?_
  rw [← Finset.mul_sum, hq]
  refine congrArg _ ?_
  rw [sum_eq_sum_extend hei q _ fun f p hp hne => ?zero]
  case zero =>
    refine Fintype.sum_eq_zero _ fun h => ?_
    rw [Finset.prod_eq_zero (i := p) (Finset.mem_univ p) ?_, zero_mul]
    simp only [X, extend_apply' _ _ _ (by simpa using hp)]
    simp [hne]
  -- the circles other than `c` and `j` and the parts of `c` do not see the copied crossings
  have hag : ∀ {l : List (Fin n)} {a : Fin m → ι}, (∀ p ∈ l, p ∉ lower j) →
      (l.map fun p => D (extend e a q p)) = l.map fun p => D (q p) := fun hd =>
    List.map_congr_left fun p hp => by
      rw [extend_apply' _ _ _ (by simpa [hmem] using hd p hp)]
  have hoff : ∀ i, i ≠ j → ∀ p ∈ lower i, p ∉ lower j :=
    fun i hi p hp hpj => hi ((hl' p).unique hp hpj)
  have hu₀ : ∀ p ∈ u, p ∉ lower j := fun p hp => hoff c hcj p (by simp [hc, hp])
  have hv₀ : ∀ p ∈ v, p ∉ lower j := fun p hp => hoff c hcj p (by simp [hc, hp])
  set U := (u.map fun p => D (q p)).prod
  set V := (v.map fun p => D (q p)).prod
  set Λ := characterIntegral k H
  set y := coregular (DualHopf.toDual (V * U)) Λ with hy
  have hprod : ∀ a h, (∏ p, b.coord (q p) (X (extend e a q) h p)) =
      ∏ t, b.coord (q (e t))
        (bif left then b (a t) * T (b (h t)) else T (b (h t)) * b (a t)) := fun a h => by
    refine (Fintype.prod_of_injective e hei _ _ (fun p hp => ?_) fun t => ?_).symm
    · simp only [X, extend_apply' _ _ _ (by simpa using hp)]
      simp
    · simp only [X, hei.extend_apply]
  have hL : ∀ a h, L (extend e a q) h =
      DualHopf.toDual (bif rev then (List.ofFn fun t => D (h t)).reverse
          else List.ofFn fun t => D (h t)).prod y *
        DualHopf.toDual (List.ofFn fun t => D (a t)).prod Λ * R q := fun a h => by
    have hR : R (extend e a q) = R q := Finset.prod_congr rfl fun i hi => by
      rw [hag (hoff i (by rintro rfl; simp at hi))]
    simp only [L, τ, hag hu₀, hag hv₀, hei.extend_apply, hR]
    rw [regularTrace_comm, mul_assoc, regularTrace_comm, regularTrace_dualHopf,
      regularTrace_dualHopf, toDual_mul_eq_coregular, mul_assoc]
  simp only [hprod, hL, ← mul_assoc, ← Finset.sum_mul]
  rw [← Finset.prod_mul_prod_compl {c, j}, Finset.prod_pair hcj]
  refine congrArg₂ (· * ·) ?_ rfl
  -- the copy is absorbed
  have hψ : ∀ a : Fin m → ι, ∑ h : Fin m → ι, (∏ t, b.coord (q (e t))
      (bif left then b (a t) * T (b (h t)) else T (b (h t)) * b (a t))) *
        DualHopf.toDual (bif rev then (List.ofFn fun t => D (h t)).reverse
          else List.ofFn fun t => D (h t)).prod y =
      ∑ h : Fin m → ι, (∏ t, b.coord (q (e t))
        (bif left then b (a t) * b (h t) else b (h t) * b (a t))) *
          DualHopf.toDual (List.ofFn fun t => D (h t)).prod (T y) := fun a => by
    cases left
    · exact (sum_mul_toDual_prod_ofFn_antipode b
        (fun t => b.coord (q (e t)) ∘ₗ LinearMap.mulRight k (b (a t))) rev y).trans
        (sum_mul_toDual_prod_ofFn b _ _).symm
    · exact (sum_mul_toDual_prod_ofFn_antipode b
        (fun t => b.coord (q (e t)) ∘ₗ LinearMap.mulLeft k (b (a t))) rev y).trans
        (sum_mul_toDual_prod_ofFn b _ _).symm
  simp only [hψ, Finset.sum_mul]
  have hεy : counit (R := k) (T y) = DualHopf.toDual (V * U) Λ := by
    cases rev <;> simp [T, signedElement, hy, counit_coregular]
  have hΦ : (List.ofFn fun t => D (q (e t))) = (lower j).map fun p => D (q p) := by
    conv_rhs => rw [← List.ofFn_get (lower j), List.map_ofFn]
    rfl
  have key := sum_prod_mul_toDual b (fun t => D (q (e t)))
  cases left
  · have h := key (T y) Λ
    rw [mul_characterIntegral, map_smul, hεy, Finset.sum_comm, hΦ] at h
    simp only [D, LinearEquiv.apply_symm_apply] at h ⊢
    simp only [cond_false]
    refine Eq.trans (Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun h => ?_) (h.trans ?_)
    · ring
    · rw [hc, List.map_append, List.prod_append, regularTrace_comm, regularTrace_dualHopf,
        regularTrace_dualHopf, smul_eq_mul]
  · have h := key Λ (T y)
    rw [characterIntegral_mul, map_smul, hεy, hΦ] at h
    simp only [D, LinearEquiv.apply_symm_apply] at h ⊢
    simp only [cond_true]
    refine Eq.trans (Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun h => ?_) (h.trans ?_)
    · ring
    · rw [hc, List.map_append, List.prod_append, regularTrace_comm, regularTrace_dualHopf,
        regularTrace_dualHopf, smul_eq_mul]

end

end Canon.Kuperberg
