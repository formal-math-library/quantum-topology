import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Separation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TensorRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.BaseChange

/-!
# Membership in the relations tested at rational points

Let a ring of coefficients have rational points which detect zero. If at each point separating
representations of the quantum group exist, a series in a completed tensor power whose value at
every point lies in the relations lies in the relations: divide by `ℏ` repeatedly and expand the
constant term in elements that are independent modulo the classical relations, which do not
depend on the point.

## Main results

* `Canon.FormalQuantumGroup.mem_relationIdeal_of_points`
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k k' : Type*} [CommRing k] [CommRing k'] {f : k →+* k'} {n : ℕ}
  [Algebra ℚ k] [Algebra ℚ k'] {a : I → I → ℤ} {d : I → kˣ}

omit [Algebra ℚ k] [Algebra ℚ k'] in
/-- A change of coefficients commutes with the powers of `ad`. -/
theorem freeChange_adjoint_pow (x y : Free I k) : ∀ m : ℕ,
    freeChange I f ((ExpAdjoint.adjoint k x ^ m) y) =
      (ExpAdjoint.adjoint k' (freeChange I f x) ^ m) (freeChange I f y)
  | 0 => rfl
  | m + 1 => by
    simp only [pow_succ', Module.End.mul_apply, ExpAdjoint.adjoint_apply, map_sub, map_mul,
      freeChange_adjoint_pow x y m]

/-- The constant terms of the relators do not depend on the scalings. -/
theorem exists_rel_coeff_zero (d' : I → k'ˣ) {r : PowerSeries (Free I k)} (h : Rel d a r) :
    ∃ r', Rel d' a r' ∧ coeff 0 r' = freeChange I f (coeff 0 r) := by
  cases h with
  | H_H i j => exact ⟨_, Rel.H_H i j, by simp⟩
  | H_E i j => exact ⟨_, Rel.H_E i j, by simp⟩
  | H_F i j => exact ⟨_, Rel.H_F i j, by simp⟩
  | E_F i j =>
    refine ⟨_, Rel.E_F i j, ?_⟩
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, apply_ite constantCoeff, map_zero,
      Classical.constantCoeff_kRatio, constantCoeff_C]
    rw [apply_ite (freeChange I f), map_zero, map_mul, map_mul]
    simp
  | serre_E i j h =>
    exact ⟨_, Rel.serre_E i j h, by
      simp [coeff_zero_eq_constantCoeff_apply, Classical.constantCoeff_serre,
        freeChange_adjoint_pow]⟩
  | serre_F i j h =>
    exact ⟨_, Rel.serre_F i j h, by
      simp [coeff_zero_eq_constantCoeff_apply, Classical.constantCoeff_serre,
        freeChange_adjoint_pow]⟩

/-- The ideal of the constant terms of the relators placed in the legs. -/
def constTermIdeal (a : I → I → ℤ) (d : I → kˣ) (n : ℕ) :
    TwoSidedIdeal (⨂[k] _ : Fin n, Free I k) :=
  TwoSidedIdeal.span (coeff 0 '' {x | ∃ (i : Fin n) (r : _), Rel d a r ∧ legSeries i r = x})

/-- An element of `constTermIdeal` is the constant term of an element of the relations. -/
theorem exists_mem_relationIdeal_coeff_zero {x : ⨂[k] _ : Fin n, Free I k}
    (hx : x ∈ constTermIdeal a d n) : ∃ y ∈ relationIdeal d a n, coeff 0 y = x := by
  obtain ⟨y, hy, e⟩ := HAdic.exists_mem_span_coeff_zero hx
  refine ⟨y, (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_, e⟩
  exact TwoSidedIdeal.span_mono Set.subset_union_left hy

/-- The constant term of an element of the relations lies in `constTermIdeal`. -/
theorem coeff_zero_mem_constTermIdeal {u : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hu : u ∈ relationIdeal d a n) : coeff 0 u ∈ constTermIdeal a d n := by
  rw [coeff_zero_eq_constantCoeff_apply]
  refine (TwoSidedIdeal.mem_comap constantCoeff).1
    ((?_ : TwoSidedIdeal.span _ ≤ TwoSidedIdeal.comap constantCoeff (constTermIdeal a d n))
      ((TwoSidedIdeal.mem_iInf _).1 hu 1))
  refine TwoSidedIdeal.span_le.2 ?_
  rintro x (hx | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
  · exact TwoSidedIdeal.subset_span ⟨x, hx, coeff_zero_eq_constantCoeff_apply x⟩
  · simp

/-- A change of coefficients sends the constant terms of one presentation into those of the
other. -/
theorem powerChange_mem_constTermIdeal (d' : I → k'ˣ) {x : ⨂[k] _ : Fin n, Free I k}
    (hx : x ∈ constTermIdeal a d n) : powerChange I f n x ∈ constTermIdeal a d' n := by
  refine (TwoSidedIdeal.mem_comap _).1 ((TwoSidedIdeal.span_le.2 ?_ :
    constTermIdeal a d n ≤ TwoSidedIdeal.comap (powerChange I f n) _) hx)
  rintro _ ⟨_, ⟨i, r, hr, rfl⟩, rfl⟩
  obtain ⟨r', hr', e⟩ := exists_rel_coeff_zero (f := f) d' hr
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
  refine TwoSidedIdeal.subset_span ⟨_, ⟨i, r', hr', rfl⟩, ?_⟩
  simp [legSeries, mapAlgHom_apply, -coeff_zero_eq_constantCoeff, e, powerChange,
    -PiTensorProduct.singleAlgHom_apply]

section Change

variable {σ : Type*} {b : σ → Free I k}

/-- Elements which span modulo the constant terms of the relators still do so, and so do their
pure tensors, after a change of coefficients. -/
theorem exists_sub_sum_tprod_freeChange_mem
    (hb : Submodule.span k (Set.range b) ⊔
      (TwoSidedIdeal.span (coeff 0 '' {r | Rel d a r})).asIdeal.restrictScalars k = ⊤)
    (f : k →+* k') (d' : I → k'ˣ) (x : ⨂[k'] _ : Fin n, Free I k') :
    ∃ c : (Fin n → σ) →₀ k', x - (c.sum fun τ r ↦ r • PiTensorProduct.tprod k' fun i ↦
      freeChange I f (b (τ i))) ∈ constTermIdeal a d' n := by
  suffices h : Submodule.span k' (Set.range fun s ↦ freeChange I f (b s)) ⊔
      (TwoSidedIdeal.span (coeff 0 '' {r | Rel d' a r})).asIdeal.restrictScalars k' = ⊤ ∧
      ∀ i, ∀ z ∈ TwoSidedIdeal.span (coeff 0 '' {r | Rel d' a r}),
        PiTensorProduct.singleAlgHom (R := k') (A := fun _ : Fin n ↦ Free I k') i z ∈
          constTermIdeal a d' n by
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1
      ((sup_span_tprod_eq_top h.1 h.2).ge (trivial : x ∈ ⊤))
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hu
    exact ⟨c, by rw [← e, add_sub_cancel_left]; exact TwoSidedIdeal.mem_asIdeal.1 hz⟩
  refine And.intro ?_ fun i x hx ↦ ?_
  · set W := Submodule.span k' (Set.range fun s ↦ freeChange I f (b s)) ⊔
      (TwoSidedIdeal.span (coeff 0 '' {r | Rel d' a r})).asIdeal.restrictScalars k'
    have him : ∀ x : Free I k, freeChange I f x ∈ W := fun x ↦ by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hb.ge (show x ∈ ⊤ from trivial))
      rw [map_add]
      refine W.add_mem ?_ ?_
      · induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨s, rfl⟩ := hy
          exact Submodule.mem_sup_left (Submodule.subset_span ⟨s, rfl⟩)
        | zero => rw [map_zero]; exact zero_mem W
        | add y y' _ _ h h' => rw [map_add]; exact W.add_mem h h'
        | smul c y _ h => rw [freeChange_smul]; exact W.smul_mem _ h
      · refine Submodule.mem_sup_right (TwoSidedIdeal.mem_asIdeal.2 ?_)
        refine (TwoSidedIdeal.mem_comap _).1 ((TwoSidedIdeal.span_le.2 ?_ :
          TwoSidedIdeal.span (coeff 0 '' {r | Rel d a r}) ≤
            TwoSidedIdeal.comap (freeChange I f) _) (TwoSidedIdeal.mem_asIdeal.1 hz))
        rintro _ ⟨r, hr, rfl⟩
        obtain ⟨r', hr', e⟩ := exists_rel_coeff_zero (f := f) d' hr
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
        exact TwoSidedIdeal.subset_span ⟨r', hr', e⟩
    suffices h : ∀ x : Free I k', x ∈ W from eq_top_iff.2 fun x _ ↦ h x
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      rw [Algebra.algebraMap_eq_smul_one, ← map_one (freeChange I f)]
      exact W.smul_mem _ (him 1)
    | grade1 g => rw [← freeChange_ι f g]; exact him _
    | add x y hx hy => exact W.add_mem hx hy
    | mul x y hx hy =>
      obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1 (hx : x ∈ W)
      obtain ⟨v, hv, z', hz', rfl⟩ := Submodule.mem_sup.1 (hy : y ∈ W)
      rw [add_mul]
      refine W.add_mem ?_ (Submodule.mem_sup_right (TwoSidedIdeal.mem_asIdeal.2
        (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mem_asIdeal.1 hz))))
      rw [mul_add]
      refine W.add_mem ?_ (Submodule.mem_sup_right (TwoSidedIdeal.mem_asIdeal.2
        (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mem_asIdeal.1 hz'))))
      clear hx hy
      induction hu using Submodule.span_induction with
      | mem u hu =>
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨s, rfl⟩ := hu
          obtain ⟨s', rfl⟩ := hv
          simp only [← map_mul]
          exact him _
        | zero => rw [mul_zero]; exact zero_mem W
        | add v v' _ _ h h' => rw [mul_add]; exact W.add_mem h h'
        | smul c v _ h => rw [mul_smul_comm]; exact W.smul_mem _ h
      | zero => rw [zero_mul]; exact zero_mem W
      | add u u' _ _ h h' => rw [add_mul]; exact W.add_mem h h'
      | smul c u _ h => rw [smul_mul_assoc]; exact W.smul_mem _ h
  · refine (TwoSidedIdeal.mem_comap _).1 ((TwoSidedIdeal.span_le.2 ?_ :
      TwoSidedIdeal.span (coeff 0 '' {r | Rel d' a r}) ≤ TwoSidedIdeal.comap
        (PiTensorProduct.singleAlgHom (R := k') (A := fun _ : Fin n ↦ Free I k') i) _) hx)
    rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
    refine TwoSidedIdeal.subset_span ⟨_, ⟨i, r, hr, rfl⟩, ?_⟩
    simp [legSeries, mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply]

omit [Algebra ℚ k] [Algebra ℚ k'] in
/-- A change of coefficients of pure tensors. -/
theorem powerChange_tprod (f : k →+* k') (y : Fin n → Free I k) :
    powerChange I f n (PiTensorProduct.tprod k y) =
      PiTensorProduct.tprod k' fun i ↦ freeChange I f (y i) := by
  rw [tprod_eq_prod_single, tprod_eq_prod_single, map_list_prod, List.map_ofFn]
  simp [powerChange, Function.comp_def, -PiTensorProduct.singleAlgHom_apply]

end Change

section Family

variable {Λ : Type*} {size : Λ → ℕ} (φ : ∀ l, MatrixRep a d (size l)) {σ : Type*}
  {b : σ → Free I k}
  (hind : LinearIndependent k fun s (e : Σ l, Fin (size l) × Fin (size l)) ↦
    coeff 0 ((φ e.1).action (b s)) e.2.1 e.2.2)

include hind

/-- Pure tensors of separated elements are independent modulo the constant terms of the
relators. -/
theorem eq_zero_of_sum_smul_tprod_mem {c : (Fin n → σ) →₀ k}
    (h : (c.sum fun τ r ↦ r • PiTensorProduct.tprod k fun i ↦ b (τ i)) ∈ constTermIdeal a d n) :
    c = 0 := by
  obtain ⟨y, hy, e⟩ := exists_mem_relationIdeal_coeff_zero h
  refine linearIndependent_iff.1 (hind.prod_eval n) c (funext fun l ↦ ?_)
  have h0 := congrArg (coeff 0) (extend_kroneckerRep_eq_zero φ (fun i ↦ (l i).1) hy)
  rw [HAdic.coeff_zero_extend, e, map_zero, map_finsuppSum, map_finsuppSum] at h0
  have h1 := congrFun (congrFun h0 fun i ↦ (l i).2.1) fun i ↦ (l i).2.2
  have hk : ∀ τ : Fin n → σ, coeff 0
      (kroneckerRep (fun l ↦ (φ l).action) (fun i ↦ (l i).1)
        (PiTensorProduct.tprod k fun i ↦ b (τ i))) (fun i ↦ (l i).2.1) (fun i ↦ (l i).2.2) =
      ∏ i, coeff 0 ((φ (l i).1).action (b (τ i))) (l i).2.1 (l i).2.2 := fun τ ↦
    (congrFun (congrFun (HAdic.coeff_zero_kroneckerRep_tprod
      (m := fun l ↦ Fin (size l)) (fun l ↦ (φ l).action) _ _) _) _).trans (piKronecker_tprod _ _ _)
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Matrix.sum_apply,
    hk, -coeff_zero_eq_constantCoeff] using h1

/-- Where representations separate, the relations absorb the division by `ℏ`. -/
theorem mem_relationIdeal_of_X_mul
    (hb : Submodule.span k (Set.range b) ⊔
      (TwoSidedIdeal.span (coeff 0 '' {r | Rel d a r})).asIdeal.restrictScalars k = ⊤)
    {y : PowerSeries (⨂[k] _ : Fin n, Free I k)} (hy : X * y ∈ relationIdeal d a n) :
    y ∈ relationIdeal d a n :=
  mem_relationIdeal_of_separates hb φ hind fun l ↦ by
    have h := extend_kroneckerRep_eq_zero φ l hy
    rw [map_mul, HAdic.extend_X] at h
    refine PowerSeries.ext fun N ↦ ?_
    rw [map_zero, ← coeff_succ_X_mul N, h, map_zero]

end Family

/-- Membership in the relations over a ring with rational points that detect zero may be tested
at those points, if at each of them there are separating representations. -/
theorem mem_relationIdeal_of_points {T : Type*} [Nonempty T] (ev : T → k →+* ℚ)
    (hinj : ∀ p, (∀ t, ev t p = 0) → p = 0) {dt : T → I → ℚˣ}
    (hd : ∀ t i, ev t (d i : k) = dt t i)
    (hfam : ∀ t, ∃ (Λ : Type _) (size : Λ → ℕ) (φ : ∀ l, MatrixRep a (dt t) (size l)) (σ : Type _)
      (b : σ → Free I ℚ), Submodule.span ℚ (Set.range b) ⊔
          (TwoSidedIdeal.span (coeff 0 '' {r | Rel (dt t) a r})).asIdeal.restrictScalars ℚ = ⊤ ∧
        LinearIndependent ℚ fun s (e : Σ l, Fin (size l) × Fin (size l)) ↦
          coeff 0 ((φ e.1).action (b s)) e.2.1 e.2.2)
    {x : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hx : ∀ t, seriesChange I (ev t) n x ∈ relationIdeal (dt t) a n) : x ∈ relationIdeal d a n := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨Λ, size, φ, σ, b, hb, hind⟩ := hfam t₀
  have hspan := exists_sub_sum_tprod_freeChange_mem (n := n) hb (algebraMap ℚ k) d
  refine HAdic.mem_closedSpan_of_constantTerms
    (P := fun y ↦ ∀ t, seriesChange I (ev t) n y ∈ relationIdeal (dt t) a n)
    (fun y hy ↦ ?_) (fun y z hy hz t ↦ ?_) (fun y hy t ↦ ?_) hx
  · obtain ⟨c, hz⟩ := hspan (coeff 0 y)
    have hc : c = 0 := Finsupp.ext fun τ ↦ hinj _ fun t ↦ by
      have h₁ := coeff_zero_mem_constTermIdeal (hy t)
      rw [seriesChange, coeff_map] at h₁
      have h₂ := TwoSidedIdeal.sub_mem _ h₁
        (powerChange_mem_constTermIdeal (f := ev t) (dt t) hz)
      rw [map_sub, sub_sub_cancel] at h₂
      -- move to the point `t₀`
      have h₃ := powerChange_mem_constTermIdeal (f := RingHom.id ℚ) (dt t₀) h₂
      have hcb : ∀ x : Free I ℚ, freeChange I (RingHom.id ℚ)
          (freeChange I (ev t) (freeChange I (algebraMap ℚ k) x)) = x := fun x ↦
        DFunLike.congr_fun (free_ringHom_ext (f := RingHom.id ℚ)
          (F := (freeChange I (RingHom.id ℚ)).comp
            ((freeChange I (ev t)).comp (freeChange I (algebraMap ℚ k))))
          (G := RingHom.id _) (fun r ↦ by simp [RingHom.map_rat_algebraMap])
          (fun r ↦ rfl) (fun y ↦ by simp)) x
      have h₄ := eq_zero_of_sum_smul_tprod_mem φ hind
        (c := c.mapRange (ev t) (map_zero _)) (n := n) (by
        rw [Finsupp.sum_mapRange_index
          (h := fun (τ : Fin n → σ) (r : ℚ) ↦ r • PiTensorProduct.tprod ℚ fun i ↦ b (τ i))
          fun _ ↦ zero_smul _ _]
        rw [map_finsuppSum, map_finsuppSum] at h₃
        convert h₃ using 2
        refine funext fun τ ↦ funext fun r ↦ ?_
        simp only [powerChange, tensorPowerChange_smul, RingHom.id_apply]
        congr 1
        simp only [← powerChange.eq_def, powerChange_tprod, hcb])
      simpa using DFunLike.congr_fun h₄ τ
    rw [hc, Finsupp.sum_zero_index, sub_zero] at hz
    exact hz
  · rw [map_sub]
    refine TwoSidedIdeal.sub_mem _ (hy t) (seriesChange_mem_relationIdeal (hd t) ?_)
    exact (TwoSidedIdeal.mem_iInf _).2 fun N ↦ TwoSidedIdeal.span_mono Set.subset_union_left hz
  · obtain ⟨Λ', size', φ', σ', b', hb', hind'⟩ := hfam t
    refine mem_relationIdeal_of_X_mul φ' hind' hb' ?_
    have := hy t
    rwa [map_mul, show seriesChange I (ev t) n X = X from PowerSeries.map_X _] at this

end Canon.FormalQuantumGroup

end
