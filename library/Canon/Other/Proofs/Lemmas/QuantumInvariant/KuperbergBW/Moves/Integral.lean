import Canon.Other.Proofs.Lemmas.HopfAlgebra.RegularCharacter
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Kuperberg

/-!
# The integral behind the circle tensors

For an involutory Hopf algebra of invertible dimension the character integral is two sided and
fixed by the antipode, both regular traces are fixed by the antipode, and the iterated coproduct of
a product is the product of the iterated coproducts, written in coordinates.
-/

open Module Coalgebra

namespace Canon.Kuperberg

noncomputable section

open InvolutoryHopf

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  [IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

/-- The antipode fixes the character integral. -/
theorem antipode_characterIntegral :
    HopfAlgebra.antipode k (characterIntegral k H) = characterIntegral k H := by
  set L := characterIntegral k H
  have hr : ∀ y : H, HopfAlgebra.antipode k L * y =
      counit (R := k) y • HopfAlgebra.antipode k L := fun y => by
    have h := congrArg (HopfAlgebra.antipode k)
      (mul_characterIntegral (k := k) (HopfAlgebra.antipode k y))
    rwa [HopfAlgebra.antipode_mul_antidistrib, IsInvolutoryHopf.antipode_antipode, map_smul,
      HopfAlgebra.counit_antipode] at h
  have h := (hr L).symm.trans (mul_characterIntegral (HopfAlgebra.antipode k L))
  rw [HopfAlgebra.counit_antipode, counit_characterIntegral] at h
  exact smul_right_injective H (NeZero.ne _) h

/-- The character integral is a right integral as well. -/
theorem characterIntegral_mul (y : H) :
    characterIntegral k H * y = counit (R := k) y • characterIntegral k H := by
  have h := congrArg (HopfAlgebra.antipode k)
    (mul_characterIntegral (k := k) (HopfAlgebra.antipode k y))
  rwa [HopfAlgebra.antipode_mul_antidistrib, IsInvolutoryHopf.antipode_antipode, map_smul,
    antipode_characterIntegral, HopfAlgebra.counit_antipode] at h

/-- The regular trace is unchanged by the antipode. -/
theorem regularTrace_antipode (a : H) :
    regularTrace k H (HopfAlgebra.antipode k a) = regularTrace k H a := by
  rw [← regularTrace_algEquiv (bidualAlgEquiv (k := k) (H := H)),
    ← regularTrace_algEquiv (bidualAlgEquiv (k := k) (H := H)) a, regularTrace_dualHopf,
    regularTrace_dualHopf]
  simp only [bidualAlgEquiv, AlgEquiv.ofLinearEquiv_apply, toDual_bidual]
  rw [← DualHopf.toDual_antipode, antipode_characterIntegral]

/-- The regular trace of the character integral is the dimension. -/
theorem regularTrace_characterIntegral :
    regularTrace k H (characterIntegral k H) = (finrank k H : k) := by
  have h : Algebra.lmul k H (characterIntegral k H) =
      (counit : H →ₗ[k] k).smulRight (characterIntegral k H) :=
    LinearMap.ext fun y => characterIntegral_mul y
  rw [regularTrace_apply, h, LinearMap.trace_smulRight, counit_characterIntegral]

omit [Module.Finite k H] [IsInvolutoryHopf k H] [NeZero (finrank k H : k)] in
/-- The iterated coproduct is multiplicative, in coordinates. -/
theorem sum_prod_mul_toDual {ι : Type*} [Fintype ι] (b : Basis ι k H) :
    ∀ {m : ℕ} (φ : Fin m → DualHopf k H) (y z : H),
      ∑ a : Fin m → ι, ∑ c : Fin m → ι, (∏ i, DualHopf.toDual (φ i) (b (a i) * b (c i))) *
          (DualHopf.toDual (List.ofFn fun i => DualHopf.toDual.symm (b.coord (a i))).prod y *
            DualHopf.toDual (List.ofFn fun i => DualHopf.toDual.symm (b.coord (c i))).prod z) =
        DualHopf.toDual (List.ofFn φ).prod (y * z)
  | 0, φ, y, z => by simp [DualHopf.toDual_one]
  | m + 1, φ, y, z => by
    classical
    have hyz : DualHopf.toDual (List.ofFn φ).prod (y * z) =
        ∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k z).index,
          DualHopf.toDual (φ 0) ((ℛ k y).left i * (ℛ k z).left j) *
            DualHopf.toDual (List.ofFn fun l => φ l.succ).prod
              ((ℛ k y).right i * (ℛ k z).right j) := by
      rw [List.ofFn_succ, List.prod_cons, DualHopf.toDual_mul _ _
        (s := (ℛ k y).index ×ˢ (ℛ k z).index)
        (l := fun p => (ℛ k y).left p.1 * (ℛ k z).left p.2)
        (r := fun p => (ℛ k y).right p.1 * (ℛ k z).right p.2) (by
          rw [Bialgebra.comul_mul, ← (ℛ k y).eq, ← (ℛ k z).eq, Finset.sum_mul_sum,
            Finset.sum_product]
          simp), Finset.sum_product]
    have hexp : ∀ u v : H, DualHopf.toDual (φ 0) (u * v) =
        ∑ a, ∑ c, DualHopf.toDual (φ 0) (b a * b c) * (b.coord a u * b.coord c v) := fun u v => by
      conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v, Finset.sum_mul_sum]
      simp only [map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul, Basis.coord_apply]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => mul_comm _ _
    have hP : ∀ (a₀ : ι) (a : Fin m → ι) (u : H),
        DualHopf.toDual (List.ofFn fun i =>
            DualHopf.toDual.symm (b.coord (Fin.cons (α := fun _ => ι) a₀ a i))).prod u =
          ∑ i ∈ (ℛ k u).index, b.coord a₀ ((ℛ k u).left i) * DualHopf.toDual (List.ofFn fun i =>
            DualHopf.toDual.symm (b.coord (a i))).prod ((ℛ k u).right i) := fun a₀ a u => by
      simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
        DualHopf.toDual_mul _ _ (ℛ k u).eq, LinearEquiv.apply_symm_apply]
    rw [hyz, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg₂ (· * ·) (hexp ((ℛ k y).left i) ((ℛ k z).left j))
          (sum_prod_mul_toDual b (fun l => φ l.succ) ((ℛ k y).right i) ((ℛ k z).right j)).symm,
      ← Fintype.sum_prod_type',
      ← ((Fin.consEquiv fun _ => ι).prodCongr (Fin.consEquiv fun _ => ι)).sum_comp]
    simp only [Equiv.prodCongr_apply, Prod.map, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, hP]
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    simp only [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun x => (x.2.2.2.2.2, x.2.2.2.2.1, x.2.1, x.2.2.2.1, x.1, x.2.2.1))
      (fun x => (x.2.2.2.2.1, x.2.2.1, x.2.2.2.2.2, x.2.2.2.1, x.2.1, x.1))
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      fun x _ => by ring
    all_goals intro x hx
    all_goals simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true] at hx ⊢
    exacts [⟨hx.2, hx.1⟩, ⟨hx.2, hx.1⟩]

end

end Canon.Kuperberg
