import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.Decomposition
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredConjugation
import Canon.Other.Proofs.Lemmas.Knot.ClosureWrithe
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleModule.Operator

/-!
# The number of a closed braid that is a knot splits over the simple summands

On a module of type one the trace of a braid whose permutation is one cycle, against the pivot,
only sees the colourings of the strands by one simple summand: it is the sum of the traces on the
tensor powers of the summands.
-/

noncomputable section

open TensorProduct

namespace Canon

/-- A pair of maps that intertwines two operators on two factors intertwines their extensions to
two places of tensor powers. -/
lemma pairMap_mul_map_of_comp {k M N : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] {ι : Type*} [DecidableEq ι]
    {T : Module.End k (M ⊗[k] M)} {T' : Module.End k (N ⊗[k] N)} {i j : ι} (hij : i ≠ j)
    (f : M →ₗ[k] N) (hT : T' ∘ₗ TensorProduct.map f f = TensorProduct.map f f ∘ₗ T) :
    pairMap T' hij ∘ₗ PiTensorProduct.map (fun _ : ι => f) =
      PiTensorProduct.map (fun _ : ι => f) ∘ₗ pairMap T hij := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, pairMap_tprod,
    PiTensorProduct.map_tprod]
  have e := LinearMap.congr_fun hT (v i ⊗ₜ v j)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at e
  rw [e]
  generalize T (v i ⊗ₜ v j) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp only [TensorProduct.map_tmul, insertPair_tmul, PiTensorProduct.map_tprod]
    refine congrArg _ (funext fun l => ?_)
    rcases eq_or_ne l j with rfl | hj
    · simp
    rcases eq_or_ne l i with rfl | hi
    · simp [Function.update_of_ne hj]
    simp [Function.update_of_ne hj, Function.update_of_ne hi]
  | add p q hp hq => simp only [map_add, hp, hq]

namespace LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ s : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
  {m : ℕ} {W : Fin m → Submodule (LusztigSpecialisation D ζ) V}
  {ι : ∀ i, W i →ₗ[LusztigSpecialisation D ζ] V} {p : ∀ i, V →ₗ[LusztigSpecialisation D ζ] W i}
  (hW : ∀ i, IsSimpleModule (LusztigSpecialisation D ζ) (W i) ∧ FiniteDimensional k (W i) ∧
    IsTypeOne D ζ (W i))
  (hpι : ∀ i w, p i (ι i w) = w) (hpι' : ∀ i j w, i ≠ j → p i (ι j w) = 0)
  (hιp : ∀ v, ∑ i, ι i (p i v) = v)

omit [FiniteDimensional k V] in
include hW hιp in
/-- A sum of simple modules is generated under the `F i` by singular vectors. -/
lemma isFGenerated_of_decomposition (hD : D.IsFiniteType) : IsFGenerated D hζ V := by
  intro S htop hF
  refine eq_top_iff.2 fun v _ => hιp v ▸ S.sum_mem fun i _ => ?_
  have := (hW i).1
  have := (hW i).2.1
  obtain ⟨top, bot, u, h⟩ := exists_hasExtremeWeights (V := W i) hζ hD (hW i).2.2
  have hact : ∀ (x : GenericQuantumGroup D) (w : W i),
      genericAction D hζ V x (ι i w) = ι i (genericAction D hζ (W i) x w) :=
    fun x w => ((ι i).map_smul (genericHom D hζ x) w).symm
  have hS := h.isFGenerated hζ (hW i).2.2 (S.comap ((ι i).restrictScalars k))
    (fun μ w hw hE => htop μ _ (by
        rw [mem_weightSpace] at hw ⊢
        exact ⟨fun j => by
            rw [LinearMap.coe_restrictScalars, ← map_smul, hw.1 j, (ι i).map_smul_of_tower],
          fun j t => by
            rw [LinearMap.coe_restrictScalars, ← map_smul, hw.2 j t, (ι i).map_smul_of_tower]⟩)
      fun j => by rw [LinearMap.coe_restrictScalars, hact, hE j, map_zero])
    fun j w hw => by
      simp only [Submodule.mem_comap, LinearMap.coe_restrictScalars, ← hact] at hw ⊢
      exact hF j _ hw
  exact (hS ▸ Submodule.mem_top : p i v ∈ S.comap ((ι i).restrictScalars k))

include hζ hW hpι hpι' hιp in
/-- The one-colour number of a braid with exponent sum zero and one cycle is the sum of the
numbers of the simple summands. -/
theorem isColouredInvariant_sum_invariant (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hV : IsTypeOne D ζ V) {n : ℕ} (β : BraidGroup n)
    (hn : 0 < n) (hcycle : ∀ a b, (BraidGroup.toPerm β).SameCycle a b)
    (hexp : BraidGroup.exponentSum β = 1) (word : Fin m → List I)
    (e : haveI := fun i => (hW i).2.1; ∀ i, EnhancedYangBaxterOperator k (W i))
    (he : haveI := fun i => (hW i).2.1; ∀ i, IsModuleOperator D ζ s (W i) (word i) (e i)) :
    IsColouredInvariant D ζ s (fun _ : Unit => V) β (fun _ => ())
      (haveI := fun i => (hW i).2.1; ∑ i, (e i).invariant β) := by
  classical
  have := fun i => (hW i).2.1
  obtain ⟨w₀, hw₀⟩ := hD.exists_isLongestWord
  obtain ⟨R, hR, hbij, -⟩ := exists_isRMatrixAction hζ hD hs hw₀ hV hV
  obtain ⟨ρ, hρ⟩ := hR.exists_braidHom hζ hD
    (isFGenerated_of_decomposition hζ hW hιp hD) hbij n
  convert hR.isColouredInvariant hD hV hρ β using 1
  set P := DistribSMul.toLinearMap k V (pivotalElement D ζ)
  set q : Fin m → (V →ₗ[LusztigSpecialisation D ζ] V) := fun i => ι i ∘ₗ p i with hq
  let Q : (Fin n → Fin m) → Module.End k (⨂[k] _ : Fin n, V) :=
    fun f => PiTensorProduct.map fun r => (q (f r)).restrictScalars k
  set μ := PiTensorProduct.map (fun _ : Fin n => P) with hμdef
  have hsum : μ = ∑ f : Fin n → Fin m, Q f * μ := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, Module.End.mul_apply,
      Q, hμdef, PiTensorProduct.map_tprod, LinearMap.coe_restrictScalars]
    rw [← MultilinearMap.map_sum (PiTensorProduct.tprod k) fun r i => q i (P (v r))]
    exact congrArg _ (funext fun r => (hιp _).symm)
  have hqq : ∀ a b v, q a (q b v) = if a = b then q b v else 0 := fun a b v => by
    split_ifs with h
    · subst h; simp [q, hpι]
    · simp [q, hpι' a b _ h]
  have hμQ : ∀ f, μ * Q f = Q f * μ := fun f => by
    rw [hμdef, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
    refine congrArg _ (funext fun r => LinearMap.ext fun v => ?_)
    exact ((q (f r)).map_smul (pivotalElement D ζ) v).symm
  have hQQ : ∀ f, Q f * Q f = Q f := fun f => by
    simp only [Q, ← PiTensorProduct.map_mul]
    refine congrArg _ (funext fun r => LinearMap.ext fun v => ?_)
    simp [hqq]
  have hperm : ∀ (γ : BraidGroup n) (f : Fin n → Fin m),
      (ρ γ : Module.End k (⨂[k] _ : Fin n, V)) * Q f =
        Q (fun r => f ((BraidGroup.toPerm γ).symm r)) *
          (ρ γ : Module.End k (⨂[k] _ : Fin n, V)) := by
    intro γ
    have hgen : ∀ (i : Fin (n - 1)) (f : Fin n → Fin m),
        (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, V)) * Q f =
          Q (fun r => f (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) r)) *
            (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, V)) := fun i f => by
      rw [hρ i]
      refine pairMap_mul_map _ (fun r => (q (f r)).restrictScalars k)
        (TensorProduct.ext' fun u v => ?_)
      have h := LinearMap.congr_fun
        (hR.comp_map hR (q (f (BraidGroup.left i))) (q (f (BraidGroup.right i)))) (u ⊗ₜ v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
      rw [h, TensorProduct.map_comm]
    induction γ using BraidGroup.induction_on with
    | one => intro f; simp [← Equiv.Perm.inv_def]
    | σ_mul i b hb =>
      intro f
      rw [map_mul, Units.val_mul, mul_assoc, hb, ← mul_assoc, hgen, mul_assoc, map_mul,
        BraidGroup.toPerm_σ, Equiv.Perm.mul_def]
      simp [Equiv.symm_swap]
    | inv_σ_mul i b hb =>
      intro f
      have h := hgen i (fun r => f ((BraidGroup.toPerm b).symm
        (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) r)))
      simp only [Equiv.swap_apply_self] at h
      rw [map_mul, Units.val_mul, mul_assoc, hb, ← mul_assoc, map_inv,
        show (fun r => f ((BraidGroup.toPerm ((BraidGroup.σ i)⁻¹ * b)).symm r)) =
          fun r => f ((BraidGroup.toPerm b).symm
            (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) r)) from funext fun r => by
          simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]]
      rw [← mul_assoc (Q _)]
      congr 1
      rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_assoc, Units.mul_inv, mul_one]
  have htr : ∀ f : Fin n → Fin m,
      LinearMap.trace k _ ((ρ β : Module.End k (⨂[k] _ : Fin n, V)) * (Q f * μ)) =
        if ∀ r, f r = f ⟨0, hn⟩ then (e (f ⟨0, hn⟩)).invariant β else 0 := by
    intro f
    split_ifs with hconst
    · set a := f ⟨0, hn⟩
      set Φ := PiTensorProduct.map (fun _ : Fin n => (ι a).restrictScalars k) with hΦ
      set Ψ := PiTensorProduct.map (fun _ : Fin n => (p a).restrictScalars k) with hΨ
      obtain ⟨⟨R', hR', hc⟩, hμe, hb⟩ := he a
      have hμa : Q f * μ =
          Φ ∘ₗ PiTensorProduct.map (fun _ : Fin n => (e a).μ.toLinearMap) ∘ₗ Ψ := by
        simp only [Q, hμdef, hΦ, hΨ, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_comp]
        refine congrArg _ (funext fun r => LinearMap.ext fun v => ?_)
        simp [hconst r, q, P, hμe, a, map_smul]
      have hbraid : ∀ γ : BraidGroup n, (ρ γ : Module.End k (⨂[k] _ : Fin n, V)) ∘ₗ Φ =
          Φ ∘ₗ ((e a).braidRep n γ : Module.End k (⨂[k] _ : Fin n, W a)) := by
        intro γ
        have hgen : ∀ i : Fin (n - 1),
            (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, V)) ∘ₗ Φ =
              Φ ∘ₗ ((e a).braidRep n (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, W a)) :=
          fun i => by
          rw [hρ i, (e a).braidRep_σ, hc]
          refine pairMap_mul_map_of_comp _ _ (TensorProduct.ext' fun u v => ?_)
          have hR₀ : IsRMatrixAction D ζ s (word a) V V R := by
            obtain ⟨R₁, hR₁, -, -⟩ := exists_isRMatrixAction hζ hD hs hR'.2.1 hV hV
            exact hR.eq_of_isFiniteType hD hR₁ ▸ hR₁
          have h := LinearMap.congr_fun (hR'.comp_map hR₀ (ι a) (ι a)) (u ⊗ₜ v)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
          rw [h, TensorProduct.map_comm]
        induction γ using BraidGroup.induction_on with
        | one => simp [Module.End.one_eq_id]
        | σ_mul i b hb =>
          rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Module.End.mul_eq_comp,
            Module.End.mul_eq_comp, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc, hgen,
            LinearMap.comp_assoc]
        | inv_σ_mul i b hb =>
          rw [map_mul, map_mul, map_inv, map_inv, Units.val_mul, Units.val_mul,
            Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, hb,
            ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
          congr 1
          refine LinearMap.ext fun z => ?_
          have h := LinearMap.congr_fun (hgen i) ((((e a).braidRep n (BraidGroup.σ i))⁻¹ :
            (Module.End k (⨂[k] _ : Fin n, W a))ˣ).val z)
          simp only [LinearMap.comp_apply] at h ⊢
          rw [← Module.End.mul_apply (((e a).braidRep n (BraidGroup.σ i)).val),
            Units.mul_inv, Module.End.one_apply] at h
          rw [← h, ← Module.End.mul_apply ((ρ (BraidGroup.σ i))⁻¹).val, Units.inv_mul,
            Module.End.one_apply]
      have hΨΦ : Ψ ∘ₗ Φ = LinearMap.id := by
        rw [hΦ, hΨ, ← PiTensorProduct.map_comp]
        rw [show (fun _ : Fin n => (p a).restrictScalars k ∘ₗ (ι a).restrictScalars k) =
          fun _ => LinearMap.id from funext fun _ => LinearMap.ext (hpι a), PiTensorProduct.map_id]
      rw [hμa, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hbraid, LinearMap.comp_assoc,
        LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.comp_assoc, hΨΦ,
        LinearMap.comp_id, EnhancedYangBaxterOperator.invariant, hexp, toAdd_one, neg_zero,
        zpow_zero, hb, one_pow, inv_one, mul_one, Units.val_one, one_mul, Module.End.mul_eq_comp]
    · set σ := BraidGroup.toPerm β
      obtain ⟨r, hr⟩ : ∃ r, f (σ.symm r) ≠ f r := by
        by_contra! hfix
        refine hconst fun r => ?_
        obtain ⟨j, hj⟩ := (hcycle r ⟨0, hn⟩).exists_nat_pow_eq
        rw [← hj]
        clear hj
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ← hfix (σ _), Equiv.symm_apply_apply, ih]
      have h0 : Q f * μ * Q (fun r => f (σ.symm r)) = 0 := by
        rw [mul_assoc, hμQ, ← mul_assoc]
        refine mul_eq_zero_of_left ?_ _
        simp only [Q, ← PiTensorProduct.map_mul]
        refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
        simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
          LinearMap.zero_apply]
        refine MultilinearMap.map_coord_zero _ r ?_
        simp [hqq, hr.symm]
      calc LinearMap.trace k _ ((ρ β : Module.End k (⨂[k] _ : Fin n, V)) * (Q f * μ))
          = LinearMap.trace k _ (Q (fun r => f (σ.symm r)) *
              ((ρ β : Module.End k (⨂[k] _ : Fin n, V)) * (Q f * μ))) := by
            rw [← mul_assoc (Q _), ← hperm, mul_assoc, ← mul_assoc (Q f) (Q f), hQQ]
        _ = 0 := by
            rw [LinearMap.trace_mul_comm, mul_assoc, h0, mul_zero, map_zero]
  rw [hsum, Finset.mul_sum, map_sum, Finset.sum_congr rfl fun f _ => htr f, ← Finset.sum_filter]
  exact Finset.sum_nbij' (fun a _ => a) (fun f => f ⟨0, hn⟩) (by simp) (by simp) (fun _ _ => rfl)
    (fun f hf => funext fun r => ((Finset.mem_filter.1 hf).2 r).symm) fun _ _ => rfl

end LusztigSpecialisation

end Canon

end
