import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.Artin.Combing
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Operator
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleOperator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredConjugation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Weyl.Specialisation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.YangBaxter

/-!
# Stabilisation of coloured braids

At a transcendental parameter a stabilisation multiplies the coloured number in Weyl modules by
the twist of the colour of the doubled strand, with the sign of the new crossing.

## Main results

* `Canon.LusztigSpecialisation.IsColouredInvariant.stabilisation`
-/

noncomputable section

open TensorProduct

namespace Canon

section PartialTrace

variable {k M W : Type*} [CommRing k]
  [AddCommGroup M] [Module k M] [Module.Free k M] [Module.Finite k M]
  [AddCommGroup W] [Module k W] [Module.Free k W] [Module.Finite k W]

/-- The partial trace of an operator carried to a module containing the first one as a summand. -/
theorem partialTraceRight_map_comp_map (ι : M →ₗ[k] W) (π : W →ₗ[k] M)
    (hπι : π ∘ₗ ι = LinearMap.id) (G : Module.End k (M ⊗[k] M)) :
    partialTraceRight (TensorProduct.map ι ι ∘ₗ G ∘ₗ TensorProduct.map π π) =
      ι ∘ₗ partialTraceRight G ∘ₗ π := by
  induction G using endTensor_induction with
  | zero => simp
  | map p q =>
    rw [show TensorProduct.map ι ι ∘ₗ TensorProduct.map p q ∘ₗ TensorProduct.map π π =
        TensorProduct.map (ι ∘ₗ p ∘ₗ π) (ι ∘ₗ q ∘ₗ π) from
      TensorProduct.ext' fun x y => by simp,
      partialTraceRight_map, partialTraceRight_map, LinearMap.trace_comp_comm' (q ∘ₗ π) ι,
      LinearMap.comp_assoc, hπι, LinearMap.comp_id, LinearMap.smul_comp, LinearMap.comp_smul]
  | add F G hF hG => simp [LinearMap.add_comp, LinearMap.comp_add, hF, hG]

/-- An operator that restricts to a summand has on it the partial trace of the restriction. -/
theorem partialTraceRight_mul_of_restrict (ι : M →ₗ[k] W) (π : W →ₗ[k] M)
    (hπι : π ∘ₗ ι = LinearMap.id) {C : Module.End k (W ⊗[k] W)} {C₀ : Module.End k (M ⊗[k] M)}
    (hC : C ∘ₗ TensorProduct.map ι ι = TensorProduct.map ι ι ∘ₗ C₀) (K : Module.End k M) {θ : k}
    (h₀ : partialTraceRight (C₀ ∘ₗ K.lTensor M) = θ • 1) :
    partialTraceRight (C ∘ₗ (ι ∘ₗ K ∘ₗ π).lTensor W) * (ι ∘ₗ K ∘ₗ π) = θ • (ι ∘ₗ K ∘ₗ π) := by
  rw [← partialTraceRight_mul_rTensor,
    show (C ∘ₗ (ι ∘ₗ K ∘ₗ π).lTensor W) * LinearMap.rTensor W (ι ∘ₗ K ∘ₗ π) =
        (C ∘ₗ TensorProduct.map ι ι) ∘ₗ
          (TensorProduct.map K K ∘ₗ TensorProduct.map π π) from
      TensorProduct.ext' fun x y => by simp,
    hC, LinearMap.comp_assoc, ← LinearMap.comp_assoc (TensorProduct.map π π) (TensorProduct.map K K) C₀,
    partialTraceRight_map_comp_map ι π hπι,
    show C₀ ∘ₗ TensorProduct.map K K = (C₀ ∘ₗ K.lTensor M) * LinearMap.rTensor M K from
      TensorProduct.ext' fun x y => by simp,
    partialTraceRight_mul_rTensor, h₀, smul_one_mul, LinearMap.smul_comp, LinearMap.comp_smul]

end PartialTrace

namespace LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k]
  {ζ s : kˣ} {J : Type*} [Fintype J] {g : J → I → ℕ}

open BraidGroup

/-- A stabilisation that repeats the colour of the last strand multiplies the coloured number by
the twist of that colour to the sign of the new crossing. -/
theorem IsColouredInvariant.stabilisation (hζ : Function.Injective (evalLaurent ζ))
    (hD : D.IsFiniteType) (hs : s ^ D.weightDenominator = ζ) {n : ℕ} {β : BraidGroup (n + 1)}
    {colour : Fin (n + 1) → J} {x : k}
    (hx : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour x) (o : Bool) :
    IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j))
      (BraidGroup.stabilization n.succ_pos β o) (Fin.snoc colour (colour (Fin.last n)))
      (((s ^ ((if o then (1 : ℤ) else -1) * weylTwistExponent D (g (colour (Fin.last n)))) : kˣ) :
        k) * x) := by
  classical
  obtain ⟨-, hfd, hV, hc, word, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  have : ∀ j, FiniteDimensional k (WeylModule D ζ (g j)) := fun j => finiteDimensional_weylModule hD
  obtain ⟨-, hw, hT, -, -⟩ := id hR
  obtain rfl := hR.eq_of_isFiniteType hD (isRMatrixAction_rMatrixOperator hD hw hT hT hs)
  have hbij := bijective_rMatrixOperator (s := s) hD hw hT hT
  obtain ⟨ρ', hρ'⟩ := hR.exists_braidHom_weylProduct g hD hbij (n + 2)
  set j := colour (Fin.last n) with hj
  set W := ∀ l, WeylModule D ζ (g l)
  let cR := (LinearEquiv.ofBijective _ hbij).trans (TensorProduct.comm k W W)
  set c : Module.End k (W ⊗[k] W) :=
    (TensorProduct.comm k W W).toLinearMap ∘ₗ rMatrixOperator word s hT hT with hcdef
  have hcR : cR.toLinearMap = c := rfl
  obtain ⟨e, ⟨⟨R₀, hR₀, he⟩, hμ, hb⟩, ha⟩ :=
    exists_isModuleOperator_weylModule hζ (n := g j) (s := s) hD hs hw
  let ι : WeylModule D ζ (g j) →ₗ[k] W := LinearMap.single k (fun l => WeylModule D ζ (g l)) j
  have hnat : c ∘ₗ TensorProduct.map ι ι = TensorProduct.map ι ι ∘ₗ e.R.toLinearMap := by
    have h := hR₀.comp_map hR
      (LinearMap.single (LusztigSpecialisation D ζ) (fun l => WeylModule D ζ (g l)) j)
      (LinearMap.single (LusztigSpecialisation D ζ) (fun l => WeylModule D ζ (g l)) j)
    rw [he, hcdef, LinearMap.comp_assoc]
    erw [h]
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, TensorProduct.map_comp_comm_eq]
    rfl
  have hnat' : cR.symm.toLinearMap ∘ₗ TensorProduct.map ι ι =
      TensorProduct.map ι ι ∘ₗ e.R.symm.toLinearMap := LinearMap.ext fun z => by
    have h := LinearMap.congr_fun hnat (e.R.symm z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      ← hcR] at h ⊢
    rw [← h, LinearEquiv.symm_apply_apply]
  have hP : colouredPivot D ζ (fun l => WeylModule D ζ (g l)) j =
      ι ∘ₗ e.μ.toLinearMap ∘ₗ LinearMap.proj j := LinearMap.ext fun v => by
    rw [colouredPivot_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hμ, LinearMap.proj_apply]
    rfl
  have hπι : LinearMap.proj j ∘ₗ ι = LinearMap.id := LinearMap.proj_comp_single_same k _ j
  -- the operator on the new crossing and its partial trace against the pivot of the colour
  obtain ⟨T, hT', hσ⟩ : ∃ T : Module.End k (W ⊗[k] W),
      partialTraceRight (T ∘ₗ (colouredPivot D ζ (fun l => WeylModule D ζ (g l)) j).lTensor W) *
          colouredPivot D ζ (fun l => WeylModule D ζ (g l)) j =
        ((s ^ ((if o then (1 : ℤ) else -1) * weylTwistExponent D (g j)) : kˣ) : k) •
          colouredPivot D ζ (fun l => WeylModule D ζ (g l)) j ∧
      (ρ' (cond o (σ (Fin.last n)) (σ (Fin.last n))⁻¹)).val =
        pairMap T (Fin.castSucc_ne_last (Fin.last n)) := by
    rw [hP]
    cases o
    · refine ⟨cR.symm.toLinearMap, partialTraceRight_mul_of_restrict ι _ hπι hnat' _ ?_, ?_⟩
      · rw [e.partialTrace_R_symm, hb, mul_one, ha, if_neg Bool.false_ne_true, neg_one_mul,
          zpow_neg]
      · rw [cond_false, map_inv]
        refine Units.inv_eq_of_mul_eq_one_right ?_
        rw [hρ']
        show pairMap cR.toLinearMap (Fin.castSucc_ne_last (Fin.last n)) * _ = 1
        rw [← pairMap_mul, Module.End.mul_eq_comp, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self]
        exact pairMap_one _
    · refine ⟨c, partialTraceRight_mul_of_restrict ι _ hπι hnat _ ?_, hρ' _⟩
      rw [e.partialTrace_R, hb, mul_one, ha, if_pos rfl, one_mul]
  refine .of_trace ⟨hD, hfd, hV, fun p => ?_, word, _, ρ', hR, hρ', ?_⟩
  · -- the stabilised permutation moves the last position to one of the same colour
    have hσp : toPerm (cond o (σ (Fin.last n)) (σ (Fin.last n))⁻¹) =
        Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := by
      cases o
      · rw [cond_false, map_inv, toPerm_σ, Equiv.swap_inv]
        rfl
      · rw [cond_true, toPerm_σ]
        rfl
    rw [BraidGroup.stabilization, map_mul, Equiv.Perm.mul_apply]
    erw [hσp]
    rcases Fin.eq_castSucc_or_eq_last p with ⟨q, rfl⟩ | rfl
    · rcases eq_or_ne q (Fin.last n) with rfl | hq
      · rw [Equiv.swap_apply_left]
        erw [toPerm_inclusion_last (n + 1) β]
        simp [j]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hq (Fin.castSucc_injective _ h))
          (Fin.castSucc_ne_last _)]
        erw [toPerm_inclusion_castSucc (n + 1) β]
        simpa using hc q
    · rw [Equiv.swap_apply_right]
      erw [toPerm_inclusion_castSucc (n + 1) β]
      simpa [hj] using hc (Fin.last n)
  · rw [BraidGroup.stabilization, map_mul ρ', Units.val_mul]
    erw [hσ]
    rw [← LinearEquiv.symm_apply_apply
        (EnhancedYangBaxterOperator.snocEquiv (k := k) (V := W) (n + 1)).conj
        (ρ' (inclusion (n + 1).le_succ β)).val,
      EnhancedYangBaxterOperator.snocEquiv_conj_inclusion hρ hρ' β]
    refine ((EnhancedYangBaxterOperator.trace_mul_pairMap_last (ρ β).val T
      (fun p => colouredPivot D ζ (fun l => WeylModule D ζ (g l))
        (Fin.snoc (α := fun _ => J) colour (colour (Fin.last n)) p))
      ((s ^ ((if o then (1 : ℤ) else -1) * weylTwistExponent D (g j)) : kˣ) : k) ?_
        (Fin.castSucc_ne_last _)).trans ?_).symm
    · simpa [hj] using hT'
    · simp

end LusztigSpecialisation

end Canon
