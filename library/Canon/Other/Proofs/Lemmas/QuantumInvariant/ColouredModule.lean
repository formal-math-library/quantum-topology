import Canon.Other.Proofs.Lemmas.QuantumGroup.PiRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.QuantumInvariant.ColouredModuleInvariant
import Canon.Other.Proofs.QuantumInvariant.ModuleInvariant
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Coloured invariants

A coloured number is unique in finite type, whatever the parameter; those of the trivial braid are
products of quantum dimensions, and with one colour
the coloured number is the framed number of the module.
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I} {J : Type*} {V : J → Type*} [∀ j, AddCommGroup (V j)]
  [∀ j, Module k (V j)] [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)]

variable [Fintype J] [DecidableEq J]

omit [Fintype I] [Fintype J] in
/-- On a pure tensor of colours the pivot of a colour acts on that colour alone. -/
lemma colouredPivot_apply (j : J) (v : ∀ l, V l) :
    colouredPivot D ζ V j v = Pi.single j (pivotalElement D ζ • v j) := by
  simp only [colouredPivot, LinearMap.comp_apply, LinearMap.proj_apply,
    DistribSMul.toLinearMap_apply, LinearMap.coe_single]
  congr!

omit [Fintype I] [DecidableEq J] in
/-- The trace of the pivot of a colour is the quantum dimension of that colour. -/
lemma trace_colouredPivot [∀ j, FiniteDimensional k (V j)] (j : J) :
    LinearMap.trace k (∀ l, V l) (colouredPivot D ζ V j) =
      LinearMap.trace k (V j) (DistribSMul.toLinearMap k (V j) (pivotalElement D ζ)) := by
  rw [colouredPivot, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp

omit [CharZero k] in
/-- The trace of a tensor product of endomorphisms is the product of the traces. -/
lemma trace_piTensorMap {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M] {n : ℕ}
    (f : Fin n → Module.End k M) :
    LinearMap.trace k (⨂[k] _ : Fin n, M) (PiTensorProduct.map f) =
      ∏ i, LinearMap.trace k M (f i) := by
  classical
  let b := Module.finBasis k M
  rw [LinearMap.trace_eq_matrix_trace k (Basis.piTensorProduct fun _ => b)]
  simp only [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, Finset.prod_univ_sum,
    Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, PiTensorProduct.map_tprod]

omit [Fintype J] [DecidableEq J] in
/-- For a datum of finite type the value of one word and braid action is the number, as all of
them agree. -/
theorem IsColouredInvariant.of_trace {n : ℕ} {β : BraidGroup n} {colour : Fin n → J} {x : k}
    (h : D.IsFiniteType ∧ FiniteDimensional k (∀ l, V l) ∧ (∀ j, IsTypeOne D ζ (V j)) ∧
      (∀ p, colour (BraidGroup.toPerm β p) = colour p) ∧
      ∃ (word : List I) (R : (∀ l, V l) ⊗[k] (∀ l, V l) →ₗ[k] (∀ l, V l) ⊗[k] (∀ l, V l))
        (ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, ∀ l, V l))ˣ),
        IsRMatrixAction D ζ s word (∀ l, V l) (∀ l, V l) R ∧
        (∀ i, (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) =
          pairMap ((TensorProduct.comm k (∀ l, V l) (∀ l, V l)).toLinearMap ∘ₗ R)
            (EnhancedYangBaxterOperator.left_ne_right i)) ∧
        x = LinearMap.trace k (⨂[k] _ : Fin n, ∀ l, V l)
          ((ρ β : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) *
            PiTensorProduct.map fun p => colouredPivot D ζ V (colour p))) :
    IsColouredInvariant D ζ s V β colour x := by
  obtain ⟨hD, hfd, hV, hc, word, R, ρ, hR, hρ, rfl⟩ := h
  refine ⟨hD, hfd, hV, hc, ⟨word, R, ρ, hR, hρ⟩, fun word' R' ρ' h' => ?_⟩
  obtain rfl := hR.eq_of_isFiniteType hD h'.1
  obtain rfl : ρ = ρ' := BraidGroup.hom_ext fun i => Units.ext ((hρ i).trans (h'.2 i).symm)
  rfl

omit [Fintype J] [DecidableEq J] in
/-- A coloured number is the trace along the braid action of some word. -/
theorem IsColouredInvariant.exists_eq_trace {n : ℕ} {β : BraidGroup n} {colour : Fin n → J} {x : k}
    (h : IsColouredInvariant D ζ s V β colour x) :
    D.IsFiniteType ∧ FiniteDimensional k (∀ l, V l) ∧ (∀ j, IsTypeOne D ζ (V j)) ∧
      (∀ p, colour (BraidGroup.toPerm β p) = colour p) ∧
      ∃ (word : List I) (R : (∀ l, V l) ⊗[k] (∀ l, V l) →ₗ[k] (∀ l, V l) ⊗[k] (∀ l, V l))
        (ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, ∀ l, V l))ˣ),
        IsRMatrixAction D ζ s word (∀ l, V l) (∀ l, V l) R ∧
        (∀ i, (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) =
          pairMap ((TensorProduct.comm k (∀ l, V l) (∀ l, V l)).toLinearMap ∘ₗ R)
            (EnhancedYangBaxterOperator.left_ne_right i)) ∧
        x = LinearMap.trace k (⨂[k] _ : Fin n, ∀ l, V l)
          ((ρ β : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) *
            PiTensorProduct.map fun p => colouredPivot D ζ V (colour p)) := by
  obtain ⟨hD, hfd, hV, hc, ⟨word, R, ρ, h⟩, hx⟩ := h
  exact ⟨hD, hfd, hV, hc, word, R, ρ, h.1, h.2, hx word R ρ h⟩

omit [DecidableEq J] in
/-- On the trivial braid every coloured number is the product of the quantum dimensions of the
colours of the strands. -/
lemma IsColouredInvariant.eq_prod_one {n : ℕ} {colour : Fin n → J} {x : k}
    (h : IsColouredInvariant D ζ s V 1 colour x) :
    x = ∏ p, LinearMap.trace k (V (colour p))
      (DistribSMul.toLinearMap k (V (colour p)) (pivotalElement D ζ)) := by
  obtain ⟨-, hfd, -, -, _, _, ρ, -, -, rfl⟩ := h.exists_eq_trace
  have : ∀ j, FiniteDimensional k (V j) := fun j =>
    Module.Finite.of_surjective (LinearMap.proj j) (Function.surjective_eval j)
  rw [map_one, Units.val_one, one_mul, trace_piTensorMap]
  exact Finset.prod_congr rfl fun p _ => trace_colouredPivot _

omit [Fintype J] [DecidableEq J] in
/-- For a datum of finite type a coloured braid has at most one number: the choice of the reduced
word of the longest element does not matter. -/
theorem IsColouredInvariant.unique (_hD : D.IsFiniteType) {n : ℕ} {β : BraidGroup n}
    {colour : Fin n → J} {x y : k} (hx : IsColouredInvariant D ζ s V β colour x)
    (hy : IsColouredInvariant D ζ s V β colour y) : x = y := by
  obtain ⟨-, -, -, -, ⟨word, R, ρ, h⟩, hx⟩ := hx
  exact (hx word R ρ h).trans (hy.2.2.2.2.2 word R ρ h).symm

section Monochrome

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (LusztigSpecialisation D ζ) M]
  [IsScalarTower k (LusztigSpecialisation D ζ) M]

/-- With one colour the coloured number is the trace of the braid against the pivot. -/
lemma IsRMatrixAction.isColouredInvariant [FiniteDimensional k M] (hD : D.IsFiniteType)
    {R : M ⊗[k] M →ₗ[k] M ⊗[k] M} (hR : IsRMatrixAction D ζ s word M M R)
    (hM : IsTypeOne D ζ M) {n : ℕ} {ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, M))ˣ}
    (hρ : ∀ i, (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, M)) =
      pairMap ((TensorProduct.comm k M M).toLinearMap ∘ₗ R)
        (EnhancedYangBaxterOperator.left_ne_right i)) (β : BraidGroup n) :
    IsColouredInvariant D ζ s (fun _ : Unit => M) β (fun _ => ())
      (LinearMap.trace k (⨂[k] _ : Fin n, M)
        ((ρ β : Module.End k (⨂[k] _ : Fin n, M)) *
          PiTensorProduct.map fun _ =>
            DistribSMul.toLinearMap k M (pivotalElement D ζ))) := by
  classical
  obtain ⟨hs, hword, -, -, -⟩ := id hR
  let φ : M ≃ₗ[k] (Unit → M) := (LinearEquiv.funUnique Unit k M).symm
  let Φ : (⨂[k] _ : Fin n, M) ≃ₗ[k] ⨂[k] _ : Fin n, (Unit → M) :=
    PiTensorProduct.congr fun _ => φ
  refine .of_trace ⟨hD, inferInstance, fun _ => hM, fun _ => rfl, word, piRMatrix fun _ _ => R,
    (Units.map (Φ.conjAlgEquiv k : _ →* _)).comp ρ,
    isRMatrixAction_piRMatrix hs hword fun _ _ => hR, fun i => ?_, ?_⟩
  · refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ : ∃ u : Fin n → M, v = fun p => φ (u p) :=
      ⟨fun p => φ.symm (v p), funext fun p => (φ.apply_symm_apply _).symm⟩
    simp only [MonoidHom.comp_apply, Units.coe_map, LinearMap.compMultilinearMap_apply,
      hρ, MonoidHom.coe_coe, LinearEquiv.conjAlgEquiv_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, pairMap_tprod]
    rw [show Φ.symm (PiTensorProduct.tprod k fun p => φ (u p)) = PiTensorProduct.tprod k u from
      Φ.symm_apply_eq.2 (by simp [Φ]), pairMap_tprod]
    simp only [piRMatrix, Finset.univ_unique, Finset.sum_singleton, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.proj_apply, LinearEquiv.coe_coe]
    have hφ : ∀ m w, φ m w = m := fun _ _ => rfl
    simp only [hφ]
    show Φ (insertPair _ u (TensorProduct.comm k M M (R (u _ ⊗ₜ u _)))) = _
    generalize R (u (BraidGroup.left i) ⊗ₜ[k] u (BraidGroup.right i)) = a
    induction a with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.comm_tmul, insertPair_tmul, TensorProduct.map_tmul, Φ,
        PiTensorProduct.congr_tprod]
      refine congrArg _ (funext fun p => ?_)
      rcases eq_or_ne p (BraidGroup.right i) with rfl | hr
      · funext j; simp [φ]
      rcases eq_or_ne p (BraidGroup.left i) with rfl | hl
      · funext j; simp [φ, Function.update_of_ne hr]
      simp [Function.update_of_ne hr, Function.update_of_ne hl]
    | add a b ha hb => simp only [map_add, ha, hb]
  · rw [← LinearMap.trace_conj' _ Φ]
    congr 1
    rw [Module.End.mul_eq_comp, LinearEquiv.conj_comp]
    refine congrArg₂ (· ∘ₗ ·) rfl (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.conj_apply_apply,
      PiTensorProduct.map_tprod, Φ, PiTensorProduct.congr_symm_tprod, PiTensorProduct.congr_tprod]
    refine congrArg _ (funext fun p => funext fun j => ?_)
    simp [colouredPivot_apply, φ]

/-- With one colour the coloured number is the framed number of the module. -/
lemma IsModuleOperator.isColouredInvariant [FiniteDimensional k M]
    {e : EnhancedYangBaxterOperator k M} (he : IsModuleOperator D ζ s M word e)
    (hD : D.IsFiniteType) (hM : IsTypeOne D ζ M) {n : ℕ}
    (β : BraidGroup n) :
    IsColouredInvariant D ζ s (fun _ : Unit => M) β (fun _ => ()) (e.framedInvariant β) := by
  obtain ⟨⟨R, hR, hc⟩, hμ, hb⟩ := he
  have hP : e.μ.toLinearMap = DistribSMul.toLinearMap k M (pivotalElement D ζ) :=
    LinearMap.ext hμ
  convert hR.isColouredInvariant hD hM (ρ := e.braidRep n)
    (fun i => by rw [e.braidRep_σ, hc]) β using 1
  rw [EnhancedYangBaxterOperator.framedInvariant, EnhancedYangBaxterOperator.invariant,
    ← mul_assoc, ← Units.val_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero,
    one_mul, hb, one_pow, inv_one, Units.val_one, one_mul, hP]

end Monochrome

end Canon.LusztigSpecialisation

end
