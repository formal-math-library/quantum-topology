import Canon.Other.Proofs.Lemmas.HopfAlgebra.NegligibleRetract
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Braiding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredSplitCurl

/-!
# Coloured numbers vanish at negligible colours

The action of a braid on a tensor power of a module by the R-matrices, and the projections to the
colours of the strands, are maps of modules. So a coloured number is the quantum trace of an
endomorphism of a module that factors through a tensor product with the module of each colour
occurring, and it vanishes when one of these is negligible.

## Main definitions

* `Canon.LusztigSpecialisation.powerObject`: the tensor powers of a module.
* `Canon.LusztigSpecialisation.powerEquiv`: their spaces are the tensor powers of the space.

## Main results

* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_zero_of_isNegligibleModule`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I}

/-- The tensor powers of a module, bracketed to the left and begun by the unit. -/
def powerObject (X : FinDimModule k (LusztigSpecialisation D ζ)) :
    ℕ → FinDimModule k (LusztigSpecialisation D ζ)
  | 0 => 𝟙_ (FinDimModule k (LusztigSpecialisation D ζ))
  | n + 1 => powerObject X n ⊗ X

/-- The space of a tensor power is the tensor power of the space. -/
def powerEquiv (X : FinDimModule k (LusztigSpecialisation D ζ)) :
    ∀ n, (⨂[k] _ : Fin n, X) ≃ₗ[k] powerObject X n
  | 0 => PiTensorProduct.isEmptyEquiv (Fin 0)
  | n + 1 => EnhancedYangBaxterOperator.snocEquiv n ≪≫ₗ
      TensorProduct.congr (powerEquiv X n) (LinearEquiv.refl k X)

omit [Fintype I] in
theorem powerEquiv_succ_apply (X : FinDimModule k (LusztigSpecialisation D ζ)) (n : ℕ)
    (z : ⨂[k] _ : Fin (n + 1), X) :
    powerEquiv X (n + 1) z = TensorProduct.map (powerEquiv X n).toLinearMap LinearMap.id
      (EnhancedYangBaxterOperator.snocEquiv n z) :=
  rfl

omit [Fintype I] in
theorem isTypeOne_powerObject {X : FinDimModule k (LusztigSpecialisation D ζ)}
    (hX : IsTypeOne D ζ X) : ∀ n, IsTypeOne D ζ (powerObject X n)
  | 0 => (tiltingModules_unit (D := D) (ζ := ζ)).1
  | n + 1 => isTypeOne_tensor (isTypeOne_powerObject hX n) hX

variable (X : FinDimModule k (LusztigSpecialisation D ζ))

omit [Fintype I] in
/-- An endomorphism of the tensor square acts on two neighbouring places by maps of modules. -/
theorem exists_powerHom_pairMap (φ : X ⊗ X ⟶ X ⊗ X) :
    ∀ (n : ℕ) (a b : Fin n) (hab : a ≠ b), (a : ℕ) + 1 = b →
      ∃ F : powerObject X n ⟶ powerObject X n, ∀ z, F.hom.hom.hom (powerEquiv X n z) =
        powerEquiv X n (pairMap (M := X) φ.hom.hom.hom hab z)
  | 0, a, _, _, _ => a.elim0
  | n + 1, a, b, hab, h => by
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl
      · obtain ⟨F, hF⟩ := exists_powerHom_pairMap φ n a b (by simpa using hab) (by simpa using h)
        refine ⟨F ▷ X, fun z => ?_⟩
        induction z using PiTensorProduct.induction_on with
        | smul_tprod r v =>
          simp only [map_smul]
          refine congrArg (r • ·) ?_
          rw [pairMap_tprod, powerEquiv_succ_apply, powerEquiv_succ_apply,
            EnhancedYangBaxterOperator.snocEquiv_tprod,
            EnhancedYangBaxterOperator.snocEquiv_insertPair (by simpa using hab)]
          refine (congrArg (· ⊗ₜ[k] v (Fin.last n)) (hF _)).trans ?_
          rw [pairMap_tprod]
          rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      · simp only [Fin.val_last, Fin.val_castSucc] at h
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨a, by simpa using h.symm⟩
      obtain rfl : a = (Fin.last m).castSucc := Fin.ext (by simpa using h)
      refine ⟨(α_ (powerObject X m) X X).hom ≫ powerObject X m ◁ φ ≫
        (α_ (powerObject X m) X X).inv, fun z => ?_⟩
      induction z using PiTensorProduct.induction_on with
      | smul_tprod r v =>
        simp only [map_smul]
        refine congrArg (r • ·) ?_
        rw [pairMap_tprod]
        have hp : ∀ u : X ⊗[k] X, powerEquiv X (m + 1 + 1) (insertPair hab v u) =
            (TensorProduct.assoc k (powerObject X m) X X).symm
              (powerEquiv X m (PiTensorProduct.tprod k (Fin.init (Fin.init v))) ⊗ₜ u) := fun u => by
          induction u using TensorProduct.induction_on with
          | zero => (simp; rfl)
          | tmul x y =>
            rw [insertPair_tmul, powerEquiv_succ_apply,
              EnhancedYangBaxterOperator.snocEquiv_tprod, TensorProduct.map_tmul]
            show powerEquiv X (m + 1) _ ⊗ₜ[k] _ = _
            rw [powerEquiv_succ_apply, EnhancedYangBaxterOperator.snocEquiv_tprod]
            (simp [Fin.init_update_last, Fin.init_update_castSucc]; rfl)
          | add x y hx hy => (simp only [map_add, tmul_add, hx, hy]; rfl)
        rw [hp, ← insertPair_self hab v, hp]
        show (TensorProduct.assoc k (powerObject X m) X X).symm
          (φ.hom.hom.hom.lTensor (powerObject X m) ((TensorProduct.assoc k (powerObject X m) X X)
            ((TensorProduct.assoc k (powerObject X m) X X).symm _))) = _
        rw [LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul]
      | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype I] in
/-- A product of maps of modules on all places is a map of modules. -/
theorem exists_powerHom_map : ∀ (n : ℕ) (E : Fin n → (X ⟶ X)),
    ∃ F : powerObject X n ⟶ powerObject X n, ∀ z, F.hom.hom.hom (powerEquiv X n z) =
      powerEquiv X n (PiTensorProduct.map (fun p => (E p).hom.hom.hom) z)
  | 0, E' => ⟨𝟙 _, fun z => by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod r v =>
        simp only [map_smul, PiTensorProduct.map_tprod]
        refine congrArg (r • ·) ?_
        rw [show (fun p => ((E' p).hom.hom.hom) (v p)) = v from funext fun p => p.elim0]
        rfl
      | add x y hx hy => simp only [map_add, hx, hy]⟩
  | n + 1, E => by
    obtain ⟨F, hF⟩ := exists_powerHom_map n (E ∘ Fin.castSucc)
    refine ⟨F ⊗ₘ E (Fin.last n), fun z => ?_⟩
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      simp only [map_smul]
      refine congrArg (r • ·) ?_
      rw [PiTensorProduct.map_tprod, powerEquiv_succ_apply, powerEquiv_succ_apply,
        EnhancedYangBaxterOperator.snocEquiv_tprod, EnhancedYangBaxterOperator.snocEquiv_tprod]
      refine (congrArg (· ⊗ₜ[k] (E (Fin.last n)).hom.hom.hom (v (Fin.last n))) (hF _)).trans ?_
      rw [PiTensorProduct.map_tprod]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]

variable {X}

/-- The action of a braid by R-matrices is a map of modules. -/
theorem exists_powerHom_braid (hD : D.IsFiniteType) (hw : D.IsLongestWord word)
    (hs : s ^ D.weightDenominator = ζ) (hX : IsTypeOne D ζ X) {n : ℕ}
    {ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, X))ˣ}
    (hρ : ∀ i, (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, X)) =
      pairMap (rMatrixCommutor word s hX hX) (EnhancedYangBaxterOperator.left_ne_right i))
    (β : BraidGroup n) :
    ∃ F : powerObject X n ⟶ powerObject X n, ∀ z, F.hom.hom.hom (powerEquiv X n z) =
      powerEquiv X n ((ρ β).val z) := by
  let φ := rMatrixModuleIso (s := s) hD hw hX hX hs
  have hφ : φ.hom.hom.hom.hom = rMatrixCommutor word s hX hX := rfl
  have hid : rMatrixCommutor word s hX hX ∘ₗ φ.inv.hom.hom.hom =
      (LinearMap.id : Module.End k (X ⊗[k] X)) := by
    rw [← hφ]
    exact congrArg (fun f => f.hom.hom.hom) φ.inv_hom_id
  have hgen : ∀ (i : Fin (n - 1)) (ψ : X ⊗ X ⟶ X ⊗ X),
      ∃ F : powerObject X n ⟶ powerObject X n, ∀ z, F.hom.hom.hom (powerEquiv X n z) =
        powerEquiv X n (pairMap (M := X) ψ.hom.hom.hom
          (EnhancedYangBaxterOperator.left_ne_right i) z) := fun i ψ =>
    exists_powerHom_pairMap X ψ n _ _ _ rfl
  have hinv : ∀ i : Fin (n - 1), ((ρ (BraidGroup.σ i))⁻¹ : (Module.End k _)ˣ).val =
      pairMap (M := X) φ.inv.hom.hom.hom (EnhancedYangBaxterOperator.left_ne_right i) := fun i =>
    Units.inv_eq_of_mul_eq_one_right (by
      rw [hρ, ← pairMap_mul, Module.End.mul_eq_comp, hid]
      exact pairMap_one _)
  induction β using BraidGroup.induction_on with
  | one => exact ⟨𝟙 _, fun z => by simp⟩
  | σ_mul i b hb =>
    obtain ⟨F, hF⟩ := hb
    obtain ⟨G, hG⟩ := hgen i φ.hom
    refine ⟨F ≫ G, fun z => ?_⟩
    show G.hom.hom.hom (F.hom.hom.hom _) = _
    rw [hF, hG, map_mul, Units.val_mul, hρ]
    rfl
  | inv_σ_mul i b hb =>
    obtain ⟨F, hF⟩ := hb
    obtain ⟨G, hG⟩ := hgen i φ.inv
    refine ⟨F ≫ G, fun z => ?_⟩
    show G.hom.hom.hom (F.hom.hom.hom _) = _
    rw [hF, hG, map_mul, Units.val_mul, map_inv, hinv]
    rfl

variable {g : LusztigSpecialisation D ζ} {hg : IsPivotalElement k g}

omit [Fintype I] in
/-- The tensor product of a negligible module with any module is negligible. -/
theorem isNegligibleModule_tensor_right {Z Y : FinDimModule k (LusztigSpecialisation D ζ)}
    (hZ : IsNegligibleModule hg Z) :
    IsNegligibleModule hg (Z ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) :=
  hZ.of_retract_tensor (i := LinearMap.id) (r := LinearMap.id) rfl

/-- In modules of type one the tensor product of any module with a negligible one is
negligible. -/
theorem isNegligibleModule_tensor_left (hD : D.IsFiniteType) (hw : D.IsLongestWord word)
    (hs : s ^ D.weightDenominator = ζ) {Z Y : FinDimModule k (LusztigSpecialisation D ζ)}
    (hZ : IsNegligibleModule hg Z) (hZ1 : IsTypeOne D ζ Z) (hY1 : IsTypeOne D ζ Y) :
    IsNegligibleModule hg (Y ⊗ Z : FinDimModule k (LusztigSpecialisation D ζ)) := by
  set φ := rMatrixModuleIso (s := s) hD hw hY1 hZ1 hs
  exact hZ.of_retract_tensor
    (i := { toFun := φ.hom.hom.hom.hom, map_add' := map_add _
            map_smul' := FinDimModule.comm_apply φ.hom })
    (r := { toFun := φ.inv.hom.hom.hom, map_add' := map_add _
            map_smul' := FinDimModule.comm_apply φ.inv })
    (LinearMap.ext fun x => LinearMap.congr_fun (congrArg (fun f => f.hom.hom.hom) φ.hom_inv_id) x)

/-- Endomorphisms of the places, one of which factors through a negligible module, together factor
through a negligible module. -/
theorem exists_negligible_factor (hD : D.IsFiniteType) (hw : D.IsLongestWord word)
    (hs : s ^ D.weightDenominator = ζ) (hX : IsTypeOne D ζ X)
    {Z₀ : FinDimModule k (LusztigSpecialisation D ζ)} (hZ : IsNegligibleModule hg Z₀)
    (hZ1 : IsTypeOne D ζ Z₀) :
    ∀ (n : ℕ) (E : Fin n → (X ⟶ X)) (p : Fin n), (∃ (i : Z₀ ⟶ X) (r : X ⟶ Z₀), E p = r ≫ i) →
      ∃ (Z : FinDimModule k (LusztigSpecialisation D ζ)) (i : Z ⟶ powerObject X n)
        (r : powerObject X n ⟶ Z), IsNegligibleModule hg Z ∧ ∀ z,
          (r ≫ i).hom.hom.hom (powerEquiv X n z) =
            powerEquiv X n (PiTensorProduct.map (fun p => (E p).hom.hom.hom) z)
  | 0, _, p, _ => p.elim0
  | n + 1, E, p, hp => by
    rcases Fin.eq_castSucc_or_eq_last p with ⟨q, rfl⟩ | rfl
    · obtain ⟨Z, i, r, hZn, hir⟩ :=
        exists_negligible_factor hD hw hs hX hZ hZ1 n (E ∘ Fin.castSucc) q hp
      refine ⟨Z ⊗ X, i ▷ X, r ⊗ₘ E (Fin.last n), isNegligibleModule_tensor_right hZn, fun z => ?_⟩
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        simp only [map_smul]
        refine congrArg (c • ·) ?_
        rw [PiTensorProduct.map_tprod, powerEquiv_succ_apply, powerEquiv_succ_apply,
          EnhancedYangBaxterOperator.snocEquiv_tprod, EnhancedYangBaxterOperator.snocEquiv_tprod]
        refine (congrArg (· ⊗ₜ[k] (E (Fin.last n)).hom.hom.hom (v (Fin.last n))) (hir _)).trans ?_
        rw [PiTensorProduct.map_tprod]
        rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    · obtain ⟨i, r, he⟩ := hp
      obtain ⟨F, hF⟩ := exists_powerHom_map X n (E ∘ Fin.castSucc)
      refine ⟨powerObject X n ⊗ Z₀, powerObject X n ◁ i, F ⊗ₘ r,
        isNegligibleModule_tensor_left hD hw hs hZ hZ1 (isTypeOne_powerObject hX n), fun z => ?_⟩
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        simp only [map_smul]
        refine congrArg (c • ·) ?_
        rw [PiTensorProduct.map_tprod, powerEquiv_succ_apply, powerEquiv_succ_apply,
          EnhancedYangBaxterOperator.snocEquiv_tprod, EnhancedYangBaxterOperator.snocEquiv_tprod,
          he]
        refine (congrArg (· ⊗ₜ[k] i.hom.hom.hom (r.hom.hom.hom (v (Fin.last n)))) (hF _)).trans ?_
        rw [PiTensorProduct.map_tprod]
        rfl
      | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype I] in
/-- A group-like element acts on a tensor power in every place. -/
theorem action_powerEquiv (hg : IsPivotalElement k g) : ∀ (n : ℕ) (z : ⨂[k] _ : Fin n, X),
    (powerObject X n).action g (powerEquiv X n z) =
      powerEquiv X n (PiTensorProduct.map (fun _ => X.action g) z)
  | 0, z => by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      simp only [map_smul, PiTensorProduct.map_tprod]
      refine congrArg (r • ·) ?_
      rw [show (fun p => X.action g (v p)) = v from funext fun p => p.elim0]
      show Coalgebra.counit (R := k) g * _ = _
      rw [hg.isGroupLikeElem.counit_eq_one, one_mul]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  | n + 1, z => by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      simp only [map_smul]
      refine congrArg (r • ·) ?_
      rw [PiTensorProduct.map_tprod, powerEquiv_succ_apply, powerEquiv_succ_apply,
        EnhancedYangBaxterOperator.snocEquiv_tprod, EnhancedYangBaxterOperator.snocEquiv_tprod]
      show FinDimModule.tensorAction (powerObject X n) X g
        (powerEquiv X n (PiTensorProduct.tprod k (Fin.init v)) ⊗ₜ[k] v (Fin.last n)) =
        powerEquiv X n (PiTensorProduct.tprod k (Fin.init fun p => X.action g (v p))) ⊗ₜ[k]
          X.action g (v (Fin.last n))
      rw [show FinDimModule.tensorAction (powerObject X n) X g
          (powerEquiv X n (PiTensorProduct.tprod k (Fin.init v)) ⊗ₜ[k] v (Fin.last n)) =
          (powerObject X n).action g (powerEquiv X n (PiTensorProduct.tprod k (Fin.init v))) ⊗ₜ[k]
            X.action g (v (Fin.last n)) by
        simp [FinDimModule.tensorAction, Module.endTensorEndAlgHom_apply,
          hg.isGroupLikeElem.comul_eq_tmul_self],
        action_powerEquiv hg n, PiTensorProduct.map_tprod]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)] [∀ j, FiniteDimensional k (V j)]

/-- **A coloured number vanishes when a colour that occurs is negligible.** -/
theorem IsColouredInvariant.eq_zero_of_isNegligibleModule (hD : D.IsFiniteType) {n : ℕ}
    {β : BraidGroup n} {colour : Fin n → J} {p₀ : Fin n}
    (hneg : IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
      (V (colour p₀)))
    {x : k} (hx : IsColouredInvariant D ζ s V β colour x) : x = 0 := by
  classical
  obtain ⟨-, -, hV, -, word, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  obtain ⟨hs, hw, hT, -, -⟩ := id hR
  obtain rfl := hR.eq_of_isFiniteType hD (isRMatrixAction_rMatrixOperator hD hw hT hT hs)
  let X : FinDimModule k (LusztigSpecialisation D ζ) :=
    FinDimModule.of k (LusztigSpecialisation D ζ) (∀ l, V l)
  let Z₀ : FinDimModule k (LusztigSpecialisation D ζ) :=
    FinDimModule.of k (LusztigSpecialisation D ζ) (V (colour p₀))
  let E : J → (X ⟶ X) := fun j =>
    ⟨FGModuleCat.ofHom (LinearMap.single k V j ∘ₗ LinearMap.proj j), fun a =>
      LinearMap.ext fun v => (Pi.single_smul j a (v j))⟩
  let i : Z₀ ⟶ X :=
    ⟨FGModuleCat.ofHom (LinearMap.single k V (colour p₀)), fun a =>
      LinearMap.ext fun v => (Pi.single_smul (colour p₀) a v)⟩
  let r : X ⟶ Z₀ :=
    ⟨FGModuleCat.ofHom (LinearMap.proj (colour p₀)), fun a => LinearMap.ext fun v => rfl⟩
  obtain ⟨Z, i', r', hZ, hir⟩ := exists_negligible_factor (s := s) hD hw hs (X := X) hT
    (Z₀ := Z₀) hneg (hV _) n (fun p => E (colour p)) p₀ ⟨i, r, rfl⟩
  obtain ⟨F, hF⟩ := exists_powerHom_braid (X := X) (ρ := ρ) hD hw hs hT hρ β
  -- the endomorphism of the negligible module
  let f : Module.End (LusztigSpecialisation D ζ) Z :=
    { toFun := (i' ≫ F ≫ r').hom.hom.hom
      map_add' := map_add _
      map_smul' := FinDimModule.comm_apply (i' ≫ F ≫ r') }
  have h0 := hZ f
  set e := powerEquiv X n
  set K : Module.End k (powerObject X n) := (powerObject X n).action (pivotalElement D ζ)
  set G : powerObject X n →ₗ[k] powerObject X n :=
    F.hom.hom.hom ∘ₗ (K ∘ₗ i'.hom.hom.hom) ∘ₗ r'.hom.hom.hom
  have hP : e.conj ((ρ β : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) *
      PiTensorProduct.map fun p => colouredPivot D ζ V (colour p)) = G := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨z, rfl⟩ := e.surjective z
    refine Eq.trans (congrArg (fun w => e (((ρ β : Module.End k (⨂[k] _ : Fin n, ∀ l, V l)) *
      PiTensorProduct.map fun p => colouredPivot D ζ V (colour p)) w)) (e.symm_apply_apply z)) ?_
    show _ = F.hom.hom.hom (K ((r' ≫ i').hom.hom.hom (e z)))
    rw [hir, action_powerEquiv (isPivotalElement_pivotalElement hD), hF]
    refine congrArg e (congrArg (ρ β).val ?_)
    rw [← LinearMap.comp_apply (PiTensorProduct.map _), ← PiTensorProduct.map_comp]
    refine congrFun (congrArg DFunLike.coe (congrArg _ (funext fun p => LinearMap.ext fun v => ?_))) z
    rw [colouredPivot_apply]
    exact (Pi.single_smul (colour p) _ _)
  refine (LinearMap.trace_conj' (R := k) (M := ⨂[k] _ : Fin n, ∀ l, V l) _ e).symm.trans ?_
  refine (congrArg (LinearMap.trace k (powerObject X n)) hP).trans ?_
  show LinearMap.trace k (powerObject X n) G = 0
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    LinearMap.comp_assoc]
  refine Eq.trans (congrArg (LinearMap.trace k Z) (LinearMap.ext fun z => ?_)) h0
  show r'.hom.hom.hom (F.hom.hom.hom (K (i'.hom.hom.hom z))) =
    pivotalElement D ζ • r'.hom.hom.hom (F.hom.hom.hom (i'.hom.hom.hom z))
  rw [FinDimModule.comm_apply F, FinDimModule.comm_apply r']
  rfl

end Canon.LusztigSpecialisation

end
