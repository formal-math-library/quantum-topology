/-
The involution of the classical limit of a quantum symmetric pair.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.BraidWord
import Canon.Lemmas.QuantumGroup.SymmetricPair.CartanVec
import Canon.QuantumGroup.SymmetricPairClassical.Proofs.BraidImage

/-!
# The involution `θ(X, τ)`

For an admissible pair and a twisting character `s` the involution is
`θ = Ad s ∘ t_w ∘ τ ∘ ω`, for the Chevalley involution `ω`.

* `QuantumGroup.CartanDatum.existsUnique_isWordInvolution`: `θ` exists and is unique.
* `FurtherTheory.ClassicalLimit.IsWordInvolution.mem_rootSpace`: `θ` sends the root space
  of `γ` to that of `Θ γ`.
-/

noncomputable section

open Finsupp Canon.SerreAlgebra

namespace QuantumGroup.CartanDatum

open FurtherTheory (classicalRing classicalEval)
open FurtherTheory.ClassicalLimit FurtherTheory.ClassicalLimit.Uq

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] [Fintype I] {C : CartanDatum I}
  {X : Set I} {τ : Equiv.Perm I} {w : List I}

variable (hC : C.IsFiniteType)

/-- The composite along a word acts on the Cartan subalgebra as the product of the word on the
root lattice. -/
theorem braidLieWord_cartanVec (u : List I) (β : I →₀ ℤ) :
    C.braidLieWord hC u (C.cartanVec β) = C.cartanVec (C.wordProd u β) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [braidLieWord_cons_apply, ih, wordProd_cons, AddMonoidHom.comp_apply]
    generalize C.wordProd u β = γ
    have hco : (C.simpleCoroot i γ : ℂ) = ∑ j, (γ j : ℂ) * (C.cartan i j : ℂ) := by
      rw [simpleCoroot, liftAddHom_apply, sum_fintype _ _ (fun _ => map_zero _)]
      simp
    have hd : ∀ j, (C.d j : ℂ) * C.cartan j i = C.d i * C.cartan i j := fun j => by
      exact_mod_cast C.symm j i
    simp only [cartanVec, map_sum, map_smul, braidLieEquiv_H, rootLatticeReflection_apply,
      Finsupp.sub_apply, Int.cast_sub, sub_mul, sub_smul, Finset.sum_sub_distrib, smul_sub]
    congr 1
    rw [Finset.sum_eq_single (f := fun j => ((single i (C.simpleCoroot i γ) j : ℂ) * _) • _) i
      (fun b _ hb => by simp [single_eq_of_ne hb]) (by simp), single_eq_same, hco,
      Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]
    congr 1
    linear_combination (γ j : ℂ) * hd j

omit [Fintype I] in
/-- An element of the root space of `α_j` with bracket `a • h_j` against `f_j` is `a • e_j`. -/
theorem eq_smul_serreE {j : I} {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ C.rootSpace (single j 1)) {a : ℂ}
    (h : ⁅x, CartanMatrix.serreF C.cartan j⁆ = a • CartanMatrix.serreH C.cartan j) :
    x = a • CartanMatrix.serreE C.cartan j := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
    ((piece_single_le (D := C.toOther) (k := ℂ) j one_pos).1 hx)
  change ⁅c • CartanMatrix.serreE C.cartan j, CartanMatrix.serreF C.cartan j⁆ = _ at h
  change c • CartanMatrix.serreE C.cartan j = a • CartanMatrix.serreE C.cartan j
  rw [smul_lie, CartanMatrix.serre_lie_E_F, if_pos rfl] at h
  rw [smul_left_injective ℂ (genH_ne_zero C.toOther ℂ j) h]

variable {s : I → ℂ} {sp : Uq.classicalForm C →+* C.Enveloping}

/-- The braid automorphism of a longest word in `X` does not depend on the word. -/
theorem braidLieWord_eq_of_isLongestWordIn (hsp : Uq.IsQuotientSpecialisation C sp)
    {w' : List I} (hw : C.IsLongestWordIn X w) (hw' : C.IsLongestWordIn X w')
    (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.braidLieWord hC w x = C.braidLieWord hC w' x := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_ratFunc_complex
  have hE : ∀ j, C.braidLieWord hC w (CartanMatrix.serreE C.cartan j) =
      C.braidLieWord hC w' (CartanMatrix.serreE C.cartan j) := fun j => by
    refine C.ι_injective hC ?_
    rw [← hsp.apply_braidImageE hC w j (Uq.braidImageE_mem_classicalForm C w j),
      ← hsp.apply_braidImageE hC w' j (Uq.braidImageE_mem_classicalForm C w' j)]
    exact congrArg sp (Subtype.ext (Uq.braidImageE_eq_of_isLongestWordIn hσ hC hw hw' j))
  refine LieHom.congr_fun (C.lieHom_ext_serre (φ := (C.braidLieWord hC w).toLieHom)
    (ψ := (C.braidLieWord hC w').toLieHom) hE fun j => ?_) x
  have h := congrArg C.chevalleyLieHom (hE j)
  simp only [braidLieWord_map_chevalley, (C.chevalleyLieHom_gen j).2.1, map_neg, neg_inj] at h
  exact h

/-- `t_w (e_j) = -f_(τ j)` and `t_w (f_j) = -e_(τ j)` for `j` in `X`. -/
theorem braidLieWord_E_F_of_mem (hsp : Uq.IsQuotientSpecialisation C sp)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {j : I} (hj : j ∈ X) :
    C.braidLieWord hC w (CartanMatrix.serreE C.cartan j) =
        -CartanMatrix.serreF C.cartan (τ j) ∧
      C.braidLieWord hC w (CartanMatrix.serreF C.cartan j) =
        -CartanMatrix.serreE C.cartan (τ j) := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_ratFunc_complex
  have hq := Uq.pow_ne_one_of_map_X hσ
  have hE : C.braidLieWord hC w (CartanMatrix.serreE C.cartan j) =
      -CartanMatrix.serreF C.cartan (τ j) := by
    refine C.ι_injective hC ?_
    rw [← hsp.apply_braidImageE hC w j (Uq.braidImageE_mem_classicalForm C w j), map_neg,
      ← Enveloping.f_eq]
    have hval : (⟨_, Uq.braidImageE_mem_classicalForm C w j⟩ : Uq.classicalForm C) =
        -(⟨_, Uq.F_mem_classicalForm (τ j)⟩ * ⟨_, Uq.K_mem_classicalForm (single (τ j) 1)⟩) :=
      Subtype.ext ((Uq.braidImageE_eq_braidWord hC hq w j).trans
        (Uq.braidWord_E_of_mem hσ hC hq hadm hw hj))
    rw [hval, map_neg, map_mul, (hsp.2.2.1 (τ j) _).2.1 rfl,
      hsp.apply_eq_one_of_coe_eq_K_single (τ j) (Or.inl rfl) rfl, mul_one]
  refine ⟨hE, ?_⟩
  have h := congrArg C.chevalleyLieHom hE
  rw [braidLieWord_map_chevalley, (C.chevalleyLieHom_gen j).2.1, map_neg, map_neg,
    (C.chevalleyLieHom_gen (τ j)).2.2, neg_inj] at h
  exact h

/-- The candidate `Ad c ∘ t_w ∘ τ ∘ ω` for the involution. -/
def involutionHom (hπ : C.IsFormAutomorphism τ) (w : List I) (c : I → ℂˣ) :
    Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan :=
  (Canon.SerreAlgebra.lift (C.isSerreFamily_torus c)).comp
    ((C.braidLieWord hC w).toLieHom.comp ((C.permLieHom hπ).comp C.chevalleyLieHom))

/-- The values of the candidate. -/
theorem involutionHom_apply (hπ : C.IsFormAutomorphism τ) (w : List I) (c : I → ℂˣ)
    (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    involutionHom hC hπ w c x =
      C.torusAut c (C.braidLieWord hC w (C.permLieHom hπ (C.chevalleyLieHom x))) :=
  rfl

/-- A value at the simple root of a weight `w α_l` for values trivial on the letters of `w`. -/
theorem torusCharacter_wordProd_single (c : I → ℂˣ) (hc : ∀ i ∈ w, c i = 1) (l : I) :
    torusCharacter c (C.wordProd w (single l 1)) = c l := by
  refine Eq.trans ?_ (torusCharacter_single c l)
  rw [torusCharacter, torusCharacter, prod_fintype _ _ (fun i => zpow_zero (c i)),
    prod_fintype _ _ (fun i => zpow_zero (c i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ w
  · rw [hc i hi, one_zpow, one_zpow]
  · rw [C.wordProd_apply_of_notMem hi]

/-- The candidate sends the root space of `γ` to that of `Θ γ`. -/
theorem involutionHom_mem_rootSpace (hπ : C.IsFormAutomorphism τ)
    (hτ : Function.Involutive τ) (w : List I) (c : I → ℂˣ) {γ : I →₀ ℤ}
    {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ C.rootSpace γ) :
    involutionHom hC hπ w c x ∈ C.rootSpace (C.thetaWord τ w γ) := by
  have hperm : ∀ {δ : I →₀ ℤ} {y : Matrix.ToLieAlgebra ℂ C.cartan}, y ∈ C.rootSpace δ →
      C.permLieHom hπ y ∈ C.rootSpace (mapDomain τ δ) := by
    intro δ y hy
    refine (mem_piece_iff (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC)).2 fun j => ?_
    rw [coroot_rootLattice_toOther]
    change ⁅CartanMatrix.serreH C.cartan j, C.permLieHom hπ y⁆ =
      C.simpleCoroot j (mapDomain τ δ) • C.permLieHom hπ y
    have hco : C.simpleCoroot j (mapDomain τ δ) = C.simpleCoroot (τ j) δ := by
      simp only [simpleCoroot, liftAddHom_apply]
      rw [sum_mapDomain_index (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)]
      refine sum_congr fun l _ => ?_
      rw [← hπ.cartan_apply (τ j) l, hτ j]
    conv_lhs => rw [show j = τ (τ j) from (hτ j).symm, ← (C.permLieHom_gen hπ (τ j)).1]
    rw [← LieHom.map_lie, C.lie_serreH_of_mem hy, map_smul, hco, Int.cast_smul_eq_zsmul]
  rw [involutionHom_apply, thetaWord_apply, ← map_neg, ← mapDomain.addMonoidHom_apply,
    ← map_neg]
  exact C.torusAut_mem_rootSpace c (C.braidLieWord_mem_rootSpace hC w
    (hperm (chevalley_mem (D := C.toOther) (k := ℂ) hx)))

/-- **The candidate squares to the identity.** -/
theorem involutionHom_involutionHom (hsp : Uq.IsQuotientSpecialisation C sp)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hs : C.IsWordTwistingCharacter X τ w s) (c : I → ℂˣ) (hc : ∀ i, (c i : ℂ) = s i)
    (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    involutionHom hC hadm.isFormAutomorphism w c
      (involutionHom hC hadm.isFormAutomorphism w c x) = x := by
  have hπ := hadm.isFormAutomorphism
  have hcX : ∀ i ∈ X, c i = 1 := fun i hi => Units.ext ((hc i).trans (hs.2.1 i (Or.inl hi)))
  set c' : I → ℂˣ := fun i => (c (τ i))⁻¹ with hc'
  have hc'X : ∀ i ∈ X, c' i = 1 := fun i hi => by
    rw [hc']
    dsimp only
    rw [hcX _ ((hadm.apply_mem_iff i).2 hi), inv_one]
  let Q : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan :=
    (C.permLieHom hπ).comp C.chevalleyLieHom
  have hQE : ∀ i, Q (CartanMatrix.serreE C.cartan i) = -CartanMatrix.serreF C.cartan (τ i) :=
    fun i => by
      rw [LieHom.comp_apply, (C.chevalleyLieHom_gen i).2.1, map_neg, (C.permLieHom_gen hπ i).2.2]
  have hQF : ∀ i, Q (CartanMatrix.serreF C.cartan i) = -CartanMatrix.serreE C.cartan (τ i) :=
    fun i => by
      rw [LieHom.comp_apply, (C.chevalleyLieHom_gen i).2.2, map_neg, (C.permLieHom_gen hπ i).2.1]
  have hQQ : ∀ y, Q (Q y) = y := fun y =>
    LieHom.congr_fun (C.lieHom_ext_serre (φ := Q.comp Q) (ψ := 1)
      (fun i => by rw [LieHom.comp_apply, hQE, map_neg, hQF, neg_neg, hadm.involutive i]; rfl)
      (fun i => by rw [LieHom.comp_apply, hQF, map_neg, hQE, neg_neg, hadm.involutive i]; rfl)) y
  have hQT : ∀ y, Q (C.torusAut c y) = C.torusAut c' (Q y) := fun y =>
    LieHom.congr_fun (C.lieHom_ext_serre
      (φ := Q.comp (Canon.SerreAlgebra.lift (C.isSerreFamily_torus c)))
      (ψ := (Canon.SerreAlgebra.lift (C.isSerreFamily_torus c')).comp Q)
      (fun i => by
        change Q (C.torusAut c _) = C.torusAut c' (Q _)
        rw [(C.torusAut_gen c i).2.1, map_smul, hQE, map_neg, (C.torusAut_gen c' (τ i)).2.2,
          hc', smul_neg]
        dsimp only
        rw [inv_inv, hadm.involutive i])
      (fun i => by
        change Q (C.torusAut c _) = C.torusAut c' (Q _)
        rw [(C.torusAut_gen c i).2.2, map_smul, hQF, map_neg, (C.torusAut_gen c' (τ i)).2.1,
          hc', smul_neg]
        dsimp only
        rw [hadm.involutive i])) y
  have hQt : ∀ y, Q (C.braidLieWord hC w y) = C.braidLieWord hC w (Q y) := fun y => by
    rw [LieHom.comp_apply, LieHom.comp_apply, braidLieWord_map_chevalley,
      braidLieWord_map_perm]
    exact C.braidLieWord_eq_of_isLongestWordIn hC hsp (hw.map hπ.toIsDiagramAutomorphism hadm.apply_mem_iff) hw _
  have htt : ∀ y, C.braidLieWord hC w (C.braidLieWord hC w y) =
      C.torusAut (fun j => (-1 : ℂˣ) ^ C.corootSum w j) y := fun y => by
    rw [← braidLieWord_braidLieWord_reverse,
      C.braidLieWord_eq_of_isLongestWordIn hC hsp hw hw.reverse y]
  change C.torusAut c (C.braidLieWord hC w (Q (C.torusAut c (C.braidLieWord hC w (Q x))))) = x
  rw [hQT, hQt, hQQ, ← braidLieWord_torusAut _ hC w c' (fun i hi => hc'X i (hw.1 i hi)), htt,
    ← Module.End.mul_apply, ← torusAut_mul, ← Module.End.mul_apply, ← torusAut_mul]
  have hone : c * (c' * fun j => (-1 : ℂˣ) ^ C.corootSum w j) = 1 := by
    funext i
    simp only [Pi.mul_apply, Pi.one_apply]
    by_cases hiX : i ∈ X
    · rw [hcX i hiX, hc'X i hiX, one_mul, one_mul]
      refine Units.ext (smul_left_injective ℂ (genE_ne_zero C.toOther ℂ i) ?_)
      have h1 := (C.torusAut_gen (fun j => (-1 : ℂˣ) ^ C.corootSum w j) i).2.1
      rw [← htt, (braidLieWord_E_F_of_mem hC hsp hadm hw hiX).1, map_neg,
        (braidLieWord_E_F_of_mem hC hsp hadm hw ((hadm.apply_mem_iff i).2 hiX)).2, neg_neg,
        hadm.involutive i] at h1
      exact h1.symm.trans (one_smul ℂ _).symm
    · rw [hc']
      dsimp only
      by_cases hiτ : τ i = i
      · rw [hiτ, ← mul_assoc, mul_inv_cancel, one_mul,
          (hadm.even_corootSum w hw i hiX hiτ).neg_one_zpow]
      · have hci : c i = (-1 : ℂˣ) ^ C.corootSum w i * c (τ i) :=
          Units.ext (by simp [hc, hs.2.2 i hiX hiτ])
        rw [hci, mul_assoc, mul_inv_cancel_left, ← mul_zpow]
        simp
  rw [mul_assoc, hone, torusAut_one, Module.End.one_apply]

include hC in
/-- **The involution exists**, and carries the root space of `γ` to that of `Θ γ`. -/
theorem exists_isWordInvolution (hsp : Uq.IsQuotientSpecialisation C sp)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hs : C.IsWordTwistingCharacter X τ w s) :
    ∃ θ, IsWordInvolution C X τ w s sp θ ∧
      (∀ x, θ x = involutionHom hC hadm.isFormAutomorphism w (fun i => Units.mk0 (s i) (hs.1 i)) x) ∧
      ∀ γ, ∀ x ∈ C.rootSpace γ, θ x ∈ C.rootSpace (C.thetaWord τ w γ) := by
  have hπ := hadm.isFormAutomorphism
  let c : I → ℂˣ := fun i => Units.mk0 (s i) (hs.1 i)
  have hcX : ∀ i ∈ X, c i = 1 := fun i hi => Units.ext (hs.2.1 i (Or.inl hi))
  have hinv := involutionHom_involutionHom hC hsp hadm hw hs c fun i => rfl
  let θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan :=
    { involutionHom hC hπ w c with
      invFun := involutionHom hC hπ w c
      left_inv := hinv
      right_inv := hinv }
  have hθ : ∀ x, θ x = C.torusAut c (C.braidLieWord hC w (C.permLieHom hπ
      (C.chevalleyLieHom x))) := fun x => rfl
  refine ⟨θ, ⟨hinv, fun j hj => ⟨?_, ?_⟩, fun i => ?_, fun i hi => ?_⟩, fun _ => rfl,
    fun γ x hx => involutionHom_mem_rootSpace hC hπ hadm.involutive w c hx⟩
  · change θ (CartanMatrix.serreE C.cartan j) = CartanMatrix.serreE C.cartan j
    rw [hθ, (C.chevalleyLieHom_gen j).2.1, map_neg, (C.permLieHom_gen hπ j).2.2, map_neg,
      (braidLieWord_E_F_of_mem hC hsp hadm hw ((hadm.apply_mem_iff j).2 hj)).2, neg_neg,
      hadm.involutive j, (C.torusAut_gen c j).2.1, hcX j hj, Units.val_one, one_smul]
  · change θ (CartanMatrix.serreF C.cartan j) = CartanMatrix.serreF C.cartan j
    rw [hθ, (C.chevalleyLieHom_gen j).2.2, map_neg, (C.permLieHom_gen hπ j).2.1, map_neg,
      (braidLieWord_E_F_of_mem hC hsp hadm hw ((hadm.apply_mem_iff j).2 hj)).1, neg_neg,
      hadm.involutive j, (C.torusAut_gen c j).2.2, hcX j hj, inv_one, Units.val_one, one_smul]
  · change (C.d i : ℂ) • θ (CartanMatrix.serreH C.cartan i) =
      C.cartanVec (C.thetaWord τ w (single i 1))
    have hzero : C.cartanVec (C.wordProd w (mapDomain τ (single i 1))) ∈ C.rootSpace 0 :=
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (C.serreH_mem_rootSpace l)
    rw [thetaWord_apply, cartanVec_neg, hθ, (C.chevalleyLieHom_gen i).1, map_neg,
      (C.permLieHom_gen hπ i).1, map_neg, map_neg, smul_neg, neg_inj, ← map_smul, ← map_smul,
      ← hπ.d_apply i, ← cartanVec_single, braidLieWord_cartanVec,
      ← mapDomain_single (f := τ) (a := i) (b := (1 : ℤ)), C.torusAut_of_mem c hzero,
      torusCharacter_zero, Units.val_one, one_smul]
  · refine ⟨Uq.braidImageE_mem_classicalForm C w (τ i), ?_⟩
    rw [hsp.apply_braidImageE hC]
    change Enveloping.ι C (θ (CartanMatrix.serreF C.cartan i)) = _
    rw [hθ, (C.chevalleyLieHom_gen i).2.2, map_neg, (C.permLieHom_gen hπ i).2.1, map_neg,
      map_neg, C.torusAut_of_mem c
        (C.braidLieWord_mem_rootSpace hC w (C.serreE_mem_rootSpace (τ i))),
      torusCharacter_wordProd_single c (fun l hl => hcX l (hw.1 l hl)), map_neg, map_smul]
    exact (neg_smul (s (τ i)) (Enveloping.ι C
      (C.braidLieWord hC w (CartanMatrix.serreE C.cartan (τ i))))).symm

include hC in
/-- The involution is determined by its values. -/
theorem _root_.FurtherTheory.ClassicalLimit.IsWordInvolution.unique
    {θ θ' : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    (h : IsWordInvolution C X τ w s sp θ)
    (h' : IsWordInvolution C X τ w s sp θ') : θ = θ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  have hH : ∀ i, θ (CartanMatrix.serreH C.cartan i) = θ' (CartanMatrix.serreH C.cartan i) :=
    fun i => smul_right_injective _ (Nat.cast_ne_zero.2 (C.d_pos i).ne' : (C.d i : ℂ) ≠ 0)
      ((h3 i).trans (h3' i).symm)
  have hF : ∀ i, θ (CartanMatrix.serreF C.cartan i) = θ' (CartanMatrix.serreF C.cartan i) := by
    intro i
    by_cases hi : i ∈ X
    · exact (h2 i hi).2.trans (h2' i hi).2.symm
    · obtain ⟨a, ha⟩ := h4 i hi
      obtain ⟨b, hb⟩ := h4' i hi
      exact C.ι_injective hC (ha.trans hb.symm)
  have hfix : ∀ y, θ y = θ' y → θ (θ' y) = y := fun y e => by rw [← e, h1]
  have hE : ∀ j, θ (θ' (CartanMatrix.serreE C.cartan j)) = CartanMatrix.serreE C.cartan j := by
    intro j
    rw [C.eq_smul_serreE (x := θ (θ' (CartanMatrix.serreE C.cartan j))) (a := 1) ?_ ?_,
      one_smul]
    · refine (mem_piece_iff (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC)).2 fun l => ?_
      rw [coroot_rootLattice_toOther, simpleCoroot_single, one_mul]
      change ⁅CartanMatrix.serreH C.cartan l, θ (θ' (CartanMatrix.serreE C.cartan j))⁆ =
        C.cartan l j • θ (θ' (CartanMatrix.serreE C.cartan j))
      conv_lhs => rw [← hfix _ (hH l)]
      rw [← LieEquiv.map_lie, ← LieEquiv.map_lie, CartanMatrix.serre_lie_H_E, map_zsmul,
        map_zsmul]
    · conv_lhs => rw [← hfix _ (hF j)]
      rw [← LieEquiv.map_lie, ← LieEquiv.map_lie, CartanMatrix.serre_lie_E_F, if_pos rfl,
        hfix _ (hH j), one_smul]
  refine LieEquiv.ext fun x => LieHom.congr_fun (C.lieHom_ext_serre (φ := θ.toLieHom)
    (ψ := θ'.toLieHom) (fun j => ?_) hF) x
  have h5 := congrArg θ (hE j)
  rw [h1] at h5
  exact h5.symm

include hC in
/-- **The involution `θ(X, τ)` exists and is unique.** -/
theorem existsUnique_isWordInvolution (hsp : Uq.IsQuotientSpecialisation C sp)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hs : C.IsWordTwistingCharacter X τ w s) :
    ∃! θ, IsWordInvolution C X τ w s sp θ := by
  obtain ⟨θ, hθ, -, -⟩ := exists_isWordInvolution hC hsp hadm hw hs
  exact ⟨θ, hθ, fun θ' h => h.unique hC hθ⟩

include hC in
/-- The involution sends the root space of `γ` to that of `Θ γ`. -/
theorem _root_.FurtherTheory.ClassicalLimit.IsWordInvolution.mem_rootSpace (hsp : Uq.IsQuotientSpecialisation C sp)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hs : C.IsWordTwistingCharacter X τ w s)
    {θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    (h : IsWordInvolution C X τ w s sp θ) {γ : I →₀ ℤ}
    {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ C.rootSpace γ) :
    θ x ∈ C.rootSpace (C.thetaWord τ w γ) := by
  obtain ⟨θ', hθ', -, hmem⟩ := exists_isWordInvolution hC hsp hadm hw hs
  rw [h.unique hC hθ']
  exact hmem γ x hx

end QuantumGroup.CartanDatum

end
