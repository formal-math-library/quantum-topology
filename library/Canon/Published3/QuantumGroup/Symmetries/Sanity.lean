/-
Tests of the antiinvolution `σ` and the rescalings of a quantum group.
-/
import Canon.Published3.QuantumGroup.ChevalleyInvolution
import Canon.Published3.QuantumGroup.Symmetries
import Canon.QuantumGroup.Grading
import Canon.QuantumGroup.UqAntiInvolution
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.SerreLadder
import Canon.Lemmas.QuantumGroup.SigmaExistence
import Canon.Lemmas.QuantumGroup.UqAntiInvolution
import Canon.Lemmas.QuantumGroup.UqAtEquiv
import Canon.Lemmas.QuantumGroup.UqBar
import Canon.RepresentationTheory.QuantumGroup.SlTwo.SigmaAntiautomorphism

/-!
# Tests of the symmetries of a quantum group

* `σ` reverses products, is an involution, has the stated values and is determined by them.  It
  exchanges `E_i F_i` with `F_i E_i`, so it is neither the identity nor an algebra map.  It commutes
  with the Chevalley involution `ω`, and for `sl₂` it is `Uqsl2.sigma`.
* The rescaling has the stated values and is determined by them; it multiplies the elements of a
  weight by the value of a character at this weight; rescalings compose like the families of units,
  conjugation by `K_μ` is one, and `ω` inverts them.
-/

noncomputable section

namespace Published3.QuantumGroup.SymmetriesSanity

open _root_.QuantumGroup

variable {k : Type*} [Field k] (q : kˣ) {I : Type*} {Λ : Type*} [AddCommGroup Λ]
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-! ### The antiinvolution `σ` -/

/-- Property: `σ` fixes `1` and reverses products. -/
theorem sigma_mul :
    sigma k q R 1 = 1 ∧ ∀ x y, sigma k q R (x * y) = sigma k q R y * sigma k q R x :=
  ⟨Uq.sigma_one, Uq.sigma_mul⟩

/-- Value: `σ` on the generators. -/
theorem sigma_generators :
    (∀ i, sigma k q R (Uq.E k q R i) = Uq.E k q R i) ∧
      (∀ i, sigma k q R (Uq.F k q R i) = Uq.F k q R i) ∧
      ∀ μ, sigma k q R (Uq.K k q R μ) = Uq.K k q R (-μ) :=
  ⟨Uq.sigma_E, Uq.sigma_F, Uq.sigma_K⟩

/-- Property: `σ` is an involution. -/
theorem sigma_sigma (x : Uq k q R) : sigma k q R (sigma k q R x) = x :=
  Uq.sigma_sigma x

/-- Property: `σ` is the only linear map with its first properties. -/
theorem eq_sigma (f : Uq k q R →ₗ[k] Uq k q R) (h1 : f 1 = 1) (hmul : ∀ x y, f (x * y) = f y * f x)
    (hE : ∀ i, f (Uq.E k q R i) = Uq.E k q R i) (hF : ∀ i, f (Uq.F k q R i) = Uq.F k q R i)
    (hK : ∀ μ, f (Uq.K k q R μ) = Uq.K k q R (-μ)) : f = sigma k q R :=
  Uq.linearMap_ext_of_antihom h1 Uq.sigma_one hmul Uq.sigma_mul
    (fun i => (hE i).trans (Uq.sigma_E i).symm) (fun i => (hF i).trans (Uq.sigma_F i).symm)
    (fun μ => (hK μ).trans (Uq.sigma_K μ).symm)

/-- Non-example: `σ` exchanges `E_i F_i` with `F_i E_i`, and these differ where `q_i ≠ q_i⁻¹`.  So
`σ` is neither the identity nor an algebra map. -/
theorem sigma_E_mul_F_ne (i : I) (hq : ((q ^ C.d i : kˣ) : k) ≠ ((q ^ C.d i)⁻¹ : kˣ)) :
    sigma k q R (Uq.E k q R i * Uq.F k q R i) = Uq.F k q R i * Uq.E k q R i ∧
      sigma k q R (Uq.E k q R i * Uq.F k q R i) ≠
        sigma k q R (Uq.E k q R i) * sigma k q R (Uq.F k q R i) := by
  obtain ⟨hE, hF, -⟩ := sigma_generators q R
  rw [(sigma_mul q R).2, hE, hF]
  exact ⟨rfl, (Uq.E_mul_F_ne_F_mul_E R i hq).symm⟩

/-- Link: for `sl₂`, with one index of symmetrizer `1` and `q ≠ q⁻¹`, `σ` is the antiautomorphism
`Uqsl2.sigma`. -/
theorem exists_algEquiv_uqsl2 (C : CartanDatum Unit) (hC : C.cartan = .of fun _ _ => 2)
    (hd : C.d = 1) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) :
    ∃ e : Uqsl2 q ≃ₐ[k] Uq k q (RootDatum.rootLattice C), ∀ x,
      sigma k q _ (e x) = e (Uqsl2.sigma q x).unop := by
  obtain ⟨A, d, h1, h2, h3, h4⟩ := C
  obtain rfl : A = .of fun _ _ => 2 := hC
  obtain rfl : d = 1 := hd
  obtain ⟨e, he⟩ := Uq.exists_algEquiv_uqAt
    (⟨.of fun _ _ => 2, 1, h1, h2, h3, h4⟩ : CartanDatum Unit) q fun i => by simpa using hq
  refine ⟨e, fun x => ?_⟩
  let s := RootDatum.rootLattice (⟨.of fun _ _ => 2, 1, h1, h2, h3, h4⟩ : CartanDatum Unit)
  let f : Uqsl2 q →ₐ[k] (Uq k q s)ᵐᵒᵖ := (Uq.sigmaHom k q s).comp e.toAlgHom
  let g : Uqsl2 q →ₐ[k] (Uq k q s)ᵐᵒᵖ := (AlgHom.op e.toAlgHom).comp (Uqsl2.sigmaHom q)
  have hE : ∀ i, Uq.sigmaHom k q s (Uq.E k q s i) = MulOpposite.op (Uq.E k q s i) :=
    fun i => Uq.lift_E ..
  have hF : ∀ i, Uq.sigmaHom k q s (Uq.F k q s i) = MulOpposite.op (Uq.F k q s i) :=
    fun i => Uq.lift_F ..
  have hK : ∀ μ, Uq.sigmaHom k q s (Uq.K k q s μ) = MulOpposite.op (Uq.K k q s (-μ)) :=
    fun μ => Uq.lift_K ..
  have hfg : f = g := Uqsl2.Presentation.algHom_ext q fun a => by
    change Uq.sigmaHom k q s (e (UqAt.gen _ 1 q a)) =
      MulOpposite.op (e (Uqsl2.sigmaHom q (UqAt.gen _ 1 q a)).unop)
    rw [Uqsl2.sigmaHom_gen, MulOpposite.unop_op]
    cases a with
    | E i => exact ((congrArg _ (he i).1).trans (hE i)).trans (congrArg _ (he i).1.symm)
    | F i => exact ((congrArg _ (he i).2.1).trans (hF i)).trans (congrArg _ (he i).2.1.symm)
    | K i => exact ((congrArg _ (he i).2.2.1).trans (hK _)).trans (congrArg _ (he i).2.2.2.symm)
    | Kinv i =>
      refine ((congrArg _ (he i).2.2.2).trans (hK _)).trans ?_
      rw [neg_neg]
      exact congrArg _ (he i).2.2.1.symm
  exact congrArg MulOpposite.unop (DFunLike.congr_fun hfg x)

/-- Property: `σ` commutes with the Chevalley involution `ω`. -/
theorem chevalleyInvolution_sigma (x : Uq k q R) :
    chevalleyInvolution k q R (sigma k q R x) = sigma k q R (chevalleyInvolution k q R x) := by
  have hE : ∀ i, chevalleyInvolution k q R (Uq.E k q R i) = Uq.F k q R i := Uq.chevalleyHom_E
  have hF : ∀ i, chevalleyInvolution k q R (Uq.F k q R i) = Uq.E k q R i := Uq.chevalleyHom_F
  have hK : ∀ μ, chevalleyInvolution k q R (Uq.K k q R μ) = Uq.K k q R (-μ) := Uq.chevalleyHom_K
  obtain ⟨sE, sF, sK⟩ := sigma_generators q R
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, map_smul, (sigma_mul q R).1, map_smul,
      map_one]
  | E i => rw [sE, hE, sF]
  | F i => rw [sF, hF, sE]
  | K μ => rw [sK, hK, hK, sK]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [(sigma_mul q R).2, map_mul, map_mul, (sigma_mul q R).2, hx, hy]

/-! ### The rescalings -/

variable (c c' : I → kˣ)

/-- Value: the rescaling on the generators. -/
theorem rescale_generators :
    (∀ i, rescale k q R c (Uq.E k q R i) = (c i : k) • Uq.E k q R i) ∧
      (∀ i, rescale k q R c (Uq.F k q R i) = ((c i)⁻¹ : k) • Uq.F k q R i) ∧
      ∀ μ, rescale k q R c (Uq.K k q R μ) = Uq.K k q R μ :=
  ⟨rescaleHom_E c, rescaleHom_F c, rescaleHom_K c⟩

/-- Property: the rescaling is the only algebra map with its values on the generators. -/
theorem eq_rescale (f : Uq k q R →ₐ[k] Uq k q R)
    (hE : ∀ i, f (Uq.E k q R i) = (c i : k) • Uq.E k q R i)
    (hF : ∀ i, f (Uq.F k q R i) = ((c i)⁻¹ : k) • Uq.F k q R i)
    (hK : ∀ μ, f (Uq.K k q R μ) = Uq.K k q R μ) : f = rescale k q R c := by
  obtain ⟨h1, h2, h3⟩ := rescale_generators q R c
  exact Uq.hom_ext (fun i => (hE i).trans (h1 i).symm) (fun i => (hF i).trans (h2 i).symm)
    fun μ => (hK μ).trans (h3 μ).symm

/-- Property: the rescaling multiplies the elements of weight `μ` by `χ μ`, for every character `χ`
of the lattice with `χ (α_i) = c_i`.  This is the definition of the source. -/
theorem rescale_of_mem_gradedPart (χ : Multiplicative Λ →* kˣ)
    (hχ : ∀ i, χ (Multiplicative.ofAdd (R.root i)) = c i) {μ : Λ} {x : Uq k q R}
    (hx : x ∈ Uq.gradedPart k q R μ) :
    rescale k q R c x = ((χ (Multiplicative.ofAdd μ) : kˣ) : k) • x := by
  obtain ⟨hE, hF, hK⟩ := rescale_generators q R c
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, List.sum_cons, ofAdd_add,
        map_mul, Units.val_mul, ← smul_mul_smul_comm]
      congr 1
      rcases s with i | i | μ
      · exact (hE i).trans (by rw [← hχ]; rfl)
      · refine (hF i).trans ?_
        rw [← hχ, ← Units.val_inv_eq_inv_val, ← map_inv]
        rfl
      · refine (hK μ).trans ?_
        change _ = ((χ 1 : kˣ) : k) • _
        rw [map_one, Units.val_one, one_smul]
        rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

/-- Property: rescalings compose like the families of units. -/
theorem rescale_rescale (x : Uq k q R) :
    rescale k q R c (rescale k q R c' x) = rescale k q R (c * c') x :=
  DFunLike.congr_fun (rescaleHom_comp c c') x

/-- Example: conjugation by `K_μ` is the rescaling by the units `q ^ ⟨μ, α_i⟩`. -/
theorem K_mul_mul_K_neg (μ : Λ) (x : Uq k q R) :
    Uq.K k q R μ * x * Uq.K k q R (-μ) = rescale k q R (fun i => q ^ R.pairing i μ) x := by
  obtain ⟨hE, hF, hK⟩ := rescale_generators q R fun i => q ^ R.pairing i μ
  induction x using Uq.induction_on with
  | algebraMap r => rw [← Algebra.commutes, mul_assoc, Uq.K_mul_K_neg, mul_one, AlgEquiv.commutes]
  | E i => rw [hE, Uq.K_mul_E, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one]
  | F i =>
    rw [hF, Uq.K_mul_F, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, zpow_neg,
      Units.val_inv_eq_inv_val]
  | K ν => rw [hK, Uq.K_comm, mul_assoc, Uq.K_mul_K_neg, mul_one]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy, map_add]
  | mul x y hx hy =>
    rw [map_mul, ← hx, ← hy, mul_assoc (Uq.K k q R μ * x), ← mul_assoc (Uq.K k q R (-μ)),
      ← mul_assoc (Uq.K k q R (-μ)), Uq.K_neg_mul_K, one_mul, ← mul_assoc, ← mul_assoc]

/-- Property: the Chevalley involution `ω` turns the rescaling by `c` into the rescaling by `c⁻¹`.
-/
theorem rescale_chevalleyInvolution (x : Uq k q R) :
    rescale k q R c (chevalleyInvolution k q R x) =
      chevalleyInvolution k q R (rescale k q R c⁻¹ x) := by
  have hE : ∀ i, chevalleyInvolution k q R (Uq.E k q R i) = Uq.F k q R i := Uq.chevalleyHom_E
  have hF : ∀ i, chevalleyInvolution k q R (Uq.F k q R i) = Uq.E k q R i := Uq.chevalleyHom_F
  have hK : ∀ μ, chevalleyInvolution k q R (Uq.K k q R μ) = Uq.K k q R (-μ) := Uq.chevalleyHom_K
  obtain ⟨rE, rF, rK⟩ := rescale_generators q R c
  obtain ⟨rE', rF', rK'⟩ := rescale_generators q R c⁻¹
  induction x using Uq.induction_on with
  | algebraMap r => simp only [AlgEquiv.commutes]
  | E i => rw [hE, rF, rE', map_smul, hE, Pi.inv_apply, Units.val_inv_eq_inv_val]
  | F i => rw [hF, rE, rF', map_smul, hF, Pi.inv_apply, Units.val_inv_eq_inv_val, inv_inv]
  | K μ => rw [hK, rK, rK', hK]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- Non-example: the rescaling is the identity only if every `c_i` is `1`. -/
theorem eq_one_of_rescale_eq (i : I) (h : rescale k q R c (Uq.E k q R i) = Uq.E k q R i) :
    c i = 1 := by
  rw [(rescale_generators q R c).1] at h
  have h1 : ((c i : k) - 1) • Uq.E k q R i = 0 := by rw [sub_smul, one_smul, h, sub_self]
  have h2 : Uq.E k q R i ≠ 0 := by simpa using Uq.pow_E_ne_zero (k := k) (q := q) R i 1
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right h2))

end Published3.QuantumGroup.SymmetriesSanity

end
