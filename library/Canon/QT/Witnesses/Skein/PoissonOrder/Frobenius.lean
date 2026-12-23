import Canon.Skein.PoissonOrder.Frobenius
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Quaternion
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.Bialgebra.TensorProduct

noncomputable section

open TensorProduct Coalgebra MonoidAlgebra MvPolynomial

namespace QT.Witnesses.Skein.PoissonOrder.Frobenius

/-- The group algebra `ℚ[ℤˣ] = ℚ[ℤ/2]`. -/
abbrev QZ2 : Type := MonoidAlgebra ℚ ℤˣ

/-- `ℚ[x, y]`. -/
abbrev R2 : Type := MvPolynomial (Fin 2) ℚ

/-- `Mat₂(ℚ[x, y])`. -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) R2

lemma pderiv_comm (i j : Fin 2) (f : R2) : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  have hc : ∀ (m : Fin 2) (q : Prop) [Decidable q], pderiv m (if q then (1 : R2) else 0) = 0 := by
    intro m q _
    split_ifs <;> simp
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply, hc, mul_zero, add_zero, h]
    ring

/-- The Darboux bracket `{f, g} = ∂ₓf ∂ᵧg − ∂ᵧf ∂ₓg`. -/
def darbouxFun (f g : R2) : R2 :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- The Darboux Poisson algebra `ℚ[x, y]`, `{x, y} = 1`. -/
def darboux : PoissonAlgebra ℚ R2 where
  bracket := LinearMap.mk₂ ℚ darbouxFun
    (fun f f' g => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
    (fun f g g' => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
  bracket_self f := by simp only [LinearMap.mk₂_apply, darbouxFun]; ring
  leibniz f g h := by simp only [LinearMap.mk₂_apply, darbouxFun, pderiv_mul]; ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply, darbouxFun, pderiv_mul, map_sub, LinearMap.sub_apply,
      pderiv_comm 1 0]
    ring

lemma darboux_bracket (f g : R2) :
    darboux.bracket f g = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := rfl

lemma darboux_bracket_X : darboux.bracket (X 0) (X 1) = 1 := by
  simp [darboux_bracket, pderiv_X]

lemma darboux_bracket_C_left (r : ℚ) (f : R2) : darboux.bracket (C r) f = 0 := by
  simp [darboux_bracket]

lemma darboux_bracket_C_right (f : R2) (r : ℚ) : darboux.bracket f (C r) = 0 := by
  simp [darboux_bracket]

/-- The entrywise bracket `D_z a = (a_ij ↦ {z, a_ij})`. -/
def matDerivation : R2 →ₗ[ℚ] M2 →ₗ[ℚ] M2 :=
  LinearMap.mk₂ ℚ (fun z a => a.map (darboux.bracket z))
    (fun z z' a => by ext; simp)
    (fun c z a => by ext; simp)
    (fun z a b => by ext; simp)
    (fun c z a => by ext; simp)

lemma matDerivation_apply (z : R2) (a : M2) (i j : Fin 2) :
    matDerivation z a i j = darboux.bracket z (a i j) := rfl

/-- `Mat₂(ℚ[x, y])` over the Darboux plane: `φ` the scalars, `D` the entrywise bracket. -/
def matOrder : PoissonOrder darboux M2 where
  toAlgHom := (Algebra.ofId R2 M2).restrictScalars ℚ
  injective z z' h := by
    have := congrFun (congrFun h 0) 0
    simpa [Matrix.algebraMap_matrix_apply] using this
  commute z a := Algebra.commutes z a
  finite := by
    classical
    refine ⟨Finset.univ.image fun p : Fin 2 × Fin 2 => Matrix.single p.1 p.2 (1 : R2), fun a =>
      ⟨fun x => ∑ i, ∑ j, x i j * a i j, ?_⟩⟩
    rw [Finset.sum_image]
    · conv_lhs => rw [Matrix.matrix_eq_sum_single a]
      rw [← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hc : ∑ r, ∑ s, Matrix.single i j (1 : R2) r s * a r s = a i j := by
        rw [Fintype.sum_eq_single i fun x hx => by simp [Ne.symm hx],
          Fintype.sum_eq_single j fun s hs => by simp [Ne.symm hs]]
        simp
      simp only [AlgHom.coe_restrictScalars', Algebra.ofId_apply]
      rw [hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_single,
        smul_eq_mul, mul_one]
    · rintro ⟨i, j⟩ - ⟨i', j'⟩ - h
      have := congrFun (congrFun h i) j
      dsimp only at this
      rw [Matrix.single_apply_same, Matrix.single_apply] at this
      split_ifs at this with hh
      · exact Prod.ext hh.1.symm hh.2.symm
      · exact absurd this one_ne_zero
  derivation := matDerivation
  derivation_mul z a b := by
    refine Matrix.ext fun i j => ?_
    simp only [matDerivation_apply, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
      darboux.leibniz, map_add]
    ring
  derivation_toAlgHom f g := by
    ext i j
    simp only [matDerivation_apply, AlgHom.coe_restrictScalars', Algebra.ofId_apply,
      Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp

/-- `J_u = diag(1, u)`. -/
def sgn (u : ℤˣ) : M2 := Matrix.diagonal ![1, ((u : ℤ) : R2)]

lemma sgn_mul (u v : ℤˣ) : sgn u * sgn v = sgn (u * v) := by
  rw [sgn, sgn, sgn, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

lemma sgn_one : sgn 1 = 1 := by
  rw [sgn, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

lemma sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := by
  rw [sgn_mul, Int.units_mul_self, sgn_one]

lemma sgn_comm (u v : ℤˣ) : sgn u * sgn v = sgn v * sgn u := by
  rw [sgn_mul, sgn_mul, mul_comm]

/-- `u ↦ J_u`, a group homomorphism into `Mat₂(ℚ[x, y])`. -/
def sgnHom : ℤˣ →* M2 where
  toFun := sgn
  map_one' := sgn_one
  map_mul' u v := (sgn_mul u v).symm

/-- Conjugation `a ↦ J_u a J_u` (`J_u⁻¹ = J_u`). -/
def conjEnd (u : ℤˣ) : Module.End ℚ M2 :=
  LinearMap.mulLeft ℚ (sgn u) ∘ₗ LinearMap.mulRight ℚ (sgn u)

lemma conjEnd_apply (u : ℤˣ) (a : M2) : conjEnd u a = sgn u * a * sgn u := by
  simp [conjEnd, mul_assoc]

/-- The conjugation action of `ℤˣ` on `Mat₂(ℚ[x, y])`. -/
def conjHom : ℤˣ →* Module.End ℚ M2 where
  toFun := conjEnd
  map_one' := by ext1 a; simp [conjEnd_apply, sgn_one]
  map_mul' u v := by
    refine LinearMap.ext fun a => ?_
    have e : sgn (u * v) = sgn u * sgn v := (sgn_mul u v).symm
    have e' : sgn (u * v) = sgn v * sgn u := by rw [mul_comm]; exact (sgn_mul v u).symm
    rw [Module.End.mul_apply, conjEnd_apply, conjEnd_apply, conjEnd_apply]
    nth_rw 1 [e]
    rw [e']
    simp only [mul_assoc]

lemma conjAct_single (u : ℤˣ) (c : ℚ) (a : M2) :
    MonoidAlgebra.lift ℚ (Module.End ℚ M2) ℤˣ conjHom (single u c) a =
      c • (sgn u * a * sgn u) := by
  simp [lift_single, conjHom, conjEnd_apply]

lemma conj_mul (u : ℤˣ) (a b : M2) :
    sgn u * (a * b) * sgn u = sgn u * a * sgn u * (sgn u * b * sgn u) := by
  calc sgn u * (a * b) * sgn u = sgn u * a * (sgn u * sgn u) * b * sgn u := by
        rw [sgn_mul_self]; simp only [mul_one, mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- `A_q = Mat₂(ℚ[x, y])` as a `ℚ[ℤˣ]`-module algebra, by conjugation with `J_u`. -/
def conjModuleAlgebra : Bialgebra.ModuleAlgebra ℚ QZ2 M2 where
  act := MonoidAlgebra.lift ℚ (Module.End ℚ M2) ℤˣ conjHom
  act_mul h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_tmul]
    | single u c =>
      rw [comul_single, CommSemiring.comul_apply]
      simp only [tensorTensorTensorComm_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
        lsingle_apply, AlgHom.toLinearMap_apply, LinearMap.mul'_apply, conjAct_single, one_smul]
      rw [mul_smul_comm, conj_mul]
  act_one h := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_smul]
    | single u c =>
      rw [conjAct_single, mul_one, sgn_mul_self, counit_single, CommSemiring.counit_apply]

/-- `ℚ[ℤˣ]` acting on `B` through its counit, `h . b = ε(h) b` (the trivial `G`-action; for `B`
the group algebra itself, the adjoint action, `ℤˣ` being commutative). -/
def counitModuleAlgebra (B : Type) [CommRing B] [Algebra ℚ B] :
    Bialgebra.ModuleAlgebra ℚ QZ2 B where
  act := (Algebra.ofId ℚ (Module.End ℚ B)).comp (Bialgebra.counitAlgHom ℚ QZ2)
  act_mul h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_tmul]
    | single x c =>
      simp [comul_single, Algebra.smul_def]
      ring
  act_one h := by simp [Algebra.smul_def]

lemma counitModuleAlgebra_act (B : Type) [CommRing B] [Algebra ℚ B] (h : QZ2) (b : B) :
    (counitModuleAlgebra B).act h b = counit (R := ℚ) h • b := by
  simp [counitModuleAlgebra, Algebra.smul_def]

lemma darboux_bracket_intCast (z : R2) (n : ℤ) : darboux.bracket z (n : R2) = 0 := by
  simp [darboux_bracket, Derivation.map_intCast]

lemma darboux_bracket_one (z : R2) : darboux.bracket z 1 = 0 := by
  simp [darboux_bracket]

/-- `(Mat₂(ℚ[x, y]), ℚ[x, y], {·, ·})` as a Frobenius Poisson order for `G = ℤˣ`: `fr = id`,
`δ = 0`, `G` trivial on `Z` and acting on `A_q` by conjugation with `J_u = diag(1, u)`. -/
def frobeniusOrder :
    FrobeniusPoissonOrder (AlgHom.id ℚ QZ2) (0 : QZ2 →ₗ[ℚ] QZ2 ⊗[ℚ] QZ2) darboux
      conjModuleAlgebra where
  toPoissonOrder := matOrder
  actZ := counitModuleAlgebra R2
  act_bracket x a b := by
    rw [LinearMap.zero_apply, map_zero, add_zero]
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single u c =>
      simp only [counitModuleAlgebra_act, comul_single, CommSemiring.comul_apply,
        TensorProduct.map_tmul, lsingle_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.flip_apply, AlgHom.toLinearMap_apply, counit_single, CommSemiring.counit_apply,
        one_smul, map_smul]
  toAlgHom_act h z := by
    rw [AlgHom.id_apply]
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single u c =>
      change matOrder.toAlgHom _ = conjModuleAlgebra.act (single u c) _
      rw [counitModuleAlgebra_act, map_smul, conjModuleAlgebra, conjAct_single, counit_single,
        CommSemiring.counit_apply, ← (matOrder.commute z (sgn u)).eq, mul_assoc, sgn_mul_self,
        mul_one]

/-- `ℚ[ℤˣ]` as a `ℚ[ℤˣ]`-comodule algebra through the coproduct `Δ`. -/
def comulComoduleAlgebra : Bialgebra.ComoduleAlgebra ℚ QZ2 QZ2 where
  coact := Bialgebra.comulAlgHom ℚ QZ2
  coassoc := Coalgebra.coassoc
  counit_coact := by
    ext x
    simp

/-- The setup `(H, H') = (ℚ[ℤˣ], ℚ[ℤˣ])`: coaction `Δ`, adjoint action (`= ε`-action, `ℤˣ`
commutative). -/
def setup : HopfAlgebra.MomentMapSetup ℚ QZ2 QZ2 :=
  ⟨comulComoduleAlgebra, counitModuleAlgebra QZ2⟩

/-- `μ_q : ℚ[ℤˣ] → Mat₂(ℚ[x, y])`, `u ↦ J_u`. -/
def muQ : QZ2 →ₐ[ℚ] M2 := MonoidAlgebra.lift ℚ M2 ℤˣ sgnHom

lemma muQ_single (u : ℤˣ) (c : ℚ) : muQ (single u c) = c • sgn u := by
  simp [muQ, lift_single, sgnHom]

lemma sgn_comm_muQ (u : ℤˣ) (x : QZ2) : sgn u * muQ x = muQ x * sgn u := by
  have e : sgn u = muQ (single u 1) := by rw [muQ_single, one_smul]
  rw [e, ← map_mul, ← map_mul, mul_comm]

/-- `u ↦ J_u` is a quantum moment map: `J_u a = (J_u a J_u) J_u`. -/
def quantumMomentMap :
    HopfAlgebra.QuantumMomentMap setup.coaction setup.action
      conjModuleAlgebra.act.toLinearMap where
  toAlgHom := muQ
  map_smul h x := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp [HopfAlgebra.MomentMapSetup.action]
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | single u c =>
      simp only [HopfAlgebra.MomentMapSetup.action, setup, AlgHom.toLinearMap_apply,
        counitModuleAlgebra_act, counit_single, CommSemiring.counit_apply, map_smul]
      rw [conjModuleAlgebra, conjAct_single, sgn_comm_muQ, mul_assoc, sgn_mul_self, mul_one]
  mul_eq x a := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | single u c =>
      simp only [HopfAlgebra.MomentMapSetup.coaction, setup, comulComoduleAlgebra,
        AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply, comul_single,
        CommSemiring.comul_apply, TensorProduct.map_tmul, lsingle_apply, TensorProduct.lift.tmul,
        LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply']
      rw [conjModuleAlgebra, conjAct_single, muQ_single, one_smul, mul_smul_comm, smul_mul_assoc,
        mul_assoc, sgn_mul_self, mul_one]

/-- `incl : O(G) → O_q(G)`, the `ℓ`-th power map `u ↦ u^ℓ` for `ℓ = 2`. -/
def incl : QZ2 →ₐ[ℚ] QZ2 :=
  MonoidAlgebra.lift ℚ QZ2 ℤˣ ((MonoidAlgebra.of ℚ ℤˣ).comp (powMonoidHom 2 : ℤˣ →* ℤˣ))

/-- `μ^* = ε : O(G) → ℚ ⊂ ℚ[x, y]`. -/
def classicalMoment : QZ2 →ₐ[ℚ] R2 :=
  (Algebra.ofId ℚ R2).comp (Bialgebra.counitAlgHom ℚ QZ2)

lemma muQ_incl (h : QZ2) : muQ (incl h) = matOrder.toAlgHom (classicalMoment h) := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single u c =>
    simp only [incl, lift_single, MonoidHom.comp_apply, powMonoidHom_apply,
      MonoidAlgebra.of_apply, Int.units_sq, map_smul, muQ_single, sgn_one]
    simp [classicalMoment, matOrder, Algebra.smul_def]

/-- The quantum moment map `u ↦ J_u` is Frobenius: `μ_q(u²) = 1 = φ(ε(u))`. -/
def frobeniusMomentMap : frobeniusOrder.FrobeniusQuantumMomentMap setup incl where
  toQuantumMomentMap := quantumMomentMap
  classical := classicalMoment
  toAlgHom_incl h := muQ_incl h

/-- The Frobenius quantum moment map is weakly `ℤˣ`-Hamiltonian: `G` acts trivially on `O(G)`
(conjugation, `ℤˣ` commutative), `dr = 0`, and `{μ^* h, a} = {ε(h), a} = 0`. -/
def weaklyHamiltonian :
    frobeniusOrder.WeaklyHamiltonian setup incl (counitModuleAlgebra QZ2)
      (0 : QZ2 →ₗ[ℚ] QZ2 ⊗[ℚ] QZ2) where
  toFrobeniusQuantumMomentMap := frobeniusMomentMap
  classical_act x h := by
    change classicalMoment _ = (counitModuleAlgebra R2).act x _
    rw [counitModuleAlgebra_act, counitModuleAlgebra_act, map_smul]
    rfl
  classical_bracket h a := by
    change darboux.bracket (classicalMoment h) a = _
    simp [classicalMoment, MvPolynomial.algebraMap_eq, darboux_bracket_C_left]

lemma matDerivation_sgn (z : R2) (u : ℤˣ) : matDerivation z (sgn u) = 0 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [matDerivation_apply, sgn, darboux_bracket_intCast, darboux_bracket_one]

lemma matDerivation_conj (z : R2) (u : ℤˣ) (a : M2) :
    matDerivation z (sgn u * a * sgn u) = sgn u * matDerivation z a * sgn u := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [matDerivation_apply, sgn, Matrix.diagonal_mul, Matrix.mul_diagonal, darboux.leibniz,
      darboux_bracket_intCast]

/-- The weakly Hamiltonian structure is `ℤˣ`-Hamiltonian: `D_z(J_u) = 0` and `D_z` commutes with
conjugation by `J_u` (the `J_u` are constant matrices), for every `z`. -/
def hamiltonian :
    frobeniusOrder.Hamiltonian setup incl (counitModuleAlgebra QZ2)
      (0 : QZ2 →ₗ[ℚ] QZ2 ⊗[ℚ] QZ2) where
  toWeaklyHamiltonian := weaklyHamiltonian
  derivation_toAlgHom z _ h := by
    change matDerivation z (muQ h) = 0
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | single u c => rw [muQ_single, map_smul, matDerivation_sgn, smul_zero]
  derivation_act z _ x a := by
    change matDerivation z (conjModuleAlgebra.act x a) = conjModuleAlgebra.act x (matDerivation z a)
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single u c =>
      rw [conjModuleAlgebra, conjAct_single, conjAct_single, map_smul, matDerivation_conj]

section GroupKernel

variable {k G G' : Type*} [CommRing k] [Group G] [Group G'] (f : G →* G')

/-- `k[ker f] ⊆ k[G]`, the image of `k[ker f] → k[G]`. -/
abbrev groupKernelAlg : Subalgebra k (MonoidAlgebra k G) :=
  (mapDomainAlgHom k k f.ker.subtype).range

lemma mapDomainAlgHom_ker_subtype (x : MonoidAlgebra k f.ker) :
    mapDomainAlgHom k k f (mapDomainAlgHom k k f.ker.subtype x) =
      algebraMap k (MonoidAlgebra k G') (counit (R := k) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single n c =>
    simp [mapDomainAlgHom_apply, counit_single, MonoidAlgebra.coe_algebraMap,
      (MonoidHom.mem_ker.1 n.2)]

lemma counit_mapDomainAlgHom_ker_subtype (x : MonoidAlgebra k f.ker) :
    counit (R := k) (mapDomainAlgHom k k f.ker.subtype x) = counit (R := k) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single n c => simp [mapDomainAlgHom_apply, counit_single]

/-- The Hopf kernel of `k[f] : k[G] → k[G']` for a surjective group hom `f`: the group algebra
`k[ker f] ⊆ k[G]`, the classical exact sequence `k[ker f] → k[G] → k[G']`. -/
def groupKernelSubalgebra (hf : Function.Surjective f) :
    HopfAlgebra.KernelSubalgebra (mapDomainAlgHom k k f) where
  toSubalgebra := groupKernelAlg f
  comul_mem h hh := by
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 hh
    set φ := mapDomainAlgHom k k f.ker.subtype
    refine ⟨TensorProduct.map φ.rangeRestrict.toLinearMap φ.rangeRestrict.toLinearMap
      (comul (R := k) x), ?_⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    exact CoalgHomClass.map_comp_comul_apply (mapDomainBialgHom k f.ker.subtype) x
  fr_eq h hh := by
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 hh
    rw [mapDomainAlgHom_ker_subtype, counit_mapDomainAlgHom_ker_subtype]
  ker_eq := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun a ha => ?_
    · rintro h ⟨hh, hε⟩
      obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 hh
      rw [SetLike.mem_coe, RingHom.mem_ker, mapDomainAlgHom_ker_subtype,
        ← counit_mapDomainAlgHom_ker_subtype, hε, map_zero]
    set s := Function.surjInv hf
    have key : ∀ b : MonoidAlgebra k G, b - mapDomain s (mapDomainAlgHom k k f b) ∈
        Ideal.span {h | h ∈ groupKernelAlg f ∧ counit (R := k) h = 0} := by
      intro b
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, mapDomain_add, add_sub_add_comm]
        exact add_mem hx hy
      | single g c =>
        have hn : (s (f g))⁻¹ * g ∈ f.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hf, inv_mul_cancel]
        have e : single g c - mapDomain s (mapDomainAlgHom k k f (single g c)) =
            single (s (f g)) (1 : k) * (single ((s (f g))⁻¹ * g) c - single 1 c) := by
          rw [mapDomainAlgHom_apply, mapDomain_single, mapDomain_single, mul_sub,
            single_mul_single, single_mul_single, mul_inv_cancel_left, mul_one, one_mul]
        rw [e]
        refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨single ⟨_, hn⟩ c - single 1 c, ?_⟩, ?_⟩)
        · rw [map_sub]
          simp [mapDomainAlgHom_apply, mapDomain_single]
        · simp [counit_single]
    have h0 : mapDomain s (mapDomainAlgHom k k f a) = 0 := by
      rw [RingHom.mem_ker] at ha
      rw [ha, mapDomain_zero]
    simpa only [h0, sub_zero] using key a

/-- `ℚ[K^{±2}] ⊆ ℚ[K^{±1}]`, the Hopf kernel of `fr : ℚ[ℤ] → ℚ[ℤ/2]`, `K ↦ σ`: a genuine
(non-degenerate) instance, `u` infinite-dimensional, `fr` neither injective nor the counit. -/
def kernelZ2 :
    HopfAlgebra.KernelSubalgebra (mapDomainAlgHom ℚ ℚ
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2)))) :=
  groupKernelSubalgebra _ (ZMod.intCast_surjective (n := 2))

end GroupKernel

section QuantumPlane

open scoped Quaternion

/-- The Euler derivation `Xᵢ ∂ᵢ` of `ℚ[X, Y]`. -/
def euler (i : Fin 2) (f : R2) : R2 := X i * pderiv i f

lemma euler_apply (i : Fin 2) (f : R2) : euler i f = X i * pderiv i f := rfl

@[simp] lemma euler_add (i : Fin 2) (f g : R2) : euler i (f + g) = euler i f + euler i g := by
  simp only [euler_apply, map_add]; ring

@[simp] lemma euler_sub (i : Fin 2) (f g : R2) : euler i (f - g) = euler i f - euler i g := by
  simp only [euler_apply, map_sub]; ring

@[simp] lemma euler_zero (i : Fin 2) : euler i 0 = 0 := by simp [euler_apply]

@[simp] lemma euler_smul (i : Fin 2) (c : ℚ) (f : R2) : euler i (c • f) = c • euler i f := by
  simp only [euler_apply, smul_eq_C_mul, pderiv_mul, pderiv_C, zero_mul, zero_add]; ring

lemma euler_mul (i : Fin 2) (f g : R2) : euler i (f * g) = euler i f * g + f * euler i g := by
  simp only [euler_apply, pderiv_mul]; ring

@[simp] lemma euler_C (i : Fin 2) (r : ℚ) : euler i (C r) = 0 := by simp [euler_apply]

@[simp] lemma euler_C_mul (i : Fin 2) (c : ℚ) (f : R2) : euler i (C c * f) = C c * euler i f := by
  rw [euler_mul, euler_C, zero_mul, zero_add]

@[simp] lemma euler_four (i : Fin 2) : euler i 4 = 0 := by
  rw [← map_ofNat C 4, euler_C]

@[simp] lemma euler_one (i : Fin 2) : euler i 1 = 0 := by simp [euler_apply]

@[simp] lemma euler_X_self (i : Fin 2) : euler i (X i) = X i := by simp [euler_apply]

@[simp] lemma euler_zero_X_one : euler 0 (X 1 : R2) = 0 := by simp [euler_apply, pderiv_X]

@[simp] lemma euler_one_X_zero : euler 1 (X 0 : R2) = 0 := by simp [euler_apply, pderiv_X]

lemma euler_comm (f : R2) : euler 0 (euler 1 f) = euler 1 (euler 0 f) := by
  simp only [euler_apply, pderiv_mul, pderiv_comm 0 1]
  simp [pderiv_X]
  ring

/-- The log-canonical bracket `{f, g} = ℓ² (Y∂ᵧf · X∂ₓg − X∂ₓf · Y∂ᵧg)`, `ℓ = 2`: `{Y, X} = 4XY`. -/
def logFun (f g : R2) : R2 := 4 * (euler 1 f * euler 0 g - euler 0 f * euler 1 g)

/-- The log-canonical Poisson algebra `ℚ[X, Y]`, `{Y, X} = XY`: the semiclassical limit of the
quantum plane `xy = q yx` over its centre `ℚ[x², y²]` at `q = -1` (De Concini–Kac–Procesi:
`{x^ℓ, y^ℓ} = ℓ² x^ℓ y^ℓ` up to sign). -/
def logCanonical : PoissonAlgebra ℚ R2 where
  bracket := LinearMap.mk₂ ℚ logFun
    (fun f f' g => by unfold logFun; rw [euler_add, euler_add]; ring)
    (fun c f g => by unfold logFun; rw [euler_smul, euler_smul, smul_mul_assoc, smul_mul_assoc,
      ← smul_sub, mul_smul_comm])
    (fun f g g' => by unfold logFun; rw [euler_add, euler_add]; ring)
    (fun c f g => by unfold logFun; rw [euler_smul, euler_smul, mul_smul_comm, mul_smul_comm,
      ← smul_sub, mul_smul_comm])
  bracket_self f := by rw [LinearMap.mk₂_apply]; unfold logFun; ring
  leibniz f g h := by
    simp only [LinearMap.mk₂_apply]
    unfold logFun
    rw [euler_mul, euler_mul]
    ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply]
    unfold logFun
    simp only [euler_mul, euler_sub, euler_comm]
    ring

lemma logCanonical_bracket (f g : R2) :
    logCanonical.bracket f g = 4 * (euler 1 f * euler 0 g - euler 0 f * euler 1 g) := rfl

/-- The quantum plane `ℚ_{-1}[x, y]` (`xy = -yx`) as the quaternion algebra `ℍ[ℚ[X, Y], X, Y]`
over its centre `ℚ[X, Y] = ℚ[x², y²]`: `x = i`, `y = j`, `xy = k`. -/
abbrev QP : Type := ℍ[R2, X 0, X 1]

/-- `D_z` on the quantum plane: `{z, ·}` on the centre, `D_z x = 2 Y∂ᵧz · x`,
`D_z y = -2 X∂ₓz · y`; on monomials `D_z a = ω(deg z, deg a) z a`, `ω(m, n) = m₂n₁ - m₁n₂`. -/
def qpDerivFun (z : R2) (a : QP) : QP :=
  ⟨logCanonical.bracket z a.re,
    logCanonical.bracket z a.imI + 2 * euler 1 z * a.imI,
    logCanonical.bracket z a.imJ - 2 * euler 0 z * a.imJ,
    logCanonical.bracket z a.imK + 2 * (euler 1 z - euler 0 z) * a.imK⟩

/-- `D : ℚ[X, Y] → Der(ℚ_{-1}[x, y])`. -/
def qpDeriv : R2 →ₗ[ℚ] QP →ₗ[ℚ] QP :=
  LinearMap.mk₂ ℚ qpDerivFun
    (fun z z' a => by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpDerivFun, logCanonical_bracket] <;> ring)
    (fun c z a => by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpDerivFun, logCanonical_bracket, smul_eq_C_mul] <;> ring)
    (fun z a b => by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpDerivFun, logCanonical_bracket] <;> ring)
    (fun c z a => by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpDerivFun, logCanonical_bracket, smul_eq_C_mul] <;> ring)

lemma qpDeriv_apply (z : R2) (a : QP) : qpDeriv z a = qpDerivFun z a := rfl

/-- The quantum plane at `q = -1` as a Poisson order over its centre `ℚ[x², y²]`. -/
def qpOrder : PoissonOrder logCanonical QP where
  toAlgHom := (Algebra.ofId R2 QP).restrictScalars ℚ
  injective z z' h := by
    have := congrArg QuaternionAlgebra.re h
    simpa using this
  commute z a := Algebra.commutes z a
  finite := by
    classical
    let e : Fin 4 → QP := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
    refine ⟨Finset.univ.image e, fun a =>
      ⟨fun x => x.re * a.re + x.imI * a.imI + x.imJ * a.imJ + x.imK * a.imK, ?_⟩⟩
    rw [Finset.sum_image]
    · ext <;> simp [e, Fin.sum_univ_four, Algebra.ofId_apply, QuaternionAlgebra.coe_algebraMap]
    · intro i _ j _ h
      fin_cases i <;> fin_cases j <;> simp_all [e, QuaternionAlgebra.ext_iff]
  derivation := qpDeriv
  derivation_mul z a b := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [qpDeriv_apply, qpDerivFun, logCanonical_bracket, euler_mul, mul_add, add_mul,
        mul_sub, sub_mul] <;> ring
  derivation_toAlgHom f g := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [qpDeriv_apply, qpDerivFun, Algebra.ofId_apply,
        QuaternionAlgebra.coe_algebraMap]

/-- `σ_s : f(X, Y) ↦ f(sX, Y)`, the point `s` of `G_m` acting on `ℚ[X, Y]` (`X` of weight `1`). -/
def scale (s : ℚ) : R2 →ₐ[ℚ] R2 := aeval ![C s * X 0, X 1]

@[simp] lemma scale_X0 (s : ℚ) : scale s (X 0) = C s * X 0 := by simp [scale]

@[simp] lemma scale_X1 (s : ℚ) : scale s (X 1) = X 1 := by simp [scale]

@[simp] lemma scale_C (s r : ℚ) : scale s (C r) = C r := by simp [scale]

lemma scale_euler (s : ℚ) (i : Fin 2) (f : R2) : scale s (euler i f) = euler i (scale s f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    rw [euler_mul, map_add, map_mul, map_mul, h, map_mul, euler_mul]
    congr 2
    fin_cases i <;> fin_cases n <;> simp

lemma scale_bracket (s : ℚ) (f g : R2) :
    scale s (logCanonical.bracket f g) = logCanonical.bracket (scale s f) (scale s g) := by
  simp [logCanonical_bracket, scale_euler, map_ofNat]

lemma scale_scale (s t : ℚ) (f : R2) : scale s (scale t f) = scale (s * t) f := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i <;> simp [C_mul]
  ring

lemma scale_one (f : R2) : scale 1 f = f := by
  rw [← AlgHom.id_apply (R := ℚ) f]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i <;> simp

/-- `s ↦ σ_s`, the `ℚˣ`-action on `ℚ[X, Y]`. -/
def scaleHom : ℚˣ →* Module.End ℚ R2 where
  toFun s := (scale s).toLinearMap
  map_one' := LinearMap.ext fun f => by simp [scale_one]
  map_mul' s t := LinearMap.ext fun f => by simp [scale_scale]

/-- The Euler derivation `X∂ₓ` as an endomorphism. -/
def eulerEnd : Module.End ℚ R2 where
  toFun := euler 0
  map_add' := euler_add 0
  map_smul' := euler_smul 0

/-- `U = ℚ[ℚˣ] ⊗ U(Lie G_m)`, `U(Lie G_m) = Sym(ℚ)`: the points and the Lie algebra of `G_m`. -/
abbrev UG : Type := MonoidAlgebra ℚ ℚˣ ⊗[ℚ] SymmetricAlgebra ℚ ℚ

/-- The generator `e = ι 1` of `Lie G_m` acting by `X∂ₓ`. -/
def symAct : SymmetricAlgebra ℚ ℚ →ₐ[ℚ] Module.End ℚ R2 :=
  (Polynomial.aeval (R := ℚ) eulerEnd).comp (SymmetricAlgebra.lift
    (LinearMap.toSpanSingleton ℚ (Polynomial ℚ) Polynomial.X))

lemma symAct_ι (c : ℚ) : symAct (SymmetricAlgebra.ι ℚ ℚ c) = c • eulerEnd := by
  simp [symAct, SymmetricAlgebra.lift_ι_apply]

lemma scale_comm_euler (s : ℚ) : Commute (scale s).toLinearMap eulerEnd :=
  LinearMap.ext fun f => by simp [eulerEnd, scale_euler]

/-- `U` acting on `ℚ[X, Y]`: `s ⊗ e^n ↦ σ_s (X∂ₓ)^n`. -/
def uAct : UG →ₐ[ℚ] Module.End ℚ R2 :=
  Algebra.TensorProduct.lift (MonoidAlgebra.lift ℚ (Module.End ℚ R2) ℚˣ scaleHom) symAct
    (fun x y => by
      induction y using SymmetricAlgebra.induction with
      | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
      | ι c =>
        rw [symAct_ι]
        refine Commute.smul_right ?_ c
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add]; exact hx.add_left hy
        | single s c' =>
          rw [MonoidAlgebra.lift_single]
          exact (scale_comm_euler _).smul_left c'
      | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
      | add a b ha hb => rw [map_add]; exact ha.add_right hb)

lemma uAct_single (s : ℚˣ) (f : R2) :
    uAct (MonoidAlgebra.single s 1 ⊗ₜ 1) f = scale s f := by
  simp [uAct, Algebra.TensorProduct.lift_tmul, MonoidAlgebra.lift_single, scaleHom]

lemma uAct_ι (f : R2) : uAct (1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1) f = euler 0 f := by
  simp [uAct, Algebra.TensorProduct.lift_tmul, symAct_ι, eulerEnd]

/-- `U` is generated by the points `s ⊗ 1` and `1 ⊗ e`. -/
lemma ug_induction (S : Subalgebra ℚ UG) (hs : ∀ s : ℚˣ, MonoidAlgebra.single s 1 ⊗ₜ 1 ∈ S)
    (he : (1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1 ∈ S) (x : UG) : x ∈ S := by
  induction x using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | tmul u v =>
    rw [show u ⊗ₜ[ℚ] v = (u ⊗ₜ 1) * (1 ⊗ₜ v) by simp [Algebra.TensorProduct.tmul_mul_tmul]]
    refine S.mul_mem ?_ ?_
    · induction u using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [TensorProduct.add_tmul]; exact S.add_mem hx hy
      | single s c =>
        rw [show MonoidAlgebra.single s c = c • MonoidAlgebra.single s (1 : ℚ) by simp,
          ← TensorProduct.smul_tmul']
        exact S.smul_mem (hs s) c
    · induction v using SymmetricAlgebra.induction with
      | algebraMap r =>
        rw [← Algebra.TensorProduct.algebraMap_apply']
        exact S.algebraMap_mem r
      | ι c =>
        rw [show SymmetricAlgebra.ι ℚ ℚ c = c • SymmetricAlgebra.ι ℚ ℚ 1 by
          rw [← map_smul, smul_eq_mul, mul_one], TensorProduct.tmul_smul]
        exact S.smul_mem he c
      | mul a b ha hb =>
        rw [show (1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ[ℚ] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) by
          simp [Algebra.TensorProduct.tmul_mul_tmul]]
        exact S.mul_mem ha hb
      | add a b ha hb => rw [TensorProduct.tmul_add]; exact S.add_mem ha hb

lemma comul_gen_s (s : ℚˣ) : Coalgebra.comul (R := ℚ)
    (MonoidAlgebra.single s (1 : ℚ) ⊗ₜ[ℚ] (1 : SymmetricAlgebra ℚ ℚ)) =
      (MonoidAlgebra.single s 1 ⊗ₜ 1) ⊗ₜ (MonoidAlgebra.single s 1 ⊗ₜ 1) := by
  simp [Algebra.TensorProduct.one_def, AlgebraTensorModule.tensorTensorTensorComm_tmul]

lemma comul_gen_e : Coalgebra.comul (R := ℚ)
    ((1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ[ℚ] SymmetricAlgebra.ι ℚ ℚ 1) =
      (1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1) ⊗ₜ (1 ⊗ₜ 1) +
        (1 ⊗ₜ 1) ⊗ₜ (1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1) := by
  simp [Algebra.TensorProduct.one_def, AlgebraTensorModule.tensorTensorTensorComm_tmul,
    SymmetricAlgebra.comul_ι, TensorProduct.tmul_add]

lemma counit_gen_s (s : ℚˣ) : Coalgebra.counit (R := ℚ)
    (MonoidAlgebra.single s (1 : ℚ) ⊗ₜ[ℚ] (1 : SymmetricAlgebra ℚ ℚ)) = 1 := by
  simp

lemma counit_gen_e : Coalgebra.counit (R := ℚ)
    ((1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ[ℚ] SymmetricAlgebra.ι ℚ ℚ 1) = 0 := by
  simp [SymmetricAlgebra.counit_ι]

lemma uAct_one_tmul (f : R2) : uAct ((1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ 1) f = f := by
  rw [← Algebra.TensorProduct.one_def, map_one, Module.End.one_apply]

section Law

variable {V M : Type*} [Ring V] [Bialgebra ℚ V] [AddCommGroup M] [Module ℚ M]
  (act : V →ₐ[ℚ] Module.End ℚ M) (β : M →ₗ[ℚ] M →ₗ[ℚ] M)

/-- `act ⊗ act : V ⊗ V → End(M ⊗ M)`. -/
def act2 : V ⊗[ℚ] V →ₐ[ℚ] Module.End ℚ (M ⊗[ℚ] M) :=
  (Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)).comp
    (Algebra.TensorProduct.map act act)

lemma lift_compl₁₂_eq (w : V ⊗[ℚ] V) (a b : M) :
    lift (β.compl₁₂ (act.toLinearMap.flip a) (act.toLinearMap.flip b)) w =
      lift β (act2 act w (a ⊗ₜ b)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [act2, Module.endTensorEndAlgHom_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The elements `x` with `x.β(a, b) = β(x₍₁₎.a, x₍₂₎.b)`. -/
def lawSub : Subalgebra ℚ V where
  carrier := {x | act x ∘ₗ lift β = lift β ∘ₗ act2 act (Bialgebra.comulAlgHom ℚ V x)}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, hy, ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq, AlgHom.commutes, Module.algebraMap_end_eq_smul_id,
      LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]

lemma mem_lawSub_iff (x : V) : x ∈ lawSub act β ↔ ∀ a b, act x (β a b) =
    lift (β.compl₁₂ (act.toLinearMap.flip a) (act.toLinearMap.flip b)) (Coalgebra.comul x) := by
  simp only [lift_compl₁₂_eq]
  constructor
  · intro h a b
    simpa using LinearMap.congr_fun h (a ⊗ₜ b)
  · intro h
    exact TensorProduct.ext' fun a b => by simpa using h a b

/-- The elements `x` with `x.m = ε(x) m`. -/
def fixSub (m : M) : Subalgebra ℚ V where
  carrier := {x | act x m = Bialgebra.counitAlgHom ℚ V x • m}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, map_mul, Module.End.mul_apply, hy, map_smul, hx, smul_smul, mul_comm]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_smul]
  algebraMap_mem' c := by
    simp [Module.algebraMap_end_eq_smul_id]

lemma mem_fixSub_iff (m : M) (x : V) :
    x ∈ fixSub act m ↔ act x m = Coalgebra.counit (R := ℚ) x • m := Iff.rfl

end Law

/-- `ℚ[X, Y]` as a `U`-module algebra. -/
def zModuleAlgebra : Bialgebra.ModuleAlgebra ℚ UG R2 where
  act := uAct
  act_mul h a b := by
    have hh : h ∈ lawSub uAct (LinearMap.mul ℚ R2) := by
      refine ug_induction _ (fun s => ?_) ?_ h <;> rw [mem_lawSub_iff] <;> intro a b
      · rw [comul_gen_s]; simp [uAct_single]
      · rw [comul_gen_e]; simp [uAct_ι, uAct_one_tmul, euler_mul]
    have e := (mem_lawSub_iff _ _ h).1 hh a b
    rw [LinearMap.mul_apply'] at e
    rw [e]
    induction (Coalgebra.comul (R := ℚ) h) using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
  act_one h := by
    have hh : h ∈ fixSub uAct (1 : R2) := by
      refine ug_induction _ (fun s => ?_) ?_ h <;> rw [mem_fixSub_iff]
      · simp [uAct_single]
      · simp [uAct_ι]
    exact hh

/-- `t ∈ ℚˣ` on `ℚ_{-1}[x, y]`: `x ↦ t x`, `y ↦ y` (so `X = x² ↦ t² X`). -/
def qpEndFun (t : ℚ) (a : QP) : QP :=
  ⟨scale (t ^ 2) a.re, C t * scale (t ^ 2) a.imI, scale (t ^ 2) a.imJ, C t * scale (t ^ 2) a.imK⟩

/-- `t ∈ ℚˣ` on `ℚ_{-1}[x, y]`, as an endomorphism. -/
def qpEnd (t : ℚ) : Module.End ℚ QP where
  toFun := qpEndFun t
  map_add' a b := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEndFun] <;> ring
  map_smul' c a := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEndFun, smul_eq_C_mul] <;> ring

lemma qpEnd_apply (t : ℚ) (a : QP) : qpEnd t a = qpEndFun t a := rfl

lemma qpEnd_mul (t : ℚ) (a b : QP) : qpEnd t (a * b) = qpEnd t a * qpEnd t b := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEnd_apply, qpEndFun, C_pow] <;> ring

lemma qpEnd_one (t : ℚ) : qpEnd t 1 = 1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEnd_apply, qpEndFun]

/-- `t ↦ (x ↦ t x, y ↦ y)`. -/
def qpHom : ℚˣ →* Module.End ℚ QP where
  toFun t := qpEnd t
  map_one' := LinearMap.ext fun a => by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEnd_apply, qpEndFun, scale_one]
  map_mul' s t := LinearMap.ext fun a => by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [qpEnd_apply, qpEndFun, scale_scale, C_mul, mul_pow] <;> ring

lemma qpHom_apply (t : ℚˣ) : qpHom t = qpEnd t := rfl

lemma qpAct_single (t : ℚˣ) (c : ℚ) (a : QP) :
    MonoidAlgebra.lift ℚ (Module.End ℚ QP) ℚˣ qpHom (MonoidAlgebra.single t c) a =
      c • qpEnd t a := by
  simp [MonoidAlgebra.lift_single, qpHom_apply]

/-- `A_q = ℚ_{-1}[x, y]` in `Rep_q(G_m)`: a `ℚ[ℚˣ]`-module algebra. -/
def qpModuleAlgebra : Bialgebra.ModuleAlgebra ℚ (MonoidAlgebra ℚ ℚˣ) QP where
  act := MonoidAlgebra.lift ℚ (Module.End ℚ QP) ℚˣ qpHom
  act_mul h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, TensorProduct.add_tmul]
    | single u c =>
      rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply]
      simp only [tensorTensorTensorComm_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
        lsingle_apply, AlgHom.toLinearMap_apply, LinearMap.mul'_apply, qpAct_single, one_smul,
        qpEnd_mul]
      rw [mul_smul_comm]
  act_one h := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_smul]
    | single u c => simp [qpHom_apply, qpEnd_one]

/-- The quantum Frobenius `fr : ℚ[ℚˣ] → U`, `t ↦ t² ⊗ 1` (the isogeny `t ↦ t^ℓ`, `ℓ = 2`). -/
def frG : MonoidAlgebra ℚ ℚˣ →ₐ[ℚ] UG :=
  (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)).comp
    (MonoidAlgebra.mapDomainAlgHom ℚ ℚ (powMonoidHom 2 : ℚˣ →* ℚˣ))

lemma frG_single (t : ℚˣ) (c : ℚ) :
    frG (MonoidAlgebra.single t c) = c • (MonoidAlgebra.single (t ^ 2) 1 ⊗ₜ 1) := by
  simp [frG, MonoidAlgebra.mapDomainAlgHom_apply, TensorProduct.smul_tmul']

lemma bracket_mem_lawSub (x : UG) : x ∈ lawSub uAct logCanonical.bracket := by
  refine ug_induction _ (fun s => ?_) ?_ x <;> rw [mem_lawSub_iff] <;> intro a b
  · rw [comul_gen_s]; simp [uAct_single, scale_bracket]
  · rw [comul_gen_e]
    simp [uAct_ι, uAct_one_tmul, logCanonical_bracket, euler_mul, euler_comm]
    ring

/-- The quantum plane `ℚ_{-1}[x, y]` over its centre `ℚ[x², y²]`, for `G = G_m` (`x` of weight
`1`, `y` of weight `0`) with the quantum Frobenius `t ↦ t²` and zero cobracket (`Lie G_m` is
one-dimensional): a Frobenius Poisson order, `Z = ℚ[X, Y]` log-canonical (`{Y, X} = 4XY`). -/
def qpFrobeniusOrder :
    FrobeniusPoissonOrder frG (0 : UG →ₗ[ℚ] UG ⊗[ℚ] UG) logCanonical qpModuleAlgebra where
  toPoissonOrder := qpOrder
  actZ := zModuleAlgebra
  act_bracket x a b := by
    rw [LinearMap.zero_apply, map_zero, add_zero]
    exact (mem_lawSub_iff _ _ x).1 (bracket_mem_lawSub x) a b
  toAlgHom_act h z := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single t c =>
      change qpOrder.toAlgHom (uAct (frG _) z) = qpModuleAlgebra.act _ (qpOrder.toAlgHom z)
      rw [frG_single, map_smul, LinearMap.smul_apply, uAct_single, qpModuleAlgebra]
      simp only [qpAct_single]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpOrder, qpEnd_apply, qpEndFun, Algebra.ofId_apply,
          QuaternionAlgebra.coe_algebraMap]

/-- `K = -1 ∈ ℚˣ`, acting on `ℚ_{-1}[x, y]` by `q^{wt} = (-1)^{wt}`. -/
abbrev Kq : MonoidAlgebra ℚ ℚˣ := MonoidAlgebra.single (-1 : ℚˣ) 1

/-- The coaction `O_q → H ⊗ O_q`, `z ↦ K ⊗ z`, on `O_q = ℚ[z]`. -/
def coactQ : Polynomial ℚ →ₐ[ℚ] MonoidAlgebra ℚ ℚˣ ⊗[ℚ] Polynomial ℚ :=
  Polynomial.aeval (Kq ⊗ₜ Polynomial.X)

lemma coactQ_X_pow (n : ℕ) : coactQ (Polynomial.X ^ n) =
    MonoidAlgebra.single ((-1 : ℚˣ) ^ n) 1 ⊗ₜ (Polynomial.X ^ n) := by
  rw [map_pow, coactQ, Polynomial.aeval_X, Algebra.TensorProduct.tmul_pow, MonoidAlgebra.single_pow,
    one_pow]

lemma polyLin_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f g : Polynomial ℚ →ₗ[ℚ] M}
    (h : ∀ n : ℕ, f (Polynomial.X ^ n) = g (Polynomial.X ^ n)) : f = g :=
  Polynomial.lhom_ext' fun n => LinearMap.ext_ring (by
    simpa [← Polynomial.C_mul_X_pow_eq_monomial] using h n)

/-- `O_q = ℚ[z]` as an `H`-comodule algebra, `z ↦ K ⊗ z`. -/
def comoduleQ : Bialgebra.ComoduleAlgebra ℚ (MonoidAlgebra ℚ ℚˣ) (Polynomial ℚ) where
  coact := coactQ
  coassoc := polyLin_ext fun n => by
    simp [coactQ_X_pow]
  counit_coact := polyLin_ext fun n => by
    simp [coactQ_X_pow]

/-- `ℚ[ℚˣ]` acting on `B` through its counit (the trivial action). -/
def counitModuleAlgebraG (B : Type) [CommRing B] [Algebra ℚ B] :
    Bialgebra.ModuleAlgebra ℚ (MonoidAlgebra ℚ ℚˣ) B where
  act := (Algebra.ofId ℚ (Module.End ℚ B)).comp (Bialgebra.counitAlgHom ℚ _)
  act_mul h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, TensorProduct.add_tmul]
    | single x c =>
      simp [MonoidAlgebra.comul_single, Algebra.smul_def]
      ring
  act_one h := by simp [Algebra.smul_def]

/-- The setup `(H, O_q) = (ℚ[ℚˣ], ℚ[z])`: coaction `z ↦ K ⊗ z`, trivial action. -/
def qpSetup : HopfAlgebra.MomentMapSetup ℚ (MonoidAlgebra ℚ ℚˣ) (Polynomial ℚ) :=
  ⟨comoduleQ, counitModuleAlgebraG (Polynomial ℚ)⟩

/-- `y = j ∈ ℚ_{-1}[x, y]`. -/
def jq : QP := ⟨0, 0, 1, 0⟩

/-- `t ↦ (x ↦ t x, y ↦ y)` as algebra maps. -/
def qpAlgHom (t : ℚ) : QP →ₐ[ℚ] QP :=
  AlgHom.ofLinearMap (qpEnd t) (qpEnd_one t) (qpEnd_mul t)

lemma qpEnd_jq (t : ℚ) : qpEnd t jq = jq := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEnd_apply, qpEndFun, jq]

lemma jq_mul (a : QP) : jq * a = qpHom (-1) a * jq := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [qpHom_apply, qpEnd_apply, qpEndFun, jq, scale_one]

lemma jq_pow_mul (n : ℕ) (a : QP) : jq ^ n * a = qpHom ((-1) ^ n) a * jq ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, jq_mul, ← mul_assoc, ih, mul_assoc, pow_succ, map_mul,
      Module.End.mul_apply]

/-- `μ_q : ℚ[z] → ℚ_{-1}[x, y]`, `z ↦ y`. -/
def muQP : Polynomial ℚ →ₐ[ℚ] QP := Polynomial.aeval jq

lemma muQP_C (c : ℚ) : muQP (Polynomial.C c) = algebraMap ℚ QP c := Polynomial.aeval_C _ _

lemma qpAlgHom_muQP (t : ℚ) (x : Polynomial ℚ) : qpAlgHom t (muQP x) = muQP x := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine Polynomial.algHom_ext ?_
  simp [muQP, qpAlgHom, qpEnd_jq]

/-- `z ↦ y` is a quantum moment map: `y a = (K.a) y`. -/
def qpQuantumMomentMap :
    HopfAlgebra.QuantumMomentMap qpSetup.coaction qpSetup.action
      qpModuleAlgebra.act.toLinearMap where
  toAlgHom := muQP
  map_smul h x := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp [HopfAlgebra.MomentMapSetup.action, qpSetup, counitModuleAlgebraG]
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | single t c =>
      have e := qpAlgHom_muQP (t : ℚ) x
      simp only [qpAlgHom, AlgHom.ofLinearMap_apply] at e
      simp [HopfAlgebra.MomentMapSetup.action, qpSetup, counitModuleAlgebraG, qpModuleAlgebra,
        qpHom_apply, e, muQP_C, Algebra.smul_def]
  mul_eq x a := by
    induction x using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul']
      simp only [map_smul, smul_mul_assoc]
      congr 1
      simp [HopfAlgebra.MomentMapSetup.coaction, qpSetup, comoduleQ, coactQ_X_pow, muQP,
        qpModuleAlgebra, jq_pow_mul]

/-- `O(G) → O_q(G)`, `w ↦ z^ℓ = z²` (on `ℚ[w] ⊂ ℚ[z]`). -/
def inclQ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval (Polynomial.X ^ 2)

/-- `μ^* : ℚ[w] → ℚ[X, Y]`, `w ↦ Y = y²`. -/
def classicalQ : Polynomial ℚ →ₐ[ℚ] R2 := Polynomial.aeval (X 1)

lemma muQP_inclQ (h : Polynomial ℚ) :
    muQP (inclQ h) = qpOrder.toAlgHom (classicalQ h) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine Polynomial.algHom_ext ?_
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [inclQ, classicalQ, muQP, jq, pow_two, qpOrder, Algebra.ofId_apply,
      QuaternionAlgebra.coe_algebraMap]

/-- `z ↦ y` is a Frobenius quantum moment map: `μ_q(z²) = y² = Y`, `μ^*(w) = Y`. -/
def qpFrobeniusMomentMap : qpFrobeniusOrder.FrobeniusQuantumMomentMap qpSetup inclQ where
  toQuantumMomentMap := qpQuantumMomentMap
  classical := classicalQ
  toAlgHom_incl h := muQP_inclQ h

/-- `U` acting on `O(G) = ℚ[w]` by conjugation (trivially, `G_m` being commutative). -/
def counitModuleAlgebraU (B : Type) [CommRing B] [Algebra ℚ B] :
    Bialgebra.ModuleAlgebra ℚ UG B where
  act := (Algebra.ofId ℚ (Module.End ℚ B)).comp (Bialgebra.counitAlgHom ℚ UG)
  act_mul h a b := by
    have hh : h ∈ lawSub ((Algebra.ofId ℚ (Module.End ℚ B)).comp (Bialgebra.counitAlgHom ℚ UG))
        (LinearMap.mul ℚ B) := by
      refine ug_induction _ (fun s => ?_) ?_ h <;> rw [mem_lawSub_iff] <;> intro a b
      · rw [comul_gen_s]; simp [Algebra.ofId_apply, Module.algebraMap_end_eq_smul_id]
      · rw [comul_gen_e]
        simp [Algebra.ofId_apply, Module.algebraMap_end_eq_smul_id, SymmetricAlgebra.counit_ι]
    have e := (mem_lawSub_iff _ _ h).1 hh a b
    rw [LinearMap.mul_apply'] at e
    rw [e]
    induction (Coalgebra.comul (R := ℚ) h) using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
  act_one h := by simp [Algebra.ofId_apply, Module.algebraMap_end_eq_smul_id]

/-- The dressing tensor `dr(h) = ℓ² w ∂_w h ⊗ e` (`ã(e*) = ℓ² w∂_w` on `O(G_m)`). -/
def drQ : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ ⊗[ℚ] UG :=
  (TensorProduct.mk ℚ (Polynomial ℚ) UG).flip (1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1) ∘ₗ
    LinearMap.mulLeft ℚ (4 * Polynomial.X) ∘ₗ Polynomial.derivative

lemma euler_zero_classicalQ (h : Polynomial ℚ) : euler 0 (classicalQ h) = 0 := by
  simp [euler_apply, classicalQ, Derivation.map_aeval, pderiv_X]

lemma euler_one_classicalQ (h : Polynomial ℚ) :
    euler 1 (classicalQ h) = X 1 * classicalQ (Polynomial.derivative h) := by
  simp [euler_apply, classicalQ, Derivation.map_aeval, pderiv_X]

lemma scale_classicalQ (s : ℚ) (h : Polynomial ℚ) : scale s (classicalQ h) = classicalQ h := by
  rw [← AlgHom.comp_apply]
  congr 1
  exact Polynomial.algHom_ext (by simp [classicalQ])

lemma classicalQ_mem_fixSub (h : Polynomial ℚ) (x : UG) : x ∈ fixSub uAct (classicalQ h) := by
  refine ug_induction _ (fun s => ?_) ?_ x <;> rw [mem_fixSub_iff]
  · simp [uAct_single, scale_classicalQ]
  · simp [uAct_ι, euler_zero_classicalQ]

/-- The Frobenius quantum moment map is weakly `G_m`-Hamiltonian: `μ = Y` is a (group-valued)
moment map, `{Y, a} = ℓ² Y · (X∂ₓ a)`, `X∂ₓ` the generator of `Lie G_m`. -/
def qpWeaklyHamiltonian :
    qpFrobeniusOrder.WeaklyHamiltonian qpSetup inclQ (counitModuleAlgebraU (Polynomial ℚ)) drQ where
  toFrobeniusQuantumMomentMap := qpFrobeniusMomentMap
  classical_act x h := by
    change classicalQ _ = uAct x (classicalQ h)
    rw [(mem_fixSub_iff _ _ x).1 (classicalQ_mem_fixSub h x)]
    simp [counitModuleAlgebraU, Algebra.ofId_apply, Module.algebraMap_end_eq_smul_id]
  classical_bracket h a := by
    change logCanonical.bracket (classicalQ h) a = _
    simp only [drQ, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      TensorProduct.mk_apply, LinearMap.flip_apply, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply]
    change _ = _ * uAct _ a
    rw [uAct_ι, logCanonical_bracket, euler_zero_classicalQ, euler_one_classicalQ]
    change _ = classicalQ _ * _
    simp [classicalQ, map_ofNat]
    ring

lemma bracket_C_mul (z f : R2) (c : ℚ) :
    logCanonical.bracket z (C c * f) = C c * logCanonical.bracket z f := by
  simp [logCanonical_bracket]; ring

lemma invariant_euler {z : R2} (hz : z ∈ qpFrobeniusOrder.invariants) : euler 0 z = 0 := by
  have := (Submodule.mem_iInf _).1 hz (1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, counit_gen_e, zero_smul,
    sub_zero] at this
  exact (uAct_ι z).symm.trans this

lemma invariant_scale {z : R2} (hz : z ∈ qpFrobeniusOrder.invariants) (s : ℚˣ) :
    scale s z = z := by
  have := (Submodule.mem_iInf _).1 hz (MonoidAlgebra.single s 1 ⊗ₜ 1)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, counit_gen_s, one_smul,
    sub_eq_zero] at this
  exact (uAct_single s z).symm.trans this

lemma qpDeriv_mul (z : R2) (a b : QP) : qpDeriv z (a * b) = qpDeriv z a * b + a * qpDeriv z b :=
  qpOrder.derivation_mul z a b

lemma qpDeriv_muQP {z : R2} (hz : euler 0 z = 0) (h : Polynomial ℚ) : qpDeriv z (muQP h) = 0 := by
  induction h using Polynomial.induction_on with
  | C a =>
    rw [muQP_C, IsScalarTower.algebraMap_apply ℚ R2 QP, QuaternionAlgebra.coe_algebraMap,
      MvPolynomial.algebraMap_eq]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [qpDeriv_apply, qpDerivFun, logCanonical_bracket]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, qpDeriv_mul, h, zero_mul, zero_add]
    have hj : qpDeriv z (muQP Polynomial.X) = 0 := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpDeriv_apply, qpDerivFun, muQP, jq, logCanonical_bracket, hz]
    rw [hj, mul_zero]

lemma qpModuleAlgebra_act_single (t : ℚˣ) (c : ℚ) (a : QP) :
    qpModuleAlgebra.act (MonoidAlgebra.single t c) a = c • qpEnd t a :=
  qpAct_single t c a

lemma qpDeriv_qpEnd {z : R2} {t : ℚ} (hs : scale (t ^ 2) z = z) (a : QP) :
    qpDeriv z (qpEnd t a) = qpEnd t (qpDeriv z a) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp only [qpDeriv_apply, qpDerivFun, qpEnd_apply, qpEndFun, bracket_C_mul,
      scale_bracket, scale_euler, hs, map_add, map_sub, map_mul, map_ofNat] <;> ring

/-- The weakly Hamiltonian structure is `G_m`-Hamiltonian: for `z ∈ Z^G = ℚ[Y]`, `D_z(y) = 0`
and `D_z` commutes with the `G_m`-action. -/
def qpHamiltonian :
    qpFrobeniusOrder.Hamiltonian qpSetup inclQ (counitModuleAlgebraU (Polynomial ℚ)) drQ where
  toWeaklyHamiltonian := qpWeaklyHamiltonian
  derivation_toAlgHom z hz h := qpDeriv_muQP (invariant_euler hz) h
  derivation_act z hz x a := by
    change qpDeriv z (qpModuleAlgebra.act x a) = qpModuleAlgebra.act x (qpDeriv z a)
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single t c =>
      have hs := invariant_scale hz (t ^ 2)
      rw [Units.val_pow_eq_pow_val] at hs
      rw [qpModuleAlgebra_act_single, qpModuleAlgebra_act_single, map_smul, qpDeriv_qpEnd hs]

/-- `∂ᵧ` as an endomorphism. -/
def dYEnd : Module.End ℚ R2 := (pderiv 1 : Derivation ℚ R2 R2).toLinearMap

lemma dYEnd_apply (f : R2) : dYEnd f = pderiv 1 f := rfl

lemma scale_pderiv_one (s : ℚ) (f : R2) : scale s (pderiv 1 f) = pderiv 1 (scale s f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    rw [pderiv_mul, map_add, map_mul, map_mul, h, map_mul, pderiv_mul]
    congr 2
    fin_cases n <;> simp [pderiv_X]

lemma euler_zero_pderiv_one (f : R2) : euler 0 (pderiv 1 f) = pderiv 1 (euler 0 f) := by
  simp [euler_apply, pderiv_X, pderiv_comm 0 1]

lemma pderiv_one_euler_one (f : R2) :
    pderiv 1 (euler 1 f) = euler 1 (pderiv 1 f) + pderiv 1 f := by
  simp [euler_apply, pderiv_X]

lemma eulerEnd_comm_dY : Commute eulerEnd dYEnd :=
  LinearMap.ext fun f => by
    simp [eulerEnd, dYEnd_apply, euler_zero_pderiv_one]

lemma scale_comm_dY (s : ℚ) : Commute (scale s).toLinearMap dYEnd :=
  LinearMap.ext fun f => by simp [dYEnd_apply, scale_pderiv_one]

/-- `U_B = ℚ[ℚˣ] ⊗ U(ℚ²)`: the points of `G_m` and the Lie algebra `ℚ²` of `G_m × G_a`. -/
abbrev UB : Type := MonoidAlgebra ℚ ℚˣ ⊗[ℚ] SymmetricAlgebra ℚ (Fin 2 → ℚ)

/-- The generator of `Lie G_a` acting by `∂ᵧ`. -/
def symActY : SymmetricAlgebra ℚ ℚ →ₐ[ℚ] Module.End ℚ R2 :=
  (Polynomial.aeval (R := ℚ) dYEnd).comp (SymmetricAlgebra.lift
    (LinearMap.toSpanSingleton ℚ (Polynomial ℚ) Polynomial.X))

lemma symActY_ι (c : ℚ) : symActY (SymmetricAlgebra.ι ℚ ℚ c) = c • dYEnd := by
  simp [symActY, SymmetricAlgebra.lift_ι_apply]

lemma symAct_comm_dY (x : SymmetricAlgebra ℚ ℚ) : Commute (symAct x) dYEnd := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
  | ι c => rw [symAct_ι]; exact eulerEnd_comm_dY.smul_left c
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

lemma comm_symActY {T : Module.End ℚ R2} (hT : Commute T dYEnd) (y : SymmetricAlgebra ℚ ℚ) :
    Commute T (symActY y) := by
  induction y using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
  | ι c => rw [symActY_ι]; exact hT.smul_right c
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-- `U(ℚ²) → U(ℚ) ⊗ U(ℚ)`, `v ↦ v₀ ⊗ 1 + 1 ⊗ v₁`. -/
def symSplit :
    SymmetricAlgebra ℚ (Fin 2 → ℚ) →ₐ[ℚ] SymmetricAlgebra ℚ ℚ ⊗[ℚ] SymmetricAlgebra ℚ ℚ :=
  SymmetricAlgebra.lift
    ((TensorProduct.mk ℚ _ _).flip 1 ∘ₗ SymmetricAlgebra.ι ℚ ℚ ∘ₗ LinearMap.proj 0 +
      TensorProduct.mk ℚ _ _ 1 ∘ₗ SymmetricAlgebra.ι ℚ ℚ ∘ₗ LinearMap.proj 1)

/-- `U(ℚ²) → End ℚ[X, Y]`, `e₀ ↦ X∂ₓ`, `e₁ ↦ ∂ᵧ`. -/
def symAct2 : SymmetricAlgebra ℚ (Fin 2 → ℚ) →ₐ[ℚ] Module.End ℚ R2 :=
  (Algebra.TensorProduct.lift symAct symActY
    (fun x y => comm_symActY (symAct_comm_dY x) y)).comp symSplit

lemma symAct2_ι (v : Fin 2 → ℚ) :
    symAct2 (SymmetricAlgebra.ι ℚ _ v) = v 0 • eulerEnd + v 1 • dYEnd := by
  simp [symAct2, symSplit, SymmetricAlgebra.lift_ι_apply, Algebra.TensorProduct.lift_tmul,
    symAct_ι, symActY_ι]

lemma scale_comm_symAct2 (s : ℚ) (y : SymmetricAlgebra ℚ (Fin 2 → ℚ)) :
    Commute (scale s).toLinearMap (symAct2 y) := by
  induction y using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
  | ι v =>
    rw [symAct2_ι]
    exact ((scale_comm_euler s).smul_right _).add_right ((scale_comm_dY s).smul_right _)
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-- `U_B` acting on `ℚ[X, Y]`: `s ⊗ e₀^m e₁^n ↦ σ_s (X∂ₓ)^m ∂ᵧ^n`. -/
def ubAct : UB →ₐ[ℚ] Module.End ℚ R2 :=
  Algebra.TensorProduct.lift (MonoidAlgebra.lift ℚ (Module.End ℚ R2) ℚˣ scaleHom) symAct2
    (fun x y => by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x x' hx hx' => rw [map_add]; exact hx.add_left hx'
      | single s c =>
        rw [MonoidAlgebra.lift_single]
        exact (scale_comm_symAct2 _ y).smul_left c)

/-- The generators of `U_B`: the points `s ⊗ 1`, and `e₀ = X∂ₓ`, `e₁ = ∂ᵧ`. -/
abbrev gS (s : ℚˣ) : UB := MonoidAlgebra.single s 1 ⊗ₜ 1

abbrev gE (i : Fin 2) : UB := 1 ⊗ₜ SymmetricAlgebra.ι ℚ _ (Pi.single i 1)

lemma ubAct_gS (s : ℚˣ) (f : R2) : ubAct (gS s) f = scale s f := by
  simp [ubAct, Algebra.TensorProduct.lift_tmul, MonoidAlgebra.lift_single, scaleHom]

lemma ubAct_gE0 (f : R2) : ubAct (gE 0) f = euler 0 f := by
  simp [ubAct, Algebra.TensorProduct.lift_tmul, symAct2_ι, eulerEnd]

lemma ubAct_gE1 (f : R2) : ubAct (gE 1) f = pderiv 1 f := by
  simp [ubAct, Algebra.TensorProduct.lift_tmul, symAct2_ι, dYEnd_apply]

lemma ubAct_one (f : R2) : ubAct 1 f = f := by
  rw [map_one, Module.End.one_apply]

lemma ub_induction (S : Subalgebra ℚ UB) (hs : ∀ s : ℚˣ, gS s ∈ S) (h0 : gE 0 ∈ S)
    (h1 : gE 1 ∈ S) (x : UB) : x ∈ S := by
  induction x using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | tmul u v =>
    rw [show u ⊗ₜ[ℚ] v = (u ⊗ₜ 1) * (1 ⊗ₜ v) by simp [Algebra.TensorProduct.tmul_mul_tmul]]
    refine S.mul_mem ?_ ?_
    · induction u using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [TensorProduct.add_tmul]; exact S.add_mem hx hy
      | single s c =>
        rw [show MonoidAlgebra.single s c = c • MonoidAlgebra.single s (1 : ℚ) by simp,
          ← TensorProduct.smul_tmul']
        exact S.smul_mem (hs s) c
    · induction v using SymmetricAlgebra.induction with
      | algebraMap r =>
        rw [← Algebra.TensorProduct.algebraMap_apply']
        exact S.algebraMap_mem r
      | ι v =>
        have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
          funext i; fin_cases i <;> simp
        rw [hv, map_add, map_smul, map_smul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          TensorProduct.tmul_smul]
        exact S.add_mem (S.smul_mem h0 _) (S.smul_mem h1 _)
      | mul a b ha hb =>
        rw [show (1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ[ℚ] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) by
          simp [Algebra.TensorProduct.tmul_mul_tmul]]
        exact S.mul_mem ha hb
      | add a b ha hb => rw [TensorProduct.tmul_add]; exact S.add_mem ha hb

lemma comul_gS (s : ℚˣ) : comul (R := ℚ) (gS s) = gS s ⊗ₜ gS s := by
  simp [Algebra.TensorProduct.one_def, AlgebraTensorModule.tensorTensorTensorComm_tmul]

lemma comul_gE (i : Fin 2) : comul (R := ℚ) (gE i) = gE i ⊗ₜ 1 + 1 ⊗ₜ gE i := by
  simp [Algebra.TensorProduct.one_def, AlgebraTensorModule.tensorTensorTensorComm_tmul,
    SymmetricAlgebra.comul_ι, TensorProduct.tmul_add]

lemma counit_gS (s : ℚˣ) : counit (R := ℚ) (gS s) = 1 := by simp

lemma counit_gE (i : Fin 2) : counit (R := ℚ) (gE i) = 0 := by simp [SymmetricAlgebra.counit_ι]

example : True := trivial

lemma mem_lawSub_mul (h : UB) : h ∈ lawSub ubAct (LinearMap.mul ℚ R2) := by
  refine ub_induction _ (fun s => ?_) ?_ ?_ h <;> rw [mem_lawSub_iff] <;> intro a b
  · rw [comul_gS]; simp [ubAct_gS]
  · rw [comul_gE]; simp [ubAct_gE0, euler_mul]
  · rw [comul_gE]; simp [ubAct_gE1]; ring

/-- `ℚ[X, Y]` as a `U_B`-module algebra. -/
def zbModuleAlgebra : Bialgebra.ModuleAlgebra ℚ UB R2 where
  act := ubAct
  act_mul h a b := by
    have e := (mem_lawSub_iff _ _ h).1 (mem_lawSub_mul h) a b
    rw [LinearMap.mul_apply'] at e
    rw [e]
    induction (Coalgebra.comul (R := ℚ) h) using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
  act_one h := by
    have hh : h ∈ fixSub ubAct (1 : R2) := by
      refine ub_induction _ (fun s => ?_) ?_ ?_ h <;> rw [mem_fixSub_iff]
      · simp [ubAct_gS]
      · simp [ubAct_gE0]
      · simp [ubAct_gE1]
    exact hh

/-- `U_B ⊗ U_B`. -/
abbrev UB2 : Type := UB ⊗[ℚ] UB

/-- The dual numbers `U_B ⊗ U_B ⊕ ε (U_B ⊗ U_B)`. -/
abbrev DN : Type := TrivSqZeroExt UB2 UB2

lemma dn_comm (a b : DN) : Commute a b := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [TrivSqZeroExt.fst_mul]; exact mul_comm (a.fst : UB2) b.fst
  · simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    rw [mul_comm (TrivSqZeroExt.fst a), mul_comm (TrivSqZeroExt.fst b)]
    exact add_comm _ _

instance : CommRing DN where
  mul_comm a b := dn_comm a b

/-- The cobracket on the generators: `δ(e₁) = ℓ² (e₁ ⊗ e₀ − e₀ ⊗ e₁)`, `δ(e₀) = 0`. -/
def deltaE : UB2 := (4 : ℚ) • (gE 1 ⊗ₜ gE 0 - gE 0 ⊗ₜ gE 1)

/-- `x ↦ Δ(x) + ε δ(x)`, an algebra map into the dual numbers over `U_B ⊗ U_B`. -/
def comulEps : UB →ₐ[ℚ] DN :=
  Algebra.TensorProduct.lift
    ((TrivSqZeroExt.inlAlgHom ℚ UB2 UB2).comp ((Bialgebra.comulAlgHom ℚ UB).comp
      Algebra.TensorProduct.includeLeft))
    (SymmetricAlgebra.lift
      ((TrivSqZeroExt.inlAlgHom ℚ UB2 UB2).toLinearMap ∘ₗ
          (Bialgebra.comulAlgHom ℚ UB).toLinearMap ∘ₗ
          (Algebra.TensorProduct.includeRight (R := ℚ) (A := MonoidAlgebra ℚ ℚˣ)).toLinearMap ∘ₗ
          SymmetricAlgebra.ι ℚ _ +
        (TrivSqZeroExt.inrHom UB2 UB2).restrictScalars ℚ ∘ₗ
          LinearMap.smulRight (LinearMap.proj 1) deltaE))
    (fun _ _ => dn_comm _ _)

/-- The cobracket `δ : U_B → U_B ⊗ U_B` of the Poisson–Lie group `G_m × G_a`. -/
def cobracketB : UB →ₗ[ℚ] UB2 where
  toFun x := (comulEps x).snd
  map_add' x y := by simp
  map_smul' c x := by simp

lemma cobracketB_apply (x : UB) : cobracketB x = (comulEps x).snd := rfl

lemma comulEps_left (u : MonoidAlgebra ℚ ℚˣ) :
    comulEps (u ⊗ₜ 1) = TrivSqZeroExt.inl (comul (R := ℚ) (u ⊗ₜ[ℚ] 1 : UB)) := by
  simp [comulEps, Algebra.TensorProduct.lift_tmul]

lemma comulEps_gE (i : Fin 2) : comulEps (gE i) =
    TrivSqZeroExt.inl (comul (R := ℚ) (gE i)) +
      TrivSqZeroExt.inr ((Pi.single i (1 : ℚ) : Fin 2 → ℚ) 1 • deltaE) := by
  rw [comulEps, Algebra.TensorProduct.lift_tmul, map_one, one_mul, SymmetricAlgebra.lift_ι_apply]
  rfl

lemma fst_comulEps (x : UB) : (comulEps x).fst = comul (R := ℚ) x := by
  have : x ∈ AlgHom.equalizer ((TrivSqZeroExt.fstHom ℚ UB2 UB2).comp comulEps)
      (Bialgebra.comulAlgHom ℚ UB) := by
    refine ub_induction _ (fun s => ?_) ?_ ?_ x <;> simp only [AlgHom.mem_equalizer,
      AlgHom.comp_apply, TrivSqZeroExt.fstHom_apply, Bialgebra.comulAlgHom_apply]
    · rw [comulEps_left, TrivSqZeroExt.fst_inl]
    · rw [comulEps_gE]; simp
    · rw [comulEps_gE]; simp
  simpa using this

lemma cobracketB_mul (x y : UB) : cobracketB (x * y) =
    cobracketB x * comul (R := ℚ) y + comul (R := ℚ) x * cobracketB y := by
  simp only [cobracketB_apply, map_mul, TrivSqZeroExt.snd_mul, fst_comulEps, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

lemma cobracketB_gS (s : ℚˣ) : cobracketB (gS s) = 0 := by
  rw [cobracketB_apply, comulEps_left, TrivSqZeroExt.snd_inl]

lemma cobracketB_gE0 : cobracketB (gE 0) = 0 := by
  rw [cobracketB_apply, comulEps_gE]; simp

lemma cobracketB_gE1 : cobracketB (gE 1) = deltaE := by
  rw [cobracketB_apply, comulEps_gE]; simp

lemma ubAct_mul_law (x : UB) : ubAct x ∘ₗ lift (LinearMap.mul ℚ R2) =
    lift (LinearMap.mul ℚ R2) ∘ₗ act2 ubAct (Bialgebra.comulAlgHom ℚ UB x) :=
  mem_lawSub_mul x

/-- The elements `x` with `x.{a, b} = {x₍₁₎.a, x₍₂₎.b} + (δx)'.a (δx)''.b`. -/
def poissonLawSub : Subalgebra ℚ UB where
  carrier := {x | ubAct x ∘ₗ lift logCanonical.bracket =
    lift logCanonical.bracket ∘ₗ act2 ubAct (Bialgebra.comulAlgHom ℚ UB x) +
      lift (LinearMap.mul ℚ R2) ∘ₗ act2 ubAct (cobracketB x)}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    have hδ : cobracketB (x * y) = cobracketB x * Bialgebra.comulAlgHom ℚ UB y +
        Bialgebra.comulAlgHom ℚ UB x * cobracketB y := by
      simp only [Bialgebra.comulAlgHom_apply]; exact cobracketB_mul x y
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc, hy, LinearMap.comp_add,
      ← LinearMap.comp_assoc, hx, ← LinearMap.comp_assoc, ubAct_mul_law, hδ]
    simp only [map_mul, map_add, Module.End.mul_eq_comp, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.comp_assoc]
    abel
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, map_add, map_add, map_add, map_add, LinearMap.add_comp, hx, hy,
      LinearMap.comp_add, LinearMap.comp_add]
    abel
  algebraMap_mem' c := by
    have h0 : cobracketB (algebraMap ℚ UB c) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.TensorProduct.one_def,
        cobracketB_apply, comulEps_left, TrivSqZeroExt.snd_inl, smul_zero]
    simp only [Set.mem_ofPred_eq, h0, map_zero, LinearMap.comp_zero, add_zero, AlgHom.commutes,
      Module.algebraMap_end_eq_smul_id, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.id_comp, LinearMap.comp_id]

lemma mem_poissonLawSub_iff (x : UB) : x ∈ poissonLawSub ↔ ∀ a b,
    ubAct x (logCanonical.bracket a b) =
      lift (logCanonical.bracket.compl₁₂ (ubAct.toLinearMap.flip a) (ubAct.toLinearMap.flip b))
        (comul (R := ℚ) x) +
      lift ((LinearMap.mul ℚ R2).compl₁₂ (ubAct.toLinearMap.flip a)
        (ubAct.toLinearMap.flip b)) (cobracketB x) := by
  simp only [lift_compl₁₂_eq]
  constructor
  · intro h a b
    simpa using LinearMap.congr_fun h (a ⊗ₜ b)
  · intro h
    exact TensorProduct.ext' fun a b => by simpa using h a b

lemma pderiv_one_bracket (a b : R2) : pderiv 1 (logCanonical.bracket a b) =
    logCanonical.bracket (pderiv 1 a) b + logCanonical.bracket a (pderiv 1 b) +
      4 * (pderiv 1 a * euler 0 b - euler 0 a * pderiv 1 b) := by
  have h4 : pderiv 1 (4 : R2) = 0 := by rw [← map_ofNat C 4, pderiv_C]
  simp [logCanonical_bracket, pderiv_one_euler_one, euler_zero_pderiv_one, h4]
  ring

lemma mem_poissonLawSub (x : UB) : x ∈ poissonLawSub := by
  refine ub_induction _ (fun s => ?_) ?_ ?_ x <;> rw [mem_poissonLawSub_iff] <;> intro a b
  · rw [comul_gS, cobracketB_gS]
    simp [ubAct_gS, scale_bracket]
  · rw [comul_gE, cobracketB_gE0]
    simp [ubAct_gE0, logCanonical_bracket, euler_mul, euler_comm]
    ring
  · rw [comul_gE, cobracketB_gE1, deltaE]
    simp [ubAct_gE0, ubAct_gE1, pderiv_one_bracket, Algebra.smul_def, map_ofNat]

/-- `δ ≠ 0`: its term on `(a, b) = (Y, X)` is `−ℓ² X`. -/
lemma cobracketB_ne_zero : cobracketB ≠ 0 := by
  intro h
  have e := congrArg (fun d => lift ((LinearMap.mul ℚ R2).compl₁₂ (ubAct.toLinearMap.flip (X 1))
    (ubAct.toLinearMap.flip (X 0))) (d (gE 1))) h
  simp only [cobracketB_gE1, deltaE, LinearMap.zero_apply, map_zero] at e
  simp [ubAct_gE0, ubAct_gE1, euler_apply, pderiv_X] at e

/-- The quantum Frobenius into `U_B`: `t ↦ t² ⊗ 1`. -/
def frB : MonoidAlgebra ℚ ℚˣ →ₐ[ℚ] UB :=
  (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)).comp
    (MonoidAlgebra.mapDomainAlgHom ℚ ℚ (powMonoidHom 2 : ℚˣ →* ℚˣ))

lemma ubAct_frB (h : MonoidAlgebra ℚ ℚˣ) : ubAct (frB h) = uAct (frG h) := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single t c =>
    refine LinearMap.ext fun f => ?_
    simp [frB, frG, MonoidAlgebra.mapDomainAlgHom_apply, ubAct, uAct,
      Algebra.TensorProduct.lift_tmul]

/-- The quantum plane `ℚ_{-1}[x, y]` over its centre `ℚ[x², y²]` (log-canonical, `{Y, X} = 4XY`)
as a Frobenius Poisson order for the Poisson–Lie group `G = G_m × G_a` with NON-ZERO cobracket
`δ(e₁) = ℓ² (e₁ ⊗ e₀ − e₀ ⊗ e₁)` (`cobracketB_ne_zero`): `G_m` scales `x` (and, through the
quantum Frobenius `t ↦ t²`, `X = x²`), `G_a` translates `Y` on the centre; `H = ℚ[ℚˣ]`. -/
def affFrobeniusOrder :
    FrobeniusPoissonOrder frB cobracketB logCanonical qpModuleAlgebra where
  toPoissonOrder := qpOrder
  actZ := zbModuleAlgebra
  act_bracket x a b := (mem_poissonLawSub_iff x).1 (mem_poissonLawSub x) a b
  toAlgHom_act h z := by
    change qpOrder.toAlgHom (ubAct (frB h) z) = qpModuleAlgebra.act h (qpOrder.toAlgHom z)
    rw [ubAct_frB]
    exact qpFrobeniusOrder.toAlgHom_act h z

end QuantumPlane

end QT.Witnesses.Skein.PoissonOrder.Frobenius
