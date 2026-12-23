import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Doublet
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Fusion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyEncircle
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Encircling by the two-dimensional module

Encircling by the two-dimensional module is natural and multiplies a vector of weight `μ` killed
by `E` by `q ^ (μ + 1 - r) + q ^ -(μ + 1 - r)`. So a polynomial in it projects the product of two
typical modules whose parameters have a sum outside the integers onto the summand of top weight.

## Main definitions

* `Canon.UnrolledWeightModule.HasTopLine`: a basis of weight vectors with a single highest one.

## Main results

* `Canon.UnrolledWeightModule.encircle_doublet_highestWeightModule`
* `Canon.UnrolledWeightModule.exists_top_retract`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- Encircling is natural. -/
lemma encircle_natural (U : UnrolledWeightModule r) {W W' : UnrolledWeightModule r} (g : W ⟶ W') :
    g ≫ encircle U W' = encircle U W ≫ g := by
  have h : g ▷ U ≫ (β_ W' U).hom ≫ (β_ U W').hom =
      ((β_ W U).hom ≫ (β_ U W).hom) ≫ g ▷ U := by
    rw [BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right, Category.assoc]
  have h₁ := rightPartialTrace_naturality (W := U) g ((β_ W' U).hom ≫ (β_ U W').hom) (𝟙 W')
  have h₂ := rightPartialTrace_naturality (W := U) (𝟙 W) ((β_ W U).hom ≫ (β_ U W).hom) g
  simp only [id_whiskerRight, Category.id_comp, Category.comp_id] at h₁ h₂
  rw [encircle, encircle, ← h₁, ← h₂, h]

/-- The coevaluation through any basis. -/
lemma coevaluation_eq_sum {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    [FiniteDimensional ℂ V] (b : Module.Basis ι ℂ V) :
    coevaluation ℂ V 1 = ∑ j, b j ⊗ₜ[ℂ] b.coord j := by
  apply ((dualTensorHomEquiv ℂ V V).injective.comp (TensorProduct.comm ℂ V _).injective)
  show dualTensorHom ℂ _ _ (TensorProduct.comm ℂ _ _ _) =
    dualTensorHom ℂ _ _ (TensorProduct.comm ℂ _ _ _)
  refine LinearMap.ext fun v => ?_
  simp only [coevaluation_apply_one, map_sum, TensorProduct.comm_tmul, LinearMap.sum_apply,
    dualTensorHom_apply]
  exact ((Module.Basis.ofVectorSpace ℂ V).sum_repr v).trans (b.sum_repr v).symm

/-- Encircling by the two-dimensional module on a highest vector. -/
theorem encircle_doublet_apply (W : UnrolledWeightModule r) {μ : ℂ} {x : W.obj}
    (hx : x ∈ weightSpace W.obj μ) (hE : W.obj.action E x = 0) :
    linearMap (encircle (doublet r) W) x =
      (qPow r (μ + 1 - r) + qPow r (-(μ + 1 - r))) • x := by
  set U := doublet r
  set f := (β_ W U).hom ≫ (β_ U W).hom
  let e : Fin 2 → U.obj := fun j => (Pi.single j 1 : Fin 2 → ℂ)
  let ψ : Fin 2 → U.obj →ₗ[ℂ] ℂ := fun j =>
    (LinearMap.proj j : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ U.obj.action (Kinv ^ (r - 1))
  have he : ∀ j, e j ∈ weightSpace U.obj (doubletWeight j) := fun j =>
    mem_weightSpace.2
      ((LinearMap.congr_fun (lift_H _ _ _ _ _ (doublet_rel r)) _).trans (hwDiag_single _ _))
  have expand : linearMap (encircle U W) x =
      ∑ j, TensorProduct.rid ℂ W.obj (TensorProduct.map LinearMap.id (ψ j)
        (linearMap f (x ⊗ₜ[ℂ] e j))) := by
    refine Eq.trans ?_ (closure_apply (V := W.obj) (W := U.obj) (linearMap f)
      (U.obj.action (Kinv ^ (r - 1))) (linearMap (pivotalEvaluation U))
      (pivotalEvaluation_tmul U) x e
      (fun j => (LinearMap.proj j : Module.Dual ℂ (Fin 2 → ℂ))))
    refine congrArg (fun u => TensorProduct.rid ℂ W.obj (LinearMap.lTensor W.obj
      (linearMap (pivotalEvaluation U)) (TensorProduct.assoc ℂ W.obj U.obj (Module.Dual ℂ U.obj)
        (LinearMap.rTensor (Module.Dual ℂ U.obj) (linearMap f)
          ((TensorProduct.assoc ℂ W.obj U.obj (Module.Dual ℂ U.obj)).symm (x ⊗ₜ[ℂ] u)))))) ?_
    show coevaluation ℂ (Fin 2 → ℂ) 1 = ∑ j, (Pi.single j 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] _
    refine (coevaluation_eq_sum (Pi.basisFun ℂ (Fin 2))).trans (sum_congr rfl fun j _ => ?_)
    rw [Pi.basisFun_apply]
    rfl
  have hEn : ∀ n, n ≠ 0 → W.obj.action (E ^ n) x = 0 := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero hn)
    rw [Nat.succ_eq_add_one, add_comm, pow_succ, map_mul, Module.End.mul_apply, hE, map_zero]
  have h0 : (0 : ℕ) ∈ range r := mem_range.2 (NeZero.pos r)
  have term : ∀ j, TensorProduct.rid ℂ W.obj (TensorProduct.map LinearMap.id (ψ j)
      (linearMap f (x ⊗ₜ[ℂ] e j))) = qPow r (doubletWeight j * (μ + 1 - r)) • x := by
    intro j
    have hf : linearMap f (x ⊗ₜ[ℂ] e j) = qPow r (μ * doubletWeight j / 2) • ∑ n ∈ range r,
        (rMatrixCoeff r n * qPow r ((doubletWeight j + 2 * n) * (μ - 2 * n) / 2)) •
          (W.obj.action (F ^ n) x ⊗ₜ[ℂ] U.obj.action (E ^ n) (e j)) := by
      refine (congrArg (linearMap (β_ U W).hom)
        ((rMatrixBraiding_tmul hx (he j)).trans (sum_eq_single 0 (fun n _ hn => ?_)
          fun h => absurd h0 h))).trans ?_
      · rw [hEn n hn, TensorProduct.tmul_zero, smul_zero]
      · refine (map_smul _ _ _).trans (congrArg₂ (· • ·) (by simp [rMatrixCoeff]) ?_)
        rw [pow_zero, pow_zero, map_one, map_one]
        exact rMatrixBraiding_tmul (he j) hx
    have val : ∀ n : ℕ, ψ j (U.obj.action (E ^ n) (e j)) =
        if n = 0 then qPow r (-((r - 1 : ℕ) * doubletWeight j)) else 0 := by
      intro n
      have hw := E_pow_mem_weightSpace (he j) n
      refine (congrArg (LinearMap.proj j : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
        (action_Kinv_pow U.property hw (r - 1))).trans ((map_smul _ _ _).trans ?_)
      split_ifs with hn
      · subst hn
        rw [Nat.cast_zero, mul_zero, add_zero, pow_zero, map_one]
        show qPow r _ * (Pi.single j 1 : Fin 2 → ℂ) j = _
        simp
      · refine mul_eq_zero_of_right _ ?_
        have hH := congrFun ((LinearMap.congr_fun (lift_H _ _ _ _ _ (doublet_rel r)) _).symm.trans
          (mem_weightSpace.1 hw)) j
        let v : Fin 2 → ℂ := U.obj.action (E ^ n) (e j)
        have hH' : doubletWeight j * v j = (doubletWeight j + 2 * n) * v j :=
          (hwDiag_apply doubletWeight v j).symm.trans hH
        show v j = 0
        refine (mul_eq_zero.1 (?_ : (2 * (n : ℂ)) * _ = 0)).resolve_left (by simpa using hn)
        linear_combination -hH'
    rw [hf, rid_map_sum (NeZero.pos r) (ψ j) _ _ _ _ _ val, pow_zero, map_one, Module.End.one_apply]
    congr 1
    rw [Nat.cast_zero]
    simp only [rMatrixCoeff_zero, one_mul, mul_zero, add_zero, sub_zero, ← qPow_add]
    rw [Nat.cast_sub (NeZero.pos r)]
    congr 1
    push_cast
    ring
  rw [expand, sum_congr rfl fun j _ => term j, Fin.sum_univ_two, ← add_smul]
  simp [doubletWeight]

/-- Encircling `V_l` by the two-dimensional module is the scalar `q ^ l + q ^ -l`. -/
theorem encircle_doublet_highestWeightModule (l : ℂ) :
    encircle (doublet r) (highestWeightModule r l) =
      (qPow r l + qPow r (-l)) • 𝟙 (highestWeightModule r l) := by
  obtain ⟨h, hE⟩ := top_mem_weightSpace_and_E (r := r) l
  refine hom_ext_highest ((encircle_doublet_apply _ h hE).trans ?_)
  rw [show l + r - 1 + 1 - r = l by ring]
  rfl

/-- The scalars of encircling separate the parameters that are lower by an even number below
`2 r`. -/
lemma qPow_add_qPow_neg_ne {T : ℂ} {j : ℕ} (hT : ∀ n : ℤ, T ≠ n) (h0 : 0 < j) (hj : j < r) :
    qPow r T + qPow r (-T) ≠ qPow r (T - 2 * j) + qPow r (-(T - 2 * j)) := by
  intro h
  have e : (qPow r (T - (T - 2 * j)) - 1) * (qPow r (T + (T - 2 * j)) - 1) = 0 := by
    have a : ∀ x : ℂ, qPow r x * qPow r (-x) = 1 := fun x => qPow_mul_neg r x
    rw [sub_eq_add_neg T (T - 2 * j), qPow_add, qPow_add]
    linear_combination qPow r T * h + qPow r T * qPow r T * a (T - 2 * j) - a T
  rcases mul_eq_zero.1 e with h' | h' <;> rw [sub_eq_zero, qPow_eq_one_iff (NeZero.ne r)] at h'
  · obtain ⟨n, hn⟩ := h'
    have : (j : ℤ) = n * r := by
      exact_mod_cast (show (j : ℂ) = n * r by linear_combination hn / 2)
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · nlinarith
    · omega
    · nlinarith
  · obtain ⟨n, hn⟩ := h'
    exact hT (j + n * r) (by push_cast; linear_combination hn / 2)

/-- A basis of weight vectors whose weights lie `0, 2, …, 2 N` below `Λ`, with `x` the only one of
weight `Λ`. -/
def HasTopLine (X : UnrolledWeightModule r) (Λ : ℂ) (N : ℕ) (x : X.obj) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ X.obj) (w : ι → ℕ) (i₀ : ι), b i₀ = x ∧
    w i₀ = 0 ∧ ∀ i, b i ∈ weightSpace X.obj (Λ - 2 * w i) ∧ w i ≤ N ∧ (w i = 0 → i = i₀)

namespace HasTopLine

variable {X Y : UnrolledWeightModule r} {Λ M : ℂ} {N N' : ℕ} {x : X.obj} {y : Y.obj}

/-- The top vector has the top weight. -/
lemma mem (h : HasTopLine X Λ N x) : x ∈ weightSpace X.obj Λ := by
  obtain ⟨ι, _, b, w, i₀, rfl, h0, hb⟩ := h
  simpa [h0] using (hb i₀).1

/-- The top vector is not zero. -/
lemma ne_zero (h : HasTopLine X Λ N x) : x ≠ 0 := by
  obtain ⟨ι, _, b, w, i₀, rfl, -, -⟩ := h
  exact b.ne_zero i₀

/-- The weights that occur. -/
lemma exists_weight (h : HasTopLine X Λ N x) {μ : ℂ} {v : X.obj} (hv : v ∈ weightSpace X.obj μ)
    (h0 : v ≠ 0) : ∃ k ≤ N, μ = Λ - 2 * k := by
  obtain ⟨ι, _, b, w, i₀, -, -, hb⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra hne
    push Not at hne
    exact h0 (b.repr.injective (Finsupp.ext (by simpa using hne)))
  refine ⟨w i, (hb i).2.1, ?_⟩
  have e : ∀ u, b.repr (X.obj.action H u) i = (Λ - 2 * w i) * b.repr u i := by
    intro u
    conv_lhs => rw [← b.sum_repr u, map_sum]
    simp only [map_smul, mem_weightSpace.1 (hb _).1, smul_smul]
    rw [b.repr_sum_self]
    ring
  have := e v
  rw [mem_weightSpace.1 hv, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  exact mul_right_cancel₀ hi this

/-- The top weight space is the line of the top vector. -/
lemma exists_eq_smul (h : HasTopLine X Λ N x) {v : X.obj} (hv : v ∈ weightSpace X.obj Λ) :
    ∃ c : ℂ, v = c • x := by
  obtain ⟨ι, _, b, w, i₀, rfl, -, hb⟩ := h
  refine ⟨b.repr v i₀, ?_⟩
  conv_lhs => rw [← b.sum_repr v]
  refine sum_eq_single i₀ (fun i _ hi => ?_) fun h => absurd (mem_univ _) h
  have e : b.repr (X.obj.action H v) i = (Λ - 2 * w i) * b.repr v i := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp only [map_smul, mem_weightSpace.1 (hb _).1, smul_smul]
    rw [b.repr_sum_self]
    ring
  rw [mem_weightSpace.1 hv, map_smul, Finsupp.smul_apply, smul_eq_mul] at e
  have hw : (w i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hi ((hb i).2.2 h)
  rw [(mul_eq_zero.1 (show (2 * (w i : ℂ)) * b.repr v i = 0 by linear_combination e)).resolve_left
    (mul_ne_zero two_ne_zero hw), zero_smul]

/-- A typical module has a top line. -/
lemma _root_.Canon.UnrolledWeightModule.hasTopLine_highestWeightModule (l : ℂ) :
    HasTopLine (highestWeightModule r l) (l + r - 1) (r - 1)
      (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) := by
  refine ⟨Fin r, inferInstance, (Pi.basisFun ℂ (Fin r)), fun i => i, ⟨0, NeZero.pos r⟩,
    Pi.basisFun_apply _ _ _, rfl, fun i => ⟨?_, Nat.le_sub_one_of_lt i.isLt, fun h => Fin.ext h⟩⟩
  refine (congrArg (· ∈ _) (Pi.basisFun_apply ℂ (Fin r) i)).mpr ?_
  rw [show l + r - 1 - 2 * ((i : ℕ) : ℂ) = hwWeight r l i from rfl]
  exact single_mem_weightSpace l i

/-- The unit has a top line. -/
lemma unit : HasTopLine (𝟙_ (UnrolledWeightModule r)) 0 0 (1 : ℂ) := by
  refine ⟨Unit, inferInstance, Module.Basis.singleton Unit ℂ, fun _ => 0, (), by simp, rfl,
    fun i => ⟨?_, le_rfl, fun _ => rfl⟩⟩
  refine Module.End.mem_eigenspace_iff.2 ?_
  show algebraMap ℂ (Module.End ℂ ℂ) (Coalgebra.counit (H : UnrolledQuantumGroup.Carrier r)) _ = _
  simp

/-- A product of modules with top lines has one. -/
lemma tensor (hX : HasTopLine X Λ N x) (hY : HasTopLine Y M N' y) :
    HasTopLine (X ⊗ Y) (Λ + M) (N + N') (x ⊗ₜ[ℂ] y) := by
  obtain ⟨ι, _, b, w, i₀, rfl, hw, hb⟩ := hX
  obtain ⟨κ, _, c, z, j₀, rfl, hz, hc⟩ := hY
  refine ⟨ι × κ, inferInstance, b.tensorProduct c, fun p => w p.1 + z p.2, (i₀, j₀),
    Module.Basis.tensorProduct_apply _ _ _ _, by simp [hw, hz], fun p => ⟨?_, ?_, fun h => ?_⟩⟩
  · have := tmul_mem_weightSpace (hb p.1).1 (hc p.2).1
    rw [show Λ + M - 2 * ((w p.1 + z p.2 : ℕ) : ℂ) = Λ - 2 * w p.1 + (M - 2 * z p.2) by
      push_cast; ring]
    rwa [show b.tensorProduct c p = b p.1 ⊗ₜ[ℂ] c p.2 from
      Module.Basis.tensorProduct_apply' _ _ _]
  · exact add_le_add (hb p.1).2.1 (hc p.2).2.1
  · obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 h
    exact Prod.ext ((hb p.1).2.2 h1) ((hc p.2).2.2 h2)

end HasTopLine

/-- A polynomial in encircling is natural. -/
lemma aeval_encircle_natural (U : UnrolledWeightModule r) {W W' : UnrolledWeightModule r}
    (g : W ⟶ W') (P : Polynomial ℂ) :
    g ≫ (Polynomial.aeval (R := ℂ) (A := End W') (encircle U W') P : W' ⟶ W') =
      (Polynomial.aeval (R := ℂ) (A := End W) (encircle U W) P : W ⟶ W) ≫ g := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (Preadditive.comp_add _ _ _ _ _ _).trans ((congrArg₂ (· + ·) hp hq).trans
      (Preadditive.add_comp _ _ _ _ _ _).symm)
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def]
    refine Eq.trans (by exact Linear.comp_smul _ _ _ _ _ _)
      (Eq.trans (congrArg (c • ·) ?_) (Eq.symm (by exact Linear.smul_comp _ _ _ _ _ _)))
    induction n with
    | zero => exact (Category.comp_id g).trans (Category.id_comp g).symm
    | succ n ih =>
      rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← Category.assoc, encircle_natural,
        Category.assoc, Category.assoc]
      exact congrArg (encircle U W ≫ ·) ih

/-- A polynomial in encircling, after a morphism out of `V_l`. -/
lemma comp_aeval_encircle {l : ℂ} {W : UnrolledWeightModule r}
    (g : highestWeightModule r l ⟶ W) (P : Polynomial ℂ) :
    g ≫ (Polynomial.aeval (R := ℂ) (A := End W) (encircle (doublet r) W) P : W ⟶ W) =
      P.eval (qPow r l + qPow r (-l)) • g := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, add_smul, ← hp, ← hq]
    exact Preadditive.comp_add _ _ _ _ _ _
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def, mul_smul]
    refine Eq.trans (by exact Linear.comp_smul _ _ _ _ _ _) (congrArg (c • ·) ?_)
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul]; exact Category.comp_id g
    | succ n ih =>
      rw [pow_succ, pow_succ, End.mul_def, ← Category.assoc, encircle_natural,
        encircle_doublet_highestWeightModule, Linear.smul_comp, Category.id_comp,
        Linear.smul_comp, ih, smul_smul, mul_comm]

/-- A summand `V_b` of a module with a top line of weight `T + r - 1` and weights at most
`2 (r - 1)` steps below it has `b = T - 2 k` for some `k < r`. -/
lemma HasTopLine.exists_parameter {U : UnrolledWeightModule r} {T b : ℂ} {x : U.obj}
    (top : HasTopLine U (T + r - 1) ((r - 1) + (r - 1)) x)
    {π : U ⟶ highestWeightModule r b}
    {ι : highestWeightModule r b ⟶ U} (hb : ι ≫ π = 𝟙 _) :
    ∃ k < r, b = T - 2 * k := by
  have hcancel : ∀ v, linearMap π (linearMap ι v) = v := fun v =>
    congrArg (fun g : highestWeightModule r b ⟶
      highestWeightModule r b => linearMap g v) hb
  have push : ∀ j : Fin r, ∃ k ≤ (r - 1) + (r - 1), hwWeight r b j = T + r - 1 - 2 * k := fun j =>
    top.exists_weight (v := linearMap ι (Pi.single j 1 : Fin r → ℂ))
      (linearMap_mem_weightSpace ι (single_mem_weightSpace b j)) fun h0 => by
        have h1 := (hcancel (Pi.single j 1 : Fin r → ℂ)).symm.trans
          ((congrArg (linearMap π) h0).trans (map_zero _))
        exact one_ne_zero (α := ℂ) ((Pi.single_eq_same (M := fun _ : Fin r => ℂ) j 1).symm.trans
          (congrFun h1 j))
  have hr1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub (NeZero.pos r)]; simp
  obtain ⟨k, -, hk0⟩ := push ⟨0, NeZero.pos r⟩
  obtain ⟨k', hk', hk1⟩ := push ⟨r - 1, by have := NeZero.pos r; omega⟩
  simp only [hwWeight, hr1, Nat.cast_zero] at hk0 hk1
  have : k' = k + (r - 1) := by
    have e : (k' : ℂ) = ((k + (r - 1) : ℕ) : ℂ) := by
      push_cast [hr1]; linear_combination (hk1 - hk0) / 2
    exact_mod_cast e
  exact ⟨k, by have := NeZero.pos r; omega, by linear_combination hk0⟩

/-- The morphisms from `V_T` to a module with a top line of weight `T + r - 1` form at most a
line. -/
lemma HasTopLine.exists_hom_eq_smul {U : UnrolledWeightModule r} {T : ℂ} {N : ℕ} {x : U.obj}
    (top : HasTopLine U (T + r - 1) N x) (f : highestWeightModule r T ⟶ U)
    {g : highestWeightModule r T ⟶ U} (hg : g ≠ 0) : ∃ c : ℂ, f = c • g := by
  obtain ⟨hw, -⟩ := top_mem_weightSpace_and_E (r := r) T
  obtain ⟨c, hc⟩ := top.exists_eq_smul (linearMap_mem_weightSpace f hw)
  obtain ⟨d, hd⟩ := top.exists_eq_smul (linearMap_mem_weightSpace g hw)
  have hd0 : d ≠ 0 := fun h0 => hg (hom_ext_highest ((hd.trans (by rw [h0, zero_smul])).trans
    (LinearMap.zero_apply _).symm))
  refine ⟨c / d, hom_ext_highest (hc.trans ?_)⟩
  refine Eq.trans ?_ (congrArg ((c / d) • ·) hd).symm
  rw [smul_smul, div_mul_cancel₀ c hd0]

/-- A polynomial in encircling projects a module with a top line, and weights at most `2 (r - 1)`
steps below it, onto the summand of top weight. -/
lemma HasTopLine.exists_top_retract {U : UnrolledWeightModule r} {T : ℂ} {x : U.obj}
    (hTn : ∀ n : ℤ, T ≠ n) (top : HasTopLine U (T + r - 1) ((r - 1) + (r - 1)) x) :
    ∃ (ι : highestWeightModule r T ⟶ U)
      (ψ : U ⟶ highestWeightModule r T), ι ≫ ψ = 𝟙 _ ∧
        ∃ P : Polynomial ℂ, ψ ≫ ι =
          (Polynomial.aeval (R := ℂ) (A := End U) (encircle (doublet r) U) P : U ⟶ U) := by
  classical
  set Λ := T + r - 1 with hΛ
  have hg : ∀ n : ℤ, (QuotientAddGroup.mk Λ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      QuotientAddGroup.mk (n : ℂ) := fun n hn => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hn)
    rw [zsmul_eq_mul] at hk
    exact hTn (n - 2 * k - r + 1) (by push_cast; rw [hΛ] at hk; linear_combination hk)
  have hA : weightDegree (r := r) (QuotientAddGroup.mk Λ) U := fun μ hμ => by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ
    obtain ⟨k, -, rfl⟩ := top.exists_weight hv hv0
    exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by
      rw [zsmul_eq_mul]; push_cast; ring⟩)
  obtain ⟨m, b, π, ι, hb, htot⟩ := exists_retracts hg hA
  have hk : ∀ i, ∃ k < r, b i = T - 2 * k := fun i => top.exists_parameter (hb i).2.2
  choose k hkr hbk using hk
  let χ : ℂ → ℂ := fun l => qPow r l + qPow r (-l)
  let P : Polynomial ℂ := ∏ j ∈ range (r - 1),
    (Polynomial.X - Polynomial.C (χ (T - 2 * (j + 1 : ℕ))))
  have hP : ∀ i, P.eval (χ (b i)) = if k i = 0 then P.eval (χ T) else 0 := by
    intro i
    split_ifs with h0
    · rw [hbk, h0, Nat.cast_zero, mul_zero, sub_zero]
    · rw [Polynomial.eval_prod]
      exact prod_eq_zero (i := k i - 1) (mem_range.2 (by have := hkr i; omega))
        (by rw [show k i - 1 + 1 = k i by omega, hbk]; simp)
  have hκ : P.eval (χ T) ≠ 0 := by
    rw [Polynomial.eval_prod, prod_ne_zero_iff]
    intro j hj
    simpa [sub_eq_zero, χ] using qPow_add_qPow_neg_ne (r := r) (j := j + 1) hTn (by omega) (by
      have := mem_range.1 hj; omega)
  set κ := P.eval (χ T)
  let G : U ⟶ U := Polynomial.aeval (R := ℂ) (A := End U) (encircle (doublet r) U) P
  have hG : G = ∑ i, P.eval (χ (b i)) • (π i ≫ ι i) := by
    conv_lhs => rw [← Category.id_comp G, ← htot, Preadditive.sum_comp]
    exact sum_congr rfl fun i _ => by
      rw [Category.assoc, comp_aeval_encircle, Linear.comp_smul]
  obtain ⟨i₀, hi₀⟩ : ∃ i, k i = 0 := by
    by_contra hne
    push Not at hne
    refine top.ne_zero ?_
    have e := LinearMap.congr_fun (congrArg linearMap htot) x
    rw [show linearMap (𝟙 U) x = x from rfl] at e
    rw [← e, show linearMap (∑ i, π i ≫ ι i) = ∑ i, linearMap (π i ≫ ι i) from
      map_sum (AddMonoidHom.mk' (fun f : U ⟶ U => linearMap f) fun _ _ => rfl) _ _,
      LinearMap.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    have hz : linearMap (π i) x = 0 := by
      by_contra hz
      obtain ⟨l, -, hl⟩ := (hasTopLine_highestWeightModule (r := r) (b i)).exists_weight
        (linearMap_mem_weightSpace (π i) top.mem) hz
      have : (((k i + l : ℕ) : ℕ) : ℂ) = 0 := by
        push_cast
        rw [hΛ, hbk] at hl
        linear_combination hl / 2
      exact hne i (Nat.add_eq_zero_iff.1 (Nat.cast_eq_zero.1 this)).1
    show linearMap (ι i) (linearMap (π i) x) = 0
    rw [hz, map_zero]
  have hbT : ∀ i, k i = 0 → b i = T := fun i hi => by
    rw [hbk, hi, Nat.cast_zero, mul_zero, sub_zero]
  let j₀ : highestWeightModule r T ⟶ U := eqToHom (congrArg _ (hbT i₀ hi₀).symm) ≫ ι i₀
  have hlam : ∀ i, ∃ c : ℂ, ∀ hi : k i = 0, 
      eqToHom (congrArg _ (hbT i hi).symm) ≫ ι i = c • j₀ := by
    intro i
    by_cases hi : k i = 0
    swap
    · exact ⟨0, fun h => absurd h hi⟩
    have hj : j₀ ≠ 0 := fun hz => by
      have h2 : j₀ ≫ π i₀ ≫ eqToHom (congrArg _ (hbT i₀ hi₀)) = 𝟙 _ := by
        simp only [j₀, Category.assoc, reassoc_of% (hb i₀).2.2, eqToHom_trans, eqToHom_refl]
      rw [hz, Limits.zero_comp] at h2
      have := hasScalarEnd_highestWeightModule (r := r) T
      exact one_ne_zero (α := ℂ) (HasScalarEnd_o.bijective_smul_id.1
        (show (fun z : ℂ => z • 𝟙 (highestWeightModule r T)) 1 =
          (fun z : ℂ => z • 𝟙 (highestWeightModule r T)) 0 from by simp [← h2]))
    obtain ⟨c, hc⟩ := top.exists_hom_eq_smul
      (eqToHom (congrArg _ (hbT i hi).symm) ≫ ι i) hj
    exact ⟨c, fun _ => hc⟩
  choose c hc using hlam
  let Ψ : U ⟶ highestWeightModule r T := ∑ i, if hi : k i = 0 then
    (κ * c i) • (π i ≫ eqToHom (congrArg _ (hbT i hi))) else 0
  have hGΨ : G = Ψ ≫ j₀ := by
    rw [hG, Preadditive.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    rw [hP]
    by_cases hi : k i = 0
    · rw [if_pos hi, dif_pos hi, Linear.smul_comp, Category.assoc, mul_smul]
      congr 1
      rw [← Linear.comp_smul, ← Linear.comp_smul, ← hc i hi, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · rw [if_neg hi, dif_neg hi, zero_smul, Limits.zero_comp]
  have hret : j₀ ≫ π i₀ ≫ eqToHom (congrArg _ (hbT i₀ hi₀)) = 𝟙 _ := by
    simp only [j₀, Category.assoc, reassoc_of% (hb i₀).2.2, eqToHom_trans, eqToHom_refl]
  have hjΨ : j₀ ≫ Ψ = κ • 𝟙 _ := by
    have e : (j₀ ≫ Ψ) ≫ j₀ = κ • j₀ := by
      rw [Category.assoc, ← hGΨ]
      exact comp_aeval_encircle j₀ P
    have := congrArg (· ≫ π i₀ ≫ eqToHom (congrArg _ (hbT i₀ hi₀))) e
    simpa [Category.assoc, hret] using this
  refine ⟨j₀, κ⁻¹ • Ψ, ?_, Polynomial.C κ⁻¹ * P, ?_⟩
  · rw [Linear.comp_smul, hjΨ, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  · rw [Linear.smul_comp, ← hGΨ, map_mul, Polynomial.aeval_C, ← Algebra.smul_def]

/-- **A polynomial in encircling projects a product of two typical modules onto its summand of top
weight.** -/
theorem exists_top_retract (a L : ℂ) (h : ∀ n : ℤ, a + L ≠ n) :
    ∃ (ι : highestWeightModule r (a + L + (r - 1)) ⟶
        highestWeightModule r a ⊗ highestWeightModule r L)
      (ψ : highestWeightModule r a ⊗ highestWeightModule r L ⟶
        highestWeightModule r (a + L + (r - 1))), ι ≫ ψ = 𝟙 _ ∧
        ∃ P : Polynomial ℂ, ψ ≫ ι =
          (Polynomial.aeval (R := ℂ) (A := End (highestWeightModule r a ⊗ highestWeightModule r L))
            (encircle (doublet r) (highestWeightModule r a ⊗ highestWeightModule r L)) P :
              highestWeightModule r a ⊗ highestWeightModule r L ⟶
                highestWeightModule r a ⊗ highestWeightModule r L) := by
  have top := (hasTopLine_highestWeightModule (r := r) a).tensor
    (hasTopLine_highestWeightModule (r := r) L)
  rw [show a + r - 1 + (L + r - 1) = a + L + ((r : ℂ) - 1) + r - 1 by ring] at top
  exact top.exists_top_retract fun n hn => h (n - r + 1) (by push_cast; linear_combination hn)

end Canon.UnrolledWeightModule

end
