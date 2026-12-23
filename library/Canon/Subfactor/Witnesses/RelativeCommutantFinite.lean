import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.TowerWords
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.Witnesses.TensorPowerModel
import Canon.Subfactor.Witnesses.AlgebraicData

/-!
# The relative commutants of a Jones tower are finite-dimensional

For a Jones tower `T`, `e`, `tr` of an inclusion `N ⊆ M` of factors of type II₁ of finite index,
every relative commutant `(T 0)' ∩ T k` is finite-dimensional. The level `T (k + 1)` is a
quotient, as a bimodule over `T 0`, of the tensor power `M ⊗_N ⋯ ⊗_N M` with `k + 1` factors,
which is a finite direct sum of simple bimodules with scalar endomorphisms
(`Subfactor.isRankedSemisimple_tensorPowerSucc`); so its bimodule endomorphisms form a
finite-dimensional space, into which `(T 0)' ∩ T (k + 1)` embeds by left multiplication.

## Main results

* `Subfactor.IsAlgebraicJonesTower.exists_tensorPower_map`: the map
  `x₀ ⊗ ⋯ ⊗ x_k ↦ x₀ (e 1) x₁ (e 2 * e 1) x₂ ⋯ (e k * ⋯ * e 1) x_k` of the tensor power onto
  `T (k + 1)`.
* `Subfactor.finite_of_intertwiner`: elements that commute with the left action and multiply
  the image of a semisimple bimodule into itself form a finite-dimensional space.
* `Subfactor.IsJonesTower.finite_relativeCommutant`: the relative commutants are
  finite-dimensional.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v

section Tower

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- In a Jones tower, `e (k + 1) * b` with `b` in `T (k + 1)` is a sum of products
`a * (e (k + 1) * ⋯ * e 1) * m` with `a` in `T (k + 1)` and `m` in `T 1`. -/
theorem IsAlgebraicJonesTower.e_mul_mem_span_down (h : IsAlgebraicJonesTower T e tr) (k : ℕ)
    {b : B} (hb : b ∈ T (k + 1)) :
    e (k + 1) * b ∈ Submodule.span ℂ
      {z : B | ∃ a ∈ T (k + 1), ∃ m ∈ T 1, z = a * Tower.down e 1 (k + 1) * m} := by
  induction k generalizing b with
  | zero =>
    refine Submodule.subset_span ⟨1, one_mem _, b, hb, ?_⟩
    rw [Tower.down_succ, Tower.down_zero, one_mul, one_mul]
  | succ k ih =>
    have hb' : b ∈ Submodule.span ℂ
        {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y} := by
      rw [h.span_eq k]
      exact hb
    clear hb
    induction hb' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      have h1 : e (k + 1 + 1) * (x * e (k + 1) * y) = x * (e (k + 1 + 1) * (e (k + 1) * y)) := by
        rw [mul_assoc x, ← mul_assoc, h.e_commute (k + 1) hx, mul_assoc]
      rw [h1]
      have h2 := ih hy
      generalize e (k + 1) * y = w at h2
      induction h2 using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, ha, m, hm, rfl⟩ := hz
        refine Submodule.subset_span ⟨x * a, h.mono (k + 1) (mul_mem hx ha), m, hm, ?_⟩
        rw [Tower.down_succ_right e 1 (k + 1), show 1 + (k + 1) = k + 1 + 1 by omega,
          mul_assoc a, ← mul_assoc (e (k + 1 + 1)), h.e_commute (k + 1) ha]
        simp only [mul_assoc]
      | zero => rw [mul_zero, mul_zero]; exact Submodule.zero_mem _
      | add z₁ z₂ _ _ h₁ h₂ => rw [mul_add, mul_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c z _ hz => rw [mul_smul_comm, mul_smul_comm]; exact Submodule.smul_mem _ c hz
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add z₁ z₂ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz

variable {A : Type u} [Ring A] [Algebra ℂ A] {N' : Subalgebra ℂ A}

/-- For a Jones tower whose first level `T 1` is the image of an algebra `A` under `j`, with a
subalgebra `N'` going into `T 0`, there is a linear map `θ` from the tensor power
`A ⊗_{N'} ⋯ ⊗_{N'} A` with `k + 1` factors onto the level `T (k + 1)`, intertwining the left and
right multiplications. -/
theorem IsAlgebraicJonesTower.exists_tensorPower_map (h : IsAlgebraicJonesTower T e tr)
    (j : A →ₐ[ℂ] B) (hj0 : ∀ n ∈ N', j n ∈ T 0) (hj1 : ∀ a, j a ∈ T 1)
    (hjs : ∀ y ∈ T 1, ∃ a, j a = y) (k : ℕ) :
    ∃ θ : TensorPowerSucc N' k →ₗ[ℂ] B,
      (∀ (a b : A) (w : TensorPowerSucc N' k), θ ((a ⊗ₜ[ℂ] op b) • w) = j a * θ w * j b) ∧
      (∀ w, θ w ∈ T (k + 1)) ∧ ∀ y ∈ T (k + 1), ∃ w, θ w = y := by
  induction k with
  | zero =>
    refine ⟨j.toLinearMap ∘ₗ (TensorPowerSucc.zeroEquiv N').toLinearMap, fun a b w => ?_,
      fun w => hj1 _, fun y hy => ?_⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply,
        TensorPowerSucc.zeroEquiv_tmul_smul, map_mul]
    · obtain ⟨a, rfl⟩ := hjs y hy
      exact ⟨(TensorPowerSucc.zeroEquiv N').symm a, by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
          AlgHom.toLinearMap_apply]⟩
  | succ k ih =>
    obtain ⟨θ, hθ, hmem, hsurj⟩ := ih
    have hd : Tower.down e 1 (k + 1) ∈ T (k + 1 + 1) := by
      have h1 := Tower.down_mem h (le_refl 1) (k + 1)
      rwa [show 1 + (k + 1) = k + 1 + 1 by omega] at h1
    let f : TensorPowerSucc N' k →ₗ[ℂ] A →ₗ[ℂ] B :=
      LinearMap.mk₂ ℂ (fun y x => θ y * Tower.down e 1 (k + 1) * j x)
        (fun y y' x => by rw [map_add, add_mul, add_mul])
        (fun c y x => by rw [map_smul, smul_mul_assoc, smul_mul_assoc])
        (fun y x x' => by rw [map_add, mul_add])
        (fun c y x => by rw [map_smul, mul_smul_comm])
    have hf : ∀ (n : N') (y : TensorPowerSucc N' k) (x : A),
        f (((1 : A) ⊗ₜ[ℂ] op (n : A)) • y) x = f y (n * x) := by
      intro n y x
      show θ (((1 : A) ⊗ₜ[ℂ] op (n : A)) • y) * Tower.down e 1 (k + 1) * j x =
        θ y * Tower.down e 1 (k + 1) * j (n * x)
      rw [hθ, map_one, one_mul, map_mul, mul_assoc (θ y),
        ← Tower.down_mul_comm_of_mem h (le_refl 1) (k + 1) (hj0 n n.2)]
      simp only [mul_assoc]
    have hsnoc : ∀ y x, TensorPowerSucc.snocLift N' k f hf (TensorPowerSucc.snoc N' k y x) =
        θ y * Tower.down e 1 (k + 1) * j x := fun y x =>
      TensorPowerSucc.snocLift_snoc N' k f hf y x
    refine ⟨TensorPowerSucc.snocLift N' k f hf, fun a b t => ?_, fun t => ?_, fun y hy => ?_⟩
    · induction t using TensorPowerSucc.snoc_induction with
      | snoc y x =>
        rw [TensorPowerSucc.tmul_smul_snoc, hsnoc, hsnoc, hθ, map_one, mul_one, map_mul]
        simp only [mul_assoc]
      | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, mul_add, add_mul]
    · induction t using TensorPowerSucc.snoc_induction with
      | snoc y x =>
        rw [hsnoc]
        exact mul_mem (mul_mem (h.mono (k + 1) (hmem y)) hd)
          (h.mono_le (by omega) (hj1 x))
      | add s t hs ht =>
        rw [map_add]
        exact add_mem hs ht
    · have hy' : y ∈ Submodule.span ℂ
          {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y} := by
        rw [h.span_eq k]
        exact hy
      have key : ∀ x ∈ T (k + 1), ∀ z ∈ Submodule.span ℂ
          {z : B | ∃ a ∈ T (k + 1), ∃ m ∈ T 1, z = a * Tower.down e 1 (k + 1) * m},
          x * z ∈ LinearMap.range (TensorPowerSucc.snocLift N' k f hf) := by
        intro x hx z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨a, ha, m, hm, rfl⟩ := hz
          obtain ⟨w, hw⟩ := hsurj (x * a) (mul_mem hx ha)
          obtain ⟨m', rfl⟩ := hjs m hm
          exact ⟨TensorPowerSucc.snoc N' k w m', by rw [hsnoc, hw]; simp only [mul_assoc]⟩
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add z₁ z₂ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
        | smul c z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz
      have hrange : y ∈ LinearMap.range (TensorPowerSucc.snocLift N' k f hf) := by
        clear hy
        induction hy' using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨x, hx, y', hy', rfl⟩ := hz
          rw [mul_assoc]
          exact key x hx _ (h.e_mul_mem_span_down k hy')
        | zero => exact Submodule.zero_mem _
        | add z₁ z₂ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
        | smul c z _ hz => exact Submodule.smul_mem _ c hz
      exact hrange


end Tower

section Embedding

variable {P Q : Type*} [Ring P] [Algebra ℂ P] [Ring Q] [Algebra ℂ Q]
  {X : Type*} [AddCommGroup X] [Module (P ⊗[ℂ] Qᵐᵒᵖ) X] [Module ℂ X]
  [IsScalarTower ℂ (P ⊗[ℂ] Qᵐᵒᵖ) X] {B : Type*} [Ring B] [Algebra ℂ B]

/-- Let `X` be a semisimple `P`-`Q` bimodule whose endomorphisms form a finite-dimensional
space, and let `θ` be a linear map of `X` to an algebra `B` that intertwines the actions with
multiplications by `jl p` on the left and by `jr q` on the right, and takes the value `1`. Then a
space `Z` of elements of `B` that commute with every `jl p` and whose left multiplications keep
the range of `θ` is finite-dimensional: `z` acts on a complement of the kernel of `θ` as an
endomorphism of bimodules. -/
theorem finite_of_intertwiner [IsSemisimpleModule (P ⊗[ℂ] Qᵐᵒᵖ) X]
    [Module.Finite ℂ (X →ₗ[P ⊗[ℂ] Qᵐᵒᵖ] X)] (θ : X →ₗ[ℂ] B) (jl : P → B) (jr : Q → B)
    (hθ : ∀ (p : P) (q : Q) (w : X), θ ((p ⊗ₜ[ℂ] op q) • w) = jl p * θ w * jr q)
    (h1 : ∃ w, θ w = 1) {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (inc : Z →ₗ[ℂ] B)
    (hinc : Function.Injective inc) (hZ : ∀ (z : Z) (w : X), ∃ w', θ w' = inc z * θ w)
    (hcomm : ∀ (z : Z) (p : P), jl p * inc z = inc z * jl p) : Module.Finite ℂ Z := by
  let K : Submodule (P ⊗[ℂ] Qᵐᵒᵖ) X :=
    { carrier := {w | θ w = 0}
      add_mem' := fun {a b} ha hb => by
        show θ (a + b) = 0
        rw [map_add, show θ a = 0 from ha, show θ b = 0 from hb, add_zero]
      zero_mem' := map_zero θ
      smul_mem' := fun r w hw => by
        show θ (r • w) = 0
        induction r using TensorProduct.induction_on with
        | zero => rw [zero_smul (P ⊗[ℂ] Qᵐᵒᵖ) w, map_zero]
        | tmul p q =>
          rw [← op_unop q, hθ, show θ w = 0 from hw, mul_zero, zero_mul]
        | add r s hr hs => rw [add_smul, map_add, hr, hs, add_zero] }
  have hK : ∀ w, w ∈ K ↔ θ w = 0 := fun w => Iff.rfl
  obtain ⟨C, hC⟩ := exists_isCompl K
  have key : ∀ w w' : X, θ w = θ w' → C.projection K hC.symm w = C.projection K hC.symm w' := by
    intro w w' h
    rw [← sub_eq_zero, ← map_sub, Submodule.projection_apply_eq_zero_iff, hK, map_sub, h,
      sub_self]
  choose g hg using hZ
  have hadd : ∀ (z : Z) (w w' : X), C.projection K hC.symm (g z (w + w')) =
      C.projection K hC.symm (g z w) + C.projection K hC.symm (g z w') := by
    intro z w w'
    rw [← map_add]
    exact key _ _ (by rw [hg, map_add, map_add, hg, hg, mul_add])
  have hsmul : ∀ (z : Z) (r : P ⊗[ℂ] Qᵐᵒᵖ) (w : X), C.projection K hC.symm (g z (r • w)) =
      r • C.projection K hC.symm (g z w) := by
    intro z r w
    induction r using TensorProduct.induction_on with
    | zero =>
      rw [zero_smul (P ⊗[ℂ] Qᵐᵒᵖ) w]
      refine Eq.trans (key _ 0 ?_) ?_
      · rw [hg, map_zero, mul_zero]
      · rw [map_zero]
        exact (zero_smul (P ⊗[ℂ] Qᵐᵒᵖ) (C.projection K hC.symm (g z w))).symm
    | tmul p q =>
      rw [← map_smul]
      refine key _ _ ?_
      rw [hg, ← op_unop q, hθ, hθ, hg, ← mul_assoc (jl p), hcomm]
      simp only [mul_assoc]
    | add r s hr hs => rw [add_smul, hadd, hr, hs, add_smul]
  let Φ : Z →ₗ[ℂ] (X →ₗ[P ⊗[ℂ] Qᵐᵒᵖ] X) :=
    { toFun := fun z =>
        { toFun := fun w => C.projection K hC.symm (g z w)
          map_add' := hadd z
          map_smul' := hsmul z }
      map_add' := fun z z' => LinearMap.ext fun w => by
        show C.projection K hC.symm (g (z + z') w) =
          C.projection K hC.symm (g z w) + C.projection K hC.symm (g z' w)
        rw [← map_add]
        exact key _ _ (by rw [hg, map_add inc, map_add θ, hg, hg, add_mul])
      map_smul' := fun c z => LinearMap.ext fun w => by
        show C.projection K hC.symm (g (c • z) w) = c • C.projection K hC.symm (g z w)
        rw [← LinearMap.map_smul_of_tower]
        exact key _ _ (by rw [hg, map_smul inc, map_smul θ, hg, smul_mul_assoc]) }
  refine Module.Finite.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun z hz => ?_)
  obtain ⟨w₁, hw₁⟩ := h1
  have h2 : C.projection K hC.symm (g z w₁) = 0 := congrArg (fun φ => φ w₁) hz
  rw [Submodule.projection_apply_eq_zero_iff, hK, hg, hw₁, mul_one] at h2
  exact hinc (h2.trans (map_zero inc).symm)

end Embedding

section Finite

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {A : Type u} [Ring A] [Algebra ℂ A] {N' : Subalgebra ℂ A}

/-- For a Jones tower whose first level `T 1` is the image of an algebra `A` under `j`, with a
subalgebra `N'` going into `T 0`: if the tensor power `A ⊗_{N'} ⋯ ⊗_{N'} A` with `k + 1` factors
is a semisimple bimodule over `N'` whose simple sub-bimodules have scalar endomorphisms, then the
relative commutant `(T 0)' ∩ T (k + 1)` is finite-dimensional. -/
theorem IsAlgebraicJonesTower.finite_relativeCommutant_of_isRankedSemisimple
    (h : IsAlgebraicJonesTower T e tr) (j : A →ₐ[ℂ] B) (hj0 : ∀ n ∈ N', j n ∈ T 0)
    (hj1 : ∀ a, j a ∈ T 1) (hjs : ∀ y ∈ T 1, ∃ a, j a = y) {τ : ↥N' →+ ℂ} (k : ℕ)
    (hX : IsRankedSemisimple N' le_rfl τ (TensorPowerSucc N' k)) :
    Module.Finite ℂ (relativeCommutant (T 0) (T (k + 1))) := by
  obtain ⟨hss, hfin, hsimple⟩ := hX
  obtain ⟨m, S, eS, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp
    (↥N' ⊗[ℂ] (↥N')ᵐᵒᵖ) (TensorPowerSucc N' k)
  have hEnd : Module.Finite ℂ
      (TensorPowerSucc N' k →ₗ[↥N' ⊗[ℂ] (↥N')ᵐᵒᵖ] TensorPowerSucc N' k) :=
    Canon.finite_end_of_simple_decomposition (K := ℂ) (R := ↥N' ⊗[ℂ] (↥N')ᵐᵒᵖ)
      (W := TensorPowerSucc N' k) (S := fun i => ↥(S i)) eS hS fun i => (hsimple (S i) (hS i)).1
  obtain ⟨θ, hθ, hmem, hsurj⟩ := h.exists_tensorPower_map (N' := N') j hj0 hj1 hjs k
  exact finite_of_intertwiner θ (fun p : ↥N' => j p) (fun q : ↥N' => j q) (fun p q w => hθ p q w)
    (hsurj 1 (one_mem _)) (relativeCommutant (T 0) (T (k + 1))).subtype.toAlgHom.toLinearMap
    Subtype.val_injective
    (fun z w => hsurj _ (mul_mem (Tower.mem_relativeCommutant_iff.mp z.2).1 (hmem w)))
    (fun z p => (Tower.mem_relativeCommutant_iff.mp z.2).2 _ (hj0 p p.2))

end Finite

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- **The higher relative commutants of a subfactor of finite index are finite-dimensional.** -/
theorem IsJonesTower.finite_relativeCommutant (hJ : IsJonesTower N M T e tr) (k : ℕ) :
    Module.Finite ℂ (relativeCommutant (T 0) (T k)) := by
  have h := hJ.isAlgebraic
  have key : ∀ k, Module.Finite ℂ (relativeCommutant (T 0) (T (k + 1))) := by
    intro k
    obtain ⟨ι, hι0, -⟩ := hJ.exists_equiv
    obtain ⟨τ, E₀, n, b₀, r, hτ, hPP, -, hr, -, hbr₀, E, b, bs, tr', hE, hbc, hbsc, htrτ, hEN, -,
      hEr, hb, -, -, -, -⟩ := exists_algebraic_data N M hJ.isIIOneFactor_fst hJ.isIIOneFactor_snd
        hJ.le hJ.index_ne_top
    let j : ↥M.toSubalgebra →ₐ[ℂ] B :=
      show ↥M.toStarSubalgebra →ₐ[ℂ] B from (T 1).subtype.toAlgHom.comp ι.toStarAlgHom.toAlgHom
    have hj : ∀ a : ↥M.toSubalgebra, j a = ((ι ⟨a.1, a.2⟩ : ↥(T 1)) : B) := fun _ => rfl
    have hj0 : ∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, j a ∈ T 0 :=
      fun a ha => (hι0 ⟨a.1, a.2⟩).2 ha
    have hj1 : ∀ a, j a ∈ T 1 := fun a => (ι ⟨a.1, a.2⟩).2
    have hjs : ∀ y ∈ T 1, ∃ a, j a = y := fun y hy =>
      ⟨⟨(ι.symm ⟨y, hy⟩).1, (ι.symm ⟨y, hy⟩).2⟩, by
        rw [hj]
        exact congrArg Subtype.val (ι.apply_symm_apply ⟨y, hy⟩)⟩
    exact h.finite_relativeCommutant_of_isRankedSemisimple j hj0 hj1 hjs k
      (isRankedSemisimple_tensorPowerSucc (ψ := M.toSubalgebra.val)
        (N' := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) hJ.isIIOneFactor_fst.1 hτ
        hPP.isConditionalExpectation.2.1 hPP.isConditionalExpectation.2.2 hPP.isQuasiBasis hbr₀
        hr.ne' Subtype.val_injective (fun _ => Iff.rfl)
        (fun x hx => ⟨⟨x, hJ.le hx⟩, rfl⟩) hEr hEN b bs hb hE hbc hbsc tr' htrτ k)
  cases k with
  | zero =>
    have := key 0
    have hle : relativeCommutant (T 0) (T 0) ≤ relativeCommutant (T 0) (T (0 + 1)) :=
      inf_le_inf_left _ (h.mono 0)
    exact Module.Finite.of_injective (StarSubalgebra.inclusion hle).toAlgHom.toLinearMap
      (StarSubalgebra.inclusion_injective hle)
  | succ k => exact key k

end Subfactor
