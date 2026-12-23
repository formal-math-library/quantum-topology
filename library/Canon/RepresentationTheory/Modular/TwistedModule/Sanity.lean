import Canon.RepresentationTheory.Modular.TwistedModule
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.DualNumber

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe w

section Grading

variable {k U X S : Type*} [CommRing k] [Ring U] [Algebra k U]

/-- The generators of `U₂` are homogeneous of the prescribed degrees: `E_a` in `α a`, `F_a` in
`-α a`, `K_a` and `K_a⁻¹` in `0`.
Catalogue: rt-def-x-grading-u2. -/
theorem QuantumGroup.u2Grading_generators [AddCommGroup X] (α : S → X) (E F : S → U) (K : S → Uˣ)
    (a : S) :
    E a ∈ QuantumGroup.u2Grading (k := k) α E F K (α a) ∧
      F a ∈ QuantumGroup.u2Grading (k := k) α E F K (-α a) ∧
      (K a : U) ∈ QuantumGroup.u2Grading (k := k) α E F K 0 ∧
      (↑(K a)⁻¹ : U) ∈ QuantumGroup.u2Grading (k := k) α E F K 0 :=
  ⟨Submodule.subset_span ⟨[Sum.inl a], by simp, by simp⟩,
    Submodule.subset_span ⟨[Sum.inr (Sum.inl a)], by simp, by simp⟩,
    Submodule.subset_span ⟨[Sum.inr (Sum.inr (Sum.inl a))], by simp, by simp⟩,
    Submodule.subset_span ⟨[Sum.inr (Sum.inr (Sum.inr a))], by simp, by simp⟩⟩

/-- With no simple roots, `U₂ = k·1` sits in degree `0`: every other degree is `0`.
Catalogue: rt-def-x-grading-u2. -/
theorem QuantumGroup.u2Grading_eq_bot_of_isEmpty [AddCommGroup X] [IsEmpty S] (α : S → X)
    (E F : S → U) (K : S → Uˣ) {ν : X} (hν : ν ≠ 0) :
    QuantumGroup.u2Grading (k := k) α E F K ν = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨_ | ⟨a, _⟩, hl, rfl⟩
  · exact absurd (by simpa only [List.map_nil, List.sum_nil] using hl.symm) hν
  · exact isEmptyElim a

/-- The grading defined by generators is multiplicative: `U_μ U_ν ⊆ U_{μ+ν}`.
Catalogue: rt-def-x-grading-u2. -/
theorem Algebra.gradingOfGenerators_mul_le [AddCommGroup X] {ι : Type*} (g : ι → U) (d : ι → X)
    (μ ν : X) :
    Algebra.gradingOfGenerators (k := k) g d μ * Algebra.gradingOfGenerators g d ν ≤
      Algebra.gradingOfGenerators g d (μ + ν) := by
  simp only [Algebra.gradingOfGenerators]
  rw [Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨l₁, h₁, rfl⟩, _, ⟨l₂, h₂, rfl⟩, rfl⟩
  exact ⟨l₁ ++ l₂, by simp_all, by simp⟩

/-- `x ⊗ y` with `x ∈ U_μ`, `y ∈ U_ν` has weight `(μ, ν)`, in this order.
Catalogue: rt-def-weight-element-u-u. -/
theorem TensorProduct.tmul_mem_weightSpace {𝒜 : X → Submodule k U} {μ ν : X} {x y : U}
    (hx : x ∈ 𝒜 μ) (hy : y ∈ 𝒜 ν) : x ⊗ₜ[k] y ∈ TensorProduct.weightSpace 𝒜 μ ν :=
  LinearMap.mem_range.2 ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, TensorProduct.map_tmul _ _ _ _⟩

/-- If `U_μ = 0` then no nonzero element has weight `(μ, ν)`.
Catalogue: rt-def-weight-element-u-u. -/
theorem TensorProduct.weightSpace_eq_bot {𝒜 : X → Submodule k U} {μ : X} (h : 𝒜 μ = ⊥) (ν : X) :
    TensorProduct.weightSpace 𝒜 μ ν = ⊥ := by
  rw [TensorProduct.weightSpace, TensorProduct.range_mapIncl, h, Submodule.map₂_bot_left]

end Grading

namespace WeightModuleCat

/-- Test (`A = k`, Case 1 with `π` the augmentation gives `G₁T`-modules): an object of `C_k` is
an `X`-graded module on which `U⁰` acts on `M_μ` through the character `π ∘ μ̃`, i.e. a
weight-graded module in the sense of `Module.IsWeightGrading`.
Catalogue: rt-def-module-category-c. -/
theorem isWeightGrading {k : Type w} {B X : Type*} [CommRing k] [Ring B] [Algebra k B]
    [AddCommGroup X] {𝒜 : X → Submodule k B} (u0 : Subalgebra k B)
    (τ : X → u0 →ₐ[k] u0) (π : u0 →ₐ[k] k) (M : WeightModuleCat.{w} 𝒜 u0.val τ π) :
    Module.IsWeightGrading u0 (fun μ => π.comp (τ μ)) M.grading :=
  fun ν x hx h => M.weight_smul ν x hx h

variable {k B U₀ X : Type*} {A : Type w} [CommRing k] [Ring B] [Algebra k B] [Ring U₀]
  [Algebra k U₀] [CommRing A] [Algebra k A] [AddCommGroup X]
  {𝒜 : X → Submodule k B} {j : U₀ →ₐ[k] B} {τ : X → U₀ →ₐ[k] U₀} {π : U₀ →ₐ[k] A}

/-- (C) and (D) together: for `u ∈ U_ν` and `m ∈ M_μ`, `U⁰` acts on `u m` through `π ∘ (μ+ν)~`.
Catalogue: rt-def-module-category-c. -/
theorem weight_smul_smul (M : WeightModuleCat.{w} 𝒜 j τ π) {μ ν : X} {u : B} (hu : u ∈ 𝒜 ν)
    {m : M.carrier} (hm : m ∈ M.grading μ) (s : U₀) : j s • u • m = π (τ (μ + ν) s) • u • m :=
  M.weight_smul _ _ (M.smul_mem μ ν u hu m hm) s

/-- Over the zero ring every formal character is `0`.
Catalogue: rt-def-formal-character. -/
theorem formalCharacter_eq_zero_of_subsingleton [Subsingleton A]
    (M : WeightModuleCat.{w} 𝒜 j τ π) : M.formalCharacter = 0 := by
  have : Subsingleton M.carrier := Module.subsingleton A M.carrier
  have h : ∀ μ, M.grading μ = ⊥ := fun μ => (Submodule.eq_bot_iff _).2 fun x _ =>
    Subsingleton.elim x 0
  simp only [formalCharacter, h, ne_eq, not_true_eq_false, Module.finrank_subsingleton,
    Nat.cast_one, finsum_false, finsum_zero]

/-- The rank is the coefficient: for `A ≠ 0`, if `M` is concentrated in weight `μ` and
`M_μ ≅ Aⁿ` is free of rank `n`, then `ch M = n e(μ)`.
Catalogue: rt-def-formal-character. -/
theorem formalCharacter_eq_single [Nontrivial A] (M : WeightModuleCat.{w} 𝒜 j τ π) {μ : X}
    (hν : ∀ ν ≠ μ, M.grading ν = ⊥) {n : ℕ} (e : M.grading μ ≃ₗ[A] (Fin n → A)) :
    M.formalCharacter = AddMonoidAlgebra.single μ (n : ℤ) := by
  classical
  have hn : Module.finrank A (M.grading μ) = n := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  rw [formalCharacter, finsum_eq_single _ μ fun ν h =>
    @finsum_of_isEmpty _ _ _ ⟨fun hne => hne (hν ν h)⟩ _, finsum_eq_if]
  by_cases h : M.grading μ = ⊥
  · rw [if_neg (not_not_intro h)]
    rw [h, finrank_bot] at hn
    rw [← hn, Nat.cast_zero, AddMonoidAlgebra.single_zero]
  · rw [if_pos h, hn]

/-- Degenerate case: over the zero ring every object of `C_A` is a zero object (`𝟙 M = 0` in the
preadditive category `C_A`).
Catalogue: rt-def-module-category-c. -/
theorem isZero_of_subsingleton [Subsingleton A] (M : WeightModuleCat.{w} 𝒜 j τ π) : IsZero M := by
  have : Subsingleton M.carrier := Module.subsingleton A M.carrier
  exact (IsZero.iff_id_eq_zero M).2 (Hom.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))

section OneDim

variable [DecidableEq X] (p : B →ₐ[k] U₀) (hp : ∀ ν ≠ 0, ∀ u ∈ 𝒜 ν, p u = 0)
  (hpj : ∀ s, p (j s) = s)

/-- `ch(A^μ) = e(μ)` for `A ≠ 0`.
Catalogue: rt-def-one-dimensional-weight-module. -/
theorem formalCharacter_oneDim [Nontrivial A] (μ : X) :
    (oneDim (τ := τ) (π := π) p hp hpj μ).formalCharacter = AddMonoidAlgebra.single μ 1 := by
  have hμ : (oneDim (τ := τ) (π := π) p hp hpj μ).grading μ = ⊤ := if_pos rfl
  have hν : ∀ ν ≠ μ, (oneDim (τ := τ) (π := π) p hp hpj μ).grading ν = ⊥ :=
    fun ν h => if_neg h
  rw [formalCharacter, finsum_eq_single _ μ, hμ]
  · show ∑ᶠ (_ : (⊤ : Submodule A A) ≠ ⊥),
      AddMonoidAlgebra.single μ (Module.finrank A (⊤ : Submodule A A) : ℤ) = _
    simp only [ne_eq, top_ne_bot, not_false_eq_true, finrank_top, Module.finrank_self,
      Nat.cast_one, finsum_true]
  · exact fun ν h => @finsum_of_isEmpty _ _ _ ⟨fun hne => hne (hν ν h)⟩ _

/-- `Hom_{C_A}(A^μ, A^ν) = 0` for `μ ≠ ν`.
Catalogue: rt-def-one-dimensional-weight-module. -/
theorem oneDim_hom_eq_zero {μ ν : X} (h : μ ≠ ν)
    (f : oneDim (τ := τ) (π := π) p hp hpj μ ⟶ oneDim p hp hpj ν) : f.hom = 0 := by
  have hμ : (oneDim (τ := τ) (π := π) p hp hpj μ).grading μ = ⊤ := if_pos rfl
  have hν : (oneDim (τ := τ) (π := π) p hp hpj ν).grading μ = ⊥ := if_neg h
  have h1 : f.hom (1 : A) = 0 := by
    have := f.map_grading μ (1 : A) (hμ ▸ Submodule.mem_top)
    rw [hν] at this
    exact (Submodule.mem_bot A).1 this
  refine LinearMap.ext fun (a : A) => ?_
  calc f.hom a = f.hom (a • (1 : A)) := congrArg f.hom (mul_one a).symm
    _ = a • f.hom (1 : A) := f.map_smul_A a (1 : A)
    _ = 0 := by rw [h1, smul_zero]

/-- `Hom_{C_A}(A^μ, A^μ) ≅ A` as `A`-modules (free of rank `1`, the shape of Lemma 4.14), via
`f ↦ f(1)` and `a ↦ a • 𝟙`, for the `A`-linear structure of `C_A`.
Catalogue: rt-def-module-category-c. -/
theorem nonempty_oneDim_end_linearEquiv (μ : X) :
    Nonempty ((oneDim (τ := τ) (π := π) p hp hpj μ ⟶ oneDim p hp hpj μ) ≃ₗ[A] A) :=
  ⟨{ toFun := fun f => f.hom (1 : A)
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := fun a => a • 𝟙 (oneDim (τ := τ) (π := π) p hp hpj μ)
     left_inv := fun f => by
       refine Hom.ext (LinearMap.ext fun (a : A) => ?_)
       have h : f.hom (a • (1 : A)) = a • f.hom (1 : A) := f.map_smul_A a (1 : A)
       exact (mul_comm (G := A) (f.hom (1 : A)) a).trans (h.symm.trans (congrArg f.hom (mul_one a)))
     right_inv := fun a => mul_one a }⟩

/-- `A[w]` composed with `T_w` is `A`: `π' (T_w s) = π s` for `π' = π ∘ T_w⁻¹`.
Catalogue: rt-con-twisted-u-algebra-structure-w. -/
theorem twistStructure_apply_self (π : U₀ →ₐ[k] A) (θ : U₀ ≃ₐ[k] U₀) (s : U₀) :
    twistStructure π θ (θ s) = π s := by
  simp only [twistStructure, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    AlgEquiv.symm_apply_apply]

/-- `A[w][w'] = A[w'w]`: twisting by `θ` then by `θ'` is twisting by `θ' ∘ θ`.
Catalogue: rt-con-twisted-u-algebra-structure-w. -/
theorem twistStructure_twistStructure (π : U₀ →ₐ[k] A) (θ θ' : U₀ ≃ₐ[k] U₀) :
    twistStructure (twistStructure π θ) θ' = twistStructure π (θ.trans θ') := by
  ext s
  simp only [twistStructure, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    AlgEquiv.symm_trans_apply]

/-- `A[σ]` of §5.15, `twistStructure π σ⁻¹`, has structure map `π ∘ σ`.
Catalogue: rt-con-twisted-algebra-functor-m-m. -/
theorem twistStructure_symm (π : U₀ →ₐ[k] A) (σ : U₀ ≃ₐ[k] U₀) :
    twistStructure π σ.symm = π.comp σ.toAlgHom := by
  ext s
  simp only [twistStructure, AlgEquiv.symm_symm, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
    Function.comp_apply]

/-- `A^μ[w]_{wμ} = A`: the twist moves the weight `μ` to `wμ`.
Catalogue: rt-con-twisted-module-m-w. -/
theorem twist_oneDim_grading (D : TwistDatum 𝒜 j τ) (π' : U₀ →ₐ[k] A)
    (hπ : ∀ s, π' (D.θ s) = π s) (μ : X) :
    (twist D (oneDim p hp hpj μ) π' hπ).grading (D.φ μ) = ⊤ := by
  show (if D.φ.symm (D.φ μ) = μ then ⊤ else ⊥ : Submodule A A) = ⊤
  rw [AddEquiv.symm_apply_apply, if_pos rfl]

/-- `ch(A^μ[w]) = e(wμ) = w(ch A^μ)` (4.4(1) for `A^μ`), for `A ≠ 0`.
Catalogue: rt-con-twisted-module-m-w. -/
theorem formalCharacter_twist_oneDim [Nontrivial A] (D : TwistDatum 𝒜 j τ) (π' : U₀ →ₐ[k] A)
    (hπ : ∀ s, π' (D.θ s) = π s) (μ : X) :
    (twist D (oneDim p hp hpj μ) π' hπ).formalCharacter = AddMonoidAlgebra.single (D.φ μ) 1 := by
  have hμ : (twist D (oneDim p hp hpj μ) π' hπ).grading (D.φ μ) = ⊤ :=
    twist_oneDim_grading p hp hpj D π' hπ μ
  have hν : ∀ ν ≠ D.φ μ, (twist D (oneDim p hp hpj μ) π' hπ).grading ν = ⊥ := fun ν hν =>
    if_neg fun h => hν (by rw [← h, AddEquiv.apply_symm_apply])
  rw [formalCharacter, finsum_eq_single _ (D.φ μ), hμ]
  · show ∑ᶠ (_ : (⊤ : Submodule A A) ≠ ⊥),
      AddMonoidAlgebra.single (D.φ μ) (Module.finrank A (⊤ : Submodule A A) : ℤ) = _
    simp only [ne_eq, top_ne_bot, not_false_eq_true, finrank_top, Module.finrank_self,
      Nat.cast_one, finsum_true]
  · exact fun ν h => @finsum_of_isEmpty _ _ _ ⟨fun hne => hne (hν ν h)⟩ _

end OneDim

/-- For `w = 1` on weights (the `σ` of §5.15), `M[σ]` keeps the grading of `M`.
Catalogue: rt-con-twisted-algebra-functor-m-m. -/
theorem twistFunctor_obj_grading (D : TwistDatum 𝒜 j τ) (hD : D.φ = AddEquiv.refl X)
    (π' : U₀ →ₐ[k] A) (hπ : ∀ s, π' (D.θ s) = π s) (M : WeightModuleCat.{w} 𝒜 j τ π) :
    ((twistFunctor D π' hπ).obj M).grading = M.grading := by
  funext μ
  show M.grading (D.φ.symm μ) = M.grading μ
  rw [hD]
  rfl

/-- `M ↦ M[σ]` is faithful.
Catalogue: rt-con-twisted-algebra-functor-m-m. -/
theorem twistFunctor_faithful (D : TwistDatum 𝒜 j τ) (π' : U₀ →ₐ[k] A)
    (hπ : ∀ s, π' (D.θ s) = π s) : (twistFunctor (π := π) D π' hπ).Faithful :=
  ⟨fun {_ _} {_ _} h => Hom.ext (LinearMap.ext fun m =>
    LinearMap.congr_fun (congrArg (fun φ => Hom.hom φ) h) m)⟩

end WeightModuleCat

namespace WeightModuleCat.CaseOne

/-- `Dist(T₁) ≅ Map(X/3X, 𝔽₃)` for the maximal torus `T ≅ G_m` of `SL₂` over `𝔽₃`. -/
abbrev Dist : Type := ZMod 3 → ZMod 3

/-- The generator `H ∈ Dist(T₁)`: the function `i ↦ i`. -/
def H : Dist := fun i => i

/-- `μ̃ : U⁰ → U⁰` of AJS 2.1(D): translation by `μ`, so that `μ̃(H) = H + μ`. -/
def tilde (μ : ℤ) : Dist →ₐ[ZMod 3] Dist where
  toFun f i := f (i + μ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem tilde_H (μ : ℤ) : tilde μ H = H + algebraMap (ZMod 3) Dist (μ : ZMod 3) := rfl

/-- The augmentation `π : U⁰ → k`, `H ↦ 0` (evaluation at `0`). -/
def aug : Dist →ₐ[ZMod 3] ZMod 3 := Pi.evalAlgHom (ZMod 3) (fun _ => ZMod 3) 0

theorem aug_H : aug H = 0 := rfl

/-- The `X`-grading of `U = U⁰`: all of `U⁰` in degree `0`. -/
def grading (ν : ℤ) : Submodule (ZMod 3) Dist := if ν = 0 then ⊤ else ⊥

/-- The one-dimensional module `k^1` (`A^μ` of AJS §2.11, `A = k = 𝔽₃`, `μ = 1`): `H` acts by
`1`, the weight `1` of `T`. -/
def kOne : WeightModuleCat.{0} grading (AlgHom.id (ZMod 3) Dist) tilde aug :=
  oneDim (AlgHom.id _ _) (fun ν hν u hu => by
    simpa only [AlgHom.coe_id, id_eq, grading, hν, ↓reduceIte, Submodule.mem_bot] using hu)
    (fun _ => rfl) 1

/-- `H ∈ U⁰` acts on `k^1` by the weight `1`. -/
theorem kOne_H_smul (m : kOne.carrier) : H • m = (1 : ZMod 3) • m :=
  rfl

/-- `k^1` is concentrated in weight `1`, where it is all of `k`. -/
theorem kOne_grading_one : kOne.grading 1 = ⊤ :=
  show (if (1 : ℤ) = 1 then ⊤ else ⊥ : Submodule (ZMod 3) (ZMod 3)) = ⊤ from if_pos rfl

/-- The module `k²` in weight `1` (`k^1 ⊕ k^1`, AJS §2.3 with `A = k = 𝔽₃`): `H` acts by `1` on
both coordinates, and the weight space `M_1 = k²` has rank `2`. -/
def kTwo : WeightModuleCat.{0} grading (AlgHom.id (ZMod 3) Dist) tilde aug where
  carrier := Fin 2 → ZMod 3
  isModule := Module.compHom (Fin 2 → ZMod 3) (aug.comp (tilde 1)).toRingHom
  smulCommClass := @SMulCommClass.mk Dist (ZMod 3) (Fin 2 → ZMod 3)
    ⟨fun b m => aug (tilde 1 b) • m⟩ ⟨fun a m => a • m⟩ fun b a m => smul_comm (aug (tilde 1 b)) a m
  algebraMap_smul _ _ := rfl
  grading ν := if ν = 1 then ⊤ else ⊥
  iSupIndep_grading := by
    refine iSupIndep_def.2 fun ν => ?_
    by_cases h : ν = 1
    · subst h
      exact Disjoint.mono_right
        (iSup₂_le fun ν' hν' => by simp only [hν', ↓reduceIte, le_refl]) disjoint_bot_right
    · simp only [h, ↓reduceIte, disjoint_bot_left]
  iSup_grading_eq_top := eq_top_iff.2 (le_iSup_of_le 1 (if_pos rfl).ge)
  smul_mem μ ν u hu m hm := by
    show aug (tilde 1 u) • m ∈ _
    by_cases h : μ = 1
    · by_cases hν : ν = 0
      · simp only [h, hν, add_zero, ↓reduceIte, Submodule.mem_top]
      · rw [show u = 0 by simpa only [grading, hν, ↓reduceIte, Submodule.mem_bot] using hu,
          map_zero, map_zero, zero_smul]
        exact zero_mem _
    · rw [show m = 0 by simpa only [h, ↓reduceIte, Submodule.mem_bot] using hm, smul_zero]
      exact zero_mem _
  weight_smul μ m hm s := by
    show aug (tilde 1 s) • m = aug (tilde μ s) • m
    by_cases h : μ = 1
    · rw [h]
    · rw [show m = 0 by simpa only [h, ↓reduceIte, Submodule.mem_bot] using hm, smul_zero,
        smul_zero]

/-- `H ∈ U⁰` acts on `k²` by the weight `1`. -/
theorem kTwo_H_smul (m : kTwo.carrier) : H • m = (1 : ZMod 3) • m :=
  rfl

/-- `ch(k²) = 2 e(1)`: the formal character records the rank `2` of the weight space `M_1 = k²`,
not only that `M_1 ≠ 0`.
Catalogue: rt-def-formal-character. -/
theorem formalCharacter_kTwo : kTwo.formalCharacter = AddMonoidAlgebra.single 1 2 := by
  have h := formalCharacter_eq_single kTwo (μ := 1) (fun _ h => if_neg h)
    (LinearEquiv.ofTop (kTwo.grading 1)
      (show (if (1 : ℤ) = 1 then ⊤ else ⊥ : Submodule (ZMod 3) (Fin 2 → ZMod 3)) = ⊤ from
        if_pos rfl))
  rw [h, Nat.cast_ofNat]

/-- The endomorphism ⸢multiplication by `-1`⸣ of `k^1` in `C_k`. -/
def negHom : Hom kOne kOne where
  hom :=
    { toFun := fun m => (-1 : ZMod 3) • m
      map_add' := smul_add _
      map_smul' := fun b m => (smul_comm b (-1 : ZMod 3) m).symm }
  map_smul_A c m := smul_comm _ c m
  map_grading _ _ hm := Submodule.smul_mem _ _ hm

/-- `negHom` sends `1` to `-1 ≠ 1`: it is neither `0` nor the identity. -/
theorem negHom_one : negHom.hom (show kOne.carrier from (1 : ZMod 3)) = (-1 : ZMod 3) ∧
    (-1 : ZMod 3) ≠ 1 ∧ (-1 : ZMod 3) ≠ 0 :=
  ⟨show (-1 : ZMod 3) * 1 = -1 from mul_one _, by decide, by decide⟩

/-- The reflection `s : H ↦ -H` of `Dist(T₁)`: `f ↦ f ∘ (-·)`. -/
def reflHom : Dist →ₐ[ZMod 3] Dist where
  toFun f i := f (-i)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem reflHom_reflHom (f : Dist) : reflHom (reflHom f) = f :=
  funext fun i => show f (- -i) = f i by rw [neg_neg]

/-- `T_s = θ_s : H ↦ -H` as an automorphism of `U⁰`. -/
def refl : Dist ≃ₐ[ZMod 3] Dist :=
  AlgEquiv.ofAlgHom reflHom reflHom (AlgHom.ext reflHom_reflHom) (AlgHom.ext reflHom_reflHom)

theorem refl_H : refl H = -H := rfl

/-- The twist datum of the simple reflection `s` of `SL₂` (AJS §4.4, `w = s`): `T_s = θ_s`,
`H ↦ -H`, and `φ = s = -1` on `X = ℤ`. -/
def reflDatum : TwistDatum grading (AlgHom.id (ZMod 3) Dist) tilde where
  T := refl
  φ := AddEquiv.neg ℤ
  θ := refl
  map_grading ν := by
    by_cases hν : ν = 0
    · subst hν
      simp only [grading, AddEquiv.neg_apply, neg_zero, if_true, Submodule.map_top]
      exact LinearMap.range_eq_top.2 refl.surjective
    · simp only [grading, hν, ↓reduceIte, Submodule.map_bot, AddEquiv.neg_apply, neg_eq_zero]
  map_j _ := rfl
  conj_τ μ s := funext fun i => show s (-(-i + μ)) = s (i + ((-μ : ℤ) : ZMod 3)) by
    congr 1; push_cast; ring

/-- `T_s ≠ 1`: `T_s H = -H ≠ H` in characteristic `3`. -/
theorem reflDatum_T_ne : reflDatum.T ≠ AlgEquiv.refl := by
  intro h
  have := congrFun (congrArg (fun e : Dist ≃ₐ[ZMod 3] Dist => e H) h) 1
  exact absurd this (by decide)

end WeightModuleCat.CaseOne

namespace CategoryTheory.Linear

variable {R C : Type*} [Semiring R] [Category C] [Preadditive C] [Linear R C]

/-- Split case (19.2(8)), the degenerate one: with no base change (`F = 𝟭`), `P = Z ⊕ Z'`,
`g' = ι₁`, `f = ι₂`, the image is all of `Hom(Z, M) × Hom(Z', M)`.
Catalogue: rt-con-submodules-q-q-hom-c-q-their-computation-wall-wall. -/
theorem wallHomImage_biprod (Z Z' M : C) [HasBinaryBiproduct Z Z'] :
    wallHomImage (R := R) (𝟭 C) (P := Z ⊞ Z') biprod.inr biprod.inl M = ⊤ := by
  rw [wallHomImage, eq_top_iff]
  rintro x -
  refine LinearMap.mem_range.2 ⟨biprod.desc x.1 x.2, ?_⟩
  show (biprod.inl ≫ biprod.desc x.1 x.2, biprod.inr ≫ biprod.desc x.1 x.2) = x
  simp only [Functor.id_obj, biprod.inl_desc, biprod.inr_desc, Prod.mk.eta]

/-- If `Hom_C(P, M) = 0` (e.g. neither weight occurs in `M`) then the image is `0`.
Catalogue: rt-con-submodules-q-q-hom-c-q-their-computation-wall-wall. -/
theorem wallHomImage_eq_bot {D : Type*} [Category D] [Preadditive D] [Linear R D] (F : C ⥤ D)
    [F.Additive] [F.Linear R] {Z Z' : D} {P : C} (f : Z' ⟶ F.obj P) (g' : Z ⟶ F.obj P) (M : C)
    (hM : ∀ φ : P ⟶ M, φ = 0) : wallHomImage (R := R) F f g' M = ⊥ := by
  refine LinearMap.range_eq_bot.2 (LinearMap.ext fun φ => ?_)
  rw [LinearMap.comp_apply, hM φ, map_zero, map_zero, LinearMap.zero_apply]

end CategoryTheory.Linear

namespace CategoryTheory.Linear.WallExample

/-- The dual numbers `ℚ[ε]`. -/
abbrev S : Type := DualNumber ℚ

/-- The base change `ModuleCat S ⥤ ModuleCat ℚ`, restriction of scalars along `ℚ → S`. -/
abbrev F : ModuleCat.{0} S ⥤ ModuleCat.{0} ℚ := ModuleCat.restrictScalars (algebraMap ℚ S)

/-- `g' : Z = ℚ → F S`, `1 ↦ 1`: a lift of `S → S/εS`, which exists only after base change. -/
def g' : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of S S) :=
  @ModuleCat.ofHom ℚ _ ℚ (F.obj (ModuleCat.of S S)) _ _ _ (F.obj (ModuleCat.of S S)).isModule
    (@LinearMap.toSpanSingleton ℚ (F.obj (ModuleCat.of S S)) _ _ (F.obj (ModuleCat.of S S)).isModule
      (1 : S))

/-- `f : Z' = ℚ → F S`, `1 ↦ ε`: the submodule `εS`. -/
def f : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of S S) :=
  @ModuleCat.ofHom ℚ _ ℚ (F.obj (ModuleCat.of S S)) _ _ _ (F.obj (ModuleCat.of S S)).isModule
    (@LinearMap.toSpanSingleton ℚ (F.obj (ModuleCat.of S S)) _ _ (F.obj (ModuleCat.of S S)).isModule
      (DualNumber.eps : S))

/-- Non-split case: the image of `Hom_S(S, S) = S` is `{(s, εs)}`, a proper nonzero submodule.
`(g', f)` (from `φ = 1`) lies in it; `(g', 0)` does not, since `φ(1) = 1` forces `φ(ε) = ε ≠ 0`.
Catalogue: rt-con-submodules-q-q-hom-c-q-their-computation-wall-wall. -/
theorem wallHomImage_proper :
    ((g', 0) : (_ ⟶ _) × (_ ⟶ _)) ∉ wallHomImage (R := ℤ) F f g' (ModuleCat.of S S) ∧
      ((g', f) : (_ ⟶ _) × (_ ⟶ _)) ∈ wallHomImage (R := ℤ) F f g' (ModuleCat.of S S) := by
  refine ⟨fun h => ?_, ⟨𝟙 _, by simp⟩⟩
  obtain ⟨φ, hφ⟩ := LinearMap.mem_range.1 h
  have e1 : φ.hom (algebraMap ℚ S 1 * 1) = algebraMap ℚ S 1 * 1 :=
    congrArg (fun x => x.1.hom (1 : ℚ)) hφ
  have e2 : φ.hom (algebraMap ℚ S 1 * DualNumber.eps) = 0 :=
    congrArg (fun x => x.2.hom (1 : ℚ)) hφ
  rw [map_one, one_mul] at e1 e2
  have key := φ.hom.map_smul (DualNumber.eps : S) (1 : S)
  rw [smul_eq_mul, mul_one, e2, e1, smul_eq_mul, mul_one] at key
  have h3 := congrArg TrivSqZeroExt.snd key
  rw [TrivSqZeroExt.snd_zero, DualNumber.snd_eps] at h3
  exact zero_ne_one h3

end CategoryTheory.Linear.WallExample
