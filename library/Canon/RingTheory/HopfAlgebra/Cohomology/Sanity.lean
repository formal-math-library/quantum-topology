import Canon.RingTheory.HopfAlgebra.Cohomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.FinCases

noncomputable section

universe u

open CategoryTheory Abelian

namespace HopfAlgebra.CohomologySanity

variable {κ : Type u} [Field κ]

section Augmented

variable {A : Type u} [Ring A] [Algebra κ A] (ε : A →ₐ[κ] κ)

/-- Test (Example 2.2.2, here for every augmented algebra): the unit `κ → Ext^0_A(κ, κ)`,
`c ↦ c • 1`, is bijective.
Catalogue: ht-def-cohomology-of-an-augmented-algebra-ext-against-the-augmentat. -/
theorem bijective_smul_augmentedExtOne :
    Function.Bijective fun c : κ => c • ε.augmentedExtOne := by
  have key : ∀ c x : κ, (c • 𝟙 ε.augmentationModule).hom x = c * x := by
    intro c x
    change ε (algebraMap κ A c) * x = c * x
    simp
  have hb : Function.Bijective fun c : κ => c • 𝟙 ε.augmentationModule := by
    refine ⟨fun c d h => ?_, fun f => ?_⟩
    · have h' : c • 𝟙 ε.augmentationModule = d • 𝟙 ε.augmentationModule := h
      have h1 : (c • 𝟙 ε.augmentationModule).hom (1 : κ) =
          (d • 𝟙 ε.augmentationModule).hom (1 : κ) := by rw [h']
      rw [key, key, mul_one, mul_one] at h1
      exact h1
    · let o : ε.augmentationModule := (1 : κ)
      let c : κ := f.hom o
      refine ⟨c, ModuleCat.hom_ext (LinearMap.ext fun (x : κ) => ?_)⟩
      have hx : f.hom x = f.hom (algebraMap κ A x • o) := by
        congr 1
        change x = ε (algebraMap κ A x) * 1
        simp
      rw [hx, map_smul]
      change ε (algebraMap κ A c) * x = ε (algebraMap κ A x) * c
      simp [mul_comm]
  have h : (fun c : κ => c • ε.augmentedExtOne) =
      Ext.mk₀ ∘ fun c : κ => c • 𝟙 ε.augmentationModule := by
    funext c
    exact (Ext.mk₀_smul c _).symm
  rw [h]
  exact Function.Bijective.comp (Ext.mk₀_bijective _ _) hb

/-- Test (Example 2.2.2): for a Hopf algebra `H` with its counit, `κ → Ext^0_H(κ, κ)` is an
isomorphism.
Catalogue: ht-def-cohomology-of-an-augmented-algebra-ext-against-the-augmentat. -/
theorem bijective_smul_augmentedExtOne_counit (H : Type u) [Ring H] [HopfAlgebra κ H] :
    Function.Bijective fun c : κ => c • (Bialgebra.counitAlgHom κ H).augmentedExtOne :=
  bijective_smul_augmentedExtOne _

/-- Degenerate case: the trivial augmented algebra `κ` (`ε = id`) has `Ext^{n+1}_κ(κ, κ) = 0`,
`κ` being projective over itself.
Catalogue: ht-def-cohomology-of-an-augmented-algebra-ext-against-the-augmentat. -/
theorem subsingleton_augmentedExt_id (n : ℕ) :
    Subsingleton ((AlgHom.id κ κ).AugmentedExt (n + 1)) :=
  Ext.subsingleton_of_projective _ _ n

/-- Characterisation: `1 ∈ Ext^0_A` is a right unit for the Yoneda product.
Catalogue: ht-def-cohomology-of-an-augmented-algebra-ext-against-the-augmentat. -/
theorem augmentedExtMul_one {a : ℕ} (α : ε.AugmentedExt a) :
    ε.augmentedExtMul α ε.augmentedExtOne = α :=
  Ext.comp_mk₀_id α

/-- Characterisation: the `k`-th cobar face replaces `(a_k, a_{k+1})` by the product
`a_k a_{k+1}`, in this order.
Catalogue: ht-con-cobar-complex-2. -/
theorem cobarFace_apply {m : ℕ} (k : Fin m) (l : ε.CobarCochain m)
    (a : Fin (m + 1) → ε.augmentationIdeal) :
    ε.cobarFace k l a = l (Function.update (k.castSucc.removeNth a) k
      (ε.augmentationIdealMul (a k.castSucc) (a k.succ))) := by
  change l (fun j => Function.update (fun _ => LinearMap.id) k
    (ε.augmentationIdealMul (a k.castSucc)) j (k.castSucc.removeNth a j)) = _
  congr 1
  funext j
  rcases eq_or_ne j k with rfl | h
  · simp [Fin.removeNth_apply]
  · simp [h]

/-- Characterisation in degree 1: `(dλ)(a_0, a_1) = λ(a_0 a_1)` (sign `+`, product in order).
Catalogue: ht-con-cobar-complex-2. -/
theorem cobarDifferential_one_apply (l : ε.CobarCochain 1) (a : Fin 2 → ε.augmentationIdeal) :
    ε.cobarDifferential 1 l a = l ![ε.augmentationIdealMul (a 0) (a 1)] := by
  rw [AlgHom.cobarDifferential, Fin.sum_univ_one]
  change (-1 : κ) ^ ((0 : Fin 1) : ℕ) • ε.cobarFace 0 l a = _
  rw [show (-1 : κ) ^ ((0 : Fin 1) : ℕ) = 1 by simp, one_smul, cobarFace_apply]
  congr 1
  funext j
  fin_cases j
  rfl

/-- Characterisation in degree 2: `(dλ)(a_0, a_1, a_2) = λ(a_0 a_1, a_2) - λ(a_0, a_1 a_2)`.
Catalogue: ht-con-cobar-complex-2. -/
theorem cobarDifferential_two_apply (l : ε.CobarCochain 2) (a : Fin 3 → ε.augmentationIdeal) :
    ε.cobarDifferential 2 l a = l ![ε.augmentationIdealMul (a 0) (a 1), a 2] -
      l ![a 0, ε.augmentationIdealMul (a 1) (a 2)] := by
  rw [AlgHom.cobarDifferential, Fin.sum_univ_two]
  change (-1 : κ) ^ ((0 : Fin 2) : ℕ) • ε.cobarFace 0 l a +
    (-1 : κ) ^ ((1 : Fin 2) : ℕ) • ε.cobarFace 1 l a = _
  rw [show (-1 : κ) ^ ((0 : Fin 2) : ℕ) = 1 by simp,
    show (-1 : κ) ^ ((1 : Fin 2) : ℕ) = -1 by simp, one_smul, neg_one_smul, ← sub_eq_add_neg,
    cobarFace_apply, cobarFace_apply]
  congr 1 <;> congr 1 <;> funext j <;> fin_cases j <;> rfl

/-- Characterisation: `d ∘ d = 0` on `C^1`, by associativity of `A`.
Catalogue: ht-con-cobar-complex-2. -/
theorem cobarDifferential_two_comp_one :
    ε.cobarDifferential 2 ∘ₗ ε.cobarDifferential 1 = 0 := by
  ext l a
  rw [LinearMap.comp_apply, cobarDifferential_two_apply, cobarDifferential_one_apply,
    cobarDifferential_one_apply]
  change l ![ε.augmentationIdealMul (ε.augmentationIdealMul (a 0) (a 1)) (a 2)] -
    l ![ε.augmentationIdealMul (a 0) (ε.augmentationIdealMul (a 1) (a 2))] = (0 : κ)
  rw [show ε.augmentationIdealMul (ε.augmentationIdealMul (a 0) (a 1)) (a 2) =
    ε.augmentationIdealMul (a 0) (ε.augmentationIdealMul (a 1) (a 2)) from
      Subtype.ext (mul_assoc (a 0 : A) (a 1) (a 2)), sub_self]

/-- Degenerate case: `d : C^0 → C^1` is zero (the reduced complex has no outer faces), so
`H^0 = C^0 = κ`.
Catalogue: ht-con-cobar-complex-2. -/
theorem cobarDifferential_zero : ε.cobarDifferential 0 = 0 := by
  simp [AlgHom.cobarDifferential]

/-- Characterisation: the comparison `Z^1(C_A^*) → Ext^1_A` is injective (`B^1 = 0`, so
`H^1 → Ext^1` is injective): its class vanishes exactly for `λ = 0`.
Catalogue: ht-con-cobar-complex-2. -/
theorem cobarCocycleToExtOne_eq_zero_iff (l : LinearMap.ker (ε.cobarDifferential 1)) :
    ε.cobarCocycleToExtOne l = 0 ↔ l = 0 := by
  constructor
  · intro h
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁
      (LinearMap.shortExact_shortComplexKer (f := ε.augmentationLinearMap)
        (fun (c : κ) => ⟨algebraMap κ A c, ε.commutes c⟩)) ε.augmentationModule
      _ (add_zero 1) h
    obtain ⟨ψ, hψ⟩ := (Ext.mk₀_bijective (ModuleCat.of A A) ε.augmentationModule).2 x₂
    subst hψ
    rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).1.eq_iff] at hx₂
    apply Subtype.ext
    ext m
    have hm : m = ![m 0] := by
      funext j
      fin_cases j
      rfl
    have h1 := congrArg
      (fun φ => φ.hom (⟨(m 0 : A), (m 0).2⟩ : LinearMap.ker ε.augmentationLinearMap)) hx₂
    change ψ.hom (m 0 : A) = l.1 ![⟨(m 0 : A), (m 0).2⟩] at h1
    rw [hm]
    refine h1.symm.trans ?_
    have h2 : ψ.hom (m 0 : A) = ψ.hom ((m 0 : A) • (1 : A)) := by rw [smul_eq_mul, mul_one]
    rw [h2, map_smul]
    change ε (m 0 : A) * _ = 0
    rw [(AlgHom.mem_augmentationIdeal ε).mp (m 0).2]
    exact zero_mul (M₀ := κ) _
  · rintro rfl
    have h0 : ε.cobarCocycleHom 0 = 0 := LinearMap.ext fun _ => rfl
    rw [AlgHom.cobarCocycleToExtOne, h0, ModuleCat.ofHom_zero, Ext.mk₀_zero, Ext.comp_zero]

/-- Characterisation: the comparison `Z^2(C_A^*) → Ext^2_A` kills coboundaries, so it factors
through `H^2(C_A^*)`: for `μ = dλ` the extension `κ → κ ⊕_μ m_A → m_A` splits by `x ↦ (λ(x), x)`.
Catalogue: ht-con-cobar-complex-2. -/
theorem cobarCocycleToExtTwo_cobarDifferential (l : ε.CobarCochain 1) :
    ε.cobarCocycleToExtTwo ⟨ε.cobarDifferential 1 l, by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, cobarDifferential_two_comp_one]
      rfl⟩ = 0 := by
  set μ : LinearMap.ker (ε.cobarDifferential 2) := ⟨ε.cobarDifferential 1 l, by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, cobarDifferential_two_comp_one]
      rfl⟩
  have hS : (ε.cobarTwistShortComplex μ).ShortExact :=
    ModuleCat.shortComplex_shortExact (ε.cobarTwistShortComplex μ)
      (fun p => ⟨fun h => ⟨(p : κ × ε.augmentationIdeal).1,
          Prod.ext rfl (Subtype.ext (congrArg Subtype.val h).symm)⟩,
        by rintro ⟨c, rfl⟩; rfl⟩)
      (fun c d h => congrArg (Prod.fst (β := ε.augmentationIdeal)) h)
      (fun x => ⟨((0 : κ), (⟨x.1, x.2⟩ : ε.augmentationIdeal)), rfl⟩)
  let sL : LinearMap.ker ε.augmentationLinearMap →ₗ[A] ε.CobarTwist μ :=
    { toFun := fun x => ((l ![⟨x.1, x.2⟩] : κ), (⟨x.1, x.2⟩ : ε.augmentationIdeal))
      map_add' := fun x y => Prod.ext (MultilinearMap.cons_add l ![] ⟨x.1, x.2⟩ ⟨y.1, y.2⟩) rfl
      map_smul' := fun a x => by
        have hx : (⟨a * x.1, (RingHom.ker ε).mul_mem_left a x.2⟩ : ε.augmentationIdeal) =
            ε.augmentationIdealMul (ε.augmentationProj a) ⟨x.1, x.2⟩ + ε a • ⟨x.1, x.2⟩ :=
          Subtype.ext (by
            change a * x.1 = (a - algebraMap κ A (ε a)) * x.1 + ε a • x.1
            rw [Algebra.smul_def, sub_mul, sub_add_cancel])
        apply Prod.ext
        · change l ![⟨a * x.1, _⟩] = ε a * l ![⟨x.1, x.2⟩] +
            ε.cobarDifferential 1 l ![ε.augmentationProj a, ⟨x.1, x.2⟩]
          rw [cobarDifferential_one_apply, hx]
          refine (MultilinearMap.cons_add l ![] _ _).trans ?_
          rw [add_comm]
          congr 1
          exact MultilinearMap.cons_smul l ![] (ε a) _
        · exact hx }
  let s : (ε.cobarTwistShortComplex μ).X₃ ⟶ (ε.cobarTwistShortComplex μ).X₂ := ModuleCat.ofHom sL
  have hs : s ≫ (ε.cobarTwistShortComplex μ).g = 𝟙 _ := by
    ext x
    rfl
  have hzero : hS.extClass = 0 := by
    rw [← Ext.mk₀_id_comp hS.extClass, ← hs, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  change ε.augmentationExtClass.comp hS.extClass rfl = 0
  rw [hzero]
  exact Ext.comp_zero _ _ _ _ _

/-- Characterisation: the comparison `Z^2(C_A^*) → Ext^2_A` vanishes exactly on the coboundaries
(`H^2 → Ext^2` is injective): if the class of `0 → κ → κ ⊕_μ m_A → A → κ → 0` is zero, then
`[κ → κ ⊕_μ m_A → m_A] = 0` (as `Ext^1_A(A, κ) = 0`), a section `x ↦ (λ(x), x)` exists, and
`dλ = μ`.
Catalogue: ht-con-cobar-complex-2. -/
theorem cobarCocycleToExtTwo_eq_zero_iff (μ : LinearMap.ker (ε.cobarDifferential 2)) :
    ε.cobarCocycleToExtTwo μ = 0 ↔ μ.1 ∈ LinearMap.range (ε.cobarDifferential 1) := by
  constructor
  · intro h
    have hS : (ε.cobarTwistShortComplex μ).ShortExact :=
      ModuleCat.shortComplex_shortExact (ε.cobarTwistShortComplex μ)
        (fun p => ⟨fun h => ⟨(p : κ × ε.augmentationIdeal).1,
            Prod.ext rfl (Subtype.ext (congrArg Subtype.val h).symm)⟩,
          by rintro ⟨c, rfl⟩; rfl⟩)
        (fun c d h => congrArg (Prod.fst (β := ε.augmentationIdeal)) h)
        (fun x => ⟨((0 : κ), (⟨x.1, x.2⟩ : ε.augmentationIdeal)), rfl⟩)
    change ε.augmentationExtClass.comp hS.extClass rfl = 0 at h
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁
      (LinearMap.shortExact_shortComplexKer (f := ε.augmentationLinearMap)
        (fun (c : κ) => ⟨algebraMap κ A c, ε.commutes c⟩)) ε.augmentationModule
      hS.extClass rfl h
    have : Projective (ModuleCat.of A A) :=
      (ModuleCat.of A A).projective_of_categoryTheory_projective
    rw [Ext.eq_zero_of_projective x₂, Ext.comp_zero] at hx₂
    have hT : hS.extClass = 0 := hx₂.symm
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS (Ext.mk₀ (𝟙 _)) (zero_add 1)
      (by rw [hT, Ext.comp_zero])
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).1.eq_iff] at hy
    have hs2 : ∀ x : LinearMap.ker ε.augmentationLinearMap,
        ((s.hom x : ε.CobarTwist μ) : κ × ε.augmentationIdeal).2 = ⟨x.1, x.2⟩ := fun x =>
      Subtype.ext (congrArg Subtype.val (congrArg (fun φ => φ.hom x) hy))
    let L : ε.augmentationIdeal →ₗ[κ] κ :=
      { toFun := fun x => ((s.hom ⟨x.1, x.2⟩ : ε.CobarTwist μ) : κ × ε.augmentationIdeal).1
        map_add' := fun x y => congrArg (Prod.fst (β := ε.augmentationIdeal))
          (s.hom.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩)
        map_smul' := fun c x => by
          have h1 := congrArg (Prod.fst (β := ε.augmentationIdeal))
            (s.hom.map_smul (algebraMap κ A c) ⟨x.1, x.2⟩)
          refine (congrArg (fun z => ((s.hom z : ε.CobarTwist μ) : κ × ε.augmentationIdeal).1)
            (Subtype.ext (Algebra.smul_def c (x : A)))).trans (h1.trans ?_)
          change ε (algebraMap κ A c) * _ +
            ε.cobarBilin μ.1 (ε.augmentationProj (algebraMap κ A c)) _ = _
          have hp : ε.augmentationProj (algebraMap κ A c) = 0 :=
            Subtype.ext (by
              change algebraMap κ A c - algebraMap κ A (ε (algebraMap κ A c)) = 0
              rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self])
          rw [hp, map_zero, LinearMap.zero_apply, add_zero, AlgHom.commutes,
            Algebra.algebraMap_self, RingHom.id_apply]
          rfl }
    refine ⟨(MultilinearMap.mkPiAlgebra κ (Fin 1) κ).compLinearMap fun _ => L, ?_⟩
    ext a
    rw [cobarDifferential_one_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_one, Matrix.cons_val_zero]
    have h1 := congrArg (Prod.fst (β := ε.augmentationIdeal))
      (s.hom.map_smul (a 0 : A) ⟨(a 1 : A), (a 1).2⟩)
    have hp : ε.augmentationProj (a 0 : A) = a 0 :=
      Subtype.ext (by
        change (a 0 : A) - algebraMap κ A (ε (a 0 : A)) = a 0
        rw [(AlgHom.mem_augmentationIdeal ε).mp (a 0).2, map_zero, sub_zero])
    refine h1.trans ?_
    change ε (a 0 : A) * _ + ε.cobarBilin μ.1 (ε.augmentationProj (a 0 : A))
      ((s.hom ⟨(a 1 : A), (a 1).2⟩ : ε.CobarTwist μ) : κ × ε.augmentationIdeal).2 = _
    rw [hs2, hp, (AlgHom.mem_augmentationIdeal ε).mp (a 0).2, zero_mul, zero_add]
    change μ.1 ![a 0, ⟨(a 1 : A), (a 1).2⟩] = μ.1 a
    congr 1
    funext j
    fin_cases j <;> rfl
  · rintro ⟨l, hl⟩
    obtain rfl : μ = ⟨ε.cobarDifferential 1 l, by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, cobarDifferential_two_comp_one]
        rfl⟩ := Subtype.ext hl.symm
    exact cobarCocycleToExtTwo_cobarDifferential ε l

end Augmented

section Edge

variable {C : Type*} [Category C] [Abelian C] (E : E₂CohomologicalSpectralSequenceNat C)

/-- Characterisation (edge): the bottom-row page map `E_2^{s,0} → E_{n+2}^{s,0}` is an epimorphism,
a composite of quotient maps.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem epi_bottomEdge (s n : ℕ) : Epi (E.bottomEdge s n) := by
  induction n with
  | zero => dsimp [E₂CohomologicalSpectralSequenceNat.bottomEdge]; infer_instance
  | succ n ih => dsimp only [E₂CohomologicalSpectralSequenceNat.bottomEdge]; infer_instance

/-- Characterisation (edge): the left-column page map `E_{n+2}^{0,t} → E_2^{0,t}` is a monomorphism,
a composite of subobject inclusions.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem mono_leftEdge (t n : ℕ) : Mono (E.leftEdge t n) := by
  induction n with
  | zero => dsimp [E₂CohomologicalSpectralSequenceNat.leftEdge]; infer_instance
  | succ n ih => dsimp only [E₂CohomologicalSpectralSequenceNat.leftEdge]; infer_instance

/-- Characterisation (edge): the bottom-row page map `E_2^{s+2,0} → E_3^{s+2,0}` kills the image of
`d_2 : E_2^{s,1} → E_2^{s+2,0}`.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem page_two_d_comp_bottomEdge (s : ℕ) :
    (E.page 2).d (s, 1) (s + 2, 0) ≫ E.bottomEdge (s + 2) 1 = 0 := by
  have key : ∀ {ι : Type} {c : ComplexShape ι} (K : HomologicalComplex C c) (i j k : ι)
      (hk : c.next j = k) (h : K.d j k = 0) {Z : C} (g : K.homology j ⟶ Z),
      K.d i j ≫ (K.iCyclesIso j k hk h).inv ≫ K.homologyπ j ≫ g = 0 := by
    intro ι c K i j k hk h Z g
    rw [← Category.assoc, show K.d i j ≫ (K.iCyclesIso j k hk h).inv = K.toCycles i j by
      rw [Iso.comp_inv_eq]; simp]
    simp
  dsimp only [E₂CohomologicalSpectralSequenceNat.bottomEdge,
    SpectralSequence.pageXIsoOfEq]
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact key (E.page ((0 + 2 : ℕ) : ℤ)) _ _ _ _ _ _

/-- Characterisation (edge): the left-column page map `E_3^{0,t+1} → E_2^{0,t+1}` lands in the
kernel of `d_2 : E_2^{0,t+1} → E_2^{2,t}`.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem leftEdge_comp_page_two_d (t : ℕ) :
    E.leftEdge (t + 1) 1 ≫ (E.page 2).d (0, t + 1) (2, t) = 0 := by
  dsimp only [E₂CohomologicalSpectralSequenceNat.leftEdge, SpectralSequence.pageXIsoOfEq]
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
  have key : ∀ {ι : Type} {c : ComplexShape ι} (K : HomologicalComplex C c) (j k : ι)
      {Y Z : C} (f : Y ⟶ Z) (g : Z ⟶ K.cycles j), f ≫ g ≫ K.iCycles j ≫ K.d j k = 0 := by
    intro ι c K j k Y Z f g
    simp
  exact key (E.page ((0 + 2 : ℕ) : ℤ)) _ _ _ _

end Edge

section Extension

variable {A' A A'' : Type u} [CommRing A'] [CommRing A] [CommRing A'']
  [HopfAlgebra κ A'] [HopfAlgebra κ A] [HopfAlgebra κ A'']

/-- Instance: the trivial extension `κ → A → A → κ → κ` (`i = id`, `π = ε`) is short exact; `A`
is the Hopf kernel of `ε` (not its linear kernel `m_A`).
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem isShortExact_id_counit :
    HopfAlgebra.IsShortExact (BialgHom.id κ A) (Bialgebra.counitBialgHom κ A) where
  injective := fun _ _ h => h
  surjective := fun c => ⟨algebraMap κ A c, by simp [Bialgebra.counitBialgHom_apply]⟩
  range_eq_hopfKernel := by
    ext x
    refine ⟨fun _ => ?_, fun _ => LinearMap.mem_range.mpr ⟨x, rfl⟩⟩
    rw [BialgHom.mem_hopfKernel]
    exact Coalgebra.lTensor_counit_comul x
  ker_eq_map := by
    have h : Ideal.map (BialgHom.id κ A) (RingHom.ker (Bialgebra.counitAlgHom κ A)) =
        RingHom.ker (Bialgebra.counitAlgHom κ A) := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        exact fun x hx => hx
      · exact fun x hx => Ideal.mem_map_of_mem _ hx
    rw [h]
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker]
    exact Iff.rfl

/-- Characterisation: pulling back along a bialgebra map (inflation, restriction) sends the unit
`1 ∈ Ext^0_{A''}` to the unit `1 ∈ Ext^0_A`.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem augmentedExtComap_augmentedExtOne (f : A →ₐc[κ] A'') :
    f.augmentedExtComap (Bialgebra.counitAlgHom κ A'').augmentedExtOne =
      (Bialgebra.counitAlgHom κ A).augmentedExtOne := by
  simp only [BialgHom.augmentedExtComap, AlgHom.augmentedExtOne, Ext.mapExactFunctor_mk₀,
    CategoryTheory.Functor.map_id, Ext.mk₀_comp_mk₀, Category.id_comp]
  congr 1

/-- Characterisation: pulling back along a bialgebra map (inflation, restriction) is multiplicative
for the Yoneda product.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem augmentedExtComap_augmentedExtMul (f : A →ₐc[κ] A'') {a b : ℕ}
    (α : (Bialgebra.counitAlgHom κ A'').AugmentedExt a)
    (β : (Bialgebra.counitAlgHom κ A'').AugmentedExt b) :
    f.augmentedExtComap ((Bialgebra.counitAlgHom κ A'').augmentedExtMul α β) =
      (Bialgebra.counitAlgHom κ A).augmentedExtMul (f.augmentedExtComap α)
        (f.augmentedExtComap β) := by
  have key : ∀ {X Y : ModuleCat.{u} A} (e : X ≅ Y) (P : Ext.{u} Y Y a) (Q : Ext.{u} Y Y b),
      (Ext.mk₀ e.hom).comp ((P.comp Q rfl).comp (Ext.mk₀ e.inv) (add_zero _)) (zero_add _) =
        ((Ext.mk₀ e.hom).comp (P.comp (Ext.mk₀ e.inv) (add_zero a)) (zero_add a)).comp
          ((Ext.mk₀ e.hom).comp (Q.comp (Ext.mk₀ e.inv) (add_zero b)) (zero_add b)) rfl := by
    intro X Y e P Q
    rw [Ext.comp_assoc (Ext.mk₀ e.hom) (P.comp (Ext.mk₀ e.inv) (add_zero a)) _ (zero_add a)
      rfl (by omega), Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_assoc P Q _ rfl
      (add_zero b) (by omega)]
  simp only [BialgHom.augmentedExtComap, AlgHom.augmentedExtMul, Ext.mapExactFunctor_comp]
  exact key _ _ _

variable {i : A' →ₐc[κ] A} {π : A →ₐc[κ] A''}

/-- Characterisation (edge): in an LHS spectral sequence `E_2^{0,0} ≅ Ext^0_A`, since
`F^0 Ext^0 = Ext^0`, `F^1 Ext^0 = 0` and `E_∞^{0,0} = E_2^{0,0}`.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem LHSSpectralSequence.nonempty_page_two_zero_zero [Coalgebra.IsCocomm κ A]
    {h : HopfAlgebra.IsShortExact i π} (E : HopfAlgebra.LHSSpectralSequence h) :
    Nonempty ((E.spectralSequence.page 2).X (0, 0) ≃ₗ[κ]
      (Bialgebra.counitAlgHom κ A).AugmentedExt 0) := by
  have h1 : (E.filtration 0 1).comap (E.filtration 0 0).subtype = ⊥ := by
    rw [E.filtration_succ 0, Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨(E.eInftyIso 0 0).symm ≪≫ₗ Submodule.quotEquivOfEqBot _ h1 ≪≫ₗ
    LinearEquiv.ofTop _ (E.filtration_zero 0)⟩

/-- Characterisation: the bottom row of `E_2` is the cohomology of the quotient,
`E_2^{s,0} ≅ Ext^s_{A''}(κ, Ext^0_{A'}) ≅ Ext^s_{A''}`, using `Ext^0_{A'} = κ`.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem LHSSpectralSequence.nonempty_page_two_bottom_row [Coalgebra.IsCocomm κ A]
    {h : HopfAlgebra.IsShortExact i π} (E : HopfAlgebra.LHSSpectralSequence h) (s : ℕ) :
    Nonempty ((E.spectralSequence.page 2).X (s, 0) ≃
      (Bialgebra.counitAlgHom κ A'').AugmentedExt s) := by
  let e0 : (Bialgebra.counitAlgHom κ A').AugmentedExt 0 ≃ₗ[κ] κ :=
    (LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton κ _ (Bialgebra.counitAlgHom κ A').augmentedExtOne)
      (bijective_smul_augmentedExtOne _)).symm
  let iso : (ModuleCat.restrictScalars (Bialgebra.counitAlgHom κ A'').toRingHom).obj
      (ModuleCat.of κ ((Bialgebra.counitAlgHom κ A').AugmentedExt 0)) ≅
      (Bialgebra.counitAlgHom κ A'').augmentationModule :=
    (ModuleCat.restrictScalars (Bialgebra.counitAlgHom κ A'').toRingHom).mapIso e0.toModuleIso
  exact ⟨(E.e₂Iso s 0).toEquiv.trans
    ((extFunctorObj (Bialgebra.counitAlgHom κ A'').augmentationModule s).mapIso
      iso).addCommGroupIsoToAddEquiv.toEquiv⟩

/-- Characterisation (edge law, degree 0): the bottom-row edge map
`Ext^0_{A''} ≅ E_2^{0,0} → E_∞^{0,0} = F^0 Ext^0_A` sends the unit of `Ext^0_{A''}` to the unit of
`Ext^0_A`, inflation along `π` being a ring map.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem LHSSpectralSequence.bottomEdge_augmentedExtOne [Coalgebra.IsCocomm κ A]
    {h : HopfAlgebra.IsShortExact i π} (E : HopfAlgebra.LHSSpectralSequence h) :
    E.eInftyIso 0 0 (Submodule.Quotient.mk ⟨(Bialgebra.counitAlgHom κ A).augmentedExtOne,
        by rw [E.filtration_zero]; exact Submodule.mem_top⟩) =
      (E.spectralSequence.bottomEdge 0 (0 + 0)).hom ((E.e₂Iso 0 0).symm
        ((Bialgebra.counitAlgHom κ A'').augmentedExtOne.comp (Ext.mk₀
          ((ModuleCat.restrictScalars (Bialgebra.counitAlgHom κ A'').toRingHom).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton κ _
              (Bialgebra.counitAlgHom κ A').augmentedExtOne)))) (add_zero 0))) := by
  rw [← E.bottomEdge_eq]
  congr 2
  exact Subtype.ext (augmentedExtComap_augmentedExtOne π).symm

/-- Characterisation (edge law, degree 0): the left-column edge map
`Ext^0_A ↠ E_∞^{0,0} ↪ E_2^{0,0} ≅ Ext^0_{A''}(κ, Ext^0_{A'})` sends `1 ∈ Ext^0_A` to the class of
`c ↦ c • 1`, restriction along `i` being a ring map.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem LHSSpectralSequence.leftEdge_augmentedExtOne [Coalgebra.IsCocomm κ A]
    {h : HopfAlgebra.IsShortExact i π} (E : HopfAlgebra.LHSSpectralSequence h) :
    E.e₂Iso 0 0 ((E.spectralSequence.leftEdge 0 (0 + 0)).hom (E.eInftyIso 0 0
      (Submodule.Quotient.mk ⟨(Bialgebra.counitAlgHom κ A).augmentedExtOne.comp (Ext.mk₀ (𝟙 _))
        (by omega), by rw [E.filtration_zero]; exact Submodule.mem_top⟩))) =
      Ext.mk₀ ((ModuleCat.restrictScalars (Bialgebra.counitAlgHom κ A'').toRingHom).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton κ _
          (Bialgebra.counitAlgHom κ A').augmentedExtOne))) := by
  rw [E.leftEdge_eq, augmentedExtComap_augmentedExtOne]

/-- Characterisation: if a transgression cocycle exists for `λ`, then `λ` vanishes on
`m_{A'}^2`, that is `λ` is a 1-cocycle of `C^*_{A'}` (as Remark 2.2.9 requires).
Catalogue: ht-con-explicit-cocycle-description-of-the-map. -/
theorem TransgressionCocycle.apply_mul_eq_zero {l : (Bialgebra.counitAlgHom κ A').CobarCochain 1}
    (D : HopfAlgebra.TransgressionCocycle i π l)
    (y z : (Bialgebra.counitAlgHom κ A').augmentationIdeal) :
    l ![(Bialgebra.counitAlgHom κ A').augmentationIdealMul y z] = 0 := by
  have key : (fun j : Fin 1 => i.augmentationIdealMap
      (![(Bialgebra.counitAlgHom κ A').augmentationIdealMul y z] j)) =
      ![(Bialgebra.counitAlgHom κ A).augmentationIdealMul (i.augmentationIdealMap y)
        (i.augmentationIdealMap z)] := by
    funext j
    fin_cases j
    exact Subtype.ext (map_mul i (y : A') z)
  calc l ![(Bialgebra.counitAlgHom κ A').augmentationIdealMul y z]
      = D.extension (fun j : Fin 1 => i.augmentationIdealMap
          (![(Bialgebra.counitAlgHom κ A').augmentationIdealMul y z] j)) :=
        (congrArg (fun F : (Bialgebra.counitAlgHom κ A').CobarCochain 1 =>
          F ![(Bialgebra.counitAlgHom κ A').augmentationIdealMul y z]) D.extension_comp).symm
    _ = 0 := by
        rw [key]
        exact D.extension_mul _ z

/-- Characterisation: the transgression cocycle `μ̄` is a cocycle of `C^*_{A''}`, `dμ̄ = 0`
(`π` surjective).
Catalogue: ht-con-explicit-cocycle-description-of-the-map. -/
theorem TransgressionCocycle.cobarDifferential_cocycle
    {l : (Bialgebra.counitAlgHom κ A').CobarCochain 1}
    (D : HopfAlgebra.TransgressionCocycle i π l) (hπ : Function.Surjective π) :
    (Bialgebra.counitAlgHom κ A'').cobarDifferential 2 D.cocycle = 0 := by
  have hs : Function.Surjective π.augmentationIdealMap := by
    intro u
    obtain ⟨x, hx⟩ := hπ u
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    have hu := u.2
    rw [AlgHom.mem_augmentationIdeal, ← hx] at hu
    rw [AlgHom.mem_augmentationIdeal]
    exact (CoalgHomClass.counit_comp_apply π x).symm.trans hu
  have hm : ∀ x y, π.augmentationIdealMap
      ((Bialgebra.counitAlgHom κ A).augmentationIdealMul x y) =
      (Bialgebra.counitAlgHom κ A'').augmentationIdealMul (π.augmentationIdealMap x)
        (π.augmentationIdealMap y) :=
    fun x y => Subtype.ext (map_mul π (x : A) y)
  have hassoc : ∀ x y z, (Bialgebra.counitAlgHom κ A).augmentationIdealMul
      ((Bialgebra.counitAlgHom κ A).augmentationIdealMul x y) z =
      (Bialgebra.counitAlgHom κ A).augmentationIdealMul x
        ((Bialgebra.counitAlgHom κ A).augmentationIdealMul y z) :=
    fun x y z => Subtype.ext (mul_assoc (x : A) y z)
  have hμ : ∀ x y, D.cocycle ![π.augmentationIdealMap x, π.augmentationIdealMap y] =
      (Bialgebra.counitAlgHom κ A).cobarDifferential 1 D.extension ![x, y] := by
    intro x y
    rw [← D.cocycle_comp, MultilinearMap.compLinearMap_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  ext u
  choose x hx using fun j => hs (u j)
  have hu : u = fun j => π.augmentationIdealMap (x j) := funext fun j => (hx j).symm
  change _ = (0 : κ)
  rw [hu, cobarDifferential_two_apply]
  simp only [← hm, hμ, cobarDifferential_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hassoc, sub_self]

end Extension

section Bockstein

/-- The group algebra `𝔽₂[ℤ/4]`. -/
abbrev GrpAlg4 := AddMonoidAlgebra (ZMod 2) (ZMod 4)

/-- The group algebra `𝔽₂[ℤ/2]`. -/
abbrev GrpAlg2 := AddMonoidAlgebra (ZMod 2) (ZMod 2)

/-- The inclusion `ℤ/2 → ℤ/4`, `a ↦ 2a`. -/
def doubleHom : ZMod 2 →+ ZMod 4 :=
  AddMonoidHom.mk' (fun a => 2 * (a.val : ZMod 4)) (by decide)

/-- The reduction `ℤ/4 → ℤ/2`. -/
def reduceHom : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- The Hopf inclusion `i : 𝔽₂[ℤ/2] → 𝔽₂[ℤ/4]`. -/
def bockIncl : GrpAlg2 →ₐc[ZMod 2] GrpAlg4 :=
  AddMonoidAlgebra.mapDomainBialgHom (ZMod 2) doubleHom

/-- The Hopf quotient `π : 𝔽₂[ℤ/4] → 𝔽₂[ℤ/2]`. -/
def bockProj : GrpAlg4 →ₐc[ZMod 2] GrpAlg2 :=
  AddMonoidAlgebra.mapDomainBialgHom (ZMod 2) reduceHom

/-- The second binary digit `𝔽₂[ℤ/4] → 𝔽₂`, `[g] ↦ 1` iff `g ∈ {2, 3}`. -/
def highBit : GrpAlg4 →ₗ[ZMod 2] ZMod 2 :=
  (Finsupp.lapply 2 + Finsupp.lapply 3) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

/-- The coefficient of the generator, `𝔽₂[ℤ/2] → 𝔽₂`. -/
def oddCoeff : GrpAlg2 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lapply 1 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv (ZMod 2)).toLinearMap

lemma highBit_single (g : ZMod 4) (r : ZMod 2) :
    highBit (AddMonoidAlgebra.single g r) = (if g = 2 ∨ g = 3 then r else 0) := by
  change (Finsupp.single g r) 2 + (Finsupp.single g r) 3 = _
  rw [Finsupp.single_apply, Finsupp.single_apply]
  fin_cases g <;> fin_cases r <;> decide

lemma oddCoeff_single (a : ZMod 2) (r : ZMod 2) :
    oddCoeff (AddMonoidAlgebra.single a r) = (if a = 1 then r else 0) := by
  change (Finsupp.single a r) 1 = _
  rw [Finsupp.single_apply]

lemma highBit_bockIncl (y : GrpAlg2) : highBit (bockIncl y) = oddCoeff y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single a r =>
    rw [bockIncl, AddMonoidAlgebra.mapDomainBialgHom_single, highBit_single, oddCoeff_single]
    fin_cases a <;> fin_cases r <;> decide

local notation "ε₄" => Bialgebra.counitAlgHom (ZMod 2) GrpAlg4
local notation "ε₂" => Bialgebra.counitAlgHom (ZMod 2) GrpAlg2

/-- `λ̄(z · i(y)) = λ̄(z) ε(y) + ε(z) λ(y)`; so `λ̄` vanishes on `m_A · i(m_{A'})`. -/
lemma highBit_mul_bockIncl (z : GrpAlg4) (y : GrpAlg2) :
    highBit (z * bockIncl y) = highBit z * ε₂ y + ε₄ z * oddCoeff y := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; ring
  | single g r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; ring
    | single a s =>
      rw [bockIncl, AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.single_mul_single,
        Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
        AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single,
        highBit_single, highBit_single, oddCoeff_single]
      fin_cases g <;> fin_cases a <;> fin_cases r <;> fin_cases s <;> decide

/-- The carry rule: `λ̄(zw) = λ̄(z) ε(w) + ε(z) λ̄(w) + c(π z) c(π w)`. -/
lemma highBit_mul (z w : GrpAlg4) :
    highBit (z * w) = highBit z * ε₄ w + ε₄ z * highBit w +
      oddCoeff (bockProj z) * oddCoeff (bockProj w) := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; ring
  | single g r =>
    induction w using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; ring
    | single h s =>
      rw [bockProj, AddMonoidAlgebra.mapDomainBialgHom_single,
        AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.single_mul_single,
        Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
        AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single,
        highBit_single, highBit_single, highBit_single, oddCoeff_single, oddCoeff_single]
      fin_cases g <;> fin_cases h <;> fin_cases r <;> fin_cases s <;> decide

/-- `λ̄ ∈ C^1_{𝔽₂[ℤ/4]}`: the second binary digit on the augmentation ideal. -/
def bockExtension : (Bialgebra.counitAlgHom (ZMod 2) GrpAlg4).CobarCochain 1 :=
  (MultilinearMap.mkPiAlgebra (ZMod 2) (Fin 1) (ZMod 2)).compLinearMap
    fun _ => highBit ∘ₗ (AlgHom.augmentationIdeal ε₄).subtype

/-- `λ ∈ C^1_{𝔽₂[ℤ/2]}`: the coefficient of the generator, the nonzero class of `Ext^1`. -/
def bockLambda : (Bialgebra.counitAlgHom (ZMod 2) GrpAlg2).CobarCochain 1 :=
  (MultilinearMap.mkPiAlgebra (ZMod 2) (Fin 1) (ZMod 2)).compLinearMap
    fun _ => oddCoeff ∘ₗ (AlgHom.augmentationIdeal ε₂).subtype

/-- `μ̄ ∈ C^2_{𝔽₂[ℤ/2]}`: the carry cocycle `μ̄(x, y) = c(x) c(y)`. -/
def bockCocycle : (Bialgebra.counitAlgHom (ZMod 2) GrpAlg2).CobarCochain 2 :=
  (MultilinearMap.mkPiAlgebra (ZMod 2) (Fin 2) (ZMod 2)).compLinearMap
    fun _ => oddCoeff ∘ₗ (AlgHom.augmentationIdeal ε₂).subtype

/-- Instance (Remark 2.2.9): the transgression cocycle of the Bockstein extension
`𝔽₂[ℤ/2] → 𝔽₂[ℤ/4] → 𝔽₂[ℤ/2]` for the generator `λ` of `Ext^1`.
Catalogue: ht-con-explicit-cocycle-description-of-the-map. -/
def bocksteinTransgression :
    HopfAlgebra.TransgressionCocycle bockIncl bockProj bockLambda where
  extension := bockExtension
  extension_comp := by
    ext y
    simp [bockExtension, bockLambda, BialgHom.augmentationIdealMap, highBit_bockIncl]
  extension_mul x y := by
    have hx := (AlgHom.mem_augmentationIdeal _).mp x.2
    have hy := (AlgHom.mem_augmentationIdeal _).mp y.2
    simp [bockExtension, BialgHom.augmentationIdealMap, AlgHom.augmentationIdealMul,
      highBit_mul_bockIncl, hx, hy]
  cocycle := bockCocycle
  cocycle_comp := by
    ext a
    rw [cobarDifferential_one_apply]
    have h0 := (AlgHom.mem_augmentationIdeal _).mp (a 0).2
    have h1 := (AlgHom.mem_augmentationIdeal _).mp (a 1).2
    simp [bockExtension, bockCocycle, BialgHom.augmentationIdealMap,
      AlgHom.augmentationIdealMul, highBit_mul, h0, h1]

/-- `u - 1`, the generator of the augmentation ideal of `𝔽₂[ℤ/2]`. -/
def genAug : AlgHom.augmentationIdeal ε₂ :=
  ⟨AddMonoidAlgebra.single 1 1 - AddMonoidAlgebra.single 0 1, by
    rw [AlgHom.mem_augmentationIdeal, map_sub, Bialgebra.counitAlgHom_apply,
      Bialgebra.counitAlgHom_apply, AddMonoidAlgebra.counit_single,
      AddMonoidAlgebra.counit_single, sub_self]⟩

/-- Non-example: `(id, id)` on `𝔽₂[ℤ/2]` is not a short exact sequence of Hopf algebras:
`ker id = 0`, while the ideal generated by `id(m_{A'})` is `m_A ∋ u - 1 ≠ 0`.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem not_isShortExact_id_id :
    ¬ HopfAlgebra.IsShortExact (BialgHom.id (ZMod 2) GrpAlg2) (BialgHom.id (ZMod 2) GrpAlg2) := by
  intro h
  have hmem : (genAug : GrpAlg2) ∈ RingHom.ker (BialgHom.id (ZMod 2) GrpAlg2) := by
    rw [h.ker_eq_map]
    exact Ideal.mem_map_of_mem _ genAug.2
  have h0 : (genAug : GrpAlg2) = 0 := RingHom.mem_ker.mp hmem
  have h1 : oddCoeff (genAug : GrpAlg2) = 1 := by simp [genAug, oddCoeff_single]
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- Non-degeneracy: `λ(u - 1) = 1`, so `λ ≠ 0`.
Catalogue: ht-con-explicit-cocycle-description-of-the-map. -/
theorem bockLambda_apply : bockLambda ![genAug] = 1 := by
  simp [bockLambda, genAug, oddCoeff_single]

/-- Non-degeneracy: the Bockstein cocycle has `μ̄(u - 1, u - 1) = 1`, so `μ̄ ≠ 0`.
Catalogue: ht-con-explicit-cocycle-description-of-the-map. -/
theorem bocksteinTransgression_cocycle_apply :
    bocksteinTransgression.cocycle ![genAug, genAug] = 1 := by
  simp [bocksteinTransgression, bockCocycle, genAug, oddCoeff_single]

/-- Non-degeneracy: the comparison sends the Bockstein cocycle `λ` of `𝔽₂[ℤ/2]` to a nonzero class
of `Ext^1_{𝔽₂[ℤ/2]}`.
Catalogue: ht-con-cobar-complex-2. -/
theorem cobarCocycleToExtOne_bockLambda_ne_zero :
    (Bialgebra.counitAlgHom (ZMod 2) GrpAlg2).cobarCocycleToExtOne ⟨bockLambda, by
      rw [LinearMap.mem_ker]
      ext a
      rw [cobarDifferential_one_apply, zero_apply]
      exact TransgressionCocycle.apply_mul_eq_zero bocksteinTransgression (a 0) (a 1)⟩ ≠ 0 := by
  rw [Ne, cobarCocycleToExtOne_eq_zero_iff]
  intro h
  have h1 := congrArg (fun l : LinearMap.ker
    ((Bialgebra.counitAlgHom (ZMod 2) GrpAlg2).cobarDifferential 1) => l.1 ![genAug]) h
  simp only [bockLambda_apply] at h1
  exact one_ne_zero h1

/-- `(u - 1)^2 = 0` in `𝔽₂[ℤ/2]`, so `m_A^2 = 0`. -/
lemma genAug_mul_genAug : (ε₂).augmentationIdealMul genAug genAug = 0 := by
  have hu : (AddMonoidAlgebra.single 1 1 * AddMonoidAlgebra.single 1 1 : GrpAlg2) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    rfl
  have h2 : (2 : GrpAlg2) = 0 := by
    rw [show (2 : GrpAlg2) = algebraMap (ZMod 2) GrpAlg2 2 from (map_ofNat _ 2).symm,
      show (2 : ZMod 2) = 0 from rfl, map_zero]
  apply Subtype.ext
  change (AddMonoidAlgebra.single 1 1 - AddMonoidAlgebra.single 0 1) *
    (AddMonoidAlgebra.single 1 1 - AddMonoidAlgebra.single 0 1) = (0 : GrpAlg2)
  rw [← AddMonoidAlgebra.one_def]
  linear_combination hu + (1 - AddMonoidAlgebra.single 1 1) * h2

/-- The reduction `π : 𝔽₂[ℤ/4] → 𝔽₂[ℤ/2]` is surjective. -/
lemma bockProj_surjective : Function.Surjective bockProj := by
  intro y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add y y' hy hy' =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hy'
    exact ⟨x + x', map_add _ _ _⟩
  | single a r =>
    refine ⟨AddMonoidAlgebra.single (a.val : ZMod 4) r, ?_⟩
    rw [bockProj, AddMonoidAlgebra.mapDomainBialgHom_single]
    congr 1
    fin_cases a <;> rfl

/-- Non-degeneracy: the comparison sends the Bockstein cocycle `μ̄(x, y) = c(x) c(y)` of
`𝔽₂[ℤ/2]` to a nonzero class of `Ext^2_{𝔽₂[ℤ/2]}`: every coboundary `dλ` vanishes at
`(u - 1, u - 1)`, as `(u - 1)^2 = 0`, while `μ̄(u - 1, u - 1) = 1`.
Catalogue: ht-con-cobar-complex-2. -/
theorem cobarCocycleToExtTwo_bockCocycle_ne_zero :
    (Bialgebra.counitAlgHom (ZMod 2) GrpAlg2).cobarCocycleToExtTwo ⟨bockCocycle,
      TransgressionCocycle.cobarDifferential_cocycle bocksteinTransgression
        bockProj_surjective⟩ ≠ 0 := by
  rw [Ne, cobarCocycleToExtTwo_eq_zero_iff]
  rintro ⟨l, hl⟩
  have h1 := congrArg (fun μ : (Bialgebra.counitAlgHom (ZMod 2) GrpAlg2).CobarCochain 2 =>
    μ ![genAug, genAug]) hl
  simp only [cobarDifferential_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    genAug_mul_genAug] at h1
  have h0 : l ![0] = 0 := l.map_coord_zero (0 : Fin 1) rfl
  rw [h0] at h1
  have h2 := bocksteinTransgression_cocycle_apply
  change bockCocycle ![genAug, genAug] = 1 at h2
  rw [← h1] at h2
  exact zero_ne_one h2

end Bockstein

end HopfAlgebra.CohomologySanity

namespace HopfAlgebra.CohomologySanity.LHSModel

section Shift

variable {κ : Type} [Field κ] {A : Type} [Ring A] [Algebra κ A] (ε : A →ₐ[κ] κ)
  {P : ModuleCat.{0} A} [Projective P] (f : ε.augmentationModule ⟶ P)
  (g : P ⟶ ε.augmentationModule) (w : f ≫ g = 0)
  (hS : (ShortComplex.mk f g w).ShortExact)

/-- The connecting map `Ext^n_A(κ, κ) → Ext^{n+1}_A(κ, κ)` of `0 → κ → P → κ → 0`. -/
def shiftMap (n : ℕ) : ε.AugmentedExt n →ₗ[κ] ε.AugmentedExt (n + 1) :=
  Ext.precompOfLinear hS.extClass κ ε.augmentationModule (Nat.add_comm 1 n)

include hS in
omit [Projective P] in
lemma shiftMap_apply (n : ℕ) (x : ε.AugmentedExt n) :
    shiftMap ε f g w hS n x = hS.extClass.comp x (Nat.add_comm 1 n) := rfl

include hS in
lemma shiftMap_surjective (n : ℕ) : Function.Surjective (shiftMap ε f g w hS n) := by
  intro y
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ hS ε.augmentationModule y
    (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n)
  exact ⟨x, hx⟩

include hS in
lemma shiftMap_injective (hz : ∀ φ : P ⟶ ε.augmentationModule, f ≫ φ = 0) (n : ℕ) :
    Function.Injective (shiftMap ε f g w hS n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS ε.augmentationModule x
    (Nat.add_comm 1 n) hx
  cases n with
  | zero =>
    obtain ⟨φ, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    change (Ext.mk₀ f).comp (Ext.mk₀ φ) _ = 0
    rw [Ext.mk₀_comp_mk₀, hz, Ext.mk₀_zero]
  | succ m => rw [Ext.eq_zero_of_projective y, Ext.comp_zero]

/-- Dimension shifting: `Ext^n_A(κ, κ) ≅ κ` in every degree `n`. -/
def augmentedExtEquiv (hz : ∀ φ : P ⟶ ε.augmentationModule, f ≫ φ = 0) :
    (n : ℕ) → ε.AugmentedExt n ≃ₗ[κ] κ
  | 0 => (LinearEquiv.ofBijective (LinearMap.toSpanSingleton κ _ ε.augmentedExtOne)
      (HopfAlgebra.CohomologySanity.bijective_smul_augmentedExtOne ε)).symm
  | n + 1 => (LinearEquiv.ofBijective (shiftMap ε f g w hS n)
      ⟨shiftMap_injective ε f g w hS hz n, shiftMap_surjective ε f g w hS n⟩).symm.trans
      (augmentedExtEquiv hz n)

end Shift

/-- The field `𝔽₂`. -/
abbrev 𝕜 := ZMod 2
/-- The group algebra `𝔽₂[ℤ/2]`. -/
abbrev Alg2 := AddMonoidAlgebra 𝕜 (ZMod 2)
/-- The group algebra `𝔽₂[ℤ/3]`. -/
abbrev Alg3 := AddMonoidAlgebra 𝕜 (ZMod 3)
/-- The group algebra `𝔽₂[ℤ/2 × ℤ/3]`. -/
abbrev Alg6 := AddMonoidAlgebra 𝕜 (ZMod 2 × ZMod 3)

/-- The Hopf inclusion `𝔽₂[ℤ/2] → 𝔽₂[ℤ/2 × ℤ/3]`, induced by `inl`. -/
def incl : Alg2 →ₐc[𝕜] Alg6 := AddMonoidAlgebra.mapDomainBialgHom 𝕜 (AddMonoidHom.inl _ _)
/-- The Hopf quotient `𝔽₂[ℤ/2 × ℤ/3] → 𝔽₂[ℤ/3]`, induced by `snd`. -/
def proj : Alg6 →ₐc[𝕜] Alg3 := AddMonoidAlgebra.mapDomainBialgHom 𝕜 (AddMonoidHom.snd _ _)
/-- The retraction `𝔽₂[ℤ/2 × ℤ/3] → 𝔽₂[ℤ/2]`, induced by `fst`. -/
def rho : Alg6 →ₐc[𝕜] Alg2 := AddMonoidAlgebra.mapDomainBialgHom 𝕜 (AddMonoidHom.fst _ _)

open AddMonoidAlgebra

lemma counit_single' {G : Type} [AddCommGroup G] (x : G) (c : 𝕜) :
    Bialgebra.counitAlgHom 𝕜 (AddMonoidAlgebra 𝕜 G) (single x c) = c := by
  simp

/-- The norm element `Σ_h h` of a finite group algebra. -/
def normElt (G : Type) [AddCommGroup G] [Fintype G] : AddMonoidAlgebra 𝕜 G :=
  ∑ h : G, single h 1

lemma single_mul_normElt {G : Type} [AddCommGroup G] [Fintype G] (x : G) (c : 𝕜) :
    single x c * normElt G = c • normElt G := by
  simp only [normElt, Finset.mul_sum, single_mul_single, mul_one, Finset.smul_sum,
    smul_single, smul_eq_mul, mul_one]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

lemma mul_normElt {G : Type} [AddCommGroup G] [Fintype G] (b : AddMonoidAlgebra 𝕜 G) :
    b * normElt G = Bialgebra.counitAlgHom 𝕜 _ b • normElt G := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  | single x c => rw [single_mul_normElt, counit_single']

lemma counit_normElt (G : Type) [AddCommGroup G] [Fintype G] :
    Bialgebra.counitAlgHom 𝕜 _ (normElt G) = (Fintype.card G : 𝕜) := by
  simp [normElt]

lemma counit_eq_sum {G : Type} [AddCommGroup G] [Fintype G] (b : AddMonoidAlgebra 𝕜 G) :
    Bialgebra.counitAlgHom 𝕜 _ b = ∑ g, b.coeff g := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, ← Finset.sum_add_distrib]; rfl
  | single x c => simp

lemma normElt_coeff {G : Type} [AddCommGroup G] [Fintype G] (g : G) :
    (normElt G).coeff g = 1 := by
  classical
  simp [normElt, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma univ_zmod_two : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma eq_smul_normElt_of_counit_eq_zero (b : Alg2)
    (h : Bialgebra.counitAlgHom 𝕜 _ b = 0) : b = b.coeff 0 • normElt (ZMod 2) := by
  rw [counit_eq_sum, univ_zmod_two, Finset.sum_pair (by decide)] at h
  have h2 : (2 : 𝕜) = 0 := rfl
  have h1 : b.coeff 1 = b.coeff 0 := by
    linear_combination (exp := 1) h + (-b.coeff 0) * h2
  ext g
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, normElt_coeff, smul_eq_mul, mul_one]
  fin_cases g
  · rfl
  · exact h1

section Periodic

variable {A : Type} [CommRing A] [Algebra 𝕜 A] (ε : A →ₐ[𝕜] 𝕜) (ρ : A →ₐ[𝕜] Alg2)
  (hε : ∀ a, ε a = Bialgebra.counitAlgHom 𝕜 Alg2 (ρ a))

/-- `𝕜[ℤ/2]`, as an `A`-module through `ρ`. -/
abbrev regMod : ModuleCat.{0} A :=
  (ModuleCat.restrictScalars ρ.toRingHom).obj (ModuleCat.of Alg2 Alg2)

/-- `κ → 𝕜[ℤ/2]`, `c ↦ c (1 + t)`. -/
def normMap : ε.augmentationModule ⟶ regMod ρ :=
  ModuleCat.ofHom (X := ε.augmentationModule) (Y := regMod ρ)
    { toFun := fun c : 𝕜 => (c • normElt (ZMod 2) : Alg2)
      map_add' := fun (x y : 𝕜) => by
        change ((x + y) • normElt (ZMod 2) : Alg2) = x • normElt (ZMod 2) + y • normElt (ZMod 2)
        exact add_smul x y _
      map_smul' := fun a (c : 𝕜) => by
        change (ε a * c) • normElt (ZMod 2) = ρ a * (c • normElt (ZMod 2))
        rw [mul_smul_comm, mul_normElt, hε, smul_smul, mul_comm] }

/-- The augmentation `𝕜[ℤ/2] → κ`. -/
def augMap : regMod ρ ⟶ ε.augmentationModule :=
  ModuleCat.ofHom (X := regMod ρ) (Y := ε.augmentationModule)
    { toFun := fun b : Alg2 => (Bialgebra.counitAlgHom 𝕜 Alg2 b : 𝕜)
      map_add' := fun (x y : Alg2) => by
        change Bialgebra.counitAlgHom 𝕜 Alg2 (x + y) = Bialgebra.counitAlgHom 𝕜 Alg2 x +
          Bialgebra.counitAlgHom 𝕜 Alg2 y
        exact map_add _ x y
      map_smul' := fun a (b : Alg2) => by
        change Bialgebra.counitAlgHom 𝕜 Alg2 (ρ a * b) = ε a * Bialgebra.counitAlgHom 𝕜 Alg2 b
        rw [map_mul, hε] }

lemma normMap_augMap : normMap ε ρ hε ≫ augMap ε ρ hε = 0 := by
  ext c
  change Bialgebra.counitAlgHom 𝕜 Alg2 ((show 𝕜 from c) • normElt (ZMod 2)) = (0 : 𝕜)
  rw [map_smul, counit_normElt, ZMod.card, ZMod.natCast_self, smul_zero]

lemma shortExact_periodic :
    (ShortComplex.mk _ _ (normMap_augMap ε ρ hε)).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro b hb
    exact ⟨(show Alg2 from b).coeff 0, (eq_smul_normElt_of_counit_eq_zero b hb).symm⟩
  · rw [ModuleCat.mono_iff_injective]
    rintro (c : 𝕜) (d : 𝕜) h
    have h' : (c • normElt (ZMod 2) : Alg2).coeff 0 = (d • normElt (ZMod 2) : Alg2).coeff 0 :=
      congrArg (fun b : Alg2 => b.coeff 0) h
    have h'' : c = d := by simpa [normElt_coeff] using h'
    exact h''
  · rw [ModuleCat.epi_iff_surjective]
    intro c
    exact ⟨(single 0 c : Alg2), counit_single' 0 c⟩

lemma normMap_comp_eq_zero (hρ : Function.Surjective ρ)
    (φ : regMod ρ ⟶ ε.augmentationModule) : normMap ε ρ hε ≫ φ = 0 := by
  ext (c : 𝕜)
  obtain ⟨a, ha⟩ := hρ (c • normElt (ZMod 2))
  have h1 : (normMap ε ρ hε).hom c = a • (show regMod ρ from (1 : Alg2)) := by
    change (c • normElt (ZMod 2) : Alg2) = ρ a * 1
    rw [mul_one, ha]
  change φ.hom ((normMap ε ρ hε).hom c) = (0 : 𝕜)
  rw [h1, map_smul]
  change ε a * (show 𝕜 from φ.hom (show regMod ρ from (1 : Alg2))) = 0
  rw [hε, ha, map_smul, counit_normElt, ZMod.card, ZMod.natCast_self, smul_zero, zero_mul]

/-- `𝕜[ℤ/2]` is a projective `A`-module once `ρ` has an `A`-linear section. -/
lemma projective_regMod (σ : Alg2 →+ A) (hσ : ∀ a b, σ (ρ a * b) = a * σ b)
    (hρσ : ∀ b, ρ (σ b) = b) : Projective (regMod ρ) := by
  let i : (regMod ρ : Type) →ₗ[A] A :=
    { toFun := fun b : Alg2 => σ b
      map_add' := fun (x y : Alg2) => σ.map_add x y
      map_smul' := fun a (b : Alg2) => hσ a b }
  let r : A →ₗ[A] (regMod ρ : Type) :=
    { toFun := fun a => (show regMod ρ from ρ a)
      map_add' := fun x y => map_add ρ x y
      map_smul' := fun a x => map_mul ρ a x }
  have : Module.Projective A (regMod ρ : Type) :=
    Module.Projective.of_split i r (LinearMap.ext fun (b : Alg2) => hρσ b)
  exact ModuleCat.projective_of_categoryTheory_projective _

end Periodic

/-- `Σ_{h ∈ ℤ/3} (0, h)`, the norm element of the `ℤ/3` factor. -/
def norm3 : Alg6 := ∑ h : ZMod 3, single ((0 : ZMod 2), h) 1

lemma incl_single (x : ZMod 2) (c : 𝕜) : incl (single x c) = single (x, 0) c := by
  simp [incl]

lemma rho_single (g : ZMod 2 × ZMod 3) (c : 𝕜) : rho (single g c) = single g.1 c := by
  simp [rho]

lemma rho_incl (b : Alg2) : rho (incl b) = b := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single x c => rw [incl_single, rho_single]

lemma single_mul_norm3 (g : ZMod 2 × ZMod 3) (c : 𝕜) :
    single g c * norm3 = ∑ h : ZMod 3, single (g.1, h) c := by
  simp only [norm3, Finset.mul_sum, single_mul_single, mul_one]
  exact Fintype.sum_equiv (Equiv.addLeft g.2) _ _
    (fun h => by rw [show g + (0, h) = (g.1, g.2 + h) from Prod.ext (add_zero _) rfl]; rfl)

lemma incl_rho_mul_norm3 (a : Alg6) : incl (rho a) * norm3 = a * norm3 := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | single g c => rw [rho_single, incl_single, single_mul_norm3, single_mul_norm3]

lemma rho_norm3 : rho norm3 = 1 := by
  simp only [norm3, map_sum, rho_single, Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [AddMonoidAlgebra.smul_single]
  rfl

lemma projective_regMod_six :
    Projective (regMod (rho : Alg6 →ₐ[𝕜] Alg2)) :=
  projective_regMod (rho : Alg6 →ₐ[𝕜] Alg2)
    ((AddMonoidHom.mulRight norm3).comp (incl : Alg2 →+ Alg6))
    (fun a b => by
      change incl (rho a * b) * norm3 = a * (incl b * norm3)
      rw [map_mul, mul_right_comm, incl_rho_mul_norm3, mul_assoc, mul_comm norm3])
    (fun b => by
      change rho (incl b * norm3) = b
      rw [map_mul, rho_incl, rho_norm3, mul_one])

/-- `Ext^n_{𝕜[ℤ/2]}(κ, κ) ≅ κ` for every `n`. -/
def ext2Equiv (n : ℕ) : (Bialgebra.counitAlgHom 𝕜 Alg2).AugmentedExt n ≃ₗ[𝕜] 𝕜 :=
  haveI := projective_regMod (AlgHom.id 𝕜 Alg2) (AddMonoidHom.id _) (fun _ _ => rfl)
    (fun _ => rfl)
  augmentedExtEquiv _ _ _ _ (shortExact_periodic _ (AlgHom.id 𝕜 Alg2) (fun _ => rfl))
    (normMap_comp_eq_zero _ _ _ Function.surjective_id) n

lemma counit_rho (a : Alg6) :
    Bialgebra.counitAlgHom 𝕜 Alg6 a = Bialgebra.counitAlgHom 𝕜 Alg2 (rho a) :=
  (CoalgHomClass.counit_comp_apply rho a).symm

/-- `Ext^n_{𝕜[ℤ/2 × ℤ/3]}(κ, κ) ≅ κ` for every `n`. -/
def ext6Equiv (n : ℕ) : (Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt n ≃ₗ[𝕜] 𝕜 :=
  haveI := projective_regMod_six
  augmentedExtEquiv _ _ _ _ (shortExact_periodic _ (rho : Alg6 →ₐ[𝕜] Alg2) counit_rho)
    (normMap_comp_eq_zero _ _ _ fun b => ⟨incl b, rho_incl b⟩) n

/-- `κ` is a projective `𝕜[ℤ/3]`-module (`3` is invertible in `κ`). -/
instance projective_aug3 : Projective (Bialgebra.counitAlgHom 𝕜 Alg3).augmentationModule := by
  let ε := Bialgebra.counitAlgHom 𝕜 Alg3
  let i : (ε.augmentationModule : Type) →ₗ[Alg3] Alg3 :=
    { toFun := fun c : 𝕜 => (c • normElt (ZMod 3) : Alg3)
      map_add' := fun (x y : 𝕜) => add_smul x y _
      map_smul' := fun a (c : 𝕜) => by
        change (ε a * c) • normElt (ZMod 3) = a * (c • normElt (ZMod 3))
        rw [mul_smul_comm, mul_normElt, smul_smul, mul_comm] }
  let r : Alg3 →ₗ[Alg3] (ε.augmentationModule : Type) :=
    { toFun := fun a => (show ε.augmentationModule from ε a)
      map_add' := fun x y => map_add ε x y
      map_smul' := fun a x => map_mul ε a x }
  have : Module.Projective Alg3 (ε.augmentationModule : Type) :=
    Module.Projective.of_split i r (LinearMap.ext fun (c : 𝕜) => by
      change ε (c • normElt (ZMod 3)) = c
      rw [map_smul, counit_normElt, ZMod.card]
      change c * 1 = c
      rw [mul_one])
  exact ModuleCat.projective_of_categoryTheory_projective _

/-- `κ` viewed as a trivial `𝕜[ℤ/3]`-module structure on a `κ`-vector space `V`. -/
abbrev trivMod (V : Type) [AddCommGroup V] [Module 𝕜 V] : ModuleCat.{0} Alg3 :=
  (ModuleCat.restrictScalars (Bialgebra.counitAlgHom 𝕜 Alg3).toRingHom).obj (ModuleCat.of 𝕜 V)

/-- `Hom_{𝕜[ℤ/3]}(κ, V) ≅ V` for a trivial module `V`. -/
def homAugEquiv (V : Type) [AddCommGroup V] [Module 𝕜 V] :
    ((Bialgebra.counitAlgHom 𝕜 Alg3).augmentationModule ⟶ trivMod V) ≃ₗ[𝕜] V where
  toFun φ := φ.hom (1 : 𝕜)
  invFun v := ModuleCat.ofHom (X := (Bialgebra.counitAlgHom 𝕜 Alg3).augmentationModule)
    (Y := trivMod V)
    { toFun := fun c : 𝕜 => (c • v : V)
      map_add' := fun (x y : 𝕜) => add_smul x y v
      map_smul' := fun a (c : 𝕜) => by
        change (Bialgebra.counitAlgHom 𝕜 Alg3 a * c) • v =
          Bialgebra.counitAlgHom 𝕜 Alg3 a • c • v
        rw [mul_smul] }
  map_add' φ ψ := rfl
  map_smul' c φ := by
    change Bialgebra.counitAlgHom 𝕜 Alg3 (algebraMap 𝕜 Alg3 c) • (id (φ.hom (1 : 𝕜)) : V) =
      c • (id (φ.hom (1 : 𝕜)) : V)
    simp
  left_inv φ := by
    ext (c : 𝕜)
    change c • φ.hom (1 : 𝕜) =
      φ.hom c
    have : φ.hom c = φ.hom (algebraMap 𝕜 Alg3 c •
        (id (1 : 𝕜) : (Bialgebra.counitAlgHom 𝕜 Alg3).augmentationModule)) := by
      congr 1
      change c = Bialgebra.counitAlgHom 𝕜 Alg3 (algebraMap 𝕜 Alg3 c) * 1
      simp
    rw [this, map_smul]
    change c • (id (φ.hom (1 : 𝕜)) : V) =
      Bialgebra.counitAlgHom 𝕜 Alg3 (algebraMap 𝕜 Alg3 c) • (id (φ.hom (1 : 𝕜)) : V)
    simp
  right_inv v := one_smul 𝕜 v

/-- The `E₂` term `Ext^s_{𝕜[ℤ/3]}(κ, Ext^t_{𝕜[ℤ/2]}(κ, κ))`. -/
abbrev E2 (s t : ℕ) : Type :=
  Ext.{0} (Bialgebra.counitAlgHom 𝕜 Alg3).augmentationModule
    (trivMod ((Bialgebra.counitAlgHom 𝕜 Alg2).AugmentedExt t)) s

lemma subsingleton_E2 (s t : ℕ) : Subsingleton (E2 (s + 1) t) :=
  Ext.subsingleton_of_projective _ _ s

/-- `E₂^{0,t} ≅ Ext^t_{𝕜[ℤ/2]}(κ, κ)`. -/
def e2ZeroEquiv (t : ℕ) : (Bialgebra.counitAlgHom 𝕜 Alg2).AugmentedExt t ≃ₗ[𝕜] E2 0 t :=
  (homAugEquiv _).symm.trans (Ext.linearEquiv₀ (R := 𝕜)).symm

/-- The `r`-th page: `E_r^{s,t} = E_2^{s,t}`, all differentials zero (they are forced to vanish:
`E_2^{s,t} = 0` for `s > 0` and `d_r` raises `s` by `r ≥ 2`). -/
def page (r : ℤ) :
    HomologicalComplex (ModuleCat.{0} 𝕜) (ComplexShape.spectralSequenceNat ⟨r, 1 - r⟩) where
  X pq := ModuleCat.of 𝕜 (E2 pq.1 pq.2)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

/-- The Lyndon–Hochschild–Serre spectral sequence of `𝕜[ℤ/2] → 𝕜[ℤ/2 × ℤ/3] → 𝕜[ℤ/3]`. -/
def lhsPages : E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} 𝕜) where
  page r _ := page r
  iso r _ pq _ _ :=
    ((page r).isoHomologyπ _ pq rfl rfl).symm ≪≫ (page r).iCyclesIso pq _ rfl rfl

/-- The filtration of the abutment: everything in filtration degree `0`. -/
def filt (V : Type) [AddCommGroup V] [Module 𝕜 V] : ℕ → Submodule 𝕜 V
  | 0 => ⊤
  | _ + 1 => ⊥

lemma antitone_filt (V : Type) [AddCommGroup V] [Module 𝕜 V] : Antitone (filt V) := by
  intro a b hab
  cases b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact le_rfl
  | succ b => exact bot_le

lemma comap_subtype_bot {V : Type} [AddCommGroup V] [Module 𝕜 V] (p : Submodule 𝕜 V) :
    (⊥ : Submodule 𝕜 V).comap p.subtype = ⊥ := by
  simp

/-- `E_∞` in column `0`: `F^0 Ext^t_A / F^1 Ext^t_A = Ext^t_A ≅ κ ≅ Ext^t_{A'} ≅ E^{0,t}`. -/
def eInftyZero (t : ℕ) :
    (↥(filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + t)) 0) ⧸
      (filt _ 1).comap (filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + t)) 0).subtype)
      ≃ₗ[𝕜] E2 0 t :=
  (Submodule.quotEquivOfEqBot _ (comap_subtype_bot _)).trans <|
    Submodule.topEquiv.trans <| (ext6Equiv (0 + t)).trans <|
      (ext2Equiv t).symm.trans (e2ZeroEquiv t)

section ShortExact

open TensorProduct

/-- The section `𝕜[ℤ/3] → 𝕜[ℤ/2 × ℤ/3]` of `proj`. -/
def sec3 : Alg3 →ₐc[𝕜] Alg6 := AddMonoidAlgebra.mapDomainBialgHom 𝕜 (AddMonoidHom.inr _ _)

lemma proj_single (g : ZMod 2 × ZMod 3) (c : 𝕜) : proj (single g c) = single g.2 c := by
  simp [proj]

lemma sec3_single (h : ZMod 3) (c : 𝕜) : sec3 (single h c) = single (0, h) c := by
  simp [sec3]

lemma proj_sec3 (y : Alg3) : proj (sec3 y) = y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single h c => rw [sec3_single, proj_single]

lemma proj_incl (y : Alg2) : proj (incl y) = Bialgebra.counitAlgHom 𝕜 Alg2 y • (1 : Alg3) := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]
  | single x c =>
    rw [incl_single, proj_single, counit_single', AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma lTensor_comul_single (g : ZMod 2 × ZMod 3) (c : 𝕜) :
    (proj : Alg6 →ₗ[𝕜] Alg3).lTensor Alg6 (Coalgebra.comul (single g c)) =
      single g 1 ⊗ₜ[𝕜] single g.2 c := by
  simp [proj]

lemma lTensor_comul_incl (y : Alg2) :
    (proj : Alg6 →ₗ[𝕜] Alg3).lTensor Alg6 (Coalgebra.comul (incl y)) = incl y ⊗ₜ[𝕜] 1 := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
  | single x c =>
    rw [incl_single, lTensor_comul_single, AddMonoidAlgebra.one_def,
      ← mul_one c, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single, ← AddMonoidAlgebra.smul_single,
      tmul_smul, smul_tmul']

/-- The functional `u ⊗ v ↦ u_g v_k` on `𝕜[ℤ/2 × ℤ/3] ⊗ 𝕜[ℤ/3]`. -/
def coeffPair (g : ZMod 2 × ZMod 3) (k : ZMod 3) : Alg6 ⊗[𝕜] Alg3 →ₗ[𝕜] 𝕜 :=
  TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂
    ((Finsupp.lapply g).comp (AddMonoidAlgebra.coeffLinearEquiv 𝕜).toLinearMap)
    ((Finsupp.lapply k).comp (AddMonoidAlgebra.coeffLinearEquiv 𝕜).toLinearMap))

lemma coeffPair_tmul (g : ZMod 2 × ZMod 3) (k : ZMod 3) (u : Alg6) (v : Alg3) :
    coeffPair g k (u ⊗ₜ v) = u.coeff g * v.coeff k := rfl

lemma coeffPair_lTensor_comul (g : ZMod 2 × ZMod 3) (b : Alg6) :
    coeffPair g g.2 ((proj : Alg6 →ₗ[𝕜] Alg3).lTensor Alg6 (Coalgebra.comul b)) = b.coeff g := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; rfl
  | single g' c =>
    rw [lTensor_comul_single, coeffPair_tmul]
    by_cases h : g' = g
    · subst h; simp
    · simp [Finsupp.single_apply, h]

lemma sum_single_coeff (b : Alg6) : b = ∑ g, single g (b.coeff g) := by
  ext g
  simp

/-- The ideal of `𝕜[ℤ/2 × ℤ/3]` generated by `incl(m_{𝕜[ℤ/2]})`. -/
abbrev inclIdeal : Ideal Alg6 :=
  Ideal.map incl (RingHom.ker (Bialgebra.counitAlgHom 𝕜 Alg2))

lemma mk_incl_gen : Ideal.Quotient.mk inclIdeal (incl (single 1 1)) = 1 := by
  rw [← map_one (Ideal.Quotient.mk inclIdeal), Ideal.Quotient.eq, ← map_one incl, ← map_sub]
  refine Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ?_)
  rw [map_sub, map_one, counit_single', sub_self]

lemma mk_single (g : ZMod 2 × ZMod 3) (c : 𝕜) :
    Ideal.Quotient.mk inclIdeal (single g c) = Ideal.Quotient.mk inclIdeal (single (0, g.2) c) := by
  obtain ⟨a, h⟩ := g
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
  · rfl
  · have : (single ((1 : ZMod 2), h) c : Alg6) = incl (single 1 1) * single (0, h) c := by
      rw [incl_single, single_mul_single, one_mul]
      congr 1
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [this, map_mul, mk_incl_gen, one_mul]

lemma mk_eq_mk_sec3_proj (x : Alg6) :
    Ideal.Quotient.mk inclIdeal x = Ideal.Quotient.mk inclIdeal (sec3 (proj x)) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c => rw [proj_single, sec3_single, mk_single]

end ShortExact

end HopfAlgebra.CohomologySanity.LHSModel

namespace HopfAlgebra.CohomologySanity

section LHSInstance

open LHSModel AddMonoidAlgebra TensorProduct

/-- Instance: the short exact sequence of cocommutative Hopf algebras (group algebras over `𝔽₂`)
`𝔽₂[ℤ/2] → 𝔽₂[ℤ/2 × ℤ/3] → 𝔽₂[ℤ/3]`, induced by `inl` and `snd`; neither end is `κ`, and `i`, `π`
are not isomorphisms.
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
theorem isShortExact_prepWitness : HopfAlgebra.IsShortExact LHSModel.incl LHSModel.proj where
  injective := Function.LeftInverse.injective (g := rho) rho_incl
  surjective y := ⟨sec3 y, proj_sec3 y⟩
  range_eq_hopfKernel := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact BialgHom.mem_hopfKernel.2 (lTensor_comul_incl y)
    · intro b hb
      have hb' := BialgHom.mem_hopfKernel.1 hb
      have hz : ∀ g : ZMod 2 × ZMod 3, g.2 ≠ 0 → b.coeff g = 0 := by
        intro g hg
        have := congrArg (coeffPair g g.2) hb'
        rw [coeffPair_lTensor_comul, coeffPair_tmul, AddMonoidAlgebra.one_def] at this
        simpa [Finsupp.single_apply, Ne.symm hg] using this
      rw [sum_single_coeff b]
      refine Submodule.sum_mem _ fun g _ => ?_
      by_cases hg : g.2 = 0
      · refine ⟨single g.1 (b.coeff g), ?_⟩
        change incl (single g.1 (b.coeff g)) = _
        rw [incl_single, ← hg]
      · rw [hz g hg, AddMonoidAlgebra.single_zero]
        exact Submodule.zero_mem _
  ker_eq_map := by
    apply le_antisymm
    · intro x hx
      rw [← Ideal.Quotient.eq_zero_iff_mem, mk_eq_mk_sec3_proj, (RingHom.mem_ker).1 hx, map_zero,
        map_zero]
    · rw [Ideal.map_le_iff_le_comap]
      intro y hy
      change proj (incl y) = 0
      rw [proj_incl, (RingHom.mem_ker).1 hy, zero_smul]

end LHSInstance

end HopfAlgebra.CohomologySanity

namespace HopfAlgebra.CohomologySanity.LHSModel

open AddMonoidAlgebra

/-- The abutment is nonzero in every degree: `Ext^n_{𝕜[ℤ/2 × ℤ/3]}(κ, κ) ≅ κ`. -/
theorem nontrivial_abutment (n : ℕ) :
    Nontrivial ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt n) :=
  (ext6Equiv n).symm.injective.nontrivial

/-- `E_2^{0,t} ≅ κ` is nonzero for every `t`. -/
theorem nontrivial_E2_zero (t : ℕ) : Nontrivial (E2 0 t) :=
  ((ext2Equiv t).symm.trans (e2ZeroEquiv t)).injective.nontrivial

section Restriction

/-- The restriction functor along `incl`, from `𝕜[ℤ/2 × ℤ/3]`-modules to `𝕜[ℤ/2]`-modules. -/
abbrev resF : ModuleCat.{0} Alg6 ⥤ ModuleCat.{0} Alg2 :=
  ModuleCat.restrictScalars (incl : Alg2 →+* Alg6)

/-- `κ ≅ incl^* κ`, the identification used by `BialgHom.augmentedExtComap incl`. -/
def augIso : (Bialgebra.counitAlgHom 𝕜 Alg2).augmentationModule ≅
    resF.obj (Bialgebra.counitAlgHom 𝕜 Alg6).augmentationModule :=
  ModuleCat.restrictScalarsComp'App (incl : Alg2 →+* Alg6)
    (Bialgebra.counitAlgHom 𝕜 Alg6).toRingHom (Bialgebra.counitAlgHom 𝕜 Alg2).toRingHom
    (RingHom.ext fun x => (CoalgHomClass.counit_comp_apply incl x).symm) (ModuleCat.of 𝕜 𝕜)

lemma res_eq {n : ℕ} (y : (Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt n) :
    incl.augmentedExtComap y = (Ext.mk₀ augIso.hom).comp
      ((y.mapExactFunctor resF).comp (Ext.mk₀ augIso.inv) (add_zero n)) (zero_add n) :=
  rfl

lemma augmentedExtComap_zero {B C : Type} [CommRing B] [CommRing C] [Bialgebra 𝕜 B]
    [Bialgebra 𝕜 C] (f : B →ₐc[𝕜] C) (n : ℕ) :
    f.augmentedExtComap (0 : (Bialgebra.counitAlgHom 𝕜 C).AugmentedExt n) = 0 := by
  simp [BialgHom.augmentedExtComap]

lemma augmentedExtComap_add {B C : Type} [CommRing B] [CommRing C] [Bialgebra 𝕜 B]
    [Bialgebra 𝕜 C] (f : B →ₐc[𝕜] C) {n : ℕ} (x y : (Bialgebra.counitAlgHom 𝕜 C).AugmentedExt n) :
    f.augmentedExtComap (x + y) = f.augmentedExtComap x + f.augmentedExtComap y := by
  simp [BialgHom.augmentedExtComap, Ext.add_comp, Ext.comp_add]

instance projective_reg2 : Projective (regMod (AlgHom.id 𝕜 Alg2)) :=
  projective_regMod (AlgHom.id 𝕜 Alg2) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl)

instance projective_reg6 : Projective (regMod (rho : Alg6 →ₐ[𝕜] Alg2)) :=
  projective_regMod_six

lemma hS2 : (ShortComplex.mk _ _ (normMap_augMap (Bialgebra.counitAlgHom 𝕜 Alg2)
    (AlgHom.id 𝕜 Alg2) (fun _ => rfl))).ShortExact :=
  shortExact_periodic _ _ _

lemma counit_rho' (a : Alg6) : Bialgebra.counitAlgHom 𝕜 Alg6 a =
    Bialgebra.counitAlgHom 𝕜 Alg2 ((rho : Alg6 →ₐ[𝕜] Alg2) a) :=
  counit_rho a

lemma hS6 : (ShortComplex.mk _ _ (normMap_augMap (Bialgebra.counitAlgHom 𝕜 Alg6)
    (rho : Alg6 →ₐ[𝕜] Alg2) counit_rho')).ShortExact :=
  shortExact_periodic _ _ _

/-- The periodic sequence of `𝕜[ℤ/2]` maps to the restriction of that of `𝕜[ℤ/2 × ℤ/3]`. -/
def cmpS : (ShortComplex.mk _ _ (normMap_augMap (Bialgebra.counitAlgHom 𝕜 Alg2)
    (AlgHom.id 𝕜 Alg2) (fun _ => rfl))) ⟶
    (ShortComplex.mk _ _ (normMap_augMap (Bialgebra.counitAlgHom 𝕜 Alg6)
      (rho : Alg6 →ₐ[𝕜] Alg2) counit_rho')).map resF where
  τ₁ := augIso.hom
  τ₂ := ModuleCat.ofHom (X := regMod (AlgHom.id 𝕜 Alg2))
    (Y := resF.obj (regMod (rho : Alg6 →ₐ[𝕜] Alg2)))
    { toFun := fun b : Alg2 => (b : Alg2)
      map_add' := fun _ _ => rfl
      map_smul' := fun a (b : Alg2) => by
        change a * b = rho (incl a) * b
        rw [rho_incl] }
  τ₃ := augIso.hom
  comm₁₂ := by ext; rfl
  comm₂₃ := by ext; rfl

/-- Dimension shifting over `𝕜[ℤ/2]`. -/
abbrev sh2 (n : ℕ) := shiftMap (Bialgebra.counitAlgHom 𝕜 Alg2) _ _ _ hS2 n

/-- Dimension shifting over `𝕜[ℤ/2 × ℤ/3]`. -/
abbrev sh6 (n : ℕ) := shiftMap (Bialgebra.counitAlgHom 𝕜 Alg6) _ _ _ hS6 n

lemma sh2_bijective (n : ℕ) : Function.Bijective (sh2 n) :=
  ⟨shiftMap_injective _ _ _ _ _ (normMap_comp_eq_zero _ _ _ Function.surjective_id) n,
    shiftMap_surjective _ _ _ _ _ n⟩

lemma sh6_bijective (n : ℕ) : Function.Bijective (sh6 n) :=
  ⟨shiftMap_injective _ _ _ _ _ (normMap_comp_eq_zero _ _ _ fun b => ⟨incl b, rho_incl b⟩) n,
    shiftMap_surjective _ _ _ _ _ n⟩

/-- Restriction along `incl` commutes with dimension shifting. -/
lemma res_sh6 (n : ℕ) (y : (Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt n) :
    incl.augmentedExtComap (sh6 n y) = sh2 n (incl.augmentedExtComap y) := by
  have nat := hS2.extClass_naturality (hS6.map_of_exact resF) cmpS
  have nat' : (Ext.mk₀ augIso.hom).comp (hS6.extClass.mapExactFunctor resF) (zero_add 1) =
      hS2.extClass.comp (Ext.mk₀ augIso.hom) (add_zero 1) :=
    (congrArg (fun z => (Ext.mk₀ augIso.hom).comp z (zero_add 1))
      (Ext.mapExactFunctor_extClass resF hS6)).trans nat.symm
  rw [res_eq, res_eq, shiftMap_apply, shiftMap_apply, Ext.mapExactFunctor_comp,
    Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_second_deg_zero, ← nat']
  exact (Ext.comp_assoc _ _ _ (zero_add 1) (Nat.add_comm 1 n) (by omega)).symm

lemma zmod2_cases (c : 𝕜) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Restriction `Ext^n_{𝕜[ℤ/2 × ℤ/3]}(κ, κ) → Ext^n_{𝕜[ℤ/2]}(κ, κ)` is bijective in every
degree. -/
lemma res_bijective : ∀ n : ℕ,
    Function.Bijective (fun y : (Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt n =>
      incl.augmentedExtComap y)
  | 0 => by
    have h6 := HopfAlgebra.CohomologySanity.bijective_smul_augmentedExtOne
      (Bialgebra.counitAlgHom 𝕜 Alg6)
    have h2 := HopfAlgebra.CohomologySanity.bijective_smul_augmentedExtOne
      (Bialgebra.counitAlgHom 𝕜 Alg2)
    rw [← Function.Bijective.of_comp_iff _ h6]
    convert h2 using 1
    funext c
    rcases zmod2_cases c with rfl | rfl
    · simp [augmentedExtComap_zero]
    · simp only [Function.comp_apply, one_smul]
      exact HopfAlgebra.CohomologySanity.augmentedExtComap_augmentedExtOne incl
  | n + 1 => by
    rw [← Function.Bijective.of_comp_iff _ (sh6_bijective n)]
    have h : (fun y : (Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (n + 1) =>
        incl.augmentedExtComap y) ∘ sh6 n = sh2 n ∘ fun y => incl.augmentedExtComap y :=
      funext (res_sh6 n)
    rw [h]
    exact (sh2_bijective n).comp (res_bijective n)

end Restriction

section Inhabitant

lemma e2ZeroEquiv_apply (t : ℕ) (v : (Bialgebra.counitAlgHom 𝕜 Alg2).AugmentedExt t) :
    e2ZeroEquiv t v = Ext.mk₀ ((ModuleCat.restrictScalars
      (Bialgebra.counitAlgHom 𝕜 Alg3).toRingHom).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton 𝕜 _ v))) :=
  rfl

lemma comp_mk₀_id_id {X Y : ModuleCat.{0} Alg6} {a c : ℕ} (z : Ext.{0} X Y a) (h : a + 0 = c)
    (h' : c + 0 = a) : (z.comp (Ext.mk₀ (𝟙 Y)) h).comp (Ext.mk₀ (𝟙 Y)) h' = z := by
  obtain rfl : c = a := by omega
  rw [Ext.comp_mk₀_id, Ext.comp_mk₀_id]

/-- `F^0 Ext^{0+t}_A / F^1 Ext^{0+t}_A = Ext^{0+t}_A`. -/
def qEquiv (t : ℕ) :
    (↥(filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + t)) 0) ⧸
      (filt _ 1).comap (filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + t)) 0).subtype)
      ≃ₗ[𝕜] (Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + t) :=
  (Submodule.quotEquivOfEqBot _ (comap_subtype_bot _)).trans Submodule.topEquiv

/-- The column-`0` map `F^0 Ext^t_A / F^1 Ext^t_A = Ext^t_A → Ext^t_{A'} ≅ E_2^{0,t}`:
restriction along `incl`. -/
def eInftyZeroHom (t : ℕ) :
    (↥(filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + t)) 0) ⧸
      (filt _ 1).comap (filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + t)) 0).subtype)
      →+ E2 0 t where
  toFun z := e2ZeroEquiv t (incl.augmentedExtComap
    ((qEquiv t z).comp
      (Ext.mk₀ (𝟙 _)) (by omega : 0 + t + 0 = t)))
  map_zero' := by rw [map_zero, Ext.zero_comp, augmentedExtComap_zero, map_zero]
  map_add' x y := by rw [map_add, Ext.add_comp, augmentedExtComap_add, map_add]

lemma eInftyZeroHom_bijective (t : ℕ) : Function.Bijective (eInftyZeroHom t) := by
  have hd : Function.Bijective fun z : (Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + t) =>
      z.comp (Ext.mk₀ (𝟙 _)) (by omega : 0 + t + 0 = t) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun w => w.comp (Ext.mk₀ (𝟙 _)) (by omega : t + 0 = 0 + t),
        fun z => comp_mk₀_id_id z _ _, fun w => comp_mk₀_id_id w _ _⟩
  exact (e2ZeroEquiv t).bijective.comp ((res_bijective t).comp
    (hd.comp (qEquiv t).bijective))

/-- `E_∞` in column `0`, through restriction along `incl`. -/
def eInftyZero' (t : ℕ) :
    (↥(filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + t)) 0) ⧸
      (filt _ 1).comap (filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + t)) 0).subtype)
      ≃ₗ[𝕜] E2 0 t :=
  LinearEquiv.ofBijective (AddMonoidHom.toZModLinearMap 2 (eInftyZeroHom t))
    (eInftyZeroHom_bijective t)

lemma iso_inv_left {C : Type*} [Category C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (h1 : K.d i j = 0) (h2 : K.d j k = 0) :
    ((K.isoHomologyπ i j hi h1).symm ≪≫ K.iCyclesIso j k hk h2).inv ≫
      (K.isoHomologyπ i j hi h1).inv ≫ K.iCycles j ≫ 𝟙 (K.X j) = 𝟙 _ := by
  simp

lemma lhs_leftEdge (t : ℕ) : ∀ n : ℕ, lhsPages.leftEdge t n = 𝟙 (ModuleCat.of 𝕜 (E2 0 t))
  | 0 => rfl
  | n + 1 => by
    dsimp only [E₂CohomologicalSpectralSequenceNat.leftEdge]
    rw [lhs_leftEdge t n]
    exact iso_inv_left _ _ _ _ _ _ _ _

lemma bottomEdge_hom_apply (v : E2 0 0) : (lhsPages.bottomEdge 0 (0 + 0)).hom v = v :=
  rfl

lemma leftEdge_hom_apply (t n : ℕ) (v : E2 0 t) : (lhsPages.leftEdge t n).hom v = v := by
  rw [lhs_leftEdge]
  rfl

/-- The identifications `E_∞^{s,t} ≅ F^s Ext^{s+t} / F^{s+1} Ext^{s+t}`. -/
def eInfty : (s t : ℕ) →
    ((↥(filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (s + t)) s) ⧸
      (filt _ (s + 1)).comap
        (filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (s + t)) s).subtype)
      ≃ₗ[𝕜] E2 s t)
  | 0, t => eInftyZero' t
  | s + 1, t =>
      haveI := subsingleton_E2 s t
      haveI : Subsingleton (↥(filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt
          (s + 1 + t)) (s + 1))) := inferInstanceAs (Subsingleton (↥(⊥ : Submodule 𝕜 _)))
      haveI : Subsingleton (↥(filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt
          (s + 1 + t)) (s + 1)) ⧸ (filt _ (s + 1 + 1)).comap (filt _ (s + 1)).subtype) :=
        (Submodule.mkQ_surjective _).subsingleton
      LinearEquiv.ofSubsingleton _ (E2 (s + 1) t)

lemma mem_filt (s : ℕ) (x : (Bialgebra.counitAlgHom 𝕜 Alg3).AugmentedExt s) :
    proj.augmentedExtComap x ∈ filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (s + 0)) s := by
  cases s with
  | zero => exact Submodule.mem_top
  | succ s =>
    have := Ext.subsingleton_of_projective (Bialgebra.counitAlgHom 𝕜 Alg3).augmentationModule
      (Bialgebra.counitAlgHom 𝕜 Alg3).augmentationModule s
    obtain rfl : x = 0 := Subsingleton.elim _ _
    rw [augmentedExtComap_zero]
    exact Submodule.zero_mem _

lemma augmentedExt_zero_cases {B : Type} [Ring B] [Algebra 𝕜 B] (ε : B →ₐ[𝕜] 𝕜)
    (x : ε.AugmentedExt 0) : x = 0 ∨ x = ε.augmentedExtOne := by
  obtain ⟨c, rfl⟩ := (HopfAlgebra.CohomologySanity.bijective_smul_augmentedExtOne ε).2 x
  rcases zmod2_cases c with rfl | rfl
  · exact Or.inl (zero_smul _ _)
  · exact Or.inr (one_smul _ _)

lemma bottom_eq (s : ℕ) (x : (Bialgebra.counitAlgHom 𝕜 Alg3).AugmentedExt s) :
    eInfty s 0 (Submodule.Quotient.mk ⟨proj.augmentedExtComap x, mem_filt s x⟩) =
      (lhsPages.bottomEdge s (s + 0)).hom (x.comp (Ext.mk₀
        ((ModuleCat.restrictScalars (Bialgebra.counitAlgHom 𝕜 Alg3).toRingHom).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton 𝕜 _
            (Bialgebra.counitAlgHom 𝕜 Alg2).augmentedExtOne)))) (add_zero s)) := by
  cases s with
  | succ s => exact @Subsingleton.elim _ (subsingleton_E2 s 0) _ _
  | zero =>
    rw [bottomEdge_hom_apply]
    rcases augmentedExt_zero_cases _ x with rfl | rfl
    · have e1 : (⟨proj.augmentedExtComap 0, mem_filt 0 0⟩ :
          filt ((Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt (0 + 0)) 0) = 0 :=
        Subtype.ext (augmentedExtComap_zero _ _)
      rw [e1, Submodule.Quotient.mk_zero, map_zero, Ext.zero_comp]
    · show e2ZeroEquiv 0 (incl.augmentedExtComap ((proj.augmentedExtComap
          (Bialgebra.counitAlgHom 𝕜 Alg3).augmentedExtOne).comp (Ext.mk₀ (𝟙 _)) (add_zero 0))) = _
      rw [Ext.comp_mk₀_id, HopfAlgebra.CohomologySanity.augmentedExtComap_augmentedExtOne,
        HopfAlgebra.CohomologySanity.augmentedExtComap_augmentedExtOne, e2ZeroEquiv_apply]
      exact (Ext.mk₀_id_comp _).symm

lemma left_eq (t : ℕ) (x : (Bialgebra.counitAlgHom 𝕜 Alg6).AugmentedExt t) :
    (lhsPages.leftEdge t (0 + t)).hom (eInfty 0 t (Submodule.Quotient.mk
      ⟨x.comp (Ext.mk₀ (𝟙 _)) (by omega), Submodule.mem_top⟩)) =
      Ext.mk₀ ((ModuleCat.restrictScalars (Bialgebra.counitAlgHom 𝕜 Alg3).toRingHom).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton 𝕜 _ (incl.augmentedExtComap x)))) := by
  rw [leftEdge_hom_apply]
  change e2ZeroEquiv t (incl.augmentedExtComap
    (((x.comp (Ext.mk₀ (𝟙 _)) (by omega : t + 0 = 0 + t)).comp (Ext.mk₀ (𝟙 _))
      (by omega : 0 + t + 0 = t)))) = _
  rw [comp_mk₀_id_id, e2ZeroEquiv_apply]

end Inhabitant

end HopfAlgebra.CohomologySanity.LHSModel

namespace HopfAlgebra.CohomologySanity

/-- Instance (Construction 2.2.8 of Hopkins–Lurie): the Lyndon–Hochschild–Serre spectral sequence
of the short exact sequence of group algebras `𝔽₂[ℤ/2] → 𝔽₂[ℤ/2 × ℤ/3] → 𝔽₂[ℤ/3]`
(`isShortExact_prepWitness`). Its `E_2` page is the genuine `Ext^s_{𝔽₂[ℤ/3]}(κ, Ext^t_{𝔽₂[ℤ/2]})`,
concentrated in column `0` (`3` is invertible in `𝔽₂`), with `E_2^{0,t} ≅ κ ≠ 0` for every `t`;
it converges to `Ext^*_{𝔽₂[ℤ/2 × ℤ/3]} ≅ κ` in each degree, the left-column edge being
restriction along `incl` (bijective).
Catalogue: ht-con-lyndon-hochschild-serre-type-spectral-sequence-for-hopf-alge. -/
def lhs_prepWitness : HopfAlgebra.LHSSpectralSequence isShortExact_prepWitness where
  spectralSequence := LHSModel.lhsPages
  e₂Iso _ _ := LinearEquiv.refl LHSModel.𝕜 _
  filtration _ := LHSModel.filt _
  antitone_filtration _ := LHSModel.antitone_filt _
  filtration_zero _ := rfl
  filtration_succ _ := rfl
  eInftyIso := LHSModel.eInfty
  augmentedExtComap_mem_filtration := LHSModel.mem_filt
  bottomEdge_eq := LHSModel.bottom_eq
  leftEdge_eq := LHSModel.left_eq

/-- Instance (Remark 2.2.9): the transgression cocycle `bocksteinTransgression` of the Bockstein
extension `𝔽₂[ℤ/2] → 𝔽₂[ℤ/4] → 𝔽₂[ℤ/2]` for the generator `λ` of `Ext^1` (`λ(u - 1) = 1`), with
`μ̄` the carry cocycle, whose class in `Ext^2` is nonzero.
Catalogue: ht-con-explicit-cocycle-description-of-the-map. -/
def bockTransgression : HopfAlgebra.TransgressionCocycle bockIncl bockProj bockLambda :=
  bocksteinTransgression

end HopfAlgebra.CohomologySanity

