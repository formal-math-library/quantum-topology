import Canon.RepresentationTheory.Hecke.Periodic.LatticeChain
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

noncomputable section

open CategoryTheory MonoidalCategory

namespace HeckePeriodicLatticeChainSanity

/-- The pair swap `2m ↔ 2m + 1` of `ℤ` (a helper permutation). -/
def pairSwap : Equiv.Perm ℤ :=
  Function.Involutive.toPerm (fun z : ℤ ↦ if z % 2 = 0 then z + 1 else z - 1) (by
    intro z
    dsimp only
    split_ifs <;> omega)

/-- The pair swap as a function (a helper unfolding). -/
theorem pairSwap_apply (z : ℤ) : pairSwap z = if z % 2 = 0 then z + 1 else z - 1 := rfl

/-- The pair swap commutes with `ρ₂`, so it lies in `W̃` for `n = 2`. -/
theorem pairSwap_mem : pairSwap ∈ Equiv.Perm.extendedAffineSymmetricGroup 2 := by
  rw [Equiv.Perm.extendedAffineSymmetricGroup, Subgroup.mem_centralizer_singleton_iff]
  ext z
  simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight, Nat.cast_ofNat, pairSwap_apply]
  split_ifs <;> omega

/-- The transposition `(0 1)` of `ℤ` is not in `W̃` for `n = 2`. -/
theorem swap_not_mem : Equiv.swap (0 : ℤ) 1 ∉ Equiv.Perm.extendedAffineSymmetricGroup 2 := by
  rw [Equiv.Perm.extendedAffineSymmetricGroup, Subgroup.mem_centralizer_singleton_iff]
  intro h
  have := congrArg (fun σ : Equiv.Perm ℤ ↦ σ 0) h
  simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight, Equiv.swap_apply_def] at this
  norm_num at this

/-- Lusztig: `χ(ρ₁) = n`. -/
theorem displacementSum_addRight_one (n : ℕ) :
    Equiv.Perm.displacementSum n ⟨Equiv.addRight 1, by
      rw [Equiv.Perm.extendedAffineSymmetricGroup, Subgroup.mem_centralizer_singleton_iff]
      ext z
      simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight]
      ring⟩ = n := by
  simp [Equiv.Perm.displacementSum]

/-- `χ` of the pair swap is `(1 - 0) + (0 - 1) = 0`. -/
theorem displacementSum_pairSwap :
    Equiv.Perm.displacementSum 2 ⟨pairSwap, pairSwap_mem⟩ = 0 := by
  rw [Equiv.Perm.displacementSum,
    show Finset.Ico (0 : ℤ) ((2 : ℕ) : ℤ) = {0, 1} by ext x; simp; omega,
    Finset.sum_pair (by norm_num)]
  simp [pairSwap]

section Lattice

variable {O V : Type*} [CommRing O] [AddCommGroup V] [Module O V] (L : ℤ → Submodule O V)
  (hL : Monotone L)
  (hstep : ∀ j, Module.length O (↥(L j) ⧸ (L (j - 1)).comap (L j).subtype) = 1)
include hL

include hstep in
/-- For `L'_i = L_{i+m}` and `j ≤ i + m`: `d_{ij} = 1`. -/
theorem incidence_shift_of_le (m i j : ℤ) (hj : j ≤ i + m) :
    Submodule.latticeChainIncidence L (fun i ↦ L (i + m)) i j = 1 := by
  simp only [Submodule.latticeChainIncidence]
  rw [inf_eq_right.2 (hL hj), inf_eq_right.2 (hL (by omega : j - 1 ≤ i + m))]
  exact hstep j

/-- For `L'_i = L_{i+m}` and `j > i + m`: `d_{ij} = 0`. -/
theorem incidence_shift_of_lt (m i j : ℤ) (hj : i + m < j) :
    Submodule.latticeChainIncidence L (fun i ↦ L (i + m)) i j = 0 := by
  simp only [Submodule.latticeChainIncidence]
  rw [inf_eq_left.2 (hL (by omega : i + m ≤ j)), inf_eq_left.2 (hL (by omega : i + m ≤ j - 1)),
    Submodule.comap_subtype_self]
  exact Module.length_eq_zero_iff.2 inferInstance

include hstep in
/-- The relative position of `(L_*, L_{*+m})` is the shift `a_i = i + m`. -/
theorem relPos_shift (m i : ℤ) :
    Submodule.latticeChainRelPos L (fun i ↦ L (i + m)) i = i + m := by
  have key : ∀ i j, Submodule.latticeChainIncidence L (fun i ↦ L (i + m)) i j = 1 ↔
      j ≤ i + m := fun i j ↦ ⟨fun h ↦ by
        by_contra hj
        rw [incidence_shift_of_lt L hL m i j (by omega)] at h
        exact zero_ne_one h, incidence_shift_of_le L hL hstep m i j⟩
  have hex : ∃ j, Submodule.latticeChainIncidence L (fun i ↦ L (i + m)) i j = 1 ∧
      Submodule.latticeChainIncidence L (fun i ↦ L (i + m)) (i - 1) j ≠ 1 :=
    ⟨i + m, (key i _).2 le_rfl, fun h ↦ by have := (key _ _).1 h; omega⟩
  obtain ⟨h1, h2⟩ := hex.choose_spec
  rw [key] at h1
  rw [Ne, key] at h2
  rw [Submodule.latticeChainRelPos, dif_pos hex]
  exact (by omega : hex.choose = i + m)

include hstep in
/-- A chain is in relative position `1` with itself: `a_i = i`. -/
theorem relPos_self (i : ℤ) : Submodule.latticeChainRelPos L L i = i := by
  simpa using relPos_shift L hL hstep 0 i

end Lattice

section Cartan

variable {k h : Type*} [CommRing k] [LieRing h] [LieAlgebra k h] [IsLieAbelian h]

open UniversalEnvelopingAlgebra

/-- Evaluation on generators, `ϕ_μ(h) = μ(h)` (a helper unfolding). -/
theorem evalAt_ι (μ : Module.Dual k h) (x : h) : evalAt μ (ι k x) = μ x := by
  simp only [evalAt, lift_ι_apply]
  rfl

/-- The generators: `h - (λ + ρ)(h) ∈ I_λ` for `h ∈ 𝔥`. -/
theorem sub_mem_cartanIdeal (ρ l : Module.Dual k h) (x : h) :
    ι k x - algebraMap k _ ((l + ρ) x) ∈ cartanIdeal ρ l := by
  rw [cartanIdeal, RingHom.mem_ker, map_sub, evalAt_ι, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, sub_self]

/-- `I_{-ρ} = 𝔥U(𝔥)`, the augmentation ideal. -/
theorem cartanIdeal_neg_rho (ρ : Module.Dual k h) :
    cartanIdeal ρ (-ρ) = Ideal.span (Set.range (ι k : h → UniversalEnvelopingAlgebra k h)) := by
  rw [cartanIdeal, neg_add_cancel]
  set J := Ideal.span (Set.range (ι k : h → UniversalEnvelopingAlgebra k h))
  have hι : ∀ x : h, evalAt (0 : Module.Dual k h) (ι k x) = 0 := fun x ↦
    (evalAt_ι 0 x).trans (LinearMap.zero_apply x)
  have alg_mul : ∀ (A B : UniversalEnvelopingAlgebra k h) (r s : k),
      A * B - algebraMap k _ r * algebraMap k _ s =
        A * (B - algebraMap k _ s) + algebraMap k _ s * (A - algebraMap k _ r) := by
    intro A B r s
    rw [mul_sub, mul_sub, Algebra.commutes s A, Algebra.commutes s (algebraMap k _ r)]
    abel
  have alg_add : ∀ (A B : UniversalEnvelopingAlgebra k h) (r s : k),
      A + B - (algebraMap k _ r + algebraMap k _ s) =
        (A - algebraMap k _ r) + (B - algebraMap k _ s) := fun _ _ _ _ ↦ by abel
  have hs : Function.Surjective (mkAlgHom k h) := RingCon.mkₐ_surjective _
  have key : ∀ y, y - algebraMap k _ (evalAt (0 : Module.Dual k h) y) ∈ J := by
    intro y
    obtain ⟨t, rfl⟩ := hs y
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self] using
        J.zero_mem
    | ι x =>
      have e : mkAlgHom k h (TensorAlgebra.ι k x) = ι k x := rfl
      rw [e, hι, map_zero, sub_zero]
      exact Ideal.subset_span ⟨x, rfl⟩
    | mul a b ha hb =>
      rw [map_mul, map_mul, map_mul, alg_mul]
      exact J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_left _ ha)
    | add a b ha hb =>
      rw [map_add, map_add, map_add, alg_add]
      exact J.add_mem ha hb
  apply le_antisymm
  · intro y hy
    rw [RingHom.mem_ker] at hy
    have := key y
    rwa [hy, map_zero, sub_zero] at this
  · rw [Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    exact RingHom.mem_ker.2 (hι x)

end Cartan

/-- The algebra `(ℚ, -1)` of the identity functor of `ℚ`-vector spaces. -/
def negAlg : Endofunctor.Algebra (𝟭 (ModuleCat.{0} ℚ)) := ⟨ModuleCat.of ℚ ℚ, -𝟙 _⟩

/-- The algebra `(ℚ, 1)` of the identity functor of `ℚ`-vector spaces. -/
def oneAlg : Endofunctor.Algebra (𝟭 (ModuleCat.{0} ℚ)) := ⟨ModuleCat.of ℚ ℚ, 𝟙 _⟩

/-- `(ℚ, -1)(ℚ, -1) = (ℚ ⊗ ℚ, (-1) ⊗ (-1)) = (ℚ ⊗ ℚ, 1)`. -/
theorem negAlg_tensor_negAlg : (negAlg.tensor negAlg).str = 𝟙 _ := by
  show Functor.OplaxMonoidal.δ (𝟭 _) negAlg.a negAlg.a ≫ (negAlg.str ⊗ₘ negAlg.str) = 𝟙 _
  rw [Functor.OplaxMonoidal.id_δ, Category.id_comp]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  show (-x) ⊗ₜ[ℚ] (-y) = x ⊗ₜ[ℚ] y
  rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

/-- `(ℚ, -1)(ℚ, 1) = (ℚ ⊗ ℚ, -1)`. -/
theorem negAlg_tensor_oneAlg : (negAlg.tensor oneAlg).str = -𝟙 _ := by
  show Functor.OplaxMonoidal.δ (𝟭 _) negAlg.a oneAlg.a ≫ (negAlg.str ⊗ₘ oneAlg.str) = -𝟙 _
  rw [Functor.OplaxMonoidal.id_δ, Category.id_comp]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  show (-x) ⊗ₜ[ℚ] y = -(x ⊗ₜ[ℚ] y)
  exact TensorProduct.neg_tmul x y

section Twisted

variable {C : Type*} [Category C] [MonoidalCategory C] {n : ℕ} (P : PeriodicFunctor C n)
  [P.functor.OplaxMonoidal] (k : Type*) [CommRing k]

/-- On generators: `(a[X]) · (b[Y]) = ab [X ⊗ Y]`. -/
theorem twistedMul_single (hP : ∀ X Y : P.Twisted, P.IsTwisted (X.obj.tensor Y.obj))
    (X Y : P.Twisted) (a b : rootsOfUnitySubring k n) :
    P.twistedMul k hP (Finsupp.single X a) (Finsupp.single Y b) =
      Finsupp.single ⟨X.obj.tensor Y.obj, hP X Y⟩ (a * b) := by
  simp [PeriodicFunctor.twistedMul, Finsupp.smul_single, smul_eq_mul]

/-- The product `[X][Y]` is supported on an object with underlying `X ⊗ Y` (not `Y ⊗ X`). -/
theorem twistedMul_support (hP : ∀ X Y : P.Twisted, P.IsTwisted (X.obj.tensor Y.obj))
    (X Y Z : P.Twisted)
    (hZ : Z ∈ (P.twistedMul k hP (Finsupp.single X 1) (Finsupp.single Y 1)).support) :
    Z.obj.a = X.obj.a ⊗ Y.obj.a := by
  rw [twistedMul_single] at hZ
  have := Finsupp.support_single_subset hZ
  rw [Finset.mem_singleton] at this
  subst this
  rfl

end Twisted

/-- `♯ = 𝟭` on `ℚ`-vector spaces as a `2`-periodic functor, `ε : 𝟭² ≅ 𝟭` the identity. -/
def idPeriodic : PeriodicFunctor (ModuleCat.{0} ℚ) 2 where
  functor := 𝟭 _
  pos := two_pos
  period := Iso.refl _

instance : idPeriodic.functor.OplaxMonoidal :=
  inferInstanceAs (𝟭 (ModuleCat.{0} ℚ)).OplaxMonoidal

/-- For `idPeriodic`, `φ^{(2)} = φ ≫ φ` (a helper unfolding). -/
theorem idPeriodic_iterateStr_two (A : Endofunctor.Algebra idPeriodic.functor) :
    A.iterateStr 2 = A.str ≫ A.str := by
  show (𝟙 _ ≫ A.str) ≫ A.str = _
  rw [Category.id_comp]

/-- For `idPeriodic`, `(B, φ) ∈ C^♯` iff `φ ≫ φ = 𝟙`. -/
theorem idPeriodic_isTwisted_iff (A : Endofunctor.Algebra idPeriodic.functor) :
    idPeriodic.IsTwisted A ↔ A.str ≫ A.str = 𝟙 _ := by
  refine ⟨fun h ↦ (idPeriodic_iterateStr_two A).symm.trans h.2, fun h ↦ ⟨⟨A.str, h, h⟩, ?_⟩⟩
  rw [idPeriodic_iterateStr_two, h]
  rfl

/-- `(f ⊗ g)² = f² ⊗ g² = 𝟙` when `f² = 𝟙` and `g² = 𝟙`. -/
theorem tensorHom_comp_self_eq_id {A B : ModuleCat.{0} ℚ} (f : A ⟶ A) (g : B ⟶ B)
    (hf : f ≫ f = 𝟙 A) (hg : g ≫ g = 𝟙 B) : (f ⊗ₘ g) ≫ (f ⊗ₘ g) = 𝟙 (A ⊗ B) := by
  rw [tensorHom_comp_tensorHom, hf, hg, id_tensorHom_id]

/-- `hP` holds for `idPeriodic`: `(φ ⊗ φ')² = φ² ⊗ φ'² = 𝟙`, so products stay in `C^♯`. -/
theorem idPeriodic_tensor_isTwisted (X Y : idPeriodic.Twisted) :
    idPeriodic.IsTwisted (X.obj.tensor Y.obj) := by
  rw [idPeriodic_isTwisted_iff]
  show (Functor.OplaxMonoidal.δ (𝟭 _) X.obj.a Y.obj.a ≫ (X.obj.str ⊗ₘ Y.obj.str)) ≫
    (Functor.OplaxMonoidal.δ (𝟭 _) X.obj.a Y.obj.a ≫ (X.obj.str ⊗ₘ Y.obj.str)) = 𝟙 _
  rw [Functor.OplaxMonoidal.id_δ, Category.id_comp]
  exact tensorHom_comp_self_eq_id X.obj.str Y.obj.str ((idPeriodic_isTwisted_iff _).1 X.property)
    ((idPeriodic_isTwisted_iff _).1 Y.property)

/-- `(B, 1) ∈ C^♯` for `idPeriodic`. -/
def oneTw (B : ModuleCat.{0} ℚ) : idPeriodic.Twisted :=
  ⟨⟨B, 𝟙 B⟩, (idPeriodic_isTwisted_iff _).2 (Category.id_comp _)⟩

/-- `(B, -1) ∈ C^♯` for `idPeriodic`. -/
def negTw (B : ModuleCat.{0} ℚ) : idPeriodic.Twisted :=
  ⟨⟨B, -𝟙 B⟩, (idPeriodic_isTwisted_iff _).2 (by
    show (-𝟙 B) ≫ (-𝟙 B) = 𝟙 B
    rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.id_comp])⟩

/-- In `K^♯` of `idPeriodic` (`O = ℤ[μ₂(ℚ)]`): `[ℚ, -1][ℚ, -1] = [ℚ ⊗ ℚ, 1]`. -/
theorem twistedMul_negTw_negTw :
    idPeriodic.twistedMul ℚ idPeriodic_tensor_isTwisted
        (Finsupp.single (negTw (.of ℚ ℚ)) 1) (Finsupp.single (negTw (.of ℚ ℚ)) 1) =
      Finsupp.single (oneTw (.of ℚ ℚ ⊗ .of ℚ ℚ)) 1 := by
  rw [twistedMul_single, mul_one]
  exact congrArg (Finsupp.single · 1) (ObjectProperty.FullSubcategory.ext
    (congrArg (Endofunctor.Algebra.mk _) negAlg_tensor_negAlg))

/-- In `K^♯` of `idPeriodic`: `[ℚ, -1][ℚ, 1] = [ℚ ⊗ ℚ, -1]`. -/
theorem twistedMul_negTw_oneTw :
    idPeriodic.twistedMul ℚ idPeriodic_tensor_isTwisted
        (Finsupp.single (negTw (.of ℚ ℚ)) 1) (Finsupp.single (oneTw (.of ℚ ℚ)) 1) =
      Finsupp.single (negTw (.of ℚ ℚ ⊗ .of ℚ ℚ)) 1 := by
  rw [twistedMul_single, mul_one]
  exact congrArg (Finsupp.single · 1) (ObjectProperty.FullSubcategory.ext
    (congrArg (Endofunctor.Algebra.mk _) negAlg_tensor_oneAlg))

end HeckePeriodicLatticeChainSanity
