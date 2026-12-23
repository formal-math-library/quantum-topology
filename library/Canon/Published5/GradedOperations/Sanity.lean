import Canon.Lemmas.Published5.EnvelopingFiltration
import Canon.Lemmas.Published5.GradedOperations
import Canon.Lemmas.Published5.SweedlerFiltration
import Canon.Published5.FilteredBialgebra.Sanity
import Canon.Published5.GradedOperations

/-!
# Tests for the operations of the associated graded algebra and coalgebra
-/

namespace Published5.GradedOperationsTests

open FilteredBialgebraTests TensorProduct

variable {K A : Type*} [Field K]

/-- The product is the one bilinear map that sends the classes of `a` and `b`, in degrees `p` and
`q`, to the class of `a * b` in degree `p + q`. -/
theorem eq_grMul_iff [Ring A] [Algebra K A] {F : VectorSpaceFiltration K A}
    (hF : IsFilteredAlgebra F) (m : F.AssocGraded →ₗ[K] F.AssocGraded →ₗ[K] F.AssocGraded) :
    m = hF.grMul ↔ ∀ (p q : ℕ) (a : step F p) (b : step F q) (c : step F (p + q)),
      (c : A) = a * b → m (symbol F p a) (symbol F q b) = symbol F (p + q) c := by
  constructor
  · rintro rfl p q a b c hc
    exact (hF.grMul_symbol p q a b).trans (symbol_congr rfl hc.symm _ _)
  · refine fun h => hom_ext_symbol F fun p a => hom_ext_symbol F fun q b => ?_
    rw [hF.grMul_symbol]
    exact h p q a b _ rfl

section Coalgebra

variable [AddCommGroup A] [Module K A] {F : VectorSpaceFiltration K A}

/-- Every element of degree `n` of `A ⊗ A` is a sum of pure tensors of total degree `n`. -/
theorem exists_sum_tmul {n : ℕ} {x : A ⊗[K] A} (hx : x ∈ step (tensorSquare F) n) :
    ∃ (ι : Type) (_ : Fintype ι) (p q : ι → ℕ) (a : ∀ i, step F (p i)) (b : ∀ i, step F (q i)),
      (∀ i, p i + q i = n) ∧ x = ∑ i, (a i).1 ⊗ₜ[K] (b i).1 := by
  refine tensorAntidiagonal_induction (P := fun x => ∃ (ι : Type) (_ : Fintype ι) (p q : ι → ℕ)
    (a : ∀ i, step F (p i)) (b : ∀ i, step F (q i)), (∀ i, p i + q i = n) ∧
      x = ∑ i, (a i).1 ⊗ₜ[K] (b i).1) ?_ ?_ (fun p q h a ha b hb => ?_) (step_tensorSquare F ▸ hx)
  · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.rec, Empty.rec, Empty.rec, by simp⟩
  · rintro _ _ ⟨ι, _, p, q, a, b, h, rfl⟩ ⟨κ, _, p', q', a', b', h', rfl⟩
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim p p', Sum.elim q q', Sum.rec a a', Sum.rec b b',
      Sum.rec h h', by simp⟩
  · exact ⟨Unit, inferInstance, fun _ => p, fun _ => q, fun _ => ⟨a, ha⟩, fun _ => ⟨b, hb⟩,
      fun _ => h, by simp⟩

variable [Coalgebra K A]

/-- The coproduct is the one linear map that sends the class in degree `n` of an element `c` with
`Δ c = ∑ aᵢ ⊗ bᵢ`, for `aᵢ` and `bᵢ` in steps `pᵢ` and `qᵢ` with `pᵢ + qᵢ = n`, to the sum of the
`[aᵢ] ⊗ [bᵢ]`, where the classes are taken in degrees `pᵢ` and `qᵢ`. -/
theorem eq_grComul_iff (hF : IsFilteredCoalgebra F)
    (D : F.AssocGraded →ₗ[K] F.AssocGraded ⊗[K] F.AssocGraded) :
    D = hF.grComul ↔ ∀ (n : ℕ) (c : step F n) (ι : Type) [Fintype ι] (p q : ι → ℕ)
      (a : ∀ i, step F (p i)) (b : ∀ i, step F (q i)), (∀ i, p i + q i = n) →
      Coalgebra.comul (R := K) (c : A) = ∑ i, (a i : A) ⊗ₜ[K] (b i : A) →
      D (symbol F n c) = ∑ i, symbol F (p i) (a i) ⊗ₜ[K] symbol F (q i) (b i) := by
  constructor
  · rintro rfl n c ι _ p q a b h hc
    exact hF.grComul_symbol_of_eq_sum _ n p q h a b c hc
  · refine fun h => hom_ext_symbol F fun n c => ?_
    obtain ⟨ι, _, p, q, a, b, hpq, hc⟩ := exists_sum_tmul (hF.comul_mem_step n c c.2)
    rw [h n c ι p q a b hpq hc, hF.grComul_symbol_of_eq_sum _ n p q hpq a b c hc]

/-- The counit is the one linear function that has the value `ε a` on the class in degree `0` of an
element `a`, and vanishes on all classes in positive degree. -/
theorem eq_grCounit_iff (hF : HasFilteredCounit F) (e : F.AssocGraded →ₗ[K] K) :
    e = hF.grCounit ↔ (∀ a : step F 0, e (symbol F 0 a) = Coalgebra.counit (R := K) (a : A)) ∧
      ∀ n > 0, ∀ a : step F n, e (symbol F n a) = 0 := by
  constructor
  · rintro rfl
    exact ⟨hF.grCounit_symbol_zero, fun n hn => hF.grCounit_symbol_of_ne hn.ne'⟩
  · refine fun h => hom_ext_symbol F fun n a => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h.1, hF.grCounit_symbol_zero]
    · rw [h.2 n hn, hF.grCounit_symbol_of_ne hn.ne']

/-- The condition that the counit `ε` respects the filtration is necessary: without it the coproduct
has no counit whose value on the class in degree `0` of an element `a` is `ε a`. -/
theorem hasFilteredCounit_iff (hF : IsFilteredCoalgebra F) :
    HasFilteredCounit F ↔ ∃ e : F.AssocGraded →ₗ[K] K,
      (∀ a : step F 0, e (symbol F 0 a) = Coalgebra.counit (R := K) (a : A)) ∧
        e.rTensor F.AssocGraded ∘ₗ hF.grComul = TensorProduct.mk K K F.AssocGraded 1 := by
  refine ⟨fun h => ⟨h.grCounit, h.grCounit_symbol_zero, h.grCounit_rTensor_comp_grComul hF⟩, ?_⟩
  rintro ⟨e, he, -⟩ a ha
  have h : a ∈ step F 0 := by
    cases F with
    | decreasing F => exact F.antitone zero_le_one ha
    | increasing F => exact (Submodule.mem_bot K).1 ha ▸ zero_mem _
  rw [← he ⟨a, h⟩, (symbol_eq_zero_iff F 0 ⟨a, h⟩).2 ha, map_zero]

end Coalgebra

open FilteredGradedSanity in
/-- Non-example: with the steps `K, K, 0, 0, …` the field `K` is a filtered coalgebra, but the
coproduct of its associated graded space has no counit. -/
theorem not_exists_counit_topTopFiltration (K : Type*) [Field K] :
    ∃ hF : IsFilteredCoalgebra (.decreasing (topTopFiltration K)),
      ¬ ∃ e : (VectorSpaceFiltration.decreasing (topTopFiltration K)).AssocGraded →ₗ[K] K,
        e.rTensor _ ∘ₗ hF.grComul = TensorProduct.mk K K _ 1 := by
  set F := VectorSpaceFiltration.decreasing (topTopFiltration K)
  have h1 : ∀ n ≤ 1, ∀ a, a ∈ step F n := fun n hn a =>
    (if_pos hn : step F n = ⊤).ge Submodule.mem_top
  have h2 : ∀ n > 1, ∀ a ∈ step F n, a = 0 := fun n hn a ha =>
    (Submodule.mem_bot K).1 ((if_neg (not_le.2 hn) : step F n = ⊥).le ha)
  have hF : IsFilteredCoalgebra F := ⟨fun n a ha => by
    rcases Nat.lt_or_ge 1 n with hn | hn
    · rw [h2 n hn a ha, map_zero]
      exact zero_mem _
    · refine Submodule.mem_iSup_of_mem (0, n) (Submodule.mem_iSup_of_mem (zero_add n) ?_)
      exact Submodule.apply_mem_map₂ _ (h1 0 zero_le_one 1) ha⟩
  refine ⟨hF, fun ⟨e, he⟩ => one_ne_zero (α := K) (h2 2 one_lt_two 1 ?_)⟩
  have h3 := hF.grComul_symbol_of_eq_sum {()} 1 (fun _ => 1) (fun _ => 0) (fun _ => rfl)
    (fun _ => ⟨1, h1 1 le_rfl 1⟩) (fun _ => ⟨1, h1 0 zero_le_one 1⟩) ⟨1, h1 1 le_rfl 1⟩ rfl
  rw [Finset.sum_singleton, (symbol_eq_zero_iff F 0 _).2 (h1 1 le_rfl 1), tmul_zero] at h3
  have h4 := LinearMap.congr_fun he (symbol F 1 ⟨1, h1 1 le_rfl 1⟩)
  rw [LinearMap.comp_apply, h3, map_zero, TensorProduct.mk_apply] at h4
  have h5 := congrArg (TensorProduct.lid K _) h4
  rw [map_zero, TensorProduct.lid_tmul, one_smul] at h5
  exact (symbol_eq_zero_iff F 1 _).1 h5.symm

section Bialgebra

variable [Ring A] [Bialgebra K A] {F : VectorSpaceFiltration K A}

variable (K A) in
/-- Non-example: the filtration with `F n = A` for all `n` makes `A` a filtered bialgebra, but the
class of `1` is zero, so that the counit with its value `ε 1 = 1` does not pass to the associated
graded space. -/
theorem not_hasFilteredCounit_const :
    letI F : VectorSpaceFiltration K A := .decreasing ⟨fun _ => ⊤, rfl, fun _ _ _ => le_rfl⟩
    ∃ hF : IsFilteredBialgebra F, hF.grMul = 0 ∧ ¬ HasFilteredCounit F := by
  refine ⟨{ one_mem := trivial, mul_le := fun _ _ => le_top, comul_mem := fun n a _ => ?_ }, ?_,
    fun h => ?_⟩
  · exact Submodule.mem_iSup_of_mem (0, n) (Submodule.mem_iSup_of_mem (zero_add n)
      ((TensorProduct.map₂_mk_top_top_eq_top K A A).ge trivial))
  · exact hom_ext_symbol _ fun n a => by
      rw [(symbol_eq_zero_iff _ n a).2 trivial, map_zero, map_zero]
  · exact one_ne_zero ((Bialgebra.counit_one (R := K) (A := A)).symm.trans
      (h 1 trivial))

/-- The class of `x` in degree one is primitive if `Δ x` differs from `x ⊗ 1 + 1 ⊗ x` by an element
that the factor of degree one of `A ⊗ A` divides out. -/
theorem grComul_eq_of_sub_mem (hF : IsFilteredBialgebra F) (x : step F 1)
    (hx : Coalgebra.comul (R := K) (x : A) - ((x : A) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (x : A)) ∈
      nextStep (tensorSquare F) 1) :
    hF.grComul (symbol F 1 x) = symbol F 1 x ⊗ₜ symbol F 0 ⟨1, hF.one_mem⟩ +
      symbol F 0 ⟨1, hF.one_mem⟩ ⊗ₜ symbol F 1 x := by
  obtain ⟨h1, h2⟩ : IsTensorSymbol F 1 ((x : A) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (x : A))
      (symbol F 1 x ⊗ₜ symbol F 0 ⟨1, hF.one_mem⟩ + symbol F 0 ⟨1, hF.one_mem⟩ ⊗ₜ symbol F 1 x) :=
    (isTensorSymbol_tmul rfl x ⟨1, hF.one_mem⟩).add (isTensorSymbol_tmul rfl ⟨1, hF.one_mem⟩ x)
  refine (hF.isTensorSymbol_comul 1 x).unique ⟨hF.comul_mem_step 1 x x.2, h2.trans ?_⟩
  exact ((symbol_eq_iff (tensorSquare F) 1 ⟨_, hF.comul_mem_step 1 x x.2⟩ ⟨_, h1⟩).2 hx).symm

/-- Step `1` of the filtration by the powers of the augmentation ideal is that ideal. -/
theorem mem_augmentationFiltration_one_iff {x : A} :
    x ∈ augmentationFiltration K A 1 ↔ Coalgebra.counit (R := K) x = 0 := by
  change x ∈ ⊤ * augmentation K A ^ 1 ↔ x ∈ augmentation K A
  rw [pow_one]
  refine ⟨fun h => (Submodule.mul_le.2 fun a _ b hb => ?_ : _ ≤ augmentation K A) h, fun h => ?_⟩
  · rw [LinearMap.mem_ker] at hb ⊢
    rw [Bialgebra.counit_mul, hb, mul_zero]
  · exact one_mul x ▸ Submodule.mul_mem_mul Submodule.mem_top h

variable (K A) in
/-- Example: the counit respects the filtration by the powers of the augmentation ideal, and the
counit of the associated graded bialgebra is then injective in degree `0`. -/
theorem exists_grCounit_augmentation :
    ∃ hε : HasFilteredCounit (.decreasing (augmentationFiltration K A)), ∀ a,
      hε.grCounit (symbol _ 0 a) = 0 ↔ symbol _ 0 a = 0 := by
  have hε : HasFilteredCounit (.decreasing (augmentationFiltration K A)) :=
    fun _ => mem_augmentationFiltration_one_iff.1
  refine ⟨hε, fun a => ?_⟩
  rw [hε.grCounit_symbol_zero, symbol_eq_zero_iff]
  exact mem_augmentationFiltration_one_iff.symm

/-- In every bialgebra the coproduct of an element `x` of the augmentation ideal `I` differs from
`x ⊗ 1 + 1 ⊗ x` by an element of `I ⊗ I`. -/
theorem comul_sub_mem {x : A} (hx : x ∈ augmentationFiltration K A 1) :
    Coalgebra.comul (R := K) x - (x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x) ∈
      Submodule.tensorAntidiagonal (augmentationFiltration K A) 2 := by
  let e : A →ₗ[K] A := Algebra.linearMap K A ∘ₗ Coalgebra.counit (R := K)
  have he : ∀ a : A, a - e a ∈ augmentationFiltration K A 1 := fun a => by
    rw [mem_augmentationFiltration_one_iff, map_sub, sub_eq_zero]
    exact (Bialgebra.counit_algebraMap _).symm
  have h : ∀ t : A ⊗[K] A, (t - e.rTensor A t) - e.lTensor A (t - e.rTensor A t) ∈
      Submodule.tensorAntidiagonal (augmentationFiltration K A) 2 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      rw [map_add, add_sub_add_comm, map_add, add_sub_add_comm]
      exact add_mem hs ht
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, ← sub_tmul, LinearMap.lTensor_tmul, ← tmul_sub]
      exact Submodule.mem_iSup_of_mem (1, 1) (Submodule.mem_iSup_of_mem rfl
        (Submodule.apply_mem_map₂ _ (he a) (he b)))
  have h1 : e.rTensor A (Coalgebra.comul (R := K) x) = 1 ⊗ₜ x := by
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
      LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
  have h2 : e.lTensor A (Coalgebra.comul (R := K) x) = x ⊗ₜ 1 := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul,
      LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
  have h3 : e x = 0 := by
    rw [LinearMap.comp_apply, mem_augmentationFiltration_one_iff.1 hx, map_zero]
  have h4 := h (Coalgebra.comul (R := K) x)
  rwa [h1, map_sub, h2, LinearMap.lTensor_tmul, h3, tmul_zero, sub_zero, sub_sub, add_comm] at h4

/-- Example: for the filtration by the powers of the augmentation ideal every class in degree one is
primitive, whatever the coproduct of the bialgebra. -/
theorem grComul_augmentation (x : augmentationFiltration K A 1) :
    letI hF := isFilteredBialgebra_augmentationFiltration K A
    hF.grComul (symbol _ 1 x) =
      symbol _ 1 x ⊗ₜ symbol _ 0 ⟨1, hF.one_mem⟩ + symbol _ 0 ⟨1, hF.one_mem⟩ ⊗ₜ symbol _ 1 x :=
  grComul_eq_of_sub_mem (isFilteredBialgebra_augmentationFiltration K A) _ (comul_sub_mem x.2)

end Bialgebra

section Enveloping

open EnvelopingFiltration
open UniversalEnvelopingAlgebra (ι)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra

/-- Example: in the associated graded bialgebra of an enveloping algebra the classes of elements of
the Lie algebra commute. -/
theorem grMul_ι_comm (K : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (x y : L) :
    letI hF := EnvelopingFiltration.isFilteredBialgebra K L
    hF.grMul (symbol _ 1 ⟨ι K x, ι_mem K x⟩) (symbol _ 1 ⟨ι K y, ι_mem K y⟩) =
      hF.grMul (symbol _ 1 ⟨ι K y, ι_mem K y⟩) (symbol _ 1 ⟨ι K x, ι_mem K x⟩) := by
  rw [IsFilteredAlgebra.grMul_symbol, IsFilteredAlgebra.grMul_symbol]
  refine (symbol_eq_iff _ _ _ _).2 ?_
  change ι K x * ι K y - ι K y * ι K x ∈ filtration K L 1
  rw [← Ring.lie_def, ← LieHom.map_lie]
  exact ι_mem K ⁅x, y⁆

end Enveloping

section Sweedler

open Hopf SweedlerFiltration

/-- Example: in the associated graded bialgebra of Sweedler's Hopf algebra with its coradical
filtration the classes of `g` and `x` do not commute: their products are the class of `gx`, which is
not zero, and its negative. -/
theorem grMul_sweedler : isFilteredBialgebra.grMul g x = gx ∧
    isFilteredBialgebra.grMul x g = -gx ∧ gx ≠ 0 := by
  refine ⟨?_, ?_, gx_ne_zero⟩
  · exact (isFilteredBialgebra.grMul_symbol 0 1 _ _).trans
      (symbol_congr (zero_add 1) Sweedler.g_mul_x _ _)
  · refine (isFilteredBialgebra.grMul_symbol 1 0 _ _).trans ?_
    rw [gx, ← map_neg]
    exact symbol_congr (add_zero 1) Sweedler.x_mul_g _ _

/-- Example: the coproduct of the class of `x` in that bialgebra is `x ⊗ g + 1 ⊗ x`, in this
order. -/
theorem grComul_sweedler : isFilteredBialgebra.grComul x = x ⊗ₜ g + one ⊗ₜ x := by
  have h := isFilteredBialgebra.isTensorSymbol_comul 1 ⟨Sweedler.x, Submodule.mem_top⟩
  rw [Sweedler.comul_x] at h
  exact h.unique ((isTensorSymbol_tmul (F := .increasing filtration) (add_zero 1)
    ⟨Sweedler.x, Submodule.mem_top⟩ ⟨Sweedler.g, g_mem 0⟩).add (isTensorSymbol_tmul
      (F := .increasing filtration) (zero_add 1) ⟨1, one_mem 0⟩ ⟨Sweedler.x, Submodule.mem_top⟩))

/-- Example: the counit of that bialgebra is `1` on the class of `g` and `0` on the class of `x`. -/
theorem grCounit_sweedler (hε : HasFilteredCounit (.increasing filtration)) :
    hε.grCounit g = 1 ∧ hε.grCounit x = 0 :=
  ⟨(hε.grCounit_symbol_zero _).trans (by simp), hε.grCounit_symbol_of_ne one_ne_zero _⟩

end Sweedler

end Published5.GradedOperationsTests
