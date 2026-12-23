/-
Tests for the permutation modules of the Hecke algebra of type A.
-/
import Canon.Lemmas.Links.QuantumGroup.GlTensorSpace
import Canon.Published.Hecke.PermutationModule
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Tests for the permutation modules of the Hecke algebra of type A

The tensors of words with given numbers of letters are a basis of a permutation module, the tensor
power is the direct sum of the permutation modules, and they are the weight spaces of the quantum
group of `gl_N`.  At `q = 1` the Hecke algebra permutes the words.
-/

namespace Published.Hecke

namespace PermutationModuleSanity

open TensorProduct _root_.QuantumGroup

variable {R : Type*} [CommRing R] {N n : ℕ}

/-! ### The module -/

/-- Property. Over a non-zero ring the tensor of a word is in the permutation module of the numbers
of its letters and in no other one. -/
theorem word_mem_permutationModule [Nontrivial R] (b : Fin N → ℕ) (w : Fin n → Fin N) :
    word R w ∈ permutationModule R n b ↔ ∀ i, (Finset.univ.filter (w · = i)).card = b i := by
  rw [permutationModule, ← funext (wordBasis_apply (R := R)), Module.Basis.mem_span_image,
    Module.Basis.repr_self]
  simp

/-- Property. The tensor power is the direct sum of the permutation modules. -/
theorem isInternal_permutationModule :
    DirectSum.IsInternal fun b : Fin N → ℕ => permutationModule R n b := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨fun b => ?_, ?_⟩
  · simp only [permutationModule, ← funext (wordBasis_apply (R := R))]
    refine ((wordBasis R (Fin N) n).linearIndependent.disjoint_span_image
      disjoint_compl_right).mono_right (iSup₂_le fun b' hb => Submodule.span_mono ?_)
    exact Set.image_mono fun w hw hw' => hb (funext fun i => (hw i).symm.trans (hw' i))
  · rw [eq_top_iff, ← (wordBasis R (Fin N) n).span_eq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    rw [wordBasis_apply]
    exact Submodule.mem_iSup_of_mem (fun i => (Finset.univ.filter (w · = i)).card)
      (Submodule.subset_span ⟨w, fun _ => rfl, rfl⟩)

/-- Value. The rank of a permutation module is the number of words with the given numbers of
letters. -/
theorem finrank_permutationModule [Nontrivial R] (b : Fin N → ℕ) :
    Module.finrank R (permutationModule R n b) =
      Fintype.card {w : Fin n → Fin N // ∀ i, (Finset.univ.filter (w · = i)).card = b i} := by
  rw [permutationModule, ← funext (wordBasis_apply (R := R)), Set.image_eq_range]
  exact finrank_span_eq_card ((wordBasis R (Fin N) n).linearIndependent.comp _
    Subtype.val_injective)

/-- Value. For two letters, the first twice and the second once, the rank is three. -/
theorem finrank_permutationModule_two_one :
    Module.finrank ℤ (permutationModule ℤ 3 ![2, 1]) = 3 := by
  rw [finrank_permutationModule]
  decide

/-- Value. Numbers whose sum is not `n` give zero. -/
theorem permutationModule_of_sum_ne (b : Fin N → ℕ) (h : ∑ i, b i ≠ n) :
    permutationModule R n b = ⊥ := by
  rw [permutationModule, Submodule.span_eq_bot]
  rintro _ ⟨w, hw, rfl⟩
  refine absurd ?_ h
  rw [← Finset.sum_congr rfl fun i _ => hw i, ← Finset.card_eq_sum_card_fiberwise (fun _ _ =>
    Finset.mem_coe.2 (Finset.mem_univ _)), Finset.card_univ, Fintype.card_fin]

/-- Value. Two letters do not fit into one tensor factor. -/
theorem permutationModule_one_factor : permutationModule ℤ 1 ![1, 1] = ⊥ :=
  permutationModule_of_sum_ne _ (by decide)

/-- Link. The permutation modules are the weight spaces of the quantum group of `gl_N`: if `q` is
not a root of unity, `M^b` consists of the tensors that every `K_a` multiplies by `q` to the power
`b a`. -/
theorem mem_permutationModule_iff {k : Type*} [Field k] (q : kˣ)
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (b : Fin N → ℕ) (x : ⨂[k]^n (Fin N → k)) :
    x ∈ permutationModule k n b ↔ ∀ a, Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n
      (Uq.K k q (glLattice N) (Pi.single a 1)) x = (q : k) ^ b a • x := by
  let e := wordBasis k (Fin N) n
  let K (a : Fin N) := Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n
    (Uq.K k q (glLattice N) (Pi.single a 1))
  have hK (a : Fin N) (w : Fin n → Fin N) :
      K a (e w) = (q : k) ^ (Finset.univ.filter (w · = a)).card • e w := by
    have h : K a = PiTensorProduct.map fun _ : Fin n => glVectorRep q N (hq 2 two_pos)
        (Uq.K k q (glLattice N) (Pi.single a 1)) :=
      Hopf.tensorPowerRep_eq_map _ (Uq.counit_K _) (Uq.comul_K _)
    have h' : (fun j => glVectorRep q N (hq 2 two_pos) (Uq.K k q (glLattice N) (Pi.single a 1))
        (Pi.basisFun k (Fin N) (w j))) =
        fun j => (if w j = a then (q : k) else 1) • Pi.basisFun k (Fin N) (w j) := by
      funext j
      rw [Pi.basisFun_apply, Published.QuantumGroup.glVectorRep_K_single, Pi.single_apply]
      split_ifs <;> simp
    rw [wordBasis_apply, h, word, PiTensorProduct.map_tprod, h', MultilinearMap.map_smul_univ,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hr (a : Fin N) (w : Fin n → Fin N) :
      e.repr (K a x) w = (q : k) ^ (Finset.univ.filter (w · = a)).card * e.repr x w := by
    refine LinearMap.congr_fun (f := e.coord w ∘ₗ K a)
      (g := (q : k) ^ (Finset.univ.filter (w · = a)).card • e.coord w) (e.ext fun v => ?_) x
    rw [LinearMap.comp_apply, hK, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self]
    rcases eq_or_ne v w with rfl | h
    · rfl
    · rw [Finsupp.single_eq_of_ne h.symm, smul_zero, smul_zero]
  have hq' : Function.Injective fun m : ℕ => q ^ m :=
    injective_pow_iff_not_isOfFinOrder.2 fun h => by
      obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      exact hq m hm h
  have hx : x ∈ permutationModule k n b ↔
      ∀ w, e.repr x w ≠ 0 → ∀ i, (Finset.univ.filter (w · = i)).card = b i := by
    rw [permutationModule, ← funext (wordBasis_apply (R := k)), Module.Basis.mem_span_image]
    exact forall_congr' fun w => imp_congr_left Finsupp.mem_support_iff
  rw [hx]
  constructor
  · refine fun h a => e.repr.injective (Finsupp.ext fun w => (hr a w).trans ?_)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases h0 : e.repr x w = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [h w h0 a]
  · intro h w h0 a
    have h1 := DFunLike.congr_fun (congrArg e.repr (h a)) w
    rw [hr a w, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    exact hq' (Units.ext (by simpa using mul_right_cancel₀ h0 h1))

/-! ### The representation -/

/-- Link. The Hecke algebra acts on a permutation module as on the tensor power. -/
theorem coe_permutationRep (q : Rˣ) (b : Fin N → ℕ)
    (h : HeckeAlgebraB R ((q : R) - (q⁻¹ : Rˣ)) 1 n) (x : permutationModule R n b) :
    (permutationRep q b h x : ⨂[R]^n (Fin N → R)) = tensorRep q N n h x :=
  rfl

/-- Property. At `q = 1` the generator `T i` exchanges the letters at the places `i` and `i + 1` of a
word. -/
theorem permutationRep_one_word {b : Fin N → ℕ} {w : Fin n → Fin N}
    (hw : ∀ i, (Finset.univ.filter (w · = i)).card = b i) (i : Fin (n - 1)) :
    (permutationRep (1 : Rˣ) b (HeckeAlgebraB.T _ _ i)
      ⟨word R w, Submodule.subset_span ⟨w, hw, rfl⟩⟩ : ⨂[R]^n (Fin N → R)) =
      word R (exchanged w i) := by
  refine (tensorRep_T_word 1 w i).trans ?_
  split_ifs with h1 h2
  · rw [exchanged_eq_self h1, Units.val_one, one_smul]
  · rw [inv_one, sub_self, zero_smul, add_zero]
  · rw [add_zero]

/-- Property. A permutation module is generated by each of its words, so it is the orbit of the word
under the Hecke algebra. -/
theorem exists_permutationRep_eq (q : Rˣ) {b : Fin N → ℕ} {w : Fin n → Fin N}
    (hw : ∀ i, (Finset.univ.filter (w · = i)).card = b i) (x : permutationModule R n b) :
    ∃ h, permutationRep q b h ⟨word R w, Submodule.subset_span ⟨w, hw, rfl⟩⟩ = x := by
  let A : Submodule R (⨂[R]^n (Fin N → R)) :=
    LinearMap.range ((LinearMap.applyₗ (word R w)).comp (tensorRep q N n).toLinearMap)
  have hA (h) {y} (hy : y ∈ A) : tensorRep q N n h y ∈ A := by
    obtain ⟨g, rfl⟩ := hy
    exact ⟨h * g, DFunLike.congr_fun (map_mul (tensorRep q N n) h g) _⟩
  have hswap (v : Fin n → Fin N) (i : Fin (n - 1)) (hv : word R v ∈ A) :
      word R (exchanged v i) ∈ A := by
    have h1 := hA (HeckeAlgebraB.T _ _ i) hv
    rw [tensorRep_T_word] at h1
    split_ifs at h1 with h2 h3
    · rwa [exchanged_eq_self h2]
    · exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ hv)).1 h1
    · rwa [add_zero] at h1
  have hperm (σ : Equiv.Perm (Fin n)) : word R (w ∘ σ) ∈ A := by
    rcases n with _ | n
    · exact ⟨1, by simp [Subsingleton.elim (w ∘ σ) w]⟩
    · refine Submonoid.induction_of_closure_eq_top_right
        (Equiv.Perm.mclosure_swap_castSucc_succ n) σ ⟨1, by simp⟩ ?_
      rintro σ _ ⟨i, rfl⟩ hσ
      have h : exchanged (w ∘ σ) (i : Fin (n + 1 - 1)) =
          w ∘ (σ * Equiv.swap i.castSucc i.succ : Equiv.Perm (Fin (n + 1))) := rfl
      exact h ▸ hswap (w ∘ σ) i hσ
  suffices h : (x : ⨂[R]^n (Fin N → R)) ∈ A by
    obtain ⟨h, hh⟩ := h
    exact ⟨h, Subtype.ext hh⟩
  refine Submodule.span_le.2 ?_ x.2
  rintro _ ⟨v, hv, rfl⟩
  have e (i : Fin N) : {j // v j = i} ≃ {j // w j = i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, hv i, hw i])
  rw [show v = w ∘ Equiv.ofFiberEquiv e from funext fun j => (Equiv.ofFiberEquiv_map e j).symm]
  exact hperm _

/-- Value. If only one letter occurs, the Hecke algebra acts by the character with the value `q` on
the generators. -/
theorem permutationRep_one_letter (q : Rˣ) (i : Fin (n - 1)) :
    permutationRep q (fun _ : Fin 1 => n) (HeckeAlgebraB.T _ _ i) = (q : R) • 1 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have h : tensorRep q 1 n (HeckeAlgebraB.T _ _ i) = (q : R) • 1 :=
    (wordBasis R (Fin 1) n).ext fun w => by
      rw [wordBasis_apply, tensorRep_T_word, if_pos (Subsingleton.elim _ _)]
      rfl
  exact DFunLike.congr_fun h _

/-- Value. For two different letters the generator exchanges the increasing and the decreasing word,
and adds a multiple of the second. -/
theorem permutationRep_two (q : Rˣ) : ∃ x y : permutationModule R 2 ![1, 1],
    (x : ⨂[R]^2 (Fin 2 → R)) = word R ![0, 1] ∧ (y : ⨂[R]^2 (Fin 2 → R)) = word R ![1, 0] ∧
      permutationRep q ![1, 1] (HeckeAlgebraB.T _ _ (0 : Fin 1)) x = y ∧
      permutationRep q ![1, 1] (HeckeAlgebraB.T _ _ (0 : Fin 1)) y =
        x + ((q : R) - (q⁻¹ : Rˣ)) • y := by
  refine ⟨⟨_, Submodule.subset_span ⟨![0, 1], by decide, rfl⟩⟩,
    ⟨_, Submodule.subset_span ⟨![1, 0], by decide, rfl⟩⟩, rfl, rfl, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact (tensorRep_T_word q ![0, 1] (0 : Fin 1)).trans (by
      rw [exchanged_two]
      simp)
  · exact (tensorRep_T_word q ![1, 0] (0 : Fin 1)).trans (by
      rw [exchanged_two]
      simp)

end PermutationModuleSanity

end Published.Hecke
