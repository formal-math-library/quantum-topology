import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Separation

/-!
# The homogeneous parts of the quasi-R-matrix do not depend on the word

For `q` not a root of unity the product of the q-exponentials along two reduced words of the longest
element has in each degree `β` the same component in `U⁺ ⊗ U⁻`: on `V(l) ⊗ V(l)` both products
intertwine the `F i` and fix `v ⊗ w` for the generator `v`, hence agree, and the modules with
`β ≤ l` separate the degree `β`.

## Main statements

* `Canon.QuantumGroup.sum_quasiRMonomial_eq`: independence of the word, degree by degree.
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

variable (D q) in
/-- The term of the quasi-R-matrix of the word at the exponents `m`. -/
def quasiRMonomial (w : List I) (m : Fin w.length → ℕ) :
    QuantumGroup D.rootLattice q ⊗[k] QuantumGroup D.rootLattice q :=
  (∏ r, quasiRCoefficient (q ^ D.d (w.get r)) (m r)) •
    ((List.ofFn fun r => rootVectorE D.rootLattice q w r ^ m r).prod ⊗ₜ
      (List.ofFn fun r => rootVectorF D.rootLattice q w r ^ m r).prod)

/-- Exponents of bounded degree are bounded. -/
lemma finite_setOf_sum_wordRoot (hD : D.IsFiniteType) {w : List I} (hw : D.IsReducedWord w)
    (β : I →₀ ℤ) : {m : Fin w.length → ℕ | ∑ r, m r • D.wordRoot w r = β}.Finite := by
  refine (Set.Finite.pi' fun _ => Set.finite_Iic (∑ i ∈ β.support, β i).toNat).subset
    fun m hm r => ?_
  obtain ⟨i, hi⟩ : ∃ i, D.wordRoot w r i ≠ 0 := by
    by_contra! h
    exact CartanDatum.wordRoot_ne_zero w r (Finsupp.ext h)
  have h1 : 1 ≤ D.wordRoot w r i := lt_of_le_of_ne (hw.wordRoot_nonneg hD r i) (Ne.symm hi)
  have hnn : ∀ j, 0 ≤ β j := fun j => by
    rw [← hm, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun s _ => by
      rw [Finsupp.smul_apply]; exact nsmul_nonneg (hw.wordRoot_nonneg hD s j) _
  have h2 : (m r : ℤ) ≤ β i := by
    rw [← hm, Finsupp.finsetSum_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun s _ => ?_) (Finset.mem_univ r))
    · rw [Finsupp.smul_apply, nsmul_eq_mul]
      exact le_mul_of_one_le_right (by positivity) h1
    · rw [Finsupp.smul_apply]; exact nsmul_nonneg (hw.wordRoot_nonneg hD s i) _
  have h3 : β i ≤ ∑ j ∈ β.support, β j := by
    by_cases h : i ∈ β.support
    · exact Finset.single_le_sum (fun j _ => hnn j) h
    · rw [notMem_support_iff.1 h]; exact Finset.sum_nonneg fun j _ => hnn j
  have := hnn i
  refine Set.mem_Iic.2 ?_
  omega

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)

include hq hD

/-- The root vectors of a reduced word come from homogeneous elements of the half. -/
lemma exists_halfRootVectors {w : List I} (hw : D.IsReducedWord w) :
    ∃ P Q : Fin w.length → Pos D q, ∀ r,
      P r ∈ Pos.degreePart D q (D.wordRoot w r) ∧ Q r ∈ Pos.degreePart D q (D.wordRoot w r) ∧
      posHom D q (P r) = rootVectorE D.rootLattice q w r ∧
      negHom D q (Q r) = rootVectorF D.rootLattice q w r := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw
  choose c _ hc using exists_rootVectorF_eq_smul_flipHom hq hD hw
  exact ⟨B.vec, fun r => c r • B.vec r, fun r => ⟨B.mem_degree r,
    Submodule.smul_mem _ _ (B.mem_degree r), B.posHom_vec r,
    by rw [hc, map_smul, ← B.posHom_vec, flipHom_posHom]⟩⟩

omit hq hD in
/-- An ordered product of powers of homogeneous elements is homogeneous. -/
lemma prod_pow_mem_degreePart : ∀ {n : ℕ} (P : Fin n → Pos D q) (δ : Fin n → I →₀ ℤ),
    (∀ r, P r ∈ Pos.degreePart D q (δ r)) → ∀ m : Fin n → ℕ,
      (List.ofFn fun r => P r ^ m r).prod ∈ Pos.degreePart D q (∑ r, m r • δ r)
  | 0, P, δ, _, m => by simpa using Pos.one_mem_degreePart
  | n + 1, P, δ, h, m => by
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    refine Pos.mul_mem_degreePart ?_
      (prod_pow_mem_degreePart _ _ (fun r => h r.succ) fun r => m r.succ)
    induction m 0 with
    | zero => simpa using Pos.one_mem_degreePart
    | succ a ih => rw [pow_succ, succ_nsmul]; exact Pos.mul_mem_degreePart ih (h 0)

section Module

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V] [FiniteDimensional k V]

/-- An element that shifts all weights by the same non-zero amount acts nilpotently. -/
lemma exists_pow_smul_eq_zero (hV : IsTypeOne D q V) {u : QuantumGroup D.rootLattice q}
    {δ : I →₀ ℤ} (hδ : δ ≠ 0) (hu : ∀ μ, ∀ v ∈ weightSpace D q V μ,
      u • v ∈ weightSpace D q V (μ + D.weightLattice.rootHom δ)) :
    ∃ N, ∀ n, N ≤ n → ∀ v : V, u ^ n • v = 0 := by
  set W := {μ : I → ℤ | weightSpace D q V μ ≠ ⊥}
  have hW : W.Finite := finite_weights hq
  have hS : (⋃ μ ∈ W, {n : ℕ | μ + D.weightLattice.rootHom (n • δ) ∈ W}).Finite := by
    refine hW.biUnion fun μ _ => hW.preimage fun a _ b _ e => ?_
    have e' := congrFun (congrArg DFunLike.coe (hD.rootHom_injective (add_left_cancel e)))
    obtain ⟨i, hi⟩ : ∃ i, δ i ≠ 0 := by
      by_contra! h
      exact hδ (Finsupp.ext h)
    have := e' i
    simp only [Finsupp.smul_apply, nsmul_eq_mul, mul_eq_mul_right_iff, or_iff_left hi] at this
    exact_mod_cast this
  obtain ⟨N, hN⟩ := hS.bddAbove
  refine ⟨N + 1, fun n hn v => ?_⟩
  have hpow : ∀ a : ℕ, ∀ μ, ∀ v ∈ weightSpace D q V μ,
      u ^ a • v ∈ weightSpace D q V (μ + D.weightLattice.rootHom (a • δ)) := by
    intro a
    induction a with
    | zero => intro μ v hv; simpa using hv
    | succ a ih =>
      intro μ v hv
      rw [pow_succ', mul_smul, succ_nsmul, map_add, ← add_assoc]
      exact hu _ _ (ih μ v hv)
  have hv : v ∈ ⨆ μ, weightSpace D q V μ := by
    rw [show ⨆ μ, weightSpace D q V μ = ⊤ from hV]; trivial
  refine Submodule.iSup_induction _ (motive := fun v => u ^ n • v = 0) hv (fun μ v hv => ?_)
    (smul_zero _) (fun a b ha hb => by rw [smul_add, ha, hb, add_zero])
  by_cases hμ : μ ∈ W
  · by_contra hne
    exact absurd (hN (Set.mem_biUnion hμ
      ((Submodule.ne_bot_iff _).2 ⟨_, hpow n μ v hv, hne⟩))) (by omega)
  · have h0 : weightSpace D q V μ = ⊥ := not_not.1 hμ
    rw [h0, Submodule.mem_bot] at hv
    rw [hv, smul_zero]

variable (D q V) in
omit hq hD [FiniteDimensional k V] in
/-- The action on the first tensor factor. -/
def actFirst : QuantumGroup D.rootLattice q →ₐ[k] Module.End k (V ⊗[k] V) :=
  (Module.End.rTensorAlgHom k V V).comp (Algebra.lsmul k k V)

variable (D q V) in
omit hq hD [FiniteDimensional k V] in
/-- The action on the second tensor factor. -/
def actSecond : QuantumGroup D.rootLattice q →ₐ[k] Module.End k (V ⊗[k] V) :=
  (Module.End.lTensorAlgHom k V V).comp (Algebra.lsmul k k V)

omit hq hD [FiniteDimensional k V] in
/-- The action on the first factor, on a pure tensor. -/
@[simp] lemma actFirst_tmul (u : QuantumGroup D.rootLattice q) (a b : V) :
    actFirst D q V u (a ⊗ₜ b) = (u • a) ⊗ₜ b := rfl

omit hq hD [FiniteDimensional k V] in
/-- The action on the second factor, on a pure tensor. -/
@[simp] lemma actSecond_tmul (u : QuantumGroup D.rootLattice q) (a b : V) :
    actSecond D q V u (a ⊗ₜ b) = a ⊗ₜ (u • b) := rfl

omit hq hD [FiniteDimensional k V] in
/-- The two actions commute. -/
lemma commute_actFirst_actSecond (x y : QuantumGroup D.rootLattice q) :
    Commute (actFirst D q V x) (actSecond D q V y) := TensorProduct.ext' fun a b => by simp

omit [FiniteDimensional k V] hq hD in
/-- The truncated quasi-R-matrix on a pure tensor. -/
lemma quasiRMatrix_apply (w : List I) (N : ℕ) (a b : V) :
    quasiRMatrix (actFirst D q V) (actSecond D q V) N w (a ⊗ₜ b) =
      ∑ m : Fin w.length → Fin N, (∏ r, quasiRCoefficient (q ^ D.d (w.get r)) (m r : ℕ)) •
        (((List.ofFn fun r => rootVectorE D.rootLattice q w r ^ (m r : ℕ)).prod • a) ⊗ₜ[k]
          ((List.ofFn fun r => rootVectorF D.rootLattice q w r ^ (m r : ℕ)).prod • b)) := by
  rw [quasiRMatrix]
  simp only [← Fin.sum_univ_eq_sum_range]
  rw [prod_ofFn_sum_eq, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prod_ofFn_smul_mul _ _ _ fun r t => commute_actFirst_actSecond _ _, LinearMap.smul_apply]
  congr 1
  have hl : ∀ (φ : QuantumGroup D.rootLattice q →ₐ[k] Module.End k (V ⊗[k] V))
      (f : Fin w.length → QuantumGroup D.rootLattice q),
      (List.ofFn fun r => φ (f r)).prod = φ (List.ofFn f).prod := fun φ f => by
    rw [map_list_prod, List.map_ofFn]; rfl
  rw [hl, hl, Module.End.mul_apply, actSecond_tmul, actFirst_tmul]

variable (V) in
/-- A bound for the nilpotency of the root vectors of a word. -/
lemma exists_isRootNilpotent (hV : IsTypeOne D q V) {w : List I} (hw : D.IsReducedWord w) :
    ∃ N, ∀ M, N ≤ M → IsRootNilpotent (actFirst D q V) (actSecond D q V) M w := by
  obtain ⟨P, Q, h⟩ := exists_halfRootVectors hq hD hw
  have h1 : ∀ r, ∃ N, ∀ n, N ≤ n → ∀ v : V, rootVectorE D.rootLattice q w r ^ n • v = 0 :=
    fun r => exists_pow_smul_eq_zero hq hD hV (CartanDatum.wordRoot_ne_zero w r) fun μ v hv => by
      rw [← (h r).2.2.1]; exact posHom_smul_mem_weightSpace hv (h r).1
  have h2 : ∀ r, ∃ N, ∀ n, N ≤ n → ∀ v : V, rootVectorF D.rootLattice q w r ^ n • v = 0 :=
    fun r => exists_pow_smul_eq_zero hq hD hV (neg_ne_zero.2 (CartanDatum.wordRoot_ne_zero w r))
      fun μ v hv => by
        rw [← (h r).2.2.2, map_neg, ← sub_eq_add_neg]
        exact negHom_smul_mem_weightSpace hv (h r).2.1
  choose a ha using h1
  choose b hb using h2
  refine ⟨Finset.univ.sup a + Finset.univ.sup b, fun M hM r => ?_⟩
  have := Finset.le_sup (f := a) (Finset.mem_univ r)
  have := Finset.le_sup (f := b) (Finset.mem_univ r)
  exact ⟨TensorProduct.ext' fun x y => by
      rw [actFirst_tmul, ha r M (by omega), zero_tmul, LinearMap.zero_apply],
    TensorProduct.ext' fun x y => by
      rw [actSecond_tmul, hb r M (by omega), tmul_zero, LinearMap.zero_apply]⟩

end Module

section Dominant

variable {l : I → ℤ} (hl : D.weightLattice.IsDominant l)

include hl

omit hl in
/-- The truncated quasi-R-matrix fixes `v ⊗ x` for the generator `v`. -/
lemma quasiRMatrix_apply_generator {w : List I} (hw : D.IsReducedWord w) {N : ℕ} (hN : 0 < N)
    (x : DominantModule D q l) :
    quasiRMatrix (actFirst D q _) (actSecond D q _) N w (dominantGenerator D q l ⊗ₜ x) =
      dominantGenerator D q l ⊗ₜ x := by
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  obtain ⟨P, Q, h⟩ := exists_halfRootVectors hq hD hw
  have : NeZero N := ⟨hN.ne'⟩
  rw [quasiRMatrix_apply, Finset.sum_eq_single (fun _ => (0 : Fin N))]
  · simp [quasiRCoefficient, qFactorial_zero]
  · intro m _ hm
    suffices h0 : (List.ofFn fun r => rootVectorE D.rootLattice q w r ^ (m r : ℕ)).prod •
        dominantGenerator D q l = 0 by rw [h0, zero_tmul, smul_zero]
    have hP : (List.ofFn fun r => rootVectorE D.rootLattice q w r ^ (m r : ℕ)).prod =
        posHom D q (List.ofFn fun r => P r ^ (m r : ℕ)).prod := by
      rw [map_list_prod, List.map_ofFn]
      exact congrArg List.prod (congrArg List.ofFn (funext fun r => by simp [(h r).2.2.1]))
    by_contra hne
    have hmem := posHom_smul_mem_weightSpace hv
      (prod_pow_mem_degreePart P _ (fun r => (h r).1) fun r => (m r : ℕ))
    rw [← hP] at hmem
    obtain ⟨η, hη, e⟩ := hasWeightsBelow_of_generated hv hE hgen hq _
      ((Submodule.ne_bot_iff _).2 ⟨_, hmem, hne⟩)
    have e0 : (∑ r, (m r : ℕ) • D.wordRoot w r) + η = 0 := hD.rootHom_injective (by
      rw [map_add, map_zero]; linear_combination (norm := module) e)
    have hz : ∑ r, (m r : ℕ) • D.wordRoot w r = 0 := le_antisymm
      (e0 ▸ le_add_of_nonneg_right hη)
      (Finset.sum_nonneg fun r _ => nsmul_nonneg (hw.wordRoot_nonneg hD r) _)
    refine hm (funext fun r => Fin.ext ?_)
    have := (Finset.sum_eq_zero_iff_of_nonneg
      fun r _ => nsmul_nonneg (hw.wordRoot_nonneg hD r) _).1 hz r (Finset.mem_univ r)
    simpa [CartanDatum.wordRoot_ne_zero] using (smul_eq_zero.1 this)
  · simp

/-- On the square of `V(l)` the quasi-R-matrix does not depend on the word. -/
lemma quasiRMatrix_eq_of_isLongestWord {w w' : List I} (hw : D.IsLongestWord w)
    (hw' : D.IsLongestWord w') :
    ∃ N₀, ∀ N, N₀ ≤ N →
      quasiRMatrix (actFirst D q (DominantModule D q l)) (actSecond D q _) N w =
        quasiRMatrix (actFirst D q (DominantModule D q l)) (actSecond D q _) N w' := by
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  have := finiteDimensional_dominantModule hl hq hD
  have hV := isTypeOne_of_generated hv hE hgen
  obtain ⟨a, ha⟩ := exists_isRootNilpotent hq hD (DominantModule D q l) hV hw.1
  obtain ⟨b, hb⟩ := exists_isRootNilpotent hq hD (DominantModule D q l) hV hw'.1
  refine ⟨a + b + 1, fun N hN => ?_⟩
  set v := dominantGenerator D q l
  set X := quasiRMatrix (actFirst D q (DominantModule D q l)) (actSecond D q _) N w -
    quasiRMatrix (actFirst D q (DominantModule D q l)) (actSecond D q _) N w'
  have hXF : ∀ j, X * (actFirst D q _ (F j) + actFirst D q _ (K (-D.rootLattice.root j)) *
      actSecond D q _ (F j)) =
      (actFirst D q _ (F j) + actFirst D q _ (Ki j) * actSecond D q _ (F j)) * X := fun j => by
    have e := quasiRMatrix_mul_F hq hD hw commute_actFirst_actSecond (ha N (by omega)) j
    have e' := quasiRMatrix_mul_F hq hD hw' commute_actFirst_actSecond (hb N (by omega)) j
    refine LinearMap.ext fun z => ?_
    have ez := LinearMap.congr_fun e z
    have ez' := LinearMap.congr_fun e' z
    simp only [Module.End.mul_apply] at ez ez'
    simp only [X, Module.End.mul_apply, LinearMap.sub_apply, ez, ez', map_sub]
  have hword : ∀ (u : List I) (x : DominantModule D q l),
      X ((negHom D q (u.map (theta D q)).prod • v) ⊗ₜ x) = 0 := by
    intro u
    induction u with
    | nil =>
      intro x
      simp only [List.map_nil, List.prod_nil, map_one, one_smul, X, LinearMap.sub_apply, v,
        quasiRMatrix_apply_generator hq hD hw.1 (by omega : 0 < N),
        quasiRMatrix_apply_generator hq hD hw'.1 (by omega : 0 < N), sub_self]
    | cons j u ih =>
      intro x
      rw [List.map_cons, List.prod_cons, map_mul, negHom_theta, mul_smul]
      have hz := negHom_smul_mem_weightSpace hv (Pos.word_mem_degreePart (D := D) (q := q) u)
      generalize negHom D q (u.map (theta D q)).prod • v = z at ih hz ⊢
      have e := LinearMap.congr_fun (hXF j) (z ⊗ₜ x)
      simp only [Module.End.mul_apply, LinearMap.add_apply, actFirst_tmul, actSecond_tmul,
        map_add, ih, map_zero, add_zero, K_smul_of_mem_weightSpace hz, ← smul_tmul',
        map_smul, smul_zero] at e
      exact e
  refine sub_eq_zero.1 (TensorProduct.ext' fun a x => ?_)
  obtain ⟨a, rfl⟩ := (singularSubmodule D q l).mkQ_surjective a
  obtain ⟨y, rfl⟩ := (Verma.mk D q l).surjective a
  rw [← mul_one y, ← Verma.negHom_smul, map_smul, LinearMap.zero_apply]
  refine LinearMap.congr_fun (Pos.linearMap_ext_degree
    (f := X ∘ₗ ((TensorProduct.mk k _ _).flip x) ∘ₗ
      ((LinearMap.toSpanSingleton (QuantumGroup D.rootLattice q) _ v).restrictScalars k) ∘ₗ
        (negHom D q).toLinearMap) (g := 0) fun μ z hz => ?_) y
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨u, -, rfl⟩ := hz; exact hword u x
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, ha]

end Dominant

/-- The component of degree `β` of the quasi-R-matrix is the same for all words of the longest
element. -/
theorem sum_quasiRMonomial_eq {w w' : List I} (hw : D.IsLongestWord w) (hw' : D.IsLongestWord w')
    (β : I →₀ ℤ) {s : Finset (Fin w.length → ℕ)} {s' : Finset (Fin w'.length → ℕ)}
    (hs : ∀ m, m ∈ s ↔ ∑ r, m r • D.wordRoot w r = β)
    (hs' : ∀ m, m ∈ s' ↔ ∑ r, m r • D.wordRoot w' r = β) :
    ∑ m ∈ s, quasiRMonomial D q w m = ∑ m ∈ s', quasiRMonomial D q w' m := by
  classical
  let l : I → ℤ := fun i => max (β i) 0
  have hl : D.weightLattice.IsDominant l := fun i => le_max_right _ _
  have hβ : ∀ i, β i ≤ l i := fun i => le_max_left _ _
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  have hfd := finiteDimensional_dominantModule hl hq hD
  set V := DominantModule D q l
  set v : V := dominantGenerator D q l
  obtain ⟨N₀, hN₀⟩ := quasiRMatrix_eq_of_isLongestWord hq hD hl hw hw'
  -- a form that is one on the generator and zero on the other weights
  obtain ⟨ε, hεv, hεμ⟩ : ∃ ε : Module.Dual k V, ε v = 1 ∧
      ∀ μ ≠ l, ∀ z ∈ weightSpace D q V μ, ε z = 0 := by
    have hnot : v ∉ ⨆ (μ) (_ : μ ≠ l), weightSpace D q V μ := fun h =>
      generator_ne_zero hl hq (Submodule.disjoint_def.1 (iSupIndep_weightSpace hq l) v hv h)
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    refine ⟨(f v)⁻¹ • f, by simp [inv_mul_cancel₀ hf], fun μ hμ z hz => ?_⟩
    have : f z ∈ (⨆ (ν) (_ : ν ≠ l), weightSpace D q V ν).map f :=
      ⟨z, Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hz), rfl⟩
    rw [hf0, Submodule.mem_bot] at this
    simp [this]
  obtain ⟨P, Q, hPQ⟩ := exists_halfRootVectors hq hD hw.1
  obtain ⟨P', Q', hPQ'⟩ := exists_halfRootVectors hq hD hw'.1
  -- read in the half
  let x : ∀ {n : ℕ} (P : Fin n → Pos D q) (_ : Fin n → ℕ), Pos D q :=
    fun P m => (List.ofFn fun r => P r ^ m r).prod
  suffices key : ∀ φ : Module.Dual k (Pos.degreePart D q β), ∀ ψ : Pos D q →ₗ[k] k,
      (∀ z : Pos.degreePart D q β, ψ z = φ z) →
      ∑ m ∈ s, ((∏ r, quasiRCoefficient (q ^ D.d (w.get r)) (m r)) * ψ (x P m)) • x Q m =
        ∑ m ∈ s', ((∏ r, quasiRCoefficient (q ^ D.d (w'.get r)) (m r)) * ψ (x P' m)) • x Q' m by
    have hz : ∀ {w : List I} (hw : D.IsLongestWord w) (P Q : Fin w.length → Pos D q)
        (hPQ : ∀ r, P r ∈ Pos.degreePart D q (D.wordRoot w r) ∧
          Q r ∈ Pos.degreePart D q (D.wordRoot w r) ∧
          posHom D q (P r) = rootVectorE D.rootLattice q w r ∧
          negHom D q (Q r) = rootVectorF D.rootLattice q w r) (m : Fin w.length → ℕ),
        quasiRMonomial D q w m = TensorProduct.map (posHom D q).toLinearMap
          (negHom D q).toLinearMap
            ((∏ r, quasiRCoefficient (q ^ D.d (w.get r)) (m r)) • (x P m ⊗ₜ x Q m)) := by
      intro w hw P Q hPQ m
      simp [quasiRMonomial, x, map_list_prod, List.map_ofFn, Function.comp_def,
        fun r => (hPQ r).2.2.1, fun r => (hPQ r).2.2.2]
    rw [Finset.sum_congr rfl fun m _ => hz hw P Q hPQ m,
      Finset.sum_congr rfl fun m _ => hz hw' P' Q' hPQ' m, ← map_sum, ← map_sum]
    congr 1
    let b := Module.finBasis k (Pos.degreePart D q β)
    have expand : ∀ {w : List I} (P Q : Fin w.length → Pos D q)
        (hP : ∀ r, P r ∈ Pos.degreePart D q (D.wordRoot w r)) (s : Finset (Fin w.length → ℕ))
        (hs : ∀ m, m ∈ s ↔ ∑ r, m r • D.wordRoot w r = β) (c : (Fin w.length → ℕ) → k),
        ∑ m ∈ s, c m • (x P m ⊗ₜ[k] x Q m) =
          ∑ j, (b j : Pos D q) ⊗ₜ[k] ∑ m ∈ s,
            (c m * (b.coord j ∘ₗ ((Pos.degreeProj D q β).codRestrict _
              fun z => Pos.degreeProj_mem β z)) (x P m)) • x Q m := by
      intro w P Q hP s hs c
      simp only [tmul_sum, tmul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmem : x P m ∈ Pos.degreePart D q β :=
        (hs m).1 hm ▸ prod_pow_mem_degreePart P _ hP m
      have e : x P m = ∑ j, (b.coord j ∘ₗ ((Pos.degreeProj D q β).codRestrict _
          fun z => Pos.degreeProj_mem β z)) (x P m) • (b j : Pos D q) := by
        have h := congrArg (Subtype.val : Pos.degreePart D q β → Pos D q)
          (b.sum_repr ⟨x P m, hmem⟩)
        simpa [Pos.degreeProj_of_mem hmem, LinearMap.codRestrict, -Module.Basis.sum_repr]
          using h.symm
      conv_lhs => rw [e, sum_tmul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_tmul', smul_smul, ← smul_tmul']
    rw [expand P Q (fun r => (hPQ r).1) s hs, expand P' Q' (fun r => (hPQ' r).1) s' hs']
    refine Finset.sum_congr rfl fun j _ => congrArg ((b j : Pos D q) ⊗ₜ[k] ·) ?_
    exact key (b.coord j) _ fun z => by simp [Pos.degreeProj_of_mem z.2, LinearMap.codRestrict]
  intro φ ψ hψ
  obtain ⟨u, hu, hφu⟩ := exists_posHom_smul_eq hl hq hD hβ φ
  refine sub_eq_zero.1 (eq_zero_of_negHom_smul_generator hl hq hβ (sub_mem
    (sum_mem fun m hm => Submodule.smul_mem _ _
      ((hs m).1 hm ▸ prod_pow_mem_degreePart Q _ (fun r => (hPQ r).2.1) m))
    (sum_mem fun m hm => Submodule.smul_mem _ _
      ((hs' m).1 hm ▸ prod_pow_mem_degreePart Q' _ (fun r => (hPQ' r).2.1) m))) ?_)
  rw [map_sub, sub_smul, sub_eq_zero]
  -- both sides are the image of `u ⊗ v`, read on the generator in the first factor
  have reading : ∀ {w : List I} (hw : D.IsLongestWord w) (P Q : Fin w.length → Pos D q)
      (hPQ : ∀ r, P r ∈ Pos.degreePart D q (D.wordRoot w r) ∧
        Q r ∈ Pos.degreePart D q (D.wordRoot w r) ∧
        posHom D q (P r) = rootVectorE D.rootLattice q w r ∧
        negHom D q (Q r) = rootVectorF D.rootLattice q w r) (s : Finset (Fin w.length → ℕ))
      (hs : ∀ m, m ∈ s ↔ ∑ r, m r • D.wordRoot w r = β) (N : ℕ)
      (hN : ∀ m ∈ s, ∀ r, m r < N),
      negHom D q (∑ m ∈ s,
        ((∏ r, quasiRCoefficient (q ^ D.d (w.get r)) (m r)) * ψ (x P m)) • x Q m) • v =
        (TensorProduct.lid k V).toLinearMap (ε.rTensor V
          (quasiRMatrix (A := Module.End k (V ⊗[k] V)) (actFirst D q V) (actSecond D q V) N w
            (u ⊗ₜ v))) := by
    intro w hw P Q hPQ s hs N hN
    rw [quasiRMatrix_apply, map_sum, map_sum, map_sum, Finset.sum_smul]
    let val : (Fin w.length → Fin N) → Fin w.length → ℕ := fun m r => m r
    have hval : Function.Injective val := fun a b e => funext fun r => Fin.ext (congrFun e r)
    rw [show s = (Finset.univ.filter fun m => val m ∈ s).image val from by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hm => ⟨fun r => ⟨m r, hN m hm r⟩, hm, rfl⟩,
        fun ⟨a, ha, e⟩ => e ▸ ha⟩,
      Finset.sum_image fun a _ b _ e => hval e]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    set n := val m
    have hE : (List.ofFn fun r => rootVectorE D.rootLattice q w r ^ (m r : ℕ)).prod =
        posHom D q (x P n) := by
      simp [x, n, val, map_list_prod, List.map_ofFn, Function.comp_def, fun r => (hPQ r).2.2.1]
    have hF : (List.ofFn fun r => rootVectorF D.rootLattice q w r ^ (m r : ℕ)).prod =
        negHom D q (x Q n) := by
      simp [x, n, val, map_list_prod, List.map_ofFn, Function.comp_def, fun r => (hPQ r).2.2.2]
    rw [hE, hF]
    simp only [map_smul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      smul_smul]
    split_ifs with hn
    · have hmem : x P n ∈ Pos.degreePart D q β :=
        (hs n).1 hn ▸ prod_pow_mem_degreePart P _ (fun r => (hPQ r).1) n
      rw [hψ ⟨_, hmem⟩, hφu ⟨_, hmem⟩, map_smul, smul_eq_mul, hεv, mul_one, smul_assoc]
    · rw [hεμ _ (fun e => hn ((hs n).2 ?_)) _ (posHom_smul_mem_weightSpace hu
        (prod_pow_mem_degreePart P _ (fun r => (hPQ r).1) n)), mul_zero, zero_smul]
      exact hD.rootHom_injective (by linear_combination (norm := module) e)
  set N := N₀ + (s.sup fun m => Finset.univ.sup m) + (s'.sup fun m => Finset.univ.sup m) + 1
  have hbd : ∀ {n : ℕ} (t : Finset (Fin n → ℕ)), ∀ m ∈ t, ∀ r,
      m r ≤ t.sup fun m => Finset.univ.sup m := fun t m hm r =>
    (Finset.le_sup (Finset.mem_univ r)).trans (Finset.le_sup (f := fun m => Finset.univ.sup m) hm)
  rw [reading hw P Q hPQ s hs N fun m hm r => by have := hbd s m hm r; omega,
    reading hw' P' Q' hPQ' s' hs' N fun m hm r => by have := hbd s' m hm r; omega,
    hN₀ N (by omega)]

end Canon.QuantumGroup

end
