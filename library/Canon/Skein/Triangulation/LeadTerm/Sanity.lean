import Canon.Lemmas.Surface.IntersectionSimpleDiagram
import Canon.Skein.Triangulation.LeadTerm
import Canon.Skein.Triangulation.Realization.Sanity

noncomputable section

open Set unitInterval CombinatorialTriangulation SurfaceFramedLink
open scoped Manifold

namespace LeadTermSanity

variable {X : Type*} [TopologicalSpace X] {F : Type*} [TopologicalSpace F] (R : Type*) [CommRing R]
  {n : ℕ} {Δ : CombinatorialTriangulation}

/-- `Z^k ↦ [k]`: the classical torus `Z_1(Σ, Δ)` to the group algebra `R[K_Δ]`. -/
def toGroupAlgebra (Δ : CombinatorialTriangulation) :
    Δ.BalancedChekhovFock R 1 →ₐ[R] AddMonoidAlgebra R Δ.balancedMaps :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun k => AddMonoidAlgebra.single k 1, by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [AddMonoidAlgebra.single_mul_single]
    · simp [AddMonoidAlgebra.one_def]⟩

theorem toGroupAlgebra_monomial (k : Δ.balancedMaps) :
    toGroupAlgebra R Δ (Δ.balancedMonomial R 1 k) = AddMonoidAlgebra.single k 1 := by
  rw [toGroupAlgebra, balancedMonomial, LinearMap.BilinForm.QuantumTorus.monomial,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem coeff_eq_zero_of_mem_span {S : Set Δ.balancedMaps} {z : Δ.BalancedChekhovFock R 1}
    (hz : z ∈ Submodule.span R (Δ.balancedMonomial R 1 '' S)) {l : Δ.balancedMaps} (hl : l ∉ S) :
    (toGroupAlgebra R Δ z).coeff l = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [toGroupAlgebra_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (by rintro rfl; exact hl hk)]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
  | smul r x _ hx =>
    rw [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx, smul_zero]

open Classical in
theorem leadingTerm_apply {α κ : Type*} [Preorder κ] (key : α → κ) (x : α →₀ R) (a : α) :
    Finsupp.leadingTerm key x a = if ∀ a' ∈ x.support, key a' ≤ key a then x a else 0 :=
  rfl

theorem lexKey_injective (idx : Δ.Edge ≃ Fin n) : Function.Injective (Δ.lexKey idx) :=
  WithBot.map_injective fun k k' h => Subtype.ext (funext fun e => by
    simpa using congrFun (toLex.injective h) (idx e))

theorem geometricIntersection_empty (α : Set F) : geometricIntersection α ∅ = 0 := by
  have key : geometricIntersection α (∅ : Set F) ≤
      ((Homeomorph.refl F : F → F) '' α ∩ (Homeomorph.refl F : F → F) '' (∅ : Set F)).encard := by
    rw [geometricIntersection_eq_iInf]
    exact iInf₂_le (fun _ _ => Homeomorph.refl F)
      (fun _ => ⟨continuous_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩)
  simpa using key

/-- The key is read on simple-diagram representatives: each coordinate is at most `i(e_j, L)` for
every simple diagram `L` in the class. Catches the key read on an arbitrary representative.
Catalogue: qt-def-leading-term-of-a-skein-element. -/
theorem diagramKey_le (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n)
    {L : FramedLink (F × Ioo (-1 : ℝ) 1)} (hL : IsSimpleDiagram L) (j : Fin n) :
    ofLex (T.diagramKey idx (Quot.mk _ L)) j ≤
      geometricIntersection (T.edge (idx.symm j)) (⋃ k, range (core L k)) := by
  exact le_trans (ENat.natCast_toNat_le_self _)
    (iInf_le (fun L' : {L' : FramedLink (F × Ioo (-1 : ℝ) 1) // IsSimpleDiagram L' ∧
      Quot.mk _ L' = Quot.mk FramedLink.Isotopic L} =>
        geometricIntersection (T.edge (idx.symm j)) (⋃ k, range (core L'.1 k))) ⟨L, hL, rfl⟩)

/-- The key of the empty diagram is `0`: `f_∅ = 0`.
Catalogue: qt-def-leading-term-of-a-skein-element. -/
theorem diagramKey_empty (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n) :
    T.diagramKey idx (Quot.mk _ (FramedLink.empty (F × Ioo (-1 : ℝ) 1))) = toLex 0 := by
  have h0 : (⋃ k, range (core (FramedLink.empty (F × Ioo (-1 : ℝ) 1)) k)) = ∅ :=
    iUnion_eq_empty.2 fun k => Empty.elim k
  have hs : IsSimpleDiagram (FramedLink.empty (F × Ioo (-1 : ℝ) 1)) :=
    ⟨fun k => Empty.elim k, fun p _ _ => Empty.elim p.1, fun k => Empty.elim k⟩
  change toLex _ = toLex _
  congr 1
  funext j
  have h : ((ofLex (T.diagramKey idx
      (Quot.mk _ (FramedLink.empty (F × Ioo (-1 : ℝ) 1)))) j : ℕ) : ℕ∞) ≤ 0 :=
    (diagramKey_le T idx hs j).trans_eq (by rw [h0, geometricIntersection_empty])
  exact Nat.le_zero.1 (by exact_mod_cast h)

section LeadTerm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} [ChartedSpace H F] [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1)) (A : Rˣ)
  (T : Δ.IdealRealization F)
  (idx : Δ.Edge ≃ Fin n) (b : Module.Basis (simpleDiagrams F) R (Kauffman.SkeinAlgebra F o R A))
  (hb : ∀ c, b c = Kauffman.SkeinAlgebra.of F o R A c.1.out)

/-- `lt(0) = 0`.
Catalogue: qt-def-leading-term-of-a-skein-element. -/
theorem leadTerm_zero : Kauffman.SkeinAlgebra.leadTerm R o A T idx b hb 0 = 0 := by
  have : Finsupp.leadingTerm (fun c => T.diagramKey idx c.1) (0 : simpleDiagrams F →₀ R) = 0 :=
    Finsupp.ext fun a => by rw [leadingTerm_apply]; split_ifs <;> rfl
  simp only [Kauffman.SkeinAlgebra.leadTerm, map_zero, this]

/-- A single term `r α` is its own lead term, coefficient included. Catches a lead term that
forgets the coefficient `c_i`.
Catalogue: qt-def-leading-term-of-a-skein-element. -/
theorem leadTerm_smul_basis (r : R) (c : simpleDiagrams F) :
    Kauffman.SkeinAlgebra.leadTerm R o A T idx b hb (r • b c) = r • b c := by
  classical
  simp only [Kauffman.SkeinAlgebra.leadTerm, map_smul, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  have : Finsupp.leadingTerm (fun c => T.diagramKey idx c.1) (Finsupp.single c r) =
      Finsupp.single c r := by
    ext a
    rw [leadingTerm_apply]
    split_ifs with h
    · rfl
    · rcases eq_or_ne a c with rfl | hac
      · exact absurd (fun a' ha' => by
          rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha')]) h
      · rw [Finsupp.single_apply, if_neg (Ne.symm hac)]
  rw [this, Finsupp.linearCombination_single]

/-- `lt(α + β) = β` when `f_α ≺ f_β`: the largest term is kept. Catches the least term.
Catalogue: qt-def-leading-term-of-a-skein-element. -/
theorem leadTerm_add_basis [Nontrivial R] (c c' : simpleDiagrams F)
    (h : T.diagramKey idx c.1 < T.diagramKey idx c'.1) :
    Kauffman.SkeinAlgebra.leadTerm R o A T idx b hb (b c + b c') = b c' := by
  classical
  have hne : c ≠ c' := by rintro rfl; exact lt_irrefl _ h
  have hval : ∀ a,
      (Finsupp.single c (1 : R) + Finsupp.single c' 1 : simpleDiagrams F →₀ R) a ≠ 0 ↔
        a = c ∨ a = c' := by
    intro a
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : c = a <;> by_cases h2 : c' = a <;> simp_all [eq_comm]
  simp only [Kauffman.SkeinAlgebra.leadTerm, map_add, Module.Basis.repr_self]
  have : Finsupp.leadingTerm (fun c => T.diagramKey idx c.1)
      (Finsupp.single c (1 : R) + Finsupp.single c' 1) = Finsupp.single c' 1 := by
    ext a
    rw [leadingTerm_apply]
    split_ifs with hp
    · by_cases hac : a = c
      · subst hac
        exact absurd (hp c' (Finsupp.mem_support_iff.2 ((hval c').2 (Or.inr rfl)))) (not_le.2 h)
      · simp [Finsupp.single_apply, Ne.symm hac]
    · have hac' : a ≠ c' := by
        rintro rfl
        refine hp fun a' ha' => ?_
        rcases (hval a').1 (Finsupp.mem_support_iff.1 ha') with rfl | rfl
        exacts [h.le, le_rfl]
      simp [Ne.symm hac']
  rw [this, Finsupp.linearCombination_single, one_smul]

end LeadTerm

theorem lexValuation_eq_of (idx : Δ.Edge ≃ Fin n) (z : Δ.BalancedChekhovFock R 1)
    (l : Δ.balancedMaps)
    (hz : z ∈ Submodule.span R (Δ.balancedMonomial R 1 '' {k | Δ.lexKey idx k ≤ Δ.lexKey idx l}))
    (hl : (toGroupAlgebra R Δ z).coeff l ≠ 0) : Δ.lexValuation R 1 idx z = l := by
  have hmem : ∀ k₁ : WithBot Δ.balancedMaps, z ∈ Submodule.span R
      (Δ.balancedMonomial R 1 '' {k | Δ.lexKey idx k ≤ Δ.lexKey idx k₁}) →
        Δ.lexKey idx l ≤ Δ.lexKey idx k₁ :=
    fun k₁ hk₁ => by_contra fun h => hl (coeff_eq_zero_of_mem_span R hk₁ h)
  dsimp only [lexValuation]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h.choose_spec
    exact lexKey_injective idx (le_antisymm (h2 _ hz) (hmem _ h1))
  · exact (h ⟨l, hz, hmem⟩).elim

/-- `v(Z^k) = k`: the trace valuation of a monomial is its exponent.
Catalogue: qt-def-the-valuation-induced-by-the-quantum-trace. -/
theorem lexValuation_monomial [Nontrivial R] (idx : Δ.Edge ≃ Fin n) (k : Δ.balancedMaps) :
    Δ.lexValuation R 1 idx (Δ.balancedMonomial R 1 k) = k :=
  lexValuation_eq_of R idx _ k (Submodule.subset_span ⟨k, le_refl (Δ.lexKey idx k), rfl⟩) (by
    rw [toGroupAlgebra_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    exact one_ne_zero)

/-- `v(Z^k + Z^l) = l` when `k ≺_I l`: the maximum of the support. Catches the minimum.
Catalogue: qt-def-the-valuation-induced-by-the-quantum-trace. -/
theorem lexValuation_monomial_add [Nontrivial R] (idx : Δ.Edge ≃ Fin n) (k l : Δ.balancedMaps)
    (h : Δ.lexKey idx k < Δ.lexKey idx l) :
    Δ.lexValuation R 1 idx (Δ.balancedMonomial R 1 k + Δ.balancedMonomial R 1 l) = l := by
  have hkl : k ≠ l := by rintro rfl; exact lt_irrefl _ h
  refine lexValuation_eq_of R idx _ l (Submodule.add_mem _
    (Submodule.subset_span ⟨k, h.le, rfl⟩)
    (Submodule.subset_span ⟨l, le_refl (Δ.lexKey idx l), rfl⟩)) ?_
  rw [map_add, toGroupAlgebra_monomial, toGroupAlgebra_monomial, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, Finsupp.single_apply, if_neg hkl, zero_add]
  exact one_ne_zero

/-- `v(0) = -∞` for the torus valuation.
Catalogue: qt-def-the-valuation-induced-by-the-quantum-trace. -/
theorem lexValuation_zero (ω : Rˣ) (idx : Δ.Edge ≃ Fin n) : Δ.lexValuation R ω idx 0 = ⊥ := by
  dsimp only [lexValuation]
  split_ifs with h
  · obtain ⟨-, h2⟩ := h.choose_spec
    have : Δ.lexKey idx h.choose ≤ ⊥ := h2 ⊥ (Submodule.zero_mem _)
    exact WithBot.map_eq_bot_iff.1 (le_bot_iff.1 this)
  · rfl

/-- `Z^{k'}` is a lower order term of `Z^k` exactly when `k' < k` on the edges (`k' ≤ k`,
`k' ≠ k`): not `Z^k` itself, nor an incomparable `Z^{k'}`. Catches `≤` for `<` and
⸢not above `k`⸣ for ⸢below `k`⸣.
Catalogue: qt-not-l-t-lower-order-terms-in-the-quantum-trace-expansion. -/
theorem monomial_mem_lowerOrderTerms_iff [Nontrivial R] (k k' : Δ.balancedMaps) :
    Δ.balancedMonomial R 1 k' ∈ Δ.lowerOrderTerms R 1 k ↔ k'.1 < k.1 := by
  refine ⟨fun hm => by_contra fun h => ?_, fun h => Submodule.subset_span ⟨k', h, rfl⟩⟩
  have := coeff_eq_zero_of_mem_span R hm (l := k') h
  rw [toGroupAlgebra_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  exact one_ne_zero this

/-- The lower order terms below `Z^k` contain `Z^{k'}` for every `k' < k`, at every `ω`. Catches the
order reversed.
Catalogue: qt-not-l-t-lower-order-terms-in-the-quantum-trace-expansion. -/
theorem monomial_mem_lowerOrderTerms (ω : Rˣ) {k k' : Δ.balancedMaps} (h : k'.1 < k.1) :
    Δ.balancedMonomial R ω k' ∈ Δ.lowerOrderTerms R ω k :=
  Submodule.subset_span ⟨k', h, rfl⟩

end LeadTermSanity
