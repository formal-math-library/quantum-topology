import Canon.Skein.Algebra.LocalBasis

noncomputable section

open Set unitInterval SurfaceFramedLink CombinatorialTriangulation Kauffman
open scoped Manifold ContDiff

namespace LocalBasisSanity

local notation "𝕀" => Ioo (-1 : ℝ) 1

/-- `res(f + f') = res f + res f'`: the residue map is additive on colourings.
Catalogue: qt-def-residue-map-on-admissible-colorings-and-on-skeins. -/
theorem residue_add (Δ : CombinatorialTriangulation) (N : ℕ) (f f' : Δ.Edge → ℕ) :
    Δ.residue N (f + f') = Δ.residue N f + Δ.residue N f' := by
  funext e
  exact Nat.cast_add (f e) (f' e)

/-- `res f = 0` exactly when `N` divides every colour `f(e)`.
Catalogue: qt-def-residue-map-on-admissible-colorings-and-on-skeins. -/
theorem residue_eq_zero_iff (Δ : CombinatorialTriangulation) (N : ℕ) (f : Δ.Edge → ℕ) :
    Δ.residue N f = 0 ↔ ∀ e, N ∣ f e := by
  constructor
  · intro h e
    exact (ZMod.natCast_eq_zero_iff _ _).1 (congrFun h e)
  · intro h
    funext e
    exact (ZMod.natCast_eq_zero_iff _ _).2 (h e)

/-- The constant colouring `3` has residue `1` modulo `2` on every edge.
Catalogue: qt-def-residue-map-on-admissible-colorings-and-on-skeins. -/
theorem residue_two_three (Δ : CombinatorialTriangulation) :
    Δ.residue 2 (fun _ => 3) = fun _ => 1 := by
  funext e
  show ((3 : ℕ) : ZMod 2) = 1
  decide

variable {Δ : CombinatorialTriangulation} {n : ℕ}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (R : Type*) [CommRing R] (A : Rˣ)

/-- The residue of a basis diagram `α` is the residue of its own colouring `f_α`.
Catalogue: qt-def-residue-map-on-admissible-colorings-and-on-skeins. -/
theorem skeinResidue_basis [Nontrivial R] (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n)
    (b : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hb : ∀ c, b c = SkeinAlgebra.of F o R A c.1.out) (c : simpleDiagrams F) :
    SkeinAlgebra.residue o R A T idx b hb (b c) (b.ne_zero c) =
      Δ.residue _ fun e => ofLex (T.diagramKey idx c.1) (idx e) := by
  have hsup : ∀ H, (b.repr (b c)).support.sup' H (T.diagramKey idx ·.1) =
      T.diagramKey idx c.1 := by
    intro H
    refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_)
      (Finset.le_sup' (fun x : simpleDiagrams F => T.diagramKey idx x.1) ?_)
    · rw [b.repr_self] at hx
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hx)
      exact le_rfl
    · rw [b.repr_self, Finsupp.mem_support_iff, Finsupp.single_eq_same]
      exact one_ne_zero
  simp only [SkeinAlgebra.residue, hsup]

/-- For `α = β + γ` with `f_β ≺ f_γ`, `res(α)` is the residue of the larger colouring `f_γ` (the
lead term, not the lowest one).
Catalogue: qt-def-residue-map-on-admissible-colorings-and-on-skeins. -/
theorem skeinResidue_add_of_lt [Nontrivial R] (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n)
    (b : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hb : ∀ c, b c = SkeinAlgebra.of F o R A c.1.out) (c c' : simpleDiagrams F)
    (h : T.diagramKey idx c.1 < T.diagramKey idx c'.1) (hx : b c + b c' ≠ 0) :
    SkeinAlgebra.residue o R A T idx b hb (b c + b c') hx =
      Δ.residue _ fun e => ofLex (T.diagramKey idx c'.1) (idx e) := by
  classical
  have hcc : c ≠ c' := by
    rintro rfl
    exact lt_irrefl _ h
  have hsup : ∀ H, (b.repr (b c + b c')).support.sup' H (T.diagramKey idx ·.1) =
      T.diagramKey idx c'.1 := by
    intro H
    refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_)
      (Finset.le_sup' (fun x : simpleDiagrams F => T.diagramKey idx x.1) ?_)
    · rw [map_add, b.repr_self, b.repr_self] at hx
      rcases Finset.mem_union.1 (Finsupp.support_add hx) with hx | hx
      · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hx)
        exact h.le
      · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hx)
        exact le_rfl
    · rw [map_add, b.repr_self, b.repr_self, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hcc, zero_add]
      exact one_ne_zero
  simp only [SkeinAlgebra.residue, hsup]

/-- A simple diagram `D` lies in its own filtration piece `F_D`.
Catalogue: qt-def-filtration-of-k1-f-and-kn-f-by-lead-terms. -/
theorem of_mem_leadTermFiltration (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n)
    (L : FramedLink (F × 𝕀)) (hL : IsSimpleDiagram L) :
    SkeinAlgebra.of F o R A L ∈ leadTermFiltration o R A T idx ⟨Quot.mk _ L, L, hL, rfl⟩ :=
  Submodule.subset_span ⟨L, hL, le_rfl, rfl⟩

/-- The filtration is monotone: `D ⪯ D'` gives `F_D ⊆ F_{D'}`.
Catalogue: qt-def-filtration-of-k1-f-and-kn-f-by-lead-terms. -/
theorem leadTermFiltration_mono (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n)
    (D D' : simpleDiagrams F) (h : T.diagramKey idx D.1 ≤ T.diagramKey idx D'.1) :
    leadTermFiltration o R A T idx D ≤ leadTermFiltration o R A T idx D' :=
  Submodule.span_mono fun _ ⟨L, hL, hk, hx⟩ => ⟨L, hL, hk.trans h, hx⟩

/-- In the simple-diagram basis `b`, `F_D` is the span of the basis diagrams `⪯ D`. -/
theorem leadTermFiltration_eq_span (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n)
    (b : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hb : ∀ c, b c = SkeinAlgebra.of F o R A c.1.out) (D : simpleDiagrams F) :
    leadTermFiltration o R A T idx D =
      Submodule.span R (b '' {c | T.diagramKey idx c.1 ≤ T.diagramKey idx D.1}) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro x ⟨L, hL, hk, rfl⟩
    refine Submodule.subset_span ⟨⟨Quot.mk _ L, L, hL, rfl⟩, hk, ?_⟩
    rw [hb]
    unfold SkeinAlgebra.of
    rw [Quot.out_eq]
  · refine Submodule.span_le.2 ?_
    rintro x ⟨c, hc, rfl⟩
    obtain ⟨L, hL, hLc⟩ := c.2
    refine Submodule.subset_span ⟨L, hL, ?_, ?_⟩
    · rw [hLc]
      exact hc
    · rw [hb]
      unfold SkeinAlgebra.of
      rw [Quot.out_eq, hLc]

/-- `x ∈ F_D` iff every simple diagram in the support of `x` in the basis `b` is `⪯ D`. -/
theorem mem_leadTermFiltration_iff (T : Δ.IdealRealization F) (idx : Δ.Edge ≃ Fin n)
    (b : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hb : ∀ c, b c = SkeinAlgebra.of F o R A c.1.out) (D : simpleDiagrams F)
    (x : SkeinAlgebra F o R A) :
    x ∈ leadTermFiltration o R A T idx D ↔
      ∀ c ∈ (b.repr x).support, T.diagramKey idx c.1 ≤ T.diagramKey idx D.1 := by
  rw [leadTermFiltration_eq_span o R A T idx b hb, Module.Basis.mem_span_image]
  exact ⟨fun h c hc => h hc, fun h c hc => h c hc⟩

/-- A simple diagram `c` strictly above `D` (`D ≺ c`) does not lie in `F_D`.
Catalogue: qt-def-filtration-of-k1-f-and-kn-f-by-lead-terms. -/
theorem basis_not_mem_leadTermFiltration [Nontrivial R] (T : Δ.IdealRealization F)
    (idx : Δ.Edge ≃ Fin n) (b : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hb : ∀ c, b c = SkeinAlgebra.of F o R A c.1.out) (c D : simpleDiagrams F)
    (h : T.diagramKey idx D.1 < T.diagramKey idx c.1) :
    b c ∉ leadTermFiltration o R A T idx D := by
  rw [mem_leadTermFiltration_iff o R A T idx b hb]
  intro H
  exact absurd h (not_lt.2 (H c (by simp)))

/-- A framed link with no component is the unit `[∅] = 1`. -/
theorem of_eq_one_of_isEmpty (L : FramedLink (F × 𝕀)) (hL : IsEmpty L.ι) :
    SkeinAlgebra.of F o R A L = 1 := by
  rw [SkeinAlgebra.of, ← map_one (RingQuot.mkAlgHom R (stackRel F o R A))]
  refine RingQuot.mkAlgHom_rel R (s := stackRel F o R A) (Or.inr (Or.inl ⟨L, ?_, rfl, rfl⟩))
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨k, -⟩ := hx
  exact hL.elim k

variable {R} in
/-- The empty simple diagram, `[∅(z^l)]` for the empty primitive diagram. -/
def emptyDiagram : simpleDiagrams F :=
  ⟨Quot.mk _ ((FramedLink.empty (F × 𝕀)).cable Empty.elim), _,
    ⟨fun k => Empty.elim (Sigma.fst k), fun a _ _ => Empty.elim (Sigma.fst a.1),
      fun k => Empty.elim (Sigma.fst k)⟩, rfl⟩

/-- The degenerate case `D = ∅`: the unit `1 = [∅]` lies in `F_∅`.
Catalogue: qt-def-filtration-of-k1-f-and-kn-f-by-lead-terms. -/
theorem one_mem_leadTermFiltration_emptyDiagram (T : Δ.IdealRealization F)
    (idx : Δ.Edge ≃ Fin n) :
    (1 : SkeinAlgebra F o R A) ∈ leadTermFiltration o R A T idx emptyDiagram := by
  rw [← of_eq_one_of_isEmpty o R A ((FramedLink.empty (F × 𝕀)).cable Empty.elim)
    ⟨fun a => Empty.elim (Sigma.fst a)⟩]
  exact Submodule.subset_span ⟨_, ⟨fun k => Empty.elim (Sigma.fst k),
    fun a _ _ => Empty.elim (Sigma.fst a.1), fun k => Empty.elim (Sigma.fst k)⟩, le_rfl, rfl⟩

omit [SecondCountableTopology F] in
/-- The empty diagram is primitive. -/
theorem isPrimitive_empty : IsPrimitive (FramedLink.empty (F × 𝕀)) :=
  ⟨⟨fun k => Empty.elim k, fun a _ _ => Empty.elim a.1, fun k => Empty.elim k⟩,
    fun k => Empty.elim k⟩

/-- `[L]` in the skein module maps to `[L]` in the skein algebra. -/
theorem ofSkeinModule_mk_single (L : FramedLink (F × 𝕀)) :
    SkeinAlgebra.ofSkeinModule F o R A (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)) =
      SkeinAlgebra.of F o R A L := by
  simp only [SkeinAlgebra.ofSkeinModule, Submodule.liftQ_apply, LinearMap.coe_comp,
    Function.comp_apply, Finsupp.linearCombination_single, one_smul, AlgHom.toLinearMap_apply,
    SkeinAlgebra.of]

/-- `T₀ = 2` (the track's normalisation): threading every component by `T₀` gives
`2^{#components}` times the empty cable `1`. -/
theorem ofSkeinModule_threadComponents_zero (h2 : (2 : R) ≠ 0) (K : FramedLink (F × 𝕀))
    (P : K.ι → Polynomial R) (hP : ∀ k, P k = Polynomial.Chebyshev.C R 0) :
    SkeinAlgebra.ofSkeinModule F o R A (threadComponents _ o R A K P) =
      (2 : R) ^ Fintype.card K.ι • 1 := by
  classical
  obtain rfl : P = fun _ => Polynomial.Chebyshev.C R 0 := funext hP
  have hs : (Polynomial.Chebyshev.C R 0).support = {0} := by
    rw [Polynomial.Chebyshev.C_zero, ← map_ofNat Polynomial.C 2, Polynomial.support_C h2]
  rw [threadComponents]
  simp only [hs]
  rw [Fintype.piFinset_singleton (fun _ : K.ι => 0), Finset.sum_singleton, map_smul,
    ofSkeinModule_mk_single, of_eq_one_of_isEmpty o R A (K.cable fun _ => 0)
      ⟨fun a : (K.cable fun _ => 0).ι => Fin.elim0 a.2⟩]
  simp only [Polynomial.Chebyshev.C_zero, Polynomial.coeff_ofNat_zero, Finset.prod_const,
    Finset.card_univ]

/-- The threaded primitive diagram of `∅` is `1`. -/
theorem basis_emptyDiagram (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ))) :
    B emptyDiagram = 1 := by
  classical
  have : IsEmpty (FramedLink.empty (F × 𝕀)).ι := ⟨Empty.elim⟩
  rw [hB emptyDiagram (FramedLink.empty (F × 𝕀)) Empty.elim isPrimitive_empty
      (fun k => Empty.elim k) rfl]
  simp only [threadComponents, Fintype.piFinset_of_isEmpty, Finset.univ_unique,
    Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_smul,
    ofSkeinModule_mk_single]
  exact of_eq_one_of_isEmpty o R A _ ⟨fun a => Empty.elim (Sigma.fst a)⟩

open scoped Classical in
/-- `Tr x = Σ_{c divisible} x_c B c`, written with `Finsupp.filter`. -/
theorem trace_apply (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (x : SkeinAlgebra F o R A) :
    SkeinAlgebra.trace o R A B hB x = Finsupp.linearCombination R B (Finsupp.filter
      (· ∈ {c : simpleDiagrams F | ∃ K l, IsPrimitive K ∧ (∀ k, 0 < l k) ∧
        Quot.mk _ (K.cable l) = c.1 ∧ ∀ k, orderOf (A ^ 4) ∣ l k})
      (B.repr x)) :=
  rfl

/-- `Tr(1) = 1`.
Catalogue: qt-def-the-trace-map-tr-k-n-f-f. -/
theorem trace_one (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ))) :
    SkeinAlgebra.trace o R A B hB 1 = 1 := by
  classical
  rw [← basis_emptyDiagram o R A B hB, trace_apply, B.repr_self, Finsupp.filter_single_of_pos,
    Finsupp.linearCombination_single, one_smul]
  exact ⟨FramedLink.empty _, Empty.elim, isPrimitive_empty, fun k => Empty.elim k, rfl,
    fun k => Empty.elim k⟩

/-- A basis class with no primitive presentation all of whose multiplicities are divisible
by `N` is erased by `Tr`. -/
theorem trace_basis_of_not_kept (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (c : simpleDiagrams F)
    (hc : ¬ ∃ K l, IsPrimitive K ∧ (∀ k, 0 < l k) ∧ Quot.mk _ (K.cable l) = c.1 ∧
      ∀ k, orderOf (A ^ 4) ∣ l k) :
    SkeinAlgebra.trace o R A B hB (B c) = 0 := by
  classical
  rw [trace_apply, B.repr_self, Finsupp.filter_single_of_neg, map_zero]
  exact hc

omit [SecondCountableTopology F] in
/-- Isotopic framed links have empty ribbons together. -/
theorem ribbon_eq_empty_iff_of_mk_eq {L L' : FramedLink (F × 𝕀)}
    (h : (Quot.mk _ L : FramedLinkClass (F × 𝕀)) = Quot.mk _ L') :
    L.ribbon = ∅ ↔ L'.ribbon = ∅ :=
  Iff.of_eq (congrArg (Quot.lift (fun L : FramedLink (F × 𝕀) => L.ribbon = ∅) fun L L' hL => by
    obtain ⟨φ, -, hφ⟩ := hL
    rw [← hφ, Set.image_eq_empty]) h)

/-- Away from roots of unity (`ord A⁴ = 0`, so no multiplicity `l_k > 0` is divisible by `N`), `Tr`
erases the threaded primitive diagram `B c` of every nonempty primitive presentation
`c = [K(z^l)]` (the identity, which keeps every class, fails this).
Catalogue: qt-def-the-trace-map-tr-k-n-f-f. -/
theorem trace_basis_eq_zero_of_orderOf_eq_zero (hA : orderOf (A ^ 4) = 0)
    (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (c : simpleDiagrams F) (K : FramedLink (F × 𝕀)) (l : K.ι → ℕ) (_hK : IsPrimitive K)
    (hl : ∀ k, 0 < l k) (hc : Quot.mk _ (K.cable l) = c.1) (hne : Nonempty K.ι) :
    SkeinAlgebra.trace o R A B hB (B c) = 0 := by
  refine trace_basis_of_not_kept o R A B hB c ?_
  rintro ⟨K', l', -, hl', hc', hdiv⟩
  obtain ⟨k⟩ := hne
  have h := (ribbon_eq_empty_iff_of_mk_eq (hc.trans hc'.symm)).2
    (Set.eq_empty_iff_forall_notMem.2 fun _ ⟨a, _⟩ =>
      (hl' a.1).ne' (Nat.eq_zero_of_zero_dvd (hA ▸ hdiv a.1)))
  exact Set.eq_empty_iff_forall_notMem.1 h _ ⟨⟨k, ⟨0, hl k⟩⟩, 1, 0, rfl⟩

/-- `Tr` is a projection: `Tr ∘ Tr = Tr`.
Catalogue: qt-def-the-trace-map-tr-k-n-f-f. -/
theorem trace_trace (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (x : SkeinAlgebra F o R A) :
    SkeinAlgebra.trace o R A B hB (SkeinAlgebra.trace o R A B hB x) =
      SkeinAlgebra.trace o R A B hB x := by
  classical
  rw [trace_apply, trace_apply, B.repr_linearCombination]
  congr 1
  ext y
  simp only [Finsupp.filter_apply]
  split_ifs <;> rfl

/-- `T(1, β) = Tr(β)`.
Catalogue: qt-def-trace-pairing-on-the-skein-algebra. -/
theorem tracePairing_one_left (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (y : SkeinAlgebra F o R A) :
    SkeinAlgebra.tracePairing o R A B hB 1 y = SkeinAlgebra.trace o R A B hB y := by
  rw [SkeinAlgebra.tracePairing, LinearMap.compr₂_apply, LinearMap.mul_apply', one_mul]

/-- `T(α, 1) = Tr(α)`.
Catalogue: qt-def-trace-pairing-on-the-skein-algebra. -/
theorem tracePairing_one_right (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (x : SkeinAlgebra F o R A) :
    SkeinAlgebra.tracePairing o R A B hB x 1 = SkeinAlgebra.trace o R A B hB x := by
  rw [SkeinAlgebra.tracePairing, LinearMap.compr₂_apply, LinearMap.mul_apply', mul_one]

/-- `T(α ∗ β, γ) = T(α, β ∗ γ)`: the pairing is `Tr` of the product (this fails for
`Tr(α) · Tr(β)`).
Catalogue: qt-def-trace-pairing-on-the-skein-algebra. -/
theorem tracePairing_mul_left (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (x y z : SkeinAlgebra F o R A) :
    SkeinAlgebra.tracePairing o R A B hB (x * y) z =
      SkeinAlgebra.tracePairing o R A B hB x (y * z) := by
  simp only [SkeinAlgebra.tracePairing, LinearMap.compr₂_apply, LinearMap.mul_apply', mul_assoc]

/-- `T(1, 1) = 1`.
Catalogue: qt-def-trace-pairing-on-the-skein-algebra. -/
theorem tracePairing_one_one (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ))) :
    SkeinAlgebra.tracePairing o R A B hB 1 1 = 1 := by
  rw [tracePairing_one_left, trace_one]

/-- The Gram determinant of the empty family is `1`.
Catalogue: qt-con-the-central-element-c-witnessing-the-pants-decomposition-spl. -/
theorem traceGramDet_fin_zero (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (v : Fin 0 → SkeinAlgebra F o R A)
    (hv : ∀ i j, SkeinAlgebra.tracePairing o R A B hB (v i) (v j) ∈
      Subring.center (SkeinAlgebra F o R A)) :
    SkeinAlgebra.traceGramDet o R A B hB v hv = 1 :=
  Matrix.det_fin_zero

/-- The Gram determinant of the family `(1)` is `T(1, 1) = 1`.
Catalogue: qt-con-the-central-element-c-witnessing-the-pants-decomposition-spl. -/
theorem traceGramDet_fin_one (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (hv : ∀ i j, SkeinAlgebra.tracePairing o R A B hB (![1] i) (![1] j) ∈
      Subring.center (SkeinAlgebra F o R A)) :
    SkeinAlgebra.traceGramDet o R A B hB ![1] hv = 1 := by
  rw [SkeinAlgebra.traceGramDet, Matrix.det_fin_one]
  exact Subtype.ext (tracePairing_one_one o R A B hB)

/-- A family with a repeated skein `(x, x)` has Gram determinant `0`.
Catalogue: qt-con-the-central-element-c-witnessing-the-pants-decomposition-spl. -/
theorem traceGramDet_pair_self (B : Module.Basis (simpleDiagrams F) R (SkeinAlgebra F o R A))
    (hB : ∀ c K l, IsPrimitive K → (∀ k, 0 < l k) → Quot.mk _ (K.cable l) = c.1 →
      B c = SkeinAlgebra.ofSkeinModule F o R A
        (threadComponents _ o R A K fun k => Polynomial.Chebyshev.C R (l k : ℤ)))
    (x : SkeinAlgebra F o R A)
    (hv : ∀ i j, SkeinAlgebra.tracePairing o R A B hB (![x, x] i) (![x, x] j) ∈
      Subring.center (SkeinAlgebra F o R A)) :
    SkeinAlgebra.traceGramDet o R A B hB ![x, x] hv = 0 := by
  rw [SkeinAlgebra.traceGramDet, Matrix.det_fin_two]
  exact sub_self _

section Pants

/-- The coefficients `Z(K_N(F))` lie in `𝒫`.
Catalogue: qt-con-commutative-subalgebra-generated-by-a-pants-decomposition. -/
theorem center_subset_pantsSubalgebra (P : PantsDecomposition 𝓝 F) :
    (Subring.center (SkeinAlgebra F o R A) : Set (SkeinAlgebra F o R A)) ⊆
      pantsSubalgebra o R A P :=
  fun _ hx => Subring.subset_closure (Or.inl hx)

/-- The generators: the skein of each one-component, vertically framed knot with injective core
tracing a curve `P_i` of the pants decomposition lies in `𝒫`.
Catalogue: qt-con-commutative-subalgebra-generated-by-a-pants-decomposition. -/
theorem pantsCurve_mem_pantsSubalgebra (P : PantsDecomposition 𝓝 F) (i : P.ι)
    (K : FramedLink (F × 𝕀)) (k : K.ι) (hk : ∀ j, j = k) (hv : IsVertical K)
    (hi : (Function.uncurry (core K)).Injective) (hr : range (core K k) = range (P.toFun i)) :
    SkeinAlgebra.of F o R A K ∈ pantsSubalgebra o R A P :=
  Subring.subset_closure (Or.inr ⟨i, K, k, hk, hv, hi, hr, rfl⟩)

/-- For the empty pants decomposition (the thrice-punctured sphere, `3g - 3 + p = 0`), `𝒫` is the
centre `Z(K_N(F))` itself.
Catalogue: qt-con-commutative-subalgebra-generated-by-a-pants-decomposition. -/
theorem pantsSubalgebra_of_isEmpty (P : PantsDecomposition 𝓝 F) (hP : IsEmpty P.ι) :
    pantsSubalgebra o R A P = Subring.center (SkeinAlgebra F o R A) := by
  rw [pantsSubalgebra, Set.union_eq_left.2, Subring.closure_eq]
  rintro x ⟨i, -⟩
  exact hP.elim i

/-- `𝒫` is closed under products: the multiplicative monoid generated by the skeins of the curves
`P_i` (the monomials `P_1^{a_1} ∗ ⋯ ∗ P_r^{a_r}`) lies in `𝒫`. This fails for the misreading of `𝒫`
as the `Z(K_N(F))`-span of `1` and the curves (not a subalgebra: `P_1 ∗ P_2` is missing).
Catalogue: qt-con-commutative-subalgebra-generated-by-a-pants-decomposition. -/
theorem pantsCurve_closure_le_pantsSubalgebra (P : PantsDecomposition 𝓝 F) :
    Submonoid.closure {x | ∃ i, ∃ (K : FramedLink (F × 𝕀)) (k : K.ι), (∀ j, j = k) ∧
      IsVertical K ∧ (Function.uncurry (core K)).Injective ∧
        range (core K k) = range (P.toFun i) ∧ SkeinAlgebra.of F o R A K = x} ≤
      (pantsSubalgebra o R A P).toSubmonoid :=
  Submonoid.closure_le.2 fun _ hx => Subring.subset_closure (Or.inr hx)

end Pants

variable {g : ℕ} {V : Finset (ClosedSurface g)} (φ : F ≃ₜ FiniteTypeSurface g V)
  (o' : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀))

/-- `Ann` has exactly two punctures (`0` and `∞` are distinct points of the model sphere).
Catalogue: qt-def-core-curve-x-of-the-twice-punctured-sphere-ann. -/
theorem card_punctures : TwicePuncturedSphere.punctures.card = 2 := by
  classical
  rw [TwicePuncturedSphere.punctures, Finset.card_pair_eq_two_iff]
  norm_num [Quotient.eq, Setoid.ker_def, Canon.Skein.polygonCode]
  exact Sum.inl_ne_inr

/-- The core curve `x` is a simple closed curve: `θ ↦ x(θ)` is injective.
Catalogue: qt-def-core-curve-x-of-the-twice-punctured-sphere-ann. -/
theorem core_injective : Function.Injective TwicePuncturedSphere.core := by
  intro θ θ' h
  have h' := congrArg Subtype.val h
  change (Quotient.mk _ _ : ClosedSurface 0) = Quotient.mk _ _ at h'
  apply Circle.ext
  norm_num [Quotient.eq, Setoid.ker_def, Canon.Skein.polygonCode, Circle.norm_coe] at h' ⊢
  exact h'

end LocalBasisSanity
