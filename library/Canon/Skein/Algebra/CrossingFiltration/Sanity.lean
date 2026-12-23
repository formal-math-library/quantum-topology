import Canon.Skein.Algebra.CrossingFiltration

noncomputable section

open Set Kauffman SurfaceFramedLink
open scoped Manifold

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace CrossingFiltrationSanity

section Stated

open ArcMarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (R : Type*) [CommRing R]
  (ω : Rˣ)

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- The empty stated tangle. -/
def emptyStated : S.StatedTangle where
  link := FramedLink.empty _
  κ := Empty
  arc := Empty.elim
  injective p _ _ := p.1.elim
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem a := a.elim
  end_mem a := a.elim
  end_vertical a := a.elim
  end_up a := a.elim
  heights_ne a := a.elim
  state a := a.elim

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- The empty stated tangle has empty ribbon. -/
theorem emptyStated_ribbon : (emptyStated S).ribbon = ∅ := by
  ext x; constructor
  · rintro (⟨k, -⟩ | ⟨a, -⟩)
    · exact Empty.elim k
    · exact Empty.elim a
  · intro h; exact h.elim

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- The empty stated tangle is a stated simple diagram. -/
theorem isSimpleDiagram_emptyStated : (emptyStated S).IsSimpleDiagram :=
  ⟨fun k => Empty.elim k, fun a => Empty.elim a,
    fun x => by rcases x with ⟨k, -⟩ | ⟨a, -⟩ <;> exact Empty.elim ‹_›, fun k => Empty.elim k,
    fun a => Empty.elim a⟩

/-- The class of the empty stated tangle is the unit of `S_A(Σ)`. -/
theorem of_emptyStated : StatedSkeinAlgebra.of S o R ω (emptyStated S) = 1 := by
  have := RingQuot.mkAlgHom_rel R (s := statedStackRel S o R ω)
    (Or.inr (Or.inl ⟨emptyStated S, emptyStated_ribbon S, rfl, rfl⟩))
  rw [map_one] at this
  exact this

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- The empty stated tangle has weight `0` with respect to every collection of curves. -/
theorem statedIntersectionWeight_empty (C : Finset (Set F)) :
    (emptyStated S).intersectionWeight C = 0 := by
  have hd : (emptyStated S).diagram = ∅ :=
    Set.union_empty_iff.2 ⟨Set.iUnion_eq_empty.2 fun k => Empty.elim k,
      Set.iUnion_eq_empty.2 fun a => Empty.elim a⟩
  have hiso : (emptyStated S).toTangle.Isotopic (emptyStated S).toTangle :=
    ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _
      ⟨⟨Homeomorph.refl _, rfl⟩, fun _ _ h => h, fun _ _ _ _ _ h => h, _, Set.image_id _⟩,
      Set.image_id _, Set.image_id _⟩
  unfold Tangle.intersectionWeight
  refine Finset.sum_eq_zero fun c _ => le_antisymm ?_ zero_le
  refine iInf_le_of_le (emptyStated S).toTangle
    (iInf_le_of_le ⟨hiso, isSimpleDiagram_emptyStated S⟩ ?_)
  simp [hd]

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- The weight of a `∂Σ`-tangle adds over disjoint collections of curves. -/
theorem statedIntersectionWeight_union {S : ArcMarkedSurface 𝓝 F} (C D : Finset (Set F))
    (h : Disjoint C D) (L : S.Tangle) :
    L.intersectionWeight (C ∪ D) = L.intersectionWeight C + L.intersectionWeight D := by
  classical
  exact Finset.sum_union h

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- Where no simple `∂Σ`-tangle diagram is isotopic to `α`, the weight of `α` with respect to a
single curve is `⊤`: an infimum over an empty family. Would fail for a definition that gives such
a tangle the weight `0`. Hypothesis-form: no tangle meeting the hypothesis is exhibited here. -/
theorem intersectionWeight_singleton_eq_top_of_forall_not_isSimpleDiagram
    {S : ArcMarkedSurface 𝓝 F} (c : Set F) (L : S.Tangle)
    (h : ∀ L' : S.Tangle, L.Isotopic L' → ¬L'.IsSimpleDiagram) :
    Tangle.intersectionWeight {c} L = ⊤ := by
  unfold Tangle.intersectionWeight
  rw [Finset.sum_singleton]
  exact iInf_eq_top.2 fun L' => iInf_eq_top.2 fun hh => absurd hh.2 (h L' hh.1)

/-- `1 = [∅]` lies in `F_0^C(S_A(Σ))` for every collection `C`. -/
theorem one_mem_statedIntersectionFiltration_zero (C : Finset (Set F)) :
    (1 : StatedSkeinAlgebra S o R ω) ∈ StatedSkeinAlgebra.intersectionFiltration S o R ω C 0 :=
  Submodule.subset_span ⟨emptyStated S,
    ⟨isSimpleDiagram_emptyStated S, (statedIntersectionWeight_empty S C).trans_le zero_le⟩,
    of_emptyStated S o R ω⟩

/-- The filtration of `S_A(Σ)` is increasing: `F_n^C ⊆ F_m^C` for `n ≤ m`. -/
theorem statedIntersectionFiltration_mono (C : Finset (Set F)) {n m : ℕ} (h : n ≤ m) :
    StatedSkeinAlgebra.intersectionFiltration S o R ω C n ≤
      StatedSkeinAlgebra.intersectionFiltration S o R ω C m :=
  Submodule.span_mono (Set.image_mono fun _ hL => ⟨hL.1, hL.2.trans (by exact_mod_cast h)⟩)

/-- With no curves, every `F_n(S_A(Σ))` is the span of all stated simple diagrams. -/
theorem statedIntersectionFiltration_empty_curves (n : ℕ) :
    StatedSkeinAlgebra.intersectionFiltration S o R ω (∅ : Finset (Set F)) n =
      Submodule.span R
        (StatedSkeinAlgebra.of S o R ω '' {L : S.StatedTangle | L.IsSimpleDiagram}) := by
  unfold StatedSkeinAlgebra.intersectionFiltration
  congr 2
  ext L
  simp [Tangle.intersectionWeight]

end Stated

section Pairing

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- `μ(0, y) = 0` (the source's convention). -/
theorem supPairing_zero_left (b : Module.Basis ι R M) (μ : ι → ι → ℕ) (y : M) :
    b.supPairing μ 0 y = 0 := by
  simp [Module.Basis.supPairing, Module.Basis.support]

/-- On basis vectors the extended pairing is `μ`: `μ(b i, b j) = μ i j`. -/
theorem supPairing_basis [Nontrivial R] (b : Module.Basis ι R M) (μ : ι → ι → ℕ) (i j : ι) :
    b.supPairing μ (b i) (b j) = μ i j := by
  simp [Module.Basis.supPairing, Module.Basis.support, Module.Basis.repr_self]

/-- `F_{x,i} ⊆ F_{x,i'}` for `i ≤ i'`. -/
theorem supPairingFiltration_mono (b : Module.Basis ι R M) (μ : ι → ι → ℕ) (x : M) {i i' : ℕ}
    (h : i ≤ i') : b.supPairingFiltration μ x i ≤ b.supPairingFiltration μ x i' :=
  fun _ hy => le_trans hy h

/-- `F_{0,i} = M`: `μ(0, y) = 0`, so every `y` lies in every level of the filtration of `0`. -/
theorem supPairingFiltration_zero_left (b : Module.Basis ι R M) (μ : ι → ι → ℕ) (i : ℕ) :
    b.supPairingFiltration μ 0 i = ⊤ :=
  eq_top_iff.2 fun y _ =>
    show b.supPairing μ 0 y ≤ i by rw [supPairing_zero_left]; exact Nat.zero_le i

/-- The filtration is exhaustive: `y ∈ F_{x, μ(x, y)}`. -/
theorem mem_supPairingFiltration_self (b : Module.Basis ι R M) (μ : ι → ι → ℕ) (x y : M) :
    y ∈ b.supPairingFiltration μ x (b.supPairing μ x y) :=
  show b.supPairing μ x y ≤ b.supPairing μ x y from le_rfl

/-- The crossing number of two basis curves of `ℚ²`: `0` for equal indices, `1` otherwise. -/
def offDiag (i j : Fin 2) : ℕ := if i = j then 0 else 1

/-- On `ℚ²` with `μ` the off-diagonal indicator, `μ(b₀ + b₁, b₀ + b₁) = 1`: a maximum over the
four pairs of basis vectors, not their sum `2`. -/
theorem supPairing_basisFun_add :
    (Pi.basisFun ℚ (Fin 2)).supPairing offDiag (Pi.basisFun ℚ (Fin 2) 0 + Pi.basisFun ℚ (Fin 2) 1)
      (Pi.basisFun ℚ (Fin 2) 0 + Pi.basisFun ℚ (Fin 2) 1) = 1 := by
  have hs : ∀ k, k ∈ (Pi.basisFun ℚ (Fin 2)).support
      (Pi.basisFun ℚ (Fin 2) 0 + Pi.basisFun ℚ (Fin 2) 1) := by
    intro k
    simp only [Module.Basis.support, map_add, Module.Basis.repr_self, Finsupp.mem_support_iff,
      Finsupp.add_apply, Finsupp.single_apply]
    fin_cases k <;> simp
  apply le_antisymm
  · refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
    unfold offDiag
    split_ifs <;> simp
  · refine le_trans (by decide : 1 ≤ offDiag 0 1) ?_
    exact (Finset.le_sup (f := fun j => offDiag 0 j) (hs 1)).trans
      (Finset.le_sup (f := fun i => ((Pi.basisFun ℚ (Fin 2)).support
        (Pi.basisFun ℚ (Fin 2) 0 + Pi.basisFun ℚ (Fin 2) 1)).sup fun j => offDiag i j) (hs 0))

/-- On `ℚ²` with `μ` the off-diagonal indicator, `b₀ ∈ F_{b₀,0}` and `b₁ ∉ F_{b₀,0}`. -/
theorem basisFun_supPairingFiltration_zero :
    Pi.basisFun ℚ (Fin 2) 0 ∈ (Pi.basisFun ℚ (Fin 2)).supPairingFiltration offDiag
        (Pi.basisFun ℚ (Fin 2) 0) 0 ∧
      Pi.basisFun ℚ (Fin 2) 1 ∉ (Pi.basisFun ℚ (Fin 2)).supPairingFiltration offDiag
        (Pi.basisFun ℚ (Fin 2) 0) 0 := by
  refine ⟨?_, ?_⟩
  · show (Pi.basisFun ℚ (Fin 2)).supPairing offDiag _ _ ≤ 0
    rw [supPairing_basis]
    decide
  · show ¬(Pi.basisFun ℚ (Fin 2)).supPairing offDiag _ _ ≤ 0
    rw [supPairing_basis]
    decide

end Pairing

end CrossingFiltrationSanity
