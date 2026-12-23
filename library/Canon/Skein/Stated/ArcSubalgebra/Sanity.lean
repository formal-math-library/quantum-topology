import Canon.Skein.Stated.ArcSubalgebra

noncomputable section

open Set unitInterval ArcMarkedSurface Kauffman
open scoped Manifold

namespace StatedArcSubalgebraSanity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
  {S : ArcMarkedSurface 𝓝 F} {S' : ArcMarkedSurface 𝓝' F'}
  [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {R : Type*} [CommRing R] {ω : Rˣ}

/-- A face cut of an arc has at least one piece.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
theorem isFaceCut_pos {π : C(F, F')} {α : S'.Tangle} {e : Bool} {n : ℕ} {c : Fin n → S.Tangle}
    (h : α.IsFaceCut π e c) {a b : S'.Edge} (hα : α.IsArc a b) : 0 < n := by
  obtain ⟨k⟩ := (Nat.card_pos_iff.1 (by rw [hα.2.1]; exact Nat.one_pos)).1
  by_contra hn
  have hmem : α.arc k (FramedLink.band 0, 0,
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)) ∈ α.ribbon := Or.inr ⟨k, 0, 0, rfl⟩
  rw [← h.2.1] at hmem
  obtain ⟨x, hx, -⟩ := hmem
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  exact hn i.pos

/-- The pieces of a face cut are different arcs: none is repeated, forwards or backwards.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
theorem isFaceCut_injective {π : C(F, F')} {α : S'.Tangle} {e : Bool} {n : ℕ}
    {c : Fin n → S.Tangle} (h : α.IsFaceCut π e c) :
    Function.Injective fun i => (c i).ribbon := by
  intro i j (hij : (c i).ribbon = (c j).ribbon)
  by_contra hne
  obtain ⟨a, b, hc⟩ := h.1 i
  obtain ⟨k⟩ := (Nat.card_pos_iff.1 (by rw [hc.2.1]; exact Nat.one_pos)).1
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hx : (c i).arc k (FramedLink.band 0, m, m) ∈ (c i).ribbon := Or.inr ⟨k, 0, m, rfl⟩
  obtain ⟨d, t, ht⟩ := h.2.2.1 i j hne _ hx _ (hij ▸ hx) rfl
  have hint := (c i).arc_mem k (FramedLink.band 0, m, m)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [ModelWithCorners.interior_prod] at hint
  exact (𝓝.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint.1 (ht ▸ S.edge_mem d t)

/-- A minimal face cut of `α` has no more pieces than any face cut of `α` itself.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
theorem IsMinimalFaceCut.le {π : C(F, F')} {α : S'.Tangle} {e : Bool} {n m : ℕ}
    {c : Fin n → S.Tangle} {c' : Fin m → S.Tangle} (h : α.IsMinimalFaceCut π e c)
    (h' : α.IsFaceCut π e c') : n ≤ m :=
  h.2.2 α m c' ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _
    ⟨⟨Homeomorph.refl _, rfl⟩, fun _ _ hx => hx, fun _ _ _ _ _ hxy => hxy, α,
      by simp only [ContinuousMap.id_apply, ContinuousMap.coe_id, image_id_eq, id_eq]⟩,
    by simp only [ContinuousMap.id_apply, ContinuousMap.coe_id, image_id_eq, id_eq],
    by simp only [ContinuousMap.id_apply, ContinuousMap.coe_id, image_id_eq, id_eq]⟩ h'

/-- At an end stated `+` the critical part is the end `v` alone.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
theorem criticalPart_of_state_pos {π : C(F, F')} {α : S'.StatedTangle} {e : Bool} {n : ℕ}
    (c : Fin n → S.Tangle) (h : ∀ k, α.state k e = 1) :
    α.criticalPart o π e c = {x | ∃ k, α.arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond e 1 0, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = x} := by
  have h0 : α.criticalIndex o e c = 0 := by
    rw [StatedTangle.criticalIndex, if_neg]
    rintro ⟨k, hk⟩
    rw [h k] at hk
    exact absurd hk (by decide)
  ext x
  simp only [StatedTangle.criticalPart, h0, not_lt_zero, iUnion_of_empty, iUnion_empty, union_empty]

open Classical in
/-- At an end stated `-`, if every piece `(αᵢ)_{-+}` is a bad arc, the critical part is all of `α`.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
theorem criticalIndex_of_forall_bad {α : S'.StatedTangle} {e : Bool} {n : ℕ}
    {c : Fin n → S.Tangle} {k₀ : α.κ} (h : α.state k₀ e = -1)
    (hbad : ∀ i, ∃ (b a : S.Edge) (k : (c i).κ),
      IsCornerCurve o b a ⟨fun t => ((c i).arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), t, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1, by fun_prop⟩) :
    α.criticalIndex o e c = n := by
  rw [StatedTangle.criticalIndex, if_pos ⟨k₀, h⟩]
  exact Nat.findGreatest_eq fun i _ => hbad i

open Classical in
/-- At an end stated `-`, if `(α₁)_{-+}` is not a bad arc, the critical part is `{v}` (`n_v = 0`),
whatever the later pieces are.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
theorem criticalPart_of_first_not_bad {π : C(F, F')} {α : S'.StatedTangle} {e : Bool} {n : ℕ}
    {c : Fin n → S.Tangle} {k₀ : α.κ} (h : α.state k₀ e = -1)
    (hfirst : ∀ i : Fin n, (i : ℕ) = 0 → ¬∃ (b a : S.Edge) (k : (c i).κ),
      IsCornerCurve o b a ⟨fun t => ((c i).arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), t, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1, by fun_prop⟩) :
    α.criticalPart o π e c = {x | ∃ k, α.arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond e 1 0, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = x} := by
  have h0 : α.criticalIndex o e c = 0 := by
    rw [StatedTangle.criticalIndex, if_pos ⟨k₀, h⟩, Nat.findGreatest_eq_zero_iff]
    intro m hm hmn hP
    exact hfirst ⟨0, by omega⟩ rfl (hP ⟨0, by omega⟩ hm)
  ext x
  simp only [StatedTangle.criticalPart, h0, not_lt_zero, iUnion_of_empty, iUnion_empty, union_empty]

/-- Every stated arc `β_{εε'}` of a generator, for all four state pairs, lies in `A_G`.
Catalogue: qt-not-stated-arcs-attached-to-a-generator-and-the-set-ag. -/
theorem statedArc_mem_generatorArcs {G : S.GroupoidGenerators} (X : G.ArcRepresentatives o)
    (i : G.ι) (a b : ℤˣ) : statedArc R ω X i a b ∈ generatorArcs R ω X :=
  ⟨i, a, b, rfl⟩

/-- With no generator, `A_G` is empty.
Catalogue: qt-not-stated-arcs-attached-to-a-generator-and-the-set-ag. -/
theorem generatorArcs_of_isEmpty {G : S.GroupoidGenerators} (X : G.ArcRepresentatives o)
    [IsEmpty G.ι] : generatorArcs R ω X = ∅ := by
  ext x
  exact ⟨fun ⟨i, _⟩ => isEmptyElim i, fun h => h.elim⟩

/-- Every stated arc `α_{εε'}`, for all four state pairs, lies in `A(α)`.
Catalogue: qt-not-the-arc-subalgebra-a. -/
theorem arcClass_mem_arcSubalgebra (α : S.Tangle) (a b : ℤˣ) :
    StatedSkeinAlgebra.arcClass S o R ω α a b ∈ arcSubalgebra S o R ω α :=
  Algebra.subset_adjoin ⟨a, b, rfl⟩

/-- `A(α)` is the smallest subalgebra containing the four stated arcs `α_{εε'}`.
Catalogue: qt-not-the-arc-subalgebra-a. -/
theorem arcSubalgebra_le_iff (α : S.Tangle) (B : Subalgebra R (StatedSkeinAlgebra S o R ω)) :
    arcSubalgebra S o R ω α ≤ B ↔ ∀ a b, StatedSkeinAlgebra.arcClass S o R ω α a b ∈ B :=
  ⟨fun h a b => h (arcClass_mem_arcSubalgebra α a b),
    fun h => Algebra.adjoin_le (by rintro _ ⟨a, b, rfl⟩; exact h a b)⟩

/-- For a tangle with no arc components the four stated arcs `α_{εε'}` coincide, so `A(α)` is
generated by the single class of `α`.
Catalogue: qt-not-the-arc-subalgebra-a. -/
theorem arcSubalgebra_of_isEmpty (α : S.Tangle) [IsEmpty α.κ] :
    arcSubalgebra S o R ω α = Algebra.adjoin R {StatedSkeinAlgebra.arcClass S o R ω α 1 1} := by
  have h : ∀ a b, StatedSkeinAlgebra.arcClass S o R ω α a b =
      StatedSkeinAlgebra.arcClass S o R ω α 1 1 := fun a b => by
    unfold StatedSkeinAlgebra.arcClass
    congr 2
    funext k
    exact isEmptyElim k
  unfold arcSubalgebra
  congr 1
  ext x
  exact ⟨fun ⟨a, b, hx⟩ => hx.trans (h a b), fun hx => ⟨1, 1, hx⟩⟩

/-- `A_G` generates exactly the join of the arc subalgebras `A(β)`, `β ∈ G`.
Catalogue: qt-not-stated-arcs-attached-to-a-generator-and-the-set-ag. -/
theorem adjoin_generatorArcs {G : S.GroupoidGenerators} (X : G.ArcRepresentatives o) :
    Algebra.adjoin R (generatorArcs R ω X) = ⨆ i, arcSubalgebra S o R ω (X.lift i) := by
  have : generatorArcs R ω X =
      ⋃ i, {x | ∃ a b, x = StatedSkeinAlgebra.arcClass S o R ω (X.lift i) a b} := by
    ext x
    simp only [generatorArcs, statedArc, mem_ofPred_eq, mem_iUnion]
  rw [this, Algebra.adjoin_iUnion]
  rfl

/-- The empty framed power `α^{(0)}` has class `1`. -/
theorem of_eq_one_of_isFramedPower_zero {L L' : S.StatedTangle} (h : L.IsFramedPower 0 L') :
    StatedSkeinAlgebra.of S o R ω L' = 1 := by
  obtain ⟨hι, -, e, -⟩ := h
  have hr : L'.ribbon = ∅ := by
    ext x
    simp only [Tangle.ribbon, FramedLink.ribbon, mem_union, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_or, not_exists]
    exact ⟨fun k => isEmptyElim k, fun a => (e.symm a).elim0⟩
  have hrel : statedStackRel S o R ω (FreeAlgebra.ι R (Quot.mk _ L')) 1 :=
    Or.inr (Or.inl ⟨L', hr, rfl, rfl⟩)
  unfold StatedSkeinAlgebra.of
  rw [RingQuot.mkAlgHom_rel R hrel, map_one]

/-- If `ω` is no root of unity, the framed powers `α_{εε'}^{(0)}` are empty, of class `1`, and
`Z_α` is the scalars `⊥`.
Catalogue: qt-not-the-central-subalgebra-z-of-an-arc-subalgebra. -/
theorem arcCentralSubalgebra_of_orderOf_eq_zero (α : S.Tangle) (h : orderOf ω = 0) :
    arcCentralSubalgebra S o R ω α = ⊥ :=
  eq_bot_iff.2 <| Algebra.adjoin_le <| by
    rintro _ ⟨a, b, L', hL', rfl⟩
    rw [h] at hL'
    rw [of_eq_one_of_isFramedPower_zero hL']
    exact one_mem _

/-- At `ω = -1` over `ℤ` (`N = 2`), `Z_α` is generated by the framed squares `α_{εε'}^{(2)}`.
Catalogue: qt-not-the-central-subalgebra-z-of-an-arc-subalgebra. -/
theorem arcCentralSubalgebra_neg_one (α : S.Tangle) :
    arcCentralSubalgebra S o ℤ (-1) α =
      Algebra.adjoin ℤ {x | ∃ (a b : ℤˣ) (L' : S.StatedTangle),
        (⟨α, fun _ e => cond e b a⟩ : S.StatedTangle).IsFramedPower 2 L' ∧
          x = StatedSkeinAlgebra.of S o ℤ (-1) L'} := by
  have h : orderOf (-1 : ℤˣ) = 2 := orderOf_eq_prime (by decide) (by decide)
  unfold arcCentralSubalgebra
  rw [h]

/-- The unit `2` of `ZMod 7`, a primitive cube root of unity. -/
def cubeRoot : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- At `ω = 2` over `ZMod 7` (odd `N = 3`), `Z_α` is generated by the framed cubes
`α_{εε'}^{(3)}`.
Catalogue: qt-not-the-central-subalgebra-z-of-an-arc-subalgebra. -/
theorem arcCentralSubalgebra_cubeRoot (α : S.Tangle) :
    arcCentralSubalgebra S o (ZMod 7) cubeRoot α =
      Algebra.adjoin (ZMod 7) {x | ∃ (a b : ℤˣ) (L' : S.StatedTangle),
        (⟨α, fun _ e => cond e b a⟩ : S.StatedTangle).IsFramedPower 3 L' ∧
          x = StatedSkeinAlgebra.of S o (ZMod 7) cubeRoot L'} := by
  have h : orderOf cubeRoot = 3 := orderOf_eq_prime (by decide) (by decide)
  unfold arcCentralSubalgebra
  rw [h]

/-- For an arc `α` (a hypothesis on the input), the one-piece cut `(α)` along the identity of `Σ`
is a face cut of `α` from its end `t = 0`, and the empty cut is not: `IsFaceCut` is neither the
constant `False` nor the constant `True`.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
theorem isFaceCut_test {α : S.Tangle} {a b : S.Edge} (hα : α.IsArc a b) :
    α.IsFaceCut (ContinuousMap.id F) false (fun _ : Fin 1 => α) ∧
      ¬α.IsFaceCut (ContinuousMap.id F) false (Fin.elim0 : Fin 0 → S.Tangle) := by
  have := (Nat.card_eq_one_iff_unique.1 hα.2.1).1
  have hid : ⇑((ContinuousMap.id F).prodMap (ContinuousMap.id (Icc (-1 : ℝ) 1))) = id := by
    funext x
    rfl
  refine ⟨⟨fun _ => ⟨a, b, hα⟩, ?_, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun k => ⟨?_, ?_, ?_⟩⟩, fun h => lt_irrefl 0 (isFaceCut_pos h hα)⟩
  · rw [hid, image_id, iUnion_const]
  · intro i k' _
    rw [Subsingleton.elim k' k]
    rfl
  · intro i k' _
    rw [Subsingleton.elim k' k]
    rfl
  · intro i j k₁ k₂ hj
    have := j.isLt
    omega

/-- For a standard arc `α` (hypotheses on the input), the one-piece cut `(α)` along the identity
of `Σ` is a minimal face cut (no tangle isotopic to `α` has a face cut with no piece), and the empty
cut is not: `IsMinimalFaceCut` is neither the constant `False` nor the constant `True`.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
theorem isMinimalFaceCut_test {α : S.Tangle} {a b : S.Edge} (hα : α.IsArc a b)
    (hs : α.IsStandard) :
    α.IsMinimalFaceCut (ContinuousMap.id F) false (fun _ : Fin 1 => α) ∧
      ¬α.IsMinimalFaceCut (ContinuousMap.id F) false (Fin.elim0 : Fin 0 → S.Tangle) := by
  refine ⟨⟨hs, (isFaceCut_test hα).1, fun α' m c' hiso hc => ?_⟩,
    fun h => (isFaceCut_test hα).2 h.2.1⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    obtain ⟨k⟩ := (Nat.card_pos_iff.1 (by rw [hα.2.1]; exact Nat.one_pos)).1
    have hmem : α.arc k (FramedLink.band 0, 0,
        (⟨1 / 2, by norm_num, by norm_num⟩ : I)) ∈ α.ribbon := Or.inr ⟨k, 0, 0, rfl⟩
    obtain ⟨φ, -, hφ, -⟩ := hiso
    rw [← hφ, ← hc.2.1] at hmem
    simp at hmem
  · exact hm

/-- At an end stated `+` (a hypothesis on the input), the end `v` lies in the critical part and
the other end `v'` does not: the critical part is neither `∅` nor everything.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
theorem criticalPart_test {π : C(F, F')} {α : S'.StatedTangle} {e : Bool} {n : ℕ}
    (c : Fin n → S.Tangle) (h : ∀ k, α.state k e = 1) (k₀ : α.κ) :
    α.arc k₀ ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond e 1 0,
        (⟨1 / 2, by norm_num, by norm_num⟩ : I)) ∈ α.criticalPart o π e c ∧
      α.arc k₀ ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond e 0 1,
          (⟨1 / 2, by norm_num, by norm_num⟩ : I)) ∉ α.criticalPart o π e c := by
  rw [criticalPart_of_state_pos c h]
  refine ⟨⟨k₀, rfl⟩, ?_⟩
  rintro ⟨k, hk⟩
  have := α.injective (a₁ := (k, ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond e 1 0,
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)))) (a₂ := (k₀, ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond e 0 1, (⟨1 / 2, by norm_num, by norm_num⟩ : I)))) hk
  cases e <;> simp [Prod.ext_iff] at this

end StatedArcSubalgebraSanity
