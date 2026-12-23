import Canon.Skein.Algebra.DegreeMap

noncomputable section

namespace DehnThurston

/-- The dictionary between the flat coordinates and the pair `(x.1, x.2)`: for the flat point
`Fin.append x.1 x.2` of `ℝ^{n+n}`, `x_i = x.1 i` and `x_{i+n} = x.2 i` for every `i < n`.
See more: fkl-dimension-trace, §6.4, unnumbered.
Catalogue: qt-def-infinite-sector-q-of-dt-coordinates. -/
theorem append_coordinates {α : Type*} {n : ℕ} (x : (Fin n → α) × (Fin n → α)) (i : ℕ)
    (hi : i < n) :
    Fin.append x.1 x.2 ⟨i, by omega⟩ = x.1 ⟨i, hi⟩ ∧
      Fin.append x.1 x.2 ⟨i + n, by omega⟩ = x.2 ⟨i, hi⟩ := by
  constructor
  · exact Fin.append_left x.1 x.2 ⟨i, hi⟩
  · have h : (⟨i + n, by omega⟩ : Fin (n + n)) = Fin.natAdd n ⟨i, hi⟩ :=
      Fin.ext (by simp [Nat.add_comm])
    rw [h]
    exact Fin.append_right x.1 x.2 ⟨i, hi⟩

/-- The same dictionary through `finSumFinEquiv`: the flat point `Fin.append x.1 x.2` is
`Sum.elim x.1 x.2 ∘ finSumFinEquiv.symm`.
See more: fkl-dimension-trace, §6.4, unnumbered.
Catalogue: qt-def-infinite-sector-q-of-dt-coordinates. -/
theorem append_eq_sum_elim {α : Type*} {n : ℕ} (x : (Fin n → α) × (Fin n → α)) :
    Fin.append x.1 x.2 = Sum.elim x.1 x.2 ∘ finSumFinEquiv.symm := by
  funext j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp only [Fin.append_left, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
      Sum.elim_inl]
  · simp only [Fin.append_right, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inr]

/-- The printed form of `Q∞` on flat coordinates: `x ∈ Q∞` iff its flat point
`y = Fin.append x.1 x.2` satisfies (i) `y_i ≥ 0` for `i < n` and (ii) `y_{i+n} ≥ 0` whenever
`y_i = 0`, `i < n`.
See more: fkl-dimension-trace, §6.4, unnumbered.
Catalogue: qt-def-infinite-sector-q-of-dt-coordinates. -/
theorem mem_infiniteSector_iff_append {n : ℕ} (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    x ∈ infiniteSector (Fin n) ↔ ∀ (i : ℕ) (hi : i < n),
      0 ≤ Fin.append x.1 x.2 ⟨i, by omega⟩ ∧
        (Fin.append x.1 x.2 ⟨i, by omega⟩ = 0 → 0 ≤ Fin.append x.1 x.2 ⟨i + n, by omega⟩) := by
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rw [(append_coordinates x i hi).1, (append_coordinates x i hi).2]
    exact ⟨h1 ⟨i, hi⟩, h2 ⟨i, hi⟩⟩
  · intro h
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · have := (h j.1 j.2).1
      rwa [(append_coordinates x j.1 j.2).1] at this
    · have := (h j.1 j.2).2
      rw [(append_coordinates x j.1 j.2).1, (append_coordinates x j.1 j.2).2] at this
      exact this hj

/-- Characterisation `A = Ā ∩ Q∞`: an integer point `v` lies in the coordinate monoid `A` iff it
lies in the group `Ā` that `A` generates and its real image lies in the infinite sector `Q∞`.
See more: fkl-dimension-trace, §6.4, unnumbered.
Catalogue: qt-def-infinite-sector-q-of-dt-coordinates. -/
theorem mem_coordinateMonoid_iff {ι κ : Type*} (leg : κ → Fin 3 → ι) (v : (ι → ℤ) × (ι → ℤ)) :
    v ∈ coordinateMonoid leg ↔
      v ∈ coordinateGroup leg ∧
        ((fun i ↦ (v.1 i : ℝ)), fun i ↦ (v.2 i : ℝ)) ∈ infiniteSector ι := by
  constructor
  · intro hv
    refine ⟨AddSubgroup.subset_closure hv, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · have h0 : (0 : ℤ) ≤ v.1 i := hv.1 i
      show (0 : ℝ) ≤ (v.1 i : ℝ)
      exact_mod_cast h0
    · have hi' : (v.1 i : ℝ) = 0 := hi
      have h0 : v.1 i = 0 := by exact_mod_cast hi'
      have h1 : (0 : ℤ) ≤ v.2 i := hv.2.2 i h0
      show (0 : ℝ) ≤ (v.2 i : ℝ)
      exact_mod_cast h1
  · rintro ⟨hg, h1, h2⟩
    have hpar : ∀ w ∈ coordinateGroup leg, ∀ c,
        Even (w.1 (leg c 0) + w.1 (leg c 1) + w.1 (leg c 2)) := by
      intro w hw
      induction hw using AddSubgroup.closure_induction with
      | mem w hw => exact hw.2.1
      | zero => intro c; simp
      | add a b _ _ ha hb =>
        intro c
        obtain ⟨x, hx⟩ := ha c
        obtain ⟨y, hy⟩ := hb c
        refine ⟨x + y, ?_⟩
        simp only [Prod.fst_add, Pi.add_apply]
        linarith
      | neg a _ ha =>
        intro c
        obtain ⟨x, hx⟩ := ha c
        refine ⟨-x, ?_⟩
        simp only [Prod.fst_neg, Pi.neg_apply]
        linarith
    refine ⟨fun i ↦ ?_, hpar v hg, fun i hi ↦ ?_⟩
    · have h : (0 : ℝ) ≤ (v.1 i : ℝ) := h1 i
      exact_mod_cast h
    · have h : (0 : ℝ) ≤ (v.2 i : ℝ) := h2 i (by simp [hi])
      exact_mod_cast h

end DehnThurston

namespace ParametrizedPantsDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {B : Finset F}

/-- Characterisation `A = Ā ∩ Q∞` for the coordinate datum `P`: an integer point lies in
`P.coordinateMonoid` iff it lies in `P.coordinateGroup` and its real image lies in `Q∞`.
See more: fkl-dimension-trace, §6.4, unnumbered.
Catalogue: qt-def-infinite-sector-q-of-dt-coordinates. -/
theorem mem_coordinateMonoid_iff (P : ParametrizedPantsDecomposition 𝓝 F B)
    (v : (Fin (P.d + P.s) → ℤ) × (Fin (P.d + P.s) → ℤ)) :
    v ∈ P.coordinateMonoid ↔
      v ∈ P.coordinateGroup ∧ ((fun i ↦ (v.1 i : ℝ)), fun i ↦ (v.2 i : ℝ)) ∈
        DehnThurston.infiniteSector (Fin (P.d + P.s)) :=
  DehnThurston.mem_coordinateMonoid_iff _ v

end ParametrizedPantsDecomposition
