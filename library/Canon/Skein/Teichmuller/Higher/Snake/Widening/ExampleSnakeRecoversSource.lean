import Canon.Skein.Teichmuller.Higher.Snake

noncomputable section
open Matrix HigherTeichmuller TrivalentRibbonGraph

namespace HigherTeichmuller.SnakeRecoversSource

/-- `m = 3`: the snake from `A` going twice towards `B`, with the flags (on frames)
`A = (e₀, e₁, e₂)`, `B = (e₂, e₁, e₀)`, `C = ((1, 2, 1), (0, 1, 1), e₀)` of `ℚ³` (generic: the
lines `⟨e₀⟩`, `⟨e₂⟩`, `⟨(1, 2, 1)⟩` span, none lies in another flag's plane, and the three planes
meet in `0`), from `v₁ = e₀`,
has the vectors `(e₀, e₁, e₂)`. Not proved here: `V_{1,1,0} = ⟨e₁⟩`, `V_{1,0,1} = ⟨(1, 1, 0)⟩`,
`V_{0,2,0} = ⟨e₂⟩`, `V_{0,1,1} = ⟨(0, 1, 1)⟩`; both sides `A → B` run against the
counterclockwise orientation, so `v + w ∈ V₃`: `e₀ + e₁ ∈ V_{1,0,1}`, `e₁ + e₂ ∈ V_{0,1,1}`.
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem frame_three_AB_AB (s : Snake 2) (hc : s.corner = 0)
    (hv : s.vertex = ![![2, 0, 0], ![1, 1, 0], ![0, 2, 0]]) (ht : s.turn = ![1, 1])
    (x : Fin 3 → Fin (2 + 1) → Fin 3 → ℚ)
    (hx : x = ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]],
      ![![1, 2, 1], ![0, 1, 1], ![1, 0, 0]]]) :
    s.frame ℚ x ![1, 0, 0] = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
  have hker : ∀ (f : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) (i : Fin 3) (a : Fin 3 → ℕ) (w : Fin 3 → ℚ),
      w ∈ snakeLine ℚ x a → (∀ j : Fin (2 + 1), (j : ℕ) + a i ≤ 2 → f (x i j) = 0) →
        f w = 0 := by
    intro f i a w hw hf
    have h := (Submodule.span_le (p := LinearMap.ker f)).2 ?_ ((Submodule.mem_iInf _).1 hw i)
    · exact LinearMap.mem_ker.1 h
    · rintro _ ⟨j, hj, rfl⟩
      exact LinearMap.mem_ker.2 (hf j hj)
  let f : (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun u => u 0 - u 1 + u 2
      map_add' := fun u u' => by
        show (u + u') 0 - (u + u') 1 + (u + u') 2 = (u 0 - u 1 + u 2) + (u' 0 - u' 1 + u' 2)
        simp only [Pi.add_apply]; ring
      map_smul' := fun c u => by
        show (c • u) 0 - (c • u) 1 + (c • u) 2 = c • (u 0 - u 1 + u 2)
        simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hf : ∀ u, f u = u 0 - u 1 + u 2 := fun _ => rfl
  have h1 : s.frame ℚ x ![1, 0, 0] 1 = ![0, 1, 0] := by
    show s.frame ℚ x ![1, 0, 0] (Fin.succ 0) = _
    show greySideFrame ℚ (s.vertex (Fin.castSucc 0) - Pi.single s.corner 1) x s.corner (s.turn 0)
      ![1, 0, 0] 1 = _
    have e : s.vertex (Fin.castSucc 0) - Pi.single s.corner 1 = ![1, 0, 0] := by
      rw [hv, hc]; decide
    have et : s.turn 0 = 1 := by rw [ht]; rfl
    rw [e, et, hc]
    unfold greySideFrame
    dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hu : (![1, 0, 0] : Fin 3 → ℕ) + Pi.single (1 : Fin 3) 1 = ![1, 1, 0] := by decide
    have hw : (![1, 0, 0] : Fin 3 → ℕ) + Pi.single (-((0 : Fin 3) + 1)) 1 = ![1, 0, 1] := by
      decide
    have hσ : ¬ ((1 : Fin 3) = 0 + 2) := by decide
    rw [hu, hw, if_neg hσ]
    simp only [one_smul]
    refine (dif_pos ?c).trans ?_
    · refine ⟨![0, 1, 0], ?_, ?_⟩
      · unfold snakeLine
        rw [Submodule.mem_iInf]
        intro i
        fin_cases i
        · exact Submodule.subset_span ⟨1, by decide, by rw [hx]; rfl⟩
        · exact Submodule.subset_span ⟨1, by decide, by rw [hx]; rfl⟩
        · have e' : (![0, 1, 0] : Fin 3 → ℚ) = ![1, 2, 1] - ![0, 1, 1] - ![1, 0, 0] := by
            funext t; fin_cases t <;> simp <;> norm_num
          rw [e']
          exact sub_mem (sub_mem (Submodule.subset_span ⟨0, by decide, by rw [hx]; rfl⟩)
            (Submodule.subset_span ⟨1, by decide, by rw [hx]; rfl⟩))
            (Submodule.subset_span ⟨2, by decide, by rw [hx]; rfl⟩)
      · rw [one_smul]
        unfold snakeLine
        rw [Submodule.mem_iInf]
        intro i
        fin_cases i
        · exact add_mem (Submodule.subset_span ⟨0, by decide, by rw [hx]; rfl⟩)
            (Submodule.subset_span ⟨1, by decide, by rw [hx]; rfl⟩)
        · rw [add_comm (![1, 0, 0] : Fin 3 → ℚ)]
          exact add_mem (Submodule.subset_span ⟨1, by decide, by rw [hx]; rfl⟩)
            (Submodule.subset_span ⟨2, by decide, by rw [hx]; rfl⟩)
        · have e' : (![1, 0, 0] : Fin 3 → ℚ) + ![0, 1, 0] = ![1, 2, 1] - ![0, 1, 1] := by
            funext t; fin_cases t <;> simp <;> norm_num
          rw [e']
          exact sub_mem (Submodule.subset_span ⟨0, by decide, by rw [hx]; rfl⟩)
            (Submodule.subset_span ⟨1, by decide, by rw [hx]; rfl⟩)
    generalize_proofs hp
    obtain ⟨hw1, hw2⟩ := hp.choose_spec
    generalize hp.choose = w at hw1 hw2 ⊢
    have a2 := hker (LinearMap.proj 2) 0 _ w hw1
      (by intro j hj; fin_cases j <;> simp [hx] at hj ⊢ <;> norm_num)
    have a0 := hker (LinearMap.proj 0) 1 _ w hw1
      (by intro j hj; fin_cases j <;> simp [hx] at hj ⊢ <;> norm_num)
    have a1 := hker f 2 _ _ hw2
      (by intro j hj; fin_cases j <;> simp [hx, hf] at hj ⊢ <;> norm_num)
    simp [hf, Matrix.vecHead, Matrix.vecTail] at a0 a1 a2
    funext t
    fin_cases t <;> simp <;> linarith
  funext k
  fin_cases k
  · rfl
  · exact h1
  · show s.frame ℚ x ![1, 0, 0] (Fin.succ 1) = _
    show greySideFrame ℚ (s.vertex (Fin.castSucc 1) - Pi.single s.corner 1) x s.corner (s.turn 1)
      (s.frame ℚ x ![1, 0, 0] (Fin.castSucc 1)) 1 = _
    have e1 : s.frame ℚ x ![1, 0, 0] (Fin.castSucc 1) = ![0, 1, 0] := h1
    rw [e1]
    have e : s.vertex (Fin.castSucc 1) - Pi.single s.corner 1 = ![0, 1, 0] := by
      rw [hv, hc]; decide
    have et : s.turn 1 = 1 := by rw [ht]; rfl
    rw [e, et, hc]
    unfold greySideFrame
    dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hu : (![0, 1, 0] : Fin 3 → ℕ) + Pi.single (1 : Fin 3) 1 = ![0, 2, 0] := by decide
    have hw : (![0, 1, 0] : Fin 3 → ℕ) + Pi.single (-((0 : Fin 3) + 1)) 1 = ![0, 1, 1] := by
      decide
    have hσ : ¬ ((1 : Fin 3) = 0 + 2) := by decide
    rw [hu, hw, if_neg hσ]
    simp only [one_smul]
    refine (dif_pos ?c2).trans ?_
    · refine ⟨![0, 0, 1], ?_, ?_⟩
      · unfold snakeLine
        rw [Submodule.mem_iInf]
        intro i
        fin_cases i
        · exact Submodule.subset_span ⟨2, by decide, by rw [hx]; rfl⟩
        · exact Submodule.subset_span ⟨0, by decide, by rw [hx]; rfl⟩
        · have e3 : (![0, 0, 1] : Fin 3 → ℚ) = (2 : ℚ) • ![0, 1, 1] - ![1, 2, 1] + ![1, 0, 0] := by
            funext t; fin_cases t <;> simp <;> norm_num
          rw [e3]
          exact add_mem (sub_mem
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by decide, by rw [hx]; rfl⟩))
            (Submodule.subset_span ⟨0, by decide, by rw [hx]; rfl⟩))
            (Submodule.subset_span ⟨2, by decide, by rw [hx]; rfl⟩)
      · rw [one_smul]
        unfold snakeLine
        rw [Submodule.mem_iInf]
        intro i
        fin_cases i
        · exact add_mem (Submodule.subset_span ⟨1, by decide, by rw [hx]; rfl⟩)
            (Submodule.subset_span ⟨2, by decide, by rw [hx]; rfl⟩)
        · rw [add_comm (![0, 1, 0] : Fin 3 → ℚ)]
          exact add_mem (Submodule.subset_span ⟨0, by decide, by rw [hx]; rfl⟩)
            (Submodule.subset_span ⟨1, by decide, by rw [hx]; rfl⟩)
        · have e' : (![0, 1, 0] : Fin 3 → ℚ) + ![0, 0, 1] = ![0, 1, 1] := by
            funext t; fin_cases t <;> simp <;> norm_num
          rw [e']
          exact Submodule.subset_span ⟨1, by decide, by rw [hx]; rfl⟩
    generalize_proofs hp
    obtain ⟨hw1, hw2⟩ := hp.choose_spec
    generalize hp.choose = w at hw1 hw2 ⊢
    have a0 := hker (LinearMap.proj 0) 1 _ w hw1
      (by intro j hj; fin_cases j <;> simp [hx] at hj ⊢ <;> norm_num)
    have a1 := hker (LinearMap.proj 1) 1 _ w hw1
      (by intro j hj; fin_cases j <;> simp [hx] at hj ⊢ <;> norm_num)
    have a2 := hker f 2 _ _ hw2
      (by intro j hj; fin_cases j <;> simp [hx, hf] at hj ⊢ <;> norm_num)
    simp [hf, Matrix.vecHead, Matrix.vecTail] at a0 a1 a2
    funext t
    fin_cases t <;> simp <;> linarith

/-- The fallback of `greySideFrame` on a true side (`i ≠ j`) off the generic locus: with the three
flags of `ℚ²` equal (`A = B = C = ⟨e₀⟩`, on the frame `(e₀, e₁)`), the side `A → B` of the grey
triangle `0` from `v = e₁` (not on the line of `A`) has no `w ∈ B` with `v + w ∈ C`, and the second
vector is `0`.
Catalogue: qt-con-projective-basis-of-v-associated-to-a-snake. -/
theorem greySideFrame_equal_flags (x : Fin 3 → Fin (1 + 1) → Fin 2 → ℚ)
    (hx : x = ![![![1, 0], ![0, 1]], ![![1, 0], ![0, 1]], ![![1, 0], ![0, 1]]]) :
    greySideFrame ℚ 0 x 0 1 ![0, 1] = ![![0, 1], 0] := by
  have hker : ∀ (i : Fin 3) (a : Fin 3 → ℕ) (w : Fin 2 → ℚ), a i = 1 →
      w ∈ snakeLine ℚ x a → w 1 = 0 := by
    intro i a w hai hw
    have h := (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℚ)
      (φ := fun _ : Fin 2 => ℚ) 1))).2 ?_ ((Submodule.mem_iInf _).1 hw i)
    · exact LinearMap.mem_ker.1 h
    · rintro _ ⟨j, hj, rfl⟩
      have hj' : (j : ℕ) + a i ≤ 1 := hj
      rw [hai] at hj'
      have hj0 : j = 0 := Fin.ext (by simp; omega)
      subst hj0
      fin_cases i <;> simp [hx]
  funext k
  fin_cases k
  · rfl
  · show greySideFrame ℚ 0 x 0 1 ![0, 1] 1 = 0
    unfold greySideFrame
    dsimp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine dif_neg ?_
    rintro ⟨w, h1, h2⟩
    have a := hker 1 _ w (by decide) h1
    have b := hker (-((0 : Fin 3) + 1)) _ _ (by decide) h2
    simp [a] at b

/-- On a leg (`pair` fixes the half-edge `(v, k)`), the `b`-step of `Δ` from either pinning of the
side `{k, k + 1}` returns to the same hexagon, `(i, j) ↦ (j, i)`: it is the `a`-step. The source's
far rectangle corners are not states: on a leg the formula of
`deltaStep`, with `pair (v, k) = (v, k)` and `σ t = k + k + 1 − t`, gives this value; its docstring
does not single legs out.
Catalogue: qt-con-the-graph-and-the-path-holonomy-m-p-on-it. -/
theorem deltaStep_b_eq_a_of_leg (Γ : TrivalentRibbonGraph) (x : Γ.Vertex × HexagonVertex)
    (k : Fin 3) (hk : Γ.pair (x.1, k) = (x.1, k)) (hx : x.2.1 = (k, k + 1) ∨ x.2.1 = (k + 1, k)) :
    Γ.deltaStep x .b = Γ.deltaStep x .a := by
  obtain ⟨v, ⟨⟨i, j⟩, hij⟩⟩ := x
  simp only [Prod.mk.injEq] at hx
  have hne : ∀ j : Fin 3, ¬ (j = j + 1 + 1) := by decide
  have a1 : ∀ i : Fin 3, i + i + 1 - i = i + 1 := by decide
  have a2 : ∀ i : Fin 3, i + i + 1 - (i + 1) = i := by decide
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [deltaStep, if_pos, hk]
    exact Prod.ext rfl (Subtype.ext (Prod.ext (a1 i) (a2 i)))
  · simp only [deltaStep, if_neg (hne j), hk]
    exact Prod.ext rfl (Subtype.ext (Prod.ext (a2 j) (a1 j)))

/-- On a graph all of whose half-edges are legs (`pair = id`: a tripod at each vertex), every
`b`-step of `Δ`
is the `a`-step `(v, (i, j)) ↦ (v, (j, i))`.
Catalogue: qt-con-the-graph-and-the-path-holonomy-m-p-on-it. -/
theorem deltaStep_b_of_pair_eq_id (Γ : TrivalentRibbonGraph) (hΓ : Γ.pair = id)
    (x : Γ.Vertex × HexagonVertex) :
    Γ.deltaStep x .b = (x.1, ⟨(x.2.1.2, x.2.1.1), x.2.2.symm⟩) := by
  obtain ⟨v, ⟨⟨i, j⟩, hij⟩⟩ := x
  have key : ∀ i j : Fin 3, i ≠ j → (i, j) = (i, i + 1) ∨ (i, j) = (j + 1, j) := by decide
  rcases key i j hij with h | h
  · exact (deltaStep_b_eq_a_of_leg Γ (v, ⟨(i, j), hij⟩) i (by rw [hΓ]; rfl) (Or.inl h)).trans rfl
  · exact (deltaStep_b_eq_a_of_leg Γ (v, ⟨(i, j), hij⟩) j (by rw [hΓ]; rfl) (Or.inr h)).trans rfl

/-- The fallback of `coordAt`: off the inner triples (here `(m, 0, 0)`, a corner of the triangle,
two entries zero) the value is `1`, for every graph, vertex and coordinate vector.
Catalogue: qt-con-assignment-of-m-a-m-b-m-c-to-the-three-edge-types-of-from-gi. -/
theorem coordAt_corner {K : Type*} [Field K] {n : ℕ} (Γ : TrivalentRibbonGraph)
    (X : Γ.indexSetJ (n + 1) → Kˣ) (v : Γ.Vertex) : Γ.coordAt X v ![n + 1, 0, 0] = 1 := by
  unfold coordAt
  rw [dif_neg]
  intro h
  simp only [innerTriples, Finset.mem_filter] at h
  have := h.2 1 2 (by decide)
  simp at this

/-- The fallback of `coordAt` that `deltaElement` reaches (`IsXChartValue` uses `b`-edges only off
legs): where the half-edge `(v, 0)` is a leg, the point
`(1, 1, 0)` of the triangle at `v` (`m = 2`; the triple that `deltaElement` reads on the `b`-edge
from `(v, (0, 1))`) is glued to no other point and lies on a boundary edge, so it is off `J²_Γ`
and `coordAt` is `1` there, for every coordinate vector.
Catalogue: qt-con-assignment-of-m-a-m-b-m-c-to-the-three-edge-types-of-from-gi. -/
theorem coordAt_leg {K : Type*} [Field K] (Γ : TrivalentRibbonGraph) (v : Γ.Vertex)
    (hk : Γ.pair (v, 0) = (v, 0)) (X : Γ.indexSetJ (1 + 1) → Kˣ) :
    Γ.coordAt X v ![1, 1, 0] = 1 := by
  have hmem : ∀ q : Γ.Vertex × Fin 3,
      Γ.dualTriangulation.side q.1 q.2 = Γ.dualTriangulation.side v 0 → q = (v, 0) := by
    intro q hq
    have h1 : q ∈ (Γ.dualTriangulation.side q.1 q.2).1 := by
      show q ∈ ({(q.1, q.2), Γ.pair (q.1, q.2)} : Finset _)
      simp
    rw [hq] at h1
    change q ∈ ({(v, 0), Γ.pair (v, 0)} : Finset _) at h1
    rw [hk] at h1
    simpa using h1
  have ht : (![1, 1, 0] : Fin 3 → ℕ) ∈ innerTriples (1 + 1) := by decide
  unfold coordAt
  rw [dif_pos ht, dif_neg]
  intro hJ
  obtain ⟨p, hp, hall⟩ := hJ
  have noL : ∀ x y, x = ((v, ⟨![1, 1, 0], ht⟩) : Γ.Vertex × innerTriples (1 + 1)) →
      ¬ Γ.dualTriangulation.mGluing (1 + 1) x y := by
    rintro x y rfl ⟨i, j, hne, hs, hz1, -, -, -⟩
    fin_cases i
    · exact hne (hmem (y.1, j) hs.symm).symm
    · simp at hz1
    · simp at hz1
  have noR : ∀ x y, y = ((v, ⟨![1, 1, 0], ht⟩) : Γ.Vertex × innerTriples (1 + 1)) →
      ¬ Γ.dualTriangulation.mGluing (1 + 1) x y := by
    rintro x y rfl ⟨i, j, hne, hs, -, hz2, -, -⟩
    fin_cases j
    · exact hne (hmem (x.1, i) hs)
    · simp at hz2
    · simp at hz2
  have inv : ∀ a b, Relation.EqvGen (Γ.dualTriangulation.mGluing (1 + 1)) a b →
      (a = ((v, ⟨![1, 1, 0], ht⟩) : Γ.Vertex × innerTriples (1 + 1)) ↔
        b = ((v, ⟨![1, 1, 0], ht⟩) : Γ.Vertex × innerTriples (1 + 1))) := by
    intro a b h
    induction h with
    | rel x y hxy => exact ⟨fun hx => absurd hxy (noL x y hx), fun hy => absurd hxy (noR x y hy)⟩
    | refl => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have hp0 := (inv _ _ (Quot.eqvGen_exact hp)).2 rfl
  subst hp0
  have hI := hall 0 rfl
  have hU : Nat.card {q : Γ.Vertex × Fin 3 //
      Γ.dualTriangulation.side q.1 q.2 = Γ.dualTriangulation.side v 0} = 1 := by
    haveI : Unique {q : Γ.Vertex × Fin 3 //
        Γ.dualTriangulation.side q.1 q.2 = Γ.dualTriangulation.side v 0} :=
      ⟨⟨⟨(v, 0), rfl⟩⟩, fun a => Subtype.ext (hmem a.1 a.2)⟩
    exact Nat.card_unique
  have h2 : Nat.card {q : Γ.Vertex × Fin 3 //
      Γ.dualTriangulation.side q.1 q.2 = Γ.dualTriangulation.side v 0} = 2 := hI
  omega

end HigherTeichmuller.SnakeRecoversSource
