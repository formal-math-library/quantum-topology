import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.NormalFamily

/-!
# What meets in a family of ribbon diagrams

In a family of diagrams the pieces meet at every time where they meet at one time.

## Main results

* `Canon.SkeinDiagram.IsDiagramFamily.curve_eq_coupon`: ends stay at their places.
* `Canon.SkeinDiagram.IsDiagramFamily.height_curve_mem_iff`: points stay between the faces.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S} {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ}

omit [FiniteDimensional ℝ E] in
/-- An end of an arc at a place of a coupon stays there. -/
theorem IsDiagramFamily.endPoint_eq_portAt [T2Space S]
    (hf : IsDiagramFamily T loop edge coupon) {i : Fin T.graph.numEdges} {b : Fin 2}
    {x : Σ c, (T.graph.label c).Port} {s₀ : ℝ}
    (h : (edge i (s₀, ((b : ℕ) : ℝ))).proj = coupon x.1 (s₀, (T.graph.label x.1).portPoint x.2))
    (s : ℝ) :
    (edge i (s, ((b : ℕ) : ℝ))).proj = coupon x.1 (s, (T.graph.label x.1).portPoint x.2) := by
  have hpt : Continuous fun s => (edge i (s, ((b : ℕ) : ℝ))).proj :=
    (Bundle.contMDiff_proj (n := ∞) (IB := I.prod 𝓘(ℝ))
      (TangentSpace (I.prod 𝓘(ℝ)) : S × ℝ → Type _)).continuous.comp
        ((hf.smooth_edge i).continuousOn.comp_continuous
          (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, arcEnd_mem_Icc b⟩)
  set B : (Σ c, (T.graph.label c).Port) → Set ℝ := fun y =>
    {s | (edge i (s, ((b : ℕ) : ℝ))).proj = coupon y.1 (s, (T.graph.label y.1).portPoint y.2)}
  set A : Set ℝ := (fun s => (edge i (s, ((b : ℕ) : ℝ))).proj.2) ⁻¹' {0, 1}
  have hB : ∀ y, IsClosed (B y) := fun y => isClosed_eq hpt
    ((hf.smooth_coupon y.1).continuous.comp (continuous_id.prodMk continuous_const))
  have hA : IsClosed A := (Set.toFinite _).isClosed.preimage (continuous_snd.comp hpt)
  have hcover : ∀ t, t ∈ A ∨ ∃ y, t ∈ B y := fun t => by
    rcases (hf.member t).end_free_or_attached i b with ⟨-, hm⟩ | ⟨⟨⟨c, p⟩, hx⟩, -⟩
    exacts [.inl hm, .inr ⟨⟨c, p⟩, ((hf.member t).graph.attached i b c p hx).2.2.1⟩]
  have hone : ∀ t y y', t ∈ B y → t ∈ B y' → y = y' := fun t y y' hy hy' =>
    (hf.isValid t).portAt_injective (hy.symm.trans hy')
  have hnA : ∀ t y, t ∈ B y → t ∉ A := fun t y hy hm => by
    obtain ⟨η, hη⟩ := (hf.member t).collar
    have := IsCollarWidth.coupon_mem (T := hf.member t) hη y.1
      ((T.graph.label y.1).portPoint_mem y.2)
    change (coupon y.1 (t, (T.graph.label y.1).portPoint y.2)).2 ∈ _ at this
    rw [← show (edge i (t, ((b : ℕ) : ℝ))).proj = _ from hy] at this
    obtain ⟨h0, h1, -⟩ := id hη
    have hm' : (edge i (t, ((b : ℕ) : ℝ))).proj.2 = 0 ∨ (edge i (t, ((b : ℕ) : ℝ))).proj.2 = 1 := hm
    rcases hm' with hm' | hm' <;> rw [hm'] at this <;> linarith [this.1, this.2]
  have hcompl : (B x)ᶜ = A ∪ ⋃ y : {y // y ≠ x}, B y.1 := Set.ext fun t => by
    refine ⟨fun ht => (hcover t).imp_right fun ⟨y, hy⟩ =>
      mem_iUnion.2 ⟨⟨y, fun e => ht (show t ∈ B x from e ▸ hy)⟩, hy⟩, ?_⟩
    rintro (ht | ht) hx
    · exact hnA t x hx ht
    · obtain ⟨⟨y, hy⟩, hty⟩ := mem_iUnion.1 ht
      exact hy (hone t y x hty hx)
  have huniv : B x = univ := IsClopen.eq_univ
    ⟨hB x, isClosed_compl_iff.1 (hcompl ▸ hA.union (isClosed_iUnion_of_finite fun y => hB y.1))⟩
    ⟨s₀, h⟩
  exact eq_univ_iff_forall.1 huniv s

omit [FiniteDimensional ℝ E] in
/-- A point of a strand is on a coupon at all times when it is so at one. -/
theorem IsDiagramFamily.curve_eq_coupon [T2Space S] (hf : IsDiagramFamily T loop edge coupon)
    {s₀ : ℝ} {σ : (hf.member s₀).graph.Strand} {u : ℝ} (hu : u ∈ (hf.member s₀).graph.domain σ)
    {c : Fin T.graph.numCoupons} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (h : (hf.member s₀).graph.curve σ u = coupon c (s₀, p)) (s : ℝ) :
    (hf.member s).graph.curve σ u = coupon c (s, p) := by
  obtain ⟨i, b, q, rfl, rfl, -, hpq⟩ :=
    (hf.member s₀).graph.exists_port_of_curve_eq_coupon hu (c := c) hp h
  subst hpq
  exact hf.endPoint_eq_portAt (x := ⟨c, q⟩) h s

omit [FiniteDimensional ℝ E] in
/-- A point of a strand is strictly between the faces at all times when it is so at one. -/
theorem IsDiagramFamily.height_curve_mem_iff [T2Space S]
    (hf : IsDiagramFamily T loop edge coupon) (σ : (hf.member 0).graph.Strand) {u : ℝ}
    (hu : u ∈ (hf.member 0).graph.domain σ) (s : ℝ) :
    ((hf.member s).graph.curve σ u).2 ∈ Ioo (0 : ℝ) 1 ↔
      ((hf.member 0).graph.curve σ u).2 ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ r r', ((hf.member r).graph.curve σ u).2 ∉ Ioo (0 : ℝ) 1 →
      ((hf.member r').graph.curve σ u).2 ∉ Ioo (0 : ℝ) 1 := fun r r' hn => by
    obtain ⟨η, hη⟩ := (hf.member r).collar
    have hmem := IsCollarWidth.height_mem (T := hf.member r) hη σ (t := u) (by exact hu)
    have hface : ((hf.member r).graph.curve σ u).2 = 0 ∨ ((hf.member r).graph.curve σ u).2 = 1 := by
      rcases hmem.1.eq_or_lt with h | h
      · exact .inl h.symm
      · exact .inr (hmem.2.eq_or_lt.resolve_right fun h' => hn ⟨h, h'⟩)
    obtain ⟨i, b, rfl, rfl, -⟩ := (hf.member r).exists_free_of_height_eq (by exact hu) hface
    have hfix := hf.height_end_fixed i b r' (s₀ := r) (h₀ := (edge i (r, ((b : ℕ) : ℝ))).proj.2) rfl
      hface
    show (edge i (r', ((b : ℕ) : ℝ))).proj.2 ∉ _
    rw [hfix]
    exact hn
  exact ⟨fun h => by_contra fun hn => key 0 s hn h, fun h => by_contra fun hn => key s 0 hn h⟩

end Canon.SkeinDiagram

end
