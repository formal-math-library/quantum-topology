import Canon.Published3.Bordism.CollaredEmbedding
import Canon.Bordism.Ends
import Canon.Lemmas.Links3.Bordism.CollaredCylinder
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Tests of collared embeddings of a bordism

* The cylinder over every closed manifold has a collared embedding in a slab of a Euclidean space.
* The image of a collared embedding is a submanifold as in the first description of the
  cobordism category: near each wall of the slab it is the product of its end with an interval, and
  its boundary consists of its points in the walls.
* The two ends are smoothly embedded in the walls, the incoming end in the lower one.
* Between empty ends a collared embedding is an embedding of a closed manifold strictly between the
  two heights.
* A collared embedding of a bordism with an incoming end is no longer one after a shear of the slab
  that moves the points of each height by a multiple of this height.
-/

namespace Published3

open scoped Manifold ContDiff
open Set Function BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {a b : ℝ}

/-- Value. The cylinder over a closed manifold has a collared embedding in the slab between the
heights `0` and `1` over some Euclidean space. -/
theorem exists_isCollaredEmbedding_cylinder (M : ClosedOrientedManifold m) :
    ∃ (n : ℕ) (j : (cylinder M).carrier → EuclideanSpace ℝ (Fin n) × ℝ),
      IsCollaredEmbedding (cylinder M) 0 1 j := by
  obtain ⟨n, e, he, hi, hd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 m) (M := M.carrier)
  obtain ⟨j, h1, h2, h3⟩ := exists_cylinder_embedding M he hi.injective hd
  exact ⟨n, j, zero_lt_one, h1, h3,
    ⟨e, 1 / 16, by norm_num, fun t x ht => by rw [(h2 t x ht).1, zero_add]⟩,
    ⟨e, 1 / 16, by norm_num, fun t x ht => (h2 t x ht).2⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : W.carrier → E × ℝ}

/-- The incoming end is sent to the lower wall. -/
private theorem height_in (h : IsCollaredEmbedding W a b j) {t : EuclideanHalfSpace 1}
    (ht : t.1 0 = 0) (x : M.carrier) : (j (W.inCollar (t, x))).2 = a := by
  obtain ⟨j₀, ε, hε, hj⟩ := h.inCollar
  rw [hj t x (ht.trans_lt hε), ht, add_zero]

/-- The outgoing end is sent to the upper wall. -/
private theorem height_out (h : IsCollaredEmbedding W a b j) {t : EuclideanHalfSpace 1}
    (ht : t.1 0 = 0) (y : N.carrier) : (j (W.outCollar (t, y))).2 = b := by
  obtain ⟨j₁, ε, hε, hj⟩ := h.outCollar
  rw [hj t y (ht.trans_lt hε), ht, sub_zero]

/-- Property. The boundary of the bordism consists of the points in the two walls of the slab. -/
theorem IsCollaredEmbedding.mem_boundary_iff (h : IsCollaredEmbedding W a b j) (w : W.carrier) :
    w ∈ (𝓡∂ (m + 1)).boundary W.carrier ↔ (j w).2 = a ∨ (j w).2 = b := by
  constructor
  · rw [W.boundary_eq]
    rintro (⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩)
    · exact .inl (height_in h ht x)
    · exact .inr (height_out h ht y)
  · intro hw
    by_contra hb
    have hi : (𝓡∂ (m + 1)).IsInteriorPoint w := by
      have := (𝓡∂ (m + 1)).interior_union_boundary_eq_univ (M := W.carrier)
      exact (this.ge (mem_univ w)).resolve_right hb
    have := h.mem_Ioo w hi
    rcases hw with hw | hw
    · exact this.1.ne' hw
    · exact this.2.ne hw

/-- A continuous function on a compact space that is positive outside an open set is bounded below
by a positive number there. -/
private theorem exists_pos_forall_lt {X : Type} [TopologicalSpace X] [CompactSpace X] {u : X → ℝ}
    (hu : Continuous u) {O : Set X} (hO : IsOpen O) (h : ∀ x ∉ O, 0 < u x) :
    ∃ δ > 0, ∀ x, u x < δ → x ∈ O := by
  rcases Oᶜ.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun x _ => by_contra fun hx => h0.subset hx⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn h0 hu.continuousOn
    exact ⟨u x₀, h x₀ hx₀, fun x hx => by_contra fun hx' => hx.not_ge (hmin hx')⟩

omit [NormedSpace ℝ E] in
/-- The image near a wall at the height `r`, for a collar that leaves this wall upwards for `σ = 1`
and downwards for `σ = -1`. -/
private theorem exists_product_near_wall {X P : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace P] {j : X → E × ℝ} (hj : Continuous j) {c : EuclideanHalfSpace 1 × P → X}
    (hc : IsOpenMap c) {σ r : ℝ} (hσ : σ * σ = 1) {j₀ : P → E} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ (t : EuclideanHalfSpace 1) (y : P), t.1 0 < ε₀ → j (c (t, y)) = (j₀ y, r + σ * t.1 0))
    (hpos : ∀ w, w ∉ c '' {p | p.1.1 0 = 0} → 0 < σ * ((j w).2 - r)) :
    ∃ ε > 0, ∀ (x : E) (s : ℝ), σ * (s - r) < ε →
      ((x, s) ∈ range j ↔ 0 ≤ σ * (s - r) ∧ (x, r) ∈ range j) := by
  have hO : IsOpen (c '' {p | p.1.1 0 < ε₀}) :=
    hc _ (isOpen_lt (by fun_prop) continuous_const)
  have hu : Continuous fun w => σ * ((j w).2 - r) := by fun_prop
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_forall_lt hu hO fun w hw => hpos w fun ⟨p, hp, hpw⟩ =>
    hw ⟨p, (hp : p.1.1 0 = 0).trans_lt hε₀, hpw⟩
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, fun x s hs => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨⟨t, y⟩, ht, rfl⟩ := hδ' w (by rw [hw]; exact hs.trans_le (min_le_right _ _))
    rw [h t y ht, Prod.mk.injEq] at hw
    refine ⟨?_, c (Manifold.halfLineMk 0, y), ?_⟩
    · rw [← hw.2, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
      exact t.2
    · rw [h _ y (by simpa [Manifold.halfLineMk] using hε₀), hw.1]
      simp [Manifold.halfLineMk]
  · rintro ⟨h0, w, hw⟩
    obtain ⟨⟨t, y⟩, ht, rfl⟩ := hδ' w (by rw [hw]; simpa using hδ)
    rw [h t y ht, Prod.mk.injEq] at hw
    have ht' : (Manifold.halfLineMk (σ * (s - r))).1 0 = σ * (s - r) := by
      simp [Manifold.halfLineMk, h0]
    refine ⟨c (Manifold.halfLineMk (σ * (s - r)), y), ?_⟩
    rw [h _ y (ht'.trans_lt (hs.trans_le (min_le_left _ _))), ht', ← mul_assoc, hσ, hw.1]
    simp

/-- Property. Near each wall of the slab the image is the product of the end in this wall with an
interval. -/
theorem IsCollaredEmbedding.exists_product_near_walls (h : IsCollaredEmbedding W a b j) :
    ∃ ε > 0, ∀ (x : E) (s : ℝ),
      (s < a + ε → ((x, s) ∈ range j ↔ a ≤ s ∧ (x, a) ∈ range j)) ∧
      (b - ε < s → ((x, s) ∈ range j ↔ s ≤ b ∧ (x, b) ∈ range j)) := by
  have hj : Continuous j := h.isSmoothEmbedding.isEmbedding.continuous
  have hb (w : W.carrier) : (j w).2 ∈ Ioo a b ∨ w ∈ W.inCollar '' {p | p.1.1 0 = 0} ∧ (j w).2 = a ∨
      w ∈ W.outCollar '' {p | p.1.1 0 = 0} ∧ (j w).2 = b := by
    by_cases hw : w ∈ (𝓡∂ (m + 1)).boundary W.carrier
    · rw [W.boundary_eq] at hw
      rcases hw with hw | hw
      · obtain ⟨⟨t, x⟩, ht, rfl⟩ := hw
        exact .inr (.inl ⟨⟨_, ht, rfl⟩, height_in h ht x⟩)
      · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
        exact .inr (.inr ⟨⟨_, ht, rfl⟩, height_out h ht y⟩)
    · exact .inl (h.mem_Ioo w (((𝓡∂ (m + 1)).interior_union_boundary_eq_univ
        (M := W.carrier)).ge (mem_univ w) |>.resolve_right hw))
  obtain ⟨j₀, ε₀, hε₀, hj₀⟩ := h.inCollar
  obtain ⟨j₁, ε₁, hε₁, hj₁⟩ := h.outCollar
  obtain ⟨δ₀, hδ₀, h0⟩ := exists_product_near_wall (σ := 1) (r := a) hj
    W.isLocalDiffeomorph_inCollar.isOpenMap (by norm_num) hε₀ (fun t y ht => by
      rw [hj₀ t y ht, one_mul]) fun w hw => by
      rcases hb w with h' | h' | h'
      · linarith [h'.1]
      · exact absurd h'.1 hw
      · linarith [h'.2, h.lt]
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_product_near_wall (σ := -1) (r := b) hj
    W.isLocalDiffeomorph_outCollar.isOpenMap (by norm_num) hε₁ (fun t y ht => by
      rw [hj₁ t y ht, neg_one_mul, sub_eq_add_neg]) fun w hw => by
      rcases hb w with h' | h' | h'
      · linarith [h'.2]
      · linarith [h'.2, h.lt]
      · exact absurd h'.1 hw
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rw [h0 x s (by linarith [min_le_left δ₀ δ₁]), one_mul, sub_nonneg]
  · rw [h1 x s (by linarith [min_le_right δ₀ δ₁]), neg_one_mul, neg_sub, sub_nonneg]

/-- The end of a collar that is sent to one height is smoothly embedded at this height. -/
private theorem isSmoothEmbedding_end [FiniteDimensional ℝ E] {P : ClosedOrientedManifold m}
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    (hj : Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) 𝓘(ℝ, E × ℝ) ∞ j) {j₀ : P.carrier → E} {r : ℝ}
    (h : ∀ x, j (c (Manifold.halfLineMk 0, x)) = (j₀ x, r)) :
    Manifold.IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, E) ∞ j₀ := by
  have hf : ContMDiff (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) ∞ fun x : P.carrier =>
      (Manifold.halfLineMk 0, x) := contMDiff_const.prodMk contMDiff_id
  have hcf := hc.contMDiff.comp hf
  have hjf := hj.contMDiff.comp hcf
  have hj₀ : j₀ = Prod.fst ∘ j ∘ c ∘ fun x => (Manifold.halfLineMk 0, x) :=
    funext fun x => (congrArg Prod.fst (h x)).symm
  have hs : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ j₀ := by
    rw [hj₀]
    exact (contDiff_fst (𝕜 := ℝ) (E := E) (F := ℝ)).contMDiff.comp hjf
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hs (fun x y hxy => ?_)
    fun x => ?_
  · have := hj.isEmbedding.injective ((h x).trans ((congrArg (·, r) hxy).trans (h y).symm))
    exact congrArg Prod.snd (hci this)
  · have e1 : mfderiv (𝓡 m) (𝓡∂ (m + 1)) (c ∘ fun x => (Manifold.halfLineMk 0, x)) x =
        (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (Manifold.halfLineMk 0, x)).comp
          (mfderiv (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun x => (Manifold.halfLineMk 0, x)) x) :=
      mfderiv_comp x (hc.contMDiff.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    have e2 : mfderiv (𝓡 m) 𝓘(ℝ, E × ℝ) (j ∘ c ∘ fun x => (Manifold.halfLineMk 0, x)) x =
        (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E × ℝ) j (c (Manifold.halfLineMk 0, x))).comp
          (mfderiv (𝓡 m) (𝓡∂ (m + 1)) (c ∘ fun x => (Manifold.halfLineMk 0, x)) x) :=
      mfderiv_comp x (hj.contMDiff.mdifferentiableAt (by simp)) (hcf.mdifferentiableAt (by simp))
    have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) ∞ fun e : E => (e, r) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    have e3 : mfderiv (𝓡 m) 𝓘(ℝ, E × ℝ) (j ∘ c ∘ fun x => (Manifold.halfLineMk 0, x)) x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) (fun e : E => (e, r)) (j₀ x)).comp
          (mfderiv (𝓡 m) 𝓘(ℝ, E) j₀ x) := by
      rw [show (j ∘ c ∘ fun x => (Manifold.halfLineMk 0, x)) = (fun e : E => (e, r)) ∘ j₀ from
        funext h]
      exact mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    have hinj : Injective (mfderiv (𝓡 m) 𝓘(ℝ, E × ℝ)
        (j ∘ c ∘ fun x => (Manifold.halfLineMk 0, x)) x) := by
      rw [e2, e1, mfderiv_prod_right]
      exact ((hj.isImmersion.isImmersionAt _).mfderiv_injective (by simp)).comp
        (((hc _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
          (Prod.mk_right_injective _))
    exact fun v w hvw => hinj <| by
      rw [e3]
      exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) (fun e : E => (e, r)) (j₀ x)) hvw

/-- Property. The incoming end is a smoothly embedded closed manifold, and this is the part of the
image in the lower wall; likewise for the outgoing end and the upper wall. -/
theorem IsCollaredEmbedding.exists_isSmoothEmbedding_ends [FiniteDimensional ℝ E]
    (h : IsCollaredEmbedding W a b j) :
    (∃ j₀ : M.carrier → E, Manifold.IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, E) ∞ j₀ ∧
      (∀ x, j (W.inEnd x) = (j₀ x, a)) ∧ ∀ x, (x, a) ∈ range j → x ∈ range j₀) ∧
    ∃ j₁ : N.carrier → E, Manifold.IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, E) ∞ j₁ ∧
      (∀ y, j (W.outEnd y) = (j₁ y, b)) ∧ ∀ y, (y, b) ∈ range j → y ∈ range j₁ := by
  obtain ⟨j₀, ε₀, hε₀, hj₀⟩ := h.inCollar
  obtain ⟨j₁, ε₁, hε₁, hj₁⟩ := h.outCollar
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  have e₀ (t : EuclideanHalfSpace 1) (ht : t.1 0 = 0) (x : M.carrier) :
      j (W.inCollar (t, x)) = (j₀ x, a) := by rw [hj₀ t x (ht.trans_lt hε₀), ht, add_zero]
  have e₁ (t : EuclideanHalfSpace 1) (ht : t.1 0 = 0) (y : N.carrier) :
      j (W.outCollar (t, y)) = (j₁ y, b) := by rw [hj₁ t y (ht.trans_lt hε₁), ht, sub_zero]
  refine ⟨⟨j₀, isSmoothEmbedding_end W.isLocalDiffeomorph_inCollar W.injective_inCollar
    h.isSmoothEmbedding (e₀ _ h0), e₀ _ h0, ?_⟩, j₁, isSmoothEmbedding_end
    W.isLocalDiffeomorph_outCollar W.injective_outCollar h.isSmoothEmbedding (e₁ _ h0),
    e₁ _ h0, ?_⟩
  · rintro x ⟨w, hw⟩
    have hb := (h.mem_boundary_iff w).2 (.inl (congrArg Prod.snd hw))
    rw [W.boundary_eq] at hb
    rcases hb with ⟨⟨t, z⟩, ht, rfl⟩ | ⟨⟨t, z⟩, ht, rfl⟩
    · exact ⟨z, congrArg Prod.fst ((e₀ t ht z).symm.trans hw)⟩
    · exact absurd (congrArg Prod.snd ((e₁ t ht z).symm.trans hw)) h.lt.ne'
  · rintro y ⟨w, hw⟩
    have hb := (h.mem_boundary_iff w).2 (.inr (congrArg Prod.snd hw))
    rw [W.boundary_eq] at hb
    rcases hb with ⟨⟨t, z⟩, ht, rfl⟩ | ⟨⟨t, z⟩, ht, rfl⟩
    · exact absurd (congrArg Prod.snd ((e₀ t ht z).symm.trans hw)) h.lt.ne
    · exact ⟨z, congrArg Prod.fst ((e₁ t ht z).symm.trans hw)⟩

/-- Value. Between empty ends a collared embedding is an embedding of a closed manifold strictly
between the two heights. -/
theorem isCollaredEmbedding_iff_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier] :
    IsCollaredEmbedding W a b j ↔ a < b ∧
      Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) 𝓘(ℝ, E × ℝ) ∞ j ∧ ∀ w, (j w).2 ∈ Ioo a b := by
  refine ⟨fun h => ⟨h.lt, h.isSmoothEmbedding, fun w => h.mem_Ioo w ?_⟩, fun h =>
    ⟨h.1, h.2.1, fun w _ => h.2.2 w, ⟨isEmptyElim, 1, one_pos, fun _ x => isEmptyElim x⟩,
      ⟨isEmptyElim, 1, one_pos, fun _ x => isEmptyElim x⟩⟩⟩
  refine (((𝓡∂ (m + 1)).interior_union_boundary_eq_univ (M := W.carrier)).ge
    (mem_univ w)).resolve_right fun hb => ?_
  rw [W.boundary_eq] at hb
  rcases hb with ⟨p, -⟩ | ⟨p, -⟩ <;> exact isEmptyElim p.2

/-- Non-example. A collared embedding of a bordism with an incoming end is no longer one after a
shear of the slab that moves the points at each height by a multiple of this height: the heights
in the collars are the same, but the image is no longer a product near the wall. -/
theorem IsCollaredEmbedding.not_shear [Nonempty M.carrier] (h : IsCollaredEmbedding W a b j) {v : E}
    (hv : v ≠ 0) : ¬ IsCollaredEmbedding W a b fun w => ((j w).1 + (j w).2 • v, (j w).2) := by
  intro h'
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  obtain ⟨j₀, ε, hε, hj⟩ := h.inCollar
  obtain ⟨j₀', ε', hε', hj'⟩ := h'.inCollar
  have key (t : ℝ) (h0 : 0 ≤ t) (h1 : t < ε) (h2 : t < ε') : j₀ x + (a + t) • v = j₀' x := by
    have ht : (Manifold.halfLineMk t).1 0 = t := by simp [Manifold.halfLineMk, h0]
    have := congrArg Prod.fst (hj' (Manifold.halfLineMk t) x (ht.trans_lt h2))
    rwa [hj _ x (ht.trans_lt h1), ht] at this
  have hδ : 0 < min ε ε' / 2 := half_pos (lt_min hε hε')
  have hδ' : min ε ε' / 2 < min ε ε' := half_lt_self (lt_min hε hε')
  have := (key 0 le_rfl hε hε').trans (key _ hδ.le (hδ'.trans_le (min_le_left _ _))
    (hδ'.trans_le (min_le_right _ _))).symm
  rw [add_right_inj, add_zero, add_smul, left_eq_add, smul_eq_zero] at this
  exact this.elim hδ.ne' hv

end Published3
