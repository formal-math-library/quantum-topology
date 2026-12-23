/-
Tests for the sides of a separating surface.
-/
import Canon.Manifold3.CutAlong
import Canon.Published3.Manifold3.SeparatingSurface
import Canon.Published3.Topology.CliffordTorus
import Canon.Topology.ThreeManifold.NonSeparatingSurface
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Tests for the sides of a separating surface

* For connected `M` and `S` the sides without `S` are connected, so they are the two components of
  `M ∖ S` and are determined up to their order; and `S` separates `M` exactly when it is two-sided
  and `M ∖ S` is not connected.
* Cutting along a separating surface leaves two disjoint parts; a surface that is non-separating in
  the library's sense separates nothing.
* The Clifford torus separates the 3-sphere into two solid tori, and the middle torus of the
  thickened torus separates it into its two halves; a torus factor of the 3-torus does not separate.
-/

namespace Published3.SeparatingSurfaceSanity

open Set Topology Metric

variable {M : Type*} [TopologicalSpace M] {S A B : Set M}

/-- The sides may be exchanged. -/
theorem symm (h : SeparatesInto S A B) : SeparatesInto S B A := by
  obtain ⟨hA, hB, hu, hi, c, hc, h0, h1, h2⟩ := h
  exact ⟨hB, hA, union_comm A B ▸ hu, inter_comm A B ▸ hi, fun p => c (p.1, -p.2),
    hc.comp ((Homeomorph.refl S).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding,
    fun x => by simp [h0], fun p hp => h2 _ (neg_nonneg.2 hp), fun p hp => h1 _ (neg_nonpos.2 hp)⟩

/-- A side without the surface is the complement of the other side. -/
theorem diff_eq_compl (h : SeparatesInto S A B) : A \ S = Bᶜ := by
  obtain ⟨-, -, hu, rfl, -⟩ := h
  rw [sdiff_self_inter, ← union_sdiff_right, hu, compl_eq_univ_sdiff]

omit [TopologicalSpace M] in
/-- A product neighbourhood meets the surface only at the height `0`. -/
theorem snd_eq_zero {c : S × ℝ → M} (hc : Function.Injective c) (h0 : ∀ x : S, c (x, 0) = x)
    {p : S × ℝ} (hp : c p ∈ S) : p.2 = 0 :=
  congrArg Prod.snd (hc ((h0 ⟨c p, hp⟩).symm : c p = c (⟨c p, hp⟩, 0)))

/-- In a connected space, an open set and the rest of the complement of `S` can be separated only
if the open set meets the product neighbourhood. -/
theorem eq_empty_of_disjoint [ConnectedSpace M] (hS : S.Nonempty) {c : S × ℝ → M}
    (hc : IsOpenEmbedding c) (h0 : ∀ x : S, c (x, 0) = x) {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hu : U ∪ V = Sᶜ) (hcV : Disjoint (range c) V) :
    V = ∅ := by
  have hS' : S ⊆ range c := fun x hx => ⟨(⟨x, hx⟩, 0), h0 _⟩
  have hVc : Vᶜ = range c ∪ U := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · by_cases hxS : x ∈ S
      · exact Or.inl (hS' hxS)
      · exact Or.inr ((hu.symm.subset hxS).resolve_right hx)
    · exact union_subset hcV.subset_compl_right hUV.subset_compl_right
  refine (isClopen_iff.1 ⟨isOpen_compl_iff.1 (hVc ▸ hc.isOpen_range.union hU), hV⟩).resolve_right
    fun h => ?_
  obtain ⟨x, hx⟩ := hS
  exact disjoint_left.1 hcV (hS' hx) (h ▸ mem_univ x)

/-- The part of the product neighbourhood on one side of a connected surface is connected. -/
theorem isPreconnected_image (hS : IsConnected S) {c : S × ℝ → M} (hc : Continuous c) {I : Set ℝ}
    (hI : IsPreconnected I) : IsPreconnected (c '' {p | p.2 ∈ I}) := by
  have := isConnected_iff_connectedSpace.1 hS
  have h : {p : S × ℝ | p.2 ∈ I} = univ ×ˢ I := by
    ext
    simp
  rw [h]
  exact (isPreconnected_univ.prod hI).image c hc.continuousOn

/-- For connected `M` and `S` a side without the surface is connected. -/
theorem isConnected_diff [ConnectedSpace M] (hS : IsConnected S) (h : SeparatesInto S A B) :
    IsConnected (A \ S) := by
  have hAS := diff_eq_compl h
  have hBS := diff_eq_compl (symm h)
  obtain ⟨hA, hB, hu, hi, c, hc, h0, h1, h2⟩ := h
  have hN : ∀ p : S × ℝ, p.2 < 0 → c p ∈ A \ S := fun p hp =>
    ⟨h1 p hp.le, fun hpS => hp.ne (snd_eq_zero hc.injective h0 hpS)⟩
  obtain ⟨x, hx⟩ := hS.nonempty
  refine ⟨⟨_, hN (⟨x, hx⟩, -1) (by norm_num)⟩, isPreconnected_iff_subset_of_disjoint.2
    fun U V hU hV hUV hd => ?_⟩
  -- the open set without the lower half of the product neighbourhood is empty
  have key : ∀ U V : Set M, IsOpen U → IsOpen V → A \ S ⊆ U ∪ V → A \ S ∩ (U ∩ V) = ∅ →
      c '' {p | p.2 ∈ Iio (0 : ℝ)} ⊆ U → A \ S ⊆ U := by
    intro U V hU hV hUV hd hc'
    have hV' : IsOpen (A \ S ∩ V) := (hAS ▸ hB.isOpen_compl).inter hV
    have hU' : IsOpen (A \ S ∩ U ∪ B \ S) :=
      ((hAS ▸ hB.isOpen_compl).inter hU).union (hBS ▸ hA.isOpen_compl)
    have he := eq_empty_of_disjoint hS.nonempty hc h0 hU' hV' (disjoint_left.2 ?_) ?_
      (disjoint_left.2 ?_)
    · intro y hy
      refine (hUV hy).resolve_right fun hyV => ?_
      exact (he.subset ⟨hy, hyV⟩ : y ∈ (∅ : Set M))
    · rintro y (⟨hy, hyU⟩ | hy) ⟨hy', hyV⟩
      · exact (hd.subset ⟨hy, hyU, hyV⟩ : y ∈ (∅ : Set M))
      · exact hy.2 (hi.subset ⟨hy'.1, hy.1⟩)
    · ext y
      constructor
      · rintro ((hy | hy) | hy)
        exacts [hy.1.2, hy.2, hy.1.2]
      · intro hy
        rcases hu.symm.subset (mem_univ y) with hyA | hyB
        · rcases hUV ⟨hyA, hy⟩ with h | h
          · exact Or.inl (Or.inl ⟨⟨hyA, hy⟩, h⟩)
          · exact Or.inr ⟨⟨hyA, hy⟩, h⟩
        · exact Or.inl (Or.inr ⟨hyB, hy⟩)
    · rintro _ ⟨p, rfl⟩ ⟨hp, hpV⟩
      rcases lt_or_ge p.2 0 with hlt | hge
      · exact (hd.subset ⟨hp, hc' ⟨p, hlt, rfl⟩, hpV⟩ : c p ∈ (∅ : Set M))
      · exact hp.2 (hi.subset ⟨hp.1, h2 p hge⟩)
  rcases isPreconnected_iff_subset_of_disjoint.1
    (isPreconnected_image hS hc.continuous isPreconnected_Iio) U V hU hV
    (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := hy
      exact hUV (hN p hp))
    (by
      refine eq_empty_of_subset_empty ?_
      rintro _ ⟨⟨p, hp, rfl⟩, hy⟩
      exact hd.subset ⟨hN p hp, hy⟩) with h | h
  · exact Or.inl (key U V hU hV hUV hd h)
  · exact Or.inr (key V U hV hU (union_comm U V ▸ hUV) (inter_comm U V ▸ hd) h)

/-- A separating surface disconnects its complement. -/
theorem not_isPreconnected_compl (hS : S.Nonempty) (h : SeparatesInto S A B) :
    ¬ IsPreconnected Sᶜ := by
  have hAS := diff_eq_compl h
  have hBS := diff_eq_compl (symm h)
  obtain ⟨hA, hB, hu, hi, c, hc, h0, h1, h2⟩ := h
  obtain ⟨x, hx⟩ := hS
  intro hp
  have hne : ∀ t : ℝ, t ≠ 0 → c (⟨x, hx⟩, t) ∉ S := fun t ht hmem =>
    ht (snd_eq_zero hc.injective h0 hmem)
  obtain ⟨y, hy, hyB, hyA⟩ := hp Bᶜ Aᶜ hB.isOpen_compl hA.isOpen_compl
    (fun y hy => by
      by_contra hcon
      rw [mem_union, mem_compl_iff, mem_compl_iff, not_or, not_not, not_not] at hcon
      exact hy (hi.subset ⟨hcon.2, hcon.1⟩))
    ⟨_, hne (-1) (by norm_num), hAS.subset ⟨h1 _ (by norm_num), hne (-1) (by norm_num)⟩⟩
    ⟨_, hne 1 (by norm_num), hBS.subset ⟨h2 _ (by norm_num), hne 1 (by norm_num)⟩⟩
  exact (hu.symm.subset (mem_univ y)).elim hyA hyB

/-- **The notion of the sources.**  A connected surface in a connected space separates it into two
sides exactly when it is closed and two-sided and its complement is not connected. -/
theorem exists_separatesInto_iff [ConnectedSpace M] (hS : IsConnected S) :
    (∃ A B, SeparatesInto S A B) ↔ IsClosed S ∧ ¬ IsPreconnected Sᶜ ∧
      ∃ c : S × ℝ → M, IsOpenEmbedding c ∧ ∀ x : S, c (x, 0) = x := by
  constructor
  · rintro ⟨A, B, h⟩
    refine ⟨h.2.2.2.1 ▸ h.1.inter h.2.1, not_isPreconnected_compl hS.nonempty h, ?_⟩
    obtain ⟨-, -, -, -, c, hc, h0, -⟩ := h
    exact ⟨c, hc, h0⟩
  rintro ⟨hcl, hn, c, hc, h0⟩
  rw [isPreconnected_iff_subset_of_disjoint] at hn
  push Not at hn
  obtain ⟨U, V, hU, hV, hUV, hd, hnU, hnV⟩ := hn
  have hne : ∀ p : S × ℝ, p.2 ≠ 0 → c p ∈ Sᶜ := fun p hp hmem =>
    hp (snd_eq_zero hc.injective h0 hmem)
  have hside : ∀ I : Set ℝ, IsPreconnected I → (0 : ℝ) ∉ I →
      c '' {p | p.2 ∈ I} ⊆ U ∨ c '' {p | p.2 ∈ I} ⊆ V := fun I hI hI0 =>
    isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_image hS hc.continuous hI) U V hU hV
      (by
        rintro _ ⟨p, hp, rfl⟩
        exact hUV (hne p fun h => hI0 (h ▸ hp)))
      (by
        refine eq_empty_of_subset_empty ?_
        rintro _ ⟨⟨p, hp, rfl⟩, hy⟩
        exact hd.subset ⟨hne p fun h => hI0 (h ▸ hp), hy⟩)
  -- the two halves of the product neighbourhood lie in different parts
  have hboth : ∀ U V : Set M, IsOpen U → IsOpen V → Sᶜ ⊆ U ∪ V → Sᶜ ∩ (U ∩ V) = ∅ → ¬ Sᶜ ⊆ U →
      c '' {p | p.2 ∈ Iio (0 : ℝ)} ⊆ U → ¬ c '' {p | p.2 ∈ Ioi (0 : ℝ)} ⊆ U := by
    intro U V hU hV hUV hd hnU h1 h2
    have he := eq_empty_of_disjoint hS.nonempty hc h0 (hcl.isOpen_compl.inter hU)
      (hcl.isOpen_compl.inter hV)
      (disjoint_left.2 fun y hy hy' => (hd.subset ⟨hy.1, hy.2, hy'.2⟩ : y ∈ (∅ : Set M)))
      (by rw [← inter_union_distrib_left, inter_eq_left.2 hUV])
      (disjoint_left.2 ?_)
    · exact hnU fun y hy => (hUV hy).resolve_right fun hyV =>
        (he.subset ⟨hy, hyV⟩ : y ∈ (∅ : Set M))
    · rintro _ ⟨p, rfl⟩ ⟨hp, hpV⟩
      rcases lt_trichotomy p.2 0 with h | h | h
      · exact (hd.subset ⟨hp, h1 ⟨p, h, rfl⟩, hpV⟩ : c p ∈ (∅ : Set M))
      · exact hp (by
          have : c p = p.1 := by rw [← h0 p.1, ← h]
          exact this ▸ p.1.2)
      · exact (hd.subset ⟨hp, h2 ⟨p, h, rfl⟩, hpV⟩ : c p ∈ (∅ : Set M))
  have hmain : ∀ U V : Set M, IsOpen U → IsOpen V → Sᶜ ⊆ U ∪ V → Sᶜ ∩ (U ∩ V) = ∅ →
      c '' {p | p.2 ∈ Iio (0 : ℝ)} ⊆ U → c '' {p | p.2 ∈ Ioi (0 : ℝ)} ⊆ V →
      SeparatesInto S (Sᶜ ∩ V)ᶜ (Sᶜ ∩ U)ᶜ := by
    intro U V hU hV hUV hd h1 h2
    refine ⟨(hcl.isOpen_compl.inter hV).isClosed_compl, (hcl.isOpen_compl.inter hU).isClosed_compl,
      ?_, ?_, c, hc, h0, fun p hp hp' => ?_, fun p hp hp' => ?_⟩
    · rw [← compl_inter, ← inter_inter_distrib_left, inter_comm V, hd, compl_empty]
    · rw [← compl_union, ← inter_union_distrib_left, union_comm V, inter_eq_left.2 hUV, compl_compl]
    · rcases hp.lt_or_eq with h | h
      · exact (hd.subset ⟨hp'.1, h1 ⟨p, h, rfl⟩, hp'.2⟩ : c p ∈ (∅ : Set M))
      · exact hp'.1 (by
          have : c p = p.1 := by rw [← h0 p.1, ← h]
          exact this ▸ p.1.2)
    · rcases hp.lt_or_eq with h | h
      · exact (hd.subset ⟨hp'.1, hp'.2, h2 ⟨p, h, rfl⟩⟩ : c p ∈ (∅ : Set M))
      · exact hp'.1 (by
          have : c p = p.1 := by rw [← h0 p.1, h]
          exact this ▸ p.1.2)
  have hUV' : Sᶜ ⊆ V ∪ U := union_comm U V ▸ hUV
  have hd' : Sᶜ ∩ (V ∩ U) = ∅ := inter_comm U V ▸ hd
  rcases hside (Iio 0) isPreconnected_Iio (by simp) with h1 | h1
  · exact ⟨_, _, hmain U V hU hV hUV hd h1 ((hside (Ioi 0) isPreconnected_Ioi
      (by simp)).resolve_left (hboth U V hU hV hUV hd hnU h1))⟩
  · exact ⟨_, _, hmain V U hV hU hUV' hd' h1 ((hside (Ioi 0) isPreconnected_Ioi
      (by simp)).resolve_right (hboth V U hV hU hUV' hd' hnV h1))⟩

/-- For connected `M` and `S` the sides are determined up to their order. -/
theorem eq_or_eq_swap [ConnectedSpace M] (hS : IsConnected S) {A' B' : Set M}
    (h : SeparatesInto S A B) (h' : SeparatesInto S A' B') :
    A = A' ∧ B = B' ∨ A = B' ∧ B = A' := by
  -- a side without the surface lies on one side of the other separation
  have hside : ∀ {A B A' B' : Set M}, SeparatesInto S A B → SeparatesInto S A' B' →
      A \ S ⊆ A' \ S ∨ A \ S ⊆ B' \ S := fun h h' =>
    isPreconnected_iff_subset_of_disjoint.1 (isConnected_diff hS h).isPreconnected _ _
      (diff_eq_compl h' ▸ h'.2.1.isOpen_compl) (diff_eq_compl (symm h') ▸ h'.1.isOpen_compl)
      (fun y hy => (h'.2.2.1.symm.subset (mem_univ y)).imp (fun hy' => ⟨hy', hy.2⟩)
        fun hy' => ⟨hy', hy.2⟩)
      (eq_empty_of_subset_empty fun y hy => hy.1.2 (h'.2.2.2.1.subset ⟨hy.2.1.1, hy.2.2.1⟩))
  have key : ∀ {A B A' B' : Set M}, SeparatesInto S A B → SeparatesInto S A' B' →
      A \ S ⊆ A' \ S → A = A' ∧ B = B' := by
    intro A B A' B' h h' hs
    have hi := h.2.2.2.1
    have hi' := h'.2.2.2.1
    have hBB : B' ⊆ B := compl_subset_compl.1 (diff_eq_compl h ▸ diff_eq_compl h' ▸ hs)
    have hAA : A' ⊆ A := by
      rcases hside (symm h) h' with hb | hb
      · obtain ⟨y, hy⟩ := (isConnected_diff hS (symm h')).nonempty
        exact absurd (hi'.subset ⟨(hb ⟨hBB hy.1, hy.2⟩).1, hy.1⟩) hy.2
      · exact compl_subset_compl.1 (diff_eq_compl (symm h) ▸ diff_eq_compl (symm h') ▸ hb)
    refine ⟨Subset.antisymm (fun y hy => ?_) hAA, Subset.antisymm (fun y hy => ?_) hBB⟩
    · exact (h'.2.2.1.symm.subset (mem_univ y)).elim id fun hy' =>
        (hi'.symm.subset (hi.subset ⟨hy, hBB hy'⟩)).1
    · exact (h'.2.2.1.symm.subset (mem_univ y)).elim (fun hy' =>
        (hi'.symm.subset (hi.subset ⟨hAA hy', hy⟩)).2) id
  exact (hside h h').imp (key h h') (key h (symm h'))

/-- Cutting a Hausdorff space along a compact separating surface leaves two disjoint parts. -/
theorem exists_isCutAlong [T2Space M] (hS : IsCompact S) (hne : S.Nonempty)
    (h : SeparatesInto S A B) : ∃ X, Manifold3.IsCutAlong S X ∧ Disjoint (X ∩ A) (X ∩ B) ∧
      (X ∩ A).Nonempty ∧ (X ∩ B).Nonempty := by
  obtain ⟨-, -, hu, hi, c, hc, h0, h1, h2⟩ := h
  have := isCompact_iff_compactSpace.1 hS
  have hI : {p : S × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 := by
    ext
    simp
  have hmem : ∀ (x : S) (t : ℝ), t ∉ Ioo (-1 : ℝ) 1 →
      c (x, t) ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
    rintro x t ht ⟨p, hp, h⟩
    obtain rfl := hc.injective h
    exact ht hp
  obtain ⟨x, hx⟩ := hne
  refine ⟨_, ⟨c, hc, h0, ?_, rfl⟩, disjoint_left.2 ?_, ⟨c (⟨x, hx⟩, -1), hmem _ _ (by simp),
    h1 _ (by norm_num)⟩, ⟨c (⟨x, hx⟩, 1), hmem _ _ (by simp), h2 _ (by norm_num)⟩⟩
  · rw [hI]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  · rintro y ⟨hy, hyA⟩ ⟨-, hyB⟩
    have hyS : y ∈ S := hi.subset ⟨hyA, hyB⟩
    exact hy ⟨(⟨y, hyS⟩, 0), by simp, h0 _⟩

open scoped Manifold in
/-- A surface that is non-separating in the library's sense separates nothing. -/
theorem not_isNonSeparatingSurface {F N : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) 1 F] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [T2Space N] [SecondCountableTopology N]
    [IsManifold (𝓡∂ 3) 1 N] {f : C(F, N)} {A B : Set N} (h : SeparatesInto (range f) A B) :
    ¬ f.IsNonSeparatingSurface := fun hf => by
  have := hf.1.nonempty
  exact not_isPreconnected_compl (range_nonempty f) h hf.2.isPreconnected

/-- The squares of the coordinates of a point of the unit sphere have the sum `1`. -/
theorem sum_sq (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y.1 0 ^ 2 + y.1 1 ^ 2 + (y.1 2 ^ 2 + y.1 3 ^ 2) = 1 := by
  have h := mem_sphere_zero_iff_norm.1 y.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simpa [add_assoc] using h

/-- The square of the factor in the product neighbourhood of the Clifford torus. -/
theorem sq_cliffordScale (t : ℝ) :
    (√2 / √(Real.exp t ^ 2 + 1)) ^ 2 = 2 / (Real.exp t ^ 2 + 1) := by
  rw [div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]

/-- The product neighbourhood of the Clifford torus: the point `(x₀, x₁, x₂, x₃)` is moved to
`(b c x₀, b c x₁, b x₂, b x₃)`, where `c = exp t` and `b = √2 / √(c ^ 2 + 1)`. -/
noncomputable def cliffordCollar (p : cliffordTorus × ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨(√2 / √(Real.exp p.2 ^ 2 + 1)) • !₂[Real.exp p.2 * p.1.1.1 0, Real.exp p.2 * p.1.1.1 1,
    p.1.1.1 2, p.1.1.1 3], by
    obtain ⟨h1, h2⟩ := p.1.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    have h4 : 2 / (Real.exp p.2 ^ 2 + 1) * (Real.exp p.2 ^ 2 + 1) = 2 :=
      div_mul_cancel₀ _ (by positivity)
    simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs,
      sq_cliffordScale]
    simp only [Matrix.cons_val, mul_pow]
    linear_combination 2 / (Real.exp p.2 ^ 2 + 1) * (Real.exp p.2 ^ 2 * h1 + h2) + h4 / 2⟩

/-- The first two coordinates at the height `t`. -/
theorem cliffordCollar_lower (p : cliffordTorus × ℝ) : (cliffordCollar p).1 0 ^ 2 +
    (cliffordCollar p).1 1 ^ 2 = Real.exp p.2 ^ 2 / (Real.exp p.2 ^ 2 + 1) := by
  simp only [cliffordCollar, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val, mul_pow,
    sq_cliffordScale]
  rw [← mul_add, ← mul_add, p.1.2.1]
  ring

/-- The last two coordinates at the height `t`. -/
theorem cliffordCollar_upper (p : cliffordTorus × ℝ) : (cliffordCollar p).1 2 ^ 2 +
    (cliffordCollar p).1 3 ^ 2 = 1 / (Real.exp p.2 ^ 2 + 1) := by
  simp only [cliffordCollar, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val, mul_pow,
    sq_cliffordScale]
  rw [← mul_add, p.1.2.2]
  ring

/-- The product neighbourhood of the Clifford torus is open: it is the sphere without the two core
circles. -/
theorem isOpenEmbedding_cliffordCollar : IsOpenEmbedding cliffordCollar := by
  let r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun y => y.1 0 ^ 2 + y.1 1 ^ 2
  let s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun y => y.1 2 ^ 2 + y.1 3 ^ 2
  have hr : Continuous r := by fun_prop
  have hs : Continuous s := by fun_prop
  have hrc : ∀ p, r (cliffordCollar p) = Real.exp p.2 ^ 2 / (Real.exp p.2 ^ 2 + 1) :=
    cliffordCollar_lower
  have hsc : ∀ p, s (cliffordCollar p) = 1 / (Real.exp p.2 ^ 2 + 1) := cliffordCollar_upper
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {y | 0 < r y ∧ 0 < s y}
  have hU : IsOpen U := (isOpen_lt continuous_const hr).inter (isOpen_lt continuous_const hs)
  have hmem : ∀ p, cliffordCollar p ∈ U := fun p => by
    constructor
    · rw [hrc]
      positivity
    · rw [hsc]
      positivity
  have hc : Continuous cliffordCollar := by
    have h3 : Continuous fun p : cliffordTorus × ℝ => √2 / √(Real.exp p.2 ^ 2 + 1) :=
      continuous_const.div (by fun_prop) fun p => by positivity
    exact (h3.smul (by fun_prop)).subtype_mk _
  -- the point of the torus below `y`
  have hdiv : ∀ a b : ℝ, 0 < b → (a / √(2 * b)) ^ 2 = a ^ 2 / (2 * b) := fun a b hb => by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hg : ∀ y : U, y.1.1 0 ^ 2 / (2 * r y) + y.1.1 1 ^ 2 / (2 * r y) = 1 / 2 ∧
      y.1.1 2 ^ 2 / (2 * s y) + y.1.1 3 ^ 2 / (2 * s y) = 1 / 2 := fun y => by
    have h1 : y.1.1 0 ^ 2 + y.1.1 1 ^ 2 = r y := rfl
    have h2 : y.1.1 2 ^ 2 + y.1.1 3 ^ 2 = s y := rfl
    have h3 := y.2.1.ne'
    have h4 := y.2.2.ne'
    constructor
    · rw [← add_div, h1]
      field_simp
    · rw [← add_div, h2]
      field_simp
  let g : U → cliffordTorus := fun y => ⟨⟨!₂[y.1.1 0 / √(2 * r y), y.1.1 1 / √(2 * r y),
      y.1.1 2 / √(2 * s y), y.1.1 3 / √(2 * s y)], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
        simp only [Matrix.cons_val, Real.norm_eq_abs, sq_abs, hdiv _ _ y.2.1, hdiv _ _ y.2.2]
        linear_combination (hg y).1 + (hg y).2⟩, by
        simpa only [cliffordTorus, mem_ofPred_eq, Matrix.cons_val, hdiv _ _ y.2.1, hdiv _ _ y.2.2]
          using hg y⟩
  have hpos : ∀ a : ℝ, 0 < a → 0 < √(2 * a) := fun a ha => Real.sqrt_pos.2 (by positivity)
  have hgc : Continuous g := by
    refine (Continuous.subtype_mk ?_ _).subtype_mk _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Continuous.div (by fun_prop) (by fun_prop) fun y => (hpos _ y.2.1).ne'
    · exact Continuous.div (by fun_prop) (by fun_prop) fun y => (hpos _ y.2.1).ne'
    · exact Continuous.div (by fun_prop) (by fun_prop) fun y => (hpos _ y.2.2).ne'
    · exact Continuous.div (by fun_prop) (by fun_prop) fun y => (hpos _ y.2.2).ne'
  let e : cliffordTorus × ℝ ≃ₜ U :=
    { toFun := fun p => ⟨cliffordCollar p, hmem p⟩
      invFun := fun y => (g y, (Real.log (r y) - Real.log (s y)) / 2)
      left_inv := fun p => by
        have h1 : (Real.log (r (cliffordCollar p)) - Real.log (s (cliffordCollar p))) / 2 =
            p.2 := by
          rw [hrc, hsc, Real.log_div (by positivity) (by positivity),
            Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_one]
          push_cast
          ring
        have h2 : √(2 * r (cliffordCollar p)) =
            √2 / √(Real.exp p.2 ^ 2 + 1) * Real.exp p.2 := by
          rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← sq, mul_pow,
            sq_cliffordScale, hrc]
          ring
        have h3 : √(2 * s (cliffordCollar p)) = √2 / √(Real.exp p.2 ^ 2 + 1) := by
          rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← sq, sq_cliffordScale,
            hsc]
          ring
        have h4 : √2 / √(Real.exp p.2 ^ 2 + 1) ≠ 0 := by positivity
        have h5 := Real.exp_ne_zero p.2
        refine Prod.ext (Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))) h1
        set k := √2 / √(Real.exp p.2 ^ 2 + 1)
        have h6 : ∀ a : ℝ, k * (Real.exp p.2 * a) / √(2 * r (cliffordCollar p)) = a := fun a => by
          rw [h2]
          field_simp
        have h7 : ∀ a : ℝ, k * a / √(2 * s (cliffordCollar p)) = a := fun a => by
          rw [h3, mul_div_cancel_left₀ _ h4]
        fin_cases i
        exacts [h6 _, h6 _, h7 _, h7 _]
      right_inv := fun y => by
        have h1 : Real.exp ((Real.log (r y) - Real.log (s y)) / 2) = √(r y) / √(s y) := by
          rw [sub_div, Real.exp_sub, ← Real.log_sqrt y.2.1.le, ← Real.log_sqrt y.2.2.le,
            Real.exp_log (Real.sqrt_pos.2 y.2.1), Real.exp_log (Real.sqrt_pos.2 y.2.2)]
        have hr0 := y.2.1
        have hs0 := y.2.2
        have h2 : √2 / √((√(r y) / √(s y)) ^ 2 + 1) = √(2 * s y) := by
          have h3 : r y + s y = 1 := sum_sq y.1
          rw [div_pow, Real.sq_sqrt hr0.le, Real.sq_sqrt hs0.le, div_add_one hs0.ne', h3,
            ← Real.sqrt_div zero_le_two, div_div_eq_mul_div, div_one]
        have h3 := (Real.sqrt_pos.2 hr0).ne'
        have h4 := (Real.sqrt_pos.2 hs0).ne'
        have h5 : ∀ a : ℝ, √(2 * s y) * (√(r y) / √(s y) * (a / √(2 * r y))) = a := fun a => by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
          field_simp
        have h6 : ∀ a : ℝ, √(2 * s y) * (a / √(2 * s y)) = a := fun a =>
          mul_div_cancel₀ _ (Real.sqrt_pos.2 (by positivity)).ne'
        refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
        simp only [cliffordCollar, h1, h2]
        fin_cases i
        exacts [h5 _, h5 _, h6 _, h6 _]
      continuous_toFun := hc.subtype_mk _
      continuous_invFun := hgc.prodMk (by
        have h1 : Continuous fun y : U => Real.log (r y) :=
          Continuous.log (by fun_prop) fun y => y.2.1.ne'
        have h2 : Continuous fun y : U => Real.log (s y) :=
          Continuous.log (by fun_prop) fun y => y.2.2.ne'
        exact (h1.sub h2).div_const 2) }
  exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- **Example.**  The Clifford torus separates the 3-sphere into two solid tori. -/
theorem separatesInto_cliffordTorus :
    SeparatesInto cliffordTorus cliffordLower cliffordUpper := by
  refine ⟨isClosed_le (by fun_prop) continuous_const, isClosed_le (by fun_prop) continuous_const,
    eq_univ_of_forall fun y => ?_, Set.ext fun y => ?_, cliffordCollar,
    isOpenEmbedding_cliffordCollar, fun x => Subtype.ext (PiLp.ext fun i => ?_), fun p hp => ?_,
    fun p hp => ?_⟩
  · rcases le_total (y.1 0 ^ 2 + y.1 1 ^ 2) (1 / 2) with h | h
    · exact Or.inl h
    · exact Or.inr (show y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2 by linarith [sum_sq y])
  · refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨h.1.le, h.2.le⟩⟩
    have h1' : y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 / 2 := h1
    have h2' : y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2 := h2
    exact ⟨by linarith [sum_sq y], by linarith [sum_sq y]⟩
  · have h : √2 / √(1 + 1) = 1 := by norm_num
    fin_cases i <;> simp [cliffordCollar, h]
  · have h : Real.exp p.2 ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.2 hp)
    refine (cliffordCollar_lower p).trans_le ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  · have h : 1 ≤ Real.exp p.2 ^ 2 := one_le_pow₀ (Real.one_le_exp hp)
    refine (cliffordCollar_upper p).trans_le ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith

/-- The middle torus of the thickened torus is connected. -/
theorem isConnected_middle : IsConnected {x : (Circle × Circle) × ℝ | x.2 = 0} := by
  have h : {x : (Circle × Circle) × ℝ | x.2 = 0} = univ ×ˢ {0} := by
    ext
    simp
  rw [h]
  exact isConnected_univ.prod isConnected_singleton

/-- The middle torus of the thickened torus separates it into its two halves. -/
theorem separatesInto_middle : SeparatesInto {x : (Circle × Circle) × ℝ | x.2 = 0} {x | x.2 ≤ 0}
    {x | 0 ≤ x.2} := by
  let e : {x : (Circle × Circle) × ℝ | x.2 = 0} × ℝ ≃ₜ (Circle × Circle) × ℝ :=
    { toFun := fun p => (p.1.1.1, p.2)
      invFun := fun x => (⟨(x.1, 0), rfl⟩, x.2)
      left_inv := fun p => Prod.ext (Subtype.ext (Prod.ext rfl p.1.2.symm)) rfl
      right_inv := fun x => rfl }
  refine ⟨isClosed_le continuous_snd continuous_const, isClosed_le continuous_const continuous_snd,
    ?_, ?_, e, e.isOpenEmbedding, fun x => Prod.ext rfl x.2.symm, fun p hp => hp, fun p hp => hp⟩
  · exact eq_univ_of_forall fun x => le_total x.2 0
  · exact Set.ext fun x => ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

/-- **Values.**  The two halves are the only sides of the middle torus of the thickened torus. -/
theorem separatesInto_middle_iff (A B : Set ((Circle × Circle) × ℝ)) :
    SeparatesInto {x | x.2 = 0} A B ↔
      A = {x | x.2 ≤ 0} ∧ B = {x | 0 ≤ x.2} ∨ A = {x | 0 ≤ x.2} ∧ B = {x | x.2 ≤ 0} := by
  refine ⟨fun h => eq_or_eq_swap isConnected_middle h separatesInto_middle, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [separatesInto_middle, symm separatesInto_middle]

/-- **Non-example.**  A torus factor of the 3-torus does not separate it. -/
theorem not_separatesInto_threeTorus (A B : Set (Circle × Circle × Circle)) :
    ¬ SeparatesInto {x | x.1 = 1} A B := by
  intro h
  have h0 : ((1, 1, 1) : Circle × Circle × Circle) ∈ {x : Circle × Circle × Circle | x.1 = 1} := rfl
  refine not_isPreconnected_compl ⟨_, h0⟩ h ?_
  have h1 : {z : Circle | z ≠ 1} = Circle.exp '' Ioo 0 (2 * Real.pi) := by
    ext z
    constructor
    · intro hz
      have hz' : z ∈ Circle.exp '' Ioc 0 (0 + 2 * Real.pi) := by
        rw [Circle.periodic_exp.image_Ioc Real.two_pi_pos, Circle.exp_surjective.range_eq]
        exact mem_univ z
      obtain ⟨t, ht, rfl⟩ := hz'
      rw [zero_add] at ht
      exact ⟨t, ⟨ht.1, ht.2.lt_of_ne fun h => hz (by rw [h, Circle.exp_two_pi])⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩ h
      obtain ⟨n, rfl⟩ := Circle.exp_eq_one.1 h
      have h1 : (0 : ℝ) < n := pos_of_mul_pos_left ht.1 Real.two_pi_pos.le
      have h2 : (n : ℝ) < 1 := (mul_lt_iff_lt_one_left Real.two_pi_pos).1 ht.2
      norm_cast at h1 h2
      omega
  have h2 : ({x : Circle × Circle × Circle | x.1 = 1})ᶜ = {z : Circle | z ≠ 1} ×ˢ univ := by
    ext
    simp
  rw [h2, h1]
  exact (isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn).prod isPreconnected_univ

end Published3.SeparatingSurfaceSanity
