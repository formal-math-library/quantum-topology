import Canon.Lemmas.Links3.Kuperberg.CliffordCircles
import Canon.Lemmas.Links3.Kuperberg.CodeCrossings
import Canon.Lemmas.Manifold3.HeegaardProjective
import Canon.Lemmas.Manifold3.HeegaardSphereCircle
import Canon.Lemmas.Manifold3.CrossingSign
import Canon.Published3.Kuperberg.CrossingCode.Sanity
import Canon.Published3.Kuperberg.ManifoldCode

/-!
# Tests of codes of diagrams in a 3-manifold
-/

namespace Published3.CrossingCode.ManifoldSanity

open scoped Manifold ContDiff Real
open Function Set Topology
open Published3.CrossingCode.Sanity (eq_of_mem_lower)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] {g m n : ℕ}
  {X Y : Type*} {H₁ H₂ : Set M}

/-- Finitely many disjoint simple closed curves are one embedding. -/
theorem isEmbedding_uncurry {γ : Fin m → Circle → M} :
    IsEmbedding (uncurry γ) ↔
      (∀ i, IsEmbedding (γ i)) ∧ Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := by
  constructor
  · refine fun h => ⟨fun i => ?_, fun i j hij => ?_⟩
    · exact (Continuous.isClosedEmbedding (h.continuous.comp (by fun_prop : Continuous (i, ·)))
        fun u v huv => congrArg Prod.snd (h.injective huv)).isEmbedding
    · refine Set.disjoint_left.2 ?_
      rintro - ⟨u, rfl⟩ ⟨v, h'⟩
      exact hij (congrArg Prod.fst (@h.injective (i, u) (j, v) h'.symm))
  · rintro ⟨h1, h2⟩
    refine (Continuous.isClosedEmbedding
      (continuous_prod_of_discrete_left.2 fun i => (h1 i).continuous) ?_).isEmbedding
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (h2 hij) (mem_range_self u) ⟨v, h.symm⟩
    exact Prod.ext rfl ((h1 i).injective h)

variable [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {α : Fin m → Circle → M} {β : Fin n → Circle → M}

omit [ChartedSpace H M] in
/-- A minimal diagram has the circles of a diagram with redundant circles. -/
theorem of_isHeegaardDiagram {α β : Fin g → Circle → M}
    (h : Manifold3.IsHeegaardDiagram g H₁ H₂ α β) :
    IsEmbedding (uncurry α) ∧ IsEmbedding (uncurry β) ∧ range (uncurry α) ⊆ H₁ ∩ H₂ ∧
      range (uncurry β) ⊆ H₁ ∩ H₂ ∧ ∃ s t, Manifold3.IsHeegaardDiagram g H₁ H₂ (α ∘ s) (β ∘ t) := by
  refine ⟨isEmbedding_uncurry.2 ⟨h.lower_isEmbedding, h.lower_disjoint⟩,
    isEmbedding_uncurry.2 ⟨h.upper_isEmbedding, h.upper_disjoint⟩, ?_, ?_, id, id, h⟩
  · rintro - ⟨⟨i, u⟩, rfl⟩
    exact h.lower_subset i (mem_range_self u)
  · rintro - ⟨⟨i, u⟩, rfl⟩
    exact h.upper_subset i (mem_range_self u)

/-- A diagram with `g` lower and `g` upper circles has no redundant circle: it is a minimal diagram
whose circles cross transversely. -/
theorem isExtendedDiagram_iff {α β : Fin g → Circle → M} :
    IsExtendedDiagram o g H₁ H₂ α β ↔ Manifold3.IsHeegaardDiagram g H₁ H₂ α β ∧
      ∀ i j u v, α i u = β j v → ∃ ε, Manifold3.IsHeegaardCrossing o H₁ H₂ (α i) (β j) u v ε := by
  have key : ∀ {H H' : Set M} {γ : Fin g → Circle → M} {s : Fin g → Fin g},
      Manifold3.IsAttachingCircles H H' (γ ∘ s) → Manifold3.IsAttachingCircles H H' γ := by
    rintro H H' γ s ⟨h1, h2, h3, h4, h5⟩
    have hs : Injective s := fun i j hij => by
      by_contra h
      refine Set.disjoint_left.1 (h3 h) (mem_range_self 1) ?_
      simp [hij]
    obtain ⟨e, rfl⟩ : ∃ e : Fin g ≃ Fin g, ⇑e = s :=
      ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs), rfl⟩
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_, ?_⟩
    · simpa using h1 (e.symm i)
    · simpa using h2 (e.symm i)
    · simpa using h3 (e.symm.injective.ne hij)
    · simpa using h4 (e.symm i)
    · rwa [← e.surjective.iUnion_comp fun i => range (γ i)]
  constructor
  · rintro ⟨-, -, -, -, ⟨s, t, h⟩, hc⟩
    rw [Manifold3.isHeegaardDiagram_iff] at h ⊢
    exact ⟨⟨h.1, key h.2.1, key h.2.2⟩, hc⟩
  · rintro ⟨h, hc⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := of_isHeegaardDiagram h
    exact ⟨h1, h2, h3, h4, h5, hc⟩

/-- The names of the families can be exchanged. -/
theorem isExtendedDiagram_swap (h : IsExtendedDiagram o g H₁ H₂ α β) :
    IsExtendedDiagram o g H₂ H₁ β α := by
  obtain ⟨h1, h2, h3, h4, ⟨s, t, h5⟩, h6⟩ := h
  refine ⟨h2, h1, inter_comm H₁ H₂ ▸ h4, inter_comm H₁ H₂ ▸ h3, ⟨t, s, h5.symm⟩,
    fun j i v u h => ?_⟩
  obtain ⟨ε, hε⟩ := h6 i j u v h.symm
  exact ⟨ε, hε.symm⟩

/-- **The code of the diagram with the names of the families exchanged.** -/
theorem isCodeOf_swap {C : CrossingCode m n X} (h : C.IsCodeOf o g H₁ H₂ α β) :
    C.swap.IsCodeOf o g H₂ H₁ β α := by
  obtain ⟨hd, s, t, hst, hs, ht, hc, he⟩ := h
  refine ⟨isExtendedDiagram_swap hd, t, s, fun x => (hst x).symm, ht, hs,
    fun j i x hj hi => (hc i j x hi hj).symm, fun j i v u h => ?_⟩
  obtain ⟨x, hi, hj, rfl⟩ := he i j u v h.symm
  refine ⟨x, hj, hi, ?_⟩
  have := (hc i j x hi hj).eq
  rw [← h] at this
  exact congrArg Prod.snd (@hd.2.1.injective (j, _) (j, v) this.symm)

/-- Crossings on a circle are determined by their parameters. -/
theorem eq_of_exp_eq {L : List X} {s : X → ℝ} (hs : L.Pairwise fun x y => s x < s y)
    (h0 : ∀ x, s x ∈ Ioo 0 (2 * π)) {x y : X} (hx : x ∈ L) (hy : y ∈ L)
    (h : Circle.exp (s x) = Circle.exp (s y)) : x = y :=
  have : Std.Symm fun x y => s x = s y → x = y := ⟨fun _ _ h h' => (h h'.symm).symm⟩
  List.Pairwise.forall_of_forall (R := fun x y => s x = s y → x = y) (fun _ _ _ => rfl)
    (hs.imp fun h h' => (h.ne h').elim) hx hy
    (Circle.exp_injOn_Ico (by simp) (Ioo_subset_Ico_self (h0 x)) (Ioo_subset_Ico_self (h0 y)) h)

/-- **Without redundant circles** the code is the one of the library. -/
theorem isCodeOf_iff_isHeegaardCode {C : CrossingCode g g X} {α β : Fin g → Circle → M} :
    C.IsCodeOf o g H₁ H₂ α β ↔
      Manifold3.IsHeegaardCode o H₁ H₂ α β C.lower C.upper C.sign := by
  constructor
  · rintro ⟨hd, s, t, hst, hs, ht, hc, he⟩
    choose i hi using C.exists_lower
    choose j hj using C.exists_upper
    refine ⟨(isExtendedDiagram_iff.1 hd).1, i, j, s, t, hst, fun x => hc _ _ x (hi x) (hj x),
      fun x y h => ?_, fun i₀ j₀ u v h => ?_, fun i₀ => ⟨hs i₀, fun x => ⟨fun h =>
        eq_of_mem_lower C (hi x) h, fun h => h ▸ hi x⟩⟩, fun j₀ => ⟨ht j₀, fun x => ⟨fun h =>
        eq_of_mem_lower C.swap (hj x) h, fun h => h ▸ hj x⟩⟩⟩
    · have h' := @hd.1.injective (i x, _) (i y, _) h
      have h1 : i x = i y := congrArg Prod.fst h'
      exact eq_of_exp_eq (hs (i y)) (fun x => (hst x).1) (h1 ▸ hi x) (hi y) (congrArg Prod.snd h')
    · obtain ⟨x, hx, -, rfl⟩ := he i₀ j₀ u v h
      exact ⟨x, by rw [eq_of_mem_lower C (hi x) hx]⟩
  · rintro ⟨hd, i, j, s, t, hst, hc, hinj, he, hl, hu⟩
    refine isCodeOf_of_crossings (of_isHeegaardDiagram hd) ⟨s, t, hst, fun i₀ => (hl i₀).1,
      fun j₀ => (hu j₀).1, fun i₀ j₀ x hi hj => ?_, fun i₀ j₀ u v h => ?_⟩
    · rw [((hl i₀).2 x).1 hi |>.symm, ((hu j₀).2 x).1 hj |>.symm]
      exact hc x
    · obtain ⟨x, hx⟩ := he i₀ j₀ u v h
      have h1 := @(isEmbedding_uncurry.2 ⟨hd.lower_isEmbedding, hd.lower_disjoint⟩).injective
        (i x, _) (i₀, u) hx
      have h2 := @(isEmbedding_uncurry.2 ⟨hd.upper_isEmbedding, hd.upper_disjoint⟩).injective
        (j x, _) (j₀, v) ((hc x).eq.symm.trans (hx.trans h))
      exact ⟨x, ((hl i₀).2 x).2 (congrArg Prod.fst h1), ((hu j₀).2 x).2 (congrArg Prod.fst h2),
        congrArg Prod.snd h1⟩

/-- **No base point is a crossing.** -/
theorem ne_of_isCodeOf {C : CrossingCode m n X} (h : C.IsCodeOf o g H₁ H₂ α β) (i : Fin m)
    (j : Fin n) (u : Circle) : α i 1 ≠ β j u ∧ α i u ≠ β j 1 := by
  have key : ∀ {m n : ℕ} {H₁ H₂ : Set M} {α : Fin m → Circle → M} {β : Fin n → Circle → M}
      {C : CrossingCode m n X}, C.IsCodeOf o g H₁ H₂ α β → ∀ i j u, α i 1 ≠ β j u := by
    rintro m n H₁ H₂ α β C ⟨-, s, t, hst, -, -, -, he⟩ i j u h
    obtain ⟨x, -, -, hx⟩ := he i j 1 u h
    have := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp) (Ioo_subset_Ico_self (hst x).1)
      ⟨le_rfl, by positivity⟩ (hx.trans Circle.exp_zero.symm)
    exact (hst x).1.1.ne' this
  exact ⟨key h i j u, fun h' => key (isCodeOf_swap h) j i u h'.symm⟩

/-- **The code of a diagram is determined**, up to the names of the crossings. -/
theorem exists_equiv_of_isCodeOf {M : Type*} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M}
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {o : Manifold.Orientation 𝓘(ℝ, E) M}
    {α : Fin m → Circle → M} {β : Fin n → Circle → M} {C : CrossingCode m n X}
    {D : CrossingCode m n Y} (hC : C.IsCodeOf o g H₁ H₂ α β) (hD : D.IsCodeOf o g H₁ H₂ α β) :
    ∃ e : X ≃ Y, (∀ i, D.lower i = (C.lower i).map e) ∧ (∀ j, D.upper j = (C.upper j).map e) ∧
      ∀ x, D.sign (e x) = C.sign x := by
  obtain ⟨hd, s, t, hst, hs, ht, hc, he⟩ := hC
  obtain ⟨-, s', t', hst', hs', ht', hc', he'⟩ := hD
  choose i hi using C.exists_lower
  choose j hj using C.exists_upper
  choose i' hi' using D.exists_lower
  choose j' hj' using D.exists_upper
  choose f hf hf' hfs using fun x => he' _ _ _ _ (hc _ _ x (hi x) (hj x)).eq
  choose k hk hk' hks using fun y => he _ _ _ _ (hc' _ _ y (hi' y) (hj' y)).eq
  have hfi : ∀ x, i' (f x) = i x := fun x => eq_of_mem_lower D (hi' _) (hf x)
  have hfj : ∀ x, j' (f x) = j x := fun x => eq_of_mem_lower D.swap (hj' _) (hf' x)
  have hki : ∀ y, i (k y) = i' y := fun y => eq_of_mem_lower C (hi _) (hk y)
  have hkj : ∀ y, j (k y) = j' y := fun y => eq_of_mem_lower C.swap (hj _) (hk' y)
  let e : X ≃ Y := ⟨f, k, fun x => eq_of_exp_eq (hs (i x)) (fun x => (hst x).1)
      (hfi x ▸ hk (f x)) (hi x) ((hks _).trans (hfs x)), fun y => eq_of_exp_eq (hs' (i' y))
      (fun x => (hst' x).1) (hki y ▸ hf (k y)) (hi' y) ((hfs _).trans (hks y))⟩
  have key : ∀ {l : List X} {l' : List Y} {r : Y → ℝ}, l'.Pairwise (fun a b => r a < r b) →
      (l.map e).Pairwise (fun a b => r a < r b) → (∀ x, e x ∈ l' ↔ x ∈ l) → l' = l.map e := by
    intro l l' r h h' hm
    have : Std.Antisymm fun a b => r a < r b := ⟨fun a b h h' => (h.asymm h').elim⟩
    have : Std.Irrefl fun a b => r a < r b := ⟨fun a => lt_irrefl _⟩
    refine h.eq_of_mem_iff h' fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    simp [hm]
  have hinj : ∀ {a b : ℝ}, a ∈ Ioo 0 (2 * π) → b ∈ Ioo 0 (2 * π) → Circle.exp a = Circle.exp b →
      a = b := fun ha hb h =>
    Circle.exp_injOn_Ico (by simp) (Ioo_subset_Ico_self ha) (Ioo_subset_Ico_self hb) h
  have hs_eq : ∀ x, s' (f x) = s x := fun x => hinj (hst' _).1 (hst x).1 (hfs x)
  have hcr : ∀ x, Manifold3.IsHeegaardCrossing o H₁ H₂ (α (i x)) (β (j x)) (Circle.exp (s x))
      (Circle.exp (t' (f x))) (D.sign (f x)) := fun x =>
    hs_eq x ▸ hc' _ _ _ (hf x) (hf' x)
  have ht_eq : ∀ x, t' (f x) = t x := fun x => hinj (hst' _).2 (hst x).2 <| congrArg Prod.snd
    (@hd.2.1.injective (j x, _) (j x, _) ((hcr x).eq.symm.trans (hc _ _ x (hi x) (hj x)).eq))
  refine ⟨e, fun i₀ => key (hs' i₀) (List.pairwise_map.2 ((hs i₀).imp fun {x y} h => ?_))
    fun x => ⟨fun h => ?_, fun h => ?_⟩, fun j₀ => key (ht' j₀)
    (List.pairwise_map.2 ((ht j₀).imp fun {x y} h => ?_)) fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun x => ?_⟩
  · change s' (f x) < s' (f y)
    rwa [hs_eq, hs_eq]
  · exact eq_of_mem_lower D h (hf x) ▸ hi x
  · exact eq_of_mem_lower C h (hi x) ▸ hf x
  · change t' (f x) < t' (f y)
    rwa [ht_eq, ht_eq]
  · exact eq_of_mem_lower D.swap h (hf' x) ▸ hj x
  · exact eq_of_mem_lower C.swap h (hj x) ▸ hf' x
  · exact (ht_eq x ▸ hcr x).sign_eq (hc _ _ x (hi x) (hj x))

/-! ### Examples -/

section Clifford

open Manifold3 (cliffordTorusMap cliffordLowerSide cliffordUpperSide)

/-- The 3-sphere with a redundant circle: two parallel lower circles on a torus and an upper circle
that crosses each of them once. -/
def parallel : CrossingCode 2 1 (Fin 2) where
  lower := ![[0], [1]]
  upper := ![[0, 1]]
  sign _ := 1

/-- **The code of a diagram with a redundant circle.** -/
theorem isCodeOf_parallel : parallel.IsCodeOf (Manifold.sphereOrientation 3) 1 cliffordLowerSide
    cliffordUpperSide (fun i u => cliffordTorusMap (u, ![1, Circle.exp π] i))
    (fun _ w => cliffordTorusMap (Circle.exp π, Circle.exp (-(π / 2)) * w)) := by
  have hπ := Real.pi_pos
  have h (i : Fin 2) := Manifold3.isHeegaardDiagram_cliffordTorusMap (![1, Circle.exp π] i)
    (Circle.exp π) (Circle.exp (-(π / 2)))
  have hne : (1 : Circle) ≠ Circle.exp π := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    norm_num at this
  have hi : Injective ![1, Circle.exp π] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hne.symm]
  have hc (x : Fin 2) : (Circle.exp (-(π / 2)))⁻¹ * ![1, Circle.exp π] x =
      Circle.exp (![π / 2, 3 * π / 2] x) := by
    rw [← Circle.exp_neg, neg_neg]
    fin_cases x
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, ← Circle.exp_add]
      ring_nf
  have him (x : Fin 2) : ((![1, Circle.exp π] x : Circle) : ℂ).im = 0 := by
    fin_cases x <;> simp
  have hl : ∀ i x, x ∈ parallel.lower i ↔ x = i := by decide
  have hu : ∀ j x, x ∈ parallel.upper j := by decide
  refine isCodeOf_of_crossings ⟨isEmbedding_uncurry.2 ⟨fun i => (h i).lower_isEmbedding 0,
    fun i j hij => ?_⟩, isEmbedding_uncurry.2 ⟨(h 0).upper_isEmbedding, (h 0).upper_disjoint⟩,
    ?_, ?_, fun _ => 0, fun _ => 0, h 0⟩ ⟨fun _ => π, ![π / 2, 3 * π / 2],
    fun x => ⟨⟨hπ, by linarith⟩, ?_⟩, fun i => ?_, fun j => ?_, fun i j x hx _ => ?_,
    fun i j u v h => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro - ⟨u, rfl⟩ ⟨v, h'⟩
    exact hij (hi (congrArg Prod.snd (Manifold3.cliffordTorusMap_injective h')).symm)
  · rintro - ⟨_, rfl⟩
    exact Manifold3.cliffordTorusMap_mem _
  · rintro - ⟨_, rfl⟩
    exact Manifold3.cliffordTorusMap_mem _
  · fin_cases x <;> constructor <;> simp <;> linarith
  · fin_cases i <;> simp [parallel]
  · fin_cases j
    simp [parallel]
    linarith
  · obtain rfl := (hl i x).1 hx
    rw [← hc]
    exact Manifold3.isHeegaardCrossing_cliffordTorusMap _ (him x) (by simp)
  · have := Manifold3.cliffordTorusMap_eq_iff.1 h
    exact ⟨i, (hl i i).2 rfl, hu j i, this.1.symm⟩

/-- The same circles with the names of the families exchanged. -/
theorem isCodeOf_parallel_swap : parallel.swap.IsCodeOf (Manifold.sphereOrientation 3) 1
    cliffordUpperSide cliffordLowerSide
    (fun _ w => cliffordTorusMap (Circle.exp π, Circle.exp (-(π / 2)) * w))
    (fun i u => cliffordTorusMap (u, ![1, Circle.exp π] i)) :=
  isCodeOf_swap isCodeOf_parallel

/-- **Redundant circles can be recorded or not**: the 3-sphere is presented by both codes. -/
theorem presents_sphere : parallel.Presents (Manifold.sphereOrientation 3) 1 ∧
    Sanity.sphere.Presents (Manifold.sphereOrientation 3) 1 := by
  refine ⟨⟨_, _, _, _, isCodeOf_parallel⟩, cliffordLowerSide, cliffordUpperSide,
    fun _ => Manifold3.cliffordLower (Circle.exp π),
    fun _ => Manifold3.cliffordUpper (Circle.exp π), isCodeOf_iff_isHeegaardCode.2 ?_⟩
  have h (x : Fin 1) : (![[0]] : Fin 1 → List (Fin 1)) x = [default] := by fin_cases x; rfl
  simp only [Sanity.sphere, funext h]
  exact Manifold3.isHeegaardCode_clifford_exp_pi (fun _ _ => by simp [Manifold3.coe_cliffordLower])
    fun _ _ => by simp [Manifold3.coe_cliffordUpper]

/-- A circle may not be listed twice. -/
theorem not_isExtendedDiagram_repeated (a : Circle) (β : Fin n → Circle → _) :
    ¬ IsExtendedDiagram (Manifold.sphereOrientation 3) 1 cliffordLowerSide cliffordUpperSide
      (fun (_ : Fin 2) u => cliffordTorusMap (u, a)) β := fun h =>
  zero_ne_one (congrArg Prod.fst (@h.1.injective (0, 1) (1, 1) rfl) : (0 : Fin 2) = 1)

/-- **All common points of the circles are recorded**: the code without crossings is not that of
circles which meet. -/
theorem not_isCodeOf_of_isEmpty [IsEmpty X] (C : CrossingCode 1 1 X) (a b : Circle) :
    ¬ C.IsCodeOf (Manifold.sphereOrientation 3) 1 cliffordLowerSide cliffordUpperSide
      (fun _ u => cliffordTorusMap (u, a)) (fun _ w => cliffordTorusMap (b, w)) := fun h => by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := h
  exact isEmptyElim (h 0 0 b a rfl).choose

end Clifford

/-- Real projective 3-space. -/
def projective : CrossingCode 1 1 (Fin 2) where
  lower _ := [0, 1]
  upper _ := [0, 1]
  sign _ := 1

theorem presents_projective : projective.Presents Manifold3.projectiveOrientation 1 :=
  ⟨_, _, _, _, isCodeOf_iff_isHeegaardCode.2 Manifold3.isHeegaardCode_projectiveCover⟩

/-- The product of the 2-sphere and the circle. -/
def sphereCircle : CrossingCode 1 1 (Fin 0) where
  lower _ := []
  upper _ := []
  sign _ := 1

theorem presents_sphereCircle (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) : sphereCircle.Presents o 1 := by
  obtain ⟨α, h1, h2⟩ := Manifold3.exists_sphereCircle_equator 1
  obtain ⟨β, h3, h4⟩ := Manifold3.exists_sphereCircle_equator (Circle.exp π)
  refine ⟨_, _, α, β, isCodeOf_iff_isHeegaardCode.2
    (Manifold3.isHeegaardCode_sphereCircle (fun h => ?_) o h1 h2 h3 h4 _)⟩
  have := congrArg (fun u : Circle => (u : ℂ).re) h
  norm_num at this

/-- **The codes of these diagrams are those of Heegaard diagrams** in the sense of codes: the
circles of each family cut the surface into planar pieces. -/
theorem isHeegaardDiagram_examples : parallel.IsHeegaardDiagram ∧ projective.IsHeegaardDiagram ∧
    sphereCircle.IsHeegaardDiagram := by decide +kernel

/-- There are at least as many circles in each family as the genus, and the manifold is compact. -/
theorem le_of_presents {C : CrossingCode m n X} (h : C.Presents o g) :
    g ≤ m ∧ g ≤ n ∧ CompactSpace M := by
  obtain ⟨H₁, H₂, α, β, ⟨-, -, -, -, ⟨s, t, h⟩, -⟩, -⟩ := h
  have key : ∀ {k : ℕ} {γ : Fin k → Circle → M} {s : Fin g → Fin k},
      (Pairwise fun i j => Disjoint (range ((γ ∘ s) i)) (range ((γ ∘ s) j))) → g ≤ k := by
    intro k γ s h
    have : Injective s := fun i j hij => by
      by_contra h'
      exact Set.disjoint_left.1 (h h') (mem_range_self 1) (by simp [hij])
    simpa using Fintype.card_le_of_injective s this
  exact ⟨key h.lower_disjoint, key h.upper_disjoint, h.isHeegaardSplitting.compactSpace⟩

end Published3.CrossingCode.ManifoldSanity
