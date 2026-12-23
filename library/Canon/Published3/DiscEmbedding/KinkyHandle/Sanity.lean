/-
Tests of `Published3.IsKinkyHandle`: there are kinky handles with any positive number of kinks and
any signs, the core of a kinky handle has exactly one double point for each kink, an embedded
handle is not kinky, the number of the kinks and their signs are determined by the map, and the
tube of a disc with self-plumbings in the sense of the library is a kinky handle.
-/
import Canon.Published3.DiscEmbedding.KinkyHandle
import Canon.Lemmas.Links3.Topology.GluedPair
import Canon.TopologicalFour.Immersion.ClosedDisc
import Canon.TopologicalFour.Tower.FramedPiece

namespace Published3.KinkyHandleSanity

open Metric Set ComplexConjugate

/-- The values of the plumbing map. -/
theorem plumbingSwap_eq (s : Bool) (z : ℂ × ℂ) :
    plumbingSwap s z = (if s then z.2 else conj z.2, if s then z.1 else conj z.1) := by
  cases s <;> rfl

/-- A point of the handle. -/
theorem mem_handle {p : ℂ × ℂ} : p ∈ closedBall (0 : ℂ × ℂ) 1 ↔ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]

/-- Example.  For any finite number of kinks, but at least one, and any signs there is a kinky
handle. -/
theorem exists_isKinkyHandle {k : ℕ} (hk : 0 < k) (s : Fin k → Bool) :
    ∃ (X : Type) (_ : TopologicalSpace X) (F : ℂ × ℂ → X), IsKinkyHandle s F := by
  obtain ⟨c, r, hr, hc, hd⟩ := exists_disjoint_discs (Fin k × Bool)
  obtain ⟨X, _, F, hF, h⟩ := exists_glue_boxes (r := fun _ => r) (fun _ => hr) hd
    (σ := fun i => plumbingSwap (s i))
    (fun i z => by rw [plumbingSwap_eq, plumbingSwap_eq]; cases s i <;> simp)
    fun i z hz => by
      rw [mem_handle] at hz ⊢
      rw [plumbingSwap_eq]
      cases s i <;> simpa using hz.symm
  exact ⟨X, _, F, hk, hF.continuousOn, c, fun _ => r, fun _ => hr, hc, hd, fun p _ q _ => h p q⟩

/-- The points that are plumbed to the core lie over the centre of a disc. -/
theorem isPlumbedPair_core {s : Bool} {a b x y w : ℂ} {r : ℝ} :
    IsPlumbedPair s a b r (x, 0) (y, w) ↔
      ‖w‖ ≤ 1 ∧ x = a + r * (if s then w else conj w) ∧ y = b := by
  constructor
  · rintro ⟨⟨z, z'⟩, hz, h1, h2⟩
    simp only [plumbingSwap_eq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    cases s <;> simpa using (mem_handle.1 hz).1
  · rintro ⟨hw, rfl, rfl⟩
    refine ⟨(if s then w else conj w, 0), mem_handle.2 ?_, rfl, ?_⟩
    · cases s <;> simpa using hw
    · cases s <;> simp [plumbingSwap_eq]

variable {X : Type} [TopologicalSpace X] {k : ℕ} {s : Fin k → Bool} {F : ℂ × ℂ → X}

/-- The points that have the same image as a point of the core. -/
theorem exists_core (h : IsKinkyHandle s F) : ∃ (c : Fin k × Bool → ℂ) (r : Fin k → ℝ),
    (∀ i, 0 < r i) ∧ (∀ x, closedBall (c x) (r x.1) ⊆ ball 0 1) ∧ Function.Injective c ∧
      ∀ x y w : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖w‖ ≤ 1 → (F (x, 0) = F (y, w) ↔ (x = y ∧ w = 0) ∨
        ∃ i b, x = c (i, b) + r i * (if s i then w else conj w) ∧ y = c (i, !b)) := by
  obtain ⟨c, r, hr, hc, hd, h⟩ := h.exists_plumbing
  refine ⟨c, r, hr, hc, fun x y hxy => ?_, fun x y w hx hy hw => ?_⟩
  · by_contra hne
    exact disjoint_left.1 (hd hne) (mem_closedBall_self (hr _).le)
      (hxy ▸ mem_closedBall_self (hr _).le)
  · rw [h _ (mem_handle.2 ⟨hx, by simp⟩) _ (mem_handle.2 ⟨hy, hw⟩), Prod.ext_iff]
    simp only [isPlumbedPair_core, hw, true_and, eq_comm (a := w)]

/-- **The double points.**  The core of a kinky handle is a disc with exactly one double point for
each kink. -/
theorem exists_double_points (h : IsKinkyHandle s F) : ∃ c : Fin k × Bool → ℂ,
    Function.Injective c ∧ ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1,
      F (x, 0) = F (y, 0) ↔ x = y ∨ ∃ i b, x = c (i, b) ∧ y = c (i, !b) := by
  obtain ⟨c, r, -, -, hc, h⟩ := exists_core h
  refine ⟨c, hc, fun x hx y hy => ?_⟩
  rw [mem_closedBall_zero_iff] at hx hy
  rw [h x y 0 hx hy (by simp)]
  simp

/-- Non-example.  An embedded handle is not kinky. -/
theorem not_isKinkyHandle_of_injOn (hF : InjOn F (closedBall 0 1)) : ¬ IsKinkyHandle s F := by
  intro h
  obtain ⟨c, r, hr, hc, hi, H⟩ := exists_core h
  have hc' : ∀ x, ‖c x‖ ≤ 1 := fun x =>
    (mem_ball_zero_iff.1 (hc x (mem_closedBall_self (hr _).le))).le
  have h1 := (H _ _ 0 (hc' (⟨0, h.pos⟩, false)) (hc' (⟨0, h.pos⟩, true)) (by simp)).2
    (.inr ⟨⟨0, h.pos⟩, false, by simp, rfl⟩)
  have h2 := hF (mem_handle.2 ⟨hc' _, by simp⟩) (mem_handle.2 ⟨hc' _, by simp⟩) h1
  simpa using hi (congrArg Prod.fst h2)

/-- Each kink of a kinky handle is, with its sign, one of any other description of the handle. -/
theorem exists_injective {k' : ℕ} {s' : Fin k' → Bool} (h : IsKinkyHandle s F)
    (h' : IsKinkyHandle s' F) :
    ∃ σ : Fin k → Fin k', Function.Injective σ ∧ ∀ i, s' (σ i) = s i := by
  obtain ⟨c, r, hr, hc, hi, H⟩ := exists_core h
  obtain ⟨c', r', hr', -, hi', H'⟩ := exists_core h'
  have hc' : ∀ x, ‖c x‖ ≤ 1 := fun x =>
    (mem_ball_zero_iff.1 (hc x (mem_closedBall_self (hr _).le))).le
  have key : ∀ i, ∃ j b, c (i, false) = c' (j, b) ∧ c (i, true) = c' (j, !b) ∧ s' j = s i := by
    intro i
    obtain ⟨h1, -⟩ | ⟨j, b, h1, h2⟩ := (H' _ _ 0 (hc' (i, false)) (hc' (i, true)) (by simp)).1
      ((H _ _ 0 (hc' _) (hc' _) (by simp)).2 (.inr ⟨i, false, by simp, rfl⟩))
    · simpa using hi h1
    have h1 : c (i, false) = c' (j, b) := by simpa using h1
    have hx : ‖c (i, false) + r i * (if s i then Complex.I else conj Complex.I)‖ ≤ 1 := by
      refine (mem_ball_zero_iff.1 (hc (i, false) ?_)).le
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      cases s i <;> simp [abs_of_pos (hr i)]
    obtain ⟨-, h3⟩ | ⟨l, d, h3, h4⟩ := (H' _ _ Complex.I hx (hc' (i, true)) (by simp)).1
      ((H _ _ _ hx (hc' _) (by simp)).2 (.inr ⟨i, false, rfl, rfl⟩))
    · exact absurd h3 Complex.I_ne_zero
    obtain ⟨rfl, hd⟩ := Prod.ext_iff.1 (hi' (h2.symm.trans h4))
    obtain rfl : b = d := by simpa using hd
    refine ⟨j, b, h1, h2, ?_⟩
    have h5 := congrArg Complex.im (add_left_cancel (h3.trans (congrArg (· + _) h1.symm)))
    have h6 := hr i
    have h7 := hr' j
    cases hs : s i <;> cases hs' : s' j <;> simp [hs, hs'] at h5 ⊢ <;> linarith
  choose σ b h1 h2 h3 using key
  refine ⟨σ, fun i j hij => ?_, h3⟩
  by_cases hb : b i = b j
  · exact congrArg Prod.fst (hi (((h1 i).trans (by rw [hij, hb])).trans (h1 j).symm))
  · have hb : (!b i) = b j := by cases hbi : b i <;> cases hbj : b j <;> simp_all
    exact congrArg Prod.fst (hi (((h2 i).trans (by rw [hij, hb])).trans (h1 j).symm))

/-- **The kinks.**  The map determines the number of the kinks, and their signs up to the order. -/
theorem signs_unique {k' : ℕ} {s' : Fin k' → Bool} (h : IsKinkyHandle s F)
    (h' : IsKinkyHandle s' F) : ∃ σ : Fin k ≃ Fin k', ∀ i, s' (σ i) = s i := by
  obtain ⟨σ, hσ, hs⟩ := exists_injective h h'
  obtain ⟨τ, hτ, -⟩ := exists_injective h' h
  refine ⟨.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hσ, ?_⟩), hs⟩
  exact (Fintype.card_le_of_injective σ hσ).antisymm (Fintype.card_le_of_injective τ hτ)

/-- **Plumbings.**  If the tube of the closed disc has self-plumbings in the sense of
`TopologicalFour.Plumbing`, at least one, and these over round discs, it is a kinky handle. -/
theorem isKinkyHandle_of_plumbing
    {tube : TopologicalFour.ClosedDisc × EuclideanSpace ℝ (Fin 2) → X} (ht : Continuous tube)
    (P : TopologicalFour.Plumbing fun _ : Unit => tube) (hP : 0 < P.count)
    {s : Fin P.count → Bool} {c : Fin P.count × Bool → ℂ} {r : Fin P.count → ℝ}
    (hr : ∀ i, 0 < r i) (hc : ∀ x, closedBall (c x) (r x.1) ⊆ ball 0 1)
    (e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (hPc : ∀ i b, ∀ z ∈ closedBall (0 : ℂ) 1,
      (P.chart i b (e z)).val = c (i, b) + r i * (if s i then z else conj z))
    (hF : ∀ x w, F (x.val, w) = tube (x, e w)) : IsKinkyHandle s F := by
  have hmem : ∀ w : ℂ, ‖w‖ ≤ 1 → e w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun w hw => by simpa using hw
  have hσ : ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖if s i then z else conj z‖ ≤ 1 := fun i z hz => by
    cases s i <;> simpa using hz
  have hσσ : ∀ i, ∀ z : ℂ,
      (if s i then (if s i then z else conj z) else conj (if s i then z else conj z)) = z :=
    fun i z => by cases s i <;> simp
  refine ⟨hP, ?_, c, r, hr, hc, fun x y hxy => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : ∀ p : closedBall (0 : ℂ × ℂ) 1, F p = tube (.mk p.1.1 (mem_handle.1 p.2).1, e p.1.2) :=
      fun p => hF (.mk p.1.1 (mem_handle.1 p.2).1) p.1.2
    refine (ht.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_)).congr fun p => (h p).symm
    all_goals fun_prop
  · have hu : ∀ {i : Fin P.count} {b : Bool} {x : ℂ}, x ∈ closedBall (c (i, b)) (r i) →
        ∃ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, (P.chart i b z).val = x := by
      intro i b x hx
      have h1 : ‖(x - c (i, b)) / r i‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr i).le, div_le_one (hr i)]
        exact mem_closedBall_iff_norm.1 hx
      refine ⟨_, hmem _ (hσ i _ h1), ?_⟩
      rw [hPc _ _ _ (mem_closedBall_zero_iff.2 (hσ i _ h1)), hσσ,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hr i).ne'), add_sub_cancel]
    refine disjoint_left.2 fun z hx hy => ?_
    obtain ⟨u, hu1, hu2⟩ := hu hx
    obtain ⟨v, hv1, hv2⟩ := hu hy
    exact disjoint_left.1 (P.disjoint_chart hxy) ⟨u, hu1, rfl⟩
      ⟨v, hv1, congrArg (Sigma.mk ()) (TopologicalFour.ClosedDisc.ext (hv2.trans hu2.symm))⟩
  · have htube : ∀ i b, ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        tube (P.chart i b (e u), e v) = tube (P.chart i (!b) (e v), e u) := by
      rintro i (_ | _) u v hu hv
      exacts [P.tube_eq i _ (hmem u hu) _ (hmem v hv),
        (P.tube_eq i _ (hmem v hv) _ (hmem u hu)).symm]
    rintro ⟨x, w⟩ hp ⟨y, v⟩ hq
    obtain ⟨hx, hw⟩ := mem_handle.1 hp
    obtain ⟨hy, hv⟩ := mem_handle.1 hq
    constructor
    · intro h
      obtain h' | ⟨i, b, a₁, -, a₂, -, h1, h2⟩ :=
        P.eq_or_plumbed ⟨(), .mk x hx, e w⟩ ⟨(), .mk y hy, e v⟩ (hmem w hw) (hmem v hv)
          ((hF (.mk x hx) w).symm.trans (h.trans (hF (.mk y hy) v)))
      · have h1 := congrArg (fun p : Σ _ : Unit, TopologicalFour.ClosedDisc × _ => p.2) h'
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h1
        exact .inl (Prod.ext (congrArg TopologicalFour.ClosedDisc.val h1) (e.injective h2))
      · obtain ⟨h3, rfl⟩ := Prod.ext_iff.1
          (congrArg (fun p : Σ _ : Unit, TopologicalFour.ClosedDisc × _ => p.2) h1)
        obtain ⟨h4, rfl⟩ := Prod.ext_iff.1
          (congrArg (fun p : Σ _ : Unit, TopologicalFour.ClosedDisc × _ => p.2) h2)
        refine .inr ⟨i, b, (if s i then v else conj v, w), mem_handle.2 ⟨hσ i v hv, hw⟩, ?_, ?_⟩
        · rw [← hPc i b v (mem_closedBall_zero_iff.2 hv)]
          exact Prod.ext (congrArg TopologicalFour.ClosedDisc.val h3) rfl
        · rw [plumbingSwap_eq, hσσ, ← hPc i (!b) w (mem_closedBall_zero_iff.2 hw)]
          exact Prod.ext (congrArg TopologicalFour.ClosedDisc.val h4) rfl
    · rintro (h | ⟨i, b, z, hz, h1, h2⟩)
      · exact congrArg F h
      obtain ⟨hz1, hz2⟩ := mem_handle.1 hz
      have h3 := htube i b _ _ (hσ i _ hz1) hz2
      rw [← hF, ← hF, hPc _ _ _ (mem_closedBall_zero_iff.2 (hσ i _ hz1)),
        hPc _ _ _ (mem_closedBall_zero_iff.2 hz2), hσσ] at h3
      rw [h1, h2, plumbingSwap_eq]
      exact h3

end Published3.KinkyHandleSanity
