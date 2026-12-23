/-
Tests for handleslides along an arc.
-/
import Canon.Published3.Heegaard.HandleslideAlongArc
import Canon.Lemmas.Manifold3.HandleslideDegree
import Canon.Lemmas.Manifold3.SphereHandleslide
import Canon.Manifold3.HeegaardMove

/-!
# Tests for `Published3.Heegaard.IsHandleslideAlong`

* Examples: in the plane without the points `0` and `1`, the circle of radius `1 / 4` about `0`
  slides over the one about `1` to the circle of radius `3` about `0`, but not if the point `2` has
  to be avoided too, and not along an arc that crosses the circle of radius `3`; three concentric
  circles are no example, if their centre has to be avoided.
* Handleslides of pointed Heegaard diagrams are the replacements of one circle by the result of
  sliding it over another one of its family along some arc.
* Properties: the three curves are disjoint, and the arc meets them only in its ends; sliding `δ₂`
  over `δ₁` along the arc run backwards gives the same curve; embeddings of surfaces carry
  handleslides to handleslides; the new curve is homologous, up to orientations, to the sum of the
  two others.
-/

namespace Published3.Heegaard

namespace HandleslideAlongSanity

open Manifold3 Set Topology

variable {S : Type*} [TopologicalSpace S] {avoid : Set S} {δ₁ δ₂ δ₁' : Circle → S}
  {a : unitInterval → S}

/-- The three boundary circles of the disc with two holes. -/
def boundary : Fin 3 → Set (discWithHoles 2) :=
  ![{z | ‖(z : ℂ)‖ = 3}, {z | ‖(z : ℂ)‖ = 1 / 4}, {z | ‖(z : ℂ) - 1‖ = 1 / 4}]

/-- A segment of the real axis in the disc with two holes whose interior points lie on no boundary
circle. -/
theorem exists_segment {p q : ℝ} (hpq : p ≠ q)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |p + t * (q - p)| ≤ 3 ∧ 1 / 4 ≤ |p + t * (q - p)| ∧
      1 / 4 ≤ |p + t * (q - p) - 1|)
    (h' : ∀ t ∈ Ioo (0 : ℝ) 1, |p + t * (q - p)| ≠ 3 ∧ |p + t * (q - p)| ≠ 1 / 4 ∧
      |p + t * (q - p) - 1| ≠ 1 / 4) :
    ∃ c : C(unitInterval, discWithHoles 2), IsEmbedding c ∧ (c 0 : ℂ) = p ∧ (c 1 : ℂ) = q ∧
      ∀ t ∈ Ioo (0 : unitInterval) 1, ∀ m, c t ∉ boundary m := by
  have hn (x : ℝ) : ‖(x : ℂ)‖ = |x| := Complex.norm_real x
  have hn' (x : ℝ) : ‖(x : ℂ) - 1‖ = |x - 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hn]
  let c : C(unitInterval, discWithHoles 2) :=
    ⟨fun t => ⟨((p + t * (q - p) : ℝ) : ℂ), by
      obtain ⟨h1, h2, h3⟩ := h t t.2
      exact SphereSlide.mem_discWithHoles_two (by rwa [hn]) (by rwa [hn]) (by rwa [hn'])⟩,
      by fun_prop⟩
  refine ⟨c, (c.continuous.isClosedEmbedding fun s t hst => ?_).isEmbedding, ?_, ?_, ?_⟩
  · have h1 : ((p + s * (q - p) : ℝ) : ℂ) = ((p + t * (q - p) : ℝ) : ℂ) := congrArg Subtype.val hst
    have h2 := Complex.ofReal_injective h1
    have h3 : (s : ℝ) * (q - p) = t * (q - p) := by linarith
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hpq.symm) h3)
  · simp [c]
  · simp [c]
  · intro t ht m
    obtain ⟨h1, h2, h3⟩ := h' t ht
    rw [← hn] at h1 h2
    rw [← hn'] at h3
    fin_cases m
    exacts [h1, h2, h3]

/-- Two boundary circles of the disc with two holes are joined by an arc that meets the boundary
only in its ends. -/
theorem exists_arc {m m' : Fin 3} (hm : m ≠ m') :
    ∃ c : C(unitInterval, discWithHoles 2), IsEmbedding c ∧ c 0 ∈ boundary m ∧ c 1 ∈ boundary m' ∧
      ∀ t ∈ Ioo (0 : unitInterval) 1, ∀ k, c t ∉ boundary k := by
  -- an arc may be run backwards
  wlog hlt : m < m' generalizing m m'
  · obtain ⟨c, hc, h0, h1, h⟩ := this hm.symm (lt_of_le_of_ne (not_lt.1 hlt) hm.symm)
    refine ⟨c.comp ⟨unitInterval.symm, by fun_prop⟩,
      hc.comp unitInterval.symmHomeomorph.isEmbedding, ?_, ?_, fun t ht => h _ ?_⟩
    · simpa using h1
    · simpa using h0
    · exact ⟨by simpa using unitInterval.symm_lt_symm.2 ht.2,
        by simpa using unitInterval.symm_lt_symm.2 ht.1⟩
  have key (p q : ℝ) (hpq : p ≠ q) (hm0 : ∀ z : discWithHoles 2, (z : ℂ) = p → z ∈ boundary m)
      (hm1 : ∀ z : discWithHoles 2, (z : ℂ) = q → z ∈ boundary m')
      (h : p = -3 ∧ q = -(1 / 4) ∨ p = 3 ∧ q = 5 / 4 ∨ p = 1 / 4 ∧ q = 3 / 4) :
      ∃ c : C(unitInterval, discWithHoles 2), IsEmbedding c ∧ c 0 ∈ boundary m ∧
        c 1 ∈ boundary m' ∧ ∀ t ∈ Ioo (0 : unitInterval) 1, ∀ k, c t ∉ boundary k := by
    obtain ⟨c, hc, h0, h1, hb⟩ := exists_segment hpq (fun t ht => by
        obtain ⟨ht0, ht1⟩ := ht
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          constructor <;> [linarith; constructor <;> linarith]
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          constructor <;> [linarith; constructor <;> linarith]
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
          constructor <;> [linarith; constructor <;> linarith]) (fun t ht => by
        obtain ⟨ht0, ht1⟩ := ht
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith)
    exact ⟨c, hc, hm0 _ h0, hm1 _ h1, hb⟩
  fin_cases m <;> fin_cases m' <;> first | exact absurd hlt (by decide) | skip
  · refine key (-3) (-(1 / 4)) (by norm_num) (fun z hz => ?_) (fun z hz => ?_) (by simp)
    · change ‖(z : ℂ)‖ = 3
      rw [hz]; norm_num
    · change ‖(z : ℂ)‖ = 1 / 4
      rw [hz]; norm_num
  · refine key 3 (5 / 4) (by norm_num) (fun z hz => ?_) (fun z hz => ?_) (by simp)
    · change ‖(z : ℂ)‖ = 3
      rw [hz]; norm_num
    · change ‖(z : ℂ) - 1‖ = 1 / 4
      rw [hz]; norm_num
  · refine key (1 / 4) (3 / 4) (by norm_num) (fun z hz => ?_) (fun z hz => ?_) (by norm_num)
    · change ‖(z : ℂ)‖ = 1 / 4
      rw [hz]; norm_num
    · change ‖(z : ℂ) - 1‖ = 1 / 4
      rw [hz]; norm_num

omit [TopologicalSpace S] in
/-- The images of the three boundary circles, as a set of sets. -/
theorem range_image_boundary (P : discWithHoles 2 → S) :
    range (fun m => P '' boundary m) = {P '' {z | ‖(z : ℂ)‖ = 3}, P '' {z | ‖(z : ℂ)‖ = 1 / 4},
      P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} := by
  ext X
  simp only [mem_range, Fin.exists_fin_succ, mem_insert_iff, mem_singleton_iff, boundary]
  simp [eq_comm]

/-- Three simple closed curves that bound a pair of pants off the set `avoid`: the third is obtained
by sliding the first over the second along some arc. -/
theorem exists_isHandleslideAlong (h₁ : IsEmbedding δ₁) (h₂ : IsEmbedding δ₂)
    (h₃ : IsEmbedding δ₁') {P : C(discWithHoles 2, S)} (hP : IsEmbedding P)
    (hd : Disjoint (range P) avoid)
    (h : ({P '' {z | ‖(z : ℂ)‖ = 3}, P '' {z | ‖(z : ℂ)‖ = 1 / 4},
      P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} : Set (Set S)) = {range δ₁, range δ₂, range δ₁'}) :
    ∃ a, IsHandleslideAlong avoid δ₁ δ₂ a δ₁' := by
  have hr := (range_image_boundary P).trans h
  obtain ⟨m, hm⟩ : range δ₁ ∈ range fun m => P '' boundary m := hr ▸ by simp
  obtain ⟨m', hm'⟩ : range δ₂ ∈ range fun m => P '' boundary m := hr ▸ by simp
  obtain ⟨m'', hm''⟩ : range δ₁' ∈ range fun m => P '' boundary m := hr ▸ by simp
  have hdis := (SphereSlide.disjoint_of_boundary_eq hP.injective h).1
  have hne : m ≠ m' := by
    rintro rfl
    rw [← hm, ← hm', disjoint_self, bot_eq_empty, hm] at hdis
    exact (range_nonempty δ₁).ne_empty hdis
  obtain ⟨c, hc, h0, h1, hb⟩ := exists_arc hne
  refine ⟨P ∘ c, h₁, h₂, h₃, hP.comp hc, hm ▸ mem_image_of_mem P h0, hm' ▸ mem_image_of_mem P h1,
    P, hP, hd, h, fun t ht => ⟨mem_range_self _, ?_⟩⟩
  rw [← hm, ← hm', ← hm'']
  rintro ((hx | hx) | hx) <;> exact hb t ht _ (hP.injective.mem_set_image.1 hx)

/-! ### Handleslides of Heegaard diagrams -/

section Diagram

variable {M : Type*} [TopologicalSpace M]

/-- What a curve of the family `γ` avoids when the circle `γ j` slides over `γ i` in the surface `F`
off the points of `b`: the other circles, the points of `b` and everything outside `F`. -/
def others (F b : Set M) {n : ℕ} (γ : Fin n → Circle → M) (i j : Fin n) : Set M :=
  Fᶜ ∪ b ∪ ⋃ l, ⋃ (_ : l ≠ i ∧ l ≠ j), range (γ l)

/-- A family of disjoint circles changes by a handleslide exactly when one circle is replaced by the
result of sliding it over another one along some arc. -/
theorem isCircleHandleslide_iff {F b : Set M} {n : ℕ} {γ γ' : Fin n → Circle → M}
    (hγ : ∀ l, IsEmbedding (γ l)) (hγ' : ∀ l, IsEmbedding (γ' l)) :
    IsCircleHandleslide F b γ γ' ↔ ∃ i j, i ≠ j ∧ (∀ l, l ≠ j → range (γ' l) = range (γ l)) ∧
      ∃ a, IsHandleslideAlong (others F b γ i j) (γ j) (γ i) a (γ' j) := by
  have hd (P : C(discWithHoles 2, M)) (i j : Fin n) : Disjoint (range P) (others F b γ i j) ↔
      range P ⊆ F \ b ∧ ∀ l, l ≠ i → l ≠ j → Disjoint (range P) (range (γ l)) := by
    simp only [others, disjoint_union_right, disjoint_iUnion_right, disjoint_compl_right_iff_subset,
      subset_sdiff, and_imp]
  constructor
  · rintro ⟨i, j, hij, hl, P, hP, hs, ho, h⟩
    exact ⟨i, j, hij, hl, exists_isHandleslideAlong (hγ j) (hγ i) (hγ' j) hP ((hd P i j).2 ⟨hs, ho⟩)
      (h.trans (insert_comm _ _ _))⟩
  · rintro ⟨i, j, hij, hl, a, -, -, -, -, -, -, P, hP, ha, h, -⟩
    exact ⟨i, j, hij, hl, P, hP, ((hd P i j).1 ha).1, ((hd P i j).1 ha).2,
      h.trans (insert_comm _ _ _)⟩

/-- The handleslides of the upper circles of a pointed Heegaard diagram are the replacements of one
upper circle by the result of sliding it over another one along some arc. -/
theorem isHandleslide_iff [T2Space M] {g k : ℕ} {H₁ H₂ : Set M} {w : Fin k → M}
    {α β β' : Fin (g + k - 1) → Circle → M} (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w)
    (h' : IsPointedHeegaardDiagram g k H₁ H₂ α β' w) :
    IsHandleslide g k H₁ H₂ w (α, β) (α, β') ↔
      ∃ i j, i ≠ j ∧ (∀ l, l ≠ j → range (β' l) = range (β l)) ∧
        ∃ a, IsHandleslideAlong (others (H₁ ∩ H₂) (range w) β i j) (β j) (β i) a (β' j) := by
  rw [← isCircleHandleslide_iff h.upper_isEmbedding h'.upper_isEmbedding]
  constructor
  · rintro ⟨-, -, ⟨-, i, j, -, -, P, hP, -, -, he⟩ | ⟨-, hs⟩⟩
    · -- no circle is replaced by itself
      have hd := (SphereSlide.disjoint_of_boundary_eq hP.injective he).2.2
      exact absurd (disjoint_self.1 hd) (range_nonempty (α j)).ne_empty
    · exact hs
  · exact fun hs => ⟨h, h', Or.inr ⟨fun _ => rfl, hs⟩⟩

/-! ### Properties -/

/-- The three curves are pairwise disjoint. -/
theorem isHandleslideAlong_disjoint (h : IsHandleslideAlong avoid δ₁ δ₂ a δ₁') :
    Disjoint (range δ₁) (range δ₂) ∧ Disjoint (range δ₁) (range δ₁') ∧
      Disjoint (range δ₂) (range δ₁') := by
  obtain ⟨-, -, -, -, -, -, P, hP, -, he, -⟩ := h
  exact SphereSlide.disjoint_of_boundary_eq hP.injective he

/-- The interior points of the arc lie on none of the three curves and not in the set to be
avoided. -/
theorem isHandleslideAlong_interior (h : IsHandleslideAlong avoid δ₁ δ₂ a δ₁') {t : unitInterval}
    (ht : t ∈ Ioo 0 1) : a t ∉ avoid ∪ (range δ₁ ∪ range δ₂ ∪ range δ₁') := by
  obtain ⟨-, -, -, -, -, -, P, -, hd, -, hi⟩ := h
  exact not_or_intro (disjoint_left.1 hd (hi t ht).1) (hi t ht).2

/-- Sliding `δ₁` over `δ₂` gives the same curve as sliding `δ₂` over `δ₁` along the arc run
backwards. -/
theorem isHandleslideAlong_symm (h : IsHandleslideAlong avoid δ₁ δ₂ a δ₁') :
    IsHandleslideAlong avoid δ₂ δ₁ (a ∘ unitInterval.symm) δ₁' := by
  obtain ⟨h₁, h₂, h₃, ha, h0, h1, P, hP, hd, he, ht⟩ := h
  refine ⟨h₂, h₁, h₃, ha.comp unitInterval.symmHomeomorph.isEmbedding, by simpa using h1,
    by simpa using h0, P, hP, hd, he.trans (insert_comm _ _ _), fun t h => ?_⟩
  rw [union_comm (range δ₂)]
  exact ht _ ⟨by simpa using unitInterval.symm_lt_symm.2 h.2,
    by simpa using unitInterval.symm_lt_symm.2 h.1⟩

/-- An embedding of surfaces carries handleslides to handleslides. -/
theorem isHandleslideAlong_map {S' : Type*} [TopologicalSpace S'] {f : S → S'} (hf : IsEmbedding f)
    (h : IsHandleslideAlong avoid δ₁ δ₂ a δ₁') :
    IsHandleslideAlong (f '' avoid) (f ∘ δ₁) (f ∘ δ₂) (f ∘ a) (f ∘ δ₁') := by
  obtain ⟨h₁, h₂, h₃, ha, h0, h1, P, hP, hd, he, ht⟩ := h
  refine ⟨hf.comp h₁, hf.comp h₂, hf.comp h₃, hf.comp ha, ?_, ?_, ⟨f ∘ P, hf.continuous.comp
    P.continuous⟩, hf.comp hP, ?_, ?_, fun t h => ?_⟩
  all_goals simp only [range_comp, Function.comp_apply, ContinuousMap.coe_mk]
  · exact mem_image_of_mem f h0
  · exact mem_image_of_mem f h1
  · exact disjoint_image_of_injective hf.injective hd
  · have := congrArg (image (image f)) he
    simpa only [image_insert_eq, image_singleton, image_image] using this
  · rw [← image_union, ← image_union, ← image_sdiff hf.injective]
    exact mem_image_of_mem f (ht t h)

end Diagram

/-- Homology classes off `avoid`: the degrees of a map to the circle along the three curves add up
to zero for suitable signs. -/
theorem exists_units_degree (h : IsHandleslideAlong avoid δ₁ δ₂ a δ₁')
    {φ : S → Circle} (hφ : ContinuousOn φ avoidᶜ) {a₁ a₂ a₃ : C(Circle, Circle)}
    (h₁ : ∀ u, a₁ u = φ (δ₁ u)) (h₂ : ∀ u, a₂ u = φ (δ₂ u)) (h₃ : ∀ u, a₃ u = φ (δ₁' u)) :
    ∃ ε₁ ε₂ ε₃ : ℤˣ,
      ε₁ * Circle.degree a₁ + ε₂ * Circle.degree a₂ + ε₃ * Circle.degree a₃ = 0 := by
  have hd := (isHandleslideAlong_disjoint h).2.1
  obtain ⟨e₁, e₂, e₃, -, -, -, P, hP, ha, he, -⟩ := h
  have hs : IsCircleHandleslide univ avoid ![δ₂, δ₁] ![δ₂, δ₁'] := by
    refine ⟨0, 1, by decide, fun l hl => ?_, P, hP, ?_, fun l h0 h1 => ?_,
      he.trans (insert_comm _ _ _)⟩
    · fin_cases l
      · rfl
      · exact absurd rfl hl
    · exact subset_sdiff.2 ⟨subset_univ _, ha⟩
    · fin_cases l
      · exact absurd rfl h0
      · exact absurd rfl h1
  obtain ⟨i, j, hij, hl, hdeg⟩ := hs.exists_units_degree
    (fun l => by fin_cases l <;> assumption) (fun l => by fin_cases l <;> assumption)
    (φ := φ) (by rwa [← compl_eq_univ_sdiff])
  have hj : j = 1 := by
    by_contra hj
    have h1 : range δ₁' = range δ₁ := hl 1 (Ne.symm hj)
    rw [h1] at hd
    exact (range_nonempty δ₁).ne_empty (disjoint_self.1 hd)
  subst hj
  obtain rfl : i = 0 := by
    fin_cases i
    · rfl
    · exact absurd rfl hij
  obtain ⟨ε₂, ε₁, ε₃, h⟩ := hdeg a₂ a₁ a₃ h₂ h₁ h₃
  exact ⟨ε₁, ε₂, ε₃, by rw [← h]; ring⟩

/-! ### Examples in the plane -/

/-- The circle of radius `r` about the point `c` of the plane. -/
noncomputable def circ (c : ℂ) (r : ℝ) (u : Circle) : ℂ := c + r * u

theorem isEmbedding_circ (c : ℂ) {r : ℝ} (hr : r ≠ 0) : IsEmbedding (circ c r) := by
  have hc : Continuous (circ c r) := by unfold circ; fun_prop
  refine (hc.isClosedEmbedding fun u v h => ?_).isEmbedding
  exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) (add_left_cancel h))

theorem range_circ (c : ℂ) {r : ℝ} (hr : 0 < r) : range (circ c r) = {z | ‖z - c‖ = r} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    simp [circ, abs_of_pos hr, Circle.norm_coe]
  · intro hz
    have h0 : z - c ≠ 0 := norm_ne_zero_iff.1 (by rw [show ‖z - c‖ = r from hz]; exact hr.ne')
    refine ⟨Circle.direction (z - c) h0, ?_⟩
    have h1 : (Circle.direction (z - c) h0 : ℂ) = (z - c) / ‖z - c‖ := Circle.coe_direction _ _
    rw [circ, h1, show ‖z - c‖ = r from hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
    ring

/-- In the plane without the points `0` and `1`, the circle of radius `1 / 4` about `0` slides over
the one about `1`, along the segment between them, to the circle of radius `3` about `0`. -/
theorem isHandleslideAlong_plane :
    IsHandleslideAlong {0, 1} (circ 0 (1 / 4)) (circ 1 (1 / 4)) (fun t => (1 / 4 + t / 2 : ℝ))
      (circ 0 3) := by
  have hn (x : ℝ) : ‖(x : ℂ)‖ = |x| := Complex.norm_real x
  have hn' (x : ℝ) : ‖(x : ℂ) - 1‖ = |x - 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hn]
  have himage {r : ℝ} (c : ℂ) (hr : 0 < r) (h : ∀ z : ℂ, ‖z - c‖ = r → z ∈ discWithHoles 2) :
      Subtype.val '' {z : discWithHoles 2 | ‖(z : ℂ) - c‖ = r} = range (circ c r) := by
    rw [range_circ c hr]
    exact Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz) fun z hz => ⟨⟨z, h z hz⟩, hz, rfl⟩
  have m3 := himage 0 (r := 3) (by norm_num) fun z hz => by
    rw [sub_zero] at hz
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    exact mem_discWithHoles_two_iff.2 ⟨hz.le, by linarith, by linarith⟩
  have m0 := himage 0 (r := 1 / 4) (by norm_num) fun z hz => by
    rw [sub_zero] at hz
    have := norm_sub_norm_le 1 z
    rw [norm_one, norm_sub_rev] at this
    exact mem_discWithHoles_two_iff.2 ⟨by linarith, hz.ge, by linarith⟩
  have m1 := himage 1 (r := 1 / 4) (by norm_num) fun z hz => by
    have h1 := norm_sub_norm_le 1 (1 - z)
    have h2 := norm_add_le (z - 1) 1
    rw [norm_one, norm_sub_rev 1 z, sub_sub_cancel] at h1
    rw [norm_one, sub_add_cancel] at h2
    exact mem_discWithHoles_two_iff.2 ⟨by linarith, by linarith, hz.ge⟩
  simp only [sub_zero] at m3 m0
  have hinj : Continuous fun t : unitInterval => ((1 / 4 + t / 2 : ℝ) : ℂ) := by fun_prop
  refine ⟨isEmbedding_circ _ (by norm_num), isEmbedding_circ _ (by norm_num),
    isEmbedding_circ _ (by norm_num), (hinj.isClosedEmbedding fun s t hst => ?_).isEmbedding,
    ?_, ?_, ⟨Subtype.val, continuous_subtype_val⟩, IsEmbedding.subtypeVal, ?_, ?_, fun t ht => ?_⟩
  · have := Complex.ofReal_injective hst
    exact Subtype.ext (by linarith)
  · rw [range_circ _ (by norm_num), mem_ofPred_eq, sub_zero, hn]
    norm_num
  · rw [range_circ _ (by norm_num), mem_ofPred_eq, hn']
    norm_num
  · rw [disjoint_insert_right, disjoint_singleton_right]
    constructor <;> rintro ⟨z, hz⟩ <;> have h := mem_discWithHoles_two_iff.1 z.2 <;>
      change (z : ℂ) = _ at hz <;> rw [hz] at h <;> norm_num at h
  · rw [← m3, ← m0, ← m1]
    ext X
    simp only [mem_insert_iff, mem_singleton_iff, ContinuousMap.coe_mk]
    tauto
  · obtain ⟨h0, h1⟩ : (0 : ℝ) < t ∧ (t : ℝ) < 1 := ht
    have e0 : |(1 / 4 + t / 2 : ℝ)| = 1 / 4 + t / 2 := abs_of_pos (by linarith)
    have e1 : |(1 / 4 + t / 2 : ℝ) - 1| = 3 / 4 - t / 2 := by
      rw [abs_of_neg (by linarith)]
      ring
    refine ⟨⟨⟨((1 / 4 + t / 2 : ℝ) : ℂ), mem_discWithHoles_two_iff.2 ?_⟩, rfl⟩, ?_⟩
    · rw [hn, hn', e0, e1]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [range_circ _ (by norm_num), range_circ _ (by norm_num), range_circ _ (by norm_num)]
      simp only [mem_union, mem_ofPred_eq, sub_zero, hn, hn', e0, e1, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;> linarith

/-- The same circles do not slide to the circle of radius `3` along an arc that crosses it. -/
theorem not_isHandleslideAlong_crossing : ¬ IsHandleslideAlong {0, 1} (circ 0 (1 / 4))
    (circ 1 (1 / 4)) (fun t => (1 / 4 + t / 2 : ℝ) + (16 * t * (1 - t) : ℝ) * Complex.I)
    (circ 0 3) := by
  intro h
  let f : ℝ → ℂ := fun t => (1 / 4 + t / 2 : ℝ) + (16 * t * (1 - t) : ℝ) * Complex.I
  have hf : Continuous fun t => ‖f t‖ := by fun_prop
  have h0 : ‖f 0‖ < 3 := by norm_num [f]
  have h1 : 3 < ‖f (1 / 2)‖ := by
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    norm_num [f]
  obtain ⟨t, ht, h3⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) hf.continuousOn
    ⟨h0, h1⟩
  have ht1 : t < 1 := ht.2.trans (by norm_num)
  refine isHandleslideAlong_interior h (t := ⟨t, ht.1.le, ht1.le⟩) ⟨ht.1, ht1⟩ (Or.inr (Or.inr ?_))
  rw [range_circ 0 (by norm_num)]
  simpa [f] using h3

/-- The circles of radii `1 / 4`, `1 / 2` and `3` about `0` are no example: off the point `0` they
bound no pair of pants, since each of them goes once around `0`. -/
theorem not_isHandleslideAlong (a : unitInterval → ℂ) :
    ¬ IsHandleslideAlong {0} (circ 0 (1 / 4)) (circ 0 (1 / 2)) a (circ 0 3) := by
  intro h
  let φ : ℂ → Circle := fun z => if hz : z = 0 then 1 else Circle.direction z hz
  have hφ : ContinuousOn φ {0}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Circle.continuous_direction continuous_subtype_val fun z => z.2).congr fun z => ?_
    exact (dif_neg z.2).symm
  have hc {r : ℝ} (hr : 0 < r) (u : Circle) : ContinuousMap.id Circle u = φ (circ 0 r u) := by
    have h1 : circ 0 r u = (r : ℂ) * (u : ℂ) := zero_add _
    have h0 : circ 0 r u ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u)
    exact ((dif_neg h0).trans (Circle.direction_eq_of_eq_mul h0 hr h1)).symm
  obtain ⟨ε₁, ε₂, ε₃, he⟩ := exists_units_degree h hφ (hc (by norm_num)) (hc (by norm_num))
    (hc (by norm_num))
  rw [Circle.degree_id] at he
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₃ with rfl | rfl <;> norm_num at he

/-- A map of the circle whose values are the directions of the points `c + r * u`, for a circle that
does not go around `0`, has degree zero. -/
theorem degree_eq_zero {f : C(Circle, Circle)} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hc : r < ‖c‖)
    (hf : ∀ (u : Circle) (h : c + r * u ≠ 0), f u = Circle.direction (c + r * u) h) :
    Circle.degree f = 0 := by
  have hne (p : unitInterval × Circle) : c + (p.1 : ℝ) * (r * p.2) ≠ 0 := by
    intro h
    have h1 : ‖c‖ = p.1 * r := by
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, norm_mul, Circle.norm_coe,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr,
        abs_of_nonneg p.1.2.1, mul_one]
    nlinarith [p.1.2.2]
  have hcont : Continuous fun p : unitInterval × Circle =>
      c + ((p.1 : ℝ) : ℂ) * (r * (p.2 : ℂ)) := by fun_prop
  have h0 : c ≠ 0 := by simpa using hne (0, 1)
  rw [← Circle.degree_const (Circle.direction c h0)]
  refine (Circle.degree_eq_of_homotopic ⟨⟨⟨_, Circle.continuous_direction hcont hne⟩, fun u => ?_,
    fun u => ?_⟩⟩).symm
  · simp
  · simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul]
    exact (hf u _).symm

/-- A map of the circle whose values are the directions of the points `c + r * u`, for a circle that
goes around `0`, has degree one. -/
theorem degree_eq_one {f : C(Circle, Circle)} {c : ℂ} {r : ℝ} (hc : ‖c‖ < r)
    (hf : ∀ (u : Circle) (h : c + r * u ≠ 0), f u = Circle.direction (c + r * u) h) :
    Circle.degree f = 1 := by
  have hr : 0 < r := (norm_nonneg c).trans_lt hc
  have hne (p : unitInterval × Circle) : (p.1 : ℝ) * c + r * p.2 ≠ 0 := by
    intro h
    have h1 : r = p.1 * ‖c‖ := by
      have h2 := congrArg norm (eq_neg_of_add_eq_zero_right h)
      rwa [norm_neg, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_of_nonneg p.1.2.1, mul_one] at h2
    nlinarith [p.1.2.2, norm_nonneg c]
  have hcont : Continuous fun p : unitInterval × Circle => ((p.1 : ℝ) : ℂ) * c + r * (p.2 : ℂ) := by
    fun_prop
  rw [← Circle.degree_id]
  refine (Circle.degree_eq_of_homotopic ⟨⟨⟨_, Circle.continuous_direction hcont hne⟩, fun u => ?_,
    fun u => ?_⟩⟩).symm
  · exact Circle.direction_eq_of_eq_mul (hne (0, u)) hr (by simp)
  · simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul]
    exact (hf u _).symm

/-- If the point `2` has to be avoided, the circles of radius `1 / 4` about `0` and `1` do not slide
to the circle of radius `3` about `0`, which has this point inside. -/
theorem not_isHandleslideAlong_two (a : unitInterval → ℂ) :
    ¬ IsHandleslideAlong {2} (circ 0 (1 / 4)) (circ 1 (1 / 4)) a (circ 0 3) := by
  intro h
  let φ : ℂ → Circle := fun z => if hz : z - 2 = 0 then 1 else Circle.direction (z - 2) hz
  have h2 (z : ℂ) (hz : z ∈ ({2} : Set ℂ)ᶜ) : z - 2 ≠ 0 := sub_ne_zero.2 hz
  have hφ : ContinuousOn φ {2}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Circle.continuous_direction (continuous_subtype_val.sub continuous_const)
      fun z : ({2} : Set ℂ)ᶜ.Elem => h2 z z.2).congr fun z => ?_
    exact (dif_neg (h2 z z.2)).symm
  have hc (c : ℂ) (r : ℝ) (hr : 0 < r) (hcr : ‖c - 2‖ ≠ r) : ∃ f : C(Circle, Circle),
      (∀ u, f u = φ (circ c r u)) ∧
        ∀ (u : Circle) (h : c - 2 + r * u ≠ 0), f u = Circle.direction (c - 2 + r * u) h := by
    have hne (u : Circle) : c - 2 + r * u ≠ 0 := by
      intro h0
      refine hcr ?_
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_mul, Circle.norm_coe, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, mul_one]
    refine ⟨⟨_, Circle.continuous_direction (by fun_prop) hne⟩, fun u => ?_, fun u h => rfl⟩
    have he : circ c r u - 2 = c - 2 + r * u := by unfold circ; ring
    have hne' : circ c r u - 2 ≠ 0 := he ▸ hne u
    show _ = dite _ _ _
    rw [dif_neg hne']
    show Circle.direction (c - 2 + r * u) (hne u) = Circle.direction (circ c r u - 2) hne'
    simp only [he]
  obtain ⟨f₁, e₁, d₁⟩ := hc 0 (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨f₂, e₂, d₂⟩ := hc 1 (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨f₃, e₃, d₃⟩ := hc 0 3 (by norm_num) (by norm_num)
  obtain ⟨ε₁, ε₂, ε₃, he⟩ := exists_units_degree h hφ e₁ e₂ e₃
  rw [degree_eq_zero (by norm_num) (by norm_num) d₁, degree_eq_zero (by norm_num) (by norm_num) d₂,
    degree_eq_one (by norm_num) d₃] at he
  rcases Int.units_eq_one_or ε₃ with rfl | rfl <;> norm_num at he

end HandleslideAlongSanity

end Published3.Heegaard
