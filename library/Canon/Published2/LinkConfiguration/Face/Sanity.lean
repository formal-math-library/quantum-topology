/-
Tests for the faces of the compactified configuration space of a Jacobi diagram on a link.
-/
import Canon.Lemmas.Knot.SingularKnotCircle
import Canon.Manifold.ConfigurationExtension
import Canon.Published2.LinkConfiguration.Blowup.Sanity
import Canon.Published2.LinkConfiguration.Chord.Sanity
import Canon.Published2.LinkConfiguration.Face

/-!
# Tests for `Canon.Published2.LinkConfiguration.Face`

The legs in the label of a face follow each other on one component; the two ends of a chord between
different components are not a label.  On a link the labels are exactly the sets of vertices for
which there are points of the face.  A point of a face is a limit of configurations whose vertices
in `A` run together as the microscopic configuration says, and a point of the compactification which
is not a configuration; it is also a point of a stratum of the compactified configurations of all
the vertices in space.  The face of the two ends of a chord on one component consists of two copies
of the component.
-/

namespace Published2.LinkConfiguration.FaceSanity

open Jacobi Jacobi.Diagram Jacobi.Compactification LinkIntegral Set Filter
open scoped Manifold Topology

section General

variable {S : Type} {D : TangleDiagram S} {γ : S → ℝ → EuclideanSpace ℝ (Fin 3)}
  {A : Finset (D.V ⊕ D.L)} {x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))}
  {u : D.V ⊕ D.L → EuclideanSpace ℝ (Fin 3)}

/-- Property: at a face at least two vertices run together. -/
theorem two_le_card (h : IsFacePoint D γ A x u) : 2 ≤ A.card := by
  by_contra hA
  have h1 := h.norm_eq_one
  have h0 : ∀ a ∈ A, u a = 0 := fun a ha => by
    have hs := h.sum_eq_zero
    rwa [Finset.sum_eq_single_of_mem a ha fun b hb hba =>
      absurd (Finset.card_le_one.1 (by omega) b hb a ha) hba] at hs
  rw [Finset.sum_eq_zero fun a ha => by rw [h0 a ha]; simp] at h1
  exact zero_ne_one h1

/-- Property: a point of the face of `A` is a point of the stratum of the family `{A}` in the
compactified configurations of all the vertices in space. -/
theorem isStratumPoint (h : IsFacePoint D γ A x u) {k : ℕ} (e : D.V ⊕ D.L ≃ Fin k) :
    Manifold.IsStratumPoint {A.map e.toEmbedding} (vertexPoint D γ x ∘ e.symm)
      fun _ => u ∘ e.symm := by
  have hA : ∀ i, i ∈ A.map e.toEmbedding ↔ e.symm i ∈ A := fun i => by simp
  refine ⟨?_, ?_, fun i j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using two_le_card h
  · simp
  · simp only [Function.comp_apply, h.eq_iff, e.symm.injective.eq_iff, Finset.mem_singleton,
      exists_eq_left, hA]
  · rintro ⟨T, hT⟩ i hi
    obtain rfl := Finset.mem_singleton.1 hT
    exact h.eq_zero _ fun h' => hi ((hA i).2 h')
  · rintro ⟨T, hT⟩
    obtain rfl := Finset.mem_singleton.1 hT
    simpa [Finset.sum_map] using h.sum_eq_zero
  · rintro ⟨T, hT⟩
    obtain rfl := Finset.mem_singleton.1 hT
    simpa [Finset.sum_map] using h.norm_eq_one
  · rintro ⟨T, hT⟩ T' hT' hlt
    obtain rfl := Finset.mem_singleton.1 hT
    obtain rfl := Finset.mem_singleton.1 hT'
    exact absurd hlt (ssubset_irrefl _)
  · rintro ⟨T, hT⟩ i hi j hj he
    obtain rfl := Finset.mem_singleton.1 hT
    exact Or.inl (e.symm.injective (h.injOn ((hA i).1 hi) ((hA j).1 hj) he))

/-! ### Labels of faces -/

/-- Not an example: the ends of a chord on two different components do not run together. -/
theorem not_isFaceLabel_chord [DecidableEq S] {i j : S} (hij : i ≠ j)
    (A : Finset ((chord i j).V ⊕ (chord i j).L)) : ¬ IsFaceLabel (chord i j) A := by
  rintro ⟨hA, s, w, w', hrot, hmem⟩
  have hs : ∀ l, Sum.inr l ∈ A → (chord i j).site l = s := fun l hl =>
    (chord i j).site_eq_of_mem (hrot.mem_iff.1 (List.mem_append_left _ ((hmem l).1 hl)))
  have h2 : ∀ a b : Fin 2, a ≠ b → a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by decide
  obtain ⟨v | a, ha, v | b, hb, hab⟩ := Finset.one_lt_card.1 hA
  · exact (v : Empty).elim
  · exact (v : Empty).elim
  · exact (v : Empty).elim
  · rcases h2 a b fun e => hab (congrArg Sum.inr e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hij ((ChordSanity.site_chord i j).1.symm.trans
        ((hs _ ha).trans ((hs _ hb).symm.trans (ChordSanity.site_chord i j).2)))
    · exact hij ((ChordSanity.site_chord i j).1.symm.trans
        ((hs _ hb).trans ((hs _ ha).symm.trans (ChordSanity.site_chord i j).2)))

/-- Example: two legs that follow each other are the label of a face, also across the point where
the list of the legs starts. -/
theorem isFaceLabel_of_legs [DecidableEq D.V] [DecidableEq D.L] {s : S} {a b c d : D.L}
    (h : D.legs s = [a, b, c, d]) :
    IsFaceLabel D {Sum.inr a, Sum.inr b} ∧ IsFaceLabel D {Sum.inr d, Sum.inr a} := by
  have hn := D.legs_nodup s
  rw [h] at hn
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  refine ⟨⟨?_, s, [a, b], [c, d], h ▸ List.IsRotated.refl _, fun l => by simp⟩,
    ⟨?_, s, [d, a], [b, c], h ▸ ⟨1, rfl⟩, fun l => by simp⟩⟩
  · rw [Finset.card_pair (by simpa using hn.1.1)]
  · rw [Finset.card_pair (by simpa using Ne.symm hn.1.2.2.1)]

/-- Not an example: two legs with other legs on both sides between them do not run together. -/
theorem not_isFaceLabel_of_legs [DecidableEq D.V] [DecidableEq D.L] {s : S} {a b c d : D.L}
    (h : D.legs s = [a, b, c, d]) : ¬ IsFaceLabel D {Sum.inr a, Sum.inr c} := by
  rintro ⟨-, s', w, w', hrot, hmem⟩
  have hn := D.legs_nodup s
  have hss : s' = s := (D.site_eq_of_mem (hrot.mem_iff.1 (List.mem_append_left _
    ((hmem a).1 (by simp))))).symm.trans (D.site_eq_of_mem (by simp [h]))
  rw [hss, h, ← List.mem_cyclicPermutations_iff] at hrot
  rw [h] at hn
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hmem
  have ha := (hmem a).1 (Or.inl rfl)
  have hc := (hmem c).1 (Or.inr rfl)
  rcases w with _ | ⟨x, _ | ⟨y, w⟩⟩
  · simp at ha
  · simp only [List.mem_singleton] at ha hc
    exact hn.1.2.1 (ha.trans hc.symm)
  · have hx := (hmem x).2 (by simp)
    have hy := (hmem y).2 (by simp)
    have hxy : x = a ∧ y = b ∨ x = b ∧ y = c ∨ x = c ∧ y = d ∨ x = d ∧ y = a := by
      simp [List.cyclicPermutations] at hrot
      tauto
    grind

end General

/-! ### Links -/

variable {m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {D : TangleDiagram (Fin m)}
  {A : Finset (D.V ⊕ D.L)} {x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))}
  {u : D.V ⊕ D.L → EuclideanSpace ℝ (Fin 3)}

/-- The speeds of the vertices in `A` near a point of the face: a common translation makes those of
the legs point along the link. -/
theorem exists_speed (h : IsFacePoint D L A x u) :
    ∃ (w : EuclideanSpace ℝ (Fin 3)) (c : D.L → ℝ), (∀ l, 0 ≤ c l) ∧
      (∀ l, Sum.inr l ∉ A → c l = 0) ∧
      (∀ l, Sum.inr l ∈ A → u (Sum.inr l) - w = c l • deriv (L (D.site l)) (x.1 l)) ∧
      ∀ s, ∃ r : List D.L, r.IsRotated (D.legs s) ∧
        r.Pairwise fun a b => x.1 a < x.1 b ∨ x.1 a = x.1 b ∧ c a < c b := by
  classical
  have hpos : ∀ a b : D.L, Sum.inr a ∈ A → Sum.inr b ∈ A → D.site a = D.site b ∧ x.1 a = x.1 b :=
    fun a b ha hb => BlowupSanity.eq_of_link L (h.mem_Ico a) (h.mem_Ico b)
      ((h.eq_iff (Sum.inr a) (Sum.inr b)).2 (Or.inr ⟨ha, hb⟩))
  -- legs with one parameter on one component are in `A`
  have horder : ∀ s, ∃ r : List D.L, r.IsRotated (D.legs s) ∧ r.Pairwise fun a b =>
      x.1 a < x.1 b ∨ x.1 a = x.1 b ∧ Sum.inr a ∈ A ∧ Sum.inr b ∈ A ∧ D.site a = s ∧
        ∃ c : ℝ, 0 < c ∧ u (Sum.inr b) - u (Sum.inr a) = c • deriv (L s) (x.1 a) := fun s => by
    obtain ⟨r, hr, hp⟩ := h.order s
    refine ⟨r, hr, (hp.and (hr.nodup_iff.2 (D.legs_nodup s))).imp_of_mem fun {a b} ha hb hab => ?_⟩
    have hsa := D.site_eq_of_mem (hr.mem_iff.1 ha)
    have hsb := D.site_eq_of_mem (hr.mem_iff.1 hb)
    refine hab.1.1.lt_or_eq.imp_right fun he => ?_
    have hv : vertexPoint D L x (Sum.inr a) = vertexPoint D L x (Sum.inr b) := by
      simp only [vertexPoint, Sum.elim_inr, hsa, hsb, he]
    obtain ⟨hA, hB⟩ := ((h.eq_iff _ _).1 hv).resolve_left fun e => hab.2 (Sum.inr_injective e)
    exact ⟨he, hA, hB, hsa, hab.1.2 hA hB⟩
  by_cases hleg : ∃ l, Sum.inr l ∈ A
  · obtain ⟨l₁, hl₁⟩ := hleg
    set τ := deriv (L (D.site l₁)) (x.1 l₁) with hτ
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => inner ℝ τ v / ‖τ‖ ^ 2
    have hφ : ∀ {a b : D.L} {c : ℝ}, a ≠ b → Sum.inr a ∈ A → Sum.inr b ∈ A →
        u (Sum.inr b) - u (Sum.inr a) = c • τ → φ (u (Sum.inr b)) - φ (u (Sum.inr a)) = c := by
      intro a b c hab ha hb e
      have hne : τ ≠ 0 := fun h0 => hab (Sum.inr_injective (h.injOn ha hb
        (sub_eq_zero.1 (by rw [e, h0, smul_zero])).symm))
      have h2 : ‖τ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
      show inner ℝ τ _ / ‖τ‖ ^ 2 - inner ℝ τ _ / ‖τ‖ ^ 2 = c
      rw [← sub_div, ← inner_sub_right, e, inner_smul_right, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ h2]
    have hτ' : ∀ {a : D.L}, Sum.inr a ∈ A → deriv (L (D.site l₁)) (x.1 a) = τ := fun ha => by
      rw [(hpos _ l₁ ha hl₁).2]
    have hline : ∀ a b : D.L, Sum.inr a ∈ A → Sum.inr b ∈ A →
        ∃ c : ℝ, u (Sum.inr b) - u (Sum.inr a) = c • τ := by
      intro a b ha hb
      obtain ⟨r, hr, hp⟩ := horder (D.site l₁)
      have hmem : ∀ {a : D.L}, Sum.inr a ∈ A → a ∈ r := fun {a} ha =>
        hr.mem_iff.2 ((hpos a l₁ ha hl₁).1 ▸ D.mem_legs_site a)
      let R : D.L → D.L → Prop := fun a b => Sum.inr a ∈ A → Sum.inr b ∈ A →
        ∃ c : ℝ, u (Sum.inr b) - u (Sum.inr a) = c • τ
      have hsymm : Std.Symm R := ⟨fun a b H hb ha => by
        obtain ⟨c, hc⟩ := H ha hb
        exact ⟨-c, by rw [neg_smul, ← hc, neg_sub]⟩⟩
      have hR : r.Pairwise R := hp.imp fun {a b} hab ha hb => by
        obtain ⟨-, -, -, -, c, -, hc⟩ := hab.resolve_left fun hlt => hlt.ne (hpos a b ha hb).2
        exact ⟨c, by rw [hc, hτ' ha]⟩
      exact hR.forall_of_forall (fun a _ _ _ => ⟨0, by simp⟩) (hmem ha) (hmem hb) ha hb
    obtain ⟨l₀, hl₀, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun l : D.L => Sum.inr l ∈ A) (fun l => φ (u (Sum.inr l)))
      ⟨l₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl₁⟩⟩
    replace hl₀ := (Finset.mem_filter.1 hl₀).2
    refine ⟨u (Sum.inr l₀), fun l => if Sum.inr l ∈ A then
      φ (u (Sum.inr l)) - φ (u (Sum.inr l₀)) else 0, fun l => ?_, fun l hl => if_neg hl,
      fun l hl => ?_, fun s => ?_⟩
    · dsimp only
      split_ifs with hl
      · exact sub_nonneg.2 (hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩))
      · exact le_rfl
    · dsimp only
      rw [if_pos hl, (hpos l l₁ hl hl₁).1, hτ' hl]
      rcases eq_or_ne l₀ l with rfl | hne
      · simp
      · obtain ⟨c, hc⟩ := hline l₀ l hl₀ hl
        rw [hc, hφ hne hl₀ hl hc]
    · obtain ⟨r, hr, hp⟩ := horder s
      refine ⟨r, hr, (hp.and (hr.nodup_iff.2 (D.legs_nodup s))).imp fun {a b} hab =>
        hab.1.imp_right ?_⟩
      rintro ⟨he, ha, hb, rfl, c, hc, hu⟩
      refine ⟨he, ?_⟩
      dsimp only
      rw [if_pos ha, if_pos hb, ← sub_pos, sub_sub_sub_cancel_right]
      rw [(hpos a l₁ ha hl₁).1, hτ' ha] at hu
      rwa [hφ hab.2 ha hb hu]
  · refine ⟨0, 0, fun _ => le_rfl, fun _ _ => rfl, fun l hl => absurd ⟨l, hl⟩ hleg, fun s => ?_⟩
    obtain ⟨r, hr, hp⟩ := horder s
    exact ⟨r, hr, hp.imp fun hab => hab.imp_right fun H => absurd ⟨_, H.2.1⟩ hleg⟩

/-- A list in the order of the values of `f` is cut by a number into three parts. -/
theorem filter_append_filter {α : Type*} (f : α → ℝ) (t : ℝ) {r : List α}
    (h : r.Pairwise fun a b => f a ≤ f b) :
    r.filter (f · < t) ++ (r.filter (f · = t) ++ r.filter (t < f ·)) = r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [List.pairwise_cons] at h
    have ih := ih h.2
    rcases lt_trichotomy (f a) t with ha | ha | ha
    · simpa [ha, ha.ne, ha.not_gt] using ih
    · have h1 : r.filter (f · < t) = [] := List.filter_eq_nil_iff.2 fun b hb => by
        simpa [ha] using h.1 b hb
      rw [h1] at ih
      simpa [ha, h1] using ih
    · have h1 : r.filter (f · < t) = [] := List.filter_eq_nil_iff.2 fun b hb => by
        simpa using ha.le.trans (h.1 b hb)
      have h2 : r.filter (f · = t) = [] := List.filter_eq_nil_iff.2 fun b hb => by
        simpa using (ha.trans_le (h.1 b hb)).ne'
      rw [h1, h2] at ih
      simpa [ha.ne', ha.not_gt, ha, h1, h2] using ih

/-- Property: on a link the vertices that run together are the label of a face. -/
theorem isFaceLabel (h : IsFacePoint D L A x u) : IsFaceLabel D A := by
  refine ⟨two_le_card h, ?_⟩
  by_cases hleg : ∃ l, Sum.inr l ∈ A
  · obtain ⟨l₀, hl₀⟩ := hleg
    obtain ⟨r, hr, hp⟩ := h.order (D.site l₀)
    refine ⟨D.site l₀, r.filter (x.1 · = x.1 l₀),
      r.filter (x.1 l₀ < x.1 ·) ++ r.filter (x.1 · < x.1 l₀), ?_, fun l => ?_⟩
    · rw [← List.append_assoc]
      refine List.isRotated_append.trans ?_
      rwa [filter_append_filter x.1 (x.1 l₀) (hp.imp And.left)]
    · rw [List.mem_filter, decide_eq_true_iff]
      constructor
      · intro hl
        obtain ⟨h1, h2⟩ := BlowupSanity.eq_of_link L (h.mem_Ico l) (h.mem_Ico l₀)
          ((h.eq_iff (Sum.inr l) (Sum.inr l₀)).2 (Or.inr ⟨hl, hl₀⟩))
        exact ⟨hr.mem_iff.2 (h1 ▸ D.mem_legs_site l), h2⟩
      · rintro ⟨hl, ht⟩
        have hv : vertexPoint D L x (Sum.inr l) = vertexPoint D L x (Sum.inr l₀) := by
          simp only [vertexPoint, Sum.elim_inr, D.site_eq_of_mem (hr.mem_iff.1 hl), ht]
        rcases (h.eq_iff _ _).1 hv with e | e
        · rwa [e]
        · exact e.1
  · obtain ⟨l⟩ : Nonempty D.L := by
      obtain ⟨a, -⟩ := Finset.card_pos.1 (two_pos.trans_le (two_le_card h))
      rcases a with v | l
      · exact ⟨(D.linked_leg v).choose⟩
      · exact ⟨l⟩
    exact ⟨D.site l, [], D.legs (D.site l), List.IsRotated.refl _, fun l => by
      simpa using fun hl => hleg ⟨l, hl⟩⟩

/-- Property: a point of a face is a limit of configurations, and the differences of the microscopic
configuration are the limits of those of the vertices in `A`, divided by the scale. -/
theorem exists_tendsto (h : IsFacePoint D L A x u) :
    ∃ y : ℝ → (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3)),
      (∀ᶠ ε in 𝓝[>] 0, y ε ∈ configurationSpace D L) ∧ Tendsto y (𝓝[>] 0) (𝓝 x) ∧
      ∀ a ∈ A, ∀ b ∈ A, Tendsto
        (fun ε : ℝ => ε⁻¹ • (vertexPoint D L (y ε) a - vertexPoint D L (y ε) b)) (𝓝[>] 0)
        (𝓝 (u a - u b)) := by
  classical
  obtain ⟨w, c, hc, hc0, hcu, horder⟩ := exists_speed h
  let y : ℝ → (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3)) := fun ε =>
    (fun l => x.1 l + ε * c l,
      fun v => x.2 v + ε • if Sum.inl v ∈ A then u (Sum.inl v) - w else 0)
  have hy : Continuous y := by fun_prop
  have hy0 : y 0 = x := by simp [y]
  have hdiff : ∀ s t, HasDerivAt (L s) (deriv (L s) t) t := fun s t =>
    (((L.contMDiff s).contDiff.differentiable (by simp)) t).hasDerivAt
  have hder : ∀ a, HasDerivAt (fun ε => vertexPoint D L (y ε) a) (if a ∈ A then u a - w else 0)
      0 := by
    rintro (v | l)
    · exact (((hasDerivAt_id (0 : ℝ)).smul_const
        (if Sum.inl v ∈ A then u (Sum.inl v) - w else 0)).const_add (x.2 v)).congr_deriv
          (one_smul ℝ _)
    · have h1 : HasDerivAt (fun ε : ℝ => x.1 l + ε * c l) (c l) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c l)).const_add (x.1 l)
      have h2 : HasDerivAt (L (D.site l)) (deriv (L (D.site l)) (x.1 l)) (x.1 l + 0 * c l) := by
        rw [zero_mul, add_zero]
        exact hdiff _ _
      refine (h2.scomp (0 : ℝ) h1).congr_deriv ?_
      split_ifs with hl
      · exact (hcu l hl).symm
      · rw [hc0 l hl, zero_smul]
  have hpos : ∀ a, Tendsto (fun ε => vertexPoint D L (y ε) a) (𝓝[>] 0)
      (𝓝 (vertexPoint D L x a)) := fun a => by
    have := (hder a).continuousAt.tendsto
    rw [hy0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hslope : ∀ a ∈ A, ∀ b ∈ A, Tendsto
      (fun ε : ℝ => ε⁻¹ • (vertexPoint D L (y ε) a - vertexPoint D L (y ε) b)) (𝓝[>] 0)
      (𝓝 (u a - u b)) := by
    intro a ha b hb
    have h1 := ((hder a).sub (hder b)).tendsto_slope_zero_right
    rw [if_pos ha, if_pos hb, sub_sub_sub_cancel_right] at h1
    refine h1.congr fun ε => ?_
    have he : vertexPoint D L x a = vertexPoint D L x b := (h.eq_iff a b).2 (Or.inr ⟨ha, hb⟩)
    simp only [Pi.sub_apply, hy0, he, sub_self, sub_zero, zero_add]
  refine ⟨y, ?_, (hy0 ▸ hy.tendsto 0).mono_left nhdsWithin_le_nhds, hslope⟩
  have hinj : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b, a ≠ b →
      vertexPoint D L (y ε) a ≠ vertexPoint D L (y ε) b := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun ε h => absurd hab h
    by_cases hA : a ∈ A ∧ b ∈ A
    · have hne : u a - u b ≠ 0 := sub_ne_zero.2 fun e => hab (h.injOn hA.1 hA.2 e)
      filter_upwards [(hslope a hA.1 b hA.2).eventually_ne hne] with ε hε _ he
      exact hε (by rw [he, sub_self, smul_zero])
    · have hne : vertexPoint D L x a ≠ vertexPoint D L x b := fun e =>
        ((h.eq_iff a b).1 e).elim hab hA
      filter_upwards [((hpos a).sub (hpos b)).eventually_ne (sub_ne_zero.2 hne)] with ε hε _
      exact sub_ne_zero.1 hε
  have hleg : ∀ l, Tendsto (fun ε => (y ε).1 l) (𝓝[>] 0) (𝓝 (x.1 l)) := fun l => by
    have : Continuous fun ε => (y ε).1 l := by fun_prop
    simpa [y] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ l, (y ε).1 l ∈ Ico 0 (2 * Real.pi) := by
    refine eventually_all.2 fun l => ?_
    filter_upwards [(hleg l).eventually_lt_const (h.mem_Ico l).2, self_mem_nhdsWithin] with ε h1 h2
    exact ⟨add_nonneg (h.mem_Ico l).1 (mul_nonneg (le_of_lt h2) (hc l)), h1⟩
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b, (x.1 a < x.1 b ∨ x.1 a = x.1 b ∧ c a < c b) →
      (y ε).1 a < (y ε).1 b := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hab : x.1 a < x.1 b
    · filter_upwards [(hleg a).eventually_lt (hleg b) hab] with ε hε _
      exact hε
    · filter_upwards [self_mem_nhdsWithin] with ε hε H
      obtain ⟨h1, h2⟩ := H.resolve_left hab
      show x.1 a + ε * c a < x.1 b + ε * c b
      rw [h1]
      exact add_lt_add_right (mul_lt_mul_of_pos_left h2 hε) _
  filter_upwards [hinj, hmem, hlt] with ε h1 h2 h3
  refine ⟨h2, fun s => ?_, fun a b hab => by_contra fun hne => h1 a b hne hab⟩
  obtain ⟨r, hr, hp⟩ := horder s
  exact ⟨r, hr, hp.imp fun {a b} hab => h3 a b hab⟩

/-- Quotients of differences along two curves through one point under a smooth map. -/
theorem tendsto_smul_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : E → F} {σ' : E →L[ℝ] F} {p v : E}
    (hσ : HasStrictFDerivAt σ σ' p) {f g : ℝ → E} (hf : Tendsto f (𝓝[>] 0) (𝓝 p))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 p))
    (hfg : Tendsto (fun ε : ℝ => ε⁻¹ • (f ε - g ε)) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun ε : ℝ => ε⁻¹ • (σ (f ε) - σ (g ε))) (𝓝[>] 0) (𝓝 (σ' v)) := by
  have h1 := hσ.isLittleO.comp_tendsto (hf.prodMk_nhds hg)
  have h2 : (fun ε => f ε - g ε) =O[𝓝[>] 0] fun ε : ℝ => ε := by
    have h3 := (Asymptotics.isBigO_refl (fun ε : ℝ => ε) (𝓝[>] 0)).smul (hfg.isBigO_one ℝ)
    simp only [smul_eq_mul, mul_one] at h3
    refine h3.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact smul_inv_smul₀ (ne_of_gt hε) _
  have h3 := (h1.trans_isBigO h2).tendsto_inv_smul_nhds_zero
  have h4 := h3.add ((σ'.continuous.tendsto v).comp hfg)
  rw [zero_add] at h4
  refine h4.congr fun ε => ?_
  simp only [Function.comp_apply, map_smul, ← smul_add, sub_add_cancel]

/-- Property: a point of a face is a point of the compactification which no configuration gives.
Its record at `A` is the unit vector of the microscopic configuration, carried to the sphere. -/
theorem exists_mem_compactification (h : IsFacePoint D L A x u) :
    ∃ z ∈ compactification D L, z ∉ blowupMap D L '' configurationSpace D L ∧
      (∀ a, z.1 (some a) = Knot.stereoInv (vertexPoint D L x a)) ∧
      z.2 (A.map .some) = diagonalDirection (A.map .some) fun a => a.elim 0 fun a =>
        fderiv ℝ (fun p => (Knot.stereoInv p : EuclideanSpace ℝ (Fin 4))) (vertexPoint D L x a)
          (u a) := by
  classical
  obtain ⟨y, hy, hyx, hslope⟩ := exists_tendsto h
  obtain ⟨a₀, ha₀, a₁, ha₁, ha⟩ := Finset.one_lt_card.1 (two_le_card h)
  -- a limit along an ultrafilter
  let F := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hF : (F : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨z, hz, hzF⟩ := BlowupSanity.isCompact_compactification.ultrafilter_le_nhds
    (F.map fun ε => blowupMap D L (y ε)) (le_principal_iff.2 (hF (hy.mono fun ε hε =>
      subset_closure (mem_image_of_mem (blowupMap D L) hε))))
  replace hzF : Tendsto (fun ε => blowupMap D L (y ε)) F (𝓝 z) := hzF
  set σ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun p => Knot.stereoInv p
  have hσ : ∀ p, HasStrictFDerivAt σ (fderiv ℝ σ p) p := fun p =>
    (Knot.contDiff_coe_stereoInv.contDiffAt).hasStrictFDerivAt (by simp)
  have hpos : ∀ a, Tendsto (fun ε => vertexPoint D L (y ε) a) (𝓝[>] 0)
      (𝓝 (vertexPoint D L x a)) := by
    rintro (v | l)
    · exact ((continuous_apply v).tendsto _).comp ((continuous_snd.tendsto _).comp hyx)
    · exact ((L.contMDiff _).continuous.tendsto _).comp
        (((continuous_apply l).tendsto _).comp ((continuous_fst.tendsto _).comp hyx))
  have hz1 : ∀ a, z.1 (some a) = σ (vertexPoint D L x a) := fun a =>
    tendsto_nhds_unique (((continuous_apply (some a)).tendsto _).comp
      ((continuous_fst.tendsto _).comp hzF))
      (((hσ _).continuousAt.tendsto.comp (hpos a)).mono_left hF)
  refine ⟨z, hz, ?_, hz1, ?_⟩
  · rintro ⟨c, hc, rfl⟩
    have hv : ∀ a, vertexPoint D L c a = vertexPoint D L x a := fun a =>
      Knot.stereoInv_injective (Subtype.ext (hz1 a))
    exact ha (hc.2.2 (by rw [hv, hv]; exact (h.eq_iff a₀ a₁).2 (Or.inr ⟨ha₀, ha₁⟩)))
  · have hP : ∀ a ∈ A, vertexPoint D L x a = vertexPoint D L x a₀ := fun a ha' =>
      (h.eq_iff a a₀).2 (Or.inr ⟨ha', ha₀⟩)
    let q : ℝ → Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4) := fun ε a => a.elim 0 fun a =>
      if a ∈ A then ε⁻¹ • (σ (vertexPoint D L (y ε) a) - σ (vertexPoint D L (y ε) a₀)) else 0
    let q₀ : Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4) := fun a => a.elim 0 fun a =>
      if a ∈ A then fderiv ℝ σ (vertexPoint D L x a₀) (u a - u a₀) else 0
    have hq : Tendsto q (𝓝[>] 0) (𝓝 q₀) := by
      refine tendsto_pi_nhds.2 fun a => ?_
      rcases a with _ | a
      · exact tendsto_const_nhds
      by_cases ha' : a ∈ A
      · simp only [q, q₀, Option.elim_some, if_pos ha']
        exact tendsto_smul_sub (hσ _) (hP a ha' ▸ hpos a) (hpos a₀) (hslope a ha' a₀ ha₀)
      · simp only [q, q₀, Option.elim_some, if_neg ha']
        exact tendsto_const_nhds
    have hmem : ∀ {i : Option (D.V ⊕ D.L)}, i ∈ A.map .some → ∃ a ∈ A, i = some a := fun hi => by
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 hi
      exact ⟨a, ha', rfl⟩
    have hne : ∃ i ∈ A.map .some, ∃ j ∈ A.map .some, q₀ i ≠ q₀ j := by
      refine ⟨some a₀, Finset.mem_map_of_mem _ ha₀, some a₁, Finset.mem_map_of_mem _ ha₁, ?_⟩
      simp only [q₀, Option.elim_some, if_pos ha₀, if_pos ha₁]
      refine fun e => ha (h.injOn ha₀ ha₁ ?_)
      exact sub_left_injective (Knot.fderiv_coe_stereoInv_injective _ e)
    have hlim : Tendsto (fun ε => (blowupMap D L (y ε)).2 (A.map .some)) F
        (𝓝 (direction (A.map .some) q₀)) := by
      refine (((contDiffAt_direction hne).continuousAt.tendsto.comp hq).mono_left hF).congr' ?_
      filter_upwards [hF self_mem_nhdsWithin] with ε hε
      refine ((diagonalDirection_eq _ _).trans (direction_eq_of_sub (r := ε) hε ?_)).symm
      intro i hi j hj
      obtain ⟨a, ha', rfl⟩ := hmem hi
      obtain ⟨b, hb', rfl⟩ := hmem hj
      simp only [q, Option.elim_some, if_pos ha', if_pos hb']
      rw [← smul_sub, sub_sub_sub_cancel_right, smul_inv_smul₀ (ne_of_gt hε)]
    rw [tendsto_nhds_unique (((continuous_apply (A.map .some)).tendsto _).comp
      ((continuous_snd.tendsto _).comp hzF)) hlim, diagonalDirection_eq]
    refine (direction_eq_of_sub one_pos fun i hi j hj => ?_).symm
    obtain ⟨a, ha', rfl⟩ := hmem hi
    obtain ⟨b, hb', rfl⟩ := hmem hj
    simp only [q₀, Option.elim_some, if_pos ha', if_pos hb']
    rw [hP a ha', hP b hb', one_smul, ← map_sub, ← map_sub, sub_sub_sub_cancel_right]

/-- Numbers in an open period for the entries of a list, in their order. -/
theorem exists_increasing {α : Type*} {w : List α} (hw : w.Nodup) :
    ∃ t : α → ℝ, (∀ a, t a ∈ Ioo 0 (2 * Real.pi)) ∧ (∀ a ∈ w, ∀ b ∈ w, t a = t b → a = b) ∧
      w.Pairwise fun a b => t a < t b := by
  classical
  have hlen : (0 : ℝ) < w.length + 2 := by positivity
  refine ⟨fun a => 2 * Real.pi * ((w.idxOf a + 1) / (w.length + 2)), fun a => ⟨by positivity, ?_⟩,
    fun a ha b hb h => ?_, List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_⟩
  · have : (w.idxOf a : ℝ) ≤ w.length := Nat.cast_le.2 List.idxOf_le_length
    exact mul_lt_of_lt_one_right Real.two_pi_pos ((div_lt_one hlen).2 (by linarith))
  · have h1 := mul_left_cancel₀ Real.two_pi_pos.ne' h
    rwa [div_left_inj' hlen.ne', add_left_inj, Nat.cast_inj, List.idxOf_inj ha] at h1
  · simp only [hw.idxOf_getElem]
    gcongr

/-- Distinct points off a finite set. -/
theorem exists_injective_notMem (V : Type*) [Finite V] {E : Type*} [Infinite E] {Q : Set E}
    (hQ : Q.Finite) : ∃ g : V → E, Function.Injective g ∧ ∀ v, g v ∉ Q := by
  have : Infinite ↥Qᶜ := hQ.infinite_compl.to_subtype
  let e : V ↪ ↥Qᶜ := (Finite.equivFin V).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding ↥Qᶜ))
  exact ⟨fun v => e v, Subtype.val_injective.comp e.injective, fun v => (e v).2⟩

/-- Property: every label of a face belongs to a point of a face. -/
theorem exists_isFacePoint (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (h : IsFaceLabel D A) : ∃ x u, IsFacePoint D L A x u := by
  classical
  obtain ⟨hA, s, w, w', hrot, hmem⟩ := h
  -- the legs of every component in an order that starts with those in `A`
  let W : Fin m → List D.L := fun i => if i = s then w ++ w' else D.legs i
  have hW : ∀ i, (W i).IsRotated (D.legs i) := fun i => by
    by_cases hi : i = s
    · subst hi
      simpa [W] using hrot
    · simp only [W, if_neg hi]
      exact List.IsRotated.refl _
  choose t ht0 htinj htlt using fun i => exists_increasing ((hW i).nodup_iff.2 (D.legs_nodup i))
  have hWs : W s = w ++ w' := if_pos rfl
  have hsite : ∀ l ∈ w, D.site l = s := fun l hl =>
    D.site_eq_of_mem (hrot.mem_iff.1 (List.mem_append_left _ hl))
  -- the points: the vertices in `A` are at `P`, the others are distinct
  let p : D.L → ℝ := fun l => if l ∈ w then 0 else t (D.site l) l
  have hp0 : ∀ l ∈ w, p l = 0 := fun l hl => if_pos hl
  have hp1 : ∀ l ∉ w, p l = t (D.site l) l := fun l hl => if_neg hl
  have hp : ∀ l, p l ∈ Ico 0 (2 * Real.pi) := fun l => by
    by_cases hl : l ∈ w
    · rw [hp0 l hl]
      exact ⟨le_rfl, Real.two_pi_pos⟩
    · rw [hp1 l hl]
      exact Ioo_subset_Ico_self (ht0 _ _)
  let q : D.L → EuclideanSpace ℝ (Fin 3) := fun l => L (D.site l) (p l)
  obtain ⟨P, hP⟩ : ∃ P, ∀ l, q l = P ↔ l ∈ w := by
    by_cases hw : w = []
    · obtain ⟨g, -, hg⟩ := exists_injective_notMem Unit (finite_range q)
      exact ⟨g (), fun l => by simpa [hw] using fun e => hg () ⟨l, e⟩⟩
    · refine ⟨L s 0, fun l => ⟨fun e => by_contra fun hl => ?_, fun hl => ?_⟩⟩
      · have := (BlowupSanity.eq_of_link L (hp l) ⟨le_rfl, Real.two_pi_pos⟩ e).2
        rw [hp1 l hl] at this
        exact (ht0 _ _).1.ne' this
      · simp only [q, hsite l hl, hp0 l hl]
  obtain ⟨f, hf, hfQ⟩ := exists_injective_notMem D.V ((finite_range q).insert P)
  let x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3)) :=
    (p, fun v => if Sum.inl v ∈ A then P else f v)
  have hxA : ∀ a, vertexPoint D L x a = P ↔ a ∈ A := by
    rintro (v | l)
    · by_cases hv : Sum.inl v ∈ A
      · simp [vertexPoint, x, hv]
      · simpa [vertexPoint, x, hv] using fun e => hfQ v (Or.inl e)
    · exact (hP l).trans (hmem l).symm
  have hxinj : ∀ a b, a ∉ A → b ∉ A → vertexPoint D L x a = vertexPoint D L x b → a = b := by
    rintro (v | a) (v' | b) ha hb e
    · simp only [vertexPoint, x, Sum.elim_inl, if_neg ha, if_neg hb] at e
      rw [hf e]
    · simp only [vertexPoint, x, Sum.elim_inl, Sum.elim_inr, if_neg ha] at e
      exact absurd (Or.inr ⟨b, e.symm⟩) (hfQ v)
    · simp only [vertexPoint, x, Sum.elim_inl, Sum.elim_inr, if_neg hb] at e
      exact absurd (Or.inr ⟨a, e⟩) (hfQ v')
    · obtain ⟨h1, h2⟩ := BlowupSanity.eq_of_link L (hp a) (hp b) e
      rw [hp1 a fun h => ha ((hmem a).2 h), hp1 b fun h => hb ((hmem b).2 h), ← h1] at h2
      exact congrArg Sum.inr (htinj _ a ((hW _).mem_iff.2 (D.mem_legs_site a)) b
        ((hW _).mem_iff.2 (h1 ▸ D.mem_legs_site b)) h2)
  -- the microscopic configuration
  set τ := deriv (L s) 0 with hτ
  have hτ0 : τ ≠ 0 := (Knot.mfderiv_ne_zero_iff_deriv_ne_zero (L s) 0).1 (L.mfderiv_ne_zero s 0)
  obtain ⟨g, hg, hgQ⟩ := exists_injective_notMem D.V (finite_range fun l => t s l • τ)
  let u₀ : D.V ⊕ D.L → EuclideanSpace ℝ (Fin 3) := Sum.elim g fun l => t s l • τ
  have hwW : ∀ l ∈ w, l ∈ W s := fun l hl => hWs ▸ List.mem_append_left _ hl
  have hu₀ : ∀ a ∈ A, ∀ b ∈ A, u₀ a = u₀ b → a = b := by
    rintro (v | a) ha (v' | b) hb e
    · exact congrArg Sum.inl (hg e)
    · exact absurd ⟨b, e.symm⟩ (hgQ v)
    · exact absurd ⟨a, e⟩ (hgQ v')
    · exact congrArg Sum.inr (htinj s a (hwW a ((hmem a).1 ha)) b (hwW b ((hmem b).1 hb))
        (smul_left_injective ℝ hτ0 e))
  obtain ⟨a₀, ha₀, a₁, ha₁, ha⟩ := Finset.one_lt_card.1 hA
  have hne : ∃ a ∈ A, ∃ b ∈ A, u₀ a ≠ u₀ b :=
    ⟨a₀, ha₀, a₁, ha₁, fun e => ha (hu₀ a₀ ha₀ a₁ ha₁ e)⟩
  have hs := inv_pos.2 (spread_pos hne)
  refine ⟨x, direction A u₀, hp, fun a b => ⟨fun e => ?_, ?_⟩,
    fun a ha => direction_of_not_mem _ ha, (isNormalised_direction hne).1,
    (isNormalised_direction hne).2, fun a ha b hb e => ?_, fun i => ⟨W i, hW i, ?_⟩⟩
  · by_cases ha : a ∈ A
    · exact Or.inr ⟨ha, (hxA b).1 (e ▸ (hxA a).2 ha)⟩
    · exact Or.inl (hxinj a b ha (fun hb => ha ((hxA a).1 (e.trans ((hxA b).2 hb)))) e)
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · rw [(hxA a).2 ha, (hxA b).2 hb]
  · have h0 := direction_sub (x := u₀) ha hb
    rw [e, sub_self, eq_comm, smul_eq_zero, sub_eq_zero] at h0
    exact hu₀ a ha b hb (h0.resolve_left hs.ne')
  · refine (htlt i).imp_of_mem fun {a b} ha hb hab => ?_
    have hai := D.site_eq_of_mem ((hW i).mem_iff.1 ha)
    have hbi := D.site_eq_of_mem ((hW i).mem_iff.1 hb)
    by_cases hbw : b ∈ w
    · obtain rfl : i = s := hbi.symm.trans (hsite b hbw)
      have haw : a ∈ w := by
        refine (List.mem_append.1 (hWs ▸ ha)).resolve_right fun ha' => ?_
        exact lt_asymm hab ((List.pairwise_append.1 (hWs ▸ htlt i)).2.2 b hbw a ha')
      refine ⟨((hp0 a haw).trans (hp0 b hbw).symm).le,
        fun ha' hb' => ⟨_, mul_pos hs (sub_pos.2 hab), ?_⟩⟩
      rw [direction_sub hb' ha', mul_smul, sub_smul]
      show _ = _ • (_ • deriv (L i) (p a) - _ • deriv (L i) (p a))
      rw [hp0 a haw]
      rfl
    · refine ⟨?_, fun _ hb' => absurd ((hmem b).1 hb') hbw⟩
      show p a ≤ p b
      by_cases haw : a ∈ w
      · rw [hp0 a haw]
        exact (hp b).1
      · rw [hp1 a haw, hp1 b hbw, hai, hbi]
        exact hab.le

/-- Property: the labels of faces are the sets of vertices that do run together on a link. -/
theorem isFaceLabel_iff (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    IsFaceLabel D A ↔ ∃ x u, IsFacePoint D L A x u :=
  ⟨exists_isFacePoint L, fun ⟨_, _, h⟩ => isFaceLabel h⟩

/-- The rotations of a list of two entries. -/
theorem eq_of_isRotated_pair {α : Type*} {a b : α} {r : List α} (h : r.IsRotated [a, b]) :
    r = [a, b] ∨ r = [b, a] := by
  simpa [List.cyclicPermutations] using List.mem_cyclicPermutations_iff.2 h

/-- Value: at the face of both ends of a chord on one component the ends have one point, and the
chord has the direction of the tangent of the link or the opposite one.  So the face consists of two
copies of the component. -/
theorem isFacePoint_chord {i : Fin m}
    {x : ((chord i i).L → ℝ) × ((chord i i).V → EuclideanSpace ℝ (Fin 3))}
    {u : (chord i i).V ⊕ (chord i i).L → EuclideanSpace ℝ (Fin 3)} :
    IsFacePoint (chord i i) L Finset.univ x u ↔
      x.1 (0 : Fin 2) ∈ Ico 0 (2 * Real.pi) ∧ x.1 (1 : Fin 2) = x.1 (0 : Fin 2) ∧
        u (Sum.inr (0 : Fin 2)) = -u (Sum.inr (1 : Fin 2)) ∧
        ∃ c : ℝ, u (Sum.inr (1 : Fin 2)) = c • deriv (L i) (x.1 (0 : Fin 2)) ∧
          2 * (c * ‖deriv (L i) (x.1 (0 : Fin 2))‖) ^ 2 = 1 := by
  have hV : IsEmpty (chord i i).V := inferInstanceAs (IsEmpty Empty)
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : (chord i i).V ⊕ (chord i i).L → M),
      ∑ a, f a = f (Sum.inr (0 : Fin 2)) + f (Sum.inr (1 : Fin 2)) := fun f => by
    rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    exact Fin.sum_univ_two fun l : Fin 2 => f (Sum.inr l)
  have hlegs : (chord i i).legs i = [(0 : Fin 2), (1 : Fin 2)] := by
    show (if i = i then [0] else []) ++ (if i = i then [1] else []) = _
    rw [if_pos rfl, if_pos rfl]
    rfl
  constructor
  · intro h
    have hv := (h.eq_iff (Sum.inr (1 : Fin 2)) (Sum.inr (0 : Fin 2))).2
      (Or.inr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    have hx := (BlowupSanity.eq_of_link L (h.mem_Ico (1 : Fin 2)) (h.mem_Ico (0 : Fin 2)) hv).2
    have hu := h.sum_eq_zero
    rw [hsum, add_eq_zero_iff_eq_neg] at hu
    have hn := h.norm_eq_one
    rw [hsum, hu, norm_neg] at hn
    refine ⟨h.mem_Ico (0 : Fin 2), hx, hu, ?_⟩
    have key : ∀ c : ℝ, u (Sum.inr (1 : Fin 2)) - u (Sum.inr (0 : Fin 2)) =
        c • deriv (L i) (x.1 (0 : Fin 2)) →
        ∃ c : ℝ, u (Sum.inr (1 : Fin 2)) = c • deriv (L i) (x.1 (0 : Fin 2)) ∧
          2 * (c * ‖deriv (L i) (x.1 (0 : Fin 2))‖) ^ 2 = 1 := by
      intro c hc
      have h1 : u (Sum.inr (1 : Fin 2)) = (2⁻¹ * c) • deriv (L i) (x.1 (0 : Fin 2)) := by
        rw [mul_smul, ← hc, hu, sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
      refine ⟨2⁻¹ * c, h1, ?_⟩
      rw [h1, norm_smul, ← two_mul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_pow] at hn
      exact hn
    obtain ⟨r, hr, hp⟩ := h.order i
    rcases eq_of_isRotated_pair (α := (chord i i).L) (a := (0 : Fin 2)) (b := (1 : Fin 2))
      (hlegs ▸ hr) with rfl | rfl
    · obtain ⟨c, -, hc⟩ := ((List.pairwise_pair.1 hp).2 (Finset.mem_univ _) (Finset.mem_univ _))
      exact key c hc
    · obtain ⟨c, -, hc⟩ := ((List.pairwise_pair.1 hp).2 (Finset.mem_univ _) (Finset.mem_univ _))
      exact key (-c) (by rw [neg_smul, ← hx, ← hc, neg_sub])
  · rintro ⟨h0, h1, hu, c, hc, hn⟩
    have hx : ∀ l, x.1 l = x.1 (0 : Fin 2) := fun l => by
      change Fin 2 at l
      fin_cases l
      · rfl
      · exact h1
    have hsite : ∀ l, (chord i i).site l = i := fun l => by
      change Fin 2 at l
      fin_cases l
      · exact (ChordSanity.site_chord i i).1
      · exact (ChordSanity.site_chord i i).2
    have hv : ∀ a, vertexPoint (chord i i) L x a = L i (x.1 (0 : Fin 2)) := by
      rintro (v | l)
      · exact hV.elim v
      · simp only [vertexPoint, Sum.elim_inr, hsite, hx l]
    have hnorm : 2 * ‖u (Sum.inr (1 : Fin 2))‖ ^ 2 = 1 := by
      rw [hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_pow, hn]
    have h2 : u (Sum.inr (1 : Fin 2)) - u (Sum.inr (0 : Fin 2)) =
        (2 * c) • deriv (L i) (x.1 (0 : Fin 2)) := by
      rw [hu, sub_neg_eq_add, ← two_smul ℝ, hc, mul_smul]
    refine ⟨fun l => by rw [hx]; exact h0, fun a b => ?_, fun a ha => absurd (Finset.mem_univ a) ha,
      ?_, ?_, ?_, fun s => ?_⟩
    · simp [hv]
    · rw [hsum, hu, neg_add_cancel]
    · rw [hsum, hu, norm_neg, ← two_mul, hnorm]
    · have hne : u (Sum.inr (0 : Fin 2)) ≠ u (Sum.inr (1 : Fin 2)) := fun e => by
        rw [hu, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at e
        rw [e.resolve_left two_ne_zero, norm_zero] at hnorm
        norm_num at hnorm
      rintro (v | a) - (w | b) - e
      · exact hV.elim v
      · exact hV.elim v
      · exact hV.elim w
      · change Fin 2 at a b
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd e hne
        · exact absurd e hne.symm
        · rfl
    · by_cases hs : s = i
      · subst hs
        have hc0 : c ≠ 0 := fun h => by
          rw [h] at hn
          norm_num at hn
        rcases hc0.lt_or_gt with hneg | hpos
        · refine ⟨[(1 : Fin 2), (0 : Fin 2)], hlegs ▸ ⟨1, rfl⟩, List.pairwise_pair.2
            ⟨h1.le, fun _ _ => ⟨-(2 * c), by linarith, ?_⟩⟩⟩
          rw [h1, neg_smul, ← h2, neg_sub]
        · exact ⟨[(0 : Fin 2), (1 : Fin 2)], hlegs ▸ List.IsRotated.refl _, List.pairwise_pair.2
            ⟨h1.ge, fun _ _ => ⟨2 * c, by linarith, h2⟩⟩⟩
      · have h0 : (chord i i).legs s = [] := by
          show (if s = i then [0] else []) ++ (if s = i then [1] else []) = _
          rw [if_neg hs, if_neg hs]
          rfl
        exact ⟨[], h0 ▸ List.IsRotated.refl _, List.Pairwise.nil⟩

end Published2.LinkConfiguration.FaceSanity
