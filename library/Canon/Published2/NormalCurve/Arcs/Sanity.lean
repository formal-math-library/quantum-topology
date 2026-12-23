/-
Tests for normal arcs on a triangulated surface.
-/
import Canon.Published2.NormalCurve.Arcs
import Canon.Lemmas.Links2.NormalArc.Ends
import Canon.Lemmas.Links2.NormalCurve.LevelSystem
import Canon.Lemmas.Links2.NormalCurve.TorusArcs

/-!
# Tests for normal arcs

* A piece of a normal multicurve between two edges is a normal arc.  The normal arcs are the smooth
  arcs which are properly embedded in a triangle, with their ends on two different sides: those
  which run along a normal arc of the triangle in the topological sense.
* On the once-punctured torus with its two faces every parallel of the meridian consists of two
  normal arcs, one in each face.  The arcs of finitely many parallels form a system, and as they are
  straight in the faces they are a pattern of chords.
* No normal arcs: an arc with a stop, with a kink or with a loop, and a closed curve which crosses
  an edge.  No systems: a single arc with two different ends, and a list with repetitions.
* In a pattern of chords every end is glued to exactly one other end.
-/

namespace Published2.NormalCurve.ArcsSanity

open scoped Manifold ContDiff Topology
open Set Real Surface

attribute [local instance] finrank_real_complex_fact'

section General

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S] {F E ι : Type*}
  {T : IdealTriangulation S F E}

/-- **The pieces of a normal multicurve**: a passage of a curve of the multicurve through a face,
from an edge to the next one, is a normal arc. -/
theorem isFaceArc_of_isNormalSystem [ChartedSpace H S] {γ : ι → ℝ → S} (h : IsNormalSystem I T γ)
    (i : ι) {f : F} {k l : Fin 3} {a b : ℝ} {η : ℝ → idealTriangle} (hab : a < b)
    (hη : ContinuousOn η (Icc a b)) (hf : ∀ t ∈ Icc a b, T.faceMap f (η t) = γ i t)
    (hpos : ∀ t ∈ Ioo a b, ∀ i, 0 < (η t : Fin 3 → ℝ) i) (ha : (η a : Fin 3 → ℝ) (k + 2) = 0)
    (hb : (η b : Fin 3 → ℝ) (l + 2) = 0) : IsFaceArc I T f fun t => γ i (a + (b - a) * t) := by
  have hu : ∀ t, HasDerivAt (fun t : ℝ => a + (b - a) * t) (b - a) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (b - a)).const_add a
  have hb' := sub_pos.2 hab
  have hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => γ i (a + (b - a) * t) :=
    (h.contMDiff i).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, a + (b - a) * t ∈ Icc a b := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hmaps' : ∀ t ∈ Ioo (0 : ℝ) 1, a + (b - a) * t ∈ Ioo a b := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨hs.contMDiffOn, fun t ht h0 => ?_, fun s hs t ht hst => ?_, k, l,
    fun t => η (a + (b - a) * t), ?_, hη.comp (by fun_prop) hmaps, fun t ht => hf _ (hmaps t ht),
    fun t ht => hpos _ (hmaps' t ht), by simpa using ha, by simpa using hb⟩
  · rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
      (hs.mdifferentiable (by simp) t)] at h0
    exact (smul_ne_zero hb'.ne' (h.velocity_ne_zero i (a + (b - a) * t)))
      ((velocity_comp ((h.contMDiff i).mdifferentiable (by simp) _) (hu t)).symm.trans h0)
  · obtain ⟨-, n, hn⟩ := h.eq_of_apply_eq i i _ _ hst
    have hs' := hmaps' s hs
    have ht' := hmaps' t ht
    -- a curve which comes back to a point inside the face has met an edge
    have key : ∀ x ∈ Ioo a b, γ i x ≠ γ i a := fun x hx hxa => by
      rw [← hf x (Ioo_subset_Icc_self hx), ← hf a (left_mem_Icc.2 hab.le)] at hxa
      exact (hpos x hx (k + 2)).ne'
        ((T.eq_of_faceMap_eq_of_pos (hpos x hx) hxa).2 ▸ ha)
    have hper : ∀ m : ℤ, γ i (a + m) = γ i a := fun m => by
      simpa using (h.periodic i).int_mul m a
    have hn0 : n = 0 := by
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with h1 | h1
      · have h2 : (n : ℝ) < 0 := by exact_mod_cast h1
        refine key (a + (-n : ℤ)) ?_ (hper _)
        push_cast
        exact ⟨by linarith, by linarith [hs'.2, ht'.1]⟩
      · have h2 : (0 : ℝ) < n := by exact_mod_cast h1
        exact key (a + n) ⟨by linarith, by linarith [hs'.1, ht'.2]⟩ (hper n)
    rw [hn0, Int.cast_zero, add_zero] at hn
    nlinarith
  · rintro rfl
    exact h.hasNoReturn i f k a b η ⟨hab, hη, hf, hpos, ha, hb⟩

/-- **Properly embedded arcs**: a normal arc is an interval embedded in the triangle, which meets
the sides in its two ends only, and these lie on different sides. -/
theorem isFaceArc_iff [ChartedSpace H S] {f : F} {α : ℝ → S} :
    IsFaceArc I T f α ↔ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ α (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I α (Icc 0 1) t (1 : ℝ) ≠ 0) ∧
      ∃ η : Icc (0 : ℝ) 1 → idealTriangle, Topology.IsEmbedding η ∧
        (∀ t, T.faceMap f (η t) = α t) ∧
        (∀ t, (∃ i, (η t : Fin 3 → ℝ) i = 0) ↔ t = 0 ∨ t = 1) ∧
        ∀ i, (η 0 : Fin 3 → ℝ) i = 0 → (η 1 : Fin 3 → ℝ) i ≠ 0 := by
  have h3 : ∀ i : Fin 3, i + 1 + 2 = i := by decide
  have hIoo : ∀ t : Icc (0 : ℝ) 1, ¬(t = 0 ∨ t = 1) → (t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨lt_of_le_of_ne t.2.1 fun h => ht (.inl (Subtype.ext h.symm)),
      lt_of_le_of_ne t.2.2 fun h => ht (.inr (Subtype.ext h))⟩
  constructor
  · intro h
    obtain ⟨k, l, η, hkl, hη, hf, hpos, h0, h1⟩ := h.exists_passage
    have hends : ∀ t : Icc (0 : ℝ) 1, (∃ i, (η t : Fin 3 → ℝ) i = 0) ↔ t = 0 ∨ t = 1 := by
      refine fun t => ⟨fun ⟨i, hi⟩ => ?_, ?_⟩
      · by_contra ht
        exact (hpos t (hIoo t ht) i).ne' hi
      · rintro (rfl | rfl)
        exacts [⟨_, h0⟩, ⟨_, h1⟩]
    have hside : ∀ i, (η 0 : Fin 3 → ℝ) i = 0 → (η 1 : Fin 3 → ℝ) i ≠ 0 := fun i hi hi' =>
      hkl ((side_unique (η 0).2 h0 (j := k) (k := i + 1) ((h3 i).symm ▸ hi)).trans
        (side_unique (η 1).2 (j := i + 1) (k := l) ((h3 i).symm ▸ hi') h1))
    have hne : η 0 ≠ η 1 := fun h01 => hside _ h0 (h01 ▸ h0)
    refine ⟨h.contMDiffOn, h.velocity_ne_zero, fun t => η t, (Continuous.isClosedEmbedding
      (continuousOn_iff_continuous_domRestrict.1 hη) fun s t hst => ?_).isEmbedding,
      fun t => hf t t.2, hends, hside⟩
    have hst : η s = η t := hst
    by_cases hs : s = 0 ∨ s = 1
    · have ht := (hends t).1 (hst ▸ (hends s).2 hs)
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      exacts [rfl, absurd hst hne, absurd hst.symm hne, rfl]
    · have ht : ¬(t = 0 ∨ t = 1) := fun ht => hs ((hends s).1 (hst ▸ (hends t).2 ht))
      exact Subtype.ext (h.injOn (hIoo s hs) (hIoo t ht) (by rw [← hf s s.2, hst, hf t t.2]))
  · rintro ⟨hs, hv, η, hη, hf, hends, hside⟩
    have hpos : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ i, 0 < (η t : Fin 3 → ℝ) i := by
      refine fun t ht i => lt_of_le_of_ne ((η t).2.1.1 i) fun hi => ?_
      rcases (hends t).1 ⟨i, hi.symm⟩ with rfl | rfl
      exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
    obtain ⟨i, hi⟩ := (hends 0).2 (.inl rfl)
    obtain ⟨j, hj⟩ := (hends 1).2 (.inr rfl)
    refine ⟨hs, hv, fun s hs t ht hst => ?_, i + 1, j + 1, IccExtend zero_le_one η, fun h => ?_,
      hη.continuous.Icc_extend'.continuousOn, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
    · have h := (T.eq_of_faceMap_eq_of_pos (hpos ⟨s, Ioo_subset_Icc_self hs⟩ hs)
        ((hf _).trans (hst.trans (hf ⟨t, Ioo_subset_Icc_self ht⟩).symm))).2
      exact congrArg Subtype.val (hη.injective h)
    · exact hside i hi (add_right_cancel h ▸ hj)
    · rw [IccExtend_of_mem _ _ ht, hf]
    · rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht)]
      exact hpos _ ht
    · rw [IccExtend_left, h3]
      exact hi
    · rw [IccExtend_right, h3]
      exact hj

/-- **Normal arcs of a triangle**: the smooth normal arcs in a face are those which run once along a
normal arc of the triangle in the topological sense. -/
theorem isFaceArc_iff_isNormalArc [ChartedSpace H S] {f : F} {α : ℝ → S} :
    IsFaceArc I T f α ↔ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ α (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I α (Icc 0 1) t (1 : ℝ) ≠ 0) ∧
      ∃ η : Icc (0 : ℝ) 1 → idealTriangle, Topology.IsEmbedding η ∧
        (∀ t, T.faceMap f (η t) = α t) ∧
        NormalArc.IsNormalArc (range fun t => toSimplex (η t)) := by
  rw [isFaceArc_iff]
  refine and_congr_right' (and_congr_right' (exists_congr fun η => and_congr_right fun hη =>
    and_congr_right' ?_))
  have hs : Topology.IsEmbedding toSimplex :=
    .of_comp continuous_toSimplex continuous_subtype_val .subtypeVal
  have h3 : ∀ i : Fin 3, i + 1 + 2 = i := by decide
  have hu : ∀ t {i k : Fin 3}, (η t : Fin 3 → ℝ) i = 0 → ((η t : Fin 3 → ℝ) k = 0 ↔ k = i) :=
    fun t i k hi => ⟨fun hk => add_right_cancel (side_unique (η t).2 (j := k + 1) (k := i + 1)
      ((h3 k).symm ▸ hk) ((h3 i).symm ▸ hi)), fun h => h ▸ hi⟩
  refine Iff.trans ?_ (NormalArc.isNormalArc_range_iff (hs.comp hη)).symm
  refine and_congr_right fun hends => ⟨fun hside => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (hends 0).2 (.inl rfl)
    obtain ⟨j, hj⟩ := (hends 1).2 (.inr rfl)
    exact ⟨i, j, fun h => hside i hi (h ▸ hj), fun k => hu 0 hi, fun k => hu 1 hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩ k hk hk'
    exact hij (((hi k).1 hk).symm.trans ((hj k).1 hk'))

/-- A simple closed curve does not fit into an arc. -/
theorem not_range_subset_image [T2Space S] {γ α : ℝ → S} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (hs : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k)
    (hα : ContinuousOn α (Icc 0 1)) (hi : InjOn α (Icc 0 1)) : ¬range γ ⊆ α '' Icc 0 1 := by
  intro h
  choose u hu hu' using fun t => h (mem_range_self t)
  have he : Topology.IsEmbedding ((Icc (0 : ℝ) 1).domRestrict α) :=
    (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hα)
      (injOn_iff_injective.1 hi)).isEmbedding
  have hc : Continuous u := by
    have : Continuous fun t => (⟨u t, hu t⟩ : Icc (0 : ℝ) 1) := by
      rw [he.continuous_iff]
      convert hγ using 1
      exact funext hu'
    exact continuous_subtype_val.comp this
  have h01 : u 1 = u 0 := hi (hu 1) (hu 0) (by rw [hu', hu']; simpa using hp 0)
  have hinj : ∀ s t, u s = u t → ∃ k : ℤ, t = s + k := fun s t hst =>
    hs s t (by rw [← hu', ← hu', hst])
  have hmid : ∀ x y : ℝ, (x + y) / 2 ∈ uIcc x y := fun x y => by
    rcases le_total x y with hxy | hxy
    · exact mem_uIcc_of_le (by linarith) (by linarith)
    · exact mem_uIcc_of_ge (by linarith) (by linarith)
  obtain ⟨s, hs1, hs2⟩ := intermediate_value_uIcc (a := 0) (b := 1 / 2) hc.continuousOn (hmid _ _)
  obtain ⟨t, ht1, ht2⟩ := intermediate_value_uIcc (a := 1) (b := 1 / 2) hc.continuousOn (hmid _ _)
  rw [h01, ← hs2] at ht2
  rw [uIcc_of_le (by norm_num)] at hs1
  rw [uIcc_of_ge (by norm_num)] at ht1
  obtain ⟨k, hk⟩ := hinj s t ht2.symm
  have hne : u 0 ≠ u (1 / 2) := fun h0 => by
    obtain ⟨m, hm⟩ := hinj _ _ h0
    have h2 : (1 : ℝ) = (2 * m : ℤ) := by
      push_cast
      linarith
    have h3 : (1 : ℤ) = 2 * m := by exact_mod_cast h2
    omega
  have h2 : (-1 : ℝ) < k := by linarith [hs1.2, ht1.1]
  have h3 : (k : ℝ) < 2 := by linarith [hs1.1, ht1.2]
  have h4 : k = 0 ∨ k = 1 := by
    have h5 : -1 < k := by exact_mod_cast h2
    have h6 : k < 2 := by exact_mod_cast h3
    omega
  rcases h4 with rfl | rfl
  · have h5 : s = 1 / 2 := by
      rw [Int.cast_zero, add_zero] at hk
      linarith [hs1.2, ht1.1]
    rw [h5] at hs2
    exact hne (by linarith)
  · have h5 : s = 0 := by
      rw [Int.cast_one] at hk
      linarith [hs1.1, ht1.2]
    rw [h5] at hs2
    exact hne (by linarith)

end General

section Arcs

/-- **Normal arcs on the torus**: the arc in the face `f` of a parallel of the meridian. -/
theorem isFaceArc_levelArc (c : Ioo (0 : ℝ) 1) (f : Fin 2) :
    IsFaceArc ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus f (levelArc c f) := by
  refine ⟨(contMDiff_levelArc c f).contMDiffOn, fun t => velocity_levelArc_ne_zero c f,
    (injOn_levelArc c f).mono Ioo_subset_Icc_self, 2, ![1, 0] f, levelPoint c f, ?_,
    (continuous_levelPoint c f).continuousOn, fun t => faceMap_levelPoint c f, fun t ht i => ?_, ?_,
    ?_⟩
  · fin_cases f <;> decide
  · rw [levelPoint_coe c f (Ioo_subset_Icc_self ht)]
    exact levelCoord_pos c.2 ht f i
  · rw [levelPoint_coe c f (left_mem_Icc.2 zero_le_one)]
    exact (levelCoord_ends c f).1
  · rw [levelPoint_coe c f (right_mem_Icc.2 zero_le_one)]
    exact (levelCoord_ends c f).2

/-- **An arc with a stop**: at the time `0` its velocity is zero. -/
theorem not_isFaceArc_stop (c : Ioo (0 : ℝ) 1) :
    ¬IsFaceArc ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus 0
      fun t => levelArc c 0 (t ^ 2) := fun h => by
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  refine h.velocity_ne_zero 0 h0 ?_
  have hs := contMDiff_levelArc c 0
  have hu : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun t => levelArc c 0 (t ^ 2) :=
    hs.comp (contDiff_id.pow 2).contMDiff
  rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc_zero_one 0 h0).uniqueMDiffWithinAt
    (hc.mdifferentiable (by simp) 0)]
  exact (velocity_comp (hs.mdifferentiable (by simp) _) hu).trans (zero_smul _ _)

/-- **An arc with a kink**: it is once continuously differentiable, but not smooth. -/
theorem not_isFaceArc_bentArc (c : Ioo (0 : ℝ) 1) :
    ¬IsFaceArc ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus 0 (bentArc c) := fun h =>
  not_contMDiffOn_bentArc c h.contMDiffOn

/-- **An arc with a loop**: it runs in the first face from one side to another, but crosses itself
on the way. -/
theorem not_isFaceArc_loopArc :
    ¬IsFaceArc ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus 0 loopArc := fun h => by
  have h1 := h.injOn (by norm_num) (by norm_num) loopArc_eq
  norm_num at h1

/-- **A curve which crosses an edge**: a parallel of the meridian is not a normal arc in a face. -/
theorem not_isFaceArc_level (c : Ioo (0 : ℝ) 1) (f : Fin 2) :
    ¬IsFaceArc ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus f (level c) := fun h => by
  obtain ⟨k, l, η, -, -, hf, hpos, -⟩ := h.exists_passage
  have h1 := hf c (Ioo_subset_Icc_self c.2)
  have h0 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have h2 : level c c = levelArc c 1 1 := congrArg (level c) (by simp [levelTime])
  rw [h2, ← faceMap_levelPoint c 1 h0] at h1
  have h3 := (IdealTriangulation.puncturedTorus.eq_of_faceMap_eq_of_pos (hpos c c.2) h1).2
  have h4 := hpos c c.2 (![1, 0] 1 + 2)
  rw [h3, levelPoint_coe c 1 h0, (levelCoord_ends c 1).2] at h4
  exact lt_irrefl _ h4

end Arcs

section System

/-- **A system of normal arcs**: the arcs of finitely many parallels of the meridian. -/
theorem isArcSystem_levelArc {n : ℕ} {c : Fin n → Ioo (0 : ℝ) 1} (hc : Function.Injective c) :
    IsArcSystem ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus
      fun p : Fin n × Fin 2 => levelArc (c p.1) p.2 where
  exists_isFaceArc p := ⟨p.2, isFaceArc_levelArc (c p.1) p.2⟩
  eq_of_apply_eq p q s hs t ht h := by
    obtain ⟨h1, h2, h3⟩ := eq_of_levelArc_eq hs ht h
    exact ⟨Prod.ext (hc h1) h2, h3⟩
  exists_isNormalSystem := by
    refine ⟨n, fun i => level (c i), isNormalSystem_level hc, ?_⟩
    rw [iUnion_prod']
    exact iUnion_congr fun i => (iUnion_levelArc (c i)).symm

/-- **A single arc** with two different ends is no system: its ends are not continued. -/
theorem not_isArcSystem_single (c : Ioo (0 : ℝ) 1) :
    ¬IsArcSystem ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus
      fun _ : Unit => levelArc c 0 := fun h => by
  obtain ⟨n, γ, hγ, hu⟩ := h.exists_isNormalSystem
  rw [iUnion_const] at hu
  have hn : levelArc c 0 0 ∈ ⋃ j, range (γ j) := by
    rw [hu]
    exact mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
  obtain ⟨j, -⟩ := mem_iUnion.1 hn
  refine not_range_subset_image (hγ.contMDiff j).continuous (hγ.periodic j)
    (fun s t hst => (hγ.eq_of_apply_eq j j s t hst).2)
    (contMDiff_levelArc c 0).continuous.continuousOn
    (injOn_levelArc c 0) (hu ▸ subset_iUnion (fun j => range (γ j)) j)

/-- **Repetitions**: a list in which an arc occurs twice is no system. -/
theorem not_isArcSystem_twice (c : Ioo (0 : ℝ) 1) :
    ¬IsArcSystem ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus
      fun p : Fin 2 × Fin 2 => levelArc c p.2 := fun h => by
  have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  exact absurd (h.eq_of_apply_eq (0, 0) (1, 0) _ h1 _ h1 rfl).1 (by decide)

/-- **A curve which crosses an edge** has to be cut into its arcs: a parallel of the meridian alone
is no system of normal arcs. -/
theorem not_isArcSystem_level (c : Ioo (0 : ℝ) 1) :
    ¬IsArcSystem ((𝓡 1).prod (𝓡 1)) IdealTriangulation.puncturedTorus fun _ : Unit => level c :=
  fun h => by
    obtain ⟨f, hf⟩ := h.exists_isFaceArc ()
    exact not_isFaceArc_level c f hf

end System

section Chord

variable {S : Type*} [TopologicalSpace S] {F E ι : Type*} {T : IdealTriangulation S F E} {f : ι → F}
  {x : ι → Fin 2 → idealTriangle}

/-- Two ends of chords in the same face which are at the same point are the same end. -/
theorem eq_of_end_eq (h : IsChordPattern T f x) {i j : ι} {a b : Fin 2} (hf : f i = f j)
    (hx : x i a = x j b) : (i, a) = (j, b) := by
  have hseg : ∀ i a, (x i a : Fin 3 → ℝ) ∈ segment ℝ (x i 0 : Fin 3 → ℝ) (x i 1) := fun i a => by
    fin_cases a
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (h.disjoint_segment i j hij hf) (hseg i a) (hx ▸ hseg j b)
  obtain ⟨k, l, hkl, hk, hl⟩ := h.exists_sides i
  have hne : x i 0 ≠ x i 1 := fun h0 => hkl (side_unique (x i 1).2 (h0 ▸ hk) hl)
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hx hne
  · exact absurd hx.symm hne
  · rfl

/-- **The ends are paired**: every end of a chord is glued to exactly one other end. -/
theorem existsUnique_mate (h : IsChordPattern T f x) (p : ι × Fin 2) :
    ∃! q : ι × Fin 2, q ≠ p ∧ T.faceMap (f q.1) (x q.1 q.2) = T.faceMap (f p.1) (x p.1 p.2) := by
  have key : ∀ p q : ι × Fin 2,
      (⟨f p.1, x p.1 p.2⟩ : (_ : F) × idealTriangle) = ⟨f q.1, x q.1 q.2⟩ → p = q := by
    intro p q hpq
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hpq
    exact eq_of_end_eq h h1 (eq_of_heq h2)
  obtain ⟨j, b, hne, hj⟩ := h.exists_mate p.1 p.2
  refine ⟨(j, b), ⟨hne, hj⟩, fun q hq => ?_⟩
  rcases T.preimage_le_two (p := ⟨f q.1, x q.1 q.2⟩) (q := ⟨f p.1, x p.1 p.2⟩) (r := ⟨f j, x j b⟩)
    hq.2 hj.symm with h1 | h1 | h1
  · exact absurd (key q p h1) hq.1
  · exact absurd (key p (j, b) h1) hne.symm
  · exact key q (j, b) h1

/-- **A pattern of chords**: the straight arcs of finitely many parallels of the meridian. -/
theorem isChordPattern_level {κ : Type*} [Finite κ] {c : κ → Ioo (0 : ℝ) 1}
    (hc : Function.Injective c) :
    IsChordPattern IdealTriangulation.puncturedTorus Prod.snd (levelChord c) where
  finite := inferInstance
  exists_sides := exists_levelChord_sides c
  disjoint_segment p q hpq hf := by
    obtain ⟨i, f⟩ := p
    obtain ⟨j, g⟩ := q
    obtain rfl : f = g := hf
    exact disjoint_segment_levelPoint (hc.ne fun hij => hpq (Prod.ext hij rfl)) f
  exists_mate := exists_levelChord_mate c

/-- The chords of this pattern are the arcs of the parallels. -/
theorem image_levelChord {κ : Type*} (c : κ → Ioo (0 : ℝ) 1) (p : κ × Fin 2) :
    IdealTriangulation.puncturedTorus.faceMap p.2 '' {y | (y : Fin 3 → ℝ) ∈
        segment ℝ (levelChord c p 0 : Fin 3 → ℝ) (levelChord c p 1)} =
      levelArc (c p.1) p.2 '' Icc 0 1 := by
  obtain ⟨i, f⟩ := p
  have hseg : segment ℝ (levelChord c (i, f) 0 : Fin 3 → ℝ) (levelChord c (i, f) 1) =
      levelCoord (c i) f '' Icc 0 1 := by
    rw [segment_eq_image]
    refine image_congr fun t ht => ?_
    change (1 - t) • (levelPoint (c i) f 0 : Fin 3 → ℝ) + t • (levelPoint (c i) f 1 : Fin 3 → ℝ) = _
    rw [levelPoint_coe _ f (left_mem_Icc.2 zero_le_one),
      levelPoint_coe _ f (right_mem_Icc.2 zero_le_one)]
    funext k
    fin_cases f <;> fin_cases k <;> simp [levelCoord] <;> ring
  rw [hseg]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨t, ht, hy⟩, rfl⟩
    exact ⟨t, ht, by rw [← faceMap_levelPoint _ f ht,
      Subtype.ext ((levelPoint_coe (c i) f ht).trans hy)]⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨levelPoint (c i) f t, ⟨t, ht, (levelPoint_coe (c i) f ht).symm⟩,
      faceMap_levelPoint _ f ht⟩

/-- **Infinitely many chords** are no pattern. -/
theorem not_isChordPattern_infinite :
    ¬IsChordPattern IdealTriangulation.puncturedTorus Prod.snd
      (levelChord (id : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1)) := fun h => by
  have h1 : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
  exact not_finite_iff_infinite.2 (inferInstance : Infinite (Ioo (0 : ℝ) 1 × Fin 2)) h.finite

/-- **Repetitions**: a chord does not occur twice in a pattern. -/
theorem not_isChordPattern_twice (c : Ioo (0 : ℝ) 1) :
    ¬IsChordPattern IdealTriangulation.puncturedTorus Prod.snd (levelChord fun _ : Fin 2 => c) :=
  fun h => absurd (eq_of_end_eq h (i := (0, 0)) (j := (1, 0)) (a := 0) (b := 0) rfl rfl) (by decide)

/-- **Segments of an edge** are no chords: their two ends lie on the same side. -/
theorem not_isChordPattern_edge (c d : Ioo (0 : ℝ) 1) :
    ¬IsChordPattern IdealTriangulation.puncturedTorus id
      ![![levelPoint c 0 0, levelPoint d 0 0], ![levelPoint c 1 1, levelPoint d 1 1]] := fun h => by
  obtain ⟨k, l, hkl, hk, hl⟩ := h.exists_sides 0
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  change (levelPoint c 0 0 : Fin 3 → ℝ) (k + 2) = 0 at hk
  change (levelPoint d 0 0 : Fin 3 → ℝ) (l + 2) = 0 at hl
  have h1 := levelPoint_coe c 0 h0 ▸ (levelCoord_ends c 0).1
  have h2 := levelPoint_coe d 0 h0 ▸ (levelCoord_ends d 0).1
  exact hkl ((side_unique (levelPoint c 0 0).2 hk h1).trans
    (side_unique (levelPoint d 0 0).2 hl h2).symm)

/-- **A single chord** whose ends are not glued to each other is no pattern. -/
theorem not_isChordPattern_single (c : Ioo (0 : ℝ) 1) :
    ¬IsChordPattern IdealTriangulation.puncturedTorus (fun _ : Unit => 0)
      fun _ => ![levelPoint c 0 0, levelPoint c 0 1] := fun h => by
  obtain ⟨⟨⟩, b, hb, h1⟩ := h.exists_mate () 0
  obtain rfl : b = 1 := by
    fin_cases b
    · exact absurd rfl hb
    · rfl
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h2 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have h3 := (faceMap_levelPoint c 0 h2).symm.trans (h1.trans (faceMap_levelPoint c 0 h0))
  exact one_ne_zero (injOn_levelArc c 0 h2 h0 h3)

end Chord

end Published2.NormalCurve.ArcsSanity
