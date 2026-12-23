import Canon.Other.Proofs.Lemmas.TQFT.Surface.Cut
import Canon.Other.Proofs.TQFT.BordismCategory

/-!
# Morphisms of slabs

All slabs between the same two cut levels give the same morphism of the bordism category, and
cutting a standard Morse function at a regular level writes its bordism as a composite of two
bordisms with standard Morse functions that share out its critical points.
-/

open Set Filter Function Topology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

variable {X Y A B C : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {a b c : ℝ}

/-- A level product restricted to a shorter range of values. -/
def LevelProduct.restrict (P : LevelProduct W f A a b) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    LevelProduct W f A a' b' where
  toFun := P.toFun
  apply_toFun p hp := P.apply_toFun p ⟨hp.1, ha.trans_lt hp.2.1, hp.2.2.trans_le hb⟩
  bijOn := by
    refine ⟨fun p hp ↦ ?_, P.bijOn.injOn.mono (prod_mono le_rfl (Ioo_subset_Ioo ha hb)),
      fun w hw ↦ ?_⟩
    · show f (P.toFun p) ∈ Ioo a' b'
      rw [P.apply_toFun p ⟨hp.1, ha.trans_lt hp.2.1, hp.2.2.trans_le hb⟩]
      exact hp.2
    · obtain ⟨p, hp, rfl⟩ := P.bijOn.surjOn
        (show w ∈ f ⁻¹' Ioo a b from ⟨ha.trans_lt hw.1, hw.2.trans_le hb⟩)
      have h : f (P.toFun p) = p.2 := P.apply_toFun p hp
      exact ⟨p, ⟨hp.1, h ▸ hw⟩, rfl⟩
  isLocalDiffeomorphOn p :=
    P.isLocalDiffeomorphOn ⟨p.1, p.2.1, ha.trans_lt p.2.2.1, p.2.2.2.trans_le hb⟩
  preservesOrientation p hp :=
    P.preservesOrientation p ⟨hp.1, ha.trans_lt hp.2.1, hp.2.2.trans_le hb⟩

namespace IsSlab

variable {P Q : W.Piece A B} {l₀ : CutLevel W f A a} {l₁ : CutLevel W f B b}

/-- The composite of two neighbouring slabs, as morphisms of bordisms. -/
theorem homMk_comp {R : W.Piece A C} {Q : W.Piece B C} {l₂ : CutLevel W f C c}
    (hP : IsSlab P l₀ l₁) (hQ : IsSlab Q l₁ l₂) (hR : IsSlab R l₀ l₂) (hab : a < b)
    (hbc : b < c) :
    Bord.homMk (X := ⟨A⟩) (Y := ⟨B⟩) P.toBordism ≫ Bord.homMk (Y := ⟨C⟩) Q.toBordism =
      Bord.homMk R.toBordism :=
  (Bord.homMk_comp _ _).trans (Bord.homMk_sound (hP.isEquivalent_comp hQ hR hab hbc))

/-- The critical points of the rescaled function on a slab are those of the function with value
in it. -/
theorem image_criticalPoints (hf : IsStandardMorse W f) (hP : IsSlab P l₀ l₁) {ε : ℝ}
    (hε : 0 < ε) :
    P.val '' {q | IsCriticalPoint (collarModel 1) (slabScale a b ε ∘ f ∘ P.val) q} =
      {z | IsCriticalPoint (collarModel 1) f z ∧ f z ∈ Icc a b} := by
  have hab : b - a ≤ 1 := by linarith [l₀.mem_Icc.1, l₁.mem_Icc.2]
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(isCriticalPoint_slabScale_iff hf P hε hab).1 hq, hP.val_mem_Icc q⟩
  · rintro ⟨hz, hm⟩
    obtain ⟨q, rfl⟩ : z ∈ range P.val := by rw [P.range_val, hP.carrier_eq]; exact hm
    exact ⟨q, (isCriticalPoint_slabScale_iff hf P hε hab).2 hz, rfl⟩

/-- A slab whose ends are regular carries a standard Morse function, whose critical points are
those of `f` with value between the ends. -/
theorem exists_isStandardMorse (hf : IsStandardMorse W f) (hP : IsSlab P l₀ l₁) (hab : a < b)
    (hr : ∀ z, IsCriticalPoint (collarModel 1) f z → f z ≠ a ∧ f z ≠ b) :
    ∃ g : P.toBordism.carrier → ℝ, IsStandardMorse P.toBordism g ∧
      P.val '' {q | IsCriticalPoint (collarModel 1) g q} =
        {z | IsCriticalPoint (collarModel 1) f z ∧ f z ∈ Ioo a b} := by
  obtain ⟨ε, hε, hεb, hε'⟩ :=
    exists_slabScale_width hf.adapted hab fun z hz ↦ (hr z hz).1
  refine ⟨_, hP.isStandardMorse hf hε hεb fun z hz hm ↦
    ⟨hε' z hz hm, hm.2.lt_of_ne (hr z hz).2⟩, (hP.image_criticalPoints hf hε).trans ?_⟩
  ext z
  exact ⟨fun ⟨hz, hm⟩ ↦ ⟨hz, hm.1.lt_of_ne (hr z hz).1.symm, hm.2.lt_of_ne (hr z hz).2⟩,
    fun ⟨hz, hm⟩ ↦ ⟨hz, Ioo_subset_Icc_self hm⟩⟩

end IsSlab

/-- The slab between the ends is the bordism, as a morphism. -/
theorem IsSlab.homMk_eq_self {hf : IsStandardMorse W f} {P : W.Piece X Y}
    (h : IsSlab P (CutLevel.bottom hf) (CutLevel.top hf)) :
    Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) P.toBordism = Bord.homMk W :=
  Bord.homMk_sound h.isEquivalent_self

/-- Cutting a standard Morse function at a regular level between `0` and `1` inside a level
product writes the bordism as a composite of two with standard Morse functions, which share out
the critical points. -/
theorem exists_cut (hf : IsStandardMorse W f) {p q t : ℝ} (L : LevelProduct W f A p q)
    (ht : t ∈ Ioo p q) (ht' : t ∈ Ioo (0 : ℝ) 1)
    (hr : ∀ z, IsCriticalPoint (collarModel 1) f z → f z ≠ t) :
    ∃ (P : W.Piece X A) (Q : W.Piece A Y) (g : P.toBordism.carrier → ℝ)
      (h : Q.toBordism.carrier → ℝ),
      Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W =
        Bord.homMk (Y := ⟨A⟩) P.toBordism ≫ Bord.homMk Q.toBordism ∧
      P.carrier = f ⁻¹' Icc 0 t ∧ Q.carrier = f ⁻¹' Icc t 1 ∧
      IsStandardMorse P.toBordism g ∧ IsStandardMorse Q.toBordism h ∧
      P.val '' {z | IsCriticalPoint (collarModel 1) g z} =
        {z | IsCriticalPoint (collarModel 1) f z ∧ f z < t} ∧
      Q.val '' {z | IsCriticalPoint (collarModel 1) h z} =
        {z | IsCriticalPoint (collarModel 1) f z ∧ t < f z} := by
  let l := CutLevel.ofProduct hf.adapted.isMorse.1.continuous
    (L.restrict (le_max_left p 0) (min_le_left q 1)) (le_max_right p 0) (min_le_right q 1)
    (t := t) ⟨max_lt ht.1 ht'.1, lt_min ht.2 ht'.2⟩
  obtain ⟨P, hP⟩ := exists_isSlab hf.adapted (CutLevel.bottom hf) l ht'.1
  obtain ⟨Q, hQ⟩ := exists_isSlab hf.adapted l (CutLevel.top hf) ht'.2
  obtain ⟨R, hR⟩ := exists_isSlab hf.adapted (CutLevel.bottom hf) (CutLevel.top hf) zero_lt_one
  have h0 : ∀ z, IsCriticalPoint (collarModel 1) f z → f z ≠ 0 ∧ f z ≠ 1 := fun z hz ↦
    ⟨(hf.adapted.criticalValue_mem_Ioo hz).1.ne', (hf.adapted.criticalValue_mem_Ioo hz).2.ne⟩
  obtain ⟨g, hg, hgc⟩ := hP.exists_isStandardMorse hf ht'.1 fun z hz ↦ ⟨(h0 z hz).1, hr z hz⟩
  obtain ⟨h, hh, hhc⟩ := hQ.exists_isStandardMorse hf ht'.2 fun z hz ↦ ⟨hr z hz, (h0 z hz).2⟩
  refine ⟨P, Q, g, h, ((hP.homMk_comp hQ hR ht'.1 ht'.2).trans hR.homMk_eq_self).symm,
    hP.carrier_eq, hQ.carrier_eq, hg, hh, hgc.trans ?_, hhc.trans ?_⟩
  · ext z
    exact ⟨fun hz ↦ ⟨hz.1, hz.2.2⟩,
      fun hz ↦ ⟨hz.1, (hf.adapted.criticalValue_mem_Ioo hz.1).1, hz.2⟩⟩
  · ext z
    exact ⟨fun hz ↦ ⟨hz.1, hz.2.1⟩,
      fun hz ↦ ⟨hz.1, hz.2, (hf.adapted.criticalValue_mem_Ioo hz.1).2⟩⟩

/-- The zero section of the incoming collar of a slab is the lower level, in its chart. -/
theorem IsSlab.inMap_zero {P : W.Piece A B} {l₀ : CutLevel W f A a} {l₁ : CutLevel W f B b}
    (h : IsSlab P l₀ l₁) (x : A.carrier) : P.inMap (x, 0) = l₀.chart (x, a) :=
  (h.inMap_eq x).self_of_nhds.trans (by simp)

/-- The zero section of the outgoing collar of a slab is the upper level, in its chart. -/
theorem IsSlab.outMap_zero {P : W.Piece A B} {l₀ : CutLevel W f A a} {l₁ : CutLevel W f B b}
    (h : IsSlab P l₀ l₁) (y : B.carrier) : P.outMap (y, 0) = l₁.chart (y, b) :=
  (h.outMap_eq y).self_of_nhds.trans (by simp)

/-- The chart of a cut level maps its manifold bijectively onto the level. -/
theorem CutLevel.bijOn_chart (l : CutLevel W f A a) :
    BijOn (fun x ↦ l.chart (x, a)) univ (f ⁻¹' {a}) := by
  have aux : ∀ {g : A.Collar → W.carrier}, Injective g → (∀ x, g (x, 0) = l.chart (x, a)) →
      (∀ p, f (g p) = a ↔ p.2 = 0) → f ⁻¹' {a} ⊆ g '' {p | p.2 = 0} →
      BijOn (fun x ↦ l.chart (x, a)) univ (f ⁻¹' {a}) := by
    intro g hg hz hiff hsub
    refine ⟨fun x _ ↦ ?_, fun x _ y _ h ↦ ?_, fun w hw ↦ ?_⟩
    · show f (l.chart (x, a)) = a
      rw [← hz]
      exact (hiff _).2 rfl
    · simp only [← hz] at h
      exact congrArg Prod.fst (hg h)
    · obtain ⟨⟨x, s⟩, hs, rfl⟩ := hsub hw
      cases hs
      exact ⟨x, mem_univ x, (hz x).symm⟩
  rcases l.mem_Icc.2.lt_or_eq with h | h
  · obtain ⟨e, he⟩ := l.exists_lowerEnd h (a + 1) (by linarith)
    exact aux (g := e.map)
      (fun p q h ↦ e.isOpenEmbedding_map.injective (Subtype.ext h))
      (fun x ↦ (he x).self_of_nhds.trans (by simp)) e.map_eq_iff e.level_subset
  · obtain ⟨e, he⟩ := l.exists_upperEnd (h ▸ one_pos) (a - 1) (by linarith)
    exact aux (g := e.map)
      (fun p q h ↦ e.isOpenEmbedding_map.injective (Subtype.ext h))
      (fun x ↦ (he x).self_of_nhds.trans (by simp)) e.map_eq_iff e.level_subset

/-- The manifold of a cut level is homeomorphic to the level by the chart. -/
theorem CutLevel.exists_levelHomeomorph (hf : Continuous f) (l : CutLevel W f A a) :
    ∃ d : A.carrier ≃ₜ f ⁻¹' {a}, ∀ x, (d x : W.carrier) = l.chart (x, a) := by
  have hc : Continuous fun x ↦ l.chart (x, a) := by
    rcases l.mem_Icc.2.lt_or_eq with h | h
    · obtain ⟨e, he⟩ := l.exists_lowerEnd h (a + 1) (by linarith)
      exact (e.contMDiff_map.continuous.comp (continuous_id.prodMk continuous_const)).congr
        fun x ↦ (he x).self_of_nhds.trans (by simp)
    · obtain ⟨e, he⟩ := l.exists_upperEnd (h ▸ one_pos) (a - 1) (by linarith)
      exact (e.contMDiff_map.continuous.comp (continuous_id.prodMk continuous_const)).congr
        fun x ↦ (he x).self_of_nhds.trans (by simp)
  have hb := l.bijOn_chart
  have : CompactSpace (f ⁻¹' {a}) :=
    isCompact_iff_compactSpace.1 ((isClosed_singleton.preimage hf).isCompact)
  let g : A.carrier → f ⁻¹' {a} := fun x ↦ ⟨l.chart (x, a), hb.mapsTo (mem_univ x)⟩
  have hg : Bijective g := ⟨fun x y h ↦ hb.injOn (mem_univ x) (mem_univ y) (congrArg Subtype.val h),
    fun w ↦ by
      obtain ⟨x, -, hx⟩ := hb.surjOn w.2
      exact ⟨x, Subtype.ext hx⟩⟩
  exact ⟨(hc.subtype_mk _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg), fun x ↦ rfl⟩

end Canon.TQFT
