import Canon.Other.Proofs.Lemmas.Analysis.HorseshoeChart
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RowBend
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.SquareChange
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutFree
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalWindow

/-!
# The petals span the skein module of the handlebody

A link of the standard handlebody which runs straight over the centres of the holes is, like the
nets of as many petals, spread into legs below the holes by one motion of the plane. What is below
the legs lies in one window, where the link is resolved into flat links without crossing, and each
of these has the matching of the legs of a net. So where the loop value is invertible the vectors
of petals span the skein module, and with them, also in genus zero, the state space.

## Main results

* `Canon.BHMVPlanar.mk_mem_range_petalVector_of_straight`
* `Canon.BHMVPlanar.exists_mk_mem_range_petalVector`
* `Canon.BHMVPlanar.iSup_range_mkQ_petalVector`
-/

noncomputable section

open Set Function Bundle Topology Module
open Canon.PlanarMatching (petalSize petalPlace rowMap leftPlace)
open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.Skein.Encircling (planarLift capTurn)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.BoxAlgebra (square rowTails)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ}

private lemma exists_petalSize_eq : ∀ {g : ℕ} (a : Fin g → ℕ), ∃ n, n + n = petalSize a
  | 0, _ => ⟨0, rfl⟩
  | g + 1, a => by
    obtain ⟨n, hn⟩ := exists_petalSize_eq fun j => a j.castSucc
    exact ⟨n + a (Fin.last g), by rw [petalSize, ← hn]; ring⟩

private lemma exists_bend {n m : ℕ} (h : n + n = m) (D₁ : PlanarMatching n n) :
    ∃ D : PlanarMatching 0 m, ∀ z, rowMap D (Fin.cast h (leftPlace n n z)) =
      Fin.cast h (leftPlace n n (D₁.partner z)) := by
  subst h
  exact ⟨PlanarMatching.leftBend D₁, fun z => by
    simpa using PlanarMatching.rowMap_leftBend D₁ z⟩

section Flat

variable {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {P : Set (ℝ × ℝ)}
  (hL : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift P)
include hL

/-- The plane points of a flat link are its set. -/
lemma planePoints_of_support : planePoints L = P := by
  rw [planePoints, FramedLink.image, hL, proj_image_framed_planarLift, image_image]
  simp

/-- A flat link has no crossing. -/
private lemma shadowCrossings_of_support : L.shadowCrossings (regionProj g) = ∅ := by
  have hz : ∀ y ∈ L.image, (y : Space) 2 = 1 / 2 := fun y hy => by
    have hm : (y : Space) ∈ (inSpace L).image := by
      rw [inSpace, FramedLink.image_map]; exact mem_image_of_mem _ hy
    rw [FramedLink.image, hL, proj_image_framed_planarLift] at hm
    obtain ⟨p, -, e⟩ := hm
    simp [← e]
  refine eq_empty_of_forall_notMem fun _ ⟨y, hy, z, hz', hne, ey, ez⟩ => hne ?_
  have e := congrArg Subtype.val (ey.trans ez.symm)
  simp only [coe_regionProj, Prod.mk.injEq] at e
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [e.1, e.2, (hz y hy).trans (hz z hz').symm]

/-- The shadow of a flat link is its set in the region. -/
private lemma regionProj_image_of_support :
    regionProj g '' L.image = Subtype.val ⁻¹' P := by
  ext b
  rw [mem_preimage, ← planePoints_of_support hL, planePoints, inSpace, FramedLink.image_map,
    image_image]
  exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, congrArg Subtype.val e⟩,
    fun ⟨y, hy, e⟩ => ⟨y, hy, Subtype.ext e⟩⟩

end Flat

/-- The flat framed points with plane points in a set. -/
private lemma framed_filter {L : Set (TangentBundle (𝓡 3) Space)} {P : Set (ℝ × ℝ)}
    (hL : L = framed (𝓡 3) (slabMap id) '' planarLift P) (Q : ℝ × ℝ → Prop) :
    {z ∈ L | Q (z.proj 0, z.proj 1)} =
      framed (𝓡 3) (slabMap id) '' planarLift {p | p ∈ P ∧ Q p} := by
  rw [hL, framed_slabMap_id_image, framed_slabMap_id_image]
  ext z
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hQ⟩
    exact ⟨p, ⟨hp, by simpa using hQ⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hQ⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, by simpa using hQ⟩

/-- A link with flat points above a level has these as its plane points there. -/
private lemma planePoints_above {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {l : ℝ}
    {T : Set (ℝ × ℝ)}
    (h : {z ∈ (inSpace L).support | l ≤ z.proj 1} = framed (𝓡 3) (slabMap id) '' planarLift T) :
    {p ∈ planePoints L | l ≤ p.2} = T := by
  ext p
  constructor
  · rintro ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hl⟩
    obtain ⟨q, hq, rfl⟩ := (framed_slabMap_id_image T).subset (h.subset ⟨hz, hl⟩)
    simpa using hq
  · intro hp
    obtain ⟨hz, hl⟩ := h.superset ((framed_slabMap_id_image T).superset ⟨p, hp, rfl⟩)
    exact ⟨⟨_, mem_image_of_mem _ hz, by simp⟩, by simpa using hl⟩

variable {K : Type*} [Field K] {A : Kˣ} {δ : K}

/-- **Straight over the holes.** A link in a low box round the holes which over short intervals
about their centres consists above the axis of straight flat lines at the heights of petals is a
combination of nets of these petals. -/
theorem mk_mem_range_petalVector_of_straight (hg : 0 < g)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (a : Fin g → ℕ) {ε : ℝ}
    (hε : 0 < ε) (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
    (hbox : ∀ x ∈ (inSpace L).image,
      x 0 ∈ Icc (17 / 10 : ℝ) (3 * g + 13 / 10) ∧ |x 1| ≤ 3 / 2)
    (hstr : ∀ j, {z ∈ (inSpace L).support | |z.proj 0 - petalCentre j| ≤ ε ∧ 0 ≤ z.proj 1} =
      framed (𝓡 3) (slabMap id) ''
        planarLift {p | |p.1 - petalCentre j| ≤ ε ∧ ∃ i, p.2 = lineHeight a j i}) :
    SkeinModule.mk (standardHandlebodyOrientation [g]) K A L ∈
      LinearMap.range (petalVector A δ a) := by
  classical
  obtain ⟨n, hn⟩ := exists_petalSize_eq a
  obtain ⟨εg, hεg, hεg4, hεgk, hnet⟩ := exists_petalNet_straight g
  choose N hN using exists_link_petalNet a
  choose m hm hlow using fun L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]) =>
    exists_low_margin L
  obtain ⟨μ, hμ, hμle⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ D, μ ≤ m (N D) := by
    rcases isEmpty_or_nonempty (PlanarMatching 0 (petalSize a)) with h | h
    · exact ⟨1, one_pos, fun D => h.elim D⟩
    · obtain ⟨D, hD⟩ := Finite.exists_min fun D => m (N D)
      exact ⟨_, hm _, hD⟩
  set e := min (min ε εg) (min (m L) μ)
  have he : 0 < e := lt_min (lt_min hε hεg) (lt_min (hm L) hμ)
  have heε : e ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have heg : e ≤ εg := (min_le_left _ _).trans (min_le_right _ _)
  have heL : e ≤ m L := (min_le_right _ _).trans (min_le_left _ _)
  have heN : ∀ D, e ≤ m (N D) := fun D =>
    ((min_le_right _ _).trans (min_le_right _ _)).trans (hμle D)
  obtain ⟨δ₁, q, F, hδ₁, hδ₁', hq, hqI, hFc, -, hband, hrest, hcross, hspread⟩ :=
    exists_legSpread hg (strictAnti_lineHeight a) (lineHeight_mem a) he (heg.trans hεg4) he
  -- the horseshoe over the band
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set Λ : ℝ := -1 - δ₁ / 2 with hΛ
  set q' : Fin (n + n) → ℝ := fun k => q (Fin.cast hn k)
  obtain ⟨G, x, hG, hGi, hGd, hGbox, hGrange, hxm, hx1, hGl, hGr, hGband, hGq, hGsq⟩ :=
    exists_horseshoe (q := q') (fun k l h => hq (by simpa using h)) (xl := 3 / 2)
      (a := 79 / 50) (b := 3 * g + 137 / 100) (xr := 3 * g + 11 / 8) (Λ := Λ) (lo := -(47 / 20))
      (H := Λ + 19 / 8) (δ := δ₁ / 4) (by norm_num)
      (by linarith) (by linarith)
      (fun k => ⟨by linarith [(hqI (Fin.cast hn k)).1], by linarith [(hqI (Fin.cast hn k)).2]⟩)
      (by linarith) (by linarith) (by linarith)
  have hreg : ∀ z, G z ∈ planarRegion g := fun z => by
    obtain ⟨⟨x₁, x₂⟩, y₁, y₂⟩ := hGbox z
    exact mem_planarRegion.2 ⟨by nlinarith, fun j => by
      nlinarith [sq_nonneg ((G z).1 - 3 * ((j : ℝ) + 1))]⟩
  set W := slabWindow hG hGi hGd hreg
  have hps := isIntervalBundleWithZeroSection_regionProj g
  have hp := (isLineFibred_regionProj g).contMDiff.continuous
  have hE : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hind : IsInducing G :=
    IsInducing.subtypeVal.comp (W.isSurfaceWindow.isOpenEmbedding hE).toIsEmbedding.isInducing
  -- the part above a little below the holes
  set T₀ : Set (ℝ × ℝ) := {p ∈ F '' {p | ∃ j, |p.1 - petalCentre j| ≤ e ∧
    ∃ i, p.2 = lineHeight a j i} | -1 - δ₁ ≤ p.2}
  have hlegs : ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 - δ₁) (-1 + δ₁) → (p ∈ T₀ ↔ ∃ r, p.1 = q r) :=
    fun p hp => ⟨fun h => (hband.subset ⟨h.1, hp⟩).1,
      fun h => ⟨(hband.superset ⟨h, hp⟩).1, hp.1⟩⟩
  have hrange : ∀ p : ℝ × ℝ, p.1 ∈ Icc (79 / 50 : ℝ) (3 * g + 137 / 100) → -(47 / 20) ≤ p.2 →
      p.2 < Λ → ∃ w, G w = p := fun p h₁ h₂ h₃ => hGrange ⟨h₁, h₂, h₃⟩
  have houtside : ∀ P : Set (ℝ × ℝ), (∀ p ∈ P, p.1 ∈ Icc (79 / 50 : ℝ) (3 * g + 137 / 100) ∧
      -(47 / 20) ≤ p.2) → ∀ p ∈ P, p ∉ G '' square → -1 - δ₁ < p.2 := by
    intro P hP p hp hps
    by_contra hle
    obtain ⟨w, rfl⟩ := hrange p (hP p hp).1 (hP p hp).2 (by linarith)
    obtain ⟨h₁, h₂⟩ := hGsq w ⟨(hP _ hp).1, (hP _ hp).2, (hGbox w).2.2⟩
    refine hps ⟨w, ⟨h₂ fun h => ?_, not_le.1 fun h => ?_⟩, rfl⟩
    · linarith
    · linarith [h₁ h]
  have hsame : ∀ P : Set (ℝ × ℝ), (∀ p ∈ P, p.1 ∈ Icc (79 / 50 : ℝ) (3 * g + 137 / 100) ∧
      -(47 / 20) ≤ p.2) → {p ∈ P | -1 - δ₁ ≤ p.2} = T₀ → P \ G '' square = T₀ \ G '' square :=
    fun P hP hT => Set.ext fun p =>
      ⟨fun ⟨h, h'⟩ => ⟨hT.subset ⟨h, (houtside P hP p h h').le⟩, h'⟩,
        fun ⟨h, h'⟩ => ⟨(hT.superset h).1, h'⟩⟩
  have hshape : ∀ P : Set (ℝ × ℝ), P \ G '' square = T₀ \ G '' square →
      (∀ z : ℝ × ℝ, 1 ≤ |z.2| → (z ∈ G ⁻¹' P ↔ ∃ i, z.1 = x i)) ∧
      ∀ z ∈ G ⁻¹' P, |z.1| < 1 := by
    intro P hP
    have hPT : ∀ z, z ∉ square → (G z ∈ P ↔ G z ∈ T₀) := fun z hz => by
      have hns : G z ∉ G '' square := fun ⟨w, hw, ew⟩ => hz (hGi ew ▸ hw)
      exact ⟨fun h => (hP.subset ⟨h, hns⟩).1, fun h => (hP.superset ⟨h, hns⟩).1⟩
    have hcast : ∀ {r : Fin (petalSize a)} {z}, (G z).1 = q r →
        (G z).1 = q' (Fin.cast hn.symm r) := fun h => by simpa [q'] using h
    have hlev : ∀ z : ℝ × ℝ, 1 ≤ |z.2| → (z ∈ G ⁻¹' P ↔ ∃ i, z.1 = x i) := fun z hz => by
      rw [mem_preimage, hPT z fun h => hz.not_gt h.2]
      constructor
      · intro h
        obtain ⟨r, hr⟩ := (hlegs _ ⟨h.2, by linarith [(hGbox z).2.2]⟩).1 h
        exact hGq z _ hz (hcast hr)
      · rintro ⟨i, hi⟩
        obtain ⟨u, v⟩ := z
        simp only at hi hz
        subst hi
        have hy := hGband i v hz
        refine (hlegs _ ⟨by linarith, by linarith [(hGbox (x i, v)).2.2]⟩).2 ?_
        rcases le_abs.1 hz with h | h
        exacts [⟨_, hGr i v h⟩, ⟨_, hGl i v (by linarith)⟩]
    refine ⟨hlev, fun z hz => ?_⟩
    rcases le_or_gt 1 |z.2| with h | h
    · obtain ⟨i, hi⟩ := (hlev z h).1 hz
      exact hi ▸ hx1 i
    by_contra h'
    have hT := (hPT z fun hz' => h' hz'.1).1 hz
    obtain ⟨r, hr⟩ := (hlegs _ ⟨hT.2, by linarith [(hGbox z).2.2]⟩).1 hT
    refine h' ((hGsq z ⟨?_, by linarith [hT.2], (hGbox z).2.2⟩).2 fun _ => ⟨_, hcast hr⟩)
    rw [hr]
    exact ⟨by linarith [(hqI r).1], by linarith [(hqI r).2]⟩
  -- the spread link
  obtain ⟨L', hiso, hbox', -, -, hup⟩ := hspread L hbox (fun j => by
      have := congrArg (fun S => {z ∈ S | |z.proj 0 - petalCentre j| ≤ e}) (hstr j)
      rw [framed_filter rfl (fun p => |p.1 - petalCentre j| ≤ e)] at this
      refine (Set.ext fun z => ?_).trans (this.trans ?_)
      · exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂.trans heε, h₃⟩, h₂⟩,
          fun ⟨⟨h₁, _, h₃⟩, h₂⟩ => ⟨h₁, h₂, h₃⟩⟩
      · refine congrArg _ (congrArg planarLift (Set.ext fun p => ?_))
        exact ⟨fun ⟨⟨_, h⟩, h'⟩ => ⟨h', h⟩, fun ⟨h', h⟩ => ⟨⟨h'.trans heε, h⟩, h'⟩⟩)
    fun y hy j hj h0 => (hlow L y hy j (hj.trans heL) h0).trans_le (by linarith)
  have hbox'' : ∀ p ∈ planePoints L',
      p.1 ∈ Icc (79 / 50 : ℝ) (3 * g + 137 / 100) ∧ -(47 / 20) ≤ p.2 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hbox' y hy
  have hL'out := hsame _ hbox'' (planePoints_above hup)
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  refine Submodule.span_le.2 ?_ (mk_mem_span_upright (A := A) hG hGi hGd hreg L'
    (O := {p | -1 - δ₁ < p.2}) (isOpen_lt continuous_const continuous_snd)
    (houtside _ hbox'') fun z hz hzO => ?_)
  swap
  · obtain ⟨p, -, e'⟩ :=
      (framed_slabMap_id_image _).subset (hup.subset ⟨hz, le_of_lt hzO⟩)
    rw [← e']
    simp
  -- one flat link of the window
  rintro _ ⟨L₁, P₁, hL₁, hP₁, rfl⟩
  rw [hL'out] at hP₁
  have hflat₁ := isFlatOver_slabWindow hG hGi hGd hreg hL₁
  obtain ⟨T₁, D₁, c₁, hT₁, hT₁1, hS₁⟩ := hflat₁.exists_matching hp (isRegularShadow_of_support hL₁)
    hx1 hxm (hshape P₁ hP₁).1 (hshape P₁ hP₁).2
  obtain ⟨D, hD⟩ := exists_bend hn D₁
  -- the spread net of its matching
  have hNbox : ∀ y ∈ (inSpace (N D)).image,
      (y 0, y 1) ∈ petalNet a D := fun y hy =>
    planePoints_of_support (hN D) ▸ mem_image_of_mem _ hy
  obtain ⟨N', hisoN, hboxN, -, hNflat, hupN⟩ := hspread (N D)
    (fun y hy => mem_petalNet_box (hNbox y hy))
    (fun j => by
      rw [framed_filter (hN D) fun p => |p.1 - petalCentre j| ≤ e ∧ 0 ≤ p.2]
      refine congrArg _ (congrArg planarLift (Set.ext fun p => ?_))
      exact ⟨fun ⟨h, hj, h0⟩ => ⟨hj, (hnet a D j p (hj.trans heg) h0).1 h⟩,
        fun ⟨hj, i, hi⟩ =>
          have h0 : 0 ≤ p.2 := by rw [hi]; linarith [(lineHeight_mem a j i).1]
          ⟨(hnet a D j p (hj.trans heg) h0).2 ⟨i, hi⟩, hj, h0⟩⟩)
    fun y hy j hj h0 => (hlow _ y hy j (hj.trans (heN D)) h0).trans_le (by linarith [heN D])
  have hN' := hNflat _ (hN D)
  have hboxN' : ∀ p ∈ planePoints N',
      p.1 ∈ Icc (79 / 50 : ℝ) (3 * g + 137 / 100) ∧ -(47 / 20) ≤ p.2 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hboxN y hy
  have hP₂ : F '' petalNet a D \ G '' square = T₀ \ G '' square := by
    rw [← planePoints_of_support hN']
    exact hsame _ hboxN' (planePoints_above hupN)
  have hflat₂ := isFlatOver_slabWindow hG hGi hGd hreg hN'
  obtain ⟨T₂, D₂, c₂, hT₂, hT₂1, hS₂⟩ := hflat₂.exists_matching hp (isRegularShadow_of_support hN')
    hx1 hxm (hshape _ hP₂).1 (hshape _ hP₂).2
  -- it has the same matching
  set E : Fin n ⊕ Fin n → Fin (petalSize a) := fun z => Fin.cast hn (leftPlace n n z)
  have hend : ∀ z, (G (stripEnd x x (-1) 1 z)).1 = q (E z) ∧
      (G (stripEnd x x (-1) 1 z)).2 ∈ Icc (-1 - δ₁) (-1 + δ₁) := by
    rintro (i | i) <;> simp only [stripEnd, Sum.elim_inl, Sum.elim_inr]
    · refine ⟨(hGl i (-1) le_rfl).trans (congrArg q (Fin.ext ?_)), ?_, ?_⟩
      · simp [E, PlanarMatching.leftPlace_inl, Fin.val_rev]; omega
      · linarith [hGband i (-1) (by simp)]
      · linarith [(hGbox (x i, -1)).2.2]
    · refine ⟨(hGr i 1 le_rfl).trans (congrArg q (Fin.ext ?_)), ?_, ?_⟩
      · simp [E, PlanarMatching.leftPlace_inr]; omega
      · linarith [hGband i 1 (by simp)]
      · linarith [(hGbox (x i, 1)).2.2]
  have hsmall : ∀ p ∈ petalNet a D, (p.2 ≤ 0 ∨ ∀ k : Fin g, e < |p.1 - petalCentre k|) →
      (F p).2 < Λ := fun p hp hcase => by
    refine (hrest p (mem_petalNet_box hp).2 fun j hj => ?_).trans (by linarith)
    have h0 : p.2 ≤ 0 := hcase.resolve_right fun h => (h j).not_ge hj
    obtain ⟨y, hy, rfl⟩ := (planePoints_of_support (hN D)).superset hp
    exact (hlow _ y hy j (hj.trans (heN D)) h0).trans_le (by linarith [heN D])
  have hhalf : ∀ z, ∃ X : Set (ℝ × ℝ), IsPreconnected X ∧ X ⊆ petalNet a D ∧
      (∀ p ∈ X, (F p).2 < Λ) ∧ (petalRow a (E z), -(4 / 5)) ∈ X ∧
      G (stripEnd x x (-1) 1 z) ∈ F '' X := by
    intro z
    obtain ⟨j, s, k, hk⟩ := PlanarMatching.exists_petalPlace a (E z)
    obtain ⟨i, rfl⟩ : ∃ i : Fin (a j), (if s then i.rev else i) = k :=
      ⟨if s then k.rev else k, by cases s <;> simp⟩
    obtain ⟨hb₁, hb₂⟩ := hend z
    obtain ⟨u, hu, hFu, hbelow⟩ := hcross j i s _ hb₂
    obtain ⟨C, hC, hCnet, hCend, hCfoot, hCoff⟩ :=
      exists_petalHalf a he (heg.trans hεg4) (heg.trans hεgk) j i s
    set Sg := (fun t => (t, lineHeight a j i)) ''
      uIcc u (if s then petalCentre j + e else petalCentre j - e)
    have hsg : ∀ p ∈ Sg, p ∈ petalNet a D ∧ (F p).2 < Λ := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨(hnet a D j _ ?_ ?_).2 ⟨i, rfl⟩, (hbelow t ht).trans_lt (hGbox _).2.2⟩
      · refine le_trans ?_ heg
        obtain ⟨u₁, u₂⟩ := abs_le.1 hu
        obtain ⟨t₁, t₂⟩ := ht
        rw [abs_le]
        cases s <;> simp only [Bool.false_eq_true, if_false, if_true, inf_le_iff, le_sup_iff]
          at t₁ t₂ <;> constructor <;>
          (rcases t₁ with t₁ | t₁ <;> rcases t₂ with t₂ | t₂ <;> simp only <;> linarith)
      · simp only
        linarith [(lineHeight_mem a j i).1]
    have hCnet' : C ⊆ petalNet a D := fun p hp =>
      petalNet_eq a D ▸ .inr (mem_iUnion₂.2 ⟨j, i, hCnet hp⟩)
    refine ⟨Sg ∪ C, IsPreconnected.union _ ⟨_, right_mem_uIcc, rfl⟩ hCend
        (isPreconnected_uIcc.image _ (by fun_prop)) hC,
      union_subset (fun p hp => (hsg p hp).1) hCnet', ?_, .inr (hk ▸ hCfoot),
      ⟨_, .inl ⟨u, left_mem_uIcc, rfl⟩, ?_⟩⟩
    · rintro p (hp | hp)
      · exact (hsg p hp).2
      rcases hCoff p hp with rfl | hoff
      · exact (hsg _ ⟨_, right_mem_uIcc, rfl⟩).2
      · exact hsmall p (hCnet' hp) (.inr hoff)
    · rw [hFu, hk, ← hb₁]
  have hDD : D₂ = D₁ := by
    refine PlanarMatching.ext (funext fun z => ?_)
    obtain ⟨X, hXc, hXnet, hXlow, hXfoot, hXz⟩ := hhalf z
    obtain ⟨Y, hYc, hYnet, hYlow, hYfoot, hYw⟩ := hhalf (D₁.partner z)
    obtain ⟨Kp, O, hbot, hKp, -⟩ := (isPlanarTangle_petalBottom a D).exists_pieces
    obtain ⟨-, hKc, hKz, hKp', -⟩ := hKp (.inr (E z))
    have hKw : (petalRow a (E (D₁.partner z)), -(4 / 5)) ∈ Kp (.inr (E z)) := by
      rw [← hKp', PlanarMatching.partner_inr_eq, hD z]
      exact (hKp (.inr (E (D₁.partner z)))).2.2.1
    have hKnet : Kp (.inr (E z)) ⊆ petalNet a D := fun p hp =>
      petalNet_eq a D ▸ .inl (hbot ▸ .inl (mem_iUnion.2 ⟨_, hp⟩))
    set C := F '' (X ∪ Kp (.inr (E z)) ∪ Y)
    have hCsub : C ⊆ range G := by
      rintro _ ⟨p, hp, rfl⟩
      have hpn : p ∈ petalNet a D :=
        hp.elim (fun h => h.elim (@hXnet p) (@hKnet p)) (@hYnet p)
      have hb := hboxN' (F p) (planePoints_of_support hN' ▸ mem_image_of_mem F hpn)
      refine hrange _ hb.1 hb.2 ?_
      rcases hp with (h | h) | h
      · exact hXlow p h
      · refine hsmall p hpn (.inl ?_)
        have : p ∈ petalBottom a D := hbot ▸ .inl (mem_iUnion.2 ⟨_, h⟩)
        linarith [((isPlanarTangle_petalBottom a D).level_mem this).2]
      · exact hYlow p h
    have hCc : IsPreconnected (G ⁻¹' C) := by
      rw [← hind.isPreconnected_image, image_preimage_eq_of_subset hCsub]
      exact ((hXc.union _ hXfoot hKz hKc.isPreconnected).union _
        (.inr hKw) hYfoot hYc).image F hFc.continuousOn
    refine (hT₂.partner_eq_of_isPreconnected hxm.injective hCc ?_ ?_ ?_ (D₁.partner_ne z)).symm
    · rw [← hS₂]
      exact preimage_mono (image_mono (union_subset (union_subset hXnet hKnet) hYnet))
    · exact image_mono (subset_union_left.trans subset_union_left) hXz
    · exact image_mono subset_union_right hYw
  subst hDD
  -- so they differ by loop values
  have key := Skein.BoxAlgebra.IsFlatOver.pow_smul_mk (R := K) (A := A) hE hps hx1 hxm hT₁ hT₁1
    hT₂ hT₂1 (hS₁ ▸ hflat₁) (hS₂ ▸ hflat₂) (isRegularShadow_of_support hL₁)
    (isRegularShadow_of_support hN') (shadowCrossings_of_support hL₁)
    (shadowCrossings_of_support hN') (by
      have hsq : W.base '' square = Subtype.val ⁻¹' (G '' square) := Set.ext fun b =>
        ⟨fun ⟨w, hw, ew⟩ => ⟨w, hw, congrArg Subtype.val ew⟩,
          fun ⟨w, hw, ew⟩ => ⟨w, hw, Subtype.ext ew⟩⟩
      rw [regionProj_image_of_support hL₁, regionProj_image_of_support hN', hsq, ← preimage_sdiff,
        ← preimage_sdiff, hP₁, hP₂])
  rw [← hδA, ← SkeinModule.mk_eq_mk_of_isIsotopic hisoN,
    ← petalVector_diagram (A := A) (δ := δ) (hN D)] at key
  refine ⟨(δ ^ c₂)⁻¹ • δ ^ c₁ • TL.diagram δ D, ?_⟩
  rw [map_smul, map_smul, ← key, inv_smul_smul₀ (pow_ne_zero _ hδ)]

/-- **The petals span.** For positive genus and invertible loop value every class of a link of the
handlebody is a combination of nets with fixed numbers of petals round the holes. -/
theorem exists_mk_mem_range_petalVector (hg : 0 < g)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    ∃ a : Fin g → ℕ, SkeinModule.mk (standardHandlebodyOrientation [g]) K A L ∈
      LinearMap.range (petalVector A δ a) := by
  obtain ⟨a, ha⟩ := exists_cutsStraight hg L
  obtain ⟨L', ε, hiso, hε, -, hbox, hstr⟩ := ha (lineHeight a)
    (fun j => (strictAnti_lineHeight a j).injective) (lineHeight_mem a)
  refine ⟨a, ?_⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  exact mk_mem_range_petalVector_of_straight hg hδA hδ a hε L' hbox hstr

/-- **The vectors of petals span the state space.** -/
theorem iSup_range_mkQ_petalVector (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) :
    ⨆ a : Fin g → ℕ, LinearMap.range ((Submodule.mkQ _).comp (petalVector A δ a)) =
      (⊤ : Submodule K (bhmvStateSpace K A [g])) := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  induction x using SkeinModule.induction_on with
  | h0 => exact Submodule.zero_mem _
  | hadd x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
  | hmk r L =>
    rw [Submodule.Quotient.mk_smul]
    refine Submodule.smul_mem _ r ?_
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · obtain ⟨t, ht⟩ := exists_vector_eq_smul_empty_singleton (R := K) (A := A) 0 L
        fun j => j.elim0
      rw [bhmvStateSpace.vector] at ht
      rw [ht]
      refine Submodule.smul_mem _ t (Submodule.mem_iSup_of_mem Fin.elim0
        ⟨TL.diagram δ (PlanarMatching.id 0), congrArg Submodule.Quotient.mk
          (petalVector_diagram (L := FramedLink.emptyLink _ _) ?_)⟩)
      simp [petalNet, Skein.Encircling.capSet, Skein.Encircling.planarLift, inSpace,
        FramedLink.support, FramedLink.emptyLink, FramedLink.map, petalSize]
    · obtain ⟨a, x, hx⟩ := exists_mk_mem_range_petalVector hg hδA hδ L
      exact Submodule.mem_iSup_of_mem a ⟨x, congrArg Submodule.Quotient.mk hx⟩

end Canon.BHMVPlanar

end
