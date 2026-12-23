import Canon.Other.Proofs.Lemmas.Skein.FramingParity.LocalAngles
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Existence

/-!
# The sign of the framings under the skein relations

At a Kauffman triple the sign of the framings of the crossing is opposite to those of both
smoothings, and adding a trivial circle keeps it. So at a parameter with `A + A⁻¹ = -1` it is a
linear form on the skein module of space.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.FrameParity

section Pairing

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] {f : C(X, framedLines)}

lemma gain_ne_zero (f : C(X, framedLines)) (p q : X) : gain f p q ≠ 0 :=
  Units.ne_zero _

lemma gain_pow_four (f : C(X, framedLines)) (p q : X) : gain f p q ^ 4 = 1 := by
  rw [gain, ← Units.val_pow_eq_pow_val,
    (_root_.mem_rootsOfUnity 4 _).1 (transport monodromyHom f p q).2, Units.val_one]

lemma gain_self (f : C(X, framedLines)) (p : X) : gain f p p = 1 := by
  simp [gain]

lemma gain_symm (f : C(X, framedLines)) (p q : X) : gain f q p = (gain f p q)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [gain_mul, gain_self])

lemma gain_eq_div (f : C(X, framedLines)) (o p q : X) : gain f p q = gain f o q / gain f o p := by
  rw [eq_div_iff (gain_ne_zero f o p), mul_comm, gain_mul]

lemma transport_frameRep (f : C(X, framedLines)) (p q : X) :
    transport frameRep f p q =
      diagMatrix ((transport monodromyHom f p q : rootsOfUnity 4 ℂ) : ℂˣ) := by
  simp [transport, pathValue, frameRep]

lemma slTrace_diagMatrix (z : ℂˣ) : slTrace (diagMatrix z) = (z : ℂ) + (z : ℂ)⁻¹ := by
  show Matrix.trace !![(z : ℂ), 0; 0, ((z⁻¹ : ℂˣ) : ℂ)] = _
  simp [Matrix.trace_fin_two]

lemma sq_eq_one_of_trace_ne_zero {u : ℂ} (h4 : u ^ 4 = 1) (h : u + u⁻¹ ≠ 0) : u ^ 2 = 1 := by
  have hu : u ≠ 0 := fun h0 => by simp [h0] at h4
  have : (u ^ 2 - 1) * (u ^ 2 + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 this with h' | h'
  · exact sub_eq_zero.1 h'
  · exact absurd (by field_simp; linear_combination h') h

variable {U P : Set framedLines} {L₁ L₂ : FramedLink 𝓘(ℝ, Ambient) framedLines}
  {a b c d a' b' c' d' : X} {α₁ β₁ α₂ β₂ : C(ℝ, X)}

/-- The link whose arcs are closed up one by one and the link that joins them crosswise have
traces in the ratio `-k / 2`, where `k` is gained by moving the ends. -/
theorem linkTrace_pairing (h₁ : IsTwoArcLink f U P L₁ a b c d α₁ β₁)
    (h₂ : IsTwoArcLink f U P L₂ a' d' c' b' α₂ β₂) (ea : f a' = f a) (eb : f b' = f b)
    (ec : f c' = f c) (ed : f d' = f d) {Y Z : C(ℝ, framedLines)}
    (hY : IsOuterArc P {f a, f b, f c, f d} (f a) (f b) Y)
    (hZ : IsOuterArc P {f a, f b, f c, f d} (f c) (f d) Z) {k : ℂ} (hk : k ^ 2 = 1)
    (hkv : gain f d d' * gain f b b' = k * (gain f a a' * gain f c c'))
    (hne : linkTrace frameRep L₁ ≠ 0) :
    linkTrace frameRep L₂ = -(k / 2) * linkTrace frameRep L₁ := by
  have hS : f '' {a, b, c, d} = {f a, f b, f c, f d} := by simp [image_insert_eq]
  have hS' : f '' {a', d', c', b'} = {f a, f b, f c, f d} := by
    simp only [image_insert_eq, image_singleton, ea, eb, ec, ed]
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have hmem : ∀ x, x = f a ∨ x = f b ∨ x = f c ∨ x = f d →
      x ∈ ({f a, f b, f c, f d} : Set framedLines) := fun x hx => by simpa using hx
  have hne' : ∀ {p q : X} {α β : C(ℝ, X)}, Disjoint (f.comp α '' Icc 0 1) (f.comp β '' Icc 0 1) →
      p ∈ α '' {0, 1} → q ∈ β '' {0, 1} → f p ≠ f q := by
    rintro p q α β hdisj ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ e
    have hI : ∀ r ∈ ({0, 1} : Set ℝ), r ∈ Icc (0 : ℝ) 1 := by
      rintro r (rfl | rfl) <;> simp
    exact hdisj.notMem_of_mem_left ⟨s, hI s hs, rfl⟩ ⟨t, hI t ht, e.symm⟩
  have hac : f a ≠ f c :=
    hne' h₁.disjoint ⟨0, by simp, h₁.source_left⟩ ⟨0, by simp, h₁.source_right⟩
  have had : f a ≠ f d :=
    hne' h₁.disjoint ⟨0, by simp, h₁.source_left⟩ ⟨1, by simp, h₁.target_right⟩
  have hbc : f b ≠ f c :=
    hne' h₁.disjoint ⟨1, by simp, h₁.target_left⟩ ⟨0, by simp, h₁.source_right⟩
  have hbd : f b ≠ f d :=
    hne' h₁.disjoint ⟨1, by simp, h₁.target_left⟩ ⟨1, by simp, h₁.target_right⟩
  set r := partTrace frameRep P L₁
  have hr : partTrace frameRep P L₂ = r :=
    partTrace_eq h₂.subset_image h₁.subset_image
  set u := gain f b a * gain Y 0 1
  set v := gain f d c * gain Z 0 1
  set w := gain f a' d' * (gain Z 0 1)⁻¹ * gain f c' b' * (gain Y 0 1)⁻¹
  have e₁ : linkTrace frameRep L₁ = r * ((u + u⁻¹) * (v + v⁻¹)) := by
    have h := h₁.cases (ρ := frameRep)
    rw [hS] at h
    rcases h with ⟨Y', Z', hY', hZ', e⟩ | ⟨Y', -, hY', -, -⟩ | ⟨Y', -, hY', -, -⟩
    · rw [e, hY.transport_unique hY', hZ.transport_unique hZ', transport_frameRep,
        transport_frameRep, transport_frameRep, transport_frameRep, ← map_mul, ← map_mul,
        slTrace_diagMatrix, slTrace_diagMatrix, Units.val_mul, Units.val_mul]
      rfl
    · exact absurd (hY.reverse.target_eq_of_mem hY' (hmem _ (by tauto))) hac.symm
    · exact absurd (hY.reverse.target_eq_of_mem hY' (hmem _ (by tauto))) had.symm
  have e₂ : linkTrace frameRep L₂ = r * -(w + w⁻¹) := by
    have h := h₂.cases (ρ := frameRep)
    rw [hS', hr, ea, eb, ec, ed] at h
    rcases h with ⟨Y', -, hY', -, -⟩ | ⟨Y', Z', hY', hZ', e⟩ | ⟨Y', -, hY', -, -⟩
    · exact absurd (hY.target_eq_of_mem hY' (hmem _ (by tauto))) hbd.symm
    · rw [e, hZ.reverse.transport_unique hY', hY.reverse.transport_unique hZ',
        IsOuterArc.transport_reverse, IsOuterArc.transport_reverse, transport_frameRep,
        transport_frameRep, transport_frameRep, transport_frameRep, ← map_inv, ← map_inv,
        ← map_mul, ← map_mul, ← map_mul, slTrace_diagMatrix]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      rfl
    · exact absurd (hZ.reverse.target_eq_of_mem hY' (hmem _ (by tauto))) hbc
  have hu4 : u ^ 4 = 1 := by rw [mul_pow, gain_pow_four, gain_pow_four, one_mul]
  have hv4 : v ^ 4 = 1 := by rw [mul_pow, gain_pow_four, gain_pow_four, one_mul]
  rw [e₁] at hne
  have hu := sq_eq_one_of_trace_ne_zero hu4 (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne).2).1
  have hv := sq_eq_one_of_trace_ne_zero hv4 (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne).2).2
  have hu0 : u ≠ 0 := mul_ne_zero (gain_ne_zero _ _ _) (gain_ne_zero _ _ _)
  have hv0 : v ≠ 0 := mul_ne_zero (gain_ne_zero _ _ _) (gain_ne_zero _ _ _)
  have hk0 : k ≠ 0 := fun h => by simp [h] at hk
  have hw : w * (u * v) = k := by
    have hF := fun p => gain_ne_zero f a p
    have hA := gain_ne_zero Y 0 1
    have hB := gain_ne_zero Z 0 1
    rw [gain_eq_div f a d d', gain_eq_div f a b b', gain_eq_div f a a a', gain_eq_div f a c c']
      at hkv
    simp only [w, u, v]
    rw [gain_eq_div f a a' d', gain_eq_div f a c' b', gain_eq_div f a b a, gain_eq_div f a d c]
    have := hF a; have := hF b; have := hF c; have := hF d
    have := hF a'; have := hF b'; have := hF c'; have := hF d'
    field_simp at hkv ⊢
    linear_combination hkv
  have hinv : ∀ z : ℂ, z ^ 2 = 1 → z⁻¹ = z := fun z hz =>
    inv_eq_of_mul_eq_one_left (by linear_combination hz)
  have hw' : w = k * (u * v) := by
    linear_combination (u * v) * hw - w * (v ^ 2) * hu - w * hv
  rw [e₁, e₂, hinv u hu, hinv v hv, hinv w (by rw [hw', mul_pow, mul_pow, hk, hu, hv]; ring), hw']
  ring

end Pairing

variable {o : ManifoldOrientation (𝓡 3) E3} {φ : E3 → E3} {K : Set (TangentBundle (𝓡 3) E3)}
  {S S' : Set E3} {L L' : FramedLink (𝓡 3) E3} {α β α' β' : C(ℝ, E3)} {ϑ η ϑ' η' : C(ℝ, ℝ)}

/-- Links that agree with two models with the same framed ends have the same framed lines outside
the cube. -/
lemma outside_subset (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K S L)
    (h' : AgreesWith φ K S' L') (hS : S ∩ modelBox = α '' Ioo 0 1 ∪ β '' Ioo 0 1)
    {P : Set framedLines}
    (hT : IsTwoArcLink (chartLine hφ) (overBox φ) P (liftLink L)
      (liftArc α ϑ 0) (liftArc α ϑ 1) (liftArc β η 0) (liftArc β η 1) (liftArc α ϑ) (liftArc β η))
    (hends : chartLine hφ '' {liftArc α ϑ 0, liftArc α ϑ 1, liftArc β η 0, liftArc β η 1} ⊆
      (liftLink L').image) :
    (liftLink L).image ∩ (overBox φ)ᶜ ⊆ (liftLink L').image ∩ (overBox φ)ᶜ := by
  rintro p ⟨hp, hbox⟩
  refine ⟨?_, hbox⟩
  have hxL : p.1.1 ∈ L.image := by
    obtain ⟨i, t, rfl⟩ := mem_image_liftLink.1 hp
    exact FramedLink.mem_image.2 ⟨i, t, rfl⟩
  have hxK : p.1.1 ∈ Bundle.TotalSpace.proj '' K := by
    rw [image_of_agreesWith h] at hxL
    exact hxL.resolve_right fun ⟨q, hq, e⟩ => hbox ⟨q, hq.2, e⟩
  by_cases hpT : p.1.1 ∈ φ '' (α '' Icc 0 1 ∪ β '' Icc 0 1)
  · obtain ⟨_, (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩), e⟩ := hpT
    · rw [eq_of_fst_eq hp (hT.image_left_subset ⟨s, hs, rfl⟩) e.symm]
      refine hends ⟨_, ?_, rfl⟩
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · simp
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · simp
      exact absurd ⟨α s, (hS.symm ▸ .inl (mem_image_of_mem α ⟨h0, h1⟩) : α s ∈ S ∩ modelBox).2, e⟩
        hbox
    · rw [eq_of_fst_eq hp (hT.swap.image_left_subset ⟨s, hs, rfl⟩) e.symm]
      refine hends ⟨_, ?_, rfl⟩
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · simp
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · simp
      exact absurd ⟨β s, (hS.symm ▸ .inr (mem_image_of_mem β ⟨h0, h1⟩) : β s ∈ S ∩ modelBox).2, e⟩
        hbox
  · exact mem_liftLink_of_agreesWith h h'
      ((((isCompact_Icc.image α.continuous).union (isCompact_Icc.image β.continuous)).image
        hφ.1.continuous).isClosed)
      (hS ▸ union_subset_union (image_mono Ioo_subset_Icc_self) (image_mono Ioo_subset_Icc_self))
      hp hxK hpT

/-- A positive factor keeps the sign of the framings. -/
lemma frameSign_eq_of_pos {c : ℝ} (hc : 0 < c)
    (h : linkTrace frameRep (liftLink L') = (c : ℂ) * linkTrace frameRep (liftLink L)) :
    frameSign L' = frameSign L := by
  simp only [frameSign, h, Complex.re_ofReal_mul, mul_pos_iff_of_pos_left hc]

/-- A negative factor changes the sign of the framings. -/
lemma frameSign_eq_neg_of_neg {c : ℝ} (hc : c < 0)
    (h : linkTrace frameRep (liftLink L') = (c : ℂ) * linkTrace frameRep (liftLink L)) :
    frameSign L' = -frameSign L := by
  obtain ⟨r, hr, e⟩ := exists_linkTrace_liftLink L
  rw [frameSign, frameSign, h, e, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  rcases lt_or_gt_of_ne hr with hr | hr
  · rw [if_pos (mul_pos_of_neg_of_neg hc hr), if_neg (by linarith), neg_neg]
  · rw [if_neg (by nlinarith), if_pos hr]

/-- The signs of three lifted links that join four framed ends as the crossing and its smoothings
do, where turning each of the second pair round gains `t`. -/
lemma frameSign_of_twoArc {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    {F : C(X, framedLines)} {U P : Set framedLines} {L LA LB : FramedLink (𝓡 3) E3}
    {a b c d c' d' : X} {α₁ β₁ α₂ β₂ α₃ β₃ : C(ℝ, X)} (ec : F c' = F c) (ed : F d' = F d) {t : ℂ}
    (ht : t ^ 2 = -1) (htc : gain F c' c = t) (htd : gain F d' d = t)
    (h₁ : IsTwoArcLink F U P (liftLink L) a b c d α₁ β₁)
    (h₂ : IsTwoArcLink F U P (liftLink LA) a d c b α₂ β₂)
    (h₃ : IsTwoArcLink F U P (liftLink LB) a c' d' b α₃ β₃) :
    frameSign L = -frameSign LA ∧ frameSign LB = frameSign LA := by
  set E : Set framedLines := {F a, F b, F c, F d}
  have hneT : ∀ N : FramedLink (𝓡 3) E3, linkTrace frameRep (liftLink N) ≠ 0 := fun N => by
    obtain ⟨r, hr, e⟩ := exists_linkTrace_liftLink N
    rw [e]; exact Complex.ofReal_ne_zero.2 hr
  have opp : ∀ {N N'}, linkTrace frameRep (liftLink N') =
      -((1 : ℂ) / 2) * linkTrace frameRep (liftLink N) → frameSign N' = -frameSign N := fun e =>
    frameSign_eq_neg_of_neg (c := -(1 / 2)) (by norm_num) (e.trans (by norm_num))
  have same : ∀ {N N'}, linkTrace frameRep (liftLink N') =
      -((-1 : ℂ) / 2) * linkTrace frameRep (liftLink N) → frameSign N' = frameSign N := fun e =>
    frameSign_eq_of_pos (c := 1 / 2) (by norm_num) (e.trans (by norm_num))
  have hsc : gain F c c' = t⁻¹ := by rw [gain_symm, htc]
  have hsd : gain F d d' = t⁻¹ := by rw [gain_symm, htd]
  have hend : F '' {a, b, c, d} = E := by simp [E, image_insert_eq]
  rcases h₁.cases (ρ := frameRep) with ⟨Y, Z, hY, hZ, -⟩ | ⟨Y, Z, hY, hZ, -⟩ | ⟨Y, Z, hY, hZ, -⟩
  all_goals rw [hend] at hY hZ
  · have eA := opp (linkTrace_pairing h₁ h₂ rfl rfl rfl rfl hY hZ (one_pow 2) (by simp [gain_self])
      (hneT L))
    have hE : E = {F a, F b, F d, F c} := by
      ext x; simp only [E, mem_insert_iff, mem_singleton_iff]; tauto
    rw [hE] at hY hZ
    have eB := opp (linkTrace_pairing h₁.reverse_right h₃ rfl rfl ed ec hY hZ.reverse (one_pow 2)
      (by rw [gain_self, gain_self, hsc, hsd]; ring) (hneT L))
    exact ⟨by rw [eA, neg_neg], by rw [eB, eA]⟩
  · have hE : E = {F a, F d, F c, F b} := by
      ext x; simp only [E, mem_insert_iff, mem_singleton_iff]; tauto
    rw [hE] at hY hZ
    have eL := opp (linkTrace_pairing h₂ h₁ rfl rfl rfl rfl hZ.reverse hY.reverse (one_pow 2)
      (by simp [gain_self]) (hneT LA))
    have hE' : ({F a, F d, F c, F b} : Set framedLines) = {F a, F d, F b, F c} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [hE'] at hY hZ
    have eB := same (linkTrace_pairing h₂.reverse_right h₃.reverse_right rfl ed rfl ec hZ.reverse hY
      (k := -1) neg_one_sq
      (by rw [gain_self, gain_self, hsc, hsd, ← mul_inv, ← pow_two, ht]; norm_num) (hneT LA))
    exact ⟨eL, eB⟩
  · have hE : E = {F a, F c', F d', F b} := by
      ext x; simp only [E, ec, ed, mem_insert_iff, mem_singleton_iff]; tauto
    rw [hE] at hY hZ
    rw [← ed] at hY
    rw [← ec] at hZ
    have eL := opp (linkTrace_pairing h₃ h₁.reverse_right rfl ec.symm ed.symm rfl hZ.reverse
      hY.reverse (one_pow 2) (by rw [gain_self, gain_self, htc, htd]; ring) (hneT LB))
    have hE' : ({F a, F c', F d', F b} : Set framedLines) = {F a, F c', F b, F d'} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [hE'] at hY hZ
    have eA := same (linkTrace_pairing h₃.reverse_right h₂.reverse_right rfl ec.symm rfl ed.symm
      hZ.reverse hY (k := -1) neg_one_sq
      (by rw [gain_self, gain_self, htc, htd, ← pow_two, ht]; norm_num) (hneT LB))
    exact ⟨by rw [eL, eA], eA.symm⟩


/-- The west end of the strands, with its direction. -/
def westEnd : E3 × ℝ := (modelPoint (-1) 0 0, 0)

/-- The east end of the strands, with its direction. -/
def eastEnd : E3 × ℝ := (modelPoint 1 0 0, 0)

/-- The south end of the strands, with its direction towards the north. -/
def southEnd : E3 × ℝ := (modelPoint 0 (-1) 0, π / 2)

/-- The north end of the strands, with its direction towards the north. -/
def northEnd : E3 × ℝ := (modelPoint 0 1 0, π / 2)

/-- The south end of the strands, with its direction towards the south. -/
def southEnd' : E3 × ℝ := (modelPoint 0 (-1) 0, -(π / 2))

/-- The north end of the strands, with its direction towards the south. -/
def northEnd' : E3 × ℝ := (modelPoint 0 1 0, -(π / 2))

lemma halfTurn_southEnd' : halfTurn southEnd' = southEnd :=
  Prod.ext rfl (by simp [halfTurn, southEnd', southEnd]; ring)

lemma halfTurn_northEnd' : halfTurn northEnd' = northEnd :=
  Prod.ext rfl (by simp [halfTurn, northEnd', northEnd]; ring)

lemma notMem_modelBox_end {p : E3}
    (hp : p ∈ ({westEnd.1, eastEnd.1, southEnd.1, northEnd.1} : Set E3)) : p ∉ modelBox := by
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  intro hbox
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp [westEnd, eastEnd, southEnd, northEnd, modelPoint_mem_modelBox] at hbox

lemma bend_one : bend 1 = 0 := bend_eq_zero (by norm_num)

lemma liftArc_overArc :
    liftArc overArc (ContinuousMap.const ℝ 0) 0 = westEnd ∧
      liftArc overArc (ContinuousMap.const ℝ 0) 1 = eastEnd := by
  norm_num [liftArc, overArc, westEnd, eastEnd, bend_one]

lemma liftArc_underArc :
    liftArc underArc (ContinuousMap.const ℝ (π / 2)) 0 = southEnd ∧
      liftArc underArc (ContinuousMap.const ℝ (π / 2)) 1 = northEnd := by
  norm_num [liftArc, underArc, southEnd, northEnd]

lemma liftArc_smoothingArc_neg :
    liftArc (smoothingArc (-1)) (smoothingAngle (-1)) 0 = westEnd ∧
      liftArc (smoothingArc (-1)) (smoothingAngle (-1)) 1 = northEnd := by
  norm_num [liftArc, smoothingArc, smoothingAngle_zero, smoothingAngle_one, smoothingWidth_ends,
    westEnd, northEnd]

lemma liftArc_smoothingArc_pos :
    liftArc (smoothingArc 1) (smoothingAngle 1) 0 = southEnd ∧
      liftArc (smoothingArc 1) (smoothingAngle 1) 1 = eastEnd := by
  norm_num [liftArc, smoothingArc, smoothingAngle_zero, smoothingAngle_one, smoothingWidth_ends,
    southEnd, eastEnd]

lemma liftArc_flip_neg :
    liftArc (flipSecond.comp (smoothingArc (-1))) (-smoothingAngle (-1)) 0 = westEnd ∧
      liftArc (flipSecond.comp (smoothingArc (-1))) (-smoothingAngle (-1)) 1 = southEnd' := by
  norm_num [liftArc, flipSecond, smoothingArc, smoothingAngle_zero, smoothingAngle_one,
    smoothingWidth_ends, westEnd, southEnd']

lemma liftArc_flip_pos :
    liftArc (flipSecond.comp (smoothingArc 1)) (-smoothingAngle 1) 0 = northEnd' ∧
      liftArc (flipSecond.comp (smoothingArc 1)) (-smoothingAngle 1) 1 = eastEnd := by
  norm_num [liftArc, flipSecond, smoothingArc, smoothingAngle_zero, smoothingAngle_one,
    smoothingWidth_ends, northEnd', eastEnd]

lemma twoArc_crossing (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K crossingModel L) :
    IsTwoArcLink (chartLine hφ) (overBox φ) ((liftLink L).image ∩ (overBox φ)ᶜ) (liftLink L)
      westEnd eastEnd southEnd northEnd (liftArc overArc (ContinuousMap.const ℝ 0))
      (liftArc underArc (ContinuousMap.const ℝ (π / 2))) := by
  have e := isTwoArcLink_liftLink hφ h crossingModel_inter_modelBox
    (fun u _ v _ e => by have := congrArg (· 0) e; simp [overArc] at this; linarith)
    (fun u _ v _ e => by have := congrArg (· 1) e; simp [underArc] at this; linarith)
    (fun u v e => by
      have h0 := congrArg (· 0) e; have h2 := congrArg (· 2) e
      simp [overArc, underArc] at h0 h2
      exact absurd h2 (by rw [h0]; exact (bend_pos (by norm_num)).ne'))
    (fun p hp => notMem_modelBox_end (by
      rw [← liftArc_overArc.1, ← liftArc_overArc.2, ← liftArc_underArc.1, ← liftArc_underArc.2]
      exact hp))
    hasTangency_overArc hasTangency_underArc
  rwa [liftArc_overArc.1, liftArc_overArc.2, liftArc_underArc.1, liftArc_underArc.2] at e

lemma twoArc_smoothingA (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K smoothingModelA L) :
    IsTwoArcLink (chartLine hφ) (overBox φ) ((liftLink L).image ∩ (overBox φ)ᶜ) (liftLink L)
      westEnd northEnd southEnd eastEnd (liftArc (smoothingArc (-1)) (smoothingAngle (-1)))
      (liftArc (smoothingArc 1) (smoothingAngle 1)) := by
  have e := isTwoArcLink_liftLink hφ h smoothingModelA_inter_modelBox
    (injective_smoothingArc _).injOn (injective_smoothingArc _).injOn smoothingArc_ne
    (fun p hp => notMem_modelBox_end (by
      rw [← liftArc_smoothingArc_neg.1, ← liftArc_smoothingArc_neg.2,
        ← liftArc_smoothingArc_pos.1, ← liftArc_smoothingArc_pos.2]
      simp only [liftArc, ContinuousMap.coe_mk, mem_insert_iff, mem_singleton_iff] at hp ⊢
      tauto))
    (hasTangency_smoothingArc (-1)) (hasTangency_smoothingArc 1)
  rwa [liftArc_smoothingArc_neg.1, liftArc_smoothingArc_neg.2,
    liftArc_smoothingArc_pos.1, liftArc_smoothingArc_pos.2] at e

lemma twoArc_smoothingB (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K smoothingModelB L) :
    IsTwoArcLink (chartLine hφ) (overBox φ) ((liftLink L).image ∩ (overBox φ)ᶜ) (liftLink L)
      westEnd southEnd' northEnd' eastEnd
      (liftArc (flipSecond.comp (smoothingArc (-1))) (-smoothingAngle (-1)))
      (liftArc (flipSecond.comp (smoothingArc 1)) (-smoothingAngle 1)) := by
  have e := isTwoArcLink_liftLink hφ h smoothingModelB_inter_modelBox
    (injective_flipSecond.comp (injective_smoothingArc _)).injOn
    (injective_flipSecond.comp (injective_smoothingArc _)).injOn
    (fun u v e => smoothingArc_ne u v (injective_flipSecond e))
    (fun p hp => notMem_modelBox_end (by
      rw [← liftArc_flip_neg.1, show southEnd.1 = southEnd'.1 from rfl, ← liftArc_flip_neg.2,
        show northEnd.1 = northEnd'.1 from rfl, ← liftArc_flip_pos.1, ← liftArc_flip_pos.2]
      simp only [liftArc, ContinuousMap.coe_mk, mem_insert_iff, mem_singleton_iff] at hp ⊢
      tauto))
    (hasTangency_smoothingArc (-1)).flipSecond (hasTangency_smoothingArc 1).flipSecond
  rwa [liftArc_flip_neg.1, liftArc_flip_neg.2, liftArc_flip_pos.1, liftArc_flip_pos.2] at e

/-- At a Kauffman triple the crossing has the sign opposite to both smoothings. -/
theorem frameSign_kauffmanTriple {L LA LB : FramedLink (𝓡 3) E3}
    (h : IsKauffmanTriple o L LA LB) :
    frameSign L = -frameSign LA ∧ frameSign LB = frameSign LA := by
  obtain ⟨φ, K, hφ, hL, hA, hB⟩ := h
  let F := chartLine hφ
  let a := westEnd
  let b := eastEnd
  let c := southEnd
  let d := northEnd
  let c' := southEnd'
  let d' := northEnd'
  have ec : F c' = F c :=
    (chartLine_halfTurn hφ southEnd').symm.trans (congrArg F halfTurn_southEnd')
  have ed : F d' = F d :=
    (chartLine_halfTurn hφ northEnd').symm.trans (congrArg F halfTurn_northEnd')
  set t := gain F 0 (halfTurn 0)
  have ht : t ^ 2 = -1 := gain_halfTurn_sq hφ
  have htc : gain F c' c = t :=
    (congrArg (gain F southEnd') halfTurn_southEnd'.symm).trans (gain_halfTurn hφ southEnd')
  have htd : gain F d' d = t :=
    (congrArg (gain F northEnd') halfTurn_northEnd'.symm).trans (gain_halfTurn hφ northEnd')
  have h₁ := twoArc_crossing hφ hL
  have h₂ := twoArc_smoothingA hφ hA
  have h₃ := twoArc_smoothingB hφ hB
  set E : Set framedLines := {F a, F b, F c, F d}
  -- the ends lie on all three lifts, so the framed lines outside the cube are the same
  have hE₁ : E ⊆ (liftLink L).image := by
    rintro _ (rfl | rfl | rfl | rfl)
    · exact h₁.image_left_subset ⟨0, by simp, congrArg F h₁.source_left⟩
    · exact h₁.image_left_subset ⟨1, by simp, congrArg F h₁.target_left⟩
    · exact h₁.swap.image_left_subset ⟨0, by simp, congrArg F h₁.source_right⟩
    · exact h₁.swap.image_left_subset ⟨1, by simp, congrArg F h₁.target_right⟩
  have hE₂ : E ⊆ (liftLink LA).image := by
    rintro _ (rfl | rfl | rfl | rfl)
    · exact h₂.image_left_subset ⟨0, by simp, congrArg F h₂.source_left⟩
    · exact h₂.swap.image_left_subset ⟨1, by simp, congrArg F h₂.target_right⟩
    · exact h₂.swap.image_left_subset ⟨0, by simp, congrArg F h₂.source_right⟩
    · exact h₂.image_left_subset ⟨1, by simp, congrArg F h₂.target_left⟩
  have hE₃ : E ⊆ (liftLink LB).image := by
    rintro _ (rfl | rfl | rfl | rfl)
    · exact h₃.image_left_subset ⟨0, by simp, congrArg F h₃.source_left⟩
    · exact h₃.swap.image_left_subset ⟨1, by simp, congrArg F h₃.target_right⟩
    · exact h₃.image_left_subset ⟨1, by simp, (congrArg F h₃.target_left).trans ec⟩
    · exact h₃.swap.image_left_subset ⟨0, by simp, (congrArg F h₃.source_right).trans ed⟩
  have hsub : ∀ {S : Set framedLines} {p q r s : E3 × ℝ}, E ⊆ S → F p ∈ E → F q ∈ E → F r ∈ E →
      F s ∈ E → F '' {p, q, r, s} ⊆ S := by
    rintro S p q r s hS hp hq hr hs _ ⟨x, (rfl | rfl | rfl | rfl), rfl⟩
    exacts [hS hp, hS hq, hS hr, hS hs]
  have ha : F a ∈ E := by simp [E]
  have hb : F b ∈ E := by simp [E]
  have hc : F c ∈ E := by simp [E]
  have hd : F d ∈ E := by simp [E]
  have hA' : (liftLink LA).image ∩ (overBox φ)ᶜ = (liftLink L).image ∩ (overBox φ)ᶜ :=
    subset_antisymm
      (outside_subset hφ hA hL smoothingModelA_inter_modelBox
        (by
          rw [liftArc_smoothingArc_neg.1, liftArc_smoothingArc_neg.2, liftArc_smoothingArc_pos.1,
            liftArc_smoothingArc_pos.2]
          exact h₂)
        (by
          rw [liftArc_smoothingArc_neg.1, liftArc_smoothingArc_neg.2, liftArc_smoothingArc_pos.1,
            liftArc_smoothingArc_pos.2]
          exact hsub hE₁ ha hd hc hb))
      (outside_subset hφ hL hA crossingModel_inter_modelBox
        (by
          rw [liftArc_overArc.1, liftArc_overArc.2, liftArc_underArc.1, liftArc_underArc.2]
          exact h₁)
        (by
          rw [liftArc_overArc.1, liftArc_overArc.2, liftArc_underArc.1, liftArc_underArc.2]
          exact hsub hE₂ ha hb hc hd))
  have hB' : (liftLink LB).image ∩ (overBox φ)ᶜ = (liftLink L).image ∩ (overBox φ)ᶜ :=
    subset_antisymm
      (outside_subset hφ hB hL smoothingModelB_inter_modelBox
        (by
          rw [liftArc_flip_neg.1, liftArc_flip_neg.2, liftArc_flip_pos.1, liftArc_flip_pos.2]
          exact h₃)
        (by
          rw [liftArc_flip_neg.1, liftArc_flip_neg.2, liftArc_flip_pos.1, liftArc_flip_pos.2]
          exact hsub hE₁ ha (ec ▸ hc) (ed ▸ hd) hb))
      (outside_subset hφ hL hB crossingModel_inter_modelBox
        (by
          rw [liftArc_overArc.1, liftArc_overArc.2, liftArc_underArc.1, liftArc_underArc.2]
          exact h₁)
        (by
          rw [liftArc_overArc.1, liftArc_overArc.2, liftArc_underArc.1, liftArc_underArc.2]
          exact hsub hE₃ ha hb hc hd))
  rw [hA'] at h₂
  rw [hB'] at h₃
  exact frameSign_of_twoArc ec ed ht htc htd h₁ h₂ h₃

lemma exists_int_of_forall (g : C(ℝ, ℝ)) (h : ∀ x, ∃ k : ℤ, g x = k) :
    ∃ k : ℤ, ∀ x, g x = k := by
  choose n hn using h
  have hn' : Continuous n := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 (by
    rw [show ((↑) : ℤ → ℝ) ∘ n = g from funext fun x => (hn x).symm]; exact g.continuous)
  exact ⟨n 0, fun x => by rw [hn x, PreconnectedSpace.constant inferInstance hn' (x := x)]⟩

/-- Two circuits with the same points have the same trace. -/
lemma loopTrace_eq_of_range_eq {M R : Type*} [TopologicalSpace M] [T2Space M]
    [PathConnectedSpace M] [CommRing R] {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) R} {c c' : C(ℝ, M)}
    (hc : IsCircuit c) (hc' : IsCircuit c') (h : range c = range c') :
    loopTrace ρ c = loopTrace ρ c' := by
  obtain ⟨a, ha⟩ := h.subset (mem_range_self 0)
  obtain ⟨θ, -, hθ⟩ := hc'.exists_lift c h.subset ha
  obtain ⟨b, hb⟩ := h.symm.subset (mem_range_self 0)
  obtain ⟨η, -, hη⟩ := hc.exists_lift c' h.symm.subset hb
  obtain ⟨k, hk⟩ := exists_int_of_forall ⟨fun x => θ (x + 1) - θ x, by fun_prop⟩ fun x => by
    obtain ⟨k, hk⟩ := hc'.eq_add_int (θ x) (θ (x + 1)) (by rw [hθ, hθ, hc.periodic])
    exact ⟨k, by simp [hk]⟩
  obtain ⟨l, hl⟩ := exists_int_of_forall ⟨fun x => η (x + 1) - η x, by fun_prop⟩ fun x => by
    obtain ⟨k, hk⟩ := hc.eq_add_int (η x) (η (x + 1)) (by rw [hη, hη, hc'.periodic])
    exact ⟨k, by simp [hk]⟩
  obtain ⟨m, hm⟩ := exists_int_of_forall ⟨fun x => η (θ x) - x, by fun_prop⟩ fun x => by
    obtain ⟨k, hk⟩ := hc.eq_add_int x (η (θ x)) (by rw [hη, hθ])
    exact ⟨k, by simp [hk]⟩
  simp only [ContinuousMap.coe_mk] at hk hl hm
  have hint : ∀ (n : ℤ) x, η (x + n) = η x + n * l := fun n x => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have := hl (x + (n : ℤ))
      push_cast at ih this ⊢
      rw [← add_assoc]; linarith
    | pred n ih =>
      have := hl (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      push_cast at ih this ⊢
      rw [show x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) by ring] at this
      linarith
  have hk0 := hk 0
  rw [zero_add] at hk0
  have h1 := hm 1
  rw [show θ 1 = θ 0 + k by linarith, hint] at h1
  have hkl : k * l = 1 := by
    have h0 := hm 0
    have : ((k * l : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  rw [← ContinuousMap.ext (f := c'.comp θ) (g := c) hθ]
  refine loopTrace_comp hc'.periodic θ ?_
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkl with rfl | rfl
  · exact .inl (by push_cast at hk0; linarith)
  · exact .inr (by push_cast at hk0; linarith)

/-- A point of the round circle with the direction of its tangent. -/
def circleDirection : C(ℝ, E3 × ℝ) :=
  ⟨fun u => (circlePoint (2 * π * u), 2 * π * u + π / 2), by fun_prop⟩

/-- The framed lines of the round circle in a chart. -/
def circleLine (hφ : IsPositiveEmbedding o φ) : C(ℝ, framedLines) :=
  (chartLine hφ).comp circleDirection

lemma circleDirection_add_one (u : ℝ) :
    circleDirection (u + 1) = halfTurn (halfTurn (circleDirection u)) := by
  refine Prod.ext ?_ ?_
  · show circlePoint (2 * π * (u + 1)) = circlePoint (2 * π * u)
    simp [circlePoint, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · show 2 * π * (u + 1) + π / 2 = 2 * π * u + π / 2 + π + π
    ring

lemma circleLine_periodic (hφ : IsPositiveEmbedding o φ) :
    Function.Periodic (circleLine hφ) 1 := fun u => by
  rw [circleLine, ContinuousMap.comp_apply, circleDirection_add_one, chartLine_halfTurn,
    chartLine_halfTurn]
  rfl

lemma exists_int_of_circlePoint_eq {s t : ℝ}
    (e : circlePoint (2 * π * s) = circlePoint (2 * π * t)) : ∃ k : ℤ, t = s + k := by
  have h0 := congrArg (fun p : E3 => p 0) e
  have h1 := congrArg (fun p : E3 => p 1) e
  simp [circlePoint] at h0 h1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (2 * π * t) = Circle.exp (2 * π * s) by
    refine Subtype.ext (Complex.ext ?_ ?_)
    · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]; linarith
    · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]; linarith)
  exact ⟨m, mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) (by linear_combination hm)⟩

lemma isCircuit_circleLine (hφ : IsPositiveEmbedding o φ) : IsCircuit (circleLine hφ) :=
  ⟨circleLine_periodic hφ, fun _ _ e => exists_int_of_circlePoint_eq
    (hφ.1.injective (congrArg (fun p : framedLines => p.1.1) e))⟩

lemma loopTrace_circleLine (hφ : IsPositiveEmbedding o φ) :
    loopTrace frameRep (circleLine hφ) = -2 := by
  have e : gain (chartLine hφ) (circleDirection 0) (circleDirection 1) = -1 := by
    rw [show circleDirection 1 = halfTurn (halfTurn (circleDirection 0)) by
        simpa using circleDirection_add_one 0,
      ← gain_mul (chartLine hφ) (circleDirection 0) (halfTurn (circleDirection 0)),
      gain_halfTurn hφ (circleDirection 0), gain_halfTurn hφ (halfTurn (circleDirection 0)),
      ← pow_two, gain_halfTurn_sq]
  rw [loopTrace, circleLine, transport_comp, slTrace_transport, e]
  norm_num

lemma exists_circleLine_eq (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K unknotModel L)
    {i : Fin L.numComponents} {t₀ : ℝ} (hm : L.curve i t₀ ∈ φ '' unknotModel) :
    ∃ u, circleLine hφ u = framedLine (L.curve i t₀) (independent_framing L i t₀) := by
  obtain ⟨q, hq, e⟩ := hm
  obtain ⟨θ, rfl⟩ : q ∈ range circlePoint := range_circlePoint.symm ▸ hq
  refine ⟨θ / (2 * π), ?_⟩
  have e2 : 2 * π * (θ / (2 * π)) = θ := by field_simp
  rw [framedLine_of_subset hφ h isClosed_empty
    (inter_subset_left.trans (range_circlePoint ▸ subset_union_left))
    (unknotModel_subset_modelBox hq) (notMem_empty _) hasTangency_circlePoint e]
  refine congrArg (chartLine hφ) ?_
  simp only [circleDirection, ContinuousMap.coe_mk, e2]

/-- A component that runs over the whole round circle has trace `-2`. -/
lemma loopTrace_circleComponent (hφ : IsPositiveEmbedding o φ) (h : AgreesWith φ K unknotModel L)
    {j : Fin L.numComponents} (hj : φ '' unknotModel ⊆ range (L.curve j))
    (hjsub : range (L.curve j) ⊆ φ '' unknotModel) :
    loopTrace frameRep (curveMap (liftLink L) j) = -2 := by
  rw [← loopTrace_circleLine hφ]
  refine loopTrace_eq_of_range_eq (isCircuit_curveMap _ _) (isCircuit_circleLine hφ)
    (subset_antisymm ?_ ?_)
  · rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := exists_circleLine_eq hφ h (hjsub (mem_range_self t))
    exact ⟨u, hu.trans (curve_liftLink L j t).symm⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨t, ht⟩ := hj (show φ (circlePoint (2 * π * u)) ∈ φ '' unknotModel from
      mem_image_of_mem φ (range_circlePoint ▸ mem_range_self _))
    obtain ⟨u', hu'⟩ := exists_circleLine_eq hφ h (hjsub (mem_range_self t))
    refine ⟨t, (curve_liftLink L j t).trans (hu'.symm.trans ?_)⟩
    have e : φ (circlePoint (2 * π * u')) = φ (circlePoint (2 * π * u)) :=
      (congrArg (fun p : framedLines => p.1.1) hu').trans ht
    obtain ⟨k, rfl⟩ := exists_int_of_circlePoint_eq (hφ.1.injective e)
    simpa using ((circleLine_periodic hφ).int_mul k u').symm

/-- A trivial circle keeps the sign of the framings. -/
theorem frameSign_trivialCircle {L L' : FramedLink (𝓡 3) E3}
    (h : IsTrivialCircleExtension o L L') : frameSign L' = frameSign L := by
  classical
  obtain ⟨φ, hφ, hL'⟩ := h
  have hL : AgreesWith φ L.support ∅ L := ⟨hL'.1, by simp [localPiece]⟩
  have himg : L'.image = L.image ∪ φ '' unknotModel := by
    rw [image_of_agreesWith hL', inter_eq_left.2 unknotModel_subset_modelBox]
    rfl
  have hdisj : Disjoint L.image (φ '' unknotModel) :=
    hL'.1.mono_right (image_mono unknotModel_subset_modelBox)
  have hclosed : IsClosed (φ '' unknotModel) := by
    rw [← range_circlePoint, ← range_comp]
    have hp : Function.Periodic (φ ∘ circlePoint) (2 * π) := fun θ => by
      simp [circlePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]
    exact (Function.Periodic.compact_of_continuous hp (by positivity)
      (hφ.1.continuous.comp circlePoint.continuous)).isClosed
  -- the framed lines of `L` are among those of `L'`
  set P := (liftLink L).image with hP
  have hPsub : P ⊆ (liftLink L').image := fun p hp => by
    have hx : p.1.1 ∈ L.image := by
      obtain ⟨i, t, rfl⟩ := mem_image_liftLink.1 hp
      exact FramedLink.mem_image.2 ⟨i, t, rfl⟩
    exact mem_liftLink_of_agreesWith (T := ∅) hL hL' (by simp) (by simp) hp hx (by simp)
  have hPbase : ∀ {p : framedLines}, p ∈ (liftLink L').image → p.1.1 ∈ L.image → p ∈ P :=
    fun {p} hp hx => by
      obtain ⟨q, hq, e⟩ := exists_of_mem_image hx
      rwa [← eq_of_fst_eq (hPsub hq) hp e]
  -- the new component
  obtain ⟨j, hj⟩ := exists_component L' (S := φ '' unknotModel)
    ⟨_, modelPoint (1 / 2) 0 0, ⟨by norm_num, by simp⟩, rfl⟩
    (isPreconnected_unknotModel.image _ hφ.1.continuous.continuousOn)
    (himg ▸ subset_union_right)
  have hjsub : range (L'.curve j) ⊆ φ '' unknotModel := by
    intro x hx
    by_contra hxU
    have hsub : range (L'.curve j) ⊆ L.image ∪ φ '' unknotModel := by
      rw [← himg, L'.image_eq_iUnion]; exact subset_iUnion (fun k => range (L'.curve k)) j
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1
      (isConnected_range (L'.continuous_curve j)).isPreconnected _ _ (isClosed_image L) hclosed hsub
      ⟨x, hx, (hsub hx).resolve_right hxU⟩
      ⟨φ (circlePoint 0), hj ⟨_, range_circlePoint ▸ mem_range_self 0, rfl⟩,
        _, range_circlePoint ▸ mem_range_self 0, rfl⟩
    exact hdisj.notMem_of_mem_left hy hy'
  have hfilter : ∀ k : Fin L'.numComponents,
      ¬range ((liftLink L').curve k) ⊆ P ↔ k = j := fun k => by
    refine ⟨fun hk => ?_, ?_⟩
    · by_contra hkj
      refine hk ?_
      rintro _ ⟨t, rfl⟩
      refine hPbase (FramedLink.mem_image.2 ⟨k, t, rfl⟩) ?_
      rw [curve_liftLink]
      have hm : L'.curve k t ∈ L'.image := FramedLink.mem_image.2 ⟨k, t, rfl⟩
      exact (himg ▸ hm).resolve_right fun hm' =>
        (L'.disjoint_range_curve hkj).notMem_of_mem_left (mem_range_self t) (hj hm')
    · rintro rfl hsub
      obtain ⟨i, t, e⟩ := mem_image_liftLink.1 (hsub (mem_range_self 0))
      rw [curve_liftLink] at e
      exact hdisj.notMem_of_mem_left (FramedLink.mem_image.2 ⟨i, t, congrArg (fun p => p.1.1) e⟩)
        (hjsub (mem_range_self 0))
  have hloop := loopTrace_circleComponent hφ hL' hj hjsub
  refine frameSign_eq_of_pos (c := 2) two_pos ?_
  have hall : linkTrace frameRep (liftLink L) = partTrace frameRep P (liftLink L) := by
    rw [linkTrace, partTrace, Finset.filter_true_of_mem fun k _ => ?_]
    rw [hP, (liftLink L).image_eq_iUnion]
    exact subset_iUnion (fun k => range ((liftLink L).curve k)) k
  obtain ⟨j', hj'⟩ : ∃ j' : Fin (liftLink L').numComponents, j' = j := ⟨j, rfl⟩
  rw [hall, ← partTrace_eq (L := liftLink L') hPsub subset_rfl, linkTrace,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun k => range ((liftLink L').curve k) ⊆ P),
    show Finset.univ.filter (fun k => ¬range ((liftLink L').curve k) ⊆ P) = {j'} by
      ext k
      rw [Finset.mem_filter, Finset.mem_singleton, hj']
      exact ⟨fun h => (hfilter k).1 h.2, fun h => ⟨Finset.mem_univ _, (hfilter k).2 h⟩⟩,
    Finset.prod_singleton, hj', partTrace, mul_comm]
  exact congrArg (· * _) (by rw [hloop]; norm_num)

open scoped MatrixGroups in
/-- The negated trace `-2` of the trivial representation to the number of components. -/
theorem linkTrace_one (L : FramedLink (𝓡 3) E3) :
    linkTrace (1 : FundamentalGroup E3 0 →* SL(2, ℂ)) L = (-2) ^ L.numComponents := by
  rw [linkTrace, Finset.prod_eq_pow_card fun i _ => ?_, Finset.card_univ, Fintype.card_fin]
  simp [loopTrace, transport, pathValue, slTrace]

end Canon.Skein.FrameParity

namespace Canon.SkeinModule

open Skein FrameParity

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- At a parameter with `A + A⁻¹ = -1`, the linear form on the skein module of space that takes
the sign of the framings of each link. -/
def frameForm (o : ManifoldOrientation (𝓡 3) E3) (hA : (A : R) + ↑A⁻¹ = -1) :
    SkeinModule o R A →ₗ[R] R :=
  lift (fun L => ((frameSign L : ℤ) : R))
    (fun L L' h => by
      rw [frameSign, frameSign, linkTrace_liftLink_of_isotopyStep h])
    (fun L LA LB h => by
      obtain ⟨e₁, e₂⟩ := frameSign_kauffmanTriple h
      rw [e₁, e₂]
      push_cast
      simp only [smul_eq_mul]
      linear_combination -((frameSign LA : ℤ) : R) * hA)
    fun L L' h => by
      rw [frameSign_trivialCircle h, smul_eq_mul]
      linear_combination ((frameSign L : ℤ) : R) * (((A : R) + ↑A⁻¹ - 1) * hA - 2 * A.mul_inv)

@[simp]
theorem frameForm_mk (o : ManifoldOrientation (𝓡 3) E3) (hA : (A : R) + ↑A⁻¹ = -1)
    (L : FramedLink (𝓡 3) E3) :
    frameForm o hA (mk o R A L) = ((frameSign L : ℤ) : R) :=
  lift_mk ..

end Canon.SkeinModule

end
