import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.FlatRow
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.SimpleValue

/-!
# Flat tangles with the same matching in the skein module

In an interval bundle, links that hold flat tangles at a flat row pair the points of the rim of
the disc round the box by the matching and have the circles of the tangle as their components
over the disc. So two of them with one matching agree in the skein module up to loop values.

## Main results

* `Canon.Skein.BoxAlgebra.Realises.pow_smul_mk`
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}

/-- The level at which the line at the position `a` leaves the disc of radius two. -/
def rimLevel (a : ℝ) : ℝ := Real.sqrt (4 - a ^ 2)

lemma one_lt_rimLevel {a : ℝ} (h : |a| < 1) : 1 < rimLevel a := by
  rw [rimLevel, Real.lt_sqrt zero_le_one]
  nlinarith [abs_lt.1 h, sq_abs a]

lemma sq_rimLevel {a : ℝ} (h : |a| < 1) : a ^ 2 + rimLevel a ^ 2 = 4 := by
  rw [rimLevel, Real.sq_sqrt (by nlinarith [abs_lt.1 h, sq_abs a])]
  ring

/-- The ends of the lines on the circle of radius two. -/
def rimEnd (x : Fin m → ℝ) (y : Fin n → ℝ) : Fin m ⊕ Fin n → ℝ × ℝ :=
  Sum.elim (fun i => (x i, -rimLevel (x i))) fun i => (y i, rimLevel (y i))

/-- The parts of the lines between the box and the circle of radius two. -/
def rimSeg (x : Fin m → ℝ) (y : Fin n → ℝ) : Fin m ⊕ Fin n → Set (ℝ × ℝ) :=
  Sum.elim (fun i => graphPiece (fun _ => x i) (-rimLevel (x i)) (-1))
    fun i => graphPiece (fun _ => y i) 1 (rimLevel (y i))

lemma mem_rimSeg_inl {i : Fin m} {w : ℝ × ℝ} :
    w ∈ rimSeg x y (.inl i) ↔ w.2 ∈ Icc (-rimLevel (x i)) (-1) ∧ w.1 = x i :=
  mem_graphPiece

lemma mem_rimSeg_inr {i : Fin n} {w : ℝ × ℝ} :
    w ∈ rimSeg x y (.inr i) ↔ w.2 ∈ Icc 1 (rimLevel (y i)) ∧ w.1 = y i :=
  mem_graphPiece

lemma rimSeg_spec (hx : ∀ i, |x i| < 1) (hy : ∀ i, |y i| < 1) (z : Fin m ⊕ Fin n) :
    rimEnd x y z ∈ rimSeg x y z ∧ stripEnd x y (-1) 1 z ∈ rimSeg x y z ∧
      IsCompact (rimSeg x y z) ∧ IsConnected (rimSeg x y z) := by
  have hcont : ∀ a : ℝ, Continuous fun y : ℝ => ((a, y) : ℝ × ℝ) := fun a => by fun_prop
  rcases z with i | i <;>
    refine ⟨?_, ?_, isCompact_Icc.image (hcont _),
      (isConnected_Icc ?_).image _ (hcont _).continuousOn⟩
  · exact mem_rimSeg_inl.2
      ⟨⟨le_rfl, by show -rimLevel (x i) ≤ -1; linarith [one_lt_rimLevel (hx i)]⟩, rfl⟩
  · exact mem_rimSeg_inl.2
      ⟨⟨by show -rimLevel (x i) ≤ -1; linarith [one_lt_rimLevel (hx i)], le_rfl⟩, rfl⟩
  · linarith [one_lt_rimLevel (hx i)]
  · exact mem_rimSeg_inr.2 ⟨⟨(one_lt_rimLevel (hy i)).le, le_rfl⟩, rfl⟩
  · exact mem_rimSeg_inr.2 ⟨⟨le_rfl, (one_lt_rimLevel (hy i)).le⟩, rfl⟩
  · exact (one_lt_rimLevel (hy i)).le

/-- A point of such a part lies beyond the box or is an end of the tangle. -/
lemma one_le_abs_of_mem_rimSeg {z : Fin m ⊕ Fin n} {w : ℝ × ℝ} (h : w ∈ rimSeg x y z) :
    1 ≤ |w.2| ∧ (|w.2| = 1 → w = stripEnd x y (-1) 1 z) := by
  rcases z with i | i
  · obtain ⟨⟨-, h1⟩, h2⟩ := mem_rimSeg_inl.1 h
    rw [abs_of_nonpos (by linarith)]
    exact ⟨by linarith, fun e => Prod.ext h2 (by show w.2 = -1; linarith)⟩
  · obtain ⟨⟨h1, -⟩, h2⟩ := mem_rimSeg_inr.1 h
    rw [abs_of_nonneg (by linarith)]
    exact ⟨h1, fun e => Prod.ext h2 e⟩

/-- Different parts are apart. -/
lemma eq_of_mem_rimSeg (hx : Injective x) (hy : Injective y) {z z' : Fin m ⊕ Fin n} {w : ℝ × ℝ}
    (h : w ∈ rimSeg x y z) (h' : w ∈ rimSeg x y z') : z = z' := by
  rcases z with i | i <;> rcases z' with j | j
  · exact congrArg _ (hx ((mem_rimSeg_inl.1 h).2.symm.trans (mem_rimSeg_inl.1 h').2))
  · linarith [(mem_rimSeg_inl.1 h).1.2, (mem_rimSeg_inr.1 h').1.1]
  · linarith [(mem_rimSeg_inr.1 h).1.1, (mem_rimSeg_inl.1 h').1.2]
  · exact congrArg _ (hy ((mem_rimSeg_inr.1 h).2.symm.trans (mem_rimSeg_inr.1 h').2))

/-- A preconnected set in two disjoint closed sets that meets the first lies in it. -/
lemma subset_of_isClosed {α : Type*} [TopologicalSpace α] {P A B : Set α} (hP : IsPreconnected P)
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) (h : P ⊆ A ∪ B) {a : α} (haP : a ∈ P)
    (haA : a ∈ A) : P ⊆ A :=
  (isPreconnected_iff_subset_of_disjoint_closed.1 hP A B hA hB h
    (by rw [hd.inter_eq, inter_empty])).resolve_right
      fun hPB => hd.notMem_of_mem_left haA (hPB haP)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}
  {W W' : FibreWindow I o p} {C : Set (TangentBundle J M)} {L : FramedLink J M}

omit [IsManifold I ∞ F] [T2Space F] [T2Space M] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] in
/-- A component of a link that a connected part of it meets contains that part. -/
lemma subset_range_curve_of_isPreconnected [T2Space M] {P : Set M} (hP : IsPreconnected P)
    (hsub : P ⊆ L.image) {i : Fin L.numComponents} {a : M} (haP : a ∈ P)
    (ha : a ∈ range (L.curve i)) : P ⊆ range (L.curve i) := by
  refine subset_of_isClosed hP (L.isClosed_range_curve i)
    ((toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => L.isClosed_range_curve j)
    (disjoint_iUnion₂_right.2 fun j hj => (L.disjoint_range_curve hj).symm) (fun y hy => ?_) haP ha
  obtain ⟨j, t, rfl⟩ := FramedLink.mem_image_iff.1 (hsub hy)
  rcases eq_or_ne j i with rfl | hj
  exacts [.inl ⟨t, rfl⟩, .inr (mem_iUnion₂.2 ⟨j, hj, t, rfl⟩)]

/-- The point of the window at a rim end of the lines at two rows. -/
def rimPoint (W : FibreWindow I o p) (x : Fin m → ℝ) (y : Fin n → ℝ) (z : Fin m ⊕ Fin n) : M :=
  W.space (flatPt (rimEnd x y z))

variable (hrange : range W'.base = range W.base) (hspace : ∀ q, W'.space q = W.space ((2 : ℝ) • q))
  (htube : ∀ a q, W.space q ∈ W'.tube a ↔ axisDistSq q ≤ 4 * a ^ 2)
include hrange hspace htube

omit [IsManifold I ∞ F] [T2Space F] [FiniteDimensional ℝ E] in
/-- The rim points, the pairing and the circles of a link that in the disc is a flat tangle of the
box continued by straight lines. -/
theorem pairing_of_isPlanarTangle (hx : ∀ i, |x i| < 1) (hy : ∀ i, |y i| < 1) (hxi : Injective x)
    (hyi : Injective y) {D : PlanarMatching m n} {c : ℕ} {T S : Set (ℝ × ℝ)}
    (hT : IsPlanarTangle x y (-1) 1 T D c) (hT1 : ∀ z ∈ T, |z.1| < 1)
    (hover : L.image ∩ p ⁻¹' range W.base = W.space '' (flatPt '' S))
    (hSdisc : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ 4 → (w ∈ S ↔ w ∈ T ∨ ∃ z, w ∈ rimSeg x y z)) :
    W'.rim L = range (rimPoint W x y) ∧
      (∀ z w, W'.IsJoined L (rimPoint W x y z) (rimPoint W x y w) ↔ w = z ∨ w = D.partner z) ∧
      W'.discCircles L = c := by
  obtain ⟨K, O, hTKO, hK, hO, hKK, hKO, hOO⟩ := hT.exists_pieces
  set Φ : ℝ × ℝ → M := fun w => W.space (flatPt w)
  have hΦc : Continuous Φ := W.isPositiveEmbedding.1.continuous.comp continuous_flatPt
  have hΦi : Injective Φ := fun a b e => by
    have hab : Canon.planeProj (flatPt a) = Canon.planeProj (flatPt b) :=
      congrArg Canon.planeProj (W.isPositiveEmbedding.1.injective e)
    rw [planeProj_flatPt, planeProj_flatPt] at hab
    exact hab
  have hdist : ∀ w, axisDistSq (flatPt w) = w.1 ^ 2 + w.2 ^ 2 := fun w => rfl
  have hopen : ∀ w, Φ w ∈ W'.openTube 1 ↔ w.1 ^ 2 + w.2 ^ 2 < 4 := fun w => by
    have e4 : ∀ q : Space, axisDistSq ((2 : ℝ) • q) = 4 * axisDistSq q := fun q => by
      simp [axisDistSq]; ring
    constructor
    · rintro ⟨q, hq, e⟩
      have := congrArg axisDistSq (W.isPositiveEmbedding.1.injective ((hspace q).symm.trans e))
      rw [e4, hdist] at this
      rw [← this]
      simp only [mem_ofPred_eq] at hq
      linarith
    · intro hw
      refine ⟨(1 / 2 : ℝ) • flatPt w, ?_, by rw [hspace, smul_smul]; norm_num [Φ]⟩
      have := e4 ((1 / 2 : ℝ) • flatPt w)
      rw [smul_smul] at this
      norm_num [hdist] at this
      show axisDistSq ((1 / 2 : ℝ) • flatPt w) < 1 ^ 2
      linarith
  -- the pieces
  set piece : Fin m ⊕ Fin n → Set (ℝ × ℝ) := fun z => K z ∪ rimSeg x y z ∪ rimSeg x y (D.partner z)
    with hpiece
  have hKT : ∀ z, K z ⊆ T := fun z w hw => hTKO ▸ .inl (mem_iUnion.2 ⟨z, hw⟩)
  have hOT : ∀ j, O j ⊆ T := fun j w hw => hTKO ▸ .inr (mem_iUnion.2 ⟨j, hw⟩)
  have hTlt : ∀ w ∈ T, w.1 ^ 2 + w.2 ^ 2 < 4 := fun w hw => by
    have h1 := abs_lt.1 (hT1 w hw)
    have h2 := hT.level_mem hw
    nlinarith [h2.1, h2.2]
  have hseg : ∀ z, rimSeg x y z ⊆ {w ∈ S | w.1 ^ 2 + w.2 ^ 2 ≤ 4} := by
    intro z w hw
    have hle : w.1 ^ 2 + w.2 ^ 2 ≤ 4 := by
      rcases z with i | i
      · obtain ⟨⟨h2, h3⟩, h4⟩ := mem_rimSeg_inl.1 hw
        rw [h4]
        nlinarith [sq_rimLevel (hx i)]
      · obtain ⟨⟨h2, h3⟩, h4⟩ := mem_rimSeg_inr.1 hw
        rw [h4]
        nlinarith [sq_rimLevel (hy i)]
    exact ⟨(hSdisc w hle).2 (.inr ⟨z, hw⟩), hle⟩
  have hTS : T ⊆ S := fun w hw => (hSdisc w (hTlt w hw).le).2 (.inl hw)
  have hpieceS : ∀ z, piece z ⊆ {w ∈ S | w.1 ^ 2 + w.2 ^ 2 ≤ 4} := fun z =>
    union_subset (union_subset (fun w hw => ⟨hTS (hKT z hw), (hTlt w (hKT z hw)).le⟩) (hseg _))
      (hseg _)
  have hcover : ∀ w ∈ S, w.1 ^ 2 + w.2 ^ 2 ≤ 4 → (∃ z, w ∈ piece z) ∨ ∃ j, w ∈ O j := by
    intro w hw hle
    rcases (hSdisc w hle).1 hw with hw | ⟨z, hz⟩
    · rcases hTKO.subset hw with hw | hw
      · obtain ⟨z, hz⟩ := mem_iUnion.1 hw; exact .inl ⟨z, .inl (.inl hz)⟩
      · exact .inr (mem_iUnion.1 hw)
    · exact .inl ⟨z, .inl (.inr hz)⟩
  have hsK : ∀ a b w, w ∈ rimSeg x y a → w ∈ K b → b = a ∨ b = D.partner a := by
    intro a b w ha hb
    obtain ⟨h1, h2⟩ := one_le_abs_of_mem_rimSeg ha
    obtain rfl := h2 (le_antisymm (abs_le.2 ((hK b).2.2.2.2 w hb).1) h1)
    by_contra hn
    push Not at hn
    exact (hKK a b hn.1 hn.2).notMem_of_mem_left (hK a).2.2.1 hb
  have hmem : ∀ z w, w ∈ piece z →
      ∃ a, (a = z ∨ a = D.partner z) ∧ (w ∈ K a ∨ w ∈ rimSeg x y a) := by
    rintro z w ((hw | hw) | hw)
    exacts [⟨z, .inl rfl, .inl hw⟩, ⟨z, .inl rfl, .inr hw⟩, ⟨_, .inr rfl, .inr hw⟩]
  have hclass : ∀ z z' w, w ∈ piece z → w ∈ piece z' → z' = z ∨ z' = D.partner z := by
    intro z z' w hw hw'
    obtain ⟨a, ha, hwa⟩ := hmem z w hw
    obtain ⟨b, hb, hwb⟩ := hmem z' w hw'
    have hab : b = a ∨ b = D.partner a := by
      rcases hwa with hwa | hwa <;> rcases hwb with hwb | hwb
      · by_contra hn
        push Not at hn
        exact (hKK a b hn.1 hn.2).notMem_of_mem_left hwa hwb
      · rcases hsK b a w hwb hwa with e | e
        exacts [.inl e.symm, .inr (by rw [e, D.partner_partner])]
      · exact hsK a b w hwa hwb
      · exact .inl (eq_of_mem_rimSeg hxi hyi hwa hwb).symm
    rcases hb with rfl | rfl
    · rcases hab with rfl | rfl <;> rcases ha with rfl | rfl <;> simp [D.partner_partner]
    · rcases hab with e | e <;> rcases ha with rfl | rfl
      · exact .inr (by rw [← e, D.partner_partner])
      · exact .inl (D.partner_involutive.injective e)
      · exact .inl (D.partner_involutive.injective e)
      · exact .inr (by rw [D.partner_partner] at e; rw [← e, D.partner_partner])
  have hpieceO : ∀ z j, Disjoint (piece z) (O j) := fun z j => by
    refine disjoint_left.2 fun w hw hwO => ?_
    obtain ⟨a, -, hwa | hwa⟩ := hmem z w hw
    · exact (hKO a j).notMem_of_mem_left hwa hwO
    · obtain ⟨h1, h2⟩ := (hO j).2.2 w hwO
      exact absurd (one_le_abs_of_mem_rimSeg hwa).1 (not_le.2 (abs_lt.2 ⟨h1, h2⟩))
  have hpc : ∀ z, IsCompact (piece z) ∧ IsConnected (piece z) := fun z => by
    obtain ⟨-, hs1, hs2, hs3⟩ := rimSeg_spec hx hy z
    obtain ⟨-, ht1, ht2, ht3⟩ := rimSeg_spec hx hy (D.partner z)
    obtain ⟨k1, k2, k3, k4, -⟩ := hK z
    have k5 : stripEnd x y (-1) 1 (D.partner z) ∈ K z := k4 ▸ (hK (D.partner z)).2.2.1
    exact ⟨(k1.union hs2).union ht2,
      (k2.union ⟨_, k3, hs1⟩ hs3).union ⟨_, .inl k5, ht1⟩ ht3⟩
  -- the link over the disc
  have himage : ∀ w ∈ S, Φ w ∈ L.image := fun w hw =>
    (hover.symm.subset (mem_image_of_mem _ (mem_image_of_mem _ hw))).1
  have hS : L.image ∩ W'.tube 1 = (⋃ z, Φ '' piece z) ∪ ⋃ j, Φ '' O j := by
    ext p₀
    constructor
    · rintro ⟨hy, ht⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ :=
        hover.subset ⟨hy, hrange ▸ W'.proj_mem_range_of_mem_tube ht⟩
      have hle := (htube 1 _).1 ht
      rw [hdist] at hle
      rcases hcover w hw (by linarith) with ⟨z, hz⟩ | ⟨j, hj⟩
      exacts [.inl (mem_iUnion.2 ⟨z, w, hz, rfl⟩), .inr (mem_iUnion.2 ⟨j, w, hj, rfl⟩)]
    · intro hy
      obtain ⟨w, ⟨hw, hle⟩, rfl⟩ : ∃ w, (w ∈ S ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 4) ∧ Φ w = p₀ := by
        rcases hy with hy | hy
        · obtain ⟨z, w, hw, rfl⟩ := mem_iUnion.1 hy; exact ⟨w, hpieceS z hw, rfl⟩
        · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hy
          exact ⟨w, ⟨hTS (hOT j hw), (hTlt w (hOT j hw)).le⟩, rfl⟩
      exact ⟨himage w hw, (htube 1 _).2 (by rw [hdist]; linarith)⟩
  have hclosedP : ∀ z, IsClosed (Φ '' piece z) := fun z => ((hpc z).1.image hΦc).isClosed
  have hclosedO : ∀ j, IsClosed (Φ '' O j) := fun j => ((hO j).1.image hΦc).isClosed
  have hrimEnd : ∀ z, rimEnd x y z ∈ piece z := fun z => .inl (.inr (rimSeg_spec hx hy z).1)
  have hrimSq : ∀ z, (rimEnd x y z).1 ^ 2 + (rimEnd x y z).2 ^ 2 = 4 := by
    rintro (i | i)
    exacts [by simp [rimEnd, sq_rimLevel (hx i)], by simp [rimEnd, sq_rimLevel (hy i)]]
  refine ⟨?_, fun z w => ⟨fun hj => ?_, fun hj => ?_⟩, ?_⟩
  · rw [W'.rim_eq, hS]
    ext p₀
    constructor
    · rintro ⟨hmem₀, hno⟩
      rcases hmem₀ with h₀ | h₀
      · obtain ⟨z, w, hw, rfl⟩ := mem_iUnion.1 h₀
        obtain ⟨a, -, hwa | hwa⟩ := hmem z w hw
        · exact absurd ((hopen w).2 (hTlt w (hKT a hwa))) hno
        refine ⟨a, congrArg Φ ?_⟩
        have h4 : 4 ≤ w.1 ^ 2 + w.2 ^ 2 := not_lt.1 fun h => hno ((hopen w).2 h)
        rcases a with i | i
        · obtain ⟨⟨h2, h3⟩, e⟩ := mem_rimSeg_inl.1 hwa
          rw [e] at h4
          exact Prod.ext e.symm (by
            show -rimLevel (x i) = w.2
            nlinarith [sq_rimLevel (hx i), one_lt_rimLevel (hx i)])
        · obtain ⟨⟨h2, h3⟩, e⟩ := mem_rimSeg_inr.1 hwa
          rw [e] at h4
          exact Prod.ext e.symm (by
            show rimLevel (y i) = w.2
            nlinarith [sq_rimLevel (hy i), one_lt_rimLevel (hy i)])
      · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 h₀
        exact absurd ((hopen w).2 (hTlt w (hOT j hw))) hno
    · rintro ⟨z, rfl⟩
      refine ⟨.inl (mem_iUnion.2 ⟨z, _, hrimEnd z, rfl⟩), fun ho => ?_⟩
      exact absurd ((hopen _).1 ho) (hrimSq z).not_lt
  · -- joined ends share a piece
    set A := Φ '' piece z
    set B := (⋃ a ∈ {a | a ≠ z ∧ a ≠ D.partner z}, Φ '' piece a) ∪ ⋃ j, Φ '' O j
    have hd : Disjoint A B := by
      refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ (hb | hb)
      · obtain ⟨a, ha, v, hv, e⟩ := mem_iUnion₂.1 hb
        obtain rfl := hΦi e
        exact (hclass z a v hu hv).elim ha.1 ha.2
      · obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 hb
        obtain rfl := hΦi e
        exact (hpieceO z j).notMem_of_mem_left hu hv
    have hSAB : L.image ∩ W'.tube 1 ⊆ A ∪ B := by
      rw [hS]
      rintro p₀ (hy | hy)
      · obtain ⟨a, u, hu, rfl⟩ := mem_iUnion.1 hy
        by_cases ha : a = z ∨ a = D.partner z
        · left
          refine mem_image_of_mem _ ?_
          rcases ha with rfl | rfl
          · exact hu
          · simp only [hpiece, D.partner_partner, (hK z).2.2.2.1] at hu ⊢
            rcases hu with (hu | hu) | hu
            exacts [.inl (.inl hu), .inr hu, .inl (.inr hu)]
        · push Not at ha
          exact .inr (.inl (mem_iUnion₂.2 ⟨a, ha, u, hu, rfl⟩))
      · exact .inr (.inr hy)
    have hin : rimPoint W x y z ∈ L.image ∩ W'.tube 1 :=
      hS.symm.subset (.inl (mem_iUnion.2 ⟨z, _, hrimEnd z, rfl⟩))
    obtain ⟨u, hu, e⟩ := subset_of_isClosed isPreconnected_connectedComponentIn (hclosedP z)
      (((toFinite _).isClosed_biUnion fun a _ => hclosedP a).union
        (isClosed_iUnion_of_finite hclosedO)) hd
      ((connectedComponentIn_subset _ _).trans hSAB) (mem_connectedComponentIn hin)
      (mem_image_of_mem _ (hrimEnd z)) hj
    obtain rfl := hΦi e
    exact hclass z w _ hu (hrimEnd w)
  · refine (((hpc z).2.image Φ hΦc.continuousOn).isPreconnected.subset_connectedComponentIn
      (mem_image_of_mem _ (hrimEnd z)) ?_) ?_
    · rw [hS]
      exact fun p₀ hy => .inl (mem_iUnion.2 ⟨z, hy⟩)
    · rcases hj with rfl | rfl
      exacts [⟨_, hrimEnd _, rfl⟩, ⟨_, .inr (rimSeg_spec hx hy _).1, rfl⟩]
  · -- the circles
    have hOsub : ∀ j, Φ '' O j ⊆ L.image ∩ W'.tube 1 := fun j p₀ hy => by
      rw [hS]; exact .inr (mem_iUnion.2 ⟨j, hy⟩)
    have hOopen : ∀ j, Φ '' O j ⊆ W'.openTube 1 := by
      rintro j _ ⟨w, hw, rfl⟩
      exact (hopen w).2 (hTlt w (hOT j hw))
    choose comp hcomp using fun j => (FramedLink.mem_image_iff.1
      (hOsub j (mem_image_of_mem _ (hO j).2.1.nonempty.some_mem)).1)
    have heq : ∀ j, range (L.curve (comp j)) = Φ '' O j := fun j => by
      obtain ⟨t, ht⟩ := hcomp j
      refine Subset.antisymm (subset_of_isClosed
        (isConnected_range (L.continuous_curve _)).isPreconnected (hclosedO j)
        (B := L.image \ W'.openTube 1 ∪
          ((⋃ z, Φ '' piece z) ∪ ⋃ k ∈ {k | k ≠ j}, Φ '' O k))
        (((FramedLink.isCompact_image L).isClosed.sdiff (W'.isOpen_openTube 1)).union
          ((isClosed_iUnion_of_finite hclosedP).union
            ((toFinite _).isClosed_biUnion fun k _ => hclosedO k))) ?_ ?_ ⟨t, rfl⟩
        (ht ▸ mem_image_of_mem _ (hO j).2.1.nonempty.some_mem))
        (subset_range_curve_of_isPreconnected ((hO j).2.1.image Φ hΦc.continuousOn).isPreconnected
          (fun p₀ hy => (hOsub j hy).1) (mem_image_of_mem _ (hO j).2.1.nonempty.some_mem)
          ⟨t, ht⟩)
      · refine disjoint_left.2 ?_
        rintro _ ⟨u, hu, rfl⟩ (⟨-, hb⟩ | hb | hb)
        · exact hb (hOopen j (mem_image_of_mem _ hu))
        · obtain ⟨z, v, hv, e⟩ := mem_iUnion.1 hb
          obtain rfl := hΦi e
          exact (hpieceO z j).notMem_of_mem_left hv hu
        · obtain ⟨k, hk, v, hv, e⟩ := mem_iUnion₂.1 hb
          obtain rfl := hΦi e
          exact (hOO hk).notMem_of_mem_left hv hu
      · rintro _ ⟨u, rfl⟩
        by_cases hu : L.curve (comp j) u ∈ W'.openTube 1
        · rcases hS.subset ⟨FramedLink.mem_image_iff.2 ⟨_, u, rfl⟩, W'.openTube_subset_tube 1 hu⟩
            with h' | h'
          · exact .inr (.inr (.inl h'))
          · obtain ⟨k, hk⟩ := mem_iUnion.1 h'
            rcases eq_or_ne k j with rfl | hkj
            exacts [.inl hk, .inr (.inr (.inr (mem_iUnion₂.2 ⟨k, hkj, hk⟩)))]
        · exact .inr (.inl ⟨FramedLink.mem_image_iff.2 ⟨_, u, rfl⟩, hu⟩)
    have himg : {i | range (L.curve i) ⊆ W'.openTube 1} = range comp := by
      ext i
      constructor
      · intro hi
        rcases hS.subset ⟨FramedLink.mem_image_iff.2 ⟨i, 0, rfl⟩,
          W'.openTube_subset_tube 1 (hi ⟨0, rfl⟩)⟩ with h' | h'
        · obtain ⟨z, hz⟩ := mem_iUnion.1 h'
          have hsub := subset_range_curve_of_isPreconnected
            ((hpc z).2.image Φ hΦc.continuousOn).isPreconnected
            (fun p₀ hy => (hS.symm.subset (.inl (mem_iUnion.2 ⟨z, hy⟩))).1) hz ⟨0, rfl⟩
          exact absurd ((hopen _).1 (hi (hsub (mem_image_of_mem _ (hrimEnd z))))) (hrimSq z).not_lt
        · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
          refine ⟨j, ?_⟩
          by_contra hne
          exact (L.disjoint_range_curve hne).notMem_of_mem_left ((heq j).symm.subset hj) ⟨0, rfl⟩
      · rintro ⟨j, rfl⟩
        exact (heq j).trans_subset (hOopen j)
    have hci : Injective comp := fun j k e => by
      by_contra hne
      have hjk : Φ '' O j = Φ '' O k := by rw [← heq, ← heq, e]
      obtain ⟨v, hv, ev⟩ := hjk.subset (mem_image_of_mem _ (hO j).2.1.nonempty.some_mem)
      exact (hOO hne).notMem_of_mem_left (hO j).2.1.nonempty.some_mem (hΦi ev ▸ hv)
    rw [FibreWindow.discCircles, himg, ncard_range_of_injective hci, Nat.card_fin]

omit [IsManifold I ∞ F] [T2Space F] [FiniteDimensional ℝ E] in
/-- The rim points, the pairing and the circles of a link that holds a flat tangle. -/
theorem Realises.pairing {N : ℕ} {x : Fin N → ℝ} {D : PlanarMatching N N} {c : ℕ}
    (hC : IsFlatRow W C x) (h : Realises W C x D c L) :
    W'.rim L = range (rimPoint W x x) ∧
      (∀ z w, W'.IsJoined L (rimPoint W x x z) (rimPoint W x x w) ↔ w = z ∨ w = D.partner z) ∧
      W'.discCircles L = c := by
  obtain ⟨T, hT, hT1, hL⟩ := h
  refine pairing_of_isPlanarTangle hrange hspace htube hC.abs_lt hC.abs_lt hC.strictMono.injective
    hC.strictMono.injective hT hT1 (Realises.image_over_eq hT hT1 hL hC) fun w hle => ?_
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨h1, i, hi⟩
    have hb : |w.2| ≤ rimLevel (x i) := by
      rw [rimLevel]
      exact Real.abs_le_sqrt (by rw [hi] at hle; linarith)
    rcases le_abs.1 h1 with e | e
    · exact ⟨.inr i, mem_rimSeg_inr.2 ⟨⟨e, (abs_le.1 hb).2⟩, hi⟩⟩
    · exact ⟨.inl i, mem_rimSeg_inl.2 ⟨⟨(abs_le.1 hb).1, by linarith⟩, hi⟩⟩
  · rintro ⟨i | i, hw⟩
    · exact ⟨(one_le_abs_of_mem_rimSeg hw).1, i, (mem_rimSeg_inl.1 hw).2⟩
    · exact ⟨(one_le_abs_of_mem_rimSeg hw).1, i, (mem_rimSeg_inr.1 hw).2⟩

omit hrange hspace htube in
/-- **Flat tangles with the same matching.** At a flat row of an interval bundle two links that
realise one matching differ in the skein module by one loop value for each circle. -/
theorem Realises.pow_smul_mk [SecondCountableTopology M] {N : ℕ} {x : Fin N → ℝ}
    {D : PlanarMatching N N} {c : ℕ} {s : F → M} {R : Type*} [CommRing R]
    {A : Rˣ} (hE : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
    (hC : IsFlatRow W C x) (h : Realises W C x D c L) {c' : ℕ} {L' : FramedLink J M}
    (h' : Realises W C x D c' L') :
    (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ c' • SkeinModule.mk o R A L =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ c • SkeinModule.mk o R A L' := by
  have hp := hps.isLineFibred
  obtain ⟨L₀, -, h₀⟩ := hC.exists_realises_id
  obtain ⟨W', hrange, hspace, htube⟩ := exists_coarse W
  have hcol := h₀.isCollared hrange hspace htube hp hC
  have hr : (3 / 4 : ℝ) ^ 2 < 1 := by norm_num
  obtain ⟨hS, hSs⟩ := Realises.isState hrange htube hp hC h₀ h
  obtain ⟨hS', hS's⟩ := Realises.isState hrange htube hp hC h₀ h'
  obtain ⟨hrim, hjoin, hcirc⟩ := h.pairing hrange hspace htube hC
  obtain ⟨hrim', hjoin', hcirc'⟩ := h'.pairing hrange hspace htube hC
  obtain ⟨U, hU, hUs, hU0, hLU, hUsub⟩ :=
    FibreWindow.exists_state_without_circles hps.1 hcol hS hSs
  have hL'U : W'.HasSamePairing L' U := fun y hy z hz => by
    obtain ⟨a, rfl⟩ := hrim'.subset hy
    obtain ⟨b, rfl⟩ := hrim'.subset hz
    rw [hjoin', ← hjoin]
    exact hLU _ (hrim.symm.subset ⟨a, rfl⟩) _ (hrim.symm.subset ⟨b, rfl⟩)
  have hv := h.differential_support hC hp
  have hvU : ∀ z ∈ U.support, differential J I p z.proj z.2 = 0 := fun z hz => hv z (hUsub hz)
  rw [FibreWindow.mk_eq_pow_smul_of_isState hE hps hr hcol hS hU hSs hUs hLU hU0 hv hvU,
    FibreWindow.mk_eq_pow_smul_of_isState hE hps hr hcol hS' hU hS's hUs hL'U hU0
      (h'.differential_support hC hp) hvU, hcirc, hcirc', smul_smul, smul_smul, mul_comm]

end Canon.Skein.BoxAlgebra
