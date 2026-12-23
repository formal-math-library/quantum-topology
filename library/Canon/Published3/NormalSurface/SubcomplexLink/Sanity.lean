/-
Tests for the normal coordinates of the link of a subcomplex.
-/
import Canon.Lemmas.Links3.Triangulation.SimplexHandle
import Canon.Published3.NormalSurface.SubcomplexLink
import Canon.Published3.NormalSurface.VertexLinkCoordinates

/-!
# Tests for links of subcomplexes

* `Published3.NormalSurface.SubcomplexLink.exists_neighbourhood`: a subcomplex of finitely many
  tetrahedra has arbitrarily small neighbourhoods that are bounded by a normal surface with these
  coordinates.
* `Published3.NormalSurface.SubcomplexLink.singleton_eq`: the link of a vertex.
* `Published3.NormalSurface.SubcomplexLink.empty_eq`,
  `Published3.NormalSurface.SubcomplexLink.univ_eq`: the link of nothing and the link of everything
  are empty.
* `Published3.NormalSurface.SubcomplexLink.double_opposite_edges`: in the 3-sphere made of two
  tetrahedra two opposite edges are linked by two parallel squares in each of them.
-/

namespace Published3.NormalSurface.SubcomplexLink

open Set TetrahedralGluing NormalSurfaces

universe u

variable {τ : Type u} {g : TetrahedralGluing τ} {K : Set g.space}

open scoped Classical in
/-- The share of a point that belongs to the corners joined to `a`. -/
private noncomputable def share (K : Set g.space) (t : τ) (a : Fin 4) (y : stdSimplex ℝ (Fin 4)) :
    ℝ :=
  ∑ b, if g.simplexSet t {a, b} ⊆ K then (y : Fin 4 → ℝ) b else 0

private theorem simplexSet_mono {t : τ} {E F : Finset (Fin 4)} (h : E ⊆ F) :
    g.simplexSet t E ⊆ g.simplexSet t F :=
  image_mono fun _ hx i hi => hx i fun hE => hi (h hE)

/-- The corners joined to a corner in a full subcomplex are joined to it by one edge. -/
theorem mem_joinedCorners_iff (hK : ∀ t a, g.simplexSet t (joinedCorners g K t a) ⊆ K) {t : τ}
    {a b : Fin 4} : b ∈ joinedCorners g K t a ↔ g.simplexSet t {a, b} ⊆ K := by
  classical
  have hmem : ∀ b, b ∈ joinedCorners g K t a ↔
      Relation.TransGen (fun i j => g.simplexSet t {i, j} ⊆ K) a b := by simp [joinedCorners]
  refine ⟨fun h => ?_, fun h => (hmem b).2 (.single h)⟩
  obtain ⟨c, hac, -⟩ := Relation.TransGen.head'_iff.1 ((hmem b).1 h)
  have ha := (hmem a).2 (.tail (b := c) (.single hac) (by rwa [Finset.pair_comm]))
  exact (simplexSet_mono (by simp [Finset.insert_subset_iff, ha, h])).trans (hK t a)

private theorem joined_trans (hK : ∀ t a, g.simplexSet t (joinedCorners g K t a) ⊆ K) {t : τ}
    {a b c : Fin 4} (hab : g.simplexSet t {a, b} ⊆ K) (hbc : g.simplexSet t {b, c} ⊆ K) :
    g.simplexSet t {a, c} ⊆ K := by
  classical
  refine (mem_joinedCorners_iff hK).1 ?_
  simp only [joinedCorners, Finset.mem_filter, Finset.mem_univ, true_and]
  exact .tail (.single hab) hbc

private theorem joinedCorners_congr (hK : ∀ t a, g.simplexSet t (joinedCorners g K t a) ⊆ K)
    {t : τ} {a b : Fin 4} (hab : g.simplexSet t {a, b} ⊆ K) :
    joinedCorners g K t a = joinedCorners g K t b := by
  ext c
  rw [mem_joinedCorners_iff hK, mem_joinedCorners_iff hK]
  exact ⟨joined_trans hK (by rwa [Finset.pair_comm]), joined_trans hK hab⟩

private theorem share_congr (hK : ∀ t a, g.simplexSet t (joinedCorners g K t a) ⊆ K) {t : τ}
    {a b : Fin 4} (hab : g.simplexSet t {a, b} ⊆ K) (y : stdSimplex ℝ (Fin 4)) :
    share K t a y = share K t b y := by
  classical
  refine Finset.sum_congr rfl fun c _ => if_congr ⟨fun h => ?_, joined_trans hK hab⟩ rfl rfl
  exact joined_trans hK (by rwa [Finset.pair_comm]) h

private theorem share_add_le (hK : ∀ t a, g.simplexSet t (joinedCorners g K t a) ⊆ K) {t : τ}
    {a b : Fin 4} (hab : ¬g.simplexSet t {a, b} ⊆ K) (y : stdSimplex ℝ (Fin 4)) :
    share K t a y + share K t b y ≤ 1 := by
  have hy : ∑ i, (y : Fin 4 → ℝ) i = 1 := y.2.2
  rw [share, share, ← Finset.sum_add_distrib, ← hy]
  refine Finset.sum_le_sum fun c _ => ?_
  have h0 : 0 ≤ (y : Fin 4 → ℝ) c := y.2.1 c
  by_cases h1 : g.simplexSet t {a, c} ⊆ K
  · have h2 : ¬g.simplexSet t {b, c} ⊆ K := fun h =>
      hab (joined_trans hK h1 (by rwa [Finset.pair_comm]))
    simp [h1, h2]
  · simp only [h1, if_false, zero_add]
    split_ifs <;> simp [h0]

private theorem exists_ne_zero_of_share_pos {t : τ} {a : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (h : 0 < share K t a y) : ∃ b, g.simplexSet t {a, b} ⊆ K ∧ (y : Fin 4 → ℝ) b ≠ 0 := by
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  split_ifs at hb with hab
  · exact ⟨b, hab, hb⟩
  · exact absurd rfl hb

/-- Whether the share of some corner has a property does not depend on the tetrahedron. -/
private theorem mk_share_iff (hK : ∀ t a, g.simplexSet t (joinedCorners g K t a) ⊆ K)
    {f : ℝ → Prop} (hf : ∀ x, f x → 0 < x) {t : τ} {y : stdSimplex ℝ (Fin 4)} :
    (∃ s z a, (Quot.mk g.Glued ⟨s, z⟩ : g.space) = Quot.mk g.Glued ⟨t, y⟩ ∧ f (share K s a z)) ↔
      ∃ a, f (share K t a y) := by
  refine ⟨?_, fun ⟨a, ha⟩ => ⟨t, y, a, rfl, ha⟩⟩
  rintro ⟨s, z, a, e, ha⟩
  refine mem_of_mk_eq (S := {p : Σ _ : τ, stdSimplex ℝ (Fin 4) | ∃ a, f (share K p.1 a p.2)})
    (fun p ⟨a, ha⟩ q ⟨c, hc, hq, hpq⟩ => ?_) (p := ⟨s, z⟩) ⟨a, ha⟩ e
  classical
  obtain ⟨b, hab, hb⟩ := exists_ne_zero_of_share_pos (hf _ ha)
  have hbc : b ≠ c := fun h => hb (h ▸ hc)
  obtain ⟨q, w⟩ := q
  obtain rfl : (g.partner (p.1, c)).1 = q := hq
  refine ⟨g.vertexMap (p.1, c) b, ?_⟩
  rw [share_congr hK hab] at ha
  convert ha using 1
  refine (Fintype.sum_equiv (g.vertexMap (p.1, c)) _ _ fun i => ?_).symm
  rw [hpq]
  rcases eq_or_ne i c with rfl | hi
  · rw [hc]
    simp
  · refine if_congr ?_ rfl rfl
    rw [← simplexSet_map g (t := p.1) (a := c) (E := {b, i}) (by simp [hbc.symm, hi.symm])]
    simp

/-- The points that lie by more than the part `c` in the span of one group of corners. -/
private def thickening (K : Set g.space) (c : ℝ) : Set g.space :=
  {q | ∃ s z a, Quot.mk g.Glued ⟨s, z⟩ = q ∧ c < share K s a z}

private theorem continuous_share (t : τ) (a : Fin 4) : Continuous (share K t a) := by
  classical
  refine continuous_finsetSum _ fun b _ => ?_
  split_ifs
  exacts [(continuous_apply b).comp continuous_subtype_val, continuous_const]

private theorem isOpen_thickening (hK : ∀ t a, g.simplexSet t (joinedCorners g K t a) ⊆ K) {c : ℝ}
    (hc : 0 ≤ c) : IsOpen (thickening K c) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sigma_iff.2 fun t => ?_)
  have : Sigma.mk t ⁻¹' (Quot.mk g.Glued ⁻¹' thickening K c) = ⋃ a, {y | c < share K t a y} := by
    ext y
    rw [mem_iUnion]
    exact mk_share_iff hK (f := (c < ·)) fun x hx => hc.trans_lt hx
  rw [this]
  exact isOpen_iUnion fun a => isOpen_lt continuous_const (continuous_share t a)

private theorem isClosed_hull (hK : ∀ t a, g.simplexSet t (joinedCorners g K t a) ⊆ K) {c : ℝ}
    (hc : 0 < c) : IsClosed {q : g.space | ∃ s z a, Quot.mk g.Glued ⟨s, z⟩ = q ∧
      c ≤ share K s a z} := by
  refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sigma_iff.2 fun t => ?_)
  have : Sigma.mk t ⁻¹' (Quot.mk g.Glued ⁻¹' {q : g.space | ∃ s z a, Quot.mk g.Glued ⟨s, z⟩ = q ∧
      c ≤ share K s a z}) = ⋃ a, {y | c ≤ share K t a y} := by
    ext y
    rw [mem_iUnion]
    exact mk_share_iff hK (f := (c ≤ ·)) fun x hx => hc.trans_le hx
  rw [this]
  exact isClosed_iUnion_of_finite fun a => isClosed_le continuous_const (continuous_share t a)

private theorem mk_mem_frontier_iff (hK : ∀ t a, g.simplexSet t (joinedCorners g K t a) ⊆ K)
    {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) {t : τ} {y : stdSimplex ℝ (Fin 4)} :
    Quot.mk g.Glued ⟨t, y⟩ ∈ frontier (thickening K c) ↔ ∃ a, share K t a y = c := by
  have hc0 : 0 < c := by linarith
  have hmem : Quot.mk g.Glued ⟨t, y⟩ ∈ thickening K c ↔ ∃ a, c < share K t a y :=
    mk_share_iff hK (f := (c < ·)) fun x hx => hc0.trans hx
  rw [(isOpen_thickening hK hc0.le).frontier_eq, mem_sdiff, hmem, not_exists]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨a, ha⟩ := (mk_share_iff hK (f := (c ≤ ·)) fun x hx => hc0.trans_le hx).1
      (closure_minimal (by rintro q ⟨s, z, a, e, h⟩; exact ⟨s, z, a, e, h.le⟩)
        (isClosed_hull hK hc0) h)
    exact ⟨a, le_antisymm (not_lt.1 (h' a)) ha⟩
  · rintro ⟨a, rfl⟩
    refine ⟨?_, fun b hb => ?_⟩
    · -- push the point towards a corner of its group
      obtain ⟨b, hab, -⟩ := exists_ne_zero_of_share_pos hc0
      let e : stdSimplex ℝ (Fin 4) := ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩
      let p : unitInterval → stdSimplex ℝ (Fin 4) := fun s =>
        ⟨(1 - s : ℝ) • (y : Fin 4 → ℝ) + (s : ℝ) • (e : Fin 4 → ℝ),
          convex_stdSimplex ℝ (Fin 4) y.2 e.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩
      have hp : Continuous p := Continuous.subtype_mk (by fun_prop) _
      have he : share K t a e = 1 := by
        rw [share, Fintype.sum_eq_single b fun i hi => by simp [e, hi], if_pos hab]
        simp [e]
      have hs : ∀ s, share K t a (p s) = (1 - s) * share K t a y + s * share K t a e := fun s => by
        simp only [share, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        exacts [rfl, by simp]
      have h0 : (0 : unitInterval) ∈ closure (Ioi 0) := by
        rw [closure_Ioi' ⟨1, zero_lt_one⟩]
        exact self_mem_Ici
      have := map_mem_closure (f := fun s => (Quot.mk g.Glued ⟨t, p s⟩ : g.space))
        (t := thickening K (share K t a y))
        (continuous_quot_mk.comp (continuous_sigmaMk.comp hp)) h0 fun s hs0 => ⟨t, p s, a, rfl, by
          rw [hs, he]
          nlinarith [show (0 : ℝ) < s from hs0]⟩
      have hp0 : p 0 = y := by
        ext i
        change (1 - (0 : ℝ)) * y i + 0 * e i = y i
        ring
      rwa [hp0] at this
    · by_cases hab : g.simplexSet t {a, b} ⊆ K
      · exact hb.ne (share_congr hK hab y)
      · linarith [share_add_le hK hab y]

/-- The discs of a type are the sides of which are those of the type. -/
private theorem exists_equiv (t : τ) (k : Fin 10) :
    ∃ e : Fin (subcomplexLinkCoordinates g K (t, k)) → Finset (Fin 4), Function.Injective e ∧
      range e = {P | (∃ a, joinedCorners g K t a = P) ∧
        ∃ l : Fin 7, k = l.castAdd 3 ∧ (P = discSide l ∨ P = (discSide l)ᶜ)} := by
  induction k using Fin.addCases (m := 7) (n := 3) with
  | left l =>
    have h : subcomplexLinkCoordinates g K (t, l.castAdd 3) = _ := Fin.append_left _ _ l
    let e := (Finset.equivFinOfCardEq h.symm).symm
    refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, ?_⟩
    rw [e.surjective.range_comp, Subtype.range_coe_subtype]
    ext P
    simp [(Fin.castAdd_injective 7 3).eq_iff]
  | right l =>
    have h : subcomplexLinkCoordinates g K (t, l.natAdd 7) = 0 := Fin.append_right _ _ l
    have : IsEmpty (Fin (subcomplexLinkCoordinates g K (t, l.natAdd 7))) := by
      rw [h]; infer_instance
    refine ⟨isEmptyElim, fun i => isEmptyElim i, ?_⟩
    rw [range_eq_empty]
    ext P
    simp [Fin.ext_iff]
    omega

/-- A level of the weight of the corners on one side of a disc is such a disc. -/
private theorem isDiscSeparating_level (P : Finset (Fin 4)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    NormalSurface.IsDiscSeparating P
      {y : stdSimplex ℝ (Fin 4) | ∑ b ∈ P, (y : Fin 4 → ℝ) b = c} := by
  refine ⟨Homeomorph.refl _, fun i => if i ∈ P then c - 1 else c, fun _ _ => Iff.rfl,
    fun i hi => by simpa [hi], fun i hi => by simpa [hi], ?_⟩
  refine Eq.trans ?_ (image_id _).symm
  ext y
  have hy : ∑ i, (y : Fin 4 → ℝ) i = 1 := y.2.2
  have h : ∀ i, (if i ∈ P then c - 1 else c) * (y : Fin 4 → ℝ) i =
      c * (y : Fin 4 → ℝ) i - if i ∈ P then (y : Fin 4 → ℝ) i else 0 := fun i => by
    split_ifs <;> ring
  simp only [mem_ofPred_eq, NormalSurface.affineValue, h, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hy, Finset.sum_ite_mem, Finset.univ_inter, mul_one, sub_eq_zero]
  exact eq_comm

/-- A level of the weight of a group of corners is a piece of the type of the group. -/
private theorem isPieceOfType_level {P : Finset (Fin 4)} {l : Fin 7}
    (h : P = discSide l ∨ P = (discSide l)ᶜ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    NormalSurface.IsPieceOfType (l.castAdd 3)
      {y : stdSimplex ℝ (Fin 4) | ∑ b ∈ P, (y : Fin 4 → ℝ) b = c} := by
  have hl : NormalSurface.IsPieceOfType (l.castAdd 3) =
      NormalSurface.IsDiscSeparating (discSide l) := by fin_cases l <;> rfl
  rw [hl]
  rcases h with rfl | rfl
  · exact isDiscSeparating_level _ hc0 hc1
  · convert isDiscSeparating_level (discSide l) (sub_pos.2 hc1) (sub_lt_self 1 hc0) using 3 with y
    rw [sum_compl_eq]
    constructor <;> intro h <;> linarith

/-- **The link of a full subcomplex** bounds arbitrarily small neighbourhoods of it. -/
theorem exists_neighbourhood [Finite τ] {V : Set g.space}
    (hK : ∀ t a, g.simplexSet t (joinedCorners g K t a) ⊆ K)
    (hK' : ∀ t (y : stdSimplex ℝ (Fin 4)), Quot.mk g.Glued ⟨t, y⟩ ∈ K →
      g.simplexSet t {i | (y : Fin 4 → ℝ) i ≠ 0} ⊆ K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ V ∧ g.HasPieceCoordinates (frontier U)
      (subcomplexLinkCoordinates g K) := by
  have hlev : ∀ t a (y : stdSimplex ℝ (Fin 4)), share K t a y =
      ∑ b ∈ joinedCorners g K t a, (y : Fin 4 → ℝ) b := fun t a y => by
    classical
    simp only [share, ← mem_joinedCorners_iff hK, Finset.sum_ite_mem, Finset.univ_inter]
  obtain ⟨c, hc, hc1, hcV⟩ : ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧ thickening K c ⊆ V := by
    have : CompactSpace g.space := inferInstanceAs (CompactSpace (Quot g.Glued))
    let W : Ioo (1 / 2 : ℝ) 1 → Set g.space := fun c =>
      {q | ∃ s z a, Quot.mk g.Glued ⟨s, z⟩ = q ∧ (c : ℝ) ≤ share K s a z}
    have : Nonempty (Ioo (1 / 2 : ℝ) 1) := ⟨⟨3 / 4, by norm_num, by norm_num⟩⟩
    have hW : Vᶜ ∩ ⋂ c, W c = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro ⟨⟨t, y⟩⟩ ⟨hqV, hq⟩
      have hq : ∀ c : ℝ, 1 / 2 < c → c < 1 → ∃ a, c ≤ share K t a y := fun c hc hc1 =>
        (mk_share_iff hK (f := (c ≤ ·)) fun x hx => by linarith).1 (mem_iInter.1 hq ⟨c, hc, hc1⟩)
      obtain ⟨a, ha⟩ := hq (3 / 4) (by norm_num) (by norm_num)
      have ha1 : 1 ≤ share K t a y := by
        by_contra! h
        obtain ⟨b, hb⟩ := hq ((1 + share K t a y) / 2) (by linarith) (by linarith)
        by_cases hab : g.simplexSet t {a, b} ⊆ K
        · linarith [share_congr hK hab y]
        · linarith [share_add_le hK hab y]
      refine hqV (hKV (hK t a ⟨y, fun i hi => ?_, rfl⟩))
      rw [hlev] at ha1
      have h0 : ∀ i, 0 ≤ (y : Fin 4 → ℝ) i := y.2.1
      have := Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_compl.2 hi)
      rw [sum_compl_eq] at this
      exact le_antisymm (by linarith) (h0 i)
    obtain ⟨c, hc⟩ := hV.isClosed_compl.isCompact.elim_directed_family_closed W
      (fun c => isClosed_hull hK (by linarith [c.2.1])) hW
      (directed_of_isDirected_le fun c d hcd q ⟨s, z, a, e, h⟩ =>
        ⟨s, z, a, e, le_trans (b := (d : ℝ)) hcd h⟩)
    refine ⟨c, c.2.1, c.2.2, fun q hq => by_contra fun hqV => ?_⟩
    obtain ⟨s, z, a, e, h⟩ := hq
    exact hc.subset ⟨hqV, s, z, a, e, h.le⟩
  have hc0 : 0 < c := by linarith
  refine ⟨thickening K c, isOpen_thickening hK hc0.le, ?_, hcV, fun t => ?_⟩
  · rintro ⟨⟨t, y⟩⟩ hy
    have hy1 : ∑ i, (y : Fin 4 → ℝ) i = 1 := y.2.2
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy1.trans_ne one_ne_zero)
    refine ⟨t, y, a, rfl, ?_⟩
    have : share K t a y = 1 := by
      classical
      rw [← hy1]
      refine Finset.sum_congr rfl fun b _ => ite_eq_left_iff.2 fun hab => ?_
      by_contra hb
      exact hab ((simplexSet_mono (by simp [Finset.insert_subset_iff, ha, Ne.symm hb])).trans
        (hK' t y hy))
    rwa [this]
  choose e he hr using fun k => exists_equiv (g := g) (K := K) t k
  refine ⟨fun p => {y | ∑ b ∈ e p.1 p.2, (y : Fin 4 → ℝ) b = c}, fun p => ?_, fun p q hpq => ?_, ?_⟩
  · obtain ⟨-, l, hl, h⟩ := (hr p.1).subset (mem_range_self p.2)
    rw [hl]
    exact isPieceOfType_level h hc0 hc1
  · obtain ⟨⟨a, ha⟩, l, hl, h⟩ := (hr p.1).subset (mem_range_self p.2)
    obtain ⟨⟨b, hb⟩, m, hm, h'⟩ := (hr q.1).subset (mem_range_self q.2)
    have hne : e p.1 p.2 ≠ e q.1 q.2 := fun heq => hpq <| by
      obtain rfl : l = m := (by decide : ∀ (l m : Fin 7) (P : Finset (Fin 4)),
        (P = discSide l ∨ P = (discSide l)ᶜ) → (P = discSide m ∨ P = (discSide m)ᶜ) → l = m)
        l m _ h (heq ▸ h')
      obtain ⟨k, i⟩ := p
      obtain ⟨k', i'⟩ := q
      obtain rfl : k = k' := hl.trans hm.symm
      exact congrArg _ (he k heq)
    refine disjoint_left.2 fun y (hy : _ = c) (hy' : _ = c) => hne ?_
    rw [← ha, ← hlev] at hy
    rw [← hb, ← hlev] at hy'
    by_cases hab : g.simplexSet t {a, b} ⊆ K
    · exact ha ▸ hb ▸ joinedCorners_congr hK hab
    · linarith [share_add_le hK hab y]
  · ext y
    refine (mk_mem_frontier_iff hK hc hc1).trans ?_
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha⟩
      rw [hlev] at ha
      obtain ⟨l, hl⟩ := (by decide : ∀ P : Finset (Fin 4), P ≠ ∅ → P ≠ Finset.univ →
        ∃ l : Fin 7, P = discSide l ∨ P = (discSide l)ᶜ) (joinedCorners g K t a)
        (fun h => by simp [h] at ha; linarith)
        (fun h => by rw [h, show ∑ i, (y : Fin 4 → ℝ) i = 1 from y.2.2] at ha; linarith)
      obtain ⟨i, hi⟩ := (hr (l.castAdd 3)).superset ⟨⟨a, rfl⟩, l, rfl, hl⟩
      exact ⟨⟨l.castAdd 3, i⟩, by rw [← ha, hi]⟩
    · rintro ⟨p, hp⟩
      obtain ⟨⟨a, ha⟩, -⟩ := (hr p.1).subset (mem_range_self p.2)
      exact ⟨a, by rw [hlev, ha, hp]⟩

/-- An edge lies in the set of its two ends alone when the ends are equal. -/
private theorem simplexSet_subset_singleton_iff {t : τ} {i j : Fin 4} {v : g.space} :
    g.simplexSet t {i, j} ⊆ {v} ↔ i = j ∧ g.vertex t i = v := by
  constructor
  · intro h
    have hi : g.vertex t i ∈ g.simplexSet t {i, j} :=
      ⟨_, fun c hc => by
        have : c ≠ i := by rintro rfl; simp at hc
        simp [this], rfl⟩
    have hv := mem_singleton_iff.1 (h hi)
    refine ⟨by_contra fun hij => ?_, hv⟩
    have := card_le_of_simplexSet_subset (t := t) (s := t) (E := {i, j}) (F := {i})
      (by rwa [simplexSet_singleton, hv])
    rw [Finset.card_pair hij, Finset.card_singleton] at this
    omega
  · rintro ⟨rfl, rfl⟩
    rw [Finset.pair_eq_singleton, simplexSet_singleton]

/-- The coordinates when it is known which edges of a tetrahedron lie in `K`. -/
theorem coordinates_eq {t : τ} {R : Fin 4 → Fin 4 → Prop} [DecidableRel R] [IsTrans _ R]
    (h : ∀ i j, g.simplexSet t {i, j} ⊆ K ↔ R i j) (k : Fin 10) :
    subcomplexLinkCoordinates g K (t, k) = Fin.append (fun k : Fin 7 =>
      ((Finset.univ.image fun a => ({b | R a b} : Finset (Fin 4))).filter fun P =>
        P = discSide k ∨ P = (discSide k)ᶜ).card) (0 : Fin 3 → ℕ) k := by
  have hJ : joinedCorners g K t = fun a => ({b | R a b} : Finset (Fin 4)) := by
    funext a
    ext b
    simp only [joinedCorners, h, Relation.transGen_eq_self, Finset.mem_filter]
  rw [subcomplexLinkCoordinates, hJ]

/-- **The link of a vertex** as a subcomplex is the vertex link. -/
theorem singleton_eq (v : g.space) :
    subcomplexLinkCoordinates g {v} = vertexLinkCoordinates g v := by
  classical
  ext ⟨t, k⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → Bool, ∀ a, g.vertex t a = v ↔ c a = true :=
    ⟨fun a => decide (g.vertex t a = v), by simp⟩
  have : IsTrans (Fin 4) fun i j => i = j ∧ c i = true := ⟨fun _ _ _ h h' => ⟨h.1.trans h'.1, h.2⟩⟩
  have hv : vertexLinkCoordinates g v (t, k) =
      Fin.append (fun a => if c a = true then 1 else 0) (0 : Fin 6 → ℕ) k := by
    rw [vertexLinkCoordinates]
    congr 1
    ext a
    simp [indicator_apply, hc]
  rw [hv, coordinates_eq (R := fun i j => i = j ∧ c i = true) fun i j => by
    rw [simplexSet_subset_singleton_iff, hc]]
  clear hc this hv
  revert c k
  decide

/-- The link of nothing is empty. -/
theorem empty_eq : subcomplexLinkCoordinates g ∅ = 0 := by
  ext ⟨t, k⟩
  have hne : ∀ i j, (g.simplexSet t {i, j}).Nonempty := fun i j =>
    ⟨_, faceCentre ⟨i, by simp⟩, fun c hc => by_contra fun h0 =>
      hc ((faceCentre_ne_zero_iff ⟨i, by simp⟩ c).1 h0), rfl⟩
  have : IsTrans (Fin 4) fun _ _ => False := ⟨fun _ _ _ h _ => h⟩
  rw [coordinates_eq (R := fun _ _ => False) fun i j => by simp [subset_empty_iff, (hne i j).ne_empty]]
  fin_cases k <;> rfl

/-- The link of everything is empty. -/
theorem univ_eq : subcomplexLinkCoordinates g univ = 0 := by
  ext ⟨t, k⟩
  have : IsTrans (Fin 4) fun _ _ => True := ⟨fun _ _ _ _ _ => trivial⟩
  rw [coordinates_eq (R := fun _ _ => True) fun i j => by simp]
  fin_cases k <;> rfl

/-- Two tetrahedra glued along corresponding faces. -/
def double : TetrahedralGluing Bool where
  partner f := (!f.1, f.2)
  vertexMap _ := 1
  partner_partner f := by simp
  partner_ne f h := Bool.not_ne_self f.1 (congrArg Prod.fst h)
  vertexMap_self _ := rfl
  vertexMap_partner _ := inv_one.symm

/-- Glued points have the same coordinates. -/
private theorem eq_of_mk_eq {p q : Σ _ : Bool, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk double.Glued p = Quot.mk double.Glued q) : p.2 = q.2 :=
  congrArg (Quot.lift Sigma.snd fun _ _ ⟨_, _, _, hc⟩ => Subtype.ext (funext fun c => (hc c).symm)) h

/-- The two copies of a proper face of the tetrahedron are one in its double. -/
private theorem simplexSet_double_subset {E F : Finset (Fin 4)} (h : E ⊆ F) {a : Fin 4}
    (ha : a ∉ F) (t : Bool) : double.simplexSet t E ⊆ double.simplexSet true F := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, fun i hi => hx i fun hE => hi (h hE), ?_⟩
  cases t
  · exact Quot.sound ⟨a, hx a fun hE => ha (h hE), rfl, fun _ => rfl⟩
  · rfl

/-- **Two opposite edges** of the double of a tetrahedron give two parallel squares in each of the
tetrahedra: one around either edge. -/
theorem double_opposite_edges (t : Bool) (k : Fin 10) :
    subcomplexLinkCoordinates double (double.simplexSet true {0, 1} ∪ double.simplexSet true {2, 3})
      (t, k) = ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0] k := by
  have : IsTrans (Fin 4) fun i j => i.val / 2 = j.val / 2 := ⟨fun _ _ _ => Eq.trans⟩
  rw [coordinates_eq (R := fun i j => i.val / 2 = j.val / 2) fun i j => ?_]
  · fin_cases k <;> rfl
  constructor
  · intro h
    have hne : ({i, j} : Finset (Fin 4)).Nonempty := ⟨i, by simp⟩
    have hc := faceCentre_ne_zero_iff hne
    have hi := (hc i).2 (by simp)
    have hj := (hc j).2 (by simp)
    rcases h ⟨faceCentre hne, fun c hc' => by_contra fun h0 => hc' ((hc c).1 h0), rfl⟩ with
      ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    all_goals
      obtain rfl : x = faceCentre hne := eq_of_mk_eq e
      have hi' := not_imp_comm.1 (hx i) hi
      have hj' := not_imp_comm.1 (hx j) hj
      clear * - hi' hj'
      revert i j
      decide
  · intro h
    rcases (by decide : ∀ i j : Fin 4, i.val / 2 = j.val / 2 →
      ({i, j} : Finset (Fin 4)) ⊆ {0, 1} ∨ ({i, j} : Finset (Fin 4)) ⊆ {2, 3}) i j h with h | h
    · exact (simplexSet_double_subset h (a := 2) (by decide) t).trans subset_union_left
    · exact (simplexSet_double_subset h (a := 0) (by decide) t).trans subset_union_right

end Published3.NormalSurface.SubcomplexLink
