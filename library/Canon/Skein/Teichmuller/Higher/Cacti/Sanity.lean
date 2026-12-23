import Canon.Skein.Teichmuller.Higher.Cacti

noncomputable section

open Set OnePoint HigherTeichmuller Filter Topology

namespace HigherTeichmuller.CactiSanity

/-- The square: `Fin 4` cyclically ordered by its linear order. -/
instance (priority := high) squareOrder : CircularOrder (Fin 4) := LinearOrder.toCircularOrder _

/-- `sbtw` on the square, unfolded. -/
theorem sbtw_square {a b c : Fin 4} :
    sbtw a b c ↔ a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b := Iff.rfl

/-- The diagonal `{0, 2}` of the square. -/
def diagGraph : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a.val % 2 = 0 ∧ b.val % 2 = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel diagGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a.val % 2 = 0 ∧ b.val % 2 = 0))

/-- The opposite sides `{0, 1}`, `{2, 3}` of the square. -/
def sidesGraph : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a.val / 2 = b.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel sidesGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a.val / 2 = b.val / 2))

/-- The simple lamination of the square by its diagonal `{0, 2}`: the four-point cyclic set
`0 → 1 → 2 → 3 → 0` with the one pair `{0, 2}` (FG §13.1, the chord of a square). -/
def diag : SimpleLamination (Fin 4) where
  graph := diagGraph
  eq_of_adj := by intro a b c; revert a b c; decide
  not_crossing := by intro a b c d; revert a b c d; simp only [sbtw_square]; decide

/-- The empty lamination of a cyclic set. -/
def botLamination (C : Type*) [CircularOrder C] : SimpleLamination C :=
  ⟨⊥, fun h => by simp at h, fun h => by simp at h⟩

/-- The two diagonals of the square cross, so are never both pairs of a simple lamination. -/
theorem not_adj_crossing (l : SimpleLamination (Fin 4)) : ¬(l.graph.Adj 0 2 ∧ l.graph.Adj 1 3) :=
  fun h => l.not_crossing h.1 h.2 (by simp only [sbtw_square]; decide)

/-- Two opposite sides of the square (parallel chords) form a simple lamination. -/
theorem exists_sides : ∃ l : SimpleLamination (Fin 4), l.graph.Adj 0 1 ∧ l.graph.Adj 2 3 :=
  ⟨⟨sidesGraph, by intro a b c; revert a b c; decide,
    by intro a b c d; revert a b c d; simp only [sbtw_square]; decide⟩,
    (show sidesGraph.Adj 0 1 ∧ sidesGraph.Adj 2 3 by decide)⟩

/-- The pairs of a simple lamination are disjoint: `{0, 1}` and `{0, 2}` are never both pairs. -/
theorem not_adj_shared (l : SimpleLamination (Fin 4)) : ¬(l.graph.Adj 0 1 ∧ l.graph.Adj 0 2) :=
  fun h => absurd (l.eq_of_adj h.1 h.2) (by decide)

/-- Gluing the diagonal identifies its ends in `Fin 4 / {0, 2}`. -/
theorem diag_glued : Quotient.mk diag.glue 0 = Quotient.mk diag.glue 2 :=
  Quotient.sound (Or.inr (show diagGraph.Adj 0 2 by decide))

/-- `{[1], [3]}` is not a cyclic subset of `Fin 4 / {0, 2}`: the diagonal separates `1` and `3`. -/
theorem diag_not_isCyclicSubset :
    ¬diag.IsCyclicSubset {Quotient.mk diag.glue 1, Quotient.mk diag.glue 3} :=
  fun h => h 1 3 (by simp) (by simp) ⟨0, 2, Or.inr (show diagGraph.Adj 0 2 by decide),
    by simp only [sbtw_square]; decide, by simp only [sbtw_square]; decide⟩

/-- With the empty lamination `C/∅ = C` is its own only petal. -/
theorem maximalCyclicSubsets_bot (C : Type*) [CircularOrder C] :
    (botLamination C).maximalCyclicSubsets = {univ} := by
  have hU : (botLamination C).IsCyclicSubset univ := by
    rintro x y - - ⟨a, b, hab, hx, -⟩
    have hab' : a = b ∨ (⊥ : SimpleGraph C).Adj a b := hab
    obtain rfl := hab'.resolve_right (by simp)
    exact sbtw_irrefl_left_right hx
  ext M
  simp only [SimpleLamination.maximalCyclicSubsets, mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun h => eq_univ_of_univ_subset (h.2 hU (subset_univ M)),
    fun h => h ▸ ⟨hU, fun _ _ _ => subset_univ _⟩⟩

/-- A point other than `a` and `b` lies strictly on one side of `{a, b}`. -/
theorem sbtw_or_sbtw_of_ne {C : Type*} [CircularOrder C] {a b x : C} (hxa : x ≠ a) (hxb : x ≠ b)
    (hab : a ≠ b) : sbtw a x b ∨ sbtw b x a := by
  rcases btw_total a x b with h | h
  · refine .inl (sbtw_iff_btw_not_btw.2 ⟨h, fun h' => ?_⟩)
    rcases btw_antisymm h h' with e | e | e
    exacts [hxa e.symm, hxb e, hab e.symm]
  · refine .inr (sbtw_iff_btw_not_btw.2 ⟨h, fun h' => ?_⟩)
    rcases btw_antisymm h h' with e | e | e
    exacts [hxb e.symm, hxa e, hab e]

/-- A point glued to `a` is separated from whatever `a` is separated from: leaves do not cross. -/
theorem isSeparated_of_glue {C : Type*} [CircularOrder C] (l : SimpleLamination C) {x a y : C}
    (hxa : l.glue x a) (h : IsSeparated l.glue a y) : IsSeparated l.glue x y := by
  obtain ⟨c, d, hcd, hca, hdy⟩ := h
  rcases hxa with rfl | hxa
  · exact ⟨c, d, hcd, hca, hdy⟩
  rcases hcd with rfl | hcd
  · exact absurd hca sbtw_irrefl_left_right
  have hxc : x ≠ c := by
    rintro rfl
    obtain rfl := l.eq_of_adj hxa hcd
    exact sbtw_irrefl_right hca
  have hxd : x ≠ d := by
    rintro rfl
    obtain rfl := l.eq_of_adj hxa hcd.symm
    exact sbtw_irrefl_left hca
  rcases sbtw_or_sbtw_of_ne hxc hxd hcd.ne with h | h
  · exact ⟨c, d, Or.inr hcd, h, hdy⟩
  · exact absurd ⟨hca, h⟩ (l.not_crossing hcd hxa.symm)

theorem isSeparated_comm {C : Type*} [CircularOrder C] {r : Setoid C} {x y : C}
    (h : IsSeparated r x y) : IsSeparated r y x := by
  obtain ⟨a, b, hab, hx, hy⟩ := h
  exact ⟨b, a, r.symm hab, hy, hx⟩

/-- The petals of `C/l` are Completion's `cactiPieces`: the images of the complementary regions
of the glued chords. -/
theorem maximalCyclicSubsets_eq_cactiPieces {C : Type*} [CircularOrder C]
    (l : SimpleLamination C) : l.maximalCyclicSubsets = cactiPieces l.glue := by
  let π : C → l.CactiSet := Quotient.mk l.glue
  let P : Set C → Prop := fun R => ∀ x ∈ R, ∀ y ∈ R, ¬IsSeparated l.glue x y
  have hcyc (M : Set l.CactiSet) : l.IsCyclicSubset M ↔ P (π ⁻¹' M) :=
    ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩
  have hsat {R : Set C} (hR : P R) : P (π ⁻¹' (π '' R)) := by
    rintro x ⟨x', hx', ex⟩ y ⟨y', hy', ey⟩ hxy
    have h1 := isSeparated_of_glue l (Quotient.exact ex) hxy
    exact hR y' hy' x' hx'
      (isSeparated_of_glue l (Quotient.exact ey) (isSeparated_comm h1))
  have himg (M : Set l.CactiSet) : π '' (π ⁻¹' M) = M := image_preimage_eq M Quotient.mk_surjective
  ext M
  constructor
  · intro hM
    refine ⟨π ⁻¹' M, ⟨(hcyc M).1 hM.1, fun R' hR' hle => ?_⟩, himg M⟩
    have hle' : M ⊆ π '' R' := (himg M).symm.subset.trans (image_mono hle)
    exact (subset_preimage_image π R').trans
      (preimage_mono (hM.2 ((hcyc _).2 (hsat hR')) hle'))
  · rintro ⟨R, hR, rfl⟩
    refine ⟨(hcyc _).2 (hsat hR.1), fun M' hM' hle => ?_⟩
    have hle' : π ⁻¹' M' ⊆ R :=
      hR.2 ((hcyc M').1 hM') fun x hx => hle (mem_image_of_mem π hx)
    rw [← himg M']
    exact image_mono hle'

/-- The laminations listed by a `LaminatedCyclicSet` are simple laminations in the cyclic set, with the
same gluing. -/
theorem exists_simpleLamination {C : Type*} [CircularOrder C] {π : Type*} [Group π] [MulAction π C]
    (L : LaminatedCyclicSet C π) (l : L.Lamination) :
    ∃ s : SimpleLamination C, s.glue = L.glue l := by
  refine ⟨{ graph := { Adj := fun a b => a ≠ b ∧ L.glue l a b
                       symm := ⟨fun a b h => ⟨h.1.symm, (L.glue l).symm' h.2⟩⟩
                       loopless := ⟨fun a h => h.1 rfl⟩ }
            eq_of_adj := fun {a b c} hb hc => ?_
            not_crossing := fun {a b c d} h h' => L.glue_nonCrossing l a b c d h.2 h'.2 }, ?_⟩
  · rcases L.glue_pair l a b c hb.2 hc.2 with h | h | h
    exacts [absurd h hb.1, absurd h hc.1, h]
  · ext a b
    constructor
    · rintro (rfl | h)
      exacts [(L.glue l).refl' _, h.2]
    · intro h
      by_cases e : a = b
      exacts [Or.inl e, Or.inr ⟨e, h⟩]

/-- With no curves, `l̃` has no leaves: `G∞(S, ∅) = G∞(S)`. -/
theorem liftedLeaves_empty (Γ : Subgroup (GL (Fin 2) ℝ)) : Γ.liftedLeaves ∅ = ⊥ := by
  ext x y
  simp [Subgroup.liftedLeaves]

/-- `l̃` is `Γ`-invariant: `g ∈ Γ` carries leaves to leaves. -/
theorem liftedLeaves_smul (Γ : Subgroup (GL (Fin 2) ℝ)) (L : Set Γ) (g : Γ)
    {x y : Γ.extendedFareySet} (h : (Γ.liftedLeaves L).Adj x y) :
    (Γ.liftedLeaves L).Adj (g • x) (g • y) := by
  obtain ⟨hxy, γ, hγ, k, hx, hy⟩ := h
  refine ⟨fun e => hxy (by simpa using congrArg (g⁻¹ • ·) e), γ, hγ, k * g⁻¹, ?_, ?_⟩
  · rw [mul_smul, inv_smul_smul]
    exact hx
  · rw [mul_smul, inv_smul_smul]
    exact hy

/-- The empty lamination has no `l`-boundary components. -/
theorem isEmpty_lBoundary_bot (C : Type*) [CircularOrder C] (π : Type*) [Group π]
    [MulAction π C] : IsEmpty ((botLamination C).LBoundary π) :=
  ⟨fun x => Quot.ind (β := fun _ => False) (fun d => by simpa [botLamination] using d.adj) x⟩

/-- One diagonal of the square, trivial `π`: its two sides are distinct `l`-boundary components. -/
theorem diag_two_lBoundary :
    ∃ x y : diag.LBoundary (⊥ : Subgroup (Equiv.Perm (Fin 4))), x ≠ y := by
  let d : diag.graph.Dart := ⟨(0, 2), show diagGraph.Adj 0 2 by decide⟩
  have hr : ∀ a b : diag.graph.Dart, (∃ g : (⊥ : Subgroup (Equiv.Perm (Fin 4))),
      g • a.fst = b.fst ∧ g • a.snd = b.snd) → a.fst = b.fst := by
    rintro a b ⟨g, h, -⟩
    rw [← h, show g = 1 from Subtype.ext (Subgroup.mem_bot.1 g.2), one_smul]
  refine ⟨Quot.mk _ d, Quot.mk _ d.symm, fun e => ?_⟩
  have := congrArg (Quot.lift (fun d : diag.graph.Dart => d.fst) hr) e
  have h02 : (0 : Fin 4) = 2 := this
  exact absurd h02 (by decide)

/-- The rays of `(0, 1)`, `(1, 0)`, `(0, -1)` (over `0`, `∞`, `0`) are in the cyclic order of the
double cover: angles `0 < π/2 < π`. -/
theorem sbtw_rays : sbtw (rayOfNeZero ℝ ![0, 1] (by simp)) (rayOfNeZero ℝ ![1, 0] (by simp))
    (rayOfNeZero ℝ ![0, -1] (by simp) : Module.Ray ℝ (Fin 2 → ℝ)) := by
  show Complex.arg ⟨1, 0⟩ < Complex.arg ⟨0, 1⟩ ∧ Complex.arg ⟨0, 1⟩ < Complex.arg ⟨-1, 0⟩ ∨ _
  rw [show (⟨1, 0⟩ : ℂ) = 1 from Complex.ext (by simp) (by simp),
    show (⟨0, 1⟩ : ℂ) = Complex.I from Complex.ext (by simp) (by simp),
    show (⟨-1, 0⟩ : ℂ) = -1 from Complex.ext (by simp) (by simp),
    Complex.arg_one, Complex.arg_I, Complex.arg_neg_one]
  exact Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- The cover is 2:1 over `∞`: the distinct rays `±(1, 0)` both lie over `∞`. -/
theorem toOnePoint_fibre_infty :
    (rayOfNeZero ℝ ![1, 0] (by simp)).toOnePoint = ∞ ∧
      (rayOfNeZero ℝ ![-1, 0] (by simp)).toOnePoint = ∞ ∧
      rayOfNeZero ℝ ![1, 0] (by simp) ≠ rayOfNeZero ℝ (![-1, 0] : Fin 2 → ℝ) (by simp) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · exact (equivProjectivization_symm_apply_mk (K := ℝ) (v := ![1, 0]) (h := by simp)).trans
      (by simp)
  · exact (equivProjectivization_symm_apply_mk (K := ℝ) (v := ![-1, 0]) (h := by simp)).trans
      (by simp)
  · rw [ray_eq_iff, show (![-1, 0] : Fin 2 → ℝ) = -![1, 0] by simp] at h
    exact (by simp : (![1, 0] : Fin 2 → ℝ) ≠ 0) (eq_zero_of_sameRay_self_neg h)

/-- `σ` has no fixed points. -/
theorem doubleCoverInvolution_ne (Γ : Subgroup (GL (Fin 2) ℝ)) (M : Set (OnePoint ℝ))
    (r : Γ.doubleMarkedFareySet M) : Γ.doubleCoverInvolution M r ≠ r :=
  fun h => Module.Ray.ne_neg_self r.1 (congrArg Subtype.val h).symm

/-- The trivial group has no cusps and no hyperbolic elements. -/
theorem extendedFareySet_bot :
    ((⊥ : Subgroup (GL (Fin 2) ℝ)).extendedFareySet : Set (OnePoint ℝ)) = ∅ := by
  refine eq_empty_of_forall_notMem fun c hc => ?_
  rcases hc with ⟨g, hg, hp, -⟩ | ⟨g, hg, -, hh, -⟩
  · obtain rfl := Subgroup.mem_bot.1 hg
    exact hp.1 ⟨1, by simp⟩
  · obtain rfl := Subgroup.mem_bot.1 hg
    have : (1 : Matrix (Fin 2) (Fin 2) ℝ).discr = 0 := by
      rw [Matrix.discr_fin_two, Matrix.trace_one]
      norm_num
    exact absurd hh (by simp [Matrix.IsHyperbolic, this])

theorem limitSet_bot : (⊥ : Subgroup (GL (Fin 2) ℝ)).limitSet = ∅ := by
  rw [Subgroup.limitSet, extendedFareySet_bot, closure_empty]

theorem toOnePoint_rayOfNeZero (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    (rayOfNeZero ℝ v hv).toOnePoint = if v 1 = 0 then ∞ else (((v 1)⁻¹ * v 0 : ℝ) : OnePoint ℝ) :=
  equivProjectivization_symm_apply_mk (K := ℝ) (v := v) (h := hv)

theorem rayOfNeZero_eq_of_eq_smul {v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) {c : ℝ}
    (hc : 0 < c) (e : v = c • w) : rayOfNeZero ℝ v hv = rayOfNeZero ℝ w hw := by
  subst e
  exact (ray_eq_iff hv hw).2 (SameRay.sameRay_pos_smul_left w hc)

/-- `F̃∞` for the trivial group with `M = {0, ∞}`: the gaps are `(0, ∞)` and `(∞, 0)`, and the rays
over their first endpoints are `±(0, 1)` (over `0`) and `±(1, 0)` (over `∞`). -/
theorem doubleMarkedFareySet_bot :
    (⊥ : Subgroup (GL (Fin 2) ℝ)).doubleMarkedFareySet {((0 : ℝ) : OnePoint ℝ), ∞} =
      {rayOfNeZero ℝ ![0, 1] (by simp), rayOfNeZero ℝ ![0, -1] (by simp),
        rayOfNeZero ℝ ![1, 0] (by simp), rayOfNeZero ℝ ![-1, 0] (by simp)} := by
  have hM : (⊥ : Subgroup (GL (Fin 2) ℝ)).limitSet ∪ {((0 : ℝ) : OnePoint ℝ), ∞} =
      {((0 : ℝ) : OnePoint ℝ), ∞} := by
    rw [limitSet_bot, empty_union]
  have hgap {a b : OnePoint ℝ} (ha : a ∈ ({((0 : ℝ) : OnePoint ℝ), ∞} : Set (OnePoint ℝ)))
      (hb : b ∈ ({((0 : ℝ) : OnePoint ℝ), ∞} : Set (OnePoint ℝ))) (hab : a ≠ b) :
      (a, b) ∈ (⊥ : Subgroup (GL (Fin 2) ℝ)).markedFareySet {((0 : ℝ) : OnePoint ℝ), ∞} := by
    refine ⟨show a ∈ _ by rw [hM]; exact ha, show b ∈ _ by rw [hM]; exact hb, hab, fun x hx => ?_⟩
    rw [hM] at hx
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hx with rfl | rfl <;>
      first | exact absurd rfl hab | exact sbtw_irrefl_left | exact sbtw_irrefl_right
  have h0 : ((0 : ℝ) : OnePoint ℝ) ∈ ({((0 : ℝ) : OnePoint ℝ), ∞} : Set (OnePoint ℝ)) := .inl rfl
  have hi : (∞ : OnePoint ℝ) ∈ ({((0 : ℝ) : OnePoint ℝ), ∞} : Set (OnePoint ℝ)) := .inr rfl
  ext r
  constructor
  · rintro ⟨p, ⟨hp, -⟩, e⟩
    rw [hM] at hp
    induction r using Module.Ray.ind with | h v hv => ?_
    rw [toOnePoint_rayOfNeZero] at e
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hp with h | h <;> rw [h] at e
    · split_ifs at e with h1
      · exact absurd e (infty_ne_coe _)
      have hv0 : v 0 = 0 := (mul_eq_zero.1 (OnePoint.coe_injective e)).resolve_left (inv_ne_zero h1)
      rcases lt_or_gt_of_ne h1 with hn | hp'
      · refine .inr (.inl (rayOfNeZero_eq_of_eq_smul _ _ (neg_pos.2 hn) (funext fun i => ?_)))
        fin_cases i <;> simp [hv0]
      · refine .inl (rayOfNeZero_eq_of_eq_smul _ _ hp' (funext fun i => ?_))
        fin_cases i <;> simp [hv0]
    · split_ifs at e with h1
      · have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
        rcases lt_or_gt_of_ne hv0 with hn | hp'
        · refine .inr (.inr (.inr (rayOfNeZero_eq_of_eq_smul _ _ (neg_pos.2 hn)
            (funext fun i => ?_))))
          fin_cases i <;> simp [h1]
        · refine .inr (.inr (.inl (rayOfNeZero_eq_of_eq_smul _ _ hp' (funext fun i => ?_))))
          fin_cases i <;> simp [h1]
      · exact absurd e (coe_ne_infty _)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, hgap h0 hi (coe_ne_infty _), by rw [toOnePoint_rayOfNeZero]; simp⟩
    · exact ⟨_, hgap h0 hi (coe_ne_infty _), by rw [toOnePoint_rayOfNeZero]; simp⟩
    · exact ⟨_, hgap hi h0 (infty_ne_coe _), by rw [toOnePoint_rayOfNeZero]; simp⟩
    · exact ⟨_, hgap hi h0 (infty_ne_coe _), by rw [toOnePoint_rayOfNeZero]; simp⟩

/-- The ray of `(1, 1)` lies over `1`, which is not the first endpoint of a gap, so it is not in
`F̃∞` for the trivial group with `M = {0, ∞}`. -/
theorem ray_one_one_notMem_doubleMarkedFareySet_bot :
    rayOfNeZero ℝ ![1, 1] (by simp) ∉
      (⊥ : Subgroup (GL (Fin 2) ℝ)).doubleMarkedFareySet {((0 : ℝ) : OnePoint ℝ), ∞} := by
  rintro ⟨p, ⟨hp, -⟩, e⟩
  rw [limitSet_bot, empty_union] at hp
  rw [toOnePoint_rayOfNeZero] at e
  rcases hp with h | h <;> rw [h] at e <;> simp at e

/-- Homogeneous coordinates of a point of `P¹(ℝ)`: `t ↦ (t, 1)`, `∞ ↦ (1, 0)`. -/
def hvec (x : OnePoint ℝ) : Fin 2 → ℝ := x.elim ![1, 0] fun t => ![t, 1]

theorem hvec_ne_zero (x : OnePoint ℝ) : hvec x ≠ 0 := by
  induction x using OnePoint.rec <;> simp [hvec]

theorem equivProjectivization_eq_mk (x : OnePoint ℝ) :
    equivProjectivization ℝ x = Projectivization.mk ℝ (hvec x) (hvec_ne_zero x) := by
  induction x using OnePoint.rec <;> rfl

/-- `det (u, w)` on `ℝ²`. -/
def det2 (u w : Fin 2 → ℝ) : ℝ := u 0 * w 1 - u 1 * w 0

theorem detVolumeForm_det (u w : Fin 2 → ℝ) : detVolumeForm.det ![u, w] = det2 u w := by
  show Matrix.det (Matrix.of ![u, w]) = _
  simp [Matrix.det_fin_two, det2]

/-- FG (9.7) on representatives: `r⁺ = ω(v₁,v₂)ω(v₃,v₄) / (ω(v₁,v₄)ω(v₂,v₃))`. -/
theorem crossRatio_mk (v₁ v₂ v₃ v₄ : Fin 2 → ℝ) (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) (h₃ : v₃ ≠ 0)
    (h₄ : v₄ ≠ 0) :
    Projectivization.crossRatio detVolumeForm (Projectivization.mk ℝ v₁ h₁)
      (Projectivization.mk ℝ v₂ h₂) (Projectivization.mk ℝ v₃ h₃) (Projectivization.mk ℝ v₄ h₄) =
      det2 v₁ v₂ * det2 v₃ v₄ / (det2 v₁ v₄ * det2 v₂ v₃) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v₁ h₁
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v₂ h₂
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v₃ h₃
  obtain ⟨d, hd⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v₄ h₄
  unfold Projectivization.crossRatio
  rw [← ha, ← hb, ← hc, ← hd]
  simp only [detVolumeForm_det, det2, Units.smul_def, Pi.smul_apply, smul_eq_mul]
  have hs : (a : ℝ) * b * c * d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero a.ne_zero b.ne_zero) c.ne_zero) d.ne_zero
  rw [eq_comm, ← mul_div_mul_left _ _ hs]
  congr 1 <;> ring

/-- The cross-ratio of four points of `P¹(ℝ)` in homogeneous coordinates. -/
def cr (a b c d : OnePoint ℝ) : ℝ :=
  det2 (hvec a) (hvec b) * det2 (hvec c) (hvec d) /
    (det2 (hvec a) (hvec d) * det2 (hvec b) (hvec c))

theorem crossRatioCoords_eq {D : Type*} (ψ : D → OnePoint ℝ) (q : Fin 4 ↪ D) :
    crossRatioCoords ψ q = (cr (ψ (q 0)) (ψ (q 1)) (ψ (q 2)) (ψ (q 3)) : OnePoint ℝ) := by
  simp only [crossRatioCoords, equivProjectivization_eq_mk, crossRatio_mk, cr]

/-- The linear order `ℝ < ∞` on `P¹(ℝ)` from which its cyclic order is made. -/
abbrev key (x : OnePoint ℝ) : WithTop ℝ := x.elim ⊤ (↑)

theorem det2_neg_of_lt {x y : OnePoint ℝ} (h : key x < key y) : det2 (hvec x) (hvec y) < 0 := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · exact absurd h (lt_irrefl _)
  · exact absurd h not_top_lt
  · simp [det2, hvec]
  · have := WithTop.coe_lt_coe.1 h
    simp [det2, hvec]
    linarith

theorem det2_pos_of_lt {x y : OnePoint ℝ} (h : key y < key x) : 0 < det2 (hvec x) (hvec y) := by
  have := det2_neg_of_lt h
  simp only [det2] at this ⊢
  linarith

/-- Four cyclically ordered points of `P¹(ℝ)` have positive cross-ratio `r⁺`. -/
theorem cr_pos {a b c d : OnePoint ℝ} (h₁ : sbtw a b c) (h₂ : sbtw a c d) : 0 < cr a b c d := by
  change key a < key b ∧ key b < key c ∨ key b < key c ∧ key c < key a ∨
    key c < key a ∧ key a < key b at h₁
  change key a < key c ∧ key c < key d ∨ key c < key d ∧ key d < key a ∨
    key d < key a ∧ key a < key c at h₂
  unfold cr
  rcases h₁ with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases h₂ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  · exact div_pos (mul_pos_of_neg_of_neg (det2_neg_of_lt h1) (det2_neg_of_lt h2'))
      (mul_pos_of_neg_of_neg (det2_neg_of_lt (h2.trans h2')) (det2_neg_of_lt h1'))
  · exact absurd (h1.trans (h1'.trans (h2.trans h2'))) (lt_irrefl _)
  · exact div_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (det2_neg_of_lt h1) (det2_pos_of_lt (h2.trans (h1.trans h1'))))
      (mul_neg_of_pos_of_neg (det2_pos_of_lt h2) (det2_neg_of_lt h1'))
  · exact absurd (h1'.trans h2) (lt_irrefl _)
  · exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (det2_pos_of_lt (h1.trans h1')) (det2_neg_of_lt h2))
      (mul_neg_of_pos_of_neg (det2_pos_of_lt h2') (det2_neg_of_lt h1))
  · exact absurd (h1'.trans h2') (lt_irrefl _)
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact div_pos (mul_pos_of_neg_of_neg (det2_neg_of_lt h1') (det2_neg_of_lt h2))
      (mul_pos (det2_pos_of_lt h2') (det2_pos_of_lt (h1.trans h1')))
  · exact absurd (h1.trans h2') (lt_irrefl _)

/-- A positive configuration has positive coordinates at cyclically ordered quadruples. -/
theorem crossRatioCoords_pos {C : Type*} [CircularOrder C] {ψ : C → OnePoint ℝ}
    (hψ : Function.Injective ψ) (hpos : IsPositiveAlongP1 id ψ) {q : Fin 4 ↪ C}
    (hq : sbtw (q 0) (q 1) (q 2) ∧ sbtw (q 0) (q 2) (q 3)) :
    ∃ r : ℝ, 0 < r ∧ crossRatioCoords ψ q = r := by
  have ne {i j : Fin 4} (h : i ≠ j) : ψ (q i) ≠ ψ (q j) := fun e => h (q.injective (hψ e))
  exact ⟨_, cr_pos (hpos _ _ _ hq.1 (ne (by decide)) (ne (by decide)) (ne (by decide)))
    (hpos _ _ _ hq.2 (ne (by decide)) (ne (by decide)) (ne (by decide))), crossRatioCoords_eq ψ q⟩

/-- The four cyclically ordered points `0, 1, ∞, -2` of `P¹(ℝ)`. -/
def q4 : Fin 4 ↪ OnePoint ℝ :=
  ⟨![((0 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ), ∞, ((-2 : ℝ) : OnePoint ℝ)], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at h⟩

/-- FG (9.7): `r⁺(0, 1, ∞, -2) = 1/2`, `r⁺ = (x₁-x₂)(x₃-x₄)/((x₁-x₄)(x₂-x₃))`. -/
theorem crossRatioCoords_q4 : crossRatioCoords id q4 = (((1 : ℝ) / 2 : ℝ) : OnePoint ℝ) := by
  have e0 : q4 0 = ((0 : ℝ) : OnePoint ℝ) := rfl
  have e1 : q4 1 = ((1 : ℝ) : OnePoint ℝ) := rfl
  have e2 : q4 2 = ∞ := rfl
  have e3 : q4 3 = ((-2 : ℝ) : OnePoint ℝ) := rfl
  rw [crossRatioCoords_eq, id, id, id, id, e0, e1, e2, e3]
  congr 1
  simp [cr, det2, hvec]

/-- `M̄⁺_{0,C}` has no negative coordinate at a cyclically ordered quadruple: positive
configurations have coordinates in `(0, ∞)` there, and `[0, ∞]` is closed. -/
theorem notMem_positiveClosure_of_neg {C : Type*} [CircularOrder C]
    {x : (Fin 4 ↪ C) → OnePoint ℝ} {q : Fin 4 ↪ C}
    (hq : sbtw (q 0) (q 1) (q 2) ∧ sbtw (q 0) (q 2) (q 3)) {r : ℝ} (hr : r < 0)
    (hx : x q = r) : x ∉ positiveClosure C := by
  let U : Set ((Fin 4 ↪ C) → OnePoint ℝ) := {y | y q ∈ ((↑) : ℝ → OnePoint ℝ) '' Iio 0}
  have hU : IsOpen U := (OnePoint.isOpenMap_coe _ isOpen_Iio).preimage (continuous_apply q)
  have hsub : positivePart C ⊆ Uᶜ := by
    rintro _ ⟨ψ, ⟨hψ, hpos⟩, rfl⟩ ⟨s, hs, e⟩
    obtain ⟨t, ht, e'⟩ := crossRatioCoords_pos hψ hpos hq
    rw [e'] at e
    exact absurd (OnePoint.coe_injective e ▸ hs : t < 0) (not_lt.2 ht.le)
  exact fun h => closure_minimal hsub hU.isClosed_compl h ⟨r, hr, hx.symm⟩

/-- The configurations `(0, t, 1, ∞)` on the square. -/
def squareConfig (t : ℝ) : Fin 4 → OnePoint ℝ :=
  ![((0 : ℝ) : OnePoint ℝ), (t : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ), ∞]

theorem strictMono_squareConfig {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    StrictMono fun i => key (squareConfig t i) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  · exact WithTop.coe_lt_coe.2 ht.1
  · exact WithTop.coe_lt_coe.2 ht.2
  · exact WithTop.coe_lt_top _

theorem squareConfig_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (squareConfig t) ∧ IsPositiveAlongP1 id (squareConfig t) := by
  have hm := strictMono_squareConfig ht
  refine ⟨fun i j e => hm.injective (congrArg key e), fun a b c h _ _ _ => ?_⟩
  change key _ < key _ ∧ key _ < key _ ∨ key _ < key _ ∧ key _ < key _ ∨
    key _ < key _ ∧ key _ < key _
  rcases (sbtw_square.1 h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [.inl ⟨hm h1, hm h2⟩, .inr (.inl ⟨hm h1, hm h2⟩), .inr (.inr ⟨hm h1, hm h2⟩)]

/-- `M̄⁺_{0,C}` is larger than `M⁺_{0,C}`: for the square, a limit of `(0, t, 1, ∞)` as `t → 0`
has coordinate `0` at the cyclically ordered quadruple `(0, 1, 2, 3)`, where every positive
configuration has a positive coordinate. -/
theorem exists_mem_positiveClosure_notMem_positivePart :
    ∃ x ∈ positiveClosure (Fin 4), x (Function.Embedding.refl _) = ((0 : ℝ) : OnePoint ℝ) ∧
      x ∉ positivePart (Fin 4) := by
  let F : ℝ → (Fin 4 ↪ Fin 4) → OnePoint ℝ := fun t => crossRatioCoords (squareConfig t)
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (map F (𝓝[>] (0 : ℝ)))
  have hF : F ⁻¹' positivePart (Fin 4) ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t ht => ⟨_, squareConfig_mem ht, rfl⟩
  have hq : ∀ i j : Fin 4, (Function.Embedding.refl (Fin 4)) i = i := fun _ _ => rfl
  have hlim : Tendsto (fun t => F t (Function.Embedding.refl _)) (𝓝[>] (0 : ℝ))
      (𝓝 ((0 : ℝ) : OnePoint ℝ)) := by
    have e (t : ℝ) : F t (Function.Embedding.refl _) =
        (((0 * 1 - 1 * t) * (1 * 0 - 1 * 1) / ((0 * 0 - 1 * 1) * (t * 1 - 1 * 1)) : ℝ) :
          OnePoint ℝ) := by
      simp only [F, crossRatioCoords_eq]
      rfl
    simp only [e]
    refine (OnePoint.continuous_coe.tendsto _).comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have hc : ContinuousAt (fun t : ℝ => (0 * 1 - 1 * t) * (1 * 0 - 1 * 1) /
        ((0 * 0 - 1 * 1) * (t * 1 - 1 * 1))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hc.tendsto
  have hx0 : x (Function.Embedding.refl _) = ((0 : ℝ) : OnePoint ℝ) :=
    eq_of_nhds_neBot (hx.map (continuous_apply _).continuousAt (tendsto_map'_iff.2 hlim))
  refine ⟨x, mem_closure_iff_clusterPt.2 (hx.mono (le_principal_iff.2 (mem_map.2 hF))), hx0, ?_⟩
  rintro ⟨ψ, ⟨hψ, hpos⟩, e⟩
  obtain ⟨r, hr, hr'⟩ := crossRatioCoords_pos hψ hpos (q := Function.Embedding.refl _)
    (by simp only [Function.Embedding.refl_apply, sbtw_square]; decide)
  rw [e, hx0] at hr'
  exact hr.ne (OnePoint.coe_injective hr')

/-- The uniformisation `G∞(S) ⊆ ∂ℍ` is a point of `X⁺_{PGL₂,S}`, hence of its closure. -/
theorem val_mem_teichmullerClosure (Γ : Subgroup (GL (Fin 2) ℝ)) :
    crossRatioCoords (Subtype.val : Γ.extendedFareySet → OnePoint ℝ) ∈ Γ.teichmullerClosure :=
  subset_closure ⟨Subtype.val, ⟨Subtype.val_injective, fun _ _ _ h _ _ _ => h,
    fun γ => ⟨γ, fun _ => rfl⟩⟩, rfl⟩

/-- `X̄⁺_{PGL₂,S} ⊆ M̄⁺_{0,C}` for `C = G∞(S)`. -/
theorem teichmullerClosure_subset (Γ : Subgroup (GL (Fin 2) ℝ)) :
    Γ.teichmullerClosure ⊆ positiveClosure Γ.extendedFareySet :=
  closure_mono (image_mono fun _ h => ⟨h.1, h.2.1⟩)

/-- `X̄⁺_{PGL₂,S}` has no negative coordinate at a cyclically ordered quadruple of `G∞(S)`. -/
theorem notMem_teichmullerClosure_of_neg (Γ : Subgroup (GL (Fin 2) ℝ))
    {x : (Fin 4 ↪ Γ.extendedFareySet) → OnePoint ℝ} {q : Fin 4 ↪ Γ.extendedFareySet}
    (hq : sbtw (q 0) (q 1) (q 2) ∧ sbtw (q 0) (q 2) (q 3)) {r : ℝ} (hr : r < 0)
    (hx : x q = r) : x ∉ Γ.teichmullerClosure := fun h =>
  notMem_positiveClosure_of_neg hq hr hx (teichmullerClosure_subset Γ h)

/-- The identity of `P¹(ℝ)` is positive. -/
theorem isPositiveAlongP1_id : IsPositiveAlongP1 (id : OnePoint ℝ → OnePoint ℝ) id :=
  fun _ _ _ h _ _ _ => h

/-- The reflection `x ↦ -x` of `P¹(ℝ)` reverses the cyclic order, so is not positive. -/
theorem not_isPositiveAlongP1_neg : ¬IsPositiveAlongP1 (id : OnePoint ℝ → OnePoint ℝ)
    (fun x => x.elim ∞ fun t => ((-t : ℝ) : OnePoint ℝ)) := by
  intro h
  have h01 : sbtw ((0 : ℝ) : OnePoint ℝ) ((1 : ℝ) : OnePoint ℝ) ∞ := by
    show ((0 : ℝ) : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ) ∧ ((1 : ℝ) : WithTop ℝ) < ⊤ ∨ _
    exact Or.inl ⟨WithTop.coe_lt_coe.2 one_pos, WithTop.coe_lt_top _⟩
  have := h _ _ _ h01 (fun e => (by norm_num : (-0 : ℝ) ≠ -1) (OnePoint.coe_injective
    (show ((-0 : ℝ) : OnePoint ℝ) = ((-1 : ℝ) : OnePoint ℝ) from e))) (coe_ne_infty _)
    (infty_ne_coe _)
  change ((-0 : ℝ) : WithTop ℝ) < ((-1 : ℝ) : WithTop ℝ) ∧ ((-1 : ℝ) : WithTop ℝ) < ⊤ ∨
    ((-1 : ℝ) : WithTop ℝ) < ⊤ ∧ (⊤ : WithTop ℝ) < ((-0 : ℝ) : WithTop ℝ) ∨
    (⊤ : WithTop ℝ) < ((-0 : ℝ) : WithTop ℝ) ∧ ((-0 : ℝ) : WithTop ℝ) < ((-1 : ℝ) : WithTop ℝ)
    at this
  rcases this with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h3, -⟩
  · have := WithTop.coe_lt_coe.1 h1
    norm_num at this
  · exact not_top_lt h2
  · exact not_top_lt h3

/-- With no leaves, the cell of `∅` in `M̄⁺_{0,P¹(ℝ)}` contains the identity configuration. -/
theorem positiveCell_bot_nonempty : (botLamination (OnePoint ℝ)).positiveCell.Nonempty := by
  let ψ : (botLamination (OnePoint ℝ)).CactiSet → OnePoint ℝ := Quotient.lift id fun a b h =>
    (show a = b ∨ (⊥ : SimpleGraph (OnePoint ℝ)).Adj a b from h).resolve_right (by simp)
  have hψ : Function.Injective ψ := fun p q e => by
    induction p using Quotient.inductionOn with | h a =>
    induction q using Quotient.inductionOn with | h b =>
    exact Quotient.sound (Or.inl e)
  exact ⟨fun μ => crossRatioCoords (fun p : μ.1 => ψ p.1),
    fun μ => ⟨fun p => ψ p.1, fun p q e => Subtype.ext (hψ e), fun _ _ _ h _ _ _ => h, rfl⟩⟩

end HigherTeichmuller.CactiSanity
