/-
Positions and twists of crossing lines are additive up to a constant.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Family
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Position

/-!
# Additivity of twists

Three lines across a line `L` over a distinct family have ends on one side of `L`.  The position
of the third among the translates of the first is the sum of that of the second among those of the
first and of the third among those of the second, up to two, as the ends are ordered.  So twists
are additive up to two.

## Main results

* `NormalSurfaces.Conjugacy.InPosition.exists_sameEnds`: the direction of a crossing line.
* `NormalSurfaces.Conjugacy.IsDistinctFamily.endPos_add`: positions.
* `NormalSurfaces.Conjugacy.IsDistinctFamily.natAbs_lineTwist_add`: twists.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier} {L X Y : Line p}
  {g h : Canon.deckTransformations p} (hp : IsCoveringMap p) (hps : Surjective p)

include hp hps

/-- The ends of a crossing line on the two sides of `L`. -/
theorem InPosition.exists_bit (hX : InPosition L X) (hXL : (L.range ∩ X.range).Nonempty)
    {σ : E → Bool} (hσ : IsSide p L.lift σ) (hg : g = X.elt ∨ g = X.elt⁻¹) :
    ∃ c, (∀ u, ∀ᶠ n : ℕ in atTop, g ^ n • u ∉ L.range ∧ σ (g ^ n • u) = c) ∧
      ∀ u, ∀ᶠ n : ℕ in atTop, g⁻¹ ^ n • u ∉ L.range ∧ σ (g⁻¹ ^ n • u) = !c := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨_, hzL, t, rfl⟩ := hXL
  obtain ⟨c, -, -, hc, hc'⟩ := hX.exists_eventually o hp hps hσ hzL
  rcases hg with rfl | rfl
  · exact ⟨c, hc, hc'⟩
  · exact ⟨!c, hc', by simpa using hc⟩

/-- One direction of a crossing line ends with a given end. -/
theorem InPosition.exists_sameEnds (hX : InPosition L X) (hXL : (L.range ∩ X.range).Nonempty)
    (hh : SameEnds L.range h h) :
    ∃ g, (g = X.elt ∨ g = X.elt⁻¹) ∧ SameEnds L.range g h := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨σ, hσ⟩ := exists_isSide o hp L
  obtain ⟨c, hc, hc'⟩ := hX.exists_bit hp hps hXL hσ (.inl rfl)
  obtain ⟨d, hd⟩ := hσ.exists_eventually (g := h) (L.zpow_notMem_of_sameEnds hp hh)
    (L.smul_lift_zero_mem hp)
  rcases Bool.eq_or_eq_not c d with e | e
  · exact ⟨_, .inl rfl, (hσ.sameEnds_iff hc hd).2 e⟩
  · exact ⟨_, .inr rfl, (hσ.sameEnds_iff hc' hd).2 (by rw [e, Bool.not_not])⟩

/-- Lines which end together at one end end together at the other. -/
theorem InPosition.sameEnds_inv (hX : InPosition L X) (hXL : (L.range ∩ X.range).Nonempty)
    (hY : InPosition L Y) (hYL : (L.range ∩ Y.range).Nonempty) (hg : g = X.elt ∨ g = X.elt⁻¹)
    (hh : h = Y.elt ∨ h = Y.elt⁻¹) (hgh : SameEnds L.range g h) :
    SameEnds L.range g⁻¹ h⁻¹ := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨σ, hσ⟩ := exists_isSide o hp L
  obtain ⟨c, hc, hc'⟩ := hX.exists_bit hp hps hXL hσ hg
  obtain ⟨d, hd, hd'⟩ := hY.exists_bit hp hps hYL hσ hh
  exact (hσ.sameEnds_iff hc' hd').2 (by rw [(hσ.sameEnds_iff hc hd).1 hgh])

omit hps in
/-- Translating along `L` keeps the sides of the ends. -/
theorem sameEnds_conj (hgh : SameEnds L.range g h) (a b : ℤ) :
    SameEnds L.range (L.elt ^ a * g * (L.elt ^ a)⁻¹) (L.elt ^ b * h * (L.elt ^ b)⁻¹) := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨σ, hσ⟩ := exists_isSide o hp L
  have key : ∀ (x : Canon.deckTransformations p), SameEnds L.range x x → ∀ a : ℤ, ∃ c,
      (∀ u, ∀ᶠ n : ℕ in atTop, x ^ n • u ∉ L.range ∧ σ (x ^ n • u) = c) ∧ ∀ u, ∀ᶠ n : ℕ in atTop,
        (L.elt ^ a * x * (L.elt ^ a)⁻¹) ^ n • u ∉ L.range ∧
          σ ((L.elt ^ a * x * (L.elt ^ a)⁻¹) ^ n • u) = c := by
    intro x hx a
    obtain ⟨c, hc⟩ := hσ.exists_eventually (g := x) (L.zpow_notMem_of_sameEnds hp hx)
      (L.smul_lift_zero_mem hp)
    refine ⟨c, hc, fun u => (hc ((L.elt ^ a)⁻¹ • u)).mono fun n hn => ?_⟩
    rw [conj_pow, mul_smul, mul_smul]
    refine ⟨fun hm => hn.1 ?_, ?_⟩
    · rwa [← L.zpow_smul_range a, smul_mem_smul_set_iff] at hm
    · rw [hσ.keep _ (by rw [← L.lift_add_int]; exact mem_range_self _), hn.2]
  obtain ⟨c, hc, hca⟩ := key g hgh.refl_left a
  obtain ⟨d, hd, hdb⟩ := key h hgh.symm.refl_left b
  exact (hσ.sameEnds_iff hca hdb).2 ((hσ.sameEnds_iff hc hd).1 hgh)

variable {ι : Type} {e : ι → SimpleClosedCurve (𝓡 2) M.carrier} {iL iX iY iZ : ι} {Z : Line p}
  {k : Canon.deckTransformations p}

/-- The position of an end against its own line is at most zero. -/
theorem InPosition.endPos_self_le (hX : InPosition L X)
    (hXL : (L.range ∩ X.range).Nonempty) (hg : g = X.elt ∨ g = X.elt⁻¹) :
    endPos L.elt X.range g ≤ 0 := by
  refine ((hX.endsBeyond hp hps hXL hg).endPos_bounds hp hps hX hXL
    ⟨hX.transverse, hX.minimal, hX.minimal', hX.not_null, hX.not_null'⟩ (k := 0) ?_).2
  obtain ⟨z, hzL, hzX⟩ := hXL
  have hgX : g • X.range = X.range := by
    rcases hg with rfl | rfl
    · simpa using X.zpow_smul_range 1
    · simpa using X.zpow_smul_range (-1)
  exact ⟨g • z, by rw [Line.smul_range]; exact smul_mem_smul_set hzL,
    by rw [zpow_zero, one_smul, ← hgX]; exact smul_mem_smul_set hzX⟩

omit hp hps [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A translate along `L` of a line meeting `L` meets it. -/
private theorem meets_zpow_smul (a : ℤ) {W : Line p} (hW : (L.range ∩ W.range).Nonempty) :
    (L.range ∩ (L.elt ^ a • W).range).Nonempty := by
  obtain ⟨z, hzL, hzW⟩ := hW
  exact ⟨L.elt ^ a • z, by rw [← L.zpow_smul_range a]; exact smul_mem_smul_set hzL,
    by rw [Line.smul_range]; exact smul_mem_smul_set hzW⟩

omit hp hps [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Directions of translates are the conjugates of directions. -/
private theorem dir_zpow_smul (a : ℤ) {W : Line p} {x : Canon.deckTransformations p}
    (hx : x = W.elt ∨ x = W.elt⁻¹) :
    L.elt ^ a * x * (L.elt ^ a)⁻¹ = (L.elt ^ a • W).elt ∨
      L.elt ^ a * x * (L.elt ^ a)⁻¹ = (L.elt ^ a • W).elt⁻¹ :=
  hx.imp (fun e => by rw [e, Line.smul_elt]) fun e => by rw [e, Line.smul_elt, conj_inv]

omit hp hps [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Being behind, moved along `L`. -/
private theorem behind_conj_iff (γ : Canon.deckTransformations p) (a b : ℤ) (S : Set E)
    (x : Canon.deckTransformations p) :
    SameEnds (γ ^ a • S) (γ ^ b * x * (γ ^ b)⁻¹) γ⁻¹ ↔ SameEnds (γ ^ (a - b) • S) x γ⁻¹ := by
  rw [behind_zpow_iff, behind_zpow_iff, show γ ^ (-a) * (γ ^ b * x * (γ ^ b)⁻¹) * γ ^ a =
    γ ^ (-(a - b)) * x * γ ^ (a - b) by group]

/-- **Positions are additive up to two.** -/
theorem IsDistinctFamily.endPos_add (he : IsDistinctFamily e) (hL : L.curve = e iL)
    (hXe : X.curve = e iX) (hYe : Y.curve = e iY) (hZe : Z.curve = e iZ)
    (hXi : iL ≠ iX) (hYi : iL ≠ iY) (hZi : iL ≠ iZ) (hXL : (L.range ∩ X.range).Nonempty)
    (hYL : (L.range ∩ Y.range).Nonempty) (hZL : (L.range ∩ Z.range).Nonempty)
    (hg : g = X.elt ∨ g = X.elt⁻¹) (hh : h = Y.elt ∨ h = Y.elt⁻¹)
    (hk : k = Z.elt ∨ k = Z.elt⁻¹) (hgh : SameEnds L.range g h) (hhk : SameEnds L.range h k) :
    endPos L.elt X.range h + endPos L.elt Y.range k ≤ endPos L.elt X.range k ∧
      endPos L.elt X.range k ≤ endPos L.elt X.range h + endPos L.elt Y.range k + 2 := by
  obtain ⟨o⟩ := M.nonempty_orientation
  set γ := L.elt with hγ
  have hX := he.inPosition hL hXe hXi
  have hY := he.inPosition hL hYe hYi
  have hZ := he.inPosition hL hZe hZi
  have hpos : ∀ (a : ℤ) {W : Line p}, InPosition L W → InPosition L (γ ^ a • W) :=
    fun a W hW => ⟨hW.transverse, hW.minimal, hW.minimal', hW.not_null, hW.not_null'⟩
  have hbeh' : ∀ (a : ℤ) (W : Line p) (x : Canon.deckTransformations p),
      SameEnds (γ ^ a • W).range x γ⁻¹ ↔ SameEnds (γ ^ a • W.range) x γ⁻¹ := fun a W x => by
    rw [Line.smul_range]
  -- positions
  have hpXh := (hY.endsBeyond hp hps hYL hh).not_behind_iff hp hps hX hXL
    (X := X) ⟨hX.transverse, hX.minimal, hX.minimal', hX.not_null, hX.not_null'⟩
  have hpYk := (hZ.endsBeyond hp hps hZL hk).not_behind_iff hp hps hY hYL
    (X := Y) ⟨hY.transverse, hY.minimal, hY.minimal', hY.not_null, hY.not_null'⟩
  have hpXk := (hZ.endsBeyond hp hps hZL hk).not_behind_iff hp hps hX hXL
    (X := X) ⟨hX.transverse, hX.minimal, hX.minimal', hX.not_null, hX.not_null'⟩
  have hgp := (hX.endsBeyond hp hps hXL hg).not_behind_iff hp hps hX hXL
    (X := X) ⟨hX.transverse, hX.minimal, hX.minimal', hX.not_null, hX.not_null'⟩
  have hself : endPos γ X.range g ≤ 0 := hX.endPos_self_le hp hps hXL hg
  set a := endPos γ X.range h
  set b := endPos γ Y.range k
  set r := endPos γ X.range k
  constructor
  · -- the translate by the sum is not passed
    refine (hpXk _).1 ((hbeh' _ X k).not.1 ?_)
    refine not_behind_trans o hp hps (L := L) (X := γ ^ (a + b) • X) (Y := γ ^ b • Y) (Z := Z)
      (hpos _ hX) (hpos _ hY) hZ
      (he.isGeneralPair hp hps hL hXe hYe hXi hYi) (he.isGeneralPair hp hps hL hYe hZe hYi hZi)
      (he.isGeneralPair hp hps hL hXe hZe hXi hZi)
      (meets_zpow_smul _ hXL) (meets_zpow_smul _ hYL) hZL
      (dir_zpow_smul _ hg) (dir_zpow_smul _ hh) hk (sameEnds_conj hp hgh _ _) ?_ ?_ ?_
    · simpa using sameEnds_conj hp hhk b 0
    · rw [hbeh', behind_conj_iff, add_sub_cancel_right, hpXh]
    · rw [hbeh', hpYk]
  · by_contra! hlt
    have h₁ : ¬ SameEnds (γ ^ r • X).range (γ ^ (b + 1) * h * (γ ^ (b + 1))⁻¹) γ⁻¹ := by
      refine not_behind_trans o hp hps (L := L) (X := γ ^ r • X) (Y := Z) (Z := γ ^ (b + 1) • Y)
        (hpos _ hX) hZ (hpos _ hY)
        (he.isGeneralPair hp hps hL hXe hZe hXi hZi) (he.isGeneralPair hp hps hL hZe hYe hZi hYi)
        (he.isGeneralPair hp hps hL hXe hYe hXi hYi)
        (meets_zpow_smul _ hXL) hZL (meets_zpow_smul _ hYL)
        (dir_zpow_smul r hg) hk (dir_zpow_smul _ hh) ?_ ?_ ?_ ?_
      · simpa using sameEnds_conj hp (hgh.trans hhk) r 0
      · simpa using sameEnds_conj hp hhk.symm 0 (b + 1)
      · rw [hbeh', hpXk]
      · refine (not_behind_or_not_behind o hp hps (hpos (b + 1) hY) hZ
          (he.isGeneralPair hp hps hL hYe hZe hYi hZi)
          (meets_zpow_smul _ hYL) hZL (dir_zpow_smul _ hh) hk
          (by simpa using sameEnds_conj hp hhk (b + 1) 0)).resolve_left ?_
        rw [hbeh', hpYk]
        omega
    have h₂ : ¬ SameEnds (γ ^ (b + 1) • Y).range
        (γ ^ (a + b + 2) * g * (γ ^ (a + b + 2))⁻¹) γ⁻¹ := by
      refine (not_behind_or_not_behind o hp hps (hpos (a + b + 2) hX) (hpos (b + 1) hY)
        (he.isGeneralPair hp hps hL hXe hYe hXi hYi)
        (meets_zpow_smul _ hXL) (meets_zpow_smul _ hYL) (dir_zpow_smul _ hg)
        (dir_zpow_smul _ hh) (sameEnds_conj hp hgh _ _)).resolve_left ?_
      rw [hbeh', behind_conj_iff, hpXh]
      omega
    have h₃ := not_behind_trans o hp hps (L := L) (X := γ ^ r • X) (Y := γ ^ (b + 1) • Y)
      (Z := γ ^ (a + b + 2) • X) (hpos _ hX) (hpos _ hY) (hpos _ hX)
      (he.isGeneralPair hp hps hL hXe hYe hXi hYi) (he.isGeneralPair hp hps hL hYe hXe hYi hXi)
      (he.isGeneralPair hp hps hL hXe hXe hXi hXi)
      (meets_zpow_smul _ hXL) (meets_zpow_smul _ hYL) (meets_zpow_smul _ hXL)
      (dir_zpow_smul r hg) (dir_zpow_smul _ hh) (dir_zpow_smul _ hg) (sameEnds_conj hp hgh _ _)
      (sameEnds_conj hp hgh.symm _ _) h₁ h₂
    rw [hbeh', behind_conj_iff, hgp, ← hγ] at h₃
    omega

/-- **Twists are additive up to two.** -/
theorem IsDistinctFamily.natAbs_lineTwist_add (he : IsDistinctFamily e) (hL : L.curve = e iL)
    (hXe : X.curve = e iX) (hYe : Y.curve = e iY) (hZe : Z.curve = e iZ)
    (hXc : Crosses L.range X.elt) (hYc : Crosses L.range Y.elt) (hZc : Crosses L.range Z.elt)
    (hh : h = Y.elt ∨ h = Y.elt⁻¹) (hk : k = Z.elt ∨ k = Z.elt⁻¹) (hhk : SameEnds L.range h k) :
    (lineTwist L.elt X.range k - (lineTwist L.elt X.range h + lineTwist L.elt Y.range k)).natAbs
      ≤ 2 := by
  obtain ⟨hXi, hX, hXL⟩ := he.across hp hps hL hXe (.inl rfl) hXc
  obtain ⟨hYi, hY, hYL⟩ := he.across hp hps hL hYe (.inl rfl) hYc
  obtain ⟨hZi, hZ, hZL⟩ := he.across hp hps hL hZe (.inl rfl) hZc
  obtain ⟨g, hg, hgh⟩ := hX.exists_sameEnds hp hps hXL hhk.refl_left
  have hinv : ∀ {W : Line p} {x : Canon.deckTransformations p}, (x = W.elt ∨ x = W.elt⁻¹) →
      (x⁻¹ = W.elt ∨ x⁻¹ = W.elt⁻¹) := fun hx =>
    hx.symm.imp (fun e => by rw [e, inv_inv]) fun e => by rw [e]
  have h₁ := he.endPos_add hp hps hL hXe hYe hZe hXi hYi hZi hXL hYL hZL hg hh hk hgh hhk
  have h₂ := he.endPos_add hp hps hL hXe hYe hZe hXi hYi hZi hXL hYL hZL (hinv hg) (hinv hh)
    (hinv hk) (hX.sameEnds_inv hp hps hXL hY hYL hg hh hgh)
    (hY.sameEnds_inv hp hps hYL hZ hZL hh hk hhk)
  simp only [lineTwist]
  omega

end NormalSurfaces.Conjugacy

end
