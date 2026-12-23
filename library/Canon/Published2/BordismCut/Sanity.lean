/-
Tests for the decomposition of a cobordism at a regular value.
-/
import Canon.Published2.BordismCut
import Canon.Bordism.Category
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.Bordism.GluingClosed
import Canon.Lemmas.Bordism.MorseAdapted
import Canon.Lemmas.Bordism.MorseTwoLevels
import Canon.Lemmas.Links2.BordismCut

/-!
# Tests for `Canon.Published2.BordismCut`

Every regular value of an adapted Morse function between `0` and `1` gives a decomposition, in
every dimension.  The cobordism is the composite of the two pieces, which meet in the level set,
and the two ends lie strictly on the two sides of the level.  The cylinder is cut at any height
into two pieces.  A critical value gives no decomposition, and neither does a function which
decreases from the incoming to the outgoing end.

Halves at a level exist exactly when one critical point lies below the level and one above it, and
none on it; so the function has exactly two critical points.  The sphere is cut at its equator into
a half with a minimum and a half with a maximum, and the surface of genus one between two circles
into two halves with a saddle each; the height function of a cylinder has no halves.
-/

namespace Published2.BordismCut.Tests

open scoped Manifold ContDiff Topology
open Set Function Manifold BordismB

variable {m : ℕ} {M P : ClosedOrientedManifold m} {W : BordismB M P}

section LevelDecomposition

variable {f : C^∞⟮𝓡∂ (m + 1), W.carrier; 𝓘(ℝ, ℝ), ℝ⟯} {t : ℝ}

/-- Every value of an adapted Morse function strictly between `0` and `1` which is not a critical
value gives a decomposition. -/
theorem nonempty_of_forall_not_isCriticalPoint (F : AdaptedMorseFunction W) (h0 : 0 < t)
    (h1 : t < 1) (hreg : ∀ x, F.toFun x = t → ¬ IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x) :
    Nonempty (LevelDecomposition (⟨F.toFun, F.contMDiff_toFun⟩ :
      C^∞⟮𝓡∂ (m + 1), W.carrier; 𝓘(ℝ, ℝ), ℝ⟯) t) := by
  obtain ⟨d, h₁, h₂⟩ := exists_decomposition F h0 h1 hreg
  exact ⟨⟨d, isRegularValue F.contMDiff_toFun hreg, h₁, h₂⟩⟩

/-- The cobordism is the composite of its two pieces. -/
theorem mk_first_comp_mk_second (d : LevelDecomposition f t) :
    (Hom.mk d.first).comp (Hom.mk d.second) = Hom.mk W :=
  Hom.mk_comp_mk_eq_of_isGluing d.isGluing

/-- The cut is the level set. -/
theorem range_cut (d : LevelDecomposition f t) :
    (range fun y : d.cut.carrier => d.inclFirst (d.first.outCollar (halfLineMk 0, y))) =
      {x | f x = t} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have h := (d.isGluing.eq_iff _ _).2 ⟨y, rfl, rfl⟩
    refine le_antisymm (d.range_inclFirst.subset (mem_range_self _)) ?_
    show t ≤ f (d.inclFirst _)
    rw [h]
    exact d.range_inclSecond.subset (mem_range_self _)
  · intro hx
    obtain ⟨w, rfl⟩ := d.range_inclFirst.superset (show f x ≤ t from le_of_eq hx)
    obtain ⟨w', hw'⟩ := d.range_inclSecond.superset (show t ≤ f (d.inclFirst w) from ge_of_eq hx)
    obtain ⟨y, rfl, -⟩ := (d.isGluing.eq_iff _ _).1 hw'.symm
    exact ⟨y, rfl⟩

/-- The incoming end lies below the level. -/
theorem apply_inCollar_lt (d : LevelDecomposition f t) (x : M.carrier) :
    f (W.inCollar (halfLineMk 0, x)) < t := by
  obtain ⟨ε, hε, h⟩ := d.isGluing.exists_inCollar
  have hz : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hx : d.inclFirst (d.first.inCollar (halfLineMk 0, x)) = W.inCollar (halfLineMk 0, x) :=
    h _ (by rw [hz]; exact hε)
  refine lt_of_le_of_ne (by rw [← hx]; exact d.range_inclFirst.subset (mem_range_self _))
    fun he => ?_
  obtain ⟨y, hy⟩ := (range_cut d).superset he
  have hb := d.isGluing.isInteriorPoint_seam y
  rw [show d.inclFirst (d.first.outCollar (halfLineMk 0, y)) = _ from hy] at hb
  refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hb ?_
  show _ ∈ (𝓡∂ (m + 1)).boundary W.carrier
  rw [W.boundary_eq]
  exact Or.inl ⟨_, hz, rfl⟩

/-- The outgoing end lies above the level. -/
theorem lt_apply_outCollar (d : LevelDecomposition f t) (y : P.carrier) :
    t < f (W.outCollar (halfLineMk 0, y)) := by
  obtain ⟨ε, hε, h⟩ := d.isGluing.exists_outCollar
  have hz : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hy : d.inclSecond (d.second.outCollar (halfLineMk 0, y)) = W.outCollar (halfLineMk 0, y) :=
    h _ (by rw [hz]; exact hε)
  refine lt_of_le_of_ne (by rw [← hy]; exact d.range_inclSecond.subset (mem_range_self _))
    fun he => ?_
  obtain ⟨z, hz'⟩ := (range_cut d).superset he.symm
  have hb := d.isGluing.isInteriorPoint_seam z
  rw [show d.inclFirst (d.first.outCollar (halfLineMk 0, z)) = _ from hz'] at hb
  refine ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hb ?_
  show _ ∈ (𝓡∂ (m + 1)).boundary W.carrier
  rw [W.boundary_eq]
  exact Or.inr ⟨_, hz, rfl⟩

/-- A value taken at a critical point gives no decomposition. -/
theorem isEmpty_of_isCriticalPoint {x : W.carrier} (hx : IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    IsEmpty (LevelDecomposition f (f x)) :=
  ⟨fun d => not_isCriticalPoint d.isRegularValue rfl hx⟩

/-- A function which is larger on the incoming than on the outgoing end gives no decomposition. -/
theorem isEmpty_of_apply_outCollar_le {x : M.carrier} {y : P.carrier}
    (h : f (W.outCollar (halfLineMk 0, y)) ≤ f (W.inCollar (halfLineMk 0, x))) :
    IsEmpty (LevelDecomposition f t) :=
  ⟨fun d => absurd ((apply_inCollar_lt d x).trans (lt_apply_outCollar d y)) h.not_gt⟩

end LevelDecomposition

section Cylinder

/-- The height function of the cylinder over `M`, as an adapted Morse function. -/
private noncomputable def heightMorse (M : ClosedOrientedManifold m) :
    AdaptedMorseFunction (cylinder M) where
  toFun := cylinderHeight M
  contMDiff_toFun := contMDiff_cylinderHeight M
  preimage_zero := cylinderHeight_preimage_zero M
  preimage_one := cylinderHeight_preimage_one M
  mem_Icc := cylinderHeight_mem_Icc M
  nondegenerate := fun x hx => absurd hx (not_isCriticalPoint_cylinderHeight M x)
  isInteriorPoint := fun x hx => absurd hx (not_isCriticalPoint_cylinderHeight M x)
  injOn := fun x hx => absurd hx (not_isCriticalPoint_cylinderHeight M x)

/-- **The cylinder is cut at any height** strictly between `0` and `1`. -/
theorem nonempty_cylinder (M : ClosedOrientedManifold m) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Nonempty (LevelDecomposition (⟨cylinderHeight M, contMDiff_cylinderHeight M⟩ :
      C^∞⟮𝓡∂ (m + 1), (cylinder M).carrier; 𝓘(ℝ, ℝ), ℝ⟯) t) :=
  nonempty_of_forall_not_isCriticalPoint (heightMorse M) h0 h1 fun x _ =>
    not_isCriticalPoint_cylinderHeight M x

/-- The cylinder over a nonempty manifold is not cut by its height function at the heights `0` and
`1` of its ends. -/
theorem isEmpty_cylinder_end (M : ClosedOrientedManifold m) [Nonempty M.carrier] {t : ℝ}
    (ht : t = 0 ∨ t = 1) :
    IsEmpty (LevelDecomposition (⟨cylinderHeight M, contMDiff_cylinderHeight M⟩ :
      C^∞⟮𝓡∂ (m + 1), (cylinder M).carrier; 𝓘(ℝ, ℝ), ℝ⟯) t) := by
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  have hz : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have h0 : cylinderHeight M ((cylinder M).inCollar (halfLineMk 0, x)) = 0 :=
    (cylinderHeight_preimage_zero M).superset ⟨_, hz, rfl⟩
  have h1 : cylinderHeight M ((cylinder M).outCollar (halfLineMk 0, x)) = 1 :=
    (cylinderHeight_preimage_one M).superset ⟨_, hz, rfl⟩
  refine ⟨fun d => ?_⟩
  rcases ht with rfl | rfl
  · exact (apply_inCollar_lt d x).ne h0
  · exact (lt_apply_outCollar d x).ne h1.symm

/-- The cylinder over a nonempty manifold is not cut by the function which descends from `1` on the
incoming end to `0` on the outgoing end. -/
theorem isEmpty_cylinder_descending (M : ClosedOrientedManifold m) [Nonempty M.carrier] (t : ℝ) :
    IsEmpty (LevelDecomposition (⟨fun x => 1 - cylinderHeight M x,
      contMDiff_const.sub (contMDiff_cylinderHeight M)⟩ :
        C^∞⟮𝓡∂ (m + 1), (cylinder M).carrier; 𝓘(ℝ, ℝ), ℝ⟯) t) := by
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  have hz : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  refine isEmpty_of_apply_outCollar_le (x := x) (y := x) ?_
  have h0 : cylinderHeight M ((cylinder M).inCollar (halfLineMk 0, x)) = 0 :=
    (cylinderHeight_preimage_zero M).superset ⟨_, hz, rfl⟩
  have h1 : cylinderHeight M ((cylinder M).outCollar (halfLineMk 0, x)) = 1 :=
    (cylinderHeight_preimage_one M).superset ⟨_, hz, rfl⟩
  show 1 - cylinderHeight M _ ≤ 1 - cylinderHeight M _
  rw [h0, h1]
  norm_num

end Cylinder

section Halves

variable {F : AdaptedMorseFunction W} {t : ℝ}

/-- An adapted Morse function lies strictly between `0` and `1` off the boundary. -/
private theorem apply_mem_Ioo {A B : ClosedOrientedManifold m} {V : BordismB A B}
    (g : AdaptedMorseFunction V) {x : V.carrier} (hx : x ∉ (𝓡∂ (m + 1)).boundary V.carrier) :
    g.toFun x ∈ Ioo (0 : ℝ) 1 := by
  rw [V.boundary_eq, ← g.preimage_zero, ← g.preimage_one, mem_union, not_or] at hx
  exact ⟨lt_of_le_of_ne (g.mem_Icc x).1 fun h => hx.1 h.symm,
    lt_of_le_of_ne (g.mem_Icc x).2 fun h => hx.2 h⟩

/-- The critical points of an adapted Morse function lie off the boundary. -/
private theorem notMem_boundary {A B : ClosedOrientedManifold m} {V : BordismB A B}
    (g : AdaptedMorseFunction V) {x : V.carrier} (hx : IsCriticalPoint (𝓡∂ (m + 1)) g.toFun x) :
    x ∉ (𝓡∂ (m + 1)).boundary V.carrier :=
  ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (g.isInteriorPoint x hx)

/-- A level with halves lies strictly between `0` and `1`. -/
theorem mem_Ioo (h : Halves F t) : t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨p, hp, -⟩ := h.existsUnique_lower
  obtain ⟨q, hq, -⟩ := h.existsUnique_upper
  have hp' := notMem_boundary h.lower hp
  have hq' := notMem_boundary h.upper hq
  have h1 := apply_mem_Ioo F fun hb => hp' ((h.isGluing.left_mem_boundary_iff p).1 hb).1
  have h2 := apply_mem_Ioo F fun hb => hq' ((h.isGluing.right_mem_boundary_iff q).1 hb).1
  rw [h.apply_inclFirst] at h1
  rw [h.apply_inclSecond] at h2
  constructor
  · exact (pos_iff_pos_of_mul_pos h1.1).2 (apply_mem_Ioo h.lower hp').1
  · nlinarith [h2.2, (apply_mem_Ioo h.upper hq').2]

/-- The Morse function of the lower half is the given function divided by `t`. -/
theorem lower_apply (h : Halves F t) (w : h.first.carrier) :
    h.lower.toFun w = F.toFun (h.inclFirst w) / t := by
  rw [h.apply_inclFirst, mul_div_cancel_left₀ _ (mem_Ioo h).1.ne']

/-- The Morse function of the upper half is the given function minus `t`, divided by `1 - t`. -/
theorem upper_apply (h : Halves F t) (w : h.second.carrier) :
    h.upper.toFun w = (F.toFun (h.inclSecond w) - t) / (1 - t) := by
  rw [h.apply_inclSecond, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sub_pos.2 (mem_Ioo h).2).ne']

/-- The critical points of the lower half are those of the cobordism. -/
theorem isCriticalPoint_lower_iff (h : Halves F t) (w : h.first.carrier) :
    IsCriticalPoint (𝓡∂ (m + 1)) h.lower.toFun w ↔
      IsCriticalPoint (𝓡∂ (m + 1)) F.toFun (h.inclFirst w) := by
  obtain ⟨g, hg, hc⟩ := exists_lower h.range_inclFirst h.range_inclSecond
    (fun x => not_isCriticalPoint h.isRegularValue) (mem_Ioo h).1
  rw [show h.lower.toFun = g.toFun from funext fun x =>
    mul_left_cancel₀ (mem_Ioo h).1.ne' ((h.apply_inclFirst x).symm.trans (hg x))]
  exact hc w

/-- The critical points of the upper half are those of the cobordism. -/
theorem isCriticalPoint_upper_iff (h : Halves F t) (w : h.second.carrier) :
    IsCriticalPoint (𝓡∂ (m + 1)) h.upper.toFun w ↔
      IsCriticalPoint (𝓡∂ (m + 1)) F.toFun (h.inclSecond w) := by
  obtain ⟨g, hg, hc⟩ := exists_upper h.range_inclFirst h.range_inclSecond
    (fun x => not_isCriticalPoint h.isRegularValue) (mem_Ioo h).2
  rw [show h.upper.toFun = g.toFun from funext fun x =>
    mul_left_cancel₀ (sub_pos.2 (mem_Ioo h).2).ne'
      (add_left_cancel ((h.apply_inclSecond x).symm.trans (hg x)))]
  exact hc w

/-- **When there are halves.**  An adapted Morse function has halves at the level `t` exactly when
no critical point lies on the level, exactly one lies below it and exactly one above it. -/
theorem nonempty_halves_iff : Nonempty (Halves F t) ↔
    (∀ x, IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x → F.toFun x ≠ t) ∧
      (∃! x, IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x ∧ F.toFun x < t) ∧
      ∃! x, IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x ∧ t < F.toFun x := by
  constructor
  swap
  · rintro ⟨hne, ⟨p, ⟨hp, hpt⟩, hpu⟩, q, ⟨hq, hqt⟩, hqu⟩
    have hreg : ∀ x, F.toFun x = t → ¬ IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x := fun x hx hc =>
      hne x hc hx
    have h0 : 0 < t := (F.mem_Icc p).1.trans_lt hpt
    have h1 : t < 1 := hqt.trans_le (F.mem_Icc q).2
    obtain ⟨d, h₁, h₂⟩ := exists_decomposition F h0 h1 hreg
    obtain ⟨g, hg, hgc⟩ := exists_lower h₁ h₂ hreg h0
    obtain ⟨g', hg', hgc'⟩ := exists_upper h₁ h₂ hreg h1
    obtain ⟨w, rfl⟩ := h₁.superset hpt.le
    obtain ⟨w', rfl⟩ := h₂.superset hqt.le
    refine ⟨⟨⟨d, isRegularValue F.contMDiff_toFun hreg, h₁, h₂⟩, g, g', hg, hg',
      ⟨w, (hgc w).2 hp, fun y hy => ?_⟩, ⟨w', (hgc' w').2 hq, fun y hy => ?_⟩⟩⟩
    · have hy' := (hgc y).1 hy
      exact d.isGluing.injective_left (hpu _ ⟨hy', lt_of_le_of_ne (h₁.subset (mem_range_self y))
        (hne _ hy')⟩)
    · have hy' := (hgc' y).1 hy
      exact d.isGluing.injective_right (hqu _ ⟨hy', lt_of_le_of_ne (h₂.subset (mem_range_self y))
        (hne _ hy').symm⟩)
  rintro ⟨h⟩
  have hreg : ∀ x, IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x → F.toFun x ≠ t := fun x hx hxt =>
    not_isCriticalPoint h.isRegularValue hxt hx
  obtain ⟨p, hp, hpu⟩ := h.existsUnique_lower
  obtain ⟨q, hq, hqu⟩ := h.existsUnique_upper
  have hp' := (isCriticalPoint_lower_iff h p).1 hp
  have hq' := (isCriticalPoint_upper_iff h q).1 hq
  refine ⟨hreg, ⟨h.inclFirst p, ⟨hp', lt_of_le_of_ne (h.range_inclFirst.subset
    (mem_range_self p)) (hreg _ hp')⟩,
    fun x ⟨hx, hxt⟩ => ?_⟩, ⟨h.inclSecond q, ⟨hq', lt_of_le_of_ne
    (h.range_inclSecond.subset (mem_range_self q)) (hreg _ hq').symm⟩, fun x ⟨hx, hxt⟩ => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := h.range_inclFirst.superset hxt.le
    rw [hpu w ((isCriticalPoint_lower_iff h w).2 hx)]
  · obtain ⟨w, rfl⟩ := h.range_inclSecond.superset hxt.le
    rw [hqu w ((isCriticalPoint_upper_iff h w).2 hx)]

/-- A cobordism with halves has exactly two critical points. -/
theorem ncard_critical (h : Halves F t) :
    {x | IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x}.ncard = 2 := by
  obtain ⟨hreg, ⟨p, hp, hpu⟩, ⟨q, hq, hqu⟩⟩ := nonempty_halves_iff.1 ⟨h⟩
  have hset : {x | IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x} = {p, q} := by
    ext x
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (hreg x hx) with hlt | hgt
      · exact Or.inl (hpu x ⟨hx, hlt⟩)
      · exact Or.inr (hqu x ⟨hx, hgt⟩)
    · rintro (rfl | rfl)
      · exact hp.1
      · exact hq.1
  rw [hset, ncard_pair fun hpq => (hp.2.trans hq.2).ne (congrArg F.toFun hpq)]

end Halves

section Examples

/-- A Morse function on a surface with two critical points on the levels `1 / 4` and `3 / 4` has
halves at the level `1 / 2`. -/
private theorem exists_halves {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {F : W.carrier → ℝ} {p q : W.carrier} (hF : IsMorseOn W F 0 1) (hc : criticalSet W F = {p, q})
    (hp : F p = 1 / 4) (hq : F q = 3 / 4) :
    ∃ f : AdaptedMorseFunction W, f.toFun = F ∧ Nonempty (Halves f (1 / 2)) := by
  have hmem : ∀ x, IsCriticalPoint (𝓡∂ 2) F x ↔ x = p ∨ x = q := fun x => Set.ext_iff.1 hc x
  obtain ⟨f, rfl⟩ := hF.exists_adaptedMorseFunction (by
    rw [hc]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · rfl
    · norm_num [hp, hq] at hxy
    · norm_num [hp, hq] at hxy
    · rfl)
  refine ⟨f, rfl, nonempty_halves_iff.2 ⟨fun x hx => ?_, ⟨p, ⟨(hmem p).2 (Or.inl rfl), ?_⟩, ?_⟩,
    ⟨q, ⟨(hmem q).2 (Or.inr rfl), ?_⟩, ?_⟩⟩⟩
  · rcases (hmem x).1 hx with rfl | rfl
    · norm_num [hp]
    · norm_num [hq]
  · norm_num [hp]
  · rintro x ⟨hx, hlt⟩
    rcases (hmem x).1 hx with rfl | rfl
    · rfl
    · norm_num [hq] at hlt
  · norm_num [hq]
  · rintro x ⟨hx, hlt⟩
    rcases (hmem x).1 hx with rfl | rfl
    · norm_num [hp] at hlt
    · rfl

/-- **The sphere cut at its equator.**  The sphere, a disc glued with a cap, has a Morse function
with one minimum and one maximum, and halves at the level `1 / 2` between them. -/
theorem exists_halves_sphere : ∃ f : AdaptedMorseFunction (glue disc cap),
    (∃ p, IsLocalMin f.toFun p ∧ f.toFun p = 1 / 4) ∧
      (∃ q, IsLocalMax f.toFun q ∧ f.toFun q = 3 / 4) ∧ Nonempty (Halves f (1 / 2)) := by
  obtain ⟨F, p, q, hF, hc, hp, hq, hmin, hmax⟩ := exists_isMorseOn_glue_disc_cap
  obtain ⟨f, rfl, hf⟩ := exists_halves hF hc hp hq
  exact ⟨f, ⟨p, hmin, hp⟩, ⟨q, hmax, hq⟩, hf⟩

/-- **A handle cut in the middle.**  The surface of genus one with one incoming and one outgoing
circle has a Morse function with two saddles and halves at a level between them. -/
theorem exists_halves_handle :
    ∃ f : AdaptedMorseFunction (glue copants pants), Nonempty (Halves f (1 / 2)) := by
  obtain ⟨F, p, q, hF, hc, hp, hq, -⟩ := exists_isMorseOn_glue_copants_pants
  obtain ⟨f, -, hf⟩ := exists_halves hF hc hp hq
  exact ⟨f, hf⟩

/-- A Morse function without critical points, such as the height of a cylinder, has no halves. -/
theorem isEmpty_halves_of_forall_not_isCriticalPoint {F : AdaptedMorseFunction W}
    (hF : ∀ x, ¬ IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x) (t : ℝ) : IsEmpty (Halves F t) :=
  ⟨fun h => (nonempty_halves_iff.1 ⟨h⟩).2.1.elim fun x hx _ => hF x hx.1⟩

end Examples

end Published2.BordismCut.Tests
