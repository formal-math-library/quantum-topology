import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Geometry
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedCrossing

/-!
# The link of a mosaic

The rounded walks of the components of a mosaic, scaled to the torus, with bumps at the crossings,
form a vertically framed link whose points are exactly those over the mosaic. When the lattice has
an odd size the puncture is a corner of cells, so the link lies in the punctured torus. Changing
the ramp that rounds the corners is an isotopy.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.Torus

namespace Mosaic

variable {N : ℕ} [NeZero N] (D : Mosaic N) {r : ℝ → ℝ}

/-- The scale is positive. -/
lemma scale_pos : 0 < scale N := div_pos two_pi_pos (Nat.cast_pos.2 (NeZero.pos N))

/-- `N` lattice steps are one full turn. -/
lemma scale_mul_natCast : scale N * N = 2 * π := div_mul_cancel₀ _ (NeZero.ne _)

/-- Scaled points agree on the torus when they differ by multiples of `N`. -/
lemma angleMap_scale_eq_iff {x y : ℝ × ℝ} :
    angleMap 1 (scale N • x) = angleMap 1 (scale N • y) ↔
      ∃ w : ℤ × ℤ, x = y + latticePoint ((N : ℤ) • w) := by
  have key : ∀ a b : ℝ, ∀ m : ℤ, scale N * a = scale N * b + m * (2 * π) ↔ a = b + (N : ℤ) * m := by
    intro a b m
    rw [← scale_mul_natCast (N := N), show scale N * b + m * (scale N * N) =
      scale N * (b + (N : ℝ) * m) by ring, mul_right_inj' scale_pos.ne']
    norm_cast
  rw [angleMap_one_eq_iff]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, key, latticePoint,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.exists]
  push_cast
  exact ⟨fun ⟨⟨m, hm⟩, n, hn⟩ => ⟨m, n, hm, hn⟩, fun ⟨m, n, hm, hn⟩ => ⟨⟨m, hm⟩, n, hn⟩⟩

/-- The vertices of the walk along a component, in the plane. -/
def vertices (i : Fin D.numComponents) (k : ℤ) : ℝ × ℝ := latticePoint (D.walk i k).1.1

/-- The height coefficients along a component. -/
def bumps (i : Fin D.numComponents) (k : ℤ) : ℝ :=
  (D.tile (cell N (D.walk i k).1.1)).bump (D.walk i k).1.2

/-- The angles of a component. -/
def angles (r : ℝ → ℝ) (i : Fin D.numComponents) (t : ℝ) : ℝ × ℝ :=
  scale N • cornerPath r (D.vertices i) (D.length i * t)

/-- The heights of a component. -/
def heights (i : Fin D.numComponents) (t : ℝ) : ℝ := bumpPath (D.bumps i) (D.length i * t)

/-- The next vertex is across the exit. -/
lemma vertices_succ (i : Fin D.numComponents) (k : ℤ) :
    D.vertices i (k + 1) = D.vertices i k + (D.walk i k).exit.dir := by
  rw [vertices, walk_succ]
  exact latticePoint_add _ _

/-- The previous vertex is across the entry. -/
lemma vertices_pred (i : Fin D.numComponents) (k : ℤ) :
    D.vertices i (k - 1) = D.vertices i k + (D.walk i k).1.2.dir := by
  have h := D.vertices_succ i (k - 1)
  have h2 : (D.walk i k).1.2 = (D.walk i (k - 1)).exit.opp := by
    have h' := D.walk_succ i (k - 1)
    rw [sub_add_cancel] at h'
    rw [h']; rfl
  rw [sub_add_cancel] at h
  rw [h, h2, Side.dir, Side.dir, Side.vec_opp, add_assoc]
  simp

/-- Near a vertex of a walk a component is the strand of its tile. -/
lemma cornerPath_vertices (hr : IsRamp r) (i : Fin D.numComponents) {k : ℤ} {t : ℝ}
    (h : |t - k| ≤ 3 / 4) :
    cornerPath r (D.vertices i) t = entryPoint r (D.walk i k) (t - k) ∧
      bumpPath (D.bumps i) t = entryHeight (D.walk i k) (t - k) := by
  refine ⟨?_, bumpPath_eq _ h⟩
  rw [cornerPath_eq hr h, cornerPiece, D.vertices_succ, D.vertices_pred, entryPoint, tilePoint,
    vertices]
  module

/-- The height coefficients repeat along a component. -/
lemma bumps_add_length (i : Fin D.numComponents) (k : ℤ) :
    D.bumps i (k + D.length i) = D.bumps i k := by
  obtain ⟨w, hw⟩ := D.exists_winding i
  have h := congrArg (fun x : D.Port => (D.tile x.1.1).bump x.1.2)
    (project_shift w (D.walk i k))
  rw [bumps, hw]
  exact h

/-- A component goes once round the torus along its winding. -/
lemma angles_add_one (i : Fin D.numComponents) :
    ∃ w : ℤ × ℤ, ∀ (r : ℝ → ℝ) (t : ℝ),
      D.angles r i (t + 1) = D.angles r i t + ((w.1 : ℝ) * (2 * π), (w.2 : ℝ) * (2 * π)) := by
  obtain ⟨w, hw⟩ := D.exists_winding i
  refine ⟨w, fun r t => ?_⟩
  have h := cornerPath_add_period (r := r) (P := D.vertices i) (L := D.length i)
    (v := latticePoint ((N : ℤ) • w)) (fun k => ?_) (D.length i * t)
  · rw [angles, angles, mul_add, mul_one]
    push_cast at h
    rw [h, smul_add]
    congr 1
    simp [latticePoint, ← scale_mul_natCast (N := N)]
    constructor <;> ring
  · rw [vertices, hw, vertices, ← latticePoint_add]
    rfl

omit [NeZero N] in
/-- Translation moves the points of a strand. -/
lemma entryPoint_shift (w : ℤ × ℤ) (p : D.Lift) (s : ℝ) :
    entryPoint r (shift w p) s = entryPoint r p s + latticePoint ((N : ℤ) • w) := by
  have hex : (shift w p).exit = p.exit :=
    (exit_project _).symm.trans ((congrArg Entry.exit (project_shift w _)).trans (exit_project _))
  rw [entryPoint, entryPoint, hex, add_right_comm, ← latticePoint_add]
  rfl

omit [NeZero N] in
/-- Translation keeps the heights of a strand. -/
lemma entryHeight_shift (w : ℤ × ℤ) (p : D.Lift) (s : ℝ) :
    entryHeight (shift w p) s = entryHeight p s :=
  congrArg (fun x : D.Port => tileHeight ((D.tile x.1.1).bump x.1.2) s) (project_shift w p)

/-- Points of walks that coincide on the torus are at times that differ by a period. -/
lemma eq_of_entryPoint_eq (hr : IsStrandRamp r) {i j : Fin D.numComponents} {k l : ℤ}
    {w : ℤ × ℤ} {s s' : ℝ} (hs : s ∈ Ico (-(1 / 2) : ℝ) (1 / 2))
    (hs' : s' ∈ Ico (-(1 / 2) : ℝ) (1 / 2))
    (hp : entryPoint r (D.walk i k) s = entryPoint r (shift w (D.walk j l)) s')
    (hz : entryHeight (D.walk i k) s = entryHeight (D.walk j l) s') :
    i = j ∧ ∃ m : ℤ, (l : ℝ) + s' = k + s + m * D.length i := by
  rcases entry_eq_of_point_eq hr hs hs' hp (hz.trans (entryHeight_shift D w _ _).symm) with
    ⟨he, hts⟩ | he | he
  · have h' := congrArg project he
    rw [project_shift, project_walk, project_walk, eq_comm] at h'
    obtain ⟨rfl, m, hm⟩ := D.walk_eq_iff.1 h'
    exact ⟨rfl, m, by rw [hts, hm]; push_cast; ring⟩
  · have h' := congrArg project he
    rw [project_shift, project_rev, project_walk, project_walk] at h'
    exact absurd h' (D.walk_ne_rev j i l k)
  · have h' := congrArg project he
    rw [project_shift, project_step, project_rev, project_walk, project_walk, step,
      Entry.rev_zpow, ← Equiv.Perm.mul_apply, ← zpow_one_add,
      show (1 : ℤ) + -k = -(k - 1) by ring, ← Entry.rev_zpow] at h'
    exact absurd h' (D.walk_ne_rev j i l (k - 1))

/-- The rounded walks form a link in angle coordinates. -/
lemma isAngleLink (hr : IsRamp r) : IsAngleLink (D.angles r) D.heights := by
  refine ⟨fun i => ((contDiff_cornerPath_curve hr _).comp
      (contDiff_const.mul contDiff_id)).const_smul (scale N),
    fun i => (contDiff_bumpPath _).comp (contDiff_const.mul contDiff_id), fun i t => ?_,
    fun i t => ?_, fun i t => ?_, fun i j s t hv hz => ?_, fun i t => ?_⟩
  · have h := bumpPath_mem (c := D.bumps i) (fun k => Tile.abs_bump_le _ _) (D.length i * t)
    exact ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩
  · obtain ⟨w, hw⟩ := D.angles_add_one i
    rw [hw, angleMap_one_add]
  · rw [heights, mul_add, mul_one, heights, show (D.length i : ℝ) = ((D.length i : ℤ) : ℝ) by simp,
      bumpPath_add_period (D.bumps_add_length i)]
  · obtain ⟨w, hw⟩ := angleMap_scale_eq_iff.1 hv
    set a := (D.length i : ℝ) * s
    set b := (D.length j : ℝ) * t
    set k := round a
    set l := round b
    have hrange : ∀ x : ℝ, x - round x ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := fun x => by
      rw [round_eq, mem_Ico]
      constructor <;> linarith [Int.floor_le (x + 1 / 2), Int.lt_floor_add_one (x + 1 / 2)]
    obtain ⟨p1, p2⟩ := D.cornerPath_vertices hr i (k := k) (t := a)
      ((abs_sub_round a).trans (by norm_num))
    obtain ⟨q1, q2⟩ := D.cornerPath_vertices hr j (k := l) (t := b)
      ((abs_sub_round b).trans (by norm_num))
    have hpt : entryPoint r (D.walk i k) (a - k) = entryPoint r (shift w (D.walk j l)) (b - l) := by
      rw [← p1, hw, q1, entryPoint_shift]
    have hht : entryHeight (D.walk i k) (a - k) = entryHeight (D.walk j l) (b - l) := by
      have e : D.heights i s = D.heights j t := hz
      rwa [heights, heights, p2, q2] at e
    obtain ⟨rfl, m, hm⟩ :=
      D.eq_of_entryPoint_eq hr.isStrandRamp (hrange a) (hrange b) hpt hht
    refine ⟨rfl, m, mul_left_cancel₀ (Nat.cast_ne_zero.2 (D.length_pos i).ne' :
      (D.length i : ℝ) ≠ 0) ?_⟩
    simp only [a, b] at hm
    linarith
  · have hd : DifferentiableAt ℝ (cornerPath r (D.vertices i)) (D.length i * t) :=
      (contDiff_cornerPath_curve hr _).differentiable (by simp) _
    have h := (hd.hasDerivAt.scomp t ((hasDerivAt_id t).const_mul (D.length i : ℝ))).const_smul
      (scale N)
    rw [show D.angles r i = scale N • cornerPath r (D.vertices i) ∘
      (fun y => (D.length i : ℝ) * y) from rfl, h.deriv]
    simp only [mul_one]
    refine smul_ne_zero scale_pos.ne' (smul_ne_zero
      (Nat.cast_ne_zero.2 (D.length_pos i).ne')
      (deriv_cornerPath_ne_zero hr (fun k x y hxy => ?_) _))
    rw [D.vertices_succ, D.vertices_pred, sub_add_cancel_left, add_sub_cancel_left]
    have hne := Tile.partner_ne (D.walk i k).partner_eq
    revert hne
    generalize (D.walk i k).1.2 = u
    generalize (D.walk i k).exit = v
    intro hne h0
    obtain ⟨_ | _, _ | _⟩ := u <;> obtain ⟨_ | _, _ | _⟩ := v <;>
      simp [Side.dir, Side.vec] at hne h0 <;> linarith [h0]

/-- The vertically framed link of a mosaic. -/
def link (r : ℝ → ℝ) (hr : IsRamp r) (c : ℝ) (hc : c ≠ 0) :
    FramedLink torusModel (Torus × openUnitInterval) :=
  angleLink c hc (D.isAngleLink hr)

/-- The points over a mosaic are those of its rounded walks, up to full turns. -/
lemma mem_cover_iff (hr : IsRamp r) {v : ℝ × ℝ} {z : ℝ} :
    (∃ x ∈ D.cover r, angleMap 1 v = angleMap 1 x.1 ∧ z = x.2) ↔
      ∃ i t, angleMap 1 v = angleMap 1 (D.angles r i t) ∧ z = D.heights i t := by
  constructor
  · rintro ⟨⟨X, Z⟩, ⟨u, a, b, s, hab, hs, hX, hZ⟩, hv, hz⟩
    simp only at hX hZ hv hz
    subst hz
    let p : D.Lift := ⟨(u, a), by rw [hab]; rfl⟩
    have hb : p.exit = b := Entry.exit_eq hab
    obtain ⟨i, k, hk⟩ := D.exists_walk (project p)
    obtain ⟨q, σ, hσ, hproj, hpt, hht⟩ : ∃ (q : D.Lift) (σ : ℝ), |σ| ≤ 1 / 2 ∧
        project (D.walk i k) = project q ∧ entryPoint r q σ = latticePoint u + tilePoint r a b s ∧
        entryHeight q σ = z := by
      rcases hk with hk | hk
      · exact ⟨p, s, hs, hk, by rw [entryPoint, hb], hZ.symm⟩
      · refine ⟨p.rev, -s, by rwa [abs_neg], hk, ?_, ?_⟩
        · rw [entryPoint, Entry.exit_rev]
          show latticePoint u + tilePoint r p.exit a (-s) = _
          rw [hb, tilePoint_rev hr.isStrandRamp]
        · rw [hZ, entryHeight, tileHeight_neg]
          show tileHeight ((D.tile (cell N u)).bump p.exit) s = _
          rw [hb, Tile.bump_partner hab]
    obtain ⟨w, hw⟩ := exists_shift_eq hproj
    have hL : (D.length i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (D.length_pos i).ne'
    refine ⟨i, (k + σ) / D.length i, ?_, ?_⟩
    · obtain ⟨h1, -⟩ := D.cornerPath_vertices hr i (k := k) (t := k + σ)
        (by rw [add_sub_cancel_left]; linarith)
      rw [hv, hX, angles, mul_div_cancel₀ _ hL, h1, add_sub_cancel_left, ← hw, ← hpt]
      refine (angleMap_scale_eq_iff.2 ⟨w, ?_⟩).symm
      have hex : (shift w q).exit = q.exit :=
        (exit_project _).symm.trans ((congrArg Entry.exit (project_shift w _)).trans
          (exit_project _))
      rw [entryPoint, entryPoint, hex, add_right_comm, ← latticePoint_add]
      rfl
    · obtain ⟨-, h2⟩ := D.cornerPath_vertices hr i (k := k) (t := k + σ)
        (by rw [add_sub_cancel_left]; linarith)
      rw [heights, mul_div_cancel₀ _ hL, h2, add_sub_cancel_left, ← hw, ← hht]
      exact (congrArg (fun x : D.Port => tileHeight ((D.tile x.1.1).bump x.1.2) σ)
        (project_shift w q)).symm
  · rintro ⟨i, t, hv, rfl⟩
    set a := (D.length i : ℝ) * t
    obtain ⟨h1, h2⟩ := D.cornerPath_vertices hr i (k := round a) (t := a)
      ((abs_sub_round a).trans (by norm_num))
    refine ⟨(D.angles r i t, D.heights i t), ⟨_, _, _, a - round a, (D.walk i (round a)).partner_eq,
      abs_sub_round a, ?_, h2⟩, hv, rfl⟩
    show scale N • cornerPath r (D.vertices i) a = _
    rw [h1, entryPoint]

/-- The framed points of the link of a mosaic. -/
lemma support_link (hr : IsRamp r) {c : ℝ} (hc : c ≠ 0) :
    (D.link r hr c hc).support = (fun x => framedPoint c x.1 x.2) '' D.cover r := by
  rw [link, support_angleLink]
  ext x
  simp only [mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨i, t, rfl⟩
    obtain ⟨y, hy, hv, hz⟩ := (D.mem_cover_iff hr).2 ⟨i, t, rfl, rfl⟩
    exact ⟨y, hy, by rw [hz]; exact (framedPoint_congr hv).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, hv, hz⟩ := (D.mem_cover_iff hr).1 ⟨y, hy, rfl, rfl⟩
    exact ⟨i, t, by rw [hz]; exact (framedPoint_congr hv).symm⟩

/-- On a lattice of odd size a number within less than one half of a whole one is not half a
turn. -/
lemma scale_add_ne_pi (hN : Odd N) (u m : ℤ) {x : ℝ} (hx : |x| < 1 / 2) :
    scale N * (u + x) ≠ π + m * (2 * π) := by
  intro hc
  obtain ⟨j, hj⟩ := hN
  have he : 2 * x = ((N * (2 * m + 1) - 2 * u : ℤ) : ℝ) := by
    have := scale_mul_natCast (N := N)
    refine mul_left_cancel₀ (scale_pos (N := N)).ne' ?_
    push_cast
    linear_combination 2 * hc - (2 * (m : ℝ) + 1) * this
  have hk : (N : ℤ) * (2 * m + 1) - 2 * u ≠ 0 := by
    rw [hj]; push_cast; ring_nf; omega
  have h1 : (1 : ℝ) ≤ |((N * (2 * m + 1) - 2 * u : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hk
  rw [← he, abs_mul, abs_two] at h1
  linarith

/-- On a lattice of odd size a strand avoids the puncture. -/
lemma angleMap_entryPoint_mem_punctured (hN : Odd N) (hr : IsStrandRamp r) (p : D.Lift) {σ : ℝ}
    (hσ : |σ| ≤ 1 / 2) : angleMap 1 (scale N • entryPoint r p σ) ∈ punctured := by
  refine angleMap_mem_punctured fun m n hm hn => ?_
  have hodd : ∀ (u : ℤ) (x : ℝ), scale N * (u + x) = π + m * (2 * π) ∨
      scale N * (u + x) = π + n * (2 * π) → |x| ≤ 1 / 2 → |x| = 1 / 2 := fun u x hux hx =>
    hx.antisymm (le_of_not_gt fun hlt => hux.elim (scale_add_ne_pi hN u m hlt)
      (scale_add_ne_pi hN u n hlt))
  simp only [entryPoint, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    latticePoint] at hm hn
  obtain ⟨b1, b2⟩ := abs_tilePoint_le hr p.partner_eq hσ
  have c1 := hodd _ _ (.inl hm) b1
  have c2 := hodd _ _ (.inr hn) b2
  rcases (abs_le.1 hσ).1.eq_or_lt with e | e
  · rw [show σ = -(1 / 2) from e.symm, tilePoint_start hr] at c1 c2
    revert c1 c2
    generalize p.1.2 = u
    obtain ⟨_ | _, _ | _⟩ := u <;> simp [Side.dir, Side.vec]
  · rcases (abs_le.1 hσ).2.eq_or_lt with e' | e'
    · rw [show σ = -(-(1 / 2)) by rw [neg_neg]; exact e', tilePoint_rev hr,
        tilePoint_start hr] at c1 c2
      revert c1 c2
      generalize p.exit = u
      obtain ⟨_ | _, _ | _⟩ := u <;> simp [Side.dir, Side.vec]
    · linarith [(abs_tilePoint_lt hr p.partner_eq ⟨e, e'⟩).1]

/-- On a lattice of odd size a mosaic avoids the puncture. -/
lemma angles_mem_punctured (hN : Odd N) (hr : IsRamp r) (i : Fin D.numComponents) (t : ℝ) :
    angleMap 1 (D.angles r i t) ∈ punctured := by
  rw [angles, (D.cornerPath_vertices hr i (k := round ((D.length i : ℝ) * t))
    ((abs_sub_round _).trans (by norm_num))).1]
  exact D.angleMap_entryPoint_mem_punctured hN hr.isStrandRamp _ (abs_sub_round _)

/-- The vertically framed link of a mosaic in the thickened punctured torus. -/
def puncturedLink (hN : Odd N) (r : ℝ → ℝ) (hr : IsRamp r) (c : ℝ) (hc : c ≠ 0) :
    FramedLink torusModel (punctured × openUnitInterval) :=
  Torus.puncturedLink c hc (D.isAngleLink hr) (D.angles_mem_punctured hN hr)

/-- The punctured link of a mosaic lies over its link. -/
lemma image_support_puncturedLink (hN : Odd N) (hr : IsRamp r) {c : ℝ} (hc : c ≠ 0) :
    tangentMap torusModel torusModel puncturedInclusion '' (D.puncturedLink hN r hr c hc).support =
      (D.link r hr c hc).support :=
  Torus.image_support_puncturedLink hc _ _

/-- Two ramps are joined through ramps. -/
def rampFamily (r r' : ℝ → ℝ) (u s : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * r s + Real.smoothTransition u * r' s

omit [NeZero N] in
/-- The family starts at the first ramp. -/
lemma rampFamily_zero {r' : ℝ → ℝ} : rampFamily r r' 0 = r := by
  funext s; simp [rampFamily]

omit [NeZero N] in
/-- The family ends at the second ramp. -/
lemma rampFamily_one {r' : ℝ → ℝ} : rampFamily r r' 1 = r' := by
  funext s; simp [rampFamily]

omit [NeZero N] in
/-- Framings of one sign are joined through non-zero ones. -/
lemma framing_ne_zero {c c' u : ℝ} (hsign : 0 < c * c') (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * c + u * c' ≠ 0 := fun h => by
  have h' : (1 - u) * (c * c) + u * (c * c') = 0 := by linear_combination c * h
  rcases hu.1.eq_or_lt with h0 | h0
  · subst h0
    obtain rfl : c = 0 := by linarith
    simp at hsign
  · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (mul_self_nonneg c), mul_pos h0 hsign]

/-- Every member of the family is a ramp. -/
lemma isRamp_rampFamily {r' : ℝ → ℝ} (hr : IsRamp r) (hr' : IsRamp r') (u : ℝ) :
    IsRamp (rampFamily r r' u) :=
  hr.combination hr' ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩

/-- The angles along a family of ramps are jointly smooth. -/
lemma contDiff_angles_family {r' : ℝ → ℝ} (hr : IsRamp r) (hr' : IsRamp r')
    (i : Fin D.numComponents) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => D.angles (rampFamily r r' p.1) i p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_cornerPath (Q := fun _ : ℝ => D.vertices i) (fun _ => contDiff_const)
    (((contDiff_const.sub hs).mul (hr.smooth.comp contDiff_snd)).add
      (hs.mul (hr'.smooth.comp contDiff_snd))) (isRamp_rampFamily hr hr')).comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).const_smul (scale N)

/-- Changing the ramp and the length of the framing is an isotopy in the punctured torus. -/
lemma isIsotopic_puncturedLink (hN : Odd N) {r' : ℝ → ℝ} (hr : IsRamp r) (hr' : IsRamp r')
    {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hsign : 0 < c * c') :
    (D.puncturedLink hN r hr c hc).IsIsotopic (D.puncturedLink hN r' hr' c' hc') := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      angleMap 1 (D.angles (rampFamily r r' u) i t) ∈ punctured := fun u _ =>
    D.angles_mem_punctured hN (isRamp_rampFamily hr hr' u)
  refine Torus.isIsotopic_of_family (n := D.numComponents) (fun u => (1 - u) * c + u * c')
    (fun i (p : ℝ × ℝ) => D.angles (rampFamily r r' p.1) i p.2)
    (fun i (p : ℝ × ℝ) => D.heights i p.2)
    (by fun_prop) (D.contDiff_angles_family hr hr')
    (fun i => (D.isAngleLink hr).smooth_height i |>.comp contDiff_snd)
    (fun u hu => framing_ne_zero hsign hu)
    (fun u _ => D.isAngleLink (isRamp_rampFamily hr hr' u)) hmem ?_ ?_
  · rw [D.image_support_puncturedLink hN hr hc, link, support_angleLink, support_angleLink]
    simp only [rampFamily_zero, sub_zero, one_mul, zero_mul, add_zero]
  · rw [D.image_support_puncturedLink hN hr' hc', link, support_angleLink, support_angleLink]
    simp only [rampFamily_one, sub_self, one_mul, zero_mul, zero_add]

end Mosaic

end Canon.Skein.Torus

end
