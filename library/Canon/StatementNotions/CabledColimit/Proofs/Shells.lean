/-
The generators of the colimit of the cables as diagrams in the cone over the tube.
-/
import Canon.Bridge.Proofs.Lasagna.Flips.TurnMotions
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.SubMotion
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Braids
import Canon.Lasagna.SphereProduct.Proofs.CapCup.FlippedDots
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornPictureGlue
import Canon.Lasagna.SphereProduct.Proofs.Shapes.FlippedBorn

/-!
# The generators of the colimit of the cables

The colimit of the homologies of the cables identifies classes under braids, exchanges of opposite
parallels and dotted annuli.  All these act by maps of diagrams that keep in the cone over the tube
and are radial near the spheres.  For a dot this is so since it is half a handle.

## Main results

* `Supplements.isTubularShell_of_isCapCup`: the cobordism `⌣ ∘ ⌢`.
* `Supplements.exists_isTubularShell_of_isBraid`: braids.
* `Supplements.exists_isTubularShell_bareMap`: annuli without dots.
* `Supplements.exists_isTubularShell_dot`: twice a dot on a strand.
-/

open Lasagna Lasagna.Shape StatementNotions
open FoamCat.KirbyColour (strandPairEquiv)
open scoped Manifold ContDiff Topology DirectSum
open Metric Set

noncomputable section

namespace Supplements

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- Near the spheres the arc between two parallels that are capped off or born stands still. -/
theorem exists_pairArc_eq_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 4)) {z : ℂ} :
    (∃ s ∈ Icc (0 : ℝ) 1, Real.sin (Real.pi * s) = x ∧ z = pairArc c i s) ↔
      ∃ b, z = (Strand.born c i b).point := by
  have hpi := Real.pi_pos
  -- where the sine is small
  have far : ∀ s ∈ Icc (0 : ℝ) 1, Real.sin (Real.pi * s) = x → s ≤ 1 / 3 ∨ 2 / 3 ≤ s := by
    intro s hs h
    by_contra! h'
    have h1 : Real.cos (Real.pi / 3) ≤ Real.cos |Real.pi / 2 - Real.pi * s| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2
        ⟨by nlinarith, by nlinarith⟩)
    rw [Real.cos_abs, Real.cos_pi_div_two_sub, Real.cos_pi_div_three, h] at h1
    linarith [hx.2]
  have low : ∀ s ≤ (1 / 3 : ℝ), pairArc c i s = (Strand.born c i true).point := fun s hs => by
    rw [pairArc, Real.smoothTransition.zero_of_nonpos (by linarith), Strand.point_born]
    rfl
  have high : ∀ s ≥ (2 / 3 : ℝ), pairArc c i s = (Strand.born c i false).point := fun s hs => by
    rw [pairArc, Real.smoothTransition.one_of_one_le (by linarith), Strand.point_born]
    rfl
  constructor
  · rintro ⟨s, hs, h, rfl⟩
    rcases far s hs h with h | h
    exacts [⟨_, low s h⟩, ⟨_, high s h⟩]
  · have hx1 : x ≤ 1 := by linarith [hx.2]
    set s := Real.arcsin x / Real.pi with hs
    have e : Real.pi * s = Real.arcsin x := by rw [hs]; field_simp
    have h0 : 0 ≤ s := div_nonneg (Real.arcsin_nonneg.2 hx.1) hpi.le
    have h2 : s ≤ 1 / 2 := by
      rw [hs, div_le_iff₀ hpi]
      linarith [Real.arcsin_le_pi_div_two x]
    have hsin : Real.sin (Real.pi * s) = x := by
      rw [e, Real.sin_arcsin (by linarith [hx.1]) hx1]
    have h3 : s ≤ 1 / 3 := (far s ⟨h0, by linarith⟩ hsin).resolve_right (by linarith)
    rintro ⟨b | b, rfl⟩
    · exact ⟨1 - s, ⟨by linarith, by linarith⟩, by rw [mul_sub, mul_one, Real.sin_pi_sub, hsin],
        (high _ (by linarith)).symm⟩
    · exact ⟨s, ⟨h0, by linarith⟩, hsin, (low _ h3).symm⟩

/-- **The cobordism `⌣ ∘ ⌢`** of two parallels is collared in the cone over the tube. -/
theorem isTubularShell_of_isCapCup
    {E : Diagram (fun _ : Unit => cable T (addPair c i)) (cable T (addPair c i))}
    (hE : IsCapCup T i E) : E.IsTubularShell T := by
  obtain ⟨hb, hc, -⟩ := hE
  have hcan : ∀ {r ρ : ℝ} {p q : S3}, 0 < r → 0 < ρ → r • (p : E4) = ρ • (q : E4) →
      r = ρ ∧ p = q := fun {r ρ p q} hr hρ e => by
    have e' := congrArg norm e
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hρ.le] at e'
    subst e'
    exact ⟨rfl, Subtype.ext (smul_right_injective E4 hr.ne' e)⟩
  have hann : ∀ {f : ℝ → ℝ} (_ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < f s) {r : ℝ} {p : S3} (_ : 0 < r),
      r • (p : E4) ∈ pairAnnulus T c i f ↔
        ∃ z, (∃ s ∈ Icc (0 : ℝ) 1, f s = r ∧ z = pairArc c i s) ∧ ∃ t, p = T i (t, z) := by
    intro f hf r p hr
    constructor
    · rintro ⟨t, s, hs, e⟩
      obtain ⟨h, rfl⟩ := hcan hr (hf s hs) e
      exact ⟨_, ⟨s, hs, h.symm, rfl⟩, t, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl, rfl⟩, t, rfl⟩
      exact ⟨t, s, hs, rfl⟩
  have hcable : ∀ p : S3, p ∈ (cable T (addPair c i)).carrier ↔
      (∃ a : Strand c, ∃ t, p = T a.1 (t, a.point)) ∨
        ∃ z, (∃ b, z = (Strand.born c i b).point) ∧ ∃ t, p = T i (t, z) := fun p => by
    rw [(Shape.isPlaced_cable T _).carrier_eq]
    constructor
    · rintro ⟨a, t, rfl⟩
      rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact .inl ⟨a, t, by rw [Strand.point_old]; rfl⟩
      · exact .inr ⟨_, ⟨b, rfl⟩, t, by rw [Strand.fst_born]⟩
    · rintro (⟨a, t, rfl⟩ | ⟨_, ⟨b, rfl⟩, t, rfl⟩)
      · exact ⟨Strand.old i a, t, by rw [Strand.point_old]; rfl⟩
      · exact ⟨Strand.born c i b, t, by rw [Strand.fst_born]⟩
  have hmem : ∀ {r : ℝ} {p : S3}, r ∈ Icc (1 / 2 : ℝ) 1 → (r • (p : E4) ∈ E.surface.carrier ↔
      (∃ a : Strand c, ∃ t, p = T a.1 (t, a.point)) ∨
        ((∃ z, (∃ s ∈ Icc (0 : ℝ) 1, cappedRadius s = r ∧ z = pairArc c i s) ∧
            ∃ t, p = T i (t, z)) ∨
          ∃ z, (∃ s ∈ Icc (0 : ℝ) 1, bornRadius s = r ∧ z = pairArc c i s) ∧
            ∃ t, p = T i (t, z))) := fun {r p} hr => by
    have h0 : 0 < r := by linarith [hr.1]
    rw [hc, mem_union, mem_union, hann (fun s hs => by linarith [(radius_bounds hs).1.1]) h0,
      hann (fun s hs => by linarith [(radius_bounds hs).2.1]) h0]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨a, t, ρ, hρ, e⟩
      exact ⟨a, t, (hcan h0 (by linarith [hρ.1]) e).2⟩
    · rintro ⟨a, t, rfl⟩
      exact ⟨a, t, r, hr, rfl⟩
  refine ⟨hb, ⟨1 / 32, by norm_num, fun p r hr => ?_⟩, ⟨1 / 16, by norm_num, fun p r hr => ?_⟩,
    fun y hy => ?_⟩
  · rw [hmem ⟨hr.1, by linarith [hr.2]⟩, hcable]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro (⟨z, ⟨s, hs, h, rfl⟩, t, rfl⟩ | ⟨z, ⟨s, hs, h, rfl⟩, t, rfl⟩)
      · refine ⟨_, (exists_pairArc_eq_iff (x := 8 * (r - 1 / 2))
          ⟨by linarith [hr.1], by linarith [hr.2]⟩).1 ⟨s, hs, ?_, rfl⟩, t, rfl⟩
        rw [← h, cappedRadius]
        ring
      · linarith [(radius_bounds hs).2.1, hr.2]
    · rintro ⟨z, hz, t, rfl⟩
      obtain ⟨s, hs, h, rfl⟩ := (exists_pairArc_eq_iff (x := 8 * (r - 1 / 2))
        ⟨by linarith [hr.1], by linarith [hr.2]⟩).2 hz
      exact .inl ⟨_, ⟨s, hs, by rw [cappedRadius, h]; ring, rfl⟩, t, rfl⟩
  · rw [hmem ⟨by linarith [hr.1], hr.2⟩, hcable]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro (⟨z, ⟨s, hs, h, rfl⟩, t, rfl⟩ | ⟨z, ⟨s, hs, h, rfl⟩, t, rfl⟩)
      · linarith [(radius_bounds hs).1.2, hr.1]
      · refine ⟨_, (exists_pairArc_eq_iff (x := 4 * (1 - r))
          ⟨by linarith [hr.2], by linarith [hr.1]⟩).1 ⟨s, hs, ?_, rfl⟩, t, rfl⟩
        rw [← h, bornRadius]
        ring
    · rintro ⟨z, hz, t, rfl⟩
      obtain ⟨s, hs, h, rfl⟩ := (exists_pairArc_eq_iff (x := 4 * (1 - r))
        ⟨by linarith [hr.2], by linarith [hr.1]⟩).2 hz
      exact .inr ⟨_, ⟨s, hs, by rw [bornRadius, h]; ring, rfl⟩, t, rfl⟩
  · have hnorm : ∀ {ρ : ℝ} (_ : 0 < ρ) (p : S3), ‖ρ • (p : E4)‖ = ρ := fun {ρ} hρ p => by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.le]
    rw [hc] at hy
    rcases hy with ⟨a, t, ρ, hρ, rfl⟩ | ⟨t, s, hs, rfl⟩ | ⟨t, s, hs, rfl⟩
    · exact ⟨_, t, _, (norm_point_lt_one a).le, by rw [hnorm (by linarith [hρ.1])]⟩
    · exact ⟨i, t, pairArc c i s, (norm_bornArc_lt_one c i (smoothTransition_mem_Icc s)).le, by
        rw [hnorm (by linarith [(radius_bounds hs).1.1])]⟩
    · exact ⟨i, t, pairArc c i s, (norm_bornArc_lt_one c i (smoothTransition_mem_Icc s)).le, by
        rw [hnorm (by linarith [(radius_bounds hs).2.1])]⟩

/-- **A braid acts like a collared diagram** in the cone over the tube, in every algebra in which
the braids of cables act through permutations. -/
theorem exists_isTubularShell_of_isBraid {b : CableBraid c}
    {E : Diagram (fun _ : Unit => cable T c) (cable T c)} (hE : E.IsBraid T b) :
    ∃ D : Diagram (fun _ : Unit => cable T c) (cable T c), D.IsTubularShell T ∧
      ∀ {k : Type} [Field k] {A : Theory.{0} k 2}, (∀ l, A.FactorsThroughSymmetricGroups T l) →
        A.totalMap E = A.totalMap D := by
  obtain ⟨hsm, hends, hnorm, hinj⟩ := b.isBraidPath
  set P : Strand c → ℝ → ℂ := fun a s => b.path a ((1 + s) / 2)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 + s) / 2 ∈ Icc (1 / 2 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hpl := Shape.isPlaced_cable T c
  have hP : Shape.IsMotion (fun a : Strand c => a.1) Strand.direction P :=
    ⟨fun a => (hsm a).comp ((contDiff_const.add contDiff_id).div_const 2), hpl.dir_sq,
      fun a c s hs hc e => hinj a c _ (hmem s hs) hc e⟩
  have p0 : ∀ a, P a 0 = a.point := fun a => by simp only [P, add_zero]; exact (hends a).1
  have p1 : ∀ a, P a 1 = (b.perm.onStrands a).point := fun a => by
    simp only [P]; norm_num; exact (hends a).2
  have pn : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖P a s‖ < 1 := fun a s hs => hnorm a _ (hmem s hs)
  have k0 : Shape.IsPlaced T (cable T c) (fun a : Strand c => a.1) (fun a => P a 0)
      Strand.direction := by simpa only [p0] using hpl
  have k1 : Shape.IsPlaced T (cable T c) (fun a : Strand c => a.1) (fun a => P a 1)
      Strand.direction :=
    hpl.reindex b.perm.onStrands (fun _ => rfl) p1
      fun a => (CablePerm.direction_onStrands b.perm a).symm
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨φ, hφ, -⟩ := Shape.exists_isSchedule h2.2 h01 h11
  obtain ⟨D, hbD, hD⟩ := Shape.exists_motionDiagram hP h2 hφ k0 k1
  refine ⟨D, Diagram.isTubularShell_of_motion hP (fun a s hs => (pn a s hs).le) hφ k0 k1 hbD hD,
    fun {k} _ {A} hfac => ?_⟩
  obtain ⟨e, he⟩ := A.exists_isMotionMap hP h01 h11 k0 k1
  obtain ⟨hstill, hid⟩ := A.isMotionMap_still hpl.dir_sq
    (fun a b h e => Strand.point_injective h e) hpl
  rw [he _ h2 φ hφ D hbD hD, Theory.totalMap_eq_permMap hfac hE,
    Theory.IsMotionMap.eq_permMap_comp hfac hP hstill p0
      (fun a s hs => ⟨pn a s hs, norm_point_lt_one a⟩) k0 b.perm.onStrands (Equiv.refl _)
      (fun a => ⟨⟨rfl, CablePerm.direction_onStrands b.perm a, p1 a⟩, rfl, rfl, rfl⟩)
      (π := b.perm) (fun _ => rfl) he hid, LinearMap.comp_id]

/-- **A bare annulus is a collared diagram** in the cone over the tube. -/
theorem exists_isTubularShell_bareMap (T : Knot.Tube L) (c : (Fin m → ℕ) × (Fin m → ℕ))
    (i : Fin m) : ∃ D : Diagram (fun _ : Unit => cable T c) (cable T (addPair c i)),
      D.IsTubularShell T ∧ ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N),
        A.totalMap D = A.bareMap T c i := by
  have hε := half_endWidth_mem T c i
  have hε' := hε.2.trans_le (endWidth_spec T c i).2
  obtain ⟨D, hb, hS⟩ := exists_bareLayer T c i hε.1 hε'
  have hpl := isPlaced_cable T c
  have hB : IsBornMotion (fun a : Strand c => a.1) Strand.direction (fun a _ => a.point) i
      (fun _ => bornArc c i) 0 :=
    isBornMotion_of_lower ⟨fun _ => contDiff_const, hpl.dir_sq, fun _ _ _ _ h e =>
      Strand.point_injective h e⟩ fun a _ => .inr ⟨a, rfl, rfl⟩
  have hpl' : IsPlaced T (cable T (addPair c i)) (pairComp (fun a : Strand c => a.1) i)
      (fun a => pairPath (fun (a : Strand c) _ => a.point) (fun _ => bornArc c i) a 0)
      (pairDir Strand.direction) := by
    refine (isPlaced_cable T _).reindex (strandPairEquiv c i) ?_ ?_ ?_ <;> rintro (a | b)
    exacts [(Strand.fst_old a).symm, (Strand.fst_born b).symm, (Strand.point_old a).symm,
      (Strand.point_born b).symm, (Strand.direction_old a).symm, (Strand.direction_born b).symm]
  refine ⟨D, Diagram.isTubularShell_of_bornPicture hB (y := 0) (fun a => (norm_point_lt_one a).le)
    (fun t ht => (norm_bornArc_lt_one c i ht).le) hε.1 hε' hpl hpl' hb ?_,
    fun A => A.totalMap_eq_bareMap hε D hb hS⟩
  rw [bornPicture_const hB (Equiv.refl _) (fun _ => ⟨rfl, rfl, rfl⟩) rfl (by norm_num)]
  exact hS

/-- **A dot is half a handle**: for each strand there is a collared diagram in the cone over the
tube that acts as twice the dot on this strand in every algebra of `gl₂` homology. -/
theorem exists_isTubularShell_dot (T : Knot.Tube L) (a : Strand c) :
    ∃ E : Diagram (fun _ : Unit => cable T c) (cable T c), E.IsTubularShell T ∧
      ∀ {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
        {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}, A.IsKhRTwo → A.IsDot x →
          A.totalMap E = (2 : k) • A.strandDot T a x := by
  have hinj : ∀ b b' : Strand c, b.1 = b'.1 → b.point = b'.point → b = b' :=
    fun _ _ h e => Strand.point_injective h e
  have hK := Shape.isPlaced_cable T c
  obtain ⟨ε, h⟩ := exists_isRoomy (fun b : Strand c => b.1) Strand.point a norm_point_lt_one hinj
  obtain ⟨E, hEb, hEc, hE⟩ := h.exists_tubularShell T hinj hK
  obtain ⟨b₁, hb₁, hfar, hin, hdisc, hout, h0⟩ := h.exists_handleBall T (Shape.point_im c) hK
  obtain ⟨b, E', hE'b, hE'c, -, hX, hbi, hbH, hbD, hbO, hb0⟩ :=
    E.exists_crosses_turned_ball (fun q _ => hEb q) b₁ hb₁ hfar (hEc ▸ hin)
  have hb' : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (E'.ball ()).toFun q = (1 / 2 : ℝ) • q := fun q _ => by rw [hE'b, hEb]
  refine ⟨E', hE.of_carrier_eq rfl rfl E' hb' hE'c, fun {k} _ _ {A x} hA hx => ?_⟩
  obtain ⟨I, hIb, hS, hF, hFa, -⟩ := (Shape.exists_strandDotting T a).choose_spec
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hIc : I.surface.carrier = (cable T c).cone (1 / 2) := by
    ext y
    rw [hS.carrier_eq, Shape.mem_carrier_strands]
    constructor
    · rintro ⟨b, ρ, hρ, t, rfl⟩
      exact ⟨_, hK.carrier_eq ▸ ⟨b, t, rfl⟩, ρ, hρ, rfl⟩
    · rintro ⟨q, hq, ρ, hρ, rfl⟩
      rw [hK.carrier_eq] at hq
      obtain ⟨b, t, rfl⟩ := hq
      exact ⟨b, ρ, hρ, t, rfl⟩
  have hmem : ∀ ρ ∈ Ioo (1 / 2 : ℝ) 1,
      shellMap T a.1 (ρ, 0, a.point) ∈ Shape.strandSheet T (1 / 2) a := fun ρ hρ => ⟨ρ, hρ, 0, rfl⟩
  refine A.totalMap_eq_smul_dotMap_of_ball (hA.ignoresFraming _) x 2 (fun U hU =>
      Theory.of_evaluate_standardHandle hA.hasUnlinkValues hx U
        (hU.trans FoamCat.KirbyColour.flatHandle_eq_carrier)) hb' b (hbi ▸ hb₁) (hbi ▸ hfar) hX
    (by rw [hE'c, hEc, hbi, hbH, hin]) (by rw [hbi, hbD, hdisc]) (by rw [hE'c, hEc, hbO, hout])
    (fun q _ => hIb q) hIc hF (Shape.isPreconnected_strandSheet h2 a)
    (Shape.strandSheet_subset h2 hIb hS a) ?_ (by rw [hb0, h0]; exact hmem _ (by norm_num)) hFa
  refine nontrivial_of_mem_mem_ne (hmem (3 / 4) (by norm_num)) (hmem (5 / 8) (by norm_num))
    fun e => ?_
  have := congrArg norm e
  norm_num [Shape.norm_shellMap, abs_of_pos] at this

end Supplements

end
