/-
Tests for the domain of a class of Whitney polygons.
-/
import Canon.FloerAnalysis.Domain
import Canon.Published2.TriangleDomain
import Canon.Published2.WhitneyPolygon.ClassDomain
import Canon.Published2.WhitneyPolygon.Index.Sanity

/-!
# Tests for the domain of a class of Whitney polygons

* Two domains of a class agree off the curves, and on the curves a domain is arbitrary.
* For two sides it is the library's domain of a class of Whitney disks, for three sides that of a
  class of Whitney triangles.
* A constant polygon has domain zero.  The domains of the unit disc, a polygon with one side, and of
  a square in the plane are `1` inside and `0` outside.
-/

namespace Published2.PolygonClassDomainSanity

noncomputable section

open Complex Metric Set HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

open FloerAnalysis (IsWhitneyTriangle)

open FloerAnalysis.TriangleModel (single pt symDisk symDisk_apply mk_mem_torus_single_iff
  hasMultiplicity_symDisk_iff)

open PolygonIndexSanity TriangleDomain WhitneyPolygon

open WhitneyPolygonSanity (half clip clip_of_le clip_of_ge squareFold squareLines)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- The domain of a class is unique off the curves, and arbitrary on them. -/
theorem isPolygonClassDomain_iff_eqOn {m : ℕ} {P : PolygonVertices m} {c : Fin (m + 1) → Fin d → Set S}
    {x : Fin m → SymmetricProductSpace S d} {y : SymmetricProductSpace S d}
    {φ : PolygonClass P (fun j => torus (c j)) x y} {f g : S → ℤ}
    (hf : IsPolygonClassDomain c φ f) :
    IsPolygonClassDomain c φ g ↔ EqOn g f (⋃ j, ⋃ k, c j k)ᶜ :=
  ⟨fun hg p hp => (hf p hp _).1 ((hg p hp _).2 rfl), fun h p hp n => by rw [hf p hp, h hp]⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A constant polygon. -/
theorem isWhitneyPolygon_const {m : ℕ} {P : PolygonVertices m} {c : Fin (m + 1) → Fin d → Set S}
    {v : SymmetricProductSpace S d} (hv : ∀ j, v ∈ torus (c j)) :
    IsWhitneyPolygon P (fun j => torus (c j)) (fun _ => v) v (ContinuousMap.const _ v) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun j _ _ _ _ => hv j⟩

/-- The domain of a constant polygon is zero. -/
theorem isPolygonClassDomain_const {m : ℕ} {P : PolygonVertices m} {c : Fin (m + 1) → Fin d → Set S}
    {v : SymmetricProductSpace S d} (hv : ∀ j, v ∈ torus (c j)) :
    IsPolygonClassDomain (P := P) c (Quot.mk _ ⟨_, isWhitneyPolygon_const hv⟩) 0 := by
  intro p hp n
  have hp' : ∀ j k, p ∉ c j k := fun j k h => hp (mem_iUnion_of_mem j (mem_iUnion_of_mem k h))
  have h₀ : IsPolygonMultiplicity p (Quot.mk _ ⟨_, isWhitneyPolygon_const hv⟩ :
      PolygonClass P (fun j => torus (c j)) (fun _ => v) v) 0 := by
    refine ⟨_, isWhitneyPolygon_const hv, rfl, ∅, 0, fun z hz => ?_, by simp, by simp⟩
    rw [diskExtension, dif_pos hz]
    obtain ⟨q, hq, hqv⟩ := hv 0
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    rintro r hr k rfl
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hqv.trans hr.symm)
    exact hp' 0 _ (hq (σ k))
  exact ⟨fun hn => PolygonIndexSanity.isPolygonMultiplicity_unique hp' hn h₀, fun hn => hn ▸ h₀⟩

section Links

variable {a b c : Fin d → Set S} {x y v : SymmetricProductSpace S d} {f : S → ℤ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The domain of a class of polygons with two sides is that of the class of Whitney disks. -/
theorem isPolygonClassDomain_disk_iff
    (h : IsWhitneyPolygon diskVertices (fun j => torus (![a, b] j)) ![x] y u)
    (h' : IsWhitneyDisk (torus a) (torus b) x y u) :
    IsPolygonClassDomain ![a, b] (Quot.mk _ ⟨u, h⟩) f ↔
      FloerAnalysis.IsDomain a b (Quot.mk _ ⟨u, h'⟩ : WhitneyClass (torus a) (torus b) x y) f := by
  have e : FloerAnalysis.offCurves a b = (⋃ j, ⋃ k, (![a, b] : Fin 2 → Fin d → Set S) j k)ᶜ := by
    ext p
    simp [FloerAnalysis.offCurves, FloerAnalysis.curveUnion, Fin.forall_fin_two]
  unfold IsPolygonClassDomain FloerAnalysis.IsDomain
  rw [e]
  exact forall₃_congr fun p _ n => iff_congr ((polygonClass_disk_iff h h').2 p n) Iff.rfl

/-- The domain of a class of polygons with three sides is that of the class of Whitney triangles. -/
theorem isPolygonClassDomain_triangle_iff
    (h : IsWhitneyPolygon triangleVertices (fun j => torus (![a, b, c] j)) ![x, y] v u)
    (h' : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) :
    IsPolygonClassDomain ![a, b, c] (Quot.mk _ ⟨u, h⟩) f ↔ IsTriangleDomain a b c
      (Quot.mk _ ⟨u, h'⟩ : FloerAnalysis.TriangleClass (torus a) (torus b) (torus c) x y v) f := by
  have e : (⋃ k, a k ∪ b k ∪ c k) = ⋃ j, ⋃ k, (![a, b, c] : Fin 3 → Fin d → Set S) j k := by
    ext p
    simp only [mem_iUnion, mem_union, exists_or, or_assoc]
    simp [Fin.exists_fin_succ]
  unfold IsPolygonClassDomain IsTriangleDomain
  rw [e]
  exact forall₃_congr fun p _ n => iff_congr ((polygonClass_triangle_iff h h').2 p n) Iff.rfl

end Links

/-- One vertex on the unit circle, the point `1`. -/
def oneVertex : PolygonVertices 0 where
  angle := ![0, -(2 * Real.pi)]
  strictAnti_angle := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    simpa using Real.pi_pos
  angle_last := by simp

/-- The unit disc in the plane is a polygon with one side, which runs along the unit circle. -/
theorem isWhitneyPolygon_unitDisc :
    IsWhitneyPolygon oneVertex (fun _ => torus (single (sphere (0 : ℂ) 1))) ![] (pt 1)
      (symDisk ⟨Subtype.val, continuous_subtype_val⟩) := by
  refine ⟨fun z hz => ?_, fun i => i.elim0, fun j t _ z hz => ?_⟩
  · rw [symDisk_apply, ContinuousMap.coe_mk, hz]
    simp [oneVertex]
  · rw [symDisk_apply, pt, mk_mem_torus_single_iff, ContinuousMap.coe_mk, hz, mem_sphere_zero_iff_norm,
      Complex.norm_exp_ofReal_mul_I]

/-- The domain of the unit disc is its interior. -/
theorem isPolygonClassDomain_unitDisc :
    IsPolygonClassDomain (fun _ => single (sphere (0 : ℂ) 1)) (Quot.mk _ ⟨_, isWhitneyPolygon_unitDisc⟩)
      (indicator (ball 0 1) 1) := by
  intro p hp n
  have hp' : ∀ (j : Fin 1) k, p ∉ single (sphere (0 : ℂ) 1) k := fun j k h =>
    hp (mem_iUnion_of_mem j (mem_iUnion_of_mem k h))
  suffices h : HasMultiplicity (fun p : Fin 1 → ℂ => p) p
      (planeDisk ⟨Subtype.val, continuous_subtype_val⟩) (indicator (ball 0 1) 1 p) from
    ⟨fun hn => PolygonIndexSanity.isPolygonMultiplicity_unique hp' hn
      ⟨_, _, rfl, hasMultiplicity_symDisk_iff.2 h⟩,
      fun hn => hn ▸ ⟨_, _, rfl, hasMultiplicity_symDisk_iff.2 h⟩⟩
  by_cases h : p ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem h]
    have hn := mem_ball_zero_iff.1 h
    refine (hasMultiplicity_iff_of_crossing (z₀ := p) hn (fun z hz => ?_)
      (L := ContinuousLinearMap.id ℝ ℂ) ?_ (.inl rfl) ?_).2 rfl
    · rw [diskExtension, dif_pos hz]
      rfl
    · refine (hasFDerivAt_id p).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h] with z hz
      rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
      rfl
    · rw [ContinuousLinearMap.det]
      simp
  · rw [indicator_of_notMem h]
    refine (hasMultiplicity_iff_of_forall_ne fun z hz => h ?_).2 rfl
    subst hz
    exact mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h' =>
      hp' 0 0 (mem_sphere_zero_iff_norm.2 h'))

/-- A number between `-half` and `half` is clipped from itself alone. -/
theorem clip_eq_iff {r s : ℝ} (hs : |s| < half) : clip r = s ↔ r = s := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hs
  constructor
  · rintro rfl
    rcases le_or_gt half r with h | h
    · rw [clip_of_le h] at h₂
      exact absurd h₂ (lt_irrefl _)
    · rcases le_or_gt r (-half) with h' | h'
      · rw [clip_of_ge h'] at h₁
        exact absurd h₁ (lt_irrefl _)
      · rw [clip, min_eq_right h.le, max_eq_right h'.le]
  · rintro rfl
    rw [clip, min_eq_right h₂.le, max_eq_right h₁.le]

/-- The domain of the class of the square in the plane is the open square. -/
theorem isPolygonClassDomain_square :
    IsPolygonClassDomain (fun j => single (squareLines j)) squareClass
      (indicator {w | |w.re| < half ∧ |w.im| < half} 1) := by
  intro p hp n
  have hp' : ∀ j k, p ∉ single (squareLines j) k := fun j k h =>
    hp (mem_iUnion_of_mem j (mem_iUnion_of_mem k h))
  suffices h : HasMultiplicity (fun p : Fin 1 → ℂ => p) p (planeDisk squareFold)
      (indicator {w : ℂ | |w.re| < half ∧ |w.im| < half} 1 p) from
    ⟨fun hn => PolygonIndexSanity.isPolygonMultiplicity_unique hp' hn
      ⟨_, _, rfl, hasMultiplicity_symDisk_iff.2 h⟩,
      fun hn => hn ▸ ⟨_, _, rfl, hasMultiplicity_symDisk_iff.2 h⟩⟩
  have hin (z : closedBall (0 : ℂ) 1) : squareFold z = clip (z : ℂ).re + clip (z : ℂ).im * I := rfl
  by_cases h : p ∈ {w : ℂ | |w.re| < half ∧ |w.im| < half}
  · rw [indicator_of_mem h]
    have hn : ‖p‖ < 1 := by
      have h₁ : half ^ 2 = 1 / 2 := by
        rw [half, div_pow, Real.sq_sqrt zero_le_two]
        norm_num
      have h₂ : ‖p‖ ^ 2 < 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_lt_sq' (neg_lt_of_abs_lt h.1) (lt_of_abs_lt h.1),
          sq_lt_sq' (neg_lt_of_abs_lt h.2) (lt_of_abs_lt h.2)]
      exact (sq_lt_one_iff₀ (norm_nonneg p)).1 h₂
    have hclip (z : ℂ) : (clip z.re + clip z.im * I : ℂ) = p ↔ z = p := by
      rw [Complex.ext_iff, Complex.ext_iff]
      simp [clip_eq_iff h.1, clip_eq_iff h.2]
    refine (hasMultiplicity_iff_of_crossing (z₀ := p) hn (fun z hz => ?_)
      (L := ContinuousLinearMap.id ℝ ℂ) ?_ (.inl rfl) ?_).2 rfl
    · rw [diskExtension, dif_pos hz, hin]
      exact hclip z
    · refine (hasFDerivAt_id p).congr_of_eventuallyEq ?_
      have hU : IsOpen {w : ℂ | (|w.re| < half ∧ |w.im| < half) ∧ ‖w‖ < 1} :=
        ((isOpen_lt continuous_re.abs continuous_const).inter
          (isOpen_lt continuous_im.abs continuous_const)).inter
          (isOpen_lt continuous_norm continuous_const)
      filter_upwards [hU.mem_nhds ⟨h, hn⟩] with z hz
      rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.2.le), hin, (clip_eq_iff hz.1.1).2 rfl,
        (clip_eq_iff hz.1.2).2 rfl, Complex.re_add_im, id]
    · rw [ContinuousLinearMap.det]
      simp
  · rw [indicator_of_notMem h]
    refine (hasMultiplicity_iff_of_forall_ne fun z hz => h ?_).2 rfl
    have hle (r : ℝ) : |clip r| ≤ half := abs_le.2
      ⟨le_max_left _ _, max_le (by linarith [WhitneyPolygonSanity.half_pos]) (min_le_left _ _)⟩
    rw [hin] at hz
    have hre : clip (z : ℂ).re = p.re := by simpa using congrArg Complex.re hz
    have him : clip (z : ℂ).im = p.im := by simpa using congrArg Complex.im hz
    refine ⟨lt_of_le_of_ne (hre ▸ hle _) fun h => ?_, lt_of_le_of_ne (him ▸ hle _) fun h => ?_⟩
    · exact (eq_or_eq_neg_of_abs_eq h).elim (hp' 0 0) (hp' 2 0)
    · exact (eq_or_eq_neg_of_abs_eq h).elim (hp' 3 0) (hp' 1 0)

end

end Published2.PolygonClassDomainSanity
