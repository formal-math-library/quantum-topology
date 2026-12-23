import Canon.Published2.SpinSign
import Canon.Lemmas.Skein.SpinMonodromyUnbased

/-!
# Tests for the sign of a framed link in a spin 3-manifold

A framed link has at most one sign. In a thickened surface the sign of a framed knot is minus the
value of its monodromy. The round circle of the plane with its vertical framing has sign `1`, and
the lifted figure-eight curve, which has one crossing, has sign `-1`. The sign is multiplicative. -/

namespace Published2.SpinSignSanity

open Module Manifold FundamentalGroup Skein
open scoped Manifold ContDiff

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- Two curves of frames along a framed knot are homotopic: only their third vectors differ. -/
theorem homotopic_of_frames {h : 3 = finrank ℝ E} {x : ℝ → M} {v w : ∀ t, TangentSpace I (x t)}
    {φ φ' : C(Circle, OrientedFrameBundle o)}
    (hφ : ∀ t : ℝ, (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) = ⟨x t, v t⟩ ∧
      (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1) = ⟨x t, w t⟩)
    (hφ' : ∀ t : ℝ, (φ' (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) = ⟨x t, v t⟩ ∧
      (φ' (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1) = ⟨x t, w t⟩) :
    φ.Homotopic φ' := by
  refine OrientedFrameBundle.homotopic_of_eq_off φ φ' (Fin.cast h 2) (fun z => ?_)
    (fun z i hi => ?_)
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    have h1 := OrientedFrameBundle.totalSpaceMk_vec (φ (Circle.exp (2 * Real.pi * t)))
      (Fin.cast h 0)
    have h2 := OrientedFrameBundle.totalSpaceMk_vec (φ' (Circle.exp (2 * Real.pi * t)))
      (Fin.cast h 0)
    exact congrArg Bundle.TotalSpace.proj
      (h1.trans ((hφ t).1.trans ((hφ' t).1.symm.trans h2.symm)))
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = Fin.cast h j := ⟨Fin.cast h.symm i, by simp⟩
    fin_cases j
    · exact ((hφ t).1).trans ((hφ' t).1).symm
    · exact ((hφ t).2).trans ((hφ' t).2).symm
    · exact absurd rfl hi

variable [ConnectedSpace M] {p₀ : OrientedFrameBundle o} {σ : SpinStructureB o p₀}

/-- A framed link has at most one sign. -/
theorem eq_of_isSpinSign {n : ℕ} {b : Fin n → ℝ × ℝ → M} {ε ε' : ℤˣ} (h : IsSpinSign σ b ε)
    (h' : IsSpinSign σ b ε') : ε = ε' := by
  obtain ⟨-, h3, φ, g, hφ, hg, rfl⟩ := h
  obtain ⟨-, _, φ', g', hφ', hg', rfl⟩ := h'
  exact Finset.prod_congr rfl fun i _ => congrArg _ (RepresentsLoop.map_eq σ.1
    ((hg i).of_homotopic (homotopic_of_frames (hφ i) (hφ' i))) (hg' i))

/-- The empty link of a 3-manifold has sign `1`. -/
theorem isSpinSign_empty (h : 3 = finrank ℝ E) (b : Fin 0 → ℝ × ℝ → M) : IsSpinSign σ b 1 :=
  ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, h,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, rfl⟩

/-- The sign of the union of two disjoint framed links is the product of their signs. -/
theorem isSpinSign_append {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M} {ε ε' : ℤˣ}
    (h : IsSpinSign σ b ε) (h' : IsSpinSign σ b' ε') (hb : IsBandFamily I (Fin.append b b')) :
    IsSpinSign σ (Fin.append b b') (ε * ε') := by
  obtain ⟨-, h3, φ, g, hφ, hg, rfl⟩ := h
  obtain ⟨-, _, φ', g', hφ', hg', rfl⟩ := h'
  refine ⟨hb, h3, Fin.append φ φ', Fin.append g g', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left b b' i, Fin.append_left φ φ' i]
      exact hφ i
    · rw [Fin.append_right b b' i, Fin.append_right φ φ' i]
      exact hφ' i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using hg i
    · simpa only [Fin.append_right] using hg' i
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [ConnectedSpace F]
  {o : Manifold.Orientation I F}

/-- In a thickened surface the sign of a framed knot is minus the sign of its monodromy. -/
theorem isSpinSign_iff_isSpinMonodromy (σ : IsSpinMonodromy.SpinStructure (thickenedOrientation o))
    (p₀ : OrientedFrameBundle (thickenedOrientation o)) (b : ℝ × ℝ → F × ℝ) (s : ZMod 2) :
    IsSpinSign (⟨σ.1 p₀, σ.2.2 p₀⟩ : SpinStructureB (thickenedOrientation o) p₀)
      (fun _ : Fin 1 => b) (-(-1) ^ s.val) ↔ IsSpinMonodromy σ b s := by
  constructor
  · rintro ⟨hb, h, φ, g, hφ, hg, hs⟩
    refine (isSpinMonodromy_iff_of_representsLoop hb (hφ 0) (hg 0)).2 ?_
    rw [Fin.prod_univ_one] at hs
    exact (neg_injective hs).symm
  · intro hs
    obtain ⟨hb, h, φ, hφ, -⟩ := id hs
    have := pathConnectedSpace_orientedFrameBundle p₀
    obtain ⟨g, hg⟩ := exists_representsLoop p₀ φ
    refine ⟨hb, h, fun _ => φ, fun _ => g, fun _ => hφ, fun _ => hg, ?_⟩
    rw [Fin.prod_univ_one, (isSpinMonodromy_iff_of_representsLoop hb hφ hg).1 hs]

end

/-- The round circle of the plane with its vertical framing, the framing of a disc, has sign `1`. -/
theorem isSpinSign_circle
    {p₀ : OrientedFrameBundle (thickenedOrientation (Manifold.Orientation.euclidean 2))}
    (σ : SpinStructureB (thickenedOrientation (Manifold.Orientation.euclidean 2)) p₀) :
    IsSpinSign σ (fun _ : Fin 1 => verticalBand planeCircleTurn (fun _ => 0) 1) 1 := by
  obtain ⟨hb, h, φ, g, hφ, hg, hs⟩ := ThickenedPlane.isBasedSpinMonodromy_circle σ
  refine ⟨hb, h, fun _ => φ, fun _ => g, fun _ => hφ, fun _ => hg, ?_⟩
  rw [Fin.prod_univ_one, hs]
  rfl

/-- There is a spin structure of the thickened plane. -/
theorem exists_isSpinSign_circle :
    ∃ (p₀ : OrientedFrameBundle (thickenedOrientation (Manifold.Orientation.euclidean 2)))
      (σ : SpinStructureB (thickenedOrientation (Manifold.Orientation.euclidean 2)) p₀),
      IsSpinSign σ (fun _ : Fin 1 => verticalBand planeCircleTurn (fun _ => 0) 1) 1 := by
  obtain ⟨σ⟩ := ThickenedPlane.nonempty_isSpinMonodromy_spinStructure
  exact ⟨ThickenedPlane.circleFrameLoop 1, ⟨σ.1 _, σ.2.2 _⟩, isSpinSign_circle _⟩

/-- The round circle does not have the sign `-1`. -/
theorem not_isSpinSign_circle
    {p₀ : OrientedFrameBundle (thickenedOrientation (Manifold.Orientation.euclidean 2))}
    (σ : SpinStructureB (thickenedOrientation (Manifold.Orientation.euclidean 2)) p₀) :
    ¬ IsSpinSign σ (fun _ : Fin 1 => verticalBand planeCircleTurn (fun _ => 0) 1) (-1) := fun h =>
  absurd (eq_of_isSpinSign h (isSpinSign_circle σ)) (by decide)

/-- The lifted figure-eight curve with its vertical framing, a trivial knot whose framing makes a
full twist, has sign `-1`. -/
theorem isSpinSign_eight
    {p₀ : OrientedFrameBundle (thickenedOrientation (Manifold.Orientation.euclidean 2))}
    (σ : SpinStructureB (thickenedOrientation (Manifold.Orientation.euclidean 2)) p₀) :
    IsSpinSign σ
      (fun _ : Fin 1 => verticalBand ThickenedPlane.eightCurve FigureEight.height (1 / 2))
      (-1) := by
  obtain ⟨hb, h, φ, g, hφ, hg, hs⟩ := ThickenedPlane.isBasedSpinMonodromy_eight σ
  refine ⟨hb, h, fun _ => φ, fun _ => g, fun _ => hφ, fun _ => hg, ?_⟩
  rw [Fin.prod_univ_one, hs]
  rfl

end Published2.SpinSignSanity
