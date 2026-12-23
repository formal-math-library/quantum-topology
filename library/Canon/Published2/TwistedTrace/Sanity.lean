import Canon.Published2.SpinSign.Sanity
import Canon.Published2.TwistedTrace

/-!
# Tests for the twisted trace of a framed knot

A framed knot has at most one twisted trace. In a thickened surface it is `(-1) ^ s Tr ρ(K)`, where
`s` is the library's monodromy of the framing. It stays the same when the representation is changed
by a homomorphism to `{1, -1}` and the spin structure by the same class. The round circle of the
plane with its vertical framing has the twisted trace `-2`, the value of the trivial knot at `A =
1`, and the lifted figure-eight curve has the twisted trace `2`. -/

namespace Published2.TwistedTraceSanity

open Manifold FundamentalGroup Skein SpinSignSanity
open scoped Manifold ContDiff MatrixGroups

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Manifold.Orientation I M} {p₀ : OrientedFrameBundle o} {σ : SpinStructureB o p₀}
  {R : Type*} [CommRing R]

omit [ConnectedSpace M] in
/-- The trace of a representation is the same on two elements that represent one closed curve. -/
private theorem trace_eq {x : M} (ρ : FundamentalGroup M x →* SL(2, R)) {κ : C(Circle, M)}
    {γ γ' : FundamentalGroup M x} (h : RepresentsLoop γ κ) (h' : RepresentsLoop γ' κ) :
    (ρ γ : Matrix (Fin 2) (Fin 2) R).trace = (ρ γ' : Matrix (Fin 2) (Fin 2) R).trace := by
  obtain ⟨a, rfl⟩ := isConj_iff.1 (h.isConj h')
  rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

omit [ConnectedSpace M] in
/-- Two closed curves with the same values along a band are equal. -/
private theorem core_eq {b : ℝ × ℝ → M} {κ κ' : C(Circle, M)}
    (h : ∀ t : ℝ, κ (Circle.exp (2 * Real.pi * t)) = b (t, 0))
    (h' : ∀ t : ℝ, κ' (Circle.exp (2 * Real.pi * t)) = b (t, 0)) : κ = κ' := by
  ext z
  obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
  exact (h t).trans (h' t).symm

omit [ConnectedSpace M] in
/-- The curve of the base points of the frames along a framed knot is the knot. -/
private theorem proj_frames {h : 3 = Module.finrank ℝ E} {b : ℝ × ℝ → M}
    {φ : C(Circle, OrientedFrameBundle o)}
    (hφ : ∀ t : ℝ, (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) =
      ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I b (t, 0) (1, 0)⟩) (t : ℝ) :
    (OrientedFrameBundle.proj.comp φ) (Circle.exp (2 * Real.pi * t)) = b (t, 0) :=
  congrArg Bundle.TotalSpace.proj ((OrientedFrameBundle.totalSpaceMk_vec _ _).trans (hφ t))

/-- A framed knot with a sign has a twisted trace for every representation. -/
theorem exists_isTwistedTrace {x : M} [PathConnectedSpace M] (ρ : FundamentalGroup M x →* SL(2, R))
    {b : ℝ × ℝ → M} {ε : ℤˣ} (h : IsSpinSign σ (fun _ : Fin 1 => b) ε) :
    ∃ γ, IsTwistedTrace σ ρ b (-((ε : ℤ) : R) * (ρ γ : Matrix (Fin 2) (Fin 2) R).trace) := by
  obtain ⟨-, h3, φ, -, hφ, -⟩ := id h
  obtain ⟨γ, hγ⟩ := exists_representsLoop x (OrientedFrameBundle.proj.comp (φ 0))
  exact ⟨γ, ε, _, γ, h, proj_frames fun t => (hφ 0 t).1, hγ, rfl⟩

/-- A framed knot has at most one twisted trace. -/
theorem eq_of_isTwistedTrace {x : M} {ρ : FundamentalGroup M x →* SL(2, R)} {b : ℝ × ℝ → M}
    {c c' : R} (h : IsTwistedTrace σ ρ b c) (h' : IsTwistedTrace σ ρ b c') : c = c' := by
  obtain ⟨ε, κ, γ, hε, hκ, hγ, rfl⟩ := h
  obtain ⟨ε', κ', γ', hε', hκ', hγ', rfl⟩ := h'
  obtain rfl := core_eq hκ hκ'
  rw [eq_of_isSpinSign hε hε', trace_eq ρ hγ hγ']

/-- The twisted trace is the same for the conjugate representations. -/
theorem isTwistedTrace_conj {x : M} {ρ ρ' : FundamentalGroup M x →* SL(2, R)} {A : SL(2, R)}
    (hA : ∀ γ, ρ' γ = A * ρ γ * A⁻¹) {b : ℝ × ℝ → M} {c : R} (h : IsTwistedTrace σ ρ b c) :
    IsTwistedTrace σ ρ' b c := by
  obtain ⟨ε, κ, γ, hε, hκ, hγ, rfl⟩ := h
  refine ⟨ε, κ, γ, hε, hκ, hγ, ?_⟩
  rw [hA, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

/-- **Change of signs.** The twisted trace does not change when the representation is multiplied by
a homomorphism `α` to `{1, -1}` and the spin structure is changed by the class `α`. -/
theorem isTwistedTrace_twist {ρ ρ' : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* SL(2, R)}
    {α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* ℤˣ}
    (hα : ∀ γ, (ρ' γ : Matrix (Fin 2) (Fin 2) R) =
      ((α γ : ℤ) : R) • (ρ γ : Matrix (Fin 2) (Fin 2) R))
    {b : ℝ × ℝ → M} {c : R} (h : IsTwistedTrace σ ρ b c) : IsTwistedTrace (σ.twist α) ρ' b c := by
  obtain ⟨ε, κ, γ, ⟨hb, h3, φ, g, hφ, hg, rfl⟩, hκ, hγ, rfl⟩ := h
  have h1 := (hg 0).map OrientedFrameBundle.proj
  rw [core_eq (proj_frames fun t => (hφ 0 t).1) hκ] at h1
  refine ⟨_, κ, γ, ⟨hb, h3, φ, g, hφ, hg, rfl⟩, hκ, hγ, ?_⟩
  have h2 : (σ.twist α).1 (g 0) = σ.1 (g 0) * α γ := congrArg (σ.1 (g 0) * ·) (h1.map_eq α hγ)
  rw [Fin.prod_univ_one, Fin.prod_univ_one, h2, hα, Matrix.trace_smul, smul_eq_mul]
  rcases Int.units_eq_one_or (α γ) with h | h <;> rw [h] <;> simp

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [ConnectedSpace F]
  {o : Manifold.Orientation I F} {R : Type*} [CommRing R]

/-- **In a thickened surface** the twisted trace of a framed knot is `(-1) ^ s Tr ρ(K)` for the
monodromy `s` of its framing. -/
theorem isTwistedTrace_of_isSpinMonodromy
    {σ : IsSpinMonodromy.SpinStructure (thickenedOrientation o)}
    (p₀ : OrientedFrameBundle (thickenedOrientation o)) {b : ℝ × ℝ → F × ℝ} {s : ZMod 2}
    (hs : IsSpinMonodromy σ b s) {x : F × ℝ} (ρ : FundamentalGroup (F × ℝ) x →* SL(2, R))
    {κ : C(Circle, F × ℝ)} (hκ : ∀ t : ℝ, κ (Circle.exp (2 * Real.pi * t)) = b (t, 0))
    {γ : FundamentalGroup (F × ℝ) x} (hγ : RepresentsLoop γ κ) :
    IsTwistedTrace (⟨σ.1 p₀, σ.2.2 p₀⟩ : SpinStructureB (thickenedOrientation o) p₀) ρ b
      ((-1) ^ s.val * (ρ γ : Matrix (Fin 2) (Fin 2) R).trace) :=
  ⟨_, κ, γ, (isSpinSign_iff_isSpinMonodromy σ p₀ b s).2 hs, hκ, hγ, by push_cast; ring⟩

end

/-- The twisted trace of a knot in the thickened plane. -/
private theorem isTwistedTrace_plane {R : Type*} [CommRing R]
    {p₀ : OrientedFrameBundle (thickenedOrientation (Manifold.Orientation.euclidean 2))}
    {σ : SpinStructureB (thickenedOrientation (Manifold.Orientation.euclidean 2)) p₀}
    {x : EuclideanSpace ℝ (Fin 2) × ℝ} (ρ : FundamentalGroup _ x →* SL(2, R))
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {ε : ℤˣ}
    (h : IsSpinSign σ (fun _ : Fin 1 => b) ε) :
    IsTwistedTrace σ ρ b (-((ε : ℤ) : R) * 2) := by
  obtain ⟨γ, hγ⟩ := exists_isTwistedTrace ρ h
  rwa [Subsingleton.elim γ 1, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat] at hγ

/-- **The round circle** of the plane with its vertical framing has the twisted trace `-2`. -/
theorem isTwistedTrace_circle
    {p₀ : OrientedFrameBundle (thickenedOrientation (Manifold.Orientation.euclidean 2))}
    (σ : SpinStructureB (thickenedOrientation (Manifold.Orientation.euclidean 2)) p₀)
    {x : EuclideanSpace ℝ (Fin 2) × ℝ} (ρ : FundamentalGroup _ x →* SL(2, ℂ)) :
    IsTwistedTrace σ ρ (verticalBand planeCircleTurn (fun _ => 0) 1) (-2) := by
  simpa using isTwistedTrace_plane ρ (isSpinSign_circle σ)

/-- **The lifted figure-eight curve** with its vertical framing has the twisted trace `2`. -/
theorem isTwistedTrace_eight
    {p₀ : OrientedFrameBundle (thickenedOrientation (Manifold.Orientation.euclidean 2))}
    (σ : SpinStructureB (thickenedOrientation (Manifold.Orientation.euclidean 2)) p₀)
    {x : EuclideanSpace ℝ (Fin 2) × ℝ} (ρ : FundamentalGroup _ x →* SL(2, ℂ)) :
    IsTwistedTrace σ ρ
      (verticalBand ThickenedPlane.eightCurve FigureEight.height (1 / 2)) 2 := by
  simpa using isTwistedTrace_plane ρ (isSpinSign_eight σ)

end Published2.TwistedTraceSanity
