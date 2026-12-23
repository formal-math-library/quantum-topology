import Canon.Skein.Surface.ArcCurve

noncomputable section

namespace SimpleCurveWidening

open Set Topology CombinatorialTriangulation

local notation "D²" => Metric.closedBall (0 : ℂ) 1

/-- Two points of the disc model of `F̄_g` with the same image are equal when one of them is inside
the open disc: the gluing only touches the boundary circle.
See more: hiatt-quantum-traces, Definition 26.
Catalogue: qt-def-simple-curve. -/
theorem eq_of_mk_eq {g : ℕ} {z w : D²} (hw : ‖(w : ℂ)‖ < 1)
    (h : (Quotient.mk _ z : ClosedSurface g) = Quotient.mk _ w) : z = w := by
  have h' := Setoid.ker_def.1 (Quotient.exact h)
  unfold Canon.Skein.polygonCode at h'
  by_cases hz : ‖(z : ℂ)‖ < 1
  · rw [if_pos hz, if_pos hw] at h'
    exact Subtype.ext (Sum.inl_injective h')
  · rw [if_neg hz, if_pos hw] at h'
    cases h'

/-- The point `x ∈ [-1, 1] ⊆ D²` of the polygon model `F̄_g`.
See more: hiatt-quantum-traces, Definition 26.
Catalogue: qt-def-simple-curve. -/
def pt (g : ℕ) (x : ℝ) (hx : |x| ≤ 1) : ClosedSurface g :=
  Quotient.mk _ ⟨(x : ℂ), by simpa using hx⟩

/-- Distinct real points of the open disc give distinct points of `F̄_g`.
See more: hiatt-quantum-traces, Definition 26.
Catalogue: qt-def-simple-curve. -/
theorem pt_ne {g : ℕ} {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| < 1) (hxy : x ≠ y) :
    pt g x hx ≠ pt g y hy.le := fun h =>
  hxy (Complex.ofReal_injective (congrArg Subtype.val
    (eq_of_mk_eq (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hy) h)))

/-- The real point `3/4` lies in every torus with a wide hole: it is outside the hole and is not
one of the punctures `(2z)^p = 1` of its rim.
See more: hiatt-quantum-traces, Definition 26.
Catalogue: qt-def-simple-curve. -/
theorem pt_mem_torusWithWideHole (p : ℕ) [NeZero p] :
    pt 1 (3 / 4) (by norm_num [abs_le]) ∈ torusWithWideHole p := by
  rintro ⟨z, hz, hzx⟩
  obtain rfl := eq_of_mk_eq (by norm_num [Complex.norm_real]) hzx
  rcases hz with h | h
  · norm_num [Complex.norm_real] at h
  · have h' : ((((3 / 2 : ℝ)) ^ p : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; rw [← h]; norm_num
    have h2 := Complex.ofReal_injective h'
    have h3 := one_lt_pow₀ (show (1 : ℝ) < 3 / 2 by norm_num) (NeZero.ne p)
    linarith

/-- The empty combinatorial triangulation: no edge, no face.
See more: hiatt-quantum-traces, Definition 26.
Catalogue: qt-def-simple-curve. -/
def emptyTriangulation : CombinatorialTriangulation where
  Edge := Empty
  Face := Empty
  side f := f.elim
  card_side e := e.elim

/-- The empty triangulation realized on the empty space.
See more: hiatt-quantum-traces, Definition 26.
Catalogue: qt-def-simple-curve. -/
def emptyRealization : emptyTriangulation.IdealRealization Empty where
  toFun := ⟨fun x => x.1.elim, ⟨fun s _ => by
    convert isOpen_empty
    ext x
    exact x.1.elim⟩⟩
  isQuotientMap := by
    refine isQuotientMap_iff_isClosed.2 ⟨fun y => y.elim, fun s => ?_⟩
    rw [Set.eq_empty_of_isEmpty s]
    simp
  apply_eq_iff x := x.1.elim

/-- `IsSimpleCurve` evaluated on the empty space: no `α` is `λ`-simple (there is no closed curve).
See more: hiatt-quantum-traces, Definition 26.
Catalogue: qt-def-simple-curve. -/
theorem not_isSimpleCurve_empty (α : Set Empty) : ¬ emptyRealization.IsSimpleCurve α := by
  rintro ⟨⟨γ, -, -⟩, -⟩
  exact (γ 1).elim

/-- The empty space is none of Hiatt's surfaces: it is homeomorphic neither to a once-punctured
torus `F̄_1 ∖ V` with `#V = 1` nor to a torus with a wide hole and `p ≥ 1` punctures (both have a
point).
See more: hiatt-quantum-traces, Definition 26.
Catalogue: qt-def-simple-curve. -/
theorem empty_not_hiatt :
    ¬ ((∃ V : Finset (ClosedSurface 1), V.card = 1 ∧
        Nonempty (Empty ≃ₜ FiniteTypeSurface 1 V)) ∨
      ∃ (p : ℕ) (_ : NeZero p), Nonempty (Empty ≃ₜ torusWithWideHole p)) := by
  rintro (⟨V, hV, ⟨e⟩⟩ | ⟨p, _, ⟨e⟩⟩)
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hV
    have a01 := pt_ne (g := 1) (x := 0) (y := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    by_cases h0 : pt 1 0 (by norm_num) = v
    · subst h0
      exact (e.symm ⟨_, by simpa using Ne.symm a01⟩).elim
    · exact (e.symm ⟨_, by simpa using h0⟩).elim
  · exact (e.symm ⟨_, pt_mem_torusWithWideHole p⟩).elim

/-- The witness together: on the empty realization `IsSimpleCurve` is evaluated (false for every
`α`), and the empty space is none of Hiatt's surfaces.
See more: hiatt-quantum-traces, Definition 26.
Catalogue: qt-def-simple-curve. -/
theorem isSimpleCurve_empty_outside_range :
    (∀ α : Set Empty, ¬ emptyRealization.IsSimpleCurve α) ∧
      ¬ ((∃ V : Finset (ClosedSurface 1), V.card = 1 ∧
          Nonempty (Empty ≃ₜ FiniteTypeSurface 1 V)) ∨
        ∃ (p : ℕ) (_ : NeZero p), Nonempty (Empty ≃ₜ torusWithWideHole p)) :=
  ⟨not_isSimpleCurve_empty, empty_not_hiatt⟩

end SimpleCurveWidening
