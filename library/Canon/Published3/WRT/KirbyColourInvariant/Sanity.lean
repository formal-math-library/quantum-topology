import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Links3.WRT.KirbyColourValue
import Canon.Lemmas.QuantumInvariant.ColourModule
import Canon.Lemmas.QuantumInvariant.FirstKirbyMove
import Canon.Published3.WRT.KirbyColour.Sanity
import Canon.Published3.WRT.KirbyColourInvariant

/-!
# Tests for the invariant of 3-manifolds of a Kirby colour

* Values: a framed link has exactly one value for each Kirby colour.  It is `1` on the empty link
  and on the unknots with the framings `1` and `-1`, and it is not changed by the two Kirby moves.
* Example: a Kirby colour of `sl₂` at `exp (π i / 6)`, where the unknots with the framings `0`, `4`
  and `-4` have the values `8`, `1 - i` and `1 + i`.  These are the invariants of `S¹ × S²` and of
  the two orientations of the lens space `L(4, 1)`.
* The 3-sphere has the invariant `1` for every Kirby colour.  A manifold with an invariant is
  compact and connected.
* For the colour `Ω(ζ)` of Habiro and Lê it is the invariant `WRT.Lie.IsValue`.
-/

namespace Published3

namespace WRT

namespace Lie

open scoped Manifold ContDiff
open Metric QuantumGroup QuantumGroup.CartanDatum QuantumInvariant QuantumInvariant.IsLinkValue
open _root_.WRT.Lie (ratParam IsStrongKirbyColor IsStrongKirbyLevel IsColourModule)

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}
  {Ω : (I → ℤ) → RatFunc ℂ}

section Link

variable {m m' : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'} {z z' : ℂ}

/-- Property.  A framed link has at most one value. -/
theorem isKirbyColourValue_unique (h : IsKirbyColourValue C ζ Ω L z)
    (h' : IsKirbyColourValue C ζ Ω L z') : z = z' := by
  obtain ⟨-, x, a, b, hx, ha, hb, rfl⟩ := h
  obtain ⟨-, x', a', b', hx', ha', hb', rfl⟩ := h'
  rw [hx.unique hx', ha.unique ha', hb.unique hb']

/-- The values of the unknots with the framings `1` and `-1`. -/
private theorem exists_unknot (hΩ : IsKirbyColour C ζ Ω) (ε : ℤˣ) : ∃ a : ℂ, a ≠ 0 ∧
    IsColouredValue C ζ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => (ε : ℤ)⟩ (fun _ => Ω) a := by
  obtain ⟨a, ha⟩ := exists_isColouredValue (L := ⟨Knot.unknot.toSphere, fun _ : Fin 1 => (ε : ℤ)⟩)
    hΩ.1.1.1 hΩ.1.2.1.isUnit.ne_zero fun _ => hΩ.1.2.2.1
  exact ⟨a, fun h => hΩ.2 ε (h ▸ ha), ha⟩

/-- Property.  For a Kirby colour every framed link has a value. -/
theorem exists_isKirbyColourValue (hΩ : IsKirbyColour C ζ Ω) :
    ∃ z, IsKirbyColourValue C ζ Ω L z := by
  obtain ⟨a, -, ha⟩ := exists_unknot hΩ 1
  obtain ⟨b, -, hb⟩ := exists_unknot hΩ (-1)
  obtain ⟨x, hx⟩ := exists_isColouredValue (L := L) hΩ.1.1.1 ha.1 fun _ => hΩ.1.2.2.1
  exact ⟨_, hΩ, x, a, b, hx, ha, hb, rfl⟩

/-- Value.  The empty link has the value `1`. -/
theorem isKirbyColourValue_empty_iff (hΩ : IsKirbyColour C ζ Ω)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} :
    IsKirbyColourValue C ζ Ω L z ↔ z = 1 := by
  suffices h : IsKirbyColourValue C ζ Ω L 1 from
    ⟨fun hz => isKirbyColourValue_unique hz h, fun hz => hz ▸ h⟩
  obtain ⟨a, -, ha⟩ := exists_unknot hΩ 1
  obtain ⟨b, -, hb⟩ := exists_unknot hΩ (-1)
  refine ⟨hΩ, 1, a, b, ?_, ha, hb, ?_⟩
  · rw [Subsingleton.elim (fun _ : Fin 0 => Ω) fun _ => Pi.single 0 1,
      isColouredValue_trivial_iff hΩ.1.1.1 ha.1]
  · rw [Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty, pow_zero, pow_zero, one_mul,
      div_one]

/-- Value.  **The normalisation.**  The unknots with the framings `1` and `-1` have the value
`1`. -/
theorem isKirbyColourValue_unknot_iff (hΩ : IsKirbyColour C ζ Ω) (ε : ℤˣ) :
    IsKirbyColourValue C ζ Ω ⟨Knot.unknot.toSphere, fun _ : Fin 1 => (ε : ℤ)⟩ z ↔ z = 1 := by
  suffices h : IsKirbyColourValue C ζ Ω ⟨Knot.unknot.toSphere, fun _ : Fin 1 => (ε : ℤ)⟩ 1 from
    ⟨fun hz => isKirbyColourValue_unique hz h, fun hz => hz ▸ h⟩
  obtain ⟨a, ha0, ha⟩ := exists_unknot hΩ 1
  obtain ⟨b, hb0, hb⟩ := exists_unknot hΩ (-1)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨hΩ, a, a, b, ha, ha, hb, ?_⟩
    rw [(inertia_linkingMatrix_unknot _).1, (inertia_linkingMatrix_unknot _).2]
    simp [ha0]
  · refine ⟨hΩ, b, a, b, hb, ha, hb, ?_⟩
    rw [(inertia_linkingMatrix_unknot _).1, (inertia_linkingMatrix_unknot _).2]
    simp [hb0]

/-- Property.  **The second Kirby move.**  Isotopies of framed links without orientation and handle
slides do not change the value. -/
theorem IsKirbyColourValue.of_isHandleSlide (h : IsKirbyColourValue C ζ Ω L z)
    (hL : L.IsotopicB L' ∨ Kirby.IsHandleSlide L L') : IsKirbyColourValue C ζ Ω L' z := by
  obtain ⟨hΩ, x, a, b, hx, ha, hb, rfl⟩ := h
  obtain ⟨x', hx'⟩ := exists_isColouredValue (L := L') hΩ.1.1.1 ha.1 fun _ => hΩ.1.2.2.1
  refine ⟨hΩ, x', a, b, hx', ha, hb, ?_⟩
  rw [hΩ.1.2.2.2 _ _ _ _ _ _ hL hx hx']
  rcases hL with hL | hL
  · rw [hL.posInertia_linkingMatrix_eq, hL.negInertia_linkingMatrix_eq]
  · rw [hL.posInertia_linkingMatrix_eq, hL.negInertia_linkingMatrix_eq]

/-- Property.  **The first Kirby move.**  An unknot with the framing `1` or `-1` that is not linked
with the other components does not change the value: it is the closure of a crossing on two new
strands of the braid word of the link. -/
theorem IsKirbyColourValue.of_addKink (h : IsKirbyColourValue C ζ Ω L z) {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} {b : Bool} {e : Fin m → ReshetikhinTuraev.Component w}
    {e' : Fin m' → ReshetikhinTuraev.Component (ReshetikhinTuraev.addKink w b)}
    (hw : Braid.IsFramedClosure w L e)
    (hw' : Braid.IsFramedClosure (ReshetikhinTuraev.addKink w b) L' e') :
    IsKirbyColourValue C ζ Ω L' z := by
  obtain ⟨hΩ, x, p, q, hx, hp, hq, rfl⟩ := h
  obtain ⟨hC, -, hc, -⟩ := hΩ.1
  obtain ⟨N, ρ, col, w₀, hρ, hw₀, hcol⟩ := IsColour.exists_isHighestWeightSum hc hC.1
  have hv := fun {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w} =>
      isColouredValue_of_isFramedClosure (L := L) (w := w) (e := e) hρ hw₀ hcol hx.1 hc
  have hmul : IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω
        ([(0, b)] : List (Fin (2 - 1) × Bool)) ≠ 0 →
      IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω
          (ReshetikhinTuraev.addKink w b) =
        IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w *
          IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω
            ([(0, b)] : List (Fin (2 - 1) × Bool)) := fun h0 => by
    unfold IsStrongKirbyColor.value at h0 ⊢
    rw [braidValue_addKink]
    exact RatFunc.eval_mul_of_eval_ne_zero _ h0
  have hU := hv (Braid.isFramedClosure_singleton_unknot b)
  refine ⟨hΩ, _, p, q, hv hw', hp, hq, ?_⟩
  rw [← hw.posInertia_linkingMatrix, ← hw.negInertia_linkingMatrix, ← hw'.posInertia_linkingMatrix,
    ← hw'.negInertia_linkingMatrix, ReshetikhinTuraev.posInertia_linkingMatrix_addKink,
    ReshetikhinTuraev.negInertia_linkingMatrix_addKink, hx.unique (hv hw)]
  cases b
  · have hq0 : q ≠ 0 := fun h => hΩ.2 (-1) (h ▸ hq)
    rw [hmul (hU.unique hq ▸ hq0), hU.unique hq, if_neg Bool.false_ne_true,
      if_neg Bool.false_ne_true, add_zero, pow_succ]
    field_simp
  · have hp0 : p ≠ 0 := fun h => hΩ.2 1 (h ▸ hp)
    rw [hmul (hU.unique hp ▸ hp0), hU.unique hp, if_pos rfl, if_pos rfl, add_zero, pow_succ]
    field_simp

/-- Example.  At the root of unity `exp (π i / 6)` the algebra `sl₂` has a Kirby colour for which
the unknots with the framings `0`, `4` and `-4` have the values `8`, `1 - i` and `1 + i`. -/
theorem exists_isKirbyColourValue_sl2 : ∃ (ζ : ℂ) (Ω : (Fin 1 → ℤ) → RatFunc ℂ),
    IsKirbyColourValue (typeA 1) ζ Ω ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 0⟩ 8 ∧
      IsKirbyColourValue (typeA 1) ζ Ω ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 4⟩
        (1 - Complex.I) ∧
      IsKirbyColourValue (typeA 1) ζ Ω ⟨Knot.unknot.toSphere, fun _ : Fin 1 => -4⟩
        (1 + Complex.I) := by
  obtain ⟨ζ, Ω, hΩ, h⟩ := exists_isKirbyColour_sl2
  have h4 : Complex.I ^ (4 : ℤ) = 1 := Complex.I_pow_four
  have hI := Complex.I_sq
  refine ⟨ζ, Ω, ⟨hΩ, _, _, _, h 0, h 1, h (-1), ?_⟩, ⟨hΩ, _, _, _, h 4, h 1, h (-1), ?_⟩,
    hΩ, _, _, _, h (-4), h 1, h (-1), ?_⟩
  · rw [(inertia_linkingMatrix_unknot _).1, (inertia_linkingMatrix_unknot _).2]
    norm_num
  · rw [(inertia_linkingMatrix_unknot _).1, (inertia_linkingMatrix_unknot _).2, h4, zpow_one]
    have h0 : 1 + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
    norm_num
    field_simp
    linear_combination -4 * hI
  · rw [(inertia_linkingMatrix_unknot _).1, (inertia_linkingMatrix_unknot _).2, zpow_neg, h4,
      zpow_neg_one, Complex.inv_I]
    have h0 : 1 - Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
    norm_num
    rw [← sub_eq_add_neg]
    field_simp
    linear_combination -4 * hI

/-- Non-example.  The module `V_1` of `sl₂` is no Kirby colour at `-1`, and gives no values. -/
theorem not_isKirbyColourValue_sl2_neg_one :
    ¬ IsKirbyColourValue (typeA 1) (-1) (Pi.single (fun _ => 1) 1) L z := fun h =>
  not_isHandleSlideColour_sl2_neg_one h.1.1

end Link

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {z : ℂ}

/-- Value.  The 3-sphere has the invariant `1`, for every Kirby colour. -/
theorem isKirbyColourInvariant_sphere (hΩ : IsKirbyColour C ζ Ω) :
    IsKirbyColourInvariant C ζ Ω (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 :=
  ⟨1, _, Surgery.Unknot.greatCircle_eq_unknot_toSphere ▸ Kirby.isSurgery_greatCircle_one,
    (isKirbyColourValue_unknot_iff hΩ 1).2 rfl⟩

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Example.  For a Kirby colour of `sl₂` at `exp (π i / 6)` the product `S¹ × S²` has the invariant
`8`, and the lens space `L(4, 1)` has the invariants `1 + i` and `1 - i` with its two
orientations. -/
theorem exists_isKirbyColourInvariant_sl2 (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (ζ : ℂ) (Ω : (Fin 1 → ℤ) → RatFunc ℂ),
      IsKirbyColourInvariant (typeA 1) ζ Ω (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o 8 ∧
        IsKirbyColourInvariant (typeA 1) ζ Ω
          (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
          (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) (1 + Complex.I) ∧
        IsKirbyColourInvariant (typeA 1) ζ Ω
          (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
          (-Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) (1 - Complex.I) := by
  obtain ⟨ζ, Ω, h0, h4, h4'⟩ := exists_isKirbyColourValue_sl2
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere] at h0 h4 h4'
  exact ⟨ζ, Ω, ⟨1, _, Kirby.isSurgery_greatCircle_zero o, h0⟩,
    ⟨1, _, Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens, h4'⟩,
    1, _, Kirby.SurgerySanity.isSurgery_greatCircle_four_lens_neg, h4⟩

/-- Property.  A manifold with an invariant is compact, connected and of dimension 3. -/
theorem IsKirbyColourInvariant.compactSpace_connectedSpace [IsManifold J 1 M]
    {o : Manifold.Orientation J M} (h : IsKirbyColourInvariant C ζ Ω M o z) :
    CompactSpace M ∧ ConnectedSpace M ∧ Module.finrank ℝ E = 3 := by
  obtain ⟨m, L, hL, -⟩ := h
  exact ⟨hL.compactSpace, hL.connectedSpace, hL.finrank_eq⟩

/-- Property.  Diffeomorphisms that keep the orientation keep the invariant. -/
theorem IsKirbyColourInvariant.of_diffeomorphic [IsManifold J ∞ M]
    {o : Manifold.Orientation J M} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold J ∞ M'] {o' : Manifold.Orientation J M'}
    (h : IsKirbyColourInvariant C ζ Ω M o z) (hd : o.Diffeomorphic o') :
    IsKirbyColourInvariant C ζ Ω M' o' z := by
  obtain ⟨m, L, hL, hz⟩ := h
  exact ⟨m, L, hL.of_diffeomorphic hd, hz⟩

/-- Property.  **The invariant of Habiro and Lê.**  For their colour `Ω(ζ)` at a strong Kirby level
`ζ` this is the invariant of the library. -/
theorem isValue_iff_isKirbyColourInvariant {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} :
    _root_.WRT.Lie.IsValue C ζ M o z ↔ IsStrongKirbyLevel C ζ ∧
      IsKirbyColourInvariant C ζ (IsStrongKirbyLevel.kirbyColor C ζ ρ col) M o z := by
  have hΩ : IsStrongKirbyLevel C ζ →
      IsStrongKirbyColor C ζ (IsStrongKirbyLevel.kirbyColor C ζ ρ col) := by
    rintro ⟨N', ρ', col', w₀', hρ', h⟩
    rwa [← hρ'.kirbyColor_eq hρ]
  have hcol : Function.support (IsStrongKirbyLevel.kirbyColor C ζ ρ col) ⊆ Set.range col :=
    fun μ hμ => hρ.2.2 (by_contra fun h => hμ (if_neg h))
  have hv := fun (h : IsStrongKirbyLevel C ζ) {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w} =>
      isColouredValue_of_isFramedClosure (L := L) (w := w) (e := e) hρ.1 hρ.2.1 hcol
        (hΩ h).2.1.isUnit.ne_zero (hΩ h).2.2.1
  have key : ∀ (h : IsStrongKirbyLevel C ζ) {m n : ℕ}
      {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w},
      Braid.IsFramedClosure w L e →
        IsKirbyColourValue C ζ (IsStrongKirbyLevel.kirbyColor C ζ ρ col) L
          (_root_.WRT.Lie.IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w) :=
    fun h m n L w e hw => by
      refine ⟨isKirbyColour_of_isStrongKirbyColor (hΩ h), _, _, _, hv h hw,
        hv h (Braid.isFramedClosure_singleton_unknot true),
        hv h (Braid.isFramedClosure_singleton_unknot false), ?_⟩
      rw [← hw.posInertia_linkingMatrix, ← hw.negInertia_linkingMatrix]
      rfl
  constructor
  · rintro ⟨h, N', ρ', col', w₀', n, w, hρ', ⟨m, L, e, hw, hL⟩, rfl⟩
    exact ⟨h, m, L, hL, hρ'.surgeryValue_eq hρ w ▸ key h hw⟩
  · rintro ⟨h, m, L, hL, hz⟩
    obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
    exact ⟨h, N, ρ, col, w₀, n, w, hρ, ⟨m, L, e, hw, hL⟩, isKirbyColourValue_unique hz (key h hw)⟩

end Manifold

end

end Lie

end WRT

end Published3
