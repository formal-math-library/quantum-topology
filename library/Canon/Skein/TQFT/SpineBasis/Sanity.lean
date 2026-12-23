import Canon.DGGPR.SpineHandlebody.Sanity
import Canon.Lemmas.CGP.TorusBase
import Canon.Lemmas.DGGPR.SpineCurve
import Canon.Lemmas.FurtherTheory.HandlebodySpine.CoreMeridian
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Canon.Skein.TQFT.SpineBasis

/-!
# Tests for the shift `ε` of the degree `d` colourings and for regular spines

The shift `ε = parityShift r` is `0` for odd `r` and `1` for even `r`. In a degree `d` colouring
it separates the colours of the two pieces of an edge that meet where an edge coloured by `V_0`
is attached, so it has to be an admissible sum at a vertex, an element of
`H_r = {-(r - 1), -(r - 3), …, r - 1}` (`weightSetH r`). The tests compute the values at
`r = 3, 5, 6, 10`, which are odd or twice an odd number as in the source, and at `r = 4`, which
the source excludes, and prove that the shift is the least non-negative element of `H_r`, which
determines it, that it has the parity of `r - 1`, the degree of `V_0`, that `(1 + ε) r' = r` for
the integer `r' = rPrime r` of the source, and that it has period two in `r`.

For regular spines: the core of the solid torus is one exactly for the classes whose value on the
boundary of a disc is not in `ℤ/2ℤ`, so for some classes and not for others.  The ball with the
empty graph, with one vertex or with a diameter, and the empty manifold have none.  Each edge of a
spine has one value.
-/

namespace QuantumSl2.SpineBasisSanity

/-- Value. At the odd `r = 3` the shift is `0`. -/
theorem parityShift_three : parityShift 3 = 0 := by decide

/-- Value. At `r = 6`, twice an odd number, the shift is `1`. -/
theorem parityShift_six : parityShift 6 = 1 := by decide

/-- Value. Two more cases of the source: `0` at the odd `r = 5` and `1` at `r = 10`, twice an odd
number. -/
theorem parityShift_five_ten : parityShift 5 = 0 ∧ parityShift 10 = 1 := by decide

/-- Value. The source takes `r` odd or twice an odd number; the same rule is applied to every
natural number, so that at `r = 4` the shift is `1`. -/
theorem parityShift_four : parityShift 4 = 1 := by decide

/-- Non-example. The two values are not interchanged: the shift is not `1` at `r = 3`, where
`1` is no element of `H_3 = {-2, 0, 2}`, and not `0` at `r = 6`, where `0` is no element of
`H_6 = {-5, -3, -1, 1, 3, 5}`. -/
theorem parityShift_three_ne_one_and_six_ne_zero :
    parityShift 3 ≠ 1 ∧ (1 : ℤ) ∉ weightSetH 3 ∧ parityShift 6 ≠ 0 ∧ (0 : ℤ) ∉ weightSetH 6 := by
  decide

/-- Property. For `r ≥ 1` the shift is the least non-negative element of `H_r`: it is a sum that
the colourings allow at a vertex, and the smallest such sum that is not negative. This
determines the shift. -/
theorem isLeast_parityShift {r : ℕ} (hr : 0 < r) :
    IsLeast {h : ℤ | h ∈ weightSetH r ∧ 0 ≤ h} (parityShift r) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [weightSetH, Finset.mem_image, Finset.mem_range, parityShift]
    split_ifs with h
    · exact ⟨(r - 1) / 2, by omega, by omega⟩
    · exact ⟨r / 2, by omega, by omega⟩
  · unfold parityShift
    split_ifs <;> omega
  · rintro h ⟨hh, h0⟩
    simp only [weightSetH, Finset.mem_image, Finset.mem_range] at hh
    obtain ⟨j, -, rfl⟩ := hh
    unfold parityShift
    split_ifs <;> omega

/-- Property. An integer that is the least non-negative element of `H_r` is the shift. -/
theorem eq_parityShift_of_isLeast {r : ℕ} (hr : 0 < r) {e : ℤ}
    (he : IsLeast {h : ℤ | h ∈ weightSetH r ∧ 0 ≤ h} e) : e = parityShift r :=
  he.unique (isLeast_parityShift hr)

/-- Property. The shift has the parity of `r - 1`, the degree of the module `V_0`: the
difference is even. -/
theorem even_parityShift_sub (r : ℕ) : Even (parityShift r - ((r : ℤ) - 1)) := by
  rw [Int.even_iff]
  unfold parityShift
  split_ifs <;> omega

/-- Property. With the integer `r'` of the source, which is `r` for odd `r` and `r / 2` for even
`r`, the shift satisfies `(1 + ε) r' = r`. -/
theorem rPrime_mul_parityShift_add_one (r : ℕ) : (rPrime r : ℤ) * (parityShift r + 1) = r := by
  unfold rPrime parityShift
  split_ifs with h
  · simp
  · push_cast
    omega

/-- Property. The shift depends on the parity of `r` alone, and consecutive values of `r` have
the two different shifts. -/
theorem parityShift_add_two (r : ℕ) :
    parityShift (r + 2) = parityShift r ∧ parityShift r + parityShift (r + 1) = 1 := by
  unfold parityShift
  split_ifs <;> omega

end QuantumSl2.SpineBasisSanity

namespace RibbonSpine.Sanity

open AlgebraicTopology BordismB CategoryTheory DGGPR FurtherTheory.SolidTorus MonoidalCategory
  RibbonGraphB Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coefficients `ℂ/2ℤ`. -/
abbrev Coeff : Type := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)

/-- Example and non-example. The core of the solid torus, a circle without vertices, is a regular
spine exactly for the classes whose value on the boundary of a disc of the solid torus is not in
`ℤ/2ℤ`. -/
theorem isRegular_solidTorus_iff (X : C) (n : ℤ)
    (w : singularCohomologyB ℤ flatTorusExtended.surface.carrier Coeff 1) :
    IsRegular (solidTorus X n).graph w ↔
      singularCohomologyB.evalLoop ℤ Coeff (FundamentalGroup.circleLoop rim) w ∉
        range fun k : ℤ => ((k : ℂ) : Coeff) := by
  have hG : (solidTorus X n).graph.IsSpine := ⟨fun c => c.elim0, exists_homeomorph_compl X n⟩
  constructor
  · rintro ⟨-, -, -, -, h⟩
    obtain ⟨μ, hμ, -⟩ := exists_isMeridian_core X
    obtain ⟨r, -, hr⟩ := hG.exists_retraction rfl (figure_core X n)
    obtain ⟨ν, hμν, hν⟩ := hr μ
    have hval := evalLoop_eq_of_homotopic (homotopic_rim_of_isMeridian (γ := r.comp μ) hμ hμν hν) w
    exact fun hw => h (core X) _ μ ν (r.comp μ) (figure_core X n) hμ hμν hν
      (mem_of_eq_of_mem hval hw)
  · refine fun h => ⟨CGP.connectedSpace_flatTorus, rfl, hG, fun c => c.elim0,
      fun T e μ ν γ hT hμ hμν hν hw => h ?_⟩
    obtain rfl := InManifold.ext_figure (hT.trans (figure_core X n).symm)
    exact mem_of_eq_of_mem
      (evalLoop_eq_of_homotopic (homotopic_rim_of_isMeridian (γ := γ) hμ hμν hν) w).symm hw

/-- The class of `1/2` is not in `ℤ/2ℤ`. -/
theorem half_notMem : ((1 / 2 : ℂ) : Coeff) ∉ range fun k : ℤ => ((k : ℂ) : Coeff) := by
  rintro ⟨n, hn⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hn)
  have h2 : ((4 * k + 2 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    rw [zsmul_eq_mul] at hk
    push_cast
    linear_combination 2 * hk
  have h3 := Int.cast_injective (α := ℂ) h2
  omega

/-- Example. The core of the solid torus is a regular spine for some class. -/
theorem exists_isRegular (X : C) (n : ℤ) : ∃ w, IsRegular (solidTorus X n).graph w := by
  obtain ⟨w, hw⟩ := exists_evalLoop_rim_eq ((1 / 2 : ℂ) : Coeff)
  exact ⟨w, (isRegular_solidTorus_iff X n w).2 (hw ▸ half_notMem)⟩

/-- Non-example. It is not regular for a class with the value `1` on its meridian, which is in
`ℤ/2ℤ` and not zero. -/
theorem exists_not_isRegular (X : C) (n : ℤ) :
    ∃ w : singularCohomologyB ℤ flatTorusExtended.surface.carrier Coeff 1,
      singularCohomologyB.evalLoop ℤ Coeff (FundamentalGroup.circleLoop rim) w ≠ 0 ∧
        ¬ IsRegular (solidTorus X n).graph w := by
  obtain ⟨w, hw⟩ := exists_evalLoop_rim_eq ((1 : ℂ) : Coeff)
  refine ⟨w, fun h => ?_, fun h => (isRegular_solidTorus_iff X n w).1 h ⟨1, by simp [hw]⟩⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    ((QuotientAddGroup.eq_zero_iff (1 : ℂ)).1 (hw.symm.trans h))
  have h2 : ((k * 2 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    rw [zsmul_eq_mul] at hk
    push_cast
    exact hk
  have h3 := Int.cast_injective (α := ℂ) h2
  omega

/-- Non-example. The empty graph in the ball has no edge and is regular for no class: it is no
spine. -/
theorem not_isRegular_emptyBall (B : CGP.UnitBall.Model) (n : ℤ) (w) :
    ¬ IsRegular (DecoratedCobordism.plain (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := sphereSurface C) rfl rfl B.W n).graph w :=
  fun h => SpineHandlebodyTest.not_isSpine_emptyBall B n h.2.2.1

/-- Non-example. A vertex without edges is a spine of the ball and regular for no class: it is not
trivalent. -/
theorem not_isRegular_ballCoupon (B : CGP.UnitBall.Model) (f : 𝟙_ C ⟶ 𝟙_ C) (n : ℤ) (w) :
    ¬ IsRegular (ballCoupon B f n).graph w :=
  fun h => by
    have h3 : 0 = 3 := h.2.2.2.1 (0 : Fin 1)
    omega

/-- Non-example. The diameter is a spine of the ball over the sphere with two marked points and
regular for no class. -/
theorem not_isRegular_ballDiameter (B : CGP.UnitBall.Model) (r : ℕ) [NeZero r] (n : ℤ) (w) :
    ¬ IsRegular (ballDiameter B r n).graph w := fun h => by
  have h1 := pt_image_marks_ballSurface (r := r)
  rw [h.2.1, image_empty] at h1
  exact (insert_nonempty _ _).ne_empty h1.symm

/-- Non-example. The empty manifold has no regular spine. -/
theorem not_isRegular_empty (n : ℤ) (w) :
    ¬ IsRegular (DecoratedCobordism.empty (C := C) n).graph w :=
  fun h => h.1.toNonempty.elim (isEmptyElim (α := ExtendedSurface.empty.surface.carrier))

variable {S : DecoratedSurface C} {H : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
  {G : CobordismGraph (S := DecoratedSurface.empty) (S' := S) H}
  {w : singularCohomologyB ℤ S.surface.carrier Coeff 1}

/-- A regular spine is one ribbon graph of the manifold. -/
theorem existsUnique_graph (h : IsRegular G w) :
    ∃! T : InManifold C H.orientation, T.figure = G.figure :=
  (DecoratedCobordismTest.existsUnique_hasClosedGraph rfl h.2.1 ⟨H, G, 0⟩).2

/-- Every edge of a regular spine has a value: it has a meridian, and every closed curve in the
complement of the graph is freely homotopic to one on the surface. -/
theorem exists_curve (h : IsRegular G w) {T : InManifold C H.orientation} (hT : T.figure = G.figure)
    {e : Set H.carrier} {X : C} (he : T.IsEdge e X) :
    ∃ (μ ν : C(Circle, ↥(T.support)ᶜ)) (γ : C(Circle, S.surface.carrier)), T.IsMeridian e μ ∧
      μ.Homotopic ν ∧ ∀ z, (ν z : H.carrier) = H.outEnd (γ z) := by
  obtain ⟨μ, hμ⟩ := he.exists_isMeridian
  obtain ⟨r, -, hr⟩ := h.2.2.1.exists_retraction h.2.1 hT
  obtain ⟨ν, hν, hν'⟩ := hr μ
  exact ⟨μ, ν, r.comp μ, hμ, hν, hν'⟩

/-- The value of an edge does not depend on the meridian nor on the curve of the surface. -/
theorem evalLoop_eq (hG : G.IsSpine) (hS : S.marks = ∅) {T : InManifold C H.orientation}
    (hT : T.figure = G.figure) {e : Set H.carrier} {μ ν μ' ν' : C(Circle, ↥(T.support)ᶜ)}
    {γ γ' : C(Circle, S.surface.carrier)} (hμ : T.IsMeridian e μ) (hμν : μ.Homotopic ν)
    (hν : ∀ z, (ν z : H.carrier) = H.outEnd (γ z)) (hμ' : T.IsMeridian e μ')
    (hμν' : μ'.Homotopic ν') (hν' : ∀ z, (ν' z : H.carrier) = H.outEnd (γ' z))
    (w : singularCohomologyB ℤ S.surface.carrier Coeff 1) :
    singularCohomologyB.evalLoop ℤ Coeff (FundamentalGroup.circleLoop γ) w =
      singularCohomologyB.evalLoop ℤ Coeff (FundamentalGroup.circleLoop γ') w := by
  obtain ⟨r, hr, -⟩ := hG.exists_retraction hS hT
  obtain rfl : r.comp ν = γ := ContinuousMap.ext fun z => hr _ _ (hν z)
  obtain rfl : r.comp ν' = γ' := ContinuousMap.ext fun z => hr _ _ (hν' z)
  exact evalLoop_eq_of_homotopic ((ContinuousMap.Homotopic.refl r).comp
    (hμν.symm.trans ((Checks.RibbonGraph.homotopic_of_isMeridian hμ hμ').trans hμν'))) w

end RibbonSpine.Sanity
