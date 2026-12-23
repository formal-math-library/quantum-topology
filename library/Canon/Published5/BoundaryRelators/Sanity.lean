/-
Tests for the boundary relators of stated skein theory.
-/
import Canon.Lemmas.Skein.EndHeightOrder
import Canon.Published5.BoundaryRelators
import Canon.Skein.Stated.Sanity

/-!
# Tests of the boundary relators

* The place of the boundary relators in the stated skein module: with the Kauffman bracket relators
  they are the defining relators, and they generate the kernel of the quotient map from the skein
  module of stated tangles without boundary relations.
* The sides of the pictures: in a triple the two strands end on the boundary with the state `-`
  above the state `+`, so the first two tangles of a triple cannot change places.
* The pictures in the half-plane: the exchange arc with both pairs of states, and the exchange loop,
  form a triple.  With an end of another arc between the two heights, with a further loop in the
  third tangle, or with another arc as the second tangle, they do not.
* The coefficients `q^(-1/2)` of the trivial arc and `q²` of the second tangle are the only possible
  ones, over every ring and for every parameter, and so is the coefficient `q^(-1/2)` of the third
  tangle if `q² + q⁻²` is not a zero divisor.  A trivial arc is itself a relator exactly when its
  ends have the same state.  With the Kauffman bracket relators the boundary relators give the
  fourth trivial arc the value `-q^(-5/2)`.
* A surface without boundary has no boundary relator, and neither has a manifold of another
  dimension.
-/

namespace Published5.BoundaryRelatorsSanity

open Set Skein Skein.StatedSanity
open scoped Manifold ContDiff

/-! ### The boundary relators in the stated skein module -/

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- **The defining relators.**  The defining relators of the stated skein module are the Kauffman
bracket relators at `q = r²` together with the boundary relators. -/
theorem statedSkeinRelators_eq_union :
    statedSkeinRelators o R r =
      tangleSkeinRelators o (I.boundary S) ℤˣ R (r ^ 2) ∪ boundaryRelators o R r := by
  ext x
  constructor
  · rintro (((hx | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inl ⟨T, T', h, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr (h.elim (⟨1, T, T', ·, rfl⟩) (⟨-1, T, T', ·, rfl⟩))))
    · exact Or.inr (Or.inr ⟨T₁, T₂, T₃, h, rfl⟩)
  · rintro (hx | (⟨T, T', h, rfl⟩ | ⟨ε, T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr ⟨T, T', h, rfl⟩))
    · rcases Int.units_eq_one_or ε with rfl | rfl
      · exact Or.inl (Or.inr ⟨T, T', Or.inl h, rfl⟩)
      · exact Or.inl (Or.inr ⟨T, T', Or.inr h, rfl⟩)
    · exact Or.inr ⟨T₁, T₂, T₃, h, rfl⟩

/-- **The stated skein module is the quotient by the boundary relators.**  The quotient map from the
skein module of stated tangles without boundary relations onto the stated skein module has as kernel
the submodule that the boundary relators generate. -/
theorem ker_ofTangleSkein :
    LinearMap.ker (StatedSkein.ofTangleSkein o R r) =
      Submodule.span R ((TangleSkein.relSubmodule o (I.boundary S) ℤˣ R (r ^ 2)).mkQ ''
        boundaryRelators o R r) := by
  rw [Submodule.span_image]
  refine le_antisymm (fun x hx => ?_) ?_
  · induction x using Submodule.Quotient.induction_on with | _ y =>
    have hy : y ∈ statedSkeinSubmodule o R r := (ofTangleSkein_mk_eq_zero_iff o R r y).1 hx
    rw [statedSkeinSubmodule, statedSkeinRelators_eq_union, Submodule.span_union] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨b, hb, ?_⟩
    rw [Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq, add_sub_cancel_right]
    exact ha
  · rintro _ ⟨y, hy, rfl⟩
    refine (ofTangleSkein_mk_eq_zero_iff o R r y).2 ?_
    rw [statedSkeinSubmodule, statedSkeinRelators_eq_union, Submodule.span_union]
    exact Submodule.mem_sup_right hy

omit [FiniteDimensional ℝ E] in
/-- A surface without boundary has no boundary relator. -/
theorem boundaryRelators_eq_empty_of_boundary_eq_empty (h : I.boundary S = ∅) :
    boundaryRelators o R r = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ((⟨T, T', ⟨ψ, f, hψ, -⟩, -⟩ | ⟨ε, T, T', ⟨ψ, f, hψ, -⟩, -⟩) |
    ⟨T₁, T₂, T₃, ⟨ψ, f, hψ, -⟩, -⟩) <;>
  exact not_isOrientedHalfDisc_of_boundary_eq_empty o h ψ hψ

omit [FiniteDimensional ℝ E] in
/-- The boundary relators are relations between tangles of surfaces: in any other dimension there is
none. -/
theorem boundaryRelators_eq_empty_of_finrank_ne (h : Module.finrank ℝ E ≠ 2) :
    boundaryRelators o R r = ∅ := by
  have hdisc : ∀ ψ : EuclideanHalfSpace 2 → S, ¬IsOrientedHalfDisc o ψ := by
    rintro ψ ⟨-, hψ, -⟩
    obtain ⟨A, -, -⟩ := hψ 0
    exact h (A.finrank_eq.symm.trans finrank_euclideanSpace_fin)
  refine eq_empty_of_forall_notMem ?_
  rintro x ((⟨T, T', ⟨ψ, f, hψ, -⟩, -⟩ | ⟨ε, T, T', ⟨ψ, f, hψ, -⟩, -⟩) |
    ⟨T₁, T₂, T₃, ⟨ψ, f, hψ, -⟩, -⟩) <;>
  exact hdisc ψ hψ

end Module

/-! ### The sides of the pictures -/

section Sides

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {T₁ T₂ T₃ : StatedSurfaceTangle I S}

/-- **The states of a triple.**  The first two tangles of a boundary triple have the same bands, and
there are two boundary points of these bands, not in the third tangle, the first above the second,
such that the first tangle has the state `-` at the first and `+` at the second, and the second
tangle has the state `+` at the first and `-` at the second. -/
theorem exists_ends_of_isBoundaryTriple (h : IsBoundaryTriple o T₁ T₂ T₃) :
    T₂.1.1 = T₁.1.1 ∧ ∃ p q : S × ℝ, q.2 < p.2 ∧ p ∉ T₃.1.1 ∧ q ∉ T₃.1.1 ∧
      p ∈ T₁.1.2 (-1) ∧ q ∈ T₁.1.2 1 ∧ p ∈ T₂.1.2 1 ∧ q ∈ T₂.1.2 (-1) := by
  obtain ⟨ψ, f, hψ, hf, -, h3, -, h21, -, he1, he2⟩ := h
  have hout : ∀ y ∈ standardHalfBall, y.1.1 0 = 0 → Prod.map ψ f y ∉ T₃.1.1 := by
    intro y hy h0 hy3
    obtain ⟨z, ⟨hz, -⟩, hzy⟩ := h3.subset ⟨hy3, mem_image_of_mem _ hy⟩
    have hb : ψ z.1 ∈ I.boundary S := by
      rw [show ψ z.1 = ψ y.1 from congrArg Prod.fst hzy]
      exact (hψ.2.2.2 y.1).2 h0
    exact endCap_boundary z hz ((hψ.2.2.2 z.1).1 hb)
  have hU : (hp 0 (-1) le_rfl, (1 : ℝ)) ∈ upperEnd := middle_mem_upperEnd
  have hV : (hp 0 1 le_rfl, (0 : ℝ)) ∈ lowerEnd := middle_mem_lowerEnd
  refine ⟨h21, Prod.map ψ f (hp 0 (-1) le_rfl, 1), Prod.map ψ f (hp 0 1 le_rfl, 0),
    IsHeightChange.strictMono hf one_pos, hout _ (Skein.returnArc_subset_standardHalfBall
      (ends_subset_returnArc (Or.inl hU))) hU.1, hout _ (Skein.returnArc_subset_standardHalfBall
      (ends_subset_returnArc (Or.inr hV))) hV.1, ?_, ?_, ?_, ?_⟩
  · rw [he1]
    exact Or.inl (Or.inr ⟨mem_image_of_mem _ hU, rfl⟩)
  · rw [he1]
    exact Or.inr ⟨mem_image_of_mem _ hV, rfl⟩
  · rw [he2]
    exact Or.inl (Or.inr ⟨mem_image_of_mem _ hU, rfl⟩)
  · rw [he2]
    exact Or.inr ⟨mem_image_of_mem _ hV, rfl⟩

/-- **The order of the heights in a triple.**  In the first tangle of a boundary triple every point
with the state `-` that is not a point of the third tangle lies above every point with the state `+`
that is not a point of the third tangle. -/
theorem snd_lt_of_isBoundaryTriple (h : IsBoundaryTriple o T₁ T₂ T₃) {p q : S × ℝ}
    (hp : p ∈ T₁.1.2 (-1)) (hp3 : p ∉ T₃.1.1) (hq : q ∈ T₁.1.2 1) (hq3 : q ∉ T₃.1.1) :
    q.2 < p.2 := by
  obtain ⟨ψ, f, -, hf, -, -, -, -, -, he, -⟩ := h
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rw [he] at hp hq
  obtain ⟨x, hx, rfl⟩ : p ∈ Prod.map ψ f '' upperEnd := by
    rcases hp with (hp | hp) | hp
    · exact absurd (T₃.ends_subset_bands _ hp) hp3
    · exact hp.1
    · exact absurd hp.2 hne.symm
  obtain ⟨y, hy, rfl⟩ : q ∈ Prod.map ψ f '' lowerEnd := by
    rcases hq with (hq | hq) | hq
    · exact absurd (T₃.ends_subset_bands _ hq) hq3
    · exact absurd hq.2 hne
    · exact hq.1
  exact IsHeightChange.strictMono hf (lowerEnd_below_upperEnd x y hx hy)

/-- **A triple cannot be read the other way round.**  If `T₁`, `T₂`, `T₃` is a boundary triple, then
`T₂`, `T₁`, `T₃` is not one: the state `-` is on the higher end of `T₁`, and on the lower end of
`T₂`. -/
theorem not_isBoundaryTriple_swap (h : IsBoundaryTriple o T₁ T₂ T₃) :
    ¬ IsBoundaryTriple o T₂ T₁ T₃ := by
  obtain ⟨-, p, q, hqp, hp3, hq3, -, -, hp, hq⟩ := exists_ends_of_isBoundaryTriple h
  exact fun h' => lt_asymm hqp (snd_lt_of_isBoundaryTriple h' hq hq3 hp hp3)

end Sides

/-! ### The half-plane -/

section HalfPlane

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **A boundary triple.**  In the thickened half-plane the exchange arc, which ends on the boundary
in two ends one above the other, with the state `-` on the higher and `+` on the lower end, the same
arc with the two states exchanged, and the exchange loop, which has no end, form a boundary triple;
with the first two tangles in the other order they do not. -/
theorem isBoundaryTriple_exchangeArc :
    IsBoundaryTriple halfPlaneOrientation (exchangeArc (-1) 1) (exchangeArc 1 (-1))
        (exchangeLoop ℤˣ) ∧
      ¬ IsBoundaryTriple halfPlaneOrientation (exchangeArc 1 (-1)) (exchangeArc (-1) 1)
        (exchangeLoop ℤˣ) :=
  ⟨Skein.isStateExchange_exchangeArc (-1) 1,
    not_isBoundaryTriple_swap (Skein.isStateExchange_exchangeArc (-1) 1)⟩

/-- **Nothing stands between the two ends.**  Next to an arc one of whose ends lies, in height,
between the two ends of the exchange arc, the exchange arc with both pairs of states and the
exchange loop do not form a boundary triple. -/
theorem not_isBoundaryTriple_exchangeFarTangle :
    ¬ IsBoundaryTriple halfPlaneOrientation (exchangeFarTangle (-1) 1 1 (-1))
      (exchangeFarTangle 1 (-1) 1 (-1)) (loopFarTangle 1 (-1)) :=
  not_isStateExchange_exchangeFarTangle.1

/-- **The tangles agree elsewhere.**  If the exchange loop is given a further loop, outside the
half-disc or inside it, or if the second tangle is replaced by the standard trivial arc with the
same ends and the same states, the three tangles do not form a boundary triple. -/
theorem not_isBoundaryTriple_of_other :
    ¬ IsBoundaryTriple halfPlaneOrientation (exchangeArc (-1) 1) (exchangeArc 1 (-1))
        (loopWithHighLoop ℤˣ) ∧
      ¬ IsBoundaryTriple halfPlaneOrientation (exchangeArc (-1) 1) (exchangeArc 1 (-1))
        (loopWithRibbonLoop ℤˣ) ∧
      ¬ IsBoundaryTriple halfPlaneOrientation (exchangeArc (-1) 1) (returnTangle 1 (-1))
        (exchangeLoop ℤˣ) :=
  ⟨not_isStateExchange_extraLoop.1, not_isStateExchange_extraLoop.2.1,
    not_isStateExchange_other_bands.1⟩

/-- A boundary relator of the half-plane is zero in its stated skein module. -/
theorem mkQ_eq_zero_of_mem
    {x : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ →₀ R}
    (hx : x ∈ boundaryRelators halfPlaneOrientation R r) :
    (statedSkeinSubmodule halfPlaneOrientation R r).mkQ x = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  rw [statedSkeinRelators_eq_union]
  exact Or.inr hx

/-- **The value of a trivial arc.**  Over every ring and for every parameter, the trivial arc of the
half-plane with the state `+` on its higher and the state `-` on its lower end, minus `c` times the
empty tangle, is a boundary relator exactly when `c` is `q^(-1/2) = r⁻¹`. -/
theorem returnTangle_sub_smul_mem_iff (c : R) :
    Finsupp.single (Quot.mk _ (returnTangle (1 : ℤˣ) (-1))) (1 : R) -
        c • Finsupp.single (Quot.mk _ (emptyHalfPlaneTangle ℤˣ)) 1 ∈
      boundaryRelators halfPlaneOrientation R r ↔ c = ((r⁻¹ : Rˣ) : R) := by
  constructor
  · intro h
    have h1 : StatedSkein.mk halfPlaneOrientation R r (returnTangle 1 (-1)) -
        c • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) = 0 :=
      mkQ_eq_zero_of_mem R r h
    rw [mk_returnTangle_pos_neg, ← sub_smul, smul_mk_empty_halfPlane_eq_zero_iff] at h1
    exact (sub_eq_zero.1 h1).symm
  · rintro rfl
    exact Or.inl (Or.inl ⟨_, _, Skein.isTrivialArcUnion_returnTangle 1 (-1), rfl⟩)

/-- **Trivial arcs with equal states.**  Over a ring that is not zero, the trivial arc of the
half-plane is itself a boundary relator exactly when its two ends have the same state. -/
theorem single_returnTangle_mem_iff [Nontrivial R] (μ ν : ℤˣ) :
    Finsupp.single (Quot.mk _ (returnTangle μ ν)) (1 : R) ∈
      boundaryRelators halfPlaneOrientation R r ↔ μ = ν := by
  constructor
  · intro h
    have h1 : StatedSkein.mk halfPlaneOrientation R r (returnTangle μ ν) = 0 :=
      mkQ_eq_zero_of_mem R r h
    by_contra hne
    rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
    · exact hne rfl
    · rw [mk_returnTangle_pos_neg, smul_mk_empty_halfPlane_eq_zero_iff] at h1
      exact (r⁻¹).ne_zero h1
    · rw [mk_returnTangle_neg_pos, neg_eq_zero, smul_mk_empty_halfPlane_eq_zero_iff] at h1
      exact ((r ^ 5)⁻¹).ne_zero h1
    · exact hne rfl
  · rintro rfl
    exact Or.inl (Or.inr ⟨μ, _, _, Skein.isTrivialArcUnion_returnTangle μ μ, rfl⟩)

/-- **The coefficient of the second tangle.**  Over every ring and for every parameter, the exchange
arc of the half-plane with the state `-` on the higher and `+` on the lower end, minus `c` times the
exchange arc with the two states exchanged, minus `q^(-1/2)` times the exchange loop, is a boundary
relator exactly when `c` is `q² = r⁴`. -/
theorem exchangeArc_sub_smul_mem_iff (c : R) :
    Finsupp.single (Quot.mk _ (exchangeArc (-1 : ℤˣ) 1)) (1 : R) -
        c • Finsupp.single (Quot.mk _ (exchangeArc (1 : ℤˣ) (-1))) 1 -
        ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ (exchangeLoop ℤˣ)) 1 ∈
      boundaryRelators halfPlaneOrientation R r ↔ c = ((r ^ 4 : Rˣ) : R) := by
  constructor
  · intro h
    have h1 : StatedSkein.mk halfPlaneOrientation R r (exchangeArc (-1) 1) -
        c • StatedSkein.mk halfPlaneOrientation R r (exchangeArc 1 (-1)) -
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (exchangeLoop ℤˣ) = 0 :=
      mkQ_eq_zero_of_mem R r h
    rw [mk_exchangeArc, sub_sub, add_sub_add_right_eq_sub, ← sub_smul,
      mk_eq_of_isotopic _ R r (isotopic_exchangeArc_returnTangle 1 (-1)), mk_returnTangle_pos_neg,
      smul_smul, smul_mk_empty_halfPlane_eq_zero_iff] at h1
    exact (sub_eq_zero.1 ((r⁻¹).isUnit.mul_left_eq_zero.1 h1)).symm
  · rintro rfl
    exact Or.inr ⟨_, _, _, Skein.isStateExchange_exchangeArc (-1) 1, rfl⟩

/-- **The coefficient of the third tangle.**  If `q² + q⁻²` is not a zero divisor, the exchange arc
of the half-plane with the state `-` on the higher and `+` on the lower end, minus `q²` times the
exchange arc with the two states exchanged, minus `c` times the exchange loop, is a boundary relator
exactly when `c` is `q^(-1/2) = r⁻¹`. -/
theorem exchangeArc_sub_sub_smul_mem_iff
    (hq : ((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
      (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R) ∈ nonZeroDivisors R) (c : R) :
    Finsupp.single (Quot.mk _ (exchangeArc (-1 : ℤˣ) 1)) (1 : R) -
        ((r ^ 4 : Rˣ) : R) • Finsupp.single (Quot.mk _ (exchangeArc (1 : ℤˣ) (-1))) 1 -
        c • Finsupp.single (Quot.mk _ (exchangeLoop ℤˣ)) 1 ∈
      boundaryRelators halfPlaneOrientation R r ↔ c = ((r⁻¹ : Rˣ) : R) := by
  constructor
  · intro h
    have h1 : StatedSkein.mk halfPlaneOrientation R r (exchangeArc (-1) 1) -
        ((r ^ 4 : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (exchangeArc 1 (-1)) -
        c • StatedSkein.mk halfPlaneOrientation R r (exchangeLoop ℤˣ) = 0 :=
      mkQ_eq_zero_of_mem R r h
    rw [mk_exchangeArc, add_sub_cancel_left, ← sub_smul, mk_exchangeLoop, smul_neg, neg_eq_zero,
      smul_smul, smul_mk_empty_halfPlane_eq_zero_iff] at h1
    exact (sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff hq).1 h1)).symm
  · rintro rfl
    exact Or.inr ⟨_, _, _, Skein.isStateExchange_exchangeArc (-1) 1, rfl⟩

/-- **The fourth trivial arc.**  The Kauffman bracket relators and the boundary relators generate
the value `-q^(-5/2) = -r⁻⁵` of the trivial arc of the half-plane with the state `-` on its higher
and the state `+` on its lower end, and no other value: this arc minus `c` times the empty tangle is
a combination of them exactly when `c = -r⁻⁵`. -/
theorem returnTangle_neg_pos_sub_smul_mem_span_iff (c : R) :
    Finsupp.single (Quot.mk _ (returnTangle (-1 : ℤˣ) 1)) (1 : R) -
        c • Finsupp.single (Quot.mk _ (emptyHalfPlaneTangle ℤˣ)) 1 ∈
      Submodule.span R (tangleSkeinRelators halfPlaneOrientation _ ℤˣ R (r ^ 2) ∪
        boundaryRelators halfPlaneOrientation R r) ↔ c = -(((r ^ 5)⁻¹ : Rˣ) : R) := by
  rw [← statedSkeinRelators_eq_union]
  have h : (Finsupp.single (Quot.mk _ (returnTangle (-1 : ℤˣ) 1)) (1 : R) -
        c • Finsupp.single (Quot.mk _ (emptyHalfPlaneTangle ℤˣ)) 1 ∈
      statedSkeinSubmodule halfPlaneOrientation R r) ↔
      StatedSkein.mk halfPlaneOrientation R r (returnTangle (-1) 1) -
        c • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).symm
  refine h.trans ?_
  rw [mk_returnTangle_neg_pos, ← neg_smul, ← sub_smul, smul_mk_empty_halfPlane_eq_zero_iff,
    sub_eq_zero, eq_comm]

end HalfPlane

end Published5.BoundaryRelatorsSanity
