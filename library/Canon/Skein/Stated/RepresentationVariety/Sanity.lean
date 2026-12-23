import Canon.Skein.Stated.RepresentationVariety
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open Set unitInterval CategoryTheory Bundle
open scoped Manifold MatrixGroups

namespace ModularGroup

variable (k : Type*) [Field k]

/-- The image of `S` in `SL₂(k)` is `[[0, -1], [1, 0]]`. -/
theorem coe_map_S : ((Matrix.SpecialLinearGroup.map (Int.castRingHom k) S : SL(2, k)) :
    Matrix (Fin 2) (Fin 2) k) = !![0, -1; 1, 0] := by
  show (Int.castRingHom k).mapMatrix (S : Matrix (Fin 2) (Fin 2) ℤ) = _
  rw [coe_S]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `[[0, -1], [1, 0]]² = -1` in `SL₂(k)`. -/
theorem map_S_mul_self : Matrix.SpecialLinearGroup.map (Int.castRingHom k) S *
    Matrix.SpecialLinearGroup.map (Int.castRingHom k) S = -1 := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, coe_map_S]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end ModularGroup

/-- A functor to `SingleObj M` sends `eqToHom` to `1`. -/
theorem CategoryTheory.Functor.map_eqToHom_singleObj {C : Type*} [Category C] {M : Type*}
    [Monoid M] (ρ : C ⥤ SingleObj M) {X Y : C} (p : X = Y) : ρ.map (eqToHom p) = (1 : M) := by
  subst p
  simp only [eqToHom_refl, Functor.map_id, SingleObj.id_as_one]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- At a boundary point, `u` and `-u` are not both inward (the range of `𝓝` is convex).
Catalogue: qt-con-full-and-half-turns-in-a-circle-fiber-lift-of-an-arc-to-the. -/
theorem ModelWithCorners.IsInwardAt.not_isInwardAt_neg {x : F} (hx : x ∈ 𝓝.boundary F) {u : E}
    (hu : 𝓝.IsInwardAt x u) : ¬ 𝓝.IsInwardAt x (-u) := by
  rintro ⟨ε', hε', h'⟩
  obtain ⟨ε, hε, h⟩ := hu
  have hs : 0 < min ε ε' / 2 := half_pos (lt_min hε hε')
  have hlt : min ε ε' / 2 < min ε ε' := half_lt_self (lt_min hε hε')
  have h1 := h _ ⟨hs, hlt.trans_le (min_le_left _ _)⟩
  have h2 := h' _ ⟨hs, hlt.trans_le (min_le_right _ _)⟩
  have := 𝓝.convex_range.interior h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (extChartAt 𝓝 x x + (min ε ε' / 2) • u) +
      (1 / 2 : ℝ) • (extChartAt 𝓝 x x + (min ε ε' / 2) • -u) = extChartAt 𝓝 x x by module] at this
  exact (𝓝.isInteriorPoint_iff_not_isBoundaryPoint x).mp this hx

/-- At the boundary point `0` of the half-plane model `𝓡∂ 1`, `e₀` points inward.
Catalogue: qt-con-full-and-half-turns-in-a-circle-fiber-lift-of-an-arc-to-the. -/
theorem isInwardAt_euclideanHalfSpace_single :
    (𝓡∂ 1).IsInwardAt (0 : EuclideanHalfSpace 1) (EuclideanSpace.single 0 1) := by
  refine ⟨1, one_pos, fun s hs => ?_⟩
  rw [extChartAt_self_apply, modelWithCornersEuclideanHalfSpace_zero,
    interior_range_modelWithCornersEuclideanHalfSpace]
  simpa using hs.1

/-- At the boundary point `0` of the half-plane model `𝓡∂ 1`, the outward `-e₀` is not inward.
Catalogue: qt-con-full-and-half-turns-in-a-circle-fiber-lift-of-an-arc-to-the. -/
theorem not_isInwardAt_euclideanHalfSpace_neg_single :
    ¬ (𝓡∂ 1).IsInwardAt (0 : EuclideanHalfSpace 1) (-EuclideanSpace.single 0 1) := by
  rintro ⟨ε, hε, h⟩
  have := interior_subset (h (ε / 2) ⟨half_pos hε, half_lt_self hε⟩)
  rw [extChartAt_self_apply, modelWithCornersEuclideanHalfSpace_zero,
    range_modelWithCornersEuclideanHalfSpace] at this
  have h0 : (0 : ℝ) ≤ -(ε / 2) := by simpa using this
  linarith

namespace ArcMarkedSurface

variable {S : ArcMarkedSurface 𝓝 F}

/-- A nonempty surface without boundary edges (`V = ∅`) has no presenting graph.
Catalogue: qt-def-presenting-graph-of-a-marked-surface. -/
theorem PresentingGraph.isEmpty_of_isEmpty_edge [Nonempty F] [IsEmpty S.Edge] :
    IsEmpty S.PresentingGraph := by
  refine ⟨fun Γ => ?_⟩
  obtain ⟨r, hr, -⟩ := Γ.retract
  rcases hr (Classical.arbitrary F) with ⟨a, -⟩ | h
  · exact isEmptyElim a
  · obtain ⟨e, -⟩ := mem_iUnion.mp h
    exact isEmptyElim (Γ.src e)

/-- `Γ` is a retract of `Σ`: a continuous `r : Σ → Γ` fixes every vertex and edge point.
Catalogue: qt-def-presenting-graph-of-a-marked-surface. -/
theorem PresentingGraph.exists_retraction (Γ : S.PresentingGraph) :
    ∃ r : C(F, F), (∀ x, r x ∈ range S.basepoint ∪ ⋃ e, range (Γ.path e)) ∧
      ∀ x ∈ range S.basepoint ∪ ⋃ e, range (Γ.path e), r x = x := by
  obtain ⟨r, hr, h⟩ := Γ.retract
  exact ⟨r, hr, fun x hx => (h.fst_eq_snd hx).symm⟩

variable [IsManifold 𝓝 1 F] (hv : ∀ a, S.edgeVelocity a ≠ 0) {ι : Type}
  (w : ι → TangentBundle.nonzero 𝓝 F)

/-- A positive half turn from `v⃗_a` passes, at time `½`, through an inward vector.
Catalogue: qt-con-full-and-half-turns-in-a-circle-fiber-lift-of-an-arc-to-the. -/
theorem IsPositiveHalfTurn.inward_half {a : S.Edge}
    {γ : @Quiver.Hom (TwistedGroupoid hv w) _ (Sum.inl (a, true)) (Sum.inl (a, false))}
    (h : IsPositiveHalfTurn hv w a true γ) :
    ∃ c : Path (tangentBasepoint hv (a, true)) (tangentBasepoint hv (a, false)),
      twistedClass hv w (Sum.inl (a, true)) (Sum.inl (a, false)) c = γ ∧
      𝓝.IsInwardAt (S.basepoint a) (c
          (⟨1 / 2, by norm_num, by norm_num⟩ : I) : TangentBundle 𝓝 F).snd := by
  obtain ⟨u, c, hu, hc, hγ⟩ := h
  refine ⟨c, hγ, ?_⟩
  have e : Real.pi * (((⟨1 / 2, by norm_num, by norm_num⟩ : I) : I) : ℝ) = Real.pi / 2 := by
    show Real.pi * (1 / 2) = Real.pi / 2
    ring
  have h1 : Real.cos (Real.pi * (((⟨1 / 2, by norm_num, by norm_num⟩ : I) : I) : ℝ)) = 0 := by rw [e, Real.cos_pi_div_two]
  have h2 : Real.sin (Real.pi * (((⟨1 / 2, by norm_num, by norm_num⟩ : I) : I) : ℝ)) = 1 := by rw [e, Real.sin_pi_div_two]
  rw [hc (⟨1 / 2, by norm_num, by norm_num⟩ : I), h1, h2, zero_smul, zero_add, one_smul]
  exact hu

/-- The two turning directions are told apart: a positive half turn at `(a, b)` passes, at time
`½`, through a vector that is inward at `v_a ∈ ∂Σ` exactly when `b` (from `v⃗_a`), and outward
(its negative inward) from `-v⃗_a`.
Catalogue: qt-con-full-and-half-turns-in-a-circle-fiber-lift-of-an-arc-to-the. -/
theorem IsPositiveHalfTurn.isInwardAt_half_iff {a : S.Edge} {b : Bool}
    {γ : @Quiver.Hom (TwistedGroupoid hv w) _ (Sum.inl (a, b)) (Sum.inl (a, !b))}
    (h : IsPositiveHalfTurn hv w a b γ) :
    ∃ c : Path (tangentBasepoint hv (a, b)) (tangentBasepoint hv (a, !b)),
      twistedClass hv w (Sum.inl (a, b)) (Sum.inl (a, !b)) c = γ ∧
      (𝓝.IsInwardAt (S.basepoint a) (c
          (⟨1 / 2, by norm_num, by norm_num⟩ : I) : TangentBundle 𝓝 F).snd ↔ b = true) := by
  obtain ⟨u, c, hu, hc, hγ⟩ := h
  refine ⟨c, hγ, ?_⟩
  have e : Real.pi * (((⟨1 / 2, by norm_num, by norm_num⟩ : I) : I) : ℝ) = Real.pi / 2 := by
    show Real.pi * (1 / 2) = Real.pi / 2
    ring
  have h1 : Real.cos (Real.pi * (((⟨1 / 2, by norm_num, by norm_num⟩ : I) : I) : ℝ)) = 0 := by rw [e, Real.cos_pi_div_two]
  have h2 : Real.sin (Real.pi * (((⟨1 / 2, by norm_num, by norm_num⟩ : I) : I) : ℝ)) = 1 := by rw [e, Real.sin_pi_div_two]
  rw [hc (⟨1 / 2, by norm_num, by norm_num⟩ : I), h1, h2, zero_smul, zero_add, one_smul]
  have hx : S.basepoint a ∈ 𝓝.boundary F := S.edge_mem a (⟨1 / 2, by norm_num, by norm_num⟩ : I)
  cases b with
  | true => exact ⟨fun _ => rfl, fun _ => hu⟩
  | false =>
    refine ⟨fun h' => absurd hu ?_, fun h' => Bool.noConfusion h'⟩
    exact h'.not_isInwardAt_neg hx

/-- An arc lift determines the arc: `α̂` projects to `α`.
Catalogue: qt-con-full-and-half-turns-in-a-circle-fiber-lift-of-an-arc-to-the. -/
theorem IsArcLift.eq_of_lift {a b : S.Edge} {β β' : @Quiver.Hom S.FundamentalGroupoid _ a b}
    {γ : @Quiver.Hom (TwistedGroupoid hv w) _ (Sum.inl (a, false)) (Sum.inl (b, true))}
    (h : IsArcLift hv w β γ) (h' : IsArcLift hv w β' γ) : β = β' := by
  obtain ⟨c, ĉ, -, -, rfl, hĉ, hγ⟩ := h
  obtain ⟨c', ĉ', -, -, rfl, hĉ', hγ'⟩ := h'
  let P : C(TangentBundle.nonzero 𝓝 F, F) :=
    ⟨fun v => (v : TangentBundle 𝓝 F).proj,
      (FiberBundle.continuous_proj E (TangentSpace 𝓝 : F → Type _)).comp continuous_subtype_val⟩
  have h1 : ĉ.Homotopic ĉ' := by
    have := hγ.trans hγ'.symm
    unfold twistedClass at this
    have := congrArg InducedCategory.Hom.hom this
    simp only [InducedCategory.homMk_hom] at this
    exact (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mp this
  have e : ∀ (d : Path (S.basepoint a) (S.basepoint b))
      (dh : Path (tangentBasepoint hv (a, false)) (tangentBasepoint hv (b, true))),
      (∀ t, (dh t : TangentBundle 𝓝 F).proj = d t) → dh.map P.continuous = d :=
    fun d dh hd => Path.ext (funext fun t => hd t)
  have H : c.Homotopic c' := by
    rw [← e c ĉ (fun t => (hĉ t).1), ← e c' ĉ' (fun t => (hĉ' t).1)]
    exact h1.map P
  unfold pathClass
  exact congrArg InducedCategory.homMk ((FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mpr H)

variable {k : Type*} [Field k]

/-- In `R^w`, every positive full turn `θ_v`, `v ∈ V̂`, acts by `-1`.
Catalogue: qt-con-glued-twisted-representation-variety-r-w-for-a-gluing-1-a1-a. -/
theorem IsPositiveFullTurn.map_eq_neg_one {ρ : TwistedGroupoid hv w ⥤ SingleObj SL(2, k)}
    (hρ : ρ ∈ twistedRepresentationVarietyWith hv w k) {a : S.Edge} {b : Bool}
    {γ : @Quiver.Hom (TwistedGroupoid hv w) _ (Sum.inl (a, b)) (Sum.inl (a, b))}
    (h : IsPositiveFullTurn hv w a b γ) : ρ.map γ = (-1 : SL(2, k)) := by
  obtain ⟨γ₁, γ₂, h₁, h₂, rfl⟩ := h
  rw [Functor.map_comp, Functor.map_comp, Functor.map_eqToHom_singleObj, hρ _ _ _ h₁,
    hρ _ _ _ h₂]
  simp only [SingleObj.comp_as_mul, one_mul]
  exact ModularGroup.map_S_mul_self k

/-- The trivial functor is not in `R^w` once a positive half turn exists.
Catalogue: qt-con-glued-twisted-representation-variety-r-w-for-a-gluing-1-a1-a. -/
theorem const_not_mem_twistedRepresentationVarietyWith {a : S.Edge} {b : Bool}
    {γ : @Quiver.Hom (TwistedGroupoid hv w) _ (Sum.inl (a, b)) (Sum.inl (a, !b))}
    (h : IsPositiveHalfTurn hv w a b γ) :
    (Functor.const (TwistedGroupoid hv w)).obj (SingleObj.star SL(2, k)) ∉
      twistedRepresentationVarietyWith hv w k := by
  intro hρ
  have := congrArg (fun g : SL(2, k) => (g : Matrix (Fin 2) (Fin 2) k) 1 0) (hρ a b γ h)
  change ((1 : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 1 0 = _ at this
  simp at this

/-- In `R^tw_SL₂(Σ)`, every positive full turn `θ_v`, `v ∈ V̂`, acts by `-1`.
Catalogue: qt-def-twisted-relative-sl2-representation-variety. -/
theorem twistedRepresentationVariety.map_fullTurn
    {ρ : TwistedGroupoid hv (Empty.elim : Empty → _) ⥤ SingleObj SL(2, k)}
    (hρ : ρ ∈ twistedRepresentationVariety hv k) {a : S.Edge} {b : Bool}
    {γ : @Quiver.Hom (TwistedGroupoid hv (Empty.elim : Empty → _)) _ (Sum.inl (a, b))
      (Sum.inl (a, b))} (h : IsPositiveFullTurn hv Empty.elim a b γ) :
    ρ.map γ = (-1 : SL(2, k)) :=
  IsPositiveFullTurn.map_eq_neg_one hv Empty.elim hρ h

/-- The trivial functor is not in `R^tw_SL₂(Σ)` once a positive half turn exists.
Catalogue: qt-def-twisted-relative-sl2-representation-variety. -/
theorem const_not_mem_twistedRepresentationVariety {a : S.Edge} {b : Bool}
    {γ : @Quiver.Hom (TwistedGroupoid hv (Empty.elim : Empty → _)) _ (Sum.inl (a, b))
      (Sum.inl (a, !b))} (h : IsPositiveHalfTurn hv Empty.elim a b γ) :
    (Functor.const _).obj (SingleObj.star SL(2, k)) ∉ twistedRepresentationVariety hv k :=
  const_not_mem_twistedRepresentationVarietyWith hv Empty.elim h

/-- In `R^tw_SL₂(Σ)`, `ρ̂ = [[0, -1], [1, 0]]` is imposed on the half turns in the positive
direction only: each constrained class at `(a, b)` turns through a vector inward at `v_a` exactly
when `b` (through inward vectors from `v⃗_a`, outward ones from `-v⃗_a`).
Catalogue: qt-def-twisted-relative-sl2-representation-variety. -/
theorem twistedRepresentationVariety.map_halfTurn
    {ρ : TwistedGroupoid hv (Empty.elim : Empty → _) ⥤ SingleObj SL(2, k)}
    (hρ : ρ ∈ twistedRepresentationVariety hv k) {a : S.Edge} {b : Bool}
    {γ : @Quiver.Hom (TwistedGroupoid hv (Empty.elim : Empty → _)) _ (Sum.inl (a, b))
      (Sum.inl (a, !b))} (h : IsPositiveHalfTurn hv Empty.elim a b γ) :
    ρ.map γ = Matrix.SpecialLinearGroup.map (Int.castRingHom k) ModularGroup.S ∧
      ∃ c : Path (tangentBasepoint hv (a, b)) (tangentBasepoint hv (a, !b)),
        twistedClass hv Empty.elim (Sum.inl (a, b)) (Sum.inl (a, !b)) c = γ ∧
        (𝓝.IsInwardAt (S.basepoint a) (c
            (⟨1 / 2, by norm_num, by norm_num⟩ : I) : TangentBundle 𝓝 F).snd ↔ b = true) :=
  ⟨hρ a b γ h, h.isInwardAt_half_iff⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
  {ρ : TwistedGroupoid hv (Empty.elim : Empty → _) ⥤ SingleObj SL(2, k)} {a b : S.Edge}
  {β : @Quiver.Hom S.FundamentalGroupoid _ a b}
  {γ : @Quiver.Hom (TwistedGroupoid hv (Empty.elim : Empty → _)) _ (Sum.inl (a, false))
    (Sum.inl (b, true))}

/-- In `R̄^tw`, `ρ̂(α̂(p))` fixes the line of `e₊` (it lies in the Borel `B⁺`).
Catalogue: qt-def-reduced-twisted-relative-sl2-representation-variety. -/
theorem reducedTwistedRepresentationVariety.mulVec_eq
    (hρ : ρ ∈ reducedTwistedRepresentationVariety hv o k)
    (hβ : S.IsCornerHolonomy o a b β) (hγ : IsArcLift hv Empty.elim β γ) :
    Matrix.mulVec ((ρ.map γ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) ![1, 0] =
      ((ρ.map γ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 0 0 • ![1, 0] := by
  have h0 := hρ.2 a b β γ hβ hγ
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]

/-- In `R̄^tw`, `[[0, -1], [1, 0]] ρ̂(α̂(p)) ∈ SL₂¹`: the untwisted reduced condition.
Catalogue: qt-def-reduced-twisted-relative-sl2-representation-variety. -/
theorem reducedTwistedRepresentationVariety.map_S_mul_mem
    (hρ : ρ ∈ reducedTwistedRepresentationVariety hv o k)
    (hβ : S.IsCornerHolonomy o a b β) (hγ : IsArcLift hv Empty.elim β γ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom k) ModularGroup.S * (ρ.map γ : SL(2, k)) ∈
      Matrix.SpecialLinearGroup.bruhatSmallCell k := by
  have h0 := hρ.2 a b β γ hβ hγ
  generalize (ρ.map γ : SL(2, k)) = g at h0 ⊢
  show ((Matrix.SpecialLinearGroup.map (Int.castRingHom k) ModularGroup.S * g : SL(2, k)) :
    Matrix (Fin 2) (Fin 2) k) 0 0 = 0
  rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_map_S]
  simp [Matrix.mul_apply, Fin.sum_univ_two, h0]

/-- Without corner arcs (no boundary puncture), `R̄^tw_SL₂(Σ) = R^tw_SL₂(Σ)`.
Catalogue: qt-def-reduced-twisted-relative-sl2-representation-variety. -/
theorem reducedTwistedRepresentationVariety_eq_of_forall_not_isCornerHolonomy
    (h : ∀ (a b : S.Edge) (β : @Quiver.Hom S.FundamentalGroupoid _ a b),
      ¬ S.IsCornerHolonomy o a b β) :
    reducedTwistedRepresentationVariety hv o k = twistedRepresentationVariety hv k :=
  Subset.antisymm (fun _ hρ => hρ.1) fun _ hρ => ⟨hρ, fun a b β _ hβ _ => (h a b β hβ).elim⟩

end ArcMarkedSurface

namespace Kauffman

open ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))

/-- Points of `X(Σ)` kill commutators: `X(Σ)` only sees the commutative `S_{+1}(Σ)`.
Catalogue: qt-def-relative-character-variety. -/
theorem relativeCharacterVariety.map_commutator {χ : StatedSkeinAlgebra S o ℂ 1 →ₗ[ℂ] ℂ}
    (hχ : χ ∈ relativeCharacterVariety S o) (x y : StatedSkeinAlgebra S o ℂ 1) :
    χ (x * y - y * x) = 0 := by
  rw [map_sub, hχ.2, hχ.2, mul_comm, sub_self]

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- `z = 1` gives every stated tangle weight `1`.
Catalogue: qt-con-the-c-a-actions-red-on-x-x-red. -/
theorem endWeight_one (L : S.StatedTangle) : endWeight S 1 L = 1 := by
  simp [endWeight]

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- The weight is multiplicative in `z`: `z ↦ ∏_v z_{a(v)}^{s(v)}` is a character of `(ℂ*)^A`.
Catalogue: qt-con-the-c-a-actions-red-on-x-x-red. -/
theorem endWeight_mul (z z' : S.Edge → ℂˣ) (L : S.StatedTangle) :
    endWeight S (z * z') L = endWeight S z L * endWeight S z' L := by
  simp only [endWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun a _ => ?_
  split_ifs <;> simp [mul_zpow]

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- With `e p` the edge carrying the end `p`, the weight is `∏_p z_{e p}^{s(p)}`.
Catalogue: qt-con-the-c-a-actions-red-on-x-x-red. -/
theorem endWeight_eq_prod (z : S.Edge → ℂˣ) (L : S.StatedTangle) (e : L.κ × Bool → S.Edge)
    (he : ∀ p, (L.arc p.1 ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond p.2 1 0,
        (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1 ∈ range (S.edge (e p))) :
    endWeight S z L = ∏ p, z (e p) ^ (L.state p.1 p.2 : ℤ) := by
  classical
  unfold endWeight
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Fintype.prod_eq_single (e p) fun a ha => if_neg fun h => ha ?_, if_pos (he p)]
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := he p
  exact congrArg Prod.fst (S.injective (ht.trans ht'.symm) : (a, t) = (e p, t'))

/-- `X(Σ)` is the set of `ℂ`-algebra characters of `S_{+1}(Σ)`.
Catalogue: qt-def-relative-character-variety. -/
theorem relativeCharacterVariety_eq_range : relativeCharacterVariety S o =
    range fun φ : StatedSkeinAlgebra S o ℂ 1 →ₐ[ℂ] ℂ => φ.toLinearMap := by
  ext χ
  constructor
  · rintro ⟨h1, hm⟩
    exact ⟨AlgHom.ofLinearMap χ h1 hm, by ext; simp⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨by simp, fun x y => by simp⟩

variable {S o}

variable (S o)

/-- Without inner punctures, `Cas = ℂ`.
Catalogue: qt-def-the-casimir-subgroups-cas-and-cas-red. -/
theorem casimirSubalgebra_eq_bot (h : S.innerPunctures = ∅) : casimirSubalgebra S o = ⊥ := by
  have : innerPunctureElements S o = ∅ := by
    ext x
    simp [innerPunctureElements, h]
  rw [casimirSubalgebra, this, Algebra.adjoin_empty]

end Kauffman

namespace RepresentationVarietySanity

open Kauffman

/-- The empty open subset of the half-plane: an empty smooth surface on `𝓡∂ 2`. -/
abbrev EmptyHalfPlane : Type := ↥(⊥ : TopologicalSpace.Opens (EuclideanHalfSpace 2))

local instance isEmpty_emptyHalfPlane : IsEmpty EmptyHalfPlane :=
  ⟨fun x => TopologicalSpace.Opens.mem_bot.mp x.2⟩

/-- The model vector space of `EmptyHalfPlane` has dimension `2`. -/
local instance fact_finrank_euclideanPlane :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

end RepresentationVarietySanity

namespace RepresentationVarietySanity

namespace Bigon

/-- The model of the square `I × I`, a surface with corners. -/
abbrev squareModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) :=
  (𝓡∂ 1).prod (𝓡∂ 1)

/-- The sides of the square used as edges: the top `t ↦ (1 - t, 1)`, the bottom `t ↦ (t, 0)`. -/
def side (b : Bool) : C(I, I × I) :=
  cond b ⟨fun t => (σ t, 1), by fun_prop⟩ ⟨fun t => (t, 0), by fun_prop⟩

/-- `0` is a boundary point of `I`. -/
theorem zero_mem_boundary : (0 : I) ∈ (𝓡∂ 1).boundary I := by
  rw [boundary_Icc]
  exact Or.inl rfl

/-- `1` is a boundary point of `I`. -/
theorem one_mem_boundary : (1 : I) ∈ (𝓡∂ 1).boundary I := by
  rw [boundary_Icc]
  exact Or.inr rfl

/-- `1/2 ∈ I`. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The retraction `(x, y) ↦ (1/2, y)` of the square onto its vertical midline. -/
def retraction : C(I × I, I × I) := ⟨fun p => (half, p.2), by fun_prop⟩

/-- `(s, (x, y)) ↦ ((1 - s) x + s/2, y)`: the straight-line deformation of `id` into the
retraction, fixing the vertical line `x = 1/2` pointwise. -/
def retractionHomotopy :
    (ContinuousMap.id (I × I)).HomotopyRel retraction {p | p.1 = half} where
  toFun q := (⟨(1 - (q.1 : ℝ)) * q.2.1 + q.1 * (1 / 2), by
      constructor <;> nlinarith [q.1.2.1, q.1.2.2, q.2.1.2.1, q.2.1.2.2]⟩, q.2.2)
  continuous_toFun := by fun_prop
  map_zero_left p := by ext <;> simp
  map_one_left p := by ext <;> simp [retraction, half]
  prop' t p hp := by
    change p.1 = half at hp
    ext
    · simp [hp, half]
      ring
    · rfl

end Bigon

/-- `SL₂(ℂ)` as a subgroup of `GL₂(ℂ)`. -/
def sl2InGL : Subgroup (GL (Fin 2) ℂ) :=
  (Matrix.SpecialLinearGroup.toGL : SL(2, ℂ) →* GL (Fin 2) ℂ).range

namespace Bigon

/-- The bigon `B`: the square `I × I` with its bottom and top sides as the two boundary edges. -/
def bigon : ArcMarkedSurface squareModel (I × I) where
  Edge := Bool
  edge := side
  injective := by
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    cases a <;> cases b <;> simp [side] at h ⊢
    all_goals exact h
  edge_mem a t := by
    rw [ModelWithCorners.boundary_prod]
    refine Or.inl ⟨trivial, ?_⟩
    cases a
    · exact zero_mem_boundary
    · exact one_mem_boundary
  finrank_eq := by simp
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The vertex `v_false` of the bigon is the midpoint `(1/2, 0)` of the bottom side. -/
theorem basepoint_false : bigon.basepoint false = (half, 0) := by
  ext <;> simp [ArcMarkedSurface.basepoint, bigon, side, half]

/-- The vertex `v_true` of the bigon is the midpoint `(1/2, 1)` of the top side. -/
theorem basepoint_true : bigon.basepoint true = (half, 1) := by
  ext <;> simp [ArcMarkedSurface.basepoint, bigon, side, half, coe_symm_eq]
  norm_num

/-- The vertical segment `t ↦ (1/2, t)` from `v_false = (1/2, 0)` to `v_true = (1/2, 1)`. -/
def verticalPath : Path (bigon.basepoint false) (bigon.basepoint true) where
  toFun t := (half, t)
  continuous_toFun := by fun_prop
  source' := basepoint_false.symm
  target' := basepoint_true.symm

/-- The vertical segment is the midline `x = 1/2` of the square. -/
theorem range_verticalPath : range verticalPath = {p : I × I | p.1 = half} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨t, ht⟩
    exact (congrArg Prod.fst ht).symm
  · rintro (rfl : x = half)
    exact ⟨y, rfl⟩

end Bigon

open Bigon in
/-- The segment graph of the bigon: vertices `V = {v_false, v_true}`, one oriented edge
`v_false → v_true`, the vertical segment; the bigon deformation retracts onto it (the source's
`|E(Γ)| = 2g - 1 + |A| + n = -1 + 2 + 0 = 1` for `g = n = 0`, `|A| = 2`).
See more: karuo-korinman-semi-weight, Definition 3.1(3).
Catalogue: qt-def-presenting-graph-of-a-marked-surface. -/
def segment_prepWitness : bigon.PresentingGraph where
  Arrow := Unit
  src _ := false
  tgt _ := true
  path _ := verticalPath
  embedded e e' s t h := by
    left
    refine ⟨Subsingleton.elim e e', ?_⟩
    exact congrArg Prod.snd h
  avoids e s a h := by
    cases a
    · exact Or.inl (congrArg Prod.snd (h.trans basepoint_false))
    · exact Or.inr (congrArg Prod.snd (h.trans basepoint_true))
  retract := by
    have hA : range bigon.basepoint ∪ ⋃ _ : Unit, range verticalPath = {p | p.1 = half} := by
      rw [iUnion_const, range_verticalPath]
      refine union_eq_right.2 ?_
      rintro _ ⟨a, rfl⟩
      cases a
      · rw [basepoint_false]; rfl
      · rw [basepoint_true]; rfl
    refine ⟨retraction, fun x => ?_, ?_⟩
    · rw [hA]
      rfl
    · rw [hA]
      exact ⟨retractionHomotopy⟩

/-- `SL₂¹ = {M = [[a, b], [c, d]] ∈ SL₂ : a = 0}` (KK Definition 3.1(4)): membership in
`bruhatSmallCell` is `a = 0`; `[[0, -1], [1, 0]]` lies in it and `1` does not.
Catalogue: qt-def-small-bruhat-cell-reduced-relative-sl2-representation-variet. -/
theorem bruhatSmallCell_agreement (k : Type*) [Field k] :
    (∀ M : SL(2, k), M ∈ Matrix.SpecialLinearGroup.bruhatSmallCell k ↔
      (M : Matrix (Fin 2) (Fin 2) k) 0 0 = 0) ∧
    Matrix.SpecialLinearGroup.map (Int.castRingHom k) ModularGroup.S ∈
      Matrix.SpecialLinearGroup.bruhatSmallCell k ∧
    (1 : SL(2, k)) ∉ Matrix.SpecialLinearGroup.bruhatSmallCell k := by
  refine ⟨fun _ => Iff.rfl, ?_, ?_⟩
  · show ((Matrix.SpecialLinearGroup.map (Int.castRingHom k) ModularGroup.S : SL(2, k)) :
      Matrix (Fin 2) (Fin 2) k) 0 0 = 0
    rw [ModularGroup.coe_map_S]
    simp
  · show ¬ ((1 : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 0 0 = 0
    simp

/-- `R̄_SL₂(Σ) = {ρ : Π₁(Σ, V) → SL₂ : ρ(α(p)) ∈ SL₂¹ for all p ∈ P^∂}` (KK Definition 3.1(4)),
the cell condition unfolded: the `(+, +)` entry of `ρ(α(p))` vanishes on every corner arc.
Catalogue: qt-def-small-bruhat-cell-reduced-relative-sl2-representation-variet. -/
theorem reducedRepresentationVariety_agreement {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} {F : Type*}
    [TopologicalSpace F] [ChartedSpace H F] (S : ArcMarkedSurface 𝓝 F)
    [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (k : Type*) [Field k]
    (ρ : S.FundamentalGroupoid ⥤ SingleObj SL(2, k)) :
    ρ ∈ S.reducedRepresentationVariety o k ↔ ∀ (a b : S.FundamentalGroupoid) (γ : a ⟶ b),
      S.IsCornerHolonomy o a b γ → ((ρ.map γ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 0 0 = 0 :=
  Iff.rfl

/-- `R_SL₂` as functors to `SL₂` viewed as a one-object category (KK Definition 3.1(2)): on a
one-object groupoid `Γ`, the functors `Γ ⥤ SL₂` are exactly the homomorphisms `Γ →* SL₂` (the
Mathlib carrier), and the gauge action `repConj g` conjugates each `ρ(γ)` by `g`.
Catalogue: qt-def-sl-2-c-representation-variety-of-a-surface. -/
theorem repConj_agreement {Γ : Type} [Group Γ] :
    Function.Bijective (SingleObj.mapHom Γ sl2InGL) ∧
      ∀ (g : sl2InGL) (ρ : Γ →* sl2InGL) (γ : Γ),
        ((SingleObj.mapHom Γ sl2InGL (Matrix.GeneralLinearGroup.repConj g ρ)).map
          (X := SingleObj.star Γ) (Y := SingleObj.star Γ) γ : sl2InGL) =
          g * ((SingleObj.mapHom Γ sl2InGL ρ).map
            (X := SingleObj.star Γ) (Y := SingleObj.star Γ) γ : sl2InGL) * g⁻¹ :=
  ⟨(SingleObj.mapHom Γ sl2InGL).bijective, fun _ _ _ => rfl⟩

end RepresentationVarietySanity

/-- `UΣ` over `ℝ`: the vector `1` at `0` lies in it and the zero vector at `0` does not, so the
set is neither `∅` nor the whole tangent bundle.
Catalogue: qt-con-full-and-half-turns-in-a-circle-fiber-lift-of-an-arc-to-the. -/
theorem tangentBundle_nonzero_test :
    (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) ∈ TangentBundle.nonzero 𝓘(ℝ, ℝ) ℝ ∧
      (⟨(0 : ℝ), (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) ∉ TangentBundle.nonzero 𝓘(ℝ, ℝ) ℝ := by
  refine ⟨?_, ?_⟩
  · show (1 : ℝ) ≠ 0
    exact one_ne_zero
  · show ¬ ((0 : ℝ) ≠ 0)
    exact not_not.mpr rfl

namespace ArcMarkedSurface

variable {S : ArcMarkedSurface 𝓝 F} [IsManifold 𝓝 1 F] (hv : ∀ a, S.edgeVelocity a ≠ 0)
  {ι : Type} (w : ι → TangentBundle.nonzero 𝓝 F)

/-- `v⃗_a ≠ -v⃗_a` in `UΣ`: the two points of `V̂` over one edge differ, so `tangentBasepoint`
is not a constant (default) choice of nonzero vector.
Catalogue: qt-con-full-and-half-turns-in-a-circle-fiber-lift-of-an-arc-to-the. -/
theorem tangentBasepoint_true_ne_false (a : S.Edge) :
    tangentBasepoint hv (a, true) ≠ tangentBasepoint hv (a, false) := by
  intro h
  have h' := congrArg (fun v : TangentBundle.nonzero 𝓝 F => ((v : TangentBundle 𝓝 F).snd : E)) h
  change S.edgeVelocity a = -S.edgeVelocity a at h'
  apply hv a
  have h2 : (2 : ℝ) • S.edgeVelocity a = 0 := by
    calc (2 : ℝ) • S.edgeVelocity a = S.edgeVelocity a + S.edgeVelocity a := two_smul _ _
      _ = S.edgeVelocity a + -S.edgeVelocity a := by rw [← h']
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `Π₁(UΣ, V̂ ∪ w(ι))` has two distinct objects `v⃗_a`, `-v⃗_a` over any edge `a`: it is neither
empty nor a single point.
Catalogue: qt-def-twisted-relative-sl2-representation-variety. -/
theorem twistedGroupoid_inl_ne (a : S.Edge) :
    (Sum.inl (a, true) : TwistedGroupoid hv w) ≠ Sum.inl (a, false) := by
  intro h
  exact absurd (congrArg Prod.snd (Sum.inl_injective (β := ι) h)) (by simp)

/-- The rotation `t ↦ cos(πt) v + sin(πt) u` in the fibre at `v_a`, `v = ±v⃗_a`, from `v` to
`-v`, given that it never vanishes. -/
def rotationPath (a : S.Edge) (b : Bool) (u : E)
    (hne : ∀ t : I, Real.cos (Real.pi * t) • cond b (S.edgeVelocity a) (-S.edgeVelocity a) +
      Real.sin (Real.pi * t) • u ≠ 0) :
    Path (tangentBasepoint hv (a, b)) (tangentBasepoint hv (a, !b)) where
  toFun t := ⟨⟨S.basepoint a, Real.cos (Real.pi * t) •
    cond b (S.edgeVelocity a) (-S.edgeVelocity a) + Real.sin (Real.pi * t) • u⟩, hne t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (FiberBundle.continuous_totalSpaceMk E (TangentSpace 𝓝) (S.basepoint a)).comp
      (by fun_prop)
  source' := by
    apply Subtype.ext
    show (⟨S.basepoint a, _⟩ : TangentBundle 𝓝 F) =
      ⟨S.basepoint a, cond b (S.edgeVelocity a) (-S.edgeVelocity a)⟩
    congr 1
    simp
    rfl
  target' := by
    apply Subtype.ext
    show (⟨S.basepoint a, _⟩ : TangentBundle 𝓝 F) =
      ⟨S.basepoint a, cond (!b) (S.edgeVelocity a) (-S.edgeVelocity a)⟩
    congr 1
    cases b <;> simp <;> rfl

omit [IsManifold 𝓝 1 F] in
/-- The rotation through `-u` from `-v` never vanishes when the one through `u` from `v` does
not. -/
theorem rotation_neg_ne_zero {a : S.Edge} {b : Bool} {u : E}
    (hne : ∀ t : I, Real.cos (Real.pi * t) • cond b (S.edgeVelocity a) (-S.edgeVelocity a) +
      Real.sin (Real.pi * t) • u ≠ 0) (t : I) :
    Real.cos (Real.pi * t) • cond (!b) (S.edgeVelocity a) (-S.edgeVelocity a) +
      Real.sin (Real.pi * t) • -u ≠ 0 := by
  intro h
  refine hne t (neg_eq_zero.mp ?_)
  rw [← h]
  cases b <;> simp only [Bool.not_true, Bool.not_false, cond_true, cond_false, smul_neg,
    neg_neg, neg_add] <;> abel

/-- Positive half turns exist whenever an inward `±u` rotates `±v⃗_a` without vanishing: the
explicit rotation class is one, so `IsPositiveHalfTurn` is not the always-false predicate.
Catalogue: qt-con-full-and-half-turns-in-a-circle-fiber-lift-of-an-arc-to-the. -/
theorem isPositiveHalfTurn_rotationPath {a : S.Edge} {b : Bool} {u : E}
    (hu : 𝓝.IsInwardAt (S.basepoint a) (cond b u (-u)))
    (hne : ∀ t : I, Real.cos (Real.pi * t) • cond b (S.edgeVelocity a) (-S.edgeVelocity a) +
      Real.sin (Real.pi * t) • u ≠ 0) :
    IsPositiveHalfTurn hv w a b
      (twistedClass hv w (Sum.inl (a, b)) (Sum.inl (a, !b)) (rotationPath hv a b u hne)) :=
  ⟨u, rotationPath hv a b u hne, hu, fun _ => rfl, rfl⟩

/-- The explicit full turn (rotation through `u` from `v`, then through `-u` from `-v`) is a
positive full turn, so `IsPositiveFullTurn` is not the always-false predicate.
Catalogue: qt-con-full-and-half-turns-in-a-circle-fiber-lift-of-an-arc-to-the. -/
theorem isPositiveFullTurn_rotationPath {a : S.Edge} {b : Bool} {u : E}
    (hu : 𝓝.IsInwardAt (S.basepoint a) (cond b u (-u)))
    (hne : ∀ t : I, Real.cos (Real.pi * t) • cond b (S.edgeVelocity a) (-S.edgeVelocity a) +
      Real.sin (Real.pi * t) • u ≠ 0) :
    IsPositiveFullTurn hv w a b
      (twistedClass hv w (Sum.inl (a, b)) (Sum.inl (a, !b)) (rotationPath hv a b u hne) ≫
        twistedClass hv w (Sum.inl (a, !b)) (Sum.inl (a, !!b))
          (rotationPath hv a (!b) (-u) (rotation_neg_ne_zero hne)) ≫
        eqToHom (by simp only [Bool.not_not])) := by
  have hu' : 𝓝.IsInwardAt (S.basepoint a) (cond (!b) (-u) (-(-u))) := by
    cases b <;> simpa using hu
  exact ⟨_, _, isPositiveHalfTurn_rotationPath hv w hu hne,
    isPositiveHalfTurn_rotationPath hv w hu' (rotation_neg_ne_zero hne), rfl⟩

variable {k : Type*} [Field k]

/-- When an inward `±u` rotates `±v⃗_a` without vanishing, the trivial functor is not in `R^w`:
the set is not `univ`.
Catalogue: qt-con-glued-twisted-representation-variety-r-w-for-a-gluing-1-a1-a. -/
theorem twistedRepVarietyWith_test {a : S.Edge} {b : Bool} {u : E}
    (hu : 𝓝.IsInwardAt (S.basepoint a) (cond b u (-u)))
    (hne : ∀ t : I, Real.cos (Real.pi * t) • cond b (S.edgeVelocity a) (-S.edgeVelocity a) +
      Real.sin (Real.pi * t) • u ≠ 0) :
    (Functor.const (TwistedGroupoid hv w)).obj (SingleObj.star SL(2, k)) ∉
      twistedRepresentationVarietyWith hv w k :=
  const_not_mem_twistedRepresentationVarietyWith hv w (isPositiveHalfTurn_rotationPath hv w hu hne)

/-- When an inward `±u` rotates `±v⃗_a` without vanishing, the trivial functor is not in
`R^tw_SL₂(Σ)`: the set is not `univ`.
Catalogue: qt-def-twisted-relative-sl2-representation-variety. -/
theorem twistedRepVariety_test {a : S.Edge} {b : Bool} {u : E}
    (hu : 𝓝.IsInwardAt (S.basepoint a) (cond b u (-u)))
    (hne : ∀ t : I, Real.cos (Real.pi * t) • cond b (S.edgeVelocity a) (-S.edgeVelocity a) +
      Real.sin (Real.pi * t) • u ≠ 0) :
    (Functor.const _).obj (SingleObj.star SL(2, k)) ∉ twistedRepresentationVariety hv k :=
  const_not_mem_twistedRepresentationVariety hv
    (isPositiveHalfTurn_rotationPath hv Empty.elim hu hne)

/-- When an inward `±u` rotates `±v⃗_a` without vanishing, the trivial functor is not in
`R̄^tw_SL₂(Σ)`: the set is not `univ`.
Catalogue: qt-def-reduced-twisted-relative-sl2-representation-variety. -/
theorem reducedTwistedRepVariety_test [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) {a : S.Edge} {b : Bool} {u : E}
    (hu : 𝓝.IsInwardAt (S.basepoint a) (cond b u (-u)))
    (hne : ∀ t : I, Real.cos (Real.pi * t) • cond b (S.edgeVelocity a) (-S.edgeVelocity a) +
      Real.sin (Real.pi * t) • u ≠ 0) :
    (Functor.const _).obj (SingleObj.star SL(2, k)) ∉ reducedTwistedRepresentationVariety hv o k :=
  fun h => twistedRepVariety_test hv hu hne h.1

end ArcMarkedSurface

namespace RepresentationVarietySanity

open ArcMarkedSurface in
/-- The edge of the bigon's segment graph is the class of the vertical segment. The bigon is
contractible, so `v_false ⟶ v_true` in `Π₁` has one element and this value coincides with any
chosen morphism.
Catalogue: qt-def-presenting-graph-of-a-marked-surface. -/
theorem edgeHom_segment_prepWitness :
    segment_prepWitness.edgeHom () = pathClass Bigon.verticalPath :=
  rfl

end RepresentationVarietySanity

end
