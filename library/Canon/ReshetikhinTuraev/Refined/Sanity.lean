/-
Tests for the refinements of the Reshetikhin–Turaev invariant.
-/
import Canon.ReshetikhinTuraev.Refined
import Canon.ReshetikhinTuraev.Refined.Witnesses
import Canon.Kirby.SurgeryMeridian.Sanity
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.ReshetikhinTuraev.CyclicHopf
import Canon.Lemmas.ReshetikhinTuraev.NormalisedEvaluation
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Manifold.SpinStructure.Sanity
import Canon.ReshetikhinTuraev.Invariant.Sanity
import Canon.TensorCat.Conformed.Sanity
import Canon.TensorCat.SpinRefinable.Sanity

/-!
# Tests for the refined surgery values

* The parts of the various degrees add up to the Kirby colour, for closed braids and for links;
  with one degree there is nothing but the sum over all colours, and a degree that no colour has
  gives `0`.
* The unknots with framings `1` and `-1` have the evaluations `Δ₊` and `Δ₋` by which the values
  are divided.  With `D = 1` the refined values are the quotients by the unknots; for
  `Δ₊ Δ₋ = D² ≠ 0` they are Turaev's, and with one degree the unrefined invariant.
* The 3-sphere, presented by the empty link, has the values `D⁻¹` and, divided by the unknots,
  `1`, for every structure and class.
* In the semion category over the field with `17` elements, with `D = 6`, the two normalisations
  give the unknots with framings `1` and `-1` the values `3` and `1` of the empty link.
* With colours of one parity a component of the other parity gives `0`; for the trivial class
  the degree of every meridian is `1`.
* In graded vector spaces a framed knot coloured by a part of the Kirby colour gives the sum of
  the powers of the twists.  For the toric code graded by the fermion the parts give `2` and `2`
  at framing `0`, and `0` and `2` at framing `1`, so the spin structure of the 3-sphere keeps its
  value `1` there.  For the toric code of `ℤ/4` with its degrees in `ℤ/4` only the degree `2`
  survives on the unknot with framing `1`, as for `Spin_4` structures of the 3-sphere.
* On the Hopf link the colours of charge `a` and `b` of the semion category, graded by the
  charge, give `(-1) ^ (a * b)`: the degree of each component restricts its own colour.
* The lens space `L(4, 1)` has exactly two spin structures.  For the spin refinable category of
  `ℤ/4` with twists `1, 2, -1, 2` over the field with `17` elements they get the values `2` and
  `-2`, which add up to the stabilised value `0`.  It has the stabilised semion value `5`; for
  the toric code graded by the boson its trivial class has the value `1 / 2`.
* For the category of `ℤ/8` with twists `3 ^ (a * a)`, graded by parity with a boson, the trivial
  and the other class of the lens space have the values `14 / D` and `5 / D`.
* With one even colour the spin structure of the 3-sphere gets the value `0` from its
  characteristic sublink, though every unrefined value is `1`.
* A value lies only on a manifold obtained by surgery: Euclidean space has none.
-/

namespace ReshetikhinTuraev.RefinedSanity

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat braidClosureValue
open scoped Manifold ContDiff
open Metric

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)

section Sums

variable {J : Type*} [Fintype J] (V : J → C) [HasBiproduct V] {n : ℕ}
  (w : List (Fin (n - 1) × Bool))

/-- The parts of all degrees add up to the Kirby colour, component by component. -/
theorem sum_gradedKirbySum {G : Type*} [Fintype G] (deg : J → G) :
    ∑ d : Component w → G, gradedKirbySum k θ V deg w d = kirbySum k θ V w := by
  classical
  unfold gradedKirbySum kirbySum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Finset.sum_eq_single fun c => deg (col c), if_pos fun _ => rfl]
  · intro d _ hd
    exact if_neg fun h => hd (funext fun c => (h c).symm)
  · simp

/-- With one degree the sum is over all colours. -/
theorem gradedKirbySum_unit :
    gradedKirbySum k θ V (fun _ => ()) w (fun _ => ()) = kirbySum k θ V w :=
  Finset.sum_congr rfl fun _ _ => if_pos fun _ => rfl

/-- A degree that no colour has gives `0`. -/
theorem gradedKirbySum_eq_zero {G : Type*} (deg : J → G) (d : Component w → G)
    (c : Component w) (h : ∀ a, deg a ≠ d c) : gradedKirbySum k θ V deg w d = 0 :=
  Finset.sum_eq_zero fun col _ => if_neg fun hd => h (col c) (hd c)

/-- The sum depends on the degrees only through which colours have the degree of each component. -/
theorem gradedKirbySum_congr {G G' : Type*} (deg : J → G) (deg' : J → G') (d : Component w → G)
    (d' : Component w → G') (h : ∀ a c, deg a = d c ↔ deg' a = d' c) :
    gradedKirbySum k θ V deg w d = gradedKirbySum k θ V deg' w d' := by
  classical
  refine Finset.sum_congr rfl fun col _ => if_congr ?_ rfl rfl
  exact forall_congr' fun c => h (col c) c

end Sums

/-- The evaluation of a link with no components is `1`. -/
theorem isGradedEvaluation_empty [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    {G : Type*} (deg : SimpleClass C → G)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (d : Fin 0 → G) :
    IsGradedEvaluation k θ deg L d 1 := by
  have hE : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
    ⟨fun c => by obtain ⟨a, -⟩ := Component.mk_surjective _ c; exact a.elim0⟩
  refine ⟨0, [], fun i => i.elim0, fun c => isEmptyElim c, Braid.isFramedClosure_nil_zero _ _,
    fun i => i.elim0, ‹_›, ‹_›, ?_⟩
  rw [← kirbySum_nil_zero θ (fun a : SimpleClass C => a.out) k hθ h1]
  exact (Finset.sum_congr rfl fun col _ => if_pos fun c => isEmptyElim c).symm

/-- The evaluation of a link with no components has no value other than `1`. -/
theorem eq_one_of_isGradedEvaluation_empty (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) {G : Type*}
    (deg : SimpleClass C → G)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (d : Fin 0 → G)
    (F : k) (h : IsGradedEvaluation k θ deg L d F) : F = 1 := by
  obtain ⟨n, w, e, d', ⟨f, L₀, hc, -⟩, -, _, _, rfl⟩ := h
  obtain rfl : n = 0 := by
    by_contra hn
    exact (hc.1 ⟨0, Nat.pos_of_ne_zero hn⟩).exists.choose.elim0
  obtain rfl : w = [] := by
    rcases w with _ | ⟨a, _⟩
    · rfl
    · exact a.1.elim0
  rw [← kirbySum_nil_zero θ (fun a : SimpleClass C => a.out) k hθ h1]
  have hE : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
    ⟨fun c => by obtain ⟨a, -⟩ := Component.mk_surjective _ c; exact a.elim0⟩
  exact Finset.sum_congr rfl fun col _ => if_pos fun c => isEmptyElim c

/-- So a link with no components does not evaluate to `0`. -/
theorem not_isGradedEvaluation_empty_zero (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) {G : Type*}
    (deg : SimpleClass C → G)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (d : Fin 0 → G) : ¬ IsGradedEvaluation k θ deg L d 0 := fun h =>
  zero_ne_one (eq_one_of_isGradedEvaluation_empty θ hθ h1 deg L d 0 h)

/-- When all colours have one parity `ε`, the other part `ω_(-ε)` of the Kirby colour is the
empty sum, so a link with a component of the other parity evaluates to nothing but `0`. -/
theorem evaluation_eq_zero_of_constant_parity (ε : ℤˣ) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {d : Fin m → ℤˣ}
    (hd : ∃ i, d i = -ε) {F : k}
    (h : IsGradedEvaluation k θ (fun _ : SimpleClass C => ε) L d F) : F = 0 := by
  obtain ⟨i, hi⟩ := hd
  obtain ⟨n, w, e, d', -, hd', _, _, rfl⟩ := h
  refine Finset.sum_eq_zero fun col _ => if_neg fun hcol => ?_
  have h' : ε = -ε := (hcol (e i)).trans ((hd' i).trans hi)
  rcases Int.units_eq_one_or ε with rfl | rfl <;> exact absurd h' (by decide)

section Empty

variable (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)

/-- On a link with no components the scalar `D` divides. -/
theorem normalisedEvaluation_empty (D F : k) : normalisedEvaluation k θ D L F = D⁻¹ * F := by
  simp [normalisedEvaluation, stabilisedEvaluation, Matrix.posInertia_of_isEmpty,
    Matrix.negInertia_of_isEmpty, mul_comm]

/-- On a link with no components the normalisation by the unknots changes nothing. -/
theorem stabilisedEvaluation_empty (F : k) : stabilisedEvaluation k θ L F = F := by
  simp [stabilisedEvaluation, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]

end Empty

/-- The unknots of the normalisation: coloured by the Kirby colour, the unknots with framings `1`
and `-1` evaluate to `Δ₊` and `Δ₋`. -/
theorem isGradedEvaluation_unknot_gaussSum [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (h : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsGradedEvaluation k θ (fun _ => ())
        (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ => ()) (gaussSum k θ 1) ∧
      IsGradedEvaluation k θ (fun _ => ())
        (⟨Knot.unknot.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ => ()) (gaussSum k θ (-1)) := by
  obtain ⟨h1, h2, -⟩ := ConformedSanity.gaussSum_eq_kirbySum k θ h hsplit
  exact ⟨⟨2, _, _, fun _ => (), Braid.isFramedClosure_pos_kink, fun _ => rfl, inferInstance,
      inferInstance, h1.trans (gradedKirbySum_unit θ _ _).symm⟩,
    ⟨2, _, _, fun _ => (), Braid.isFramedClosure_neg_kink, fun _ => rfl, inferInstance,
      inferInstance, h2.trans (gradedKirbySum_unit θ _ _).symm⟩⟩

/-- The parts of all degrees of a framed link add up to its evaluation by the Kirby colour. -/
theorem exists_sum_isGradedEvaluation [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] {G : Type*} [Fintype G]
    (deg : SimpleClass C → G) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ F : (Fin m → G) → k, (∀ d, IsGradedEvaluation k θ deg L d (F d)) ∧
      IsGradedEvaluation k θ (fun _ => ()) L (fun _ => ()) (∑ d, F d) := by
  obtain ⟨n, w, e, he⟩ := L.exists_isFramedClosure
  let E := Equiv.ofBijective e he.bijective
  refine ⟨fun d => gradedKirbySum k θ (fun a : SimpleClass C => a.out) deg w (d ∘ E.symm),
    fun d => ⟨n, w, e, _, he, fun i => congrArg d (E.symm_apply_apply i), inferInstance,
      inferInstance, rfl⟩, n, w, e, fun _ => (), he, fun _ => rfl, inferInstance, inferInstance,
    ?_⟩
  rw [gradedKirbySum_unit, ← sum_gradedKirbySum θ _ w deg]
  exact Fintype.sum_equiv (Equiv.arrowCongr E (Equiv.refl G)) _ _ fun d => rfl

section Passages

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {G : Type*} [CommGroup G] {c : G}
  (deg : SimpleClass C → G) (z : k)

/-- The refined value of a generalised spin structure at `D = 1` is the quotient of the coloured
evaluation by those of the unknots, for every `(G, c)`, so for every even `d`. -/
theorem isSpinRefinedValue_one_iff [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
    (σ : Manifold.GeneralisedSpinStructure o p₀ c) :
    IsSpinRefinedValue k θ deg 1 σ z ↔ IsStabilisedSpinValue k θ deg σ z := by
  simp only [IsSpinRefinedValue, IsStabilisedSpinValue, normalisedEvaluation_one]

/-- The refined value of a cohomology class at `D = 1` is the quotient of the coloured evaluation
by those of the unknots. -/
theorem isCohomologyRefinedValue_one_iff {x₀ : M} (h : FundamentalGroup M x₀ →* G) :
    IsCohomologyRefinedValue k θ deg 1 o h z ↔
      ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → G) (F : k),
        Kirby.IsSurgeryExterior L T M o g ∧ (∀ i, Kirby.IsMeridianClassValue h g T i (d i)) ∧
          IsGradedEvaluation k θ deg L d F ∧
          z = F / (gaussSum k θ 1 ^
                ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
              gaussSum k θ (-1) ^
                ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) := by
  simp only [IsCohomologyRefinedValue, normalisedEvaluation_one, stabilisedEvaluation]

/-- For `Δ₊ Δ₋ = D² ≠ 0` both refined values are in Turaev's normalisation. -/
theorem refinedValues_iff_turaev [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
    (σ : Manifold.GeneralisedSpinStructure o p₀ c) {x₀ : M} (h : FundamentalGroup M x₀ →* G)
    (D : k) (hD : D ≠ 0) (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = D ^ 2) :
    (IsSpinRefinedValue k θ deg D σ z ↔
      ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → G) (F : k),
        Kirby.IsSurgeryExterior L T M o g ∧ (∀ i, σ.IsMeridianValue g T i (d i)) ∧
          IsGradedEvaluation k θ deg L d F ∧
          z = gaussSum k θ (-1) ^
              ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature *
            D ^ (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature -
              (m : ℤ) - 1) * F) ∧
    (IsCohomologyRefinedValue k θ deg D o h z ↔
      ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (d : Fin m → G) (F : k),
        Kirby.IsSurgeryExterior L T M o g ∧ (∀ i, Kirby.IsMeridianClassValue h g T i (d i)) ∧
          IsGradedEvaluation k θ deg L d F ∧
          z = gaussSum k θ (-1) ^
              ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature *
            D ^ (-((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature -
              (m : ℤ) - 1) * F) := by
  constructor <;>
    simp only [IsSpinRefinedValue, IsCohomologyRefinedValue,
      normalisedEvaluation_eq_gaussSum_zpow θ _ D _ hD hΔ]

/-- A refined value of a generalised spin structure is `D ^ (-ν - 1)` times a value normalised by
the two unknots, `ν` a natural number. -/
theorem exists_isStabilisedSpinValue_of_isSpinRefinedValue [ConnectedSpace M]
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.GeneralisedSpinStructure o p₀ c) (D : k)
    (hz : IsSpinRefinedValue k θ deg D σ z) :
    ∃ (ν : ℕ) (w : k), IsStabilisedSpinValue k θ deg σ w ∧ z = w * D ^ (-(ν : ℤ) - 1) := by
  obtain ⟨m, L, T, g, d, F, hT, hd, hF, rfl⟩ := hz
  have hle := Matrix.posInertia_add_negInertia_le
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ))
  rw [Fintype.card_fin] at hle
  refine ⟨m - (((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia +
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia), _,
    ⟨m, L, T, g, d, F, hT, hd, hF, rfl⟩, ?_⟩
  unfold normalisedEvaluation
  congr 2
  omega

end Passages

/-- With one degree the normalised evaluations of the presentations of a manifold are exactly the
surgery values of the unrefined invariant. -/
theorem isSurgeryValue_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} (hθ : IsPremodular k θ) (D z : k) (hD : D ≠ 0)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = D ^ 2) :
    IsInvariant.IsSurgeryValue k θ D M o z ↔
      ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (F : k), Kirby.IsSurgery L M o ∧ IsGradedEvaluation k θ (fun _ => ()) L (fun _ => ()) F ∧
          z = normalisedEvaluation k θ D L F := by
  have key : ∀ [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out] {n m : ℕ}
      {w : List (Fin (n - 1) × Bool)}
      {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {e : Fin m → Component w}, Braid.IsFramedClosure w L e →
        braidClosureValue k θ D w = normalisedEvaluation k θ D L
          (kirbySum k θ (fun a : SimpleClass C => a.out) w) := by
    intro _ _ n m w L e he
    have hm : Fintype.card (Component w) = m := by
      rw [← Fintype.card_congr (Equiv.ofBijective e he.bijective), Fintype.card_fin]
    have hg : gaussSumInv k θ (fun a : SimpleClass C => a.out) = gaussSum k θ (-1) := by
      rw [hθ.gaussSum_eq, gaussSumAux, finsum_eq_sum_of_fintype]
      simp [gaussSumInv]
    rw [normalisedEvaluation_eq_gaussSum_zpow θ L D _ hD hΔ]
    unfold braidClosureValue ofFamily signature
    rw [hm, hg, Matrix.signature, Matrix.signature, he.posInertia_linkingMatrix,
      he.negInertia_linkingMatrix]
  constructor
  · rintro ⟨n, w, ⟨m, L, e, he, hs⟩, hfin, hb, rfl⟩
    exact ⟨m, L, _, hs, ⟨n, w, e, fun _ => (), he, fun _ => rfl, hfin, hb,
      (gradedKirbySum_unit θ _ w).symm⟩, key he⟩
  · rintro ⟨m, L, F, hs, ⟨n, w, e, d', he, -, hfin, hb, hF⟩, rfl⟩
    obtain rfl : d' = fun _ => () := rfl
    rw [gradedKirbySum_unit] at hF
    exact ⟨n, w, ⟨m, L, e, he, hs⟩, hfin, hb, by rw [hF, key he]⟩

/-- With one degree the refined values of the one class are exactly the surgery values of the
unrefined invariant, in the normalisation of Turaev. -/
theorem isCohomologyRefinedValue_unit_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} (hθ : IsPremodular k θ) (D z : k) (hD : D ≠ 0)
    (hΔ : gaussSum k θ 1 * gaussSum k θ (-1) = D ^ 2) :
    IsCohomologyRefinedValue k θ (fun _ => (1 : PUnit.{1})) D o
        (1 : FundamentalGroup M x₀ →* PUnit.{1}) z ↔
      IsInvariant.IsSurgeryValue k θ D M o z := by
  rw [isSurgeryValue_iff θ hθ D z hD hΔ]
  constructor
  · rintro ⟨m, L, T, g, d, F, hT, -, hF, rfl⟩
    exact ⟨m, L, F,
      Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.2
        ⟨inferInstance, T, g, hT⟩,
      hF, rfl⟩
  · rintro ⟨m, L, F, hs, hF, rfl⟩
    obtain ⟨-, T, g, hT⟩ :=
      Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.1 hs
    refine ⟨m, L, T, g, fun _ => 1, F, hT, fun i => ?_, hF, rfl⟩
    obtain ⟨a, ha⟩ := Kirby.SurgeryMeridianSanity.exists_isMeridianClassValue
      (1 : FundamentalGroup M x₀ →* PUnit.{1}) T hT.2.2.1.continuousOn i
    exact Subsingleton.elim a 1 ▸ ha

section Sphere

variable [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out]

/-- Example.  Every class of the 3-sphere has the value `D⁻¹`. -/
theorem isCohomologyRefinedValue_sphere (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) {G : Type*}
    [CommGroup G] (deg : SimpleClass C → G) (D : k)
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →* G) :
    IsCohomologyRefinedValue k θ deg D (Manifold.sphereOrientation 3) h D⁻¹ := by
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩
  obtain ⟨T, g, hT⟩ := Kirby.SurgeryMeridianSanity.exists_isSurgeryExterior_sphere L
  exact ⟨0, L, T, g, fun i => i.elim0, 1, hT, fun i => i.elim0,
    isGradedEvaluation_empty θ hθ h1 deg L _, by rw [normalisedEvaluation_empty, mul_one]⟩

/-- Example.  The structure of the 3-sphere has the value `D⁻¹`. -/
theorem isSpinRefinedValue_sphere [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) {G : Type*} [CommGroup G] (deg : SimpleClass C → G)
    (D : k) {c : G} {p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)}
    (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ c) :
    IsSpinRefinedValue k θ deg D σ D⁻¹ := by
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩
  obtain ⟨T, g, hT⟩ := Kirby.SurgeryMeridianSanity.exists_isSurgeryExterior_sphere L
  exact ⟨0, L, T, g, fun i => i.elim0, 1, hT, fun i => i.elim0,
    isGradedEvaluation_empty θ hθ h1 deg L _, by rw [normalisedEvaluation_empty, mul_one]⟩

/-- Example.  The spin structure of the 3-sphere has the stabilised value `1`. -/
theorem isStabilisedSpinValue_sphere [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) (deg : SimpleClass C → ℤˣ)
    {p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)}
    (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀) :
    IsStabilisedSpinValue k θ deg σ 1 := by
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩
  obtain ⟨T, g, hT⟩ := Kirby.SurgeryMeridianSanity.exists_isSurgeryExterior_sphere L
  exact ⟨0, L, T, g, fun i => i.elim0, 1, hT, fun i => i.elim0,
    isGradedEvaluation_empty θ hθ h1 deg L _, (stabilisedEvaluation_empty θ L 1).symm⟩

/-- Example.  The 3-sphere has the stabilised value `1`, where Turaev's invariant is `D⁻¹`. -/
theorem isStabilisedValue_sphere (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    IsStabilisedValue k θ (Manifold.sphereOrientation 3) 1 := by
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩
  exact ⟨0, L, 1, Kirby.isSurgery_sphere_of_fin_zero L,
    isGradedEvaluation_empty θ hθ h1 _ L _, (stabilisedEvaluation_empty θ L 1).symm⟩

end Sphere

section Semion

open groupCohomology.mulAbelianCocycles₃

attribute [local instance] fact_prime_seventeen

theorem gaussSum_semion : gaussSum (ZMod 17) (VecG.twist (cyclic (n := 2)
      (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide))) 1 = 5 ∧
    gaussSum (ZMod 17) (VecG.twist (cyclic (n := 2)
      (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide))) (-1) = 14 := by
  constructor <;> rw [VecG.gaussSum_twist] <;> simp [← Units.val_inv_eq_inv_val] <;> decide

theorem linkingMatrix_circle (n : ℤ) (i j : Fin 1) :
    (Knot.unlink 1).toSphere.linkingMatrix (fun _ => n) i j = n :=
  if_pos (Subsingleton.elim i j)

/-- Value.  The unknot with framing `1`, whose evaluation is `1 + i = 5`, has the value `D⁻¹ = 3`
of the empty link in Turaev's normalisation. -/
theorem normalisedEvaluation_semion :
    normalisedEvaluation (ZMod 17) (VecG.twist (cyclic (n := 2)
      (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide))) 6
      (⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ : Knot.IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 5 = 3 := by
  rw [normalisedEvaluation, stabilisedEvaluation, Matrix.posInertia_of_subsingleton _ 0,
    Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply, linkingMatrix_circle,
    gaussSum_semion.1]
  norm_num
  rw [div_self (by decide), one_mul]
  exact inv_eq_of_mul_eq_one_right (by decide)

/-- Value.  The unknot with framing `-1`, whose evaluation is `1 - i = 14`, has the value `1` of
the empty link in the normalisation by the unknots. -/
theorem stabilisedEvaluation_semion :
    stabilisedEvaluation (ZMod 17) (VecG.twist (cyclic (n := 2)
      (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide)))
      (⟨(Knot.unlink 1).toSphere, fun _ => -1⟩ : Knot.IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 14 = 1 := by
  rw [stabilisedEvaluation, Matrix.posInertia_of_subsingleton _ 0,
    Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply, linkingMatrix_circle,
    gaussSum_semion.1, gaussSum_semion.2]
  norm_num
  decide

/-- Value.  The unknot with framing `0`, all colours having the one degree, has the sum `2`. -/
theorem gradedKirbySum_semion_unknot :
    braidClosureValue.gradedKirbySum (ZMod 17) (VecG.twist (cyclic (n := 2)
      (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide)))
      (fun g => VecG.single (ZMod 17) (toCocycle (cyclic (n := 2)
        (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide))) g) (fun _ => ())
      ([] : List (Fin (1 - 1) × Bool)) (fun _ => ()) = 2 := by
  rw [gradedKirbySum_unit, kirbySum_nil_one _ _ _ (VecG.isTwist_twist _)]
  simp [VecG.ribbonScalarDim_twist_single]

/-- Value.  With all colours even, the odd part of the Kirby colour gives the unknot the value
`0`, and no other. -/
theorem semion_unknot_odd_part_eq_zero (F : ZMod 17)
    (h : IsGradedEvaluation (ZMod 17) (VecG.twist (cyclic (n := 2)
      (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide))) (fun _ => (1 : ℤˣ))
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => (-1 : ℤˣ)) F) : F = 0 :=
  evaluation_eq_zero_of_constant_parity _ 1 ⟨0, rfl⟩ h

/-- Value.  For the trivial class and colours all of the degree `-1` the values are `0` and the
value `D⁻¹ = 3` of the empty link: every meridian has the degree `1`. -/
theorem eq_zero_or_three_of_isCohomologyRefinedValue_semion :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) 1 M] [PathConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) (x₀ : M)
      (z : ZMod 17), IsCohomologyRefinedValue (ZMod 17) (VecG.twist (cyclic (n := 2)
        (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide))) (fun _ => (-1 : ℤˣ))
        6 o (1 : FundamentalGroup M x₀ →* ℤˣ) z → z = 0 ∨ z = 3 := by
  intro M _ _ _ _ o x₀ z ⟨m, L, T, g, d, F, hT, hd, hF, hz⟩
  have hu := fun i => Kirby.SurgeryMeridianSanity.isMeridianClassValue_unique _ T i (hd i)
    ((Kirby.SurgeryMeridianSanity.isMeridianClassValue_one_and_mul (x₀ := x₀) g T i).1 _ _ (hd i))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · right
    rw [hz, normalisedEvaluation_empty, eq_one_of_isGradedEvaluation_empty _
      (VecG.isTwist_twist _) (VecG.id_unit_ne_zero _) _ L d F hF, mul_one]
    exact inv_eq_of_mul_eq_one_right (by decide)
  · left
    rw [hz, evaluation_eq_zero_of_constant_parity _ (-1)
      ⟨⟨0, hm⟩, (hu _).trans (neg_neg 1).symm⟩ hF, normalisedEvaluation, stabilisedEvaluation,
      zero_div, zero_mul]

end Semion

section Euclidean

/-- Euclidean space has no value of any kind. -/
theorem not_values_euclideanSpace {G : Type*} [CommGroup G] (deg : SimpleClass C → G) (D z : k)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) {c : G}
    {p₀ : Manifold.OrientedFrameBundle o} (σ : Manifold.GeneralisedSpinStructure o p₀ c)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (h : FundamentalGroup (EuclideanSpace ℝ (Fin 3)) x₀ →* G)
    (deg₂ : SimpleClass C → ℤˣ) (s : Manifold.SpinStructureB o p₀) :
    ¬ IsSpinRefinedValue k θ deg D σ z ∧ ¬ IsCohomologyRefinedValue k θ deg D o h z ∧
      ¬ IsStabilisedValue k θ o z ∧ ¬ IsStabilisedSpinValue k θ deg₂ s z := by
  have hn := NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 3))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨m, L, T, g, d, F, hT, -⟩
    exact Kirby.SurgeryMeridianSanity.not_isSurgeryExterior_euclideanSpace L T o g hT
  · rintro ⟨m, L, T, g, d, F, hT, -⟩
    exact Kirby.SurgeryMeridianSanity.not_isSurgeryExterior_euclideanSpace L T o g hT
  · rintro ⟨m, L, F, hs, -⟩
    exact Kirby.not_isSurgery_of_noncompactSpace hs
  · rintro ⟨m, L, T, g, d, F, hT, -⟩
    exact Kirby.SurgeryMeridianSanity.not_isSurgeryExterior_euclideanSpace L T o g hT

end Euclidean

section OneComponent

open groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {A : Type v} [CommGroup A] [Fintype A]
  (ζ : mulAbelianCocycles₃ A kˣ) {G : Type*}

omit [Fintype A] in
/-- The product of the scalars of the letters is the scalar to the power of their signed number. -/
theorem prod_letters (u : kˣ) {n : ℕ} (l : List (Fin (n - 1) × Bool)) :
    (l.map fun x => if x.2 then (u : k) else (u : k)⁻¹).prod =
      ((u ^ ((l.countP fun x => x.2 = true : ℤ) - (l.countP fun x => x.2 = false)) : kˣ) : k) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases Bool.eq_false_or_eq_true x.2 with hx | hx <;>
      simp [hx, zpow_add, zpow_sub, Units.val_inv_eq_inv_val] <;> ring

/-- With one component the summand of a colour is its scalar to the power of the writhe. -/
theorem colouredTrace_one_component {n : ℕ} (w : List (Fin (n - 1) × Bool))
    [Unique (Component w)] [Fintype (SimpleClass (VecG k (toCocycle ζ)))]
    [HasBiproduct fun a : SimpleClass (VecG k (toCocycle ζ)) => a.out]
    (col : Component w → SimpleClass (VecG k (toCocycle ζ))) (g : A)
    (hg : col default = VecG.simpleClassEquiv k (toCocycle ζ) g) :
    endScalar k (colouredTrace (VecG.twist ζ)
        (fun a : SimpleClass (VecG k (toCocycle ζ)) => a.out) w col) =
      ((ζ.1.2 g g ^ linkingMatrix w default default : kˣ) : k) := by
  have hcol : (VecG.simpleClassEquiv k (toCocycle ζ)).symm ∘ col = fun _ => g := funext fun c => by
    rw [Function.comp_apply, Unique.eq_default c, hg, Equiv.symm_apply_apply]
  rw [colouredTrace_eq_of_equiv (VecG.twist ζ) _ (fun g => VecG.single k (toCocycle ζ) g)
      (VecG.simpleClassEquiv k (toCocycle ζ)).symm (fun a =>
        (VecG.nonempty_out_simpleClassEquiv_iso k _ _).some.symm ≪≫
          eqToIso (by rw [Equiv.apply_symm_apply])) w col, hcol,
    colouredTrace_const_of_braiding_eq_smul _ _ k _ (Units.ne_zero _)
      (VecG.braiding_single_self ζ _), endScalar_smul VecG.unit_end]
  change _ * endScalar k (ribbonDim _ _) = _
  rw [endScalar_ribbonDim_tensorPow_single, mul_one, prod_letters, ← sum_sum_linkingMatrix,
    Fintype.sum_unique, Fintype.sum_unique]

open Classical in
/-- For graded vector spaces the evaluation of a framed knot is the sum over the colours of the
prescribed degree of the twist to the power of the framing. -/
theorem isGradedEvaluation_vecG_iff (deg : SimpleClass (VecG k (toCocycle ζ)) → G)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (d : Fin 1 → G)
    (F : k) :
    IsGradedEvaluation k (VecG.twist ζ) deg L d F ↔
      F = ∑ g : A, if deg (VecG.simpleClassEquiv k (toCocycle ζ) g) = d 0 then
        ((ζ.1.2 g g ^ L.framing 0 : kˣ) : k) else 0 := by
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin 1 → Component w}
      {d' : Component w → G} [Fintype (SimpleClass (VecG k (toCocycle ζ)))]
      [HasBiproduct fun a : SimpleClass (VecG k (toCocycle ζ)) => a.out],
      Braid.IsFramedClosure w L e → d' (e 0) = d 0 →
      gradedKirbySum k (VecG.twist ζ) (fun a : SimpleClass (VecG k (toCocycle ζ)) => a.out)
          deg w d' =
        ∑ g : A, if deg (VecG.simpleClassEquiv k (toCocycle ζ) g) = d 0 then
          ((ζ.1.2 g g ^ L.framing 0 : kˣ) : k) else 0 := by
    intro n w e d' _ _ he hd
    have hb := he.bijective
    obtain ⟨f, L₀, -, -, -, hfr⟩ := he
    let _ : Unique (Component w) :=
      { default := e 0
        uniq := fun c => by
          obtain ⟨i, rfl⟩ := hb.2 c
          rw [Subsingleton.elim i 0] }
    unfold gradedKirbySum
    refine Fintype.sum_equiv ((Equiv.funUnique _ _).trans
      (VecG.simpleClassEquiv k (toCocycle ζ)).symm) _ _ fun col => ?_
    rw [Equiv.trans_apply, Equiv.funUnique_apply]
    obtain ⟨g, hg⟩ : ∃ g, col default = VecG.simpleClassEquiv k (toCocycle ζ) g :=
      ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
    beta_reduce
    rw [hg, Equiv.symm_apply_apply]
    refine if_congr ?_ ?_ rfl
    · rw [show (∀ c, deg (col c) = d' c) ↔ deg (col default) = d' default from Unique.forall_iff,
        hg, show d' default = d 0 from hd]
    · rw [Fintype.prod_unique, hg, VecG.ribbonScalarDim_twist_out, one_mul,
        colouredTrace_one_component ζ w col g hg, hfr 0]
      rfl
  constructor
  · rintro ⟨n, w, e, d', he, hd, _, _, rfl⟩
    exact key he (hd 0)
  · intro hF
    obtain ⟨n, w, e, he⟩ := L.exists_isFramedClosure
    let _ : Fintype (SimpleClass (VecG k (toCocycle ζ))) :=
      Fintype.ofEquiv _ (VecG.simpleClassEquiv k (toCocycle ζ))
    exact ⟨n, w, e, fun _ => d 0, he, fun i => by rw [Subsingleton.elim i 0], inferInstance,
      inferInstance, hF.trans (key he rfl).symm⟩

end OneComponent

section Hopf

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [HasFiniteBiproducts B]

/-- The positive Hopf link with the framings `0`, `0`. -/
noncomputable abbrev hopfLink :
    Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  ⟨(Braid.ClosedBraid.closedBraid _ id Braid.existsUnique_sameCycle_sq).toSphere, fun _ => 0⟩

/-- Value.  In a category with two lines of twists `1` and `i`, graded by the charge, the Hopf
link with a prescribed charge on each component has the value `(-1) ^ (a * b)`, and no other. -/
theorem isGradedEvaluation_hopf {θ : 𝟭 B ≅ 𝟭 B} {V : ZMod 2 → B} (hP : IsPremodular ℂ θ)
    (hd : ∀ S : B, Simple S → ribbonScalarDim ℂ θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : B, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, twistScalar ℂ θ (V x) = Complex.I ^ (x.val ^ 2))
    (deg : SimpleClass B → ZMod 2) (hdeg : ∀ a : SimpleClass B, Nonempty (a.out ≅ V (deg a)))
    (d : Fin 2 → ZMod 2) (F : ℂ) :
    IsGradedEvaluation ℂ θ deg hopfLink d F ↔ F = if d 0 = 1 ∧ d 1 = 1 then -1 else 1 := by
  classical
  have hbij : Function.Bijective deg := by
    constructor
    · intro a b hab
      obtain ⟨f⟩ := hdeg a
      obtain ⟨g⟩ := hdeg b
      rw [← SimpleClass.mk_out a, ← SimpleClass.mk_out b]
      exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨f ≪≫ eqToIso (congrArg V hab) ≪≫ g.symm⟩
    · intro x
      have := hs x
      obtain ⟨f⟩ := hdeg (SimpleClass.mk (V x))
      obtain ⟨g⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 (SimpleClass.mk_out (SimpleClass.mk (V x)))
      exact ⟨_, (hu _ (hs x)).unique ⟨g.symm ≪≫ f⟩ ⟨Iso.refl _⟩⟩
  let σ : SimpleClass B ≃ ZMod 2 := Equiv.ofBijective deg hbij
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin 2 → Component w}
      {d' : Component w → ZMod 2} [Fintype (SimpleClass B)]
      [HasBiproduct fun a : SimpleClass B => a.out],
      Braid.IsFramedClosure w hopfLink e → (∀ i, d' (e i) = d i) →
      gradedKirbySum ℂ θ (fun a : SimpleClass B => a.out) deg w d' =
        if d 0 = 1 ∧ d 1 = 1 then -1 else 1 := by
    intro n w e d' _ _ he hd'
    unfold gradedKirbySum
    rw [Finset.sum_eq_single fun c => σ.symm (d' c)]
    · beta_reduce
      rw [if_pos fun c => show deg (σ.symm (d' c)) = d' c from σ.apply_symm_apply _,
        colouredTrace_eq_of_equiv θ _ V σ (fun a => (hdeg a).some.symm) w,
        endScalar_colouredTrace_of_cyclic hP hd hs hu hadd htw Complex.I_pow_four
          Complex.I_pow_four, Finset.prod_eq_one fun c _ => hd _ inferInstance, one_mul]
      have hA : ∀ a b : Fin 2, linkingMatrix w (e a) (e b) = if a = b then 0 else 1 :=
        fun a b => by
          rw [← he.linkingMatrix_apply a b, (Braid.isFramedClosure_sq _).linkingMatrix_apply a b,
            Braid.linkingMatrix_sq]
      have hx : (σ ∘ fun c => σ.symm (d' c)) = d' := funext fun c => σ.apply_symm_apply (d' c)
      rw [hx]
      let E := Equiv.ofBijective e he.bijective
      have hpow : dotProduct (fun c => ((d' c).val : ℤ))
          ((linkingMatrix w).mulVec fun c => ((d' c).val : ℤ)) =
          2 * ((d 0).val : ℤ) * (d 1).val := by
        simp only [dotProduct, Matrix.mulVec]
        rw [← E.sum_comp, Fin.sum_univ_two, ← E.sum_comp, ← E.sum_comp]
        simp only [Fin.sum_univ_two, E, Equiv.ofBijective_apply, hA, hd']
        simp
        ring
      rw [hpow]
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have h1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
      rcases h01 (d 0) with h | h <;> rcases h01 (d 1) with h' | h' <;>
        simp [h, h', h1, -ZMod.natCast_val]
    · exact fun col _ hne => if_neg fun hc =>
        hne (funext fun c => σ.injective ((hc c).trans (σ.apply_symm_apply _).symm))
    · simp
  constructor
  · rintro ⟨n, w, e, d', he, hd', _, _, rfl⟩
    exact key he hd'
  · intro hF
    have hcl := Braid.isFramedClosure_sq Braid.existsUnique_sameCycle_sq
    let E := Equiv.ofBijective _ hcl.bijective
    let _ : Fintype (SimpleClass B) := Fintype.ofEquiv _ σ.symm
    exact ⟨2, _, _, d ∘ E.symm, hcl, fun i => congrArg d (E.symm_apply_apply i), inferInstance,
      inferInstance, hF.trans (key hcl fun i => congrArg d (E.symm_apply_apply i)).symm⟩

/-- Example.  Such a category exists: the graded value of a Hopf link with the charges `1`, `0`
is `1` and with the charges `1`, `1` it is `-1`. -/
theorem exists_isGradedEvaluation_hopf :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (θ : 𝟭 C ≅ 𝟭 C) (deg : SimpleClass C → ZMod 2), IsPremodular ℂ θ ∧
        IsGradedEvaluation ℂ θ deg hopfLink ![1, 0] 1 ∧
        IsGradedEvaluation ℂ θ deg hopfLink ![1, 1] (-1) := by
  obtain ⟨C, _, _, _, _, _, _, _, θ, V, hP, hI, hs, hu, hadd, htw⟩ :=
    exists_cyclic (N := 2) (ξ := Complex.I) Complex.I_pow_four Complex.I_pow_four
  have h : ∀ a : SimpleClass C, ∃ x, Nonempty (a.out ≅ V x) := fun a =>
    (hu a.out inferInstance).exists
  choose deg hdeg using h
  have hv := isGradedEvaluation_hopf hP (fun S hS => (hI S hS).2) hs hu hadd htw deg hdeg
  exact ⟨C, _, _, _, _, _, _, θ, deg, hP, (hv _ _).2 (by simp), (hv _ _).2 (by simp)⟩

end Hopf

theorem linkingMatrix_greatCircle (n : ℤ) (i j : Fin 1) :
    Knot.SphereTube.greatCircle.linkingMatrix (fun _ => n) i j = n :=
  if_pos (Subsingleton.elim i j)

section ToricValues

open groupCohomology groupCohomology.mulAbelianCocycles₃

open TensorCat.SpinRefinableSanity (toric toricSign sign mulCoord homGrading toric_braid
  deg_homGrading)

theorem sum_four {M : Type*} [AddCommMonoid M] (f : ℤˣ × ℤˣ → M) :
    ∑ g, f g = f (1, 1) + f (1, -1) + (f (-1, 1) + f (-1, -1)) := by
  rw [Fintype.sum_prod_type]
  simp [show (Finset.univ : Finset ℤˣ) = {1, -1} from by decide]

/-- Both Gauss sums of the toric code are `2`. -/
theorem gaussSum_toric (ε : ℤˣ) : gaussSum ℂ (VecG.twist toric) ε = 2 := by
  rw [VecG.gaussSum_twist, sum_four]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    norm_num [toric_braid, toricSign, sign]

/-- Value.  On the unknot with framing `0` each part of the Kirby colour of the toric code, graded
by the fermion, gives `2`, half of the value of the whole colour. -/
theorem isGradedEvaluation_toric_zeroFramed : ∀ (d : Fin 1 → ℤˣ) (F : ℂ),
    IsGradedEvaluation ℂ (VecG.twist toric) (homGrading toric mulCoord).deg
      (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d F ↔ F = 2 := by
  intro d F
  rw [isGradedEvaluation_vecG_iff, sum_four]
  rcases Int.units_eq_one_or (d 0) with h | h <;>
    norm_num [h, mulCoord]

/-- Value.  On the unknot with framing `1` the odd part gives `2` and the even one, where the
fermion cancels the unit, `0`. -/
theorem isGradedEvaluation_toric_oneFramed : ∀ (d : Fin 1 → ℤˣ) (F : ℂ),
    IsGradedEvaluation ℂ (VecG.twist toric) (homGrading toric mulCoord).deg
      (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d F ↔
      F = if d 0 = -1 then 2 else 0 := by
  intro d F
  rw [isGradedEvaluation_vecG_iff, sum_four]
  rcases Int.units_eq_one_or (d 0) with h | h <;>
    norm_num [h, mulCoord, toric_braid, toricSign, sign]

/-- The evaluation `2` of the unknot with framing `1` is the Gauss sum, so it stabilises to `1`. -/
theorem stabilisedEvaluation_toric_oneFramed :
    stabilisedEvaluation ℂ (VecG.twist toric)
      (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 2 = 1 := by
  rw [stabilisedEvaluation, Matrix.posInertia_of_subsingleton _ 0,
    Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply,
    linkingMatrix_greatCircle (1 : ℤ) 0 0, gaussSum_toric, gaussSum_toric]
  norm_num

/-- Value, spin case.  From the unknot with framing `1` the spin structure of the 3-sphere gets
the odd part, and so the value `1` of the empty link; the even part would give `0`. -/
theorem spinValue_toric_oneFramed : ∀
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀) (d : Fin 1 → ℤˣ) (F : ℂ),
    (∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ
      (Kirby.fullTwistSphere (-1)) (Knot.SphereTube.tube 1) i (d i)) →
    IsGradedEvaluation ℂ (VecG.twist toric) (homGrading toric mulCoord).deg
      (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d F →
    IsStabilisedSpinValue ℂ (VecG.twist toric) (homGrading toric mulCoord).deg σ 1 ∧
      stabilisedEvaluation ℂ (VecG.twist toric)
        (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) F = 1 := by
  intro _ p₀ σ d F hd hF
  obtain ⟨hT, h⟩ := Kirby.SurgeryMeridianSanity.isMeridianValue_oneFramed_iff p₀ σ (d 0)
  have h2 : F = 2 := by
    rw [(isGradedEvaluation_toric_oneFramed d F).1 hF, if_pos (h.1 (hd 0))]
  have hv := stabilisedEvaluation_toric_oneFramed
  exact ⟨⟨1, _, _, _, d, F, hT, hd, hF, by rw [h2, hv]⟩, by rw [h2, hv]⟩

/-- Value.  From the unknot with framing `1` the spin structure of the 3-sphere gets in Turaev's
normalisation, with `D = 2`, the value `1 / 2 = D⁻¹` of the empty link. -/
theorem isSpinRefinedValue_toric_oneFramed : ∀
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ (-1 : ℤˣ)),
    IsSpinRefinedValue ℂ (VecG.twist toric) (homGrading toric mulCoord).deg 2 σ (1 / 2) := by
  intro _ p₀ σ
  obtain ⟨hT, h⟩ := Kirby.SurgeryMeridianSanity.isMeridianValue_oneFramed_iff p₀ σ (-1)
  refine ⟨1, _, _, _, fun _ => -1, _, hT, fun i => by rw [Subsingleton.elim i 0]; exact h.2 rfl,
    (isGradedEvaluation_toric_oneFramed _ _).2 rfl, ?_⟩
  rw [if_pos rfl, normalisedEvaluation, stabilisedEvaluation,
    Matrix.posInertia_of_subsingleton _ 0, Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply,
    linkingMatrix_greatCircle 1 0 0, gaussSum_toric, gaussSum_toric]
  norm_num

end ToricValues

section Line

/-- Value.  With the one colour of vector spaces even, the spin structure of the 3-sphere has the
value `0`, from the odd unknot with framing `1`. -/
theorem isStabilisedSpinValue_line_zero : ∀
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀),
    IsStabilisedSpinValue ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) (fun _ => (1 : ℤˣ)) σ 0 := by
  intro _ p₀ σ
  obtain ⟨hT, h⟩ := Kirby.SurgeryMeridianSanity.isMeridianValue_oneFramed_iff p₀ σ (-1)
  obtain ⟨n, w, e, he⟩ := Knot.IntFramedLink.exists_isFramedClosure
    (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  have := fgModuleCatSimpleClassUnique ℚ
  refine ⟨1, _, _, _, fun _ => -1, _, hT, fun i => by rw [Subsingleton.elim i 0]; exact h.2 rfl,
    ⟨n, w, e, fun _ => -1, he, fun _ => rfl, inferInstance, inferInstance, rfl⟩, ?_⟩
  rw [gradedKirbySum_eq_zero _ _ _ _ _ (e 0) fun _ => by decide, stabilisedEvaluation, zero_div]

section

attribute [local instance] Manifold.connectedSpace_sphere

/-- So some spin structure of the 3-sphere has the value `0` there: the parity matters. -/
theorem exists_isStabilisedSpinValue_line_zero :
    ∃ (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (σ : Manifold.SpinStructureB (Manifold.sphereOrientation 3) p₀),
      IsStabilisedSpinValue ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) (fun _ => (1 : ℤˣ)) σ 0 := by
  obtain ⟨p₀, σ, -, -⟩ :=
    Kirby.SurgeryMeridianSanity.exists_isMeridianValue_sphere_greatCircle
  exact ⟨p₀, σ, isStabilisedSpinValue_line_zero p₀ σ⟩

end

/-- Value.  With the one colour of vector spaces every manifold that surgery gives has the
stabilised value `1` and no other. -/
theorem eq_one_of_isStabilisedValue_line : ∀ (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (z : ℚ),
    IsStabilisedValue ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) o z → z = 1 := by
  rintro M _ _ _ o z ⟨m, L, F, -, ⟨n, w, e, d', -, -, _, _, rfl⟩, rfl⟩
  rw [show gradedKirbySum ℚ _ _ (fun _ => ()) w d' = _ from gradedKirbySum_unit _ _ w,
    kirbySum_fgModuleCat, stabilisedEvaluation, TensorCat.fgModuleCat_gaussSum_refl,
    TensorCat.fgModuleCat_gaussSum_refl]
  simp

end Line

section Lens

open Manifold3 groupCohomology groupCohomology.mulAbelianCocycles₃

open TensorCat.SpinRefinableSanity (toric toricSign sign homGrading toric_braid)

attribute [local instance] fact_prime_seventeen

/-- Value.  The lens space `L(4, 1)` has the stabilised semion value `2 / 14 = 5`. -/
theorem isStabilisedValue_semion_lens :
    IsStabilisedValue (ZMod 17) (VecG.twist (cyclic (n := 2)
      (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide)))
      (SphereQuotient.orientation Quaternion.quarterSubgroup) 5 := by
  obtain ⟨T, g, hT⟩ := Kirby.SurgeryMeridianSanity.exists_isSurgeryExterior_lens
  refine ⟨1, _, _, (Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.2
      ⟨inferInstance, T, g, hT⟩), (isGradedEvaluation_vecG_iff _ _ _ _ _).2 rfl, ?_⟩
  rw [stabilisedEvaluation, Matrix.posInertia_of_subsingleton _ 0,
    Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply, linkingMatrix_greatCircle (-4) 0 0,
    gaussSum_semion.1, gaussSum_semion.2]
  norm_num [← Units.val_inv_eq_inv_val]
  rw [eq_div_iff (by decide)]
  decide

/-- Value.  For the toric code graded by the boson the trivial class of the lens space has the
value `1 / 2`, half of the invariant `1`. -/
theorem isCohomologyRefinedValue_toric_lens : ∀ x₀ : SphereQuotient Quaternion.quarterSubgroup,
    IsCohomologyRefinedValue ℂ (VecG.twist toric)
      (homGrading toric (MonoidHom.snd ℤˣ ℤˣ)).deg 2
      (SphereQuotient.orientation Quaternion.quarterSubgroup)
      (1 : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ) (1 / 2) := by
  intro x₀
  obtain ⟨T, g, hT⟩ := Kirby.SurgeryMeridianSanity.exists_isSurgeryExterior_lens
  have : PathConnectedSpace (SphereQuotient Quaternion.quarterSubgroup) := inferInstance
  obtain ⟨a, ha⟩ := Kirby.SurgeryMeridianSanity.exists_isMeridianClassValue
    (1 : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ) T
    hT.2.2.1.continuousOn 0
  have h1 := (Kirby.SurgeryMeridianSanity.isMeridianClassValue_one_and_mul
    (x₀ := x₀) g T 0).1 _ _ ha
  refine ⟨1, _, T, g, fun _ => 1, _, hT, fun i => by rw [Subsingleton.elim i 0]; exact h1,
    (isGradedEvaluation_vecG_iff toric _ _ _ _).2 rfl, ?_⟩
  rw [sum_four, normalisedEvaluation, stabilisedEvaluation,
    Matrix.posInertia_of_subsingleton _ 0, Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply,
    linkingMatrix_greatCircle (-4 : ℤ) 0 0, gaussSum_toric, gaussSum_toric]
  norm_num [toric_braid, toricSign, sign]

end Lens

section SpinLens

open Manifold3 groupCohomology groupCohomology.mulAbelianCocycles₃

open TensorCat.SpinRefinableSanity (homGrading deg_homGrading isCharacterObject_vecG_iff)

attribute [local instance] fact_prime_seventeen

/-- The twists `2 ^ (a * a)` on `ℤ/4` over the field with `17` elements, where `2` has order
`8`. -/
noncomputable abbrev quarterCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 4)) (ZMod 17)ˣ :=
  cyclic (n := 4) (⟨2, 9, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide)

/-- The parity of the elements of `ℤ/4`. -/
def parityHom : Multiplicative (ZMod 4) →* ℤˣ where
  toFun a := (-1) ^ a.toAdd.val
  map_one' := by simp
  map_mul' := by decide

/-- The characters of `ℤˣ` with values in the field with `17` elements separate its two elements. -/
theorem signs_separate (g : ℤˣ) (hg : ∀ χ : ℤˣ →* (ZMod 17)ˣ, χ g = 1) : g = 1 := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · exact absurd (hg (Units.map (Int.castRingHom (ZMod 17)).toMonoidHom)) (by decide)

/-- Example.  The category is refinable with spin character `-1`: the class `2` is a fermion. -/
theorem isSpinRefinable_quarter :
    IsSpinRefinable (ZMod 17) (VecG.twist quarterCocycle) (homGrading quarterCocycle parityHom)
      (-1) := by
  refine ⟨(VecG.isModular_twist_iff _).2 (by decide), ⟨by decide, signs_separate⟩, fun χ => ?_⟩
  have hχ : χ (-1) = 1 ∨ χ (-1) = -1 := by
    have h2 : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    revert h2; generalize χ (-1) = x; revert x; decide
  have hall : ∀ x : ℤˣ, χ x = if x = 1 then 1 else χ (-1) := fun x => by
    rcases Int.units_eq_one_or x with rfl | rfl <;> simp
  rcases hχ with h | h
  · refine ⟨VecG.simpleClassEquiv _ _ (Multiplicative.ofAdd 0),
      (isCharacterObject_vecG_iff _ _ χ _).2 fun b => ?_, ?_, ?_⟩
    · rw [hall, h]; revert b; decide
    · rw [deg_homGrading]; decide
    · rw [VecG.twistScalar_twist_out, h]; decide
  · refine ⟨VecG.simpleClassEquiv _ _ (Multiplicative.ofAdd 2),
      (isCharacterObject_vecG_iff _ _ χ _).2 fun b => ?_, ?_, ?_⟩
    · rw [hall, h]; revert b; decide
    · rw [deg_homGrading]; decide
    · rw [VecG.twistScalar_twist_out, h]; decide

/-- Both Gauss sums: `4` and `1`, so `Δ₊ Δ₋ = 2²`. -/
theorem gaussSum_quarter : gaussSum (ZMod 17) (VecG.twist quarterCocycle) 1 = 4 ∧
    gaussSum (ZMod 17) (VecG.twist quarterCocycle) (-1) = 1 := by
  constructor <;> rw [VecG.gaussSum_twist] <;> simp [← Units.val_inv_eq_inv_val] <;> decide

/-- A structure has at most one value on a meridian. -/
theorem isMeridianValue_unique {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N] [ConnectedSpace N]
    {o : Manifold.Orientation (𝓡 3) N} {p₀ : Manifold.OrientedFrameBundle o} {G : Type*}
    [CommGroup G] {c : G} {σ : Manifold.GeneralisedSpinStructure o p₀ c}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N} {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L} {i : Fin n}
    {a b : G} (ha : σ.IsMeridianValue g T i a) (hb : σ.IsMeridianValue g T i b) : a = b := by
  obtain ⟨⟨q, σ₀, hσ₀, γ, γ', hγ, hi, ⟨u, hu⟩, u', hu'⟩, h⟩ := ha
  exact mul_right_cancel ((h q σ₀ hσ₀ γ γ' hγ hi u u' hu hu').symm.trans
    (hb.2 q σ₀ hσ₀ γ γ' hγ hi u u' hu hu'))

/-- The lens space `L(4, 1)` has at most two spin structures. -/
theorem spinStructure_lens_eq_or :
    ∀ [ConnectedSpace (SphereQuotient Quaternion.quarterSubgroup)]
      (p₀ : Manifold.OrientedFrameBundle (SphereQuotient.orientation Quaternion.quarterSubgroup))
      (σ σ' τ : Manifold.GeneralisedSpinStructure
        (SphereQuotient.orientation Quaternion.quarterSubgroup) p₀ (-1 : ℤˣ)),
      σ ≠ σ' → τ = σ ∨ τ = σ' := by
  intro _ p₀ σ σ' τ hne
  obtain ⟨e⟩ := SphereQuotient.nonempty_fundamentalGroup_mulEquiv Quaternion.quarterSubgroup
    (Manifold.OrientedFrameBundle.proj p₀)
  let x : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup)
      (Manifold.OrientedFrameBundle.proj p₀) :=
    e.symm ⟨Quaternion.iUnitB, Subgroup.mem_zpowers _⟩
  have hinj : ∀ α β : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup)
      (Manifold.OrientedFrameBundle.proj p₀) →* ℤˣ, α x = β x → α = β := fun α β h => by
    refine MonoidHom.ext fun y => ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (e y).2
    have hy : y = x ^ n := by
      rw [← map_zpow, ← e.symm_apply_apply y]
      exact congrArg e.symm (Subtype.ext (by simpa using hn.symm))
    rw [hy, map_zpow, map_zpow, h]
  obtain ⟨α, rfl⟩ := Manifold.SpinStructureB.exists_twist_eq σ σ'
  obtain ⟨β, rfl⟩ := Manifold.SpinStructureB.exists_twist_eq σ τ
  have hα : α x = -1 := (Int.units_eq_one_or _).resolve_left fun h => hne (by
    rw [hinj α 1 (h.trans rfl)]
    exact Subtype.ext (MonoidHom.ext fun g => (mul_one _).symm))
  rcases Int.units_eq_one_or (β x) with h | h
  · exact Or.inl (by
      rw [hinj β 1 (h.trans rfl)]
      exact Subtype.ext (MonoidHom.ext fun g => mul_one _))
  · exact Or.inr (by rw [hinj β α (h.trans hα.symm)])

/-- Value.  On the unknot with framing `-4` the even colours give `2` and the odd ones `-2`. -/
theorem isGradedEvaluation_quarter_lens (d : Fin 1 → ℤˣ) :
    IsGradedEvaluation (ZMod 17) (VecG.twist quarterCocycle)
      (homGrading quarterCocycle parityHom).deg
      (⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d
      (if d 0 = 1 then 2 else -2) := by
  rw [isGradedEvaluation_vecG_iff]
  simp only [deg_homGrading]
  generalize d 0 = x
  revert x
  decide

/-- Dividing by the unknots changes nothing for the framing `-4`, as `Δ₋ = 1`. -/
theorem stabilisedEvaluation_quarter_lens (F : ZMod 17) :
    stabilisedEvaluation (ZMod 17) (VecG.twist quarterCocycle)
      (⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) F = F := by
  rw [stabilisedEvaluation, Matrix.posInertia_of_subsingleton _ 0,
    Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply,
    linkingMatrix_greatCircle (-4 : ℤ) 0 0, gaussSum_quarter.1, gaussSum_quarter.2]
  norm_num

/-- With `D = 2` the evaluation of the framing `-4` is halved. -/
theorem normalisedEvaluation_quarter_lens (F : ZMod 17) :
    normalisedEvaluation (ZMod 17) (VecG.twist quarterCocycle) 2
      (⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) F = F * 2⁻¹ := by
  rw [normalisedEvaluation, stabilisedEvaluation_quarter_lens,
    Matrix.posInertia_of_subsingleton _ 0,
    Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply,
    linkingMatrix_greatCircle (-4 : ℤ) 0 0]
  norm_num

/-- Value, dependence on the structure.  The lens space `L(4, 1)` has exactly two spin structures.
One has the value `2` and the other `-2`, divided by the unknots, and `1` and `-1` for `D = 2`;
the sum `0` of the first two values is the invariant normalised by the unknots. -/
theorem spinValues_lens : ∀ [ConnectedSpace (SphereQuotient Quaternion.quarterSubgroup)],
    ∃ (p₀ : Manifold.OrientedFrameBundle (SphereQuotient.orientation Quaternion.quarterSubgroup))
      (σ σ' : Manifold.GeneralisedSpinStructure
        (SphereQuotient.orientation Quaternion.quarterSubgroup) p₀ (-1 : ℤˣ)),
      σ ≠ σ' ∧ (∀ τ, τ = σ ∨ τ = σ') ∧
      IsStabilisedSpinValue (ZMod 17) (VecG.twist quarterCocycle)
        (homGrading quarterCocycle parityHom).deg σ 2 ∧
      IsStabilisedSpinValue (ZMod 17) (VecG.twist quarterCocycle)
        (homGrading quarterCocycle parityHom).deg σ' (-2) ∧
      IsSpinRefinedValue (ZMod 17) (VecG.twist quarterCocycle)
        (homGrading quarterCocycle parityHom).deg 2 σ 1 ∧
      IsSpinRefinedValue (ZMod 17) (VecG.twist quarterCocycle)
        (homGrading quarterCocycle parityHom).deg 2 σ' (-1) ∧
      IsStabilisedValue (ZMod 17) (VecG.twist quarterCocycle)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) (2 + -2) := by
  intro _
  obtain ⟨T, g, p₀, σ, σ', hT, hσ, hσ'⟩ := Kirby.RefinedWitness.exists_two_spinStructures_lens
  have hne : σ ≠ σ' := fun h => absurd (isMeridianValue_unique hσ (h ▸ hσ')) (by decide)
  have h1 : ∀ i : Fin 1, σ.IsMeridianValue g T i 1 := fun i => by
    rw [Subsingleton.elim i 0]; exact hσ
  have h2 : ∀ i : Fin 1, σ'.IsMeridianValue g T i (-1) := fun i => by
    rw [Subsingleton.elim i 0]; exact hσ'
  have e1 := isGradedEvaluation_quarter_lens (fun _ => 1)
  have e2 := isGradedEvaluation_quarter_lens (fun _ => -1)
  rw [if_pos rfl] at e1
  rw [if_neg (by decide)] at e2
  let K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩
  refine ⟨p₀, σ, σ', hne, fun τ => spinStructure_lens_eq_or p₀ σ σ' τ hne,
    ⟨1, K, T, g, fun _ => 1, 2, hT, h1, e1, (stabilisedEvaluation_quarter_lens 2).symm⟩,
    ⟨1, K, T, g, fun _ => -1, -2, hT, h2, e2, (stabilisedEvaluation_quarter_lens (-2)).symm⟩,
    ⟨1, K, T, g, fun _ => 1, 2, hT, h1, e1,
      by rw [normalisedEvaluation_quarter_lens, show (2 : ZMod 17)⁻¹ = 9 from
        inv_eq_of_mul_eq_one_right (by decide)]; decide⟩,
    ⟨1, K, T, g, fun _ => -1, -2, hT, h2, e2,
      by rw [normalisedEvaluation_quarter_lens, show (2 : ZMod 17)⁻¹ = 9 from
        inv_eq_of_mul_eq_one_right (by decide)]; decide⟩,
    1, K, _, Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.2
      ⟨inferInstance, T, g, hT⟩, (isGradedEvaluation_vecG_iff quarterCocycle _ _ _ _).2 rfl, ?_⟩
  rw [stabilisedEvaluation_quarter_lens]
  simp only [if_true, K]
  decide

end SpinLens

section CohomologyLens

open Manifold3 groupCohomology groupCohomology.mulAbelianCocycles₃

open TensorCat.SpinRefinableSanity (homGrading deg_homGrading isCharacterObject_vecG_iff)

attribute [local instance] fact_prime_seventeen

/-- The twists `3 ^ (a * a)` on `ℤ/8` over the field with `17` elements, where `3` has order
`16`. -/
noncomputable abbrev eighthCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 8)) (ZMod 17)ˣ :=
  cyclic (n := 8) (⟨3, 6, by decide, by decide⟩ : (ZMod 17)ˣ) (by decide) (by decide)

/-- The parity of the elements of `ℤ/8`. -/
def parityHomEight : Multiplicative (ZMod 8) →* ℤˣ where
  toFun a := (-1) ^ a.toAdd.val
  map_one' := by simp
  map_mul' := by decide

/-- Example.  The category is refinable with character `1`: the class `4` is a boson. -/
theorem isSpinRefinable_eighth :
    IsSpinRefinable (ZMod 17) (VecG.twist eighthCocycle) (homGrading eighthCocycle parityHomEight)
      1 := by
  refine ⟨(VecG.isModular_twist_iff _).2 (by decide +kernel), ⟨by decide, signs_separate⟩,
    fun χ => ?_⟩
  have hχ : χ (-1) = 1 ∨ χ (-1) = -1 := by
    have h2 : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    revert h2; generalize χ (-1) = x; revert x; decide
  have hall : ∀ x : ℤˣ, χ x = if x = 1 then 1 else χ (-1) := fun x => by
    rcases Int.units_eq_one_or x with rfl | rfl <;> simp
  rcases hχ with h | h
  · refine ⟨VecG.simpleClassEquiv _ _ (Multiplicative.ofAdd 0),
      (isCharacterObject_vecG_iff _ _ χ _).2 fun b => ?_, ?_, ?_⟩
    · rw [hall, h]; revert b; decide
    · rw [deg_homGrading]; decide
    · rw [VecG.twistScalar_twist_out, map_one]; decide
  · refine ⟨VecG.simpleClassEquiv _ _ (Multiplicative.ofAdd 4),
      (isCharacterObject_vecG_iff _ _ χ _).2 fun b => ?_, ?_, ?_⟩
    · rw [hall, h]; revert b; decide
    · rw [deg_homGrading]; decide
    · rw [VecG.twistScalar_twist_out, map_one]; decide

/-- Both Gauss sums: `11` and `10`, so `Δ₊ Δ₋ = 5²`. -/
theorem gaussSum_eighth : gaussSum (ZMod 17) (VecG.twist eighthCocycle) 1 = 11 ∧
    gaussSum (ZMod 17) (VecG.twist eighthCocycle) (-1) = 10 := by
  constructor <;> rw [VecG.gaussSum_twist] <;> simp [← Units.val_inv_eq_inv_val] <;> decide

/-- Value.  On the unknot with framing `-4` the even colours give `4` and the odd ones `-1`. -/
theorem isGradedEvaluation_eighth_lens (d : Fin 1 → ℤˣ) :
    IsGradedEvaluation (ZMod 17) (VecG.twist eighthCocycle)
      (homGrading eighthCocycle parityHomEight).deg
      (⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d
      (if d 0 = 1 then 4 else -1) := by
  rw [isGradedEvaluation_vecG_iff]
  simp only [deg_homGrading]
  generalize d 0 = x
  revert x
  decide

/-- Value, dependence on the class.  For every `D ≠ 0` the two classes of the lens space `L(4, 1)`
with values in `{1, -1}` have the values `14 / D` and `5 / D`: the trivial one the even part `4`
and the other one the odd part `-1`, divided by `Δ₋ = 10`.  At `D = 1` they add up to the
stabilised value `2`. -/
theorem cohomologyValues_lens : ∀ x₀ : SphereQuotient Quaternion.quarterSubgroup,
    ∃ h : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ, h ≠ 1 ∧
      (∀ D : ZMod 17,
        IsCohomologyRefinedValue (ZMod 17) (VecG.twist eighthCocycle)
          (homGrading eighthCocycle parityHomEight).deg D
          (SphereQuotient.orientation Quaternion.quarterSubgroup)
          (1 : FundamentalGroup (SphereQuotient Quaternion.quarterSubgroup) x₀ →* ℤˣ) (14 * D⁻¹) ∧
        IsCohomologyRefinedValue (ZMod 17) (VecG.twist eighthCocycle)
          (homGrading eighthCocycle parityHomEight).deg D
          (SphereQuotient.orientation Quaternion.quarterSubgroup) h (5 * D⁻¹)) ∧
      IsStabilisedValue (ZMod 17) (VecG.twist eighthCocycle)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) 2 := by
  intro x₀
  obtain ⟨T, g, hT, hclass⟩ := Kirby.RefinedWitness.exists_exterior_class_lens
  obtain ⟨h, hh⟩ := hclass x₀
  have h1 := (Kirby.SurgeryMeridianSanity.isMeridianClassValue_one_and_mul
    (x₀ := x₀) g T 0).1 _ _ hh
  have e1 := isGradedEvaluation_eighth_lens (fun _ => 1)
  have e2 := isGradedEvaluation_eighth_lens (fun _ => -1)
  rw [if_pos rfl] at e1
  rw [if_neg (by decide)] at e2
  let K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩
  have hdiv : ∀ F : ZMod 17, stabilisedEvaluation (ZMod 17) (VecG.twist eighthCocycle) K F =
      F * 12 := fun F => by
    rw [stabilisedEvaluation, Matrix.posInertia_of_subsingleton _ 0,
      Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply,
      linkingMatrix_greatCircle (-4 : ℤ) 0 0, gaussSum_eighth.1, gaussSum_eighth.2]
    norm_num
    rw [div_eq_mul_inv, show (10 : ZMod 17)⁻¹ = 12 from inv_eq_of_mul_eq_one_right (by decide)]
  have hnorm : ∀ D F : ZMod 17, normalisedEvaluation (ZMod 17) (VecG.twist eighthCocycle) D K F =
      F * 12 * D⁻¹ := fun D F => by
    rw [normalisedEvaluation, hdiv, Matrix.posInertia_of_subsingleton _ 0,
      Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply,
      linkingMatrix_greatCircle (-4 : ℤ) 0 0]
    norm_num
  refine ⟨h, fun he => absurd (Kirby.SurgeryMeridianSanity.isMeridianClassValue_unique _ T 0
      (he ▸ hh) h1) (by decide), fun D => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨1, K, T, g, fun _ => 1, 4, hT, fun i => by rw [Subsingleton.elim i 0]; exact h1, e1,
      by rw [hnorm, show (4 * 12 : ZMod 17) = 14 from by decide]⟩
  · exact ⟨1, K, T, g, fun _ => -1, -1, hT, fun i => by rw [Subsingleton.elim i 0]; exact hh, e2,
      by rw [hnorm, show (-1 * 12 : ZMod 17) = 5 from by decide]⟩
  · refine ⟨1, K, _, Kirby.SurgeryMeridianSanity.isSurgery_iff_exists_isSurgeryExterior.2
      ⟨inferInstance, T, g, hT⟩, (isGradedEvaluation_vecG_iff eighthCocycle _ _ _ _).2 rfl, ?_⟩
    rw [hdiv]
    simp only [if_true, K]
    decide

end CohomologyLens

section SpinFour

open groupCohomology groupCohomology.mulAbelianCocycles₃

open TensorCat.SpinRefinableSanity (homGrading)

attribute [local instance] fact_prime_seventeen

/-- The braiding `4 ^ (a d)` of `(a, b)` with `(c, d)`: the toric code of `ℤ/4`, as `4` has
order `4`. -/
noncomputable def toricFour :
    mulAbelianCocycles₃ (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) (ZMod 17)ˣ :=
  ofBicharacter (fun g h =>
      (⟨4, 13, by decide, by decide⟩ : (ZMod 17)ˣ) ^ (g.1.toAdd.val * h.2.toAdd.val))
    (by decide +kernel) (by decide +kernel)

/-- The degrees in `ℤ/4` of the toric code of `ℤ/4`, the monodromy with the class `(1, 2)`: the
degree of `(a, b)` is `b + 2 a`, and `(1, 2)` has twist `-1`. -/
def degFour : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) →* Multiplicative (ZMod 4) where
  toFun g := g.2 * g.1 ^ 2
  map_one' := by simp
  map_mul' a b := by simp [mul_pow, mul_mul_mul_comm]

/-- Value, `d = 4`.  On the unknot with framing `1` only the part of degree `d / 2 = 2` survives,
with the whole Gauss sum `4`. -/
theorem isGradedEvaluation_spinFour_oneFramed : ∀ (d : Fin 1 → Multiplicative (ZMod 4))
    (F : ZMod 17),
    IsGradedEvaluation (ZMod 17) (VecG.twist toricFour) (homGrading toricFour degFour).deg
      (⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) d F ↔
      F = if d 0 = Multiplicative.ofAdd 2 then 4 else 0 := by
  intro d F
  rw [isGradedEvaluation_vecG_iff]
  refine Eq.congr_right ?_
  simp only [TensorCat.SpinRefinableSanity.deg_homGrading]
  generalize d 0 = x
  revert x
  decide

/-- Both Gauss sums are `4`. -/
theorem gaussSum_toricFour (ε : ℤˣ) : gaussSum (ZMod 17) (VecG.twist toricFour) ε = 4 := by
  rw [VecG.gaussSum_twist]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [← Units.val_inv_eq_inv_val] <;> decide

/-- Value, `d = 4`.  The `Spin_4` structure of the 3-sphere has the value `1`: from the unknot with
framing `1` it gets the part of degree `2`. -/
theorem isStabilisedSpinValue_spinFour_sphere : ∀
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀
      (Multiplicative.ofAdd (2 : ZMod 4))),
    IsStabilisedSpinValue (ZMod 17) (VecG.twist toricFour) (homGrading toricFour degFour).deg
      σ 1 := by
  intro _ p₀ σ
  let φ : ℤˣ →* Multiplicative (ZMod 4) :=
    { toFun := fun u => if u = 1 then 1 else Multiplicative.ofAdd 2
      map_one' := if_pos rfl
      map_mul' := by decide }
  have hone := fun q => (Nat.card_eq_one_iff_unique.1
    (Manifold.GeneralisedSpinStructure.natCard_sphere_three
      (c := Multiplicative.ofAdd (2 : ZMod 4)) (by decide) q)).1
  have key : ∀ (q : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (τ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) q
        (Multiplicative.ofAdd (2 : ZMod 4)))
      (s : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) q (-1 : ℤˣ)),
      τ.1 = φ.comp s.1 := fun q τ s => congrArg Subtype.val ((hone q).elim τ ⟨φ.comp s.1,
        Manifold.GeneralisedSpinStructure.isGeneralisedSpinClass_map φ s⟩)
  have hspin := fun q => (Nat.card_eq_one_iff_unique.1
    (Manifold.GeneralisedSpinStructure.natCard_sphere_three (c := (-1 : ℤˣ)) (by decide) q)).2
  obtain ⟨σ₁⟩ := hspin p₀
  obtain ⟨hT, h⟩ := Kirby.SurgeryMeridianSanity.isMeridianValue_oneFramed_iff p₀ σ₁ (-1)
  obtain ⟨⟨q₀, σ₀, hσ₀, γ, γ', hγ, hi, hu, hu'⟩, hall⟩ := h.2 rfl
  have hm : σ.IsMeridianValue (Kirby.fullTwistSphere (-1)) (Knot.SphereTube.tube 1) 0
      (Multiplicative.ofAdd (2 : ZMod 4)) := by
    refine ⟨⟨q₀, φ.comp σ₀, Manifold.GeneralisedSpinStructure.isGeneralisedSpinClass_map φ
      ⟨σ₀, hσ₀⟩, γ, γ', hγ, hi, hu, hu'⟩, ?_⟩
    intro q τ hτ e e' he hie v v' hv hv'
    obtain ⟨s⟩ := hspin q
    rw [key p₀ σ σ₁, show τ = φ.comp s.1 from key q ⟨τ, hτ⟩ s]
    show φ (σ₁.1 v') = φ (-1) * φ (s.1 v)
    rw [hall q s.1 s.2 e e' he hie v v' hv hv', map_mul]
  refine ⟨1, _, _, _, fun _ => Multiplicative.ofAdd 2, _, hT,
    fun i => by rw [Subsingleton.elim i 0]; exact hm,
    (isGradedEvaluation_spinFour_oneFramed _ _).2 rfl, ?_⟩
  rw [if_pos rfl, stabilisedEvaluation, Matrix.posInertia_of_subsingleton _ 0,
    Matrix.negInertia_of_subsingleton _ 0, Matrix.map_apply,
    linkingMatrix_greatCircle (1 : ℤ) 0 0, gaussSum_toricFour, gaussSum_toricFour]
  norm_num
  exact (div_self (by decide)).symm

end SpinFour

end ReshetikhinTuraev.RefinedSanity
