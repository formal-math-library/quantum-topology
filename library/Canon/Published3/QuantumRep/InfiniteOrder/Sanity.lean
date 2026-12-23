/-
Tests for mapping classes of infinite order in the quantum SU(2) representations.
-/
import Canon.Published3.QuantumRep.InfiniteOrder
import Canon.Lemmas.Links3.QuantumRep.TwistPair
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.InfiniteImage.Range

/-!
# Tests for mapping classes of infinite order in the quantum SU(2) representations

Without marked points only the colours of the boundary circles matter, and on a closed surface no
colours are left.  A class of finite order has infinite order for no colours, and colours must be
taken from the given set.  On the standard surface of genus `g ≥ 2` the product of the Dehn twist
about one curve with the inverse Dehn twist about another has infinite order at all large levels.  A
class with the property of Andersen, Masbaum and Ueno for the SU(2) and SO(3) theories has it for
the SU(2) theory.
-/

noncomputable section

namespace Published3.QuantumRep.InfiniteOrderTest

open scoped Manifold ContDiff
open _root_.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- Without marked points a class acts trivially exactly when the framed links that it moves change
by relations of the operator space. -/
theorem rep_eq_one_iff (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    (φ : Surface.Mod o (∅ : Set S)) :
    rep o ∅ A c d φ = 1 ↔ ∀ f : Surface.diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ →
        ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
          shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
            Skein.SkeinModule.mk
                (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A L -
              Skein.SkeinModule.mk
                (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A L' ∈
              relations
                (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A c d := by
  constructor
  · intro h f hf L L' hL
    refine (Submodule.Quotient.eq _).1 ?_
    have h1 := rep_mk_of_shadow (A := A) (c := c) (preservesColours_empty d φ) f hf hL
    rw [h] at h1
    exact h1
  · exact fun h => rep_eq_of_isInducedBy (preservesColours_empty d φ) fun f hf L L' hL =>
      (Submodule.Quotient.eq _).2 (h f hf L L' hL)

/-- Without marked points the colours of the points of the surface do not matter. -/
theorem isOfFinOrder_rep_iff (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    (φ : Surface.Mod o (∅ : Set S)) :
    IsOfFinOrder (rep o ∅ A c d φ) ↔ IsOfFinOrder (rep o ∅ A c 0 φ) := by
  have hm : ∀ d' : S → ℕ, markedPointRelators
      (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A d' = ∅ := fun d' =>
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, he, _⟩ => he
  have hone : ∀ ψ : Surface.Mod o (∅ : Set S), rep o ∅ A c d ψ = 1 ↔ rep o ∅ A c 0 ψ = 1 :=
    fun ψ => by simp only [rep_eq_one_iff, relations, hm]
  have hpow : ∀ (d' : S → ℕ) (n : ℕ), rep o ∅ A c d' φ ^ n = rep o ∅ A c d' (φ ^ n) :=
    fun d' n => (map_pow (repHom o ∅ A c d' (preservesColours_empty d')) φ n).symm
  simp only [isOfFinOrder_iff_pow_eq_one, hpow, hone]

/-- **No marked points.**  The class has infinite order for some colours exactly when it has so for
some colours of the boundary circles. -/
theorem colouring_iff (A : ℂˣ) (Q : Finset ℕ) (φ : Surface.Mod o (∅ : Set S)) :
    HasInfiniteOrderColouring o ∅ φ A Q ↔ ∃ c : ConnectedComponents (I.boundary S) → ℕ,
      (∀ b, c b ∈ Q) ∧ ¬ IsOfFinOrder (rep o ∅ A c 0 φ) :=
  ⟨fun ⟨c, d, _, hc, _, h⟩ => ⟨c, hc, fun hf => h ((isOfFinOrder_rep_iff A c d φ).2 hf)⟩,
    fun ⟨c, hc, h⟩ => ⟨c, 0, fun _ _ _ _ => rfl, hc, fun _ hp => hp.elim, h⟩⟩

/-- **Closed surfaces.**  Without boundary and marked points there is nothing to colour. -/
theorem colouring_iff_of_boundaryless [I.Boundaryless] (A : ℂˣ) (Q : Finset ℕ)
    (φ : Surface.Mod o (∅ : Set S)) :
    HasInfiniteOrderColouring o ∅ φ A Q ↔ ¬ IsOfFinOrder (rep o ∅ A 0 0 φ) := by
  have hb : IsEmpty (ConnectedComponents (I.boundary S)) := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact ⟨fun x => Quotient.inductionOn x fun y => y.2⟩
  rw [colouring_iff]
  exact ⟨fun ⟨c, _, h⟩ => Subsingleton.elim c 0 ▸ h, fun h => ⟨0, fun b => hb.elim b, h⟩⟩

/-- A class of finite order has infinite order for no colours. -/
theorem not_colouring_of_isOfFinOrder {φ : Surface.Mod o P} (hφ : IsOfFinOrder φ) (A : ℂˣ)
    (Q : Finset ℕ) : ¬ HasInfiniteOrderColouring o P φ A Q := by
  rintro ⟨c, d, h, -, -, hinf⟩
  let G : Subgroup (Surface.Mod o P) :=
    { carrier := {ψ | PreservesColours d ψ}
      one_mem' := mul_inv_cancel φ ▸ PreservesColours.mul h (PreservesColours.inv h)
      mul_mem' := PreservesColours.mul
      inv_mem' := PreservesColours.inv }
  let ρ : G →* (OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d) :=
    { toFun ψ := rep o P A c d ψ ψ.2
      map_one' := rep_one _
      map_mul' ψ χ := rep_mul ψ.2 χ.2 }
  exact hinf (ρ.isOfFinOrder (x := ⟨φ, h⟩) (Submonoid.isOfFinOrder_coe.1 hφ))

/-- A class of finite order does not have infinite order at large levels. -/
theorem not_largeLevels_of_isOfFinOrder {φ : Surface.Mod o P} (hφ : IsOfFinOrder φ) :
    ¬ HasInfiniteOrderAtLargeLevels o P φ := by
  rintro ⟨r, h⟩
  exact not_colouring_of_isOfFinOrder hφ _ _ (h (r + 1) (by omega) _
    ((Complex.isPrimitiveRoot_exp (4 * (r + 1)) (by omega)).isUnit_unit (by omega)))

/-- The colours are taken from the given set: if it is empty, there is neither a boundary nor a
marked point. -/
theorem eq_empty_of_colouring {φ : Surface.Mod o P} {A : ℂˣ}
    (h : HasInfiniteOrderColouring o P φ A ∅) : I.boundary S = ∅ ∧ P = ∅ := by
  obtain ⟨c, d, -, hc, hd, -⟩ := h
  exact ⟨Set.eq_empty_of_forall_notMem fun x hx => by simpa using hc (ConnectedComponents.mk ⟨x, hx⟩),
    Set.eq_empty_of_forall_notMem fun p hp => by simpa using hd p hp⟩

/-- **A class of infinite order at all large levels.**  On the standard surface of genus `g ≥ 2`
such a class is the Dehn twist about the curve separating the first two holes from the others, times
the inverse of the Dehn twist about the meridian curve between the first two holes. -/
theorem largeLevels_twistPair {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    HasInfiniteOrderAtLargeLevels (Surface.standardOrientation g) (∅ : Set (Surface.standard g))
      (QuotientGroup.mk (Surface.StandardModel.neckDehnTwist hg hε *
        (Surface.StandardModel.bridgeDehnTwist hg hε hε')⁻¹)) := by
  refine ⟨11, fun r hr A hA => (colouring_iff_of_boundaryless _ _ _).2 ?_⟩
  have h4 : IsPrimitiveRoot ((A : ℂ) ^ 4) r :=
    (IsPrimitiveRoot.coe_units_iff.2 hA).pow (by omega) rfl
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨m, hm, h⟩
  refine rep_mk_pow_ne_one_of_actsWithInfiniteOrder
    (actsWithInfiniteOrder_twistPair hg hε hε' (by omega) h4) hm ?_
  rw [← h]
  exact map_pow (repHom _ ∅ A 0 0 (preservesColours_empty 0)) _ m

/-- The property of Andersen, Masbaum and Ueno for the SU(2) and SO(3) theories together contains
the one for the SU(2) theory. -/
theorem largeLevels_of_satisfiesAMU {φ : Surface.Mod o P} (h : Export.SatisfiesAMU o P φ) :
    HasInfiniteOrderAtLargeLevels o P φ :=
  h.1

end Published3.QuantumRep.InfiniteOrderTest

end
