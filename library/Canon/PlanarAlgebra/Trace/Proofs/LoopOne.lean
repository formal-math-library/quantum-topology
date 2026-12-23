import Canon.PlanarAlgebra.Trace.Statements
import Canon.Lemmas.PlanarAlgebra.LoopParameterOne
import Canon.Lemmas.Subfactor.ConstantTower
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Subfactor.Witnesses.GroupVonNeumann

/-!
# Planar algebras give subfactors: loop parameter one

A spherical C*-planar algebra of loop parameter `1` has the scalars as every level.  It is the
planar algebra of the inclusion `M ⊆ M` of a factor `M` of type II₁ in itself: the Jones tower
is constant, its Jones projections are the unit, every relative commutant is the centre of `M`,
that is, the scalars, and the conditional expectations are the identity.  The factor used is the
group von Neumann algebra of the group of all permutations of the natural numbers.
-/

open scoped ENNReal
open Subfactor

universe u v

namespace PlanarAlgebraB

/-- **Planar algebras give subfactors, loop parameter one.**  A spherical C*-planar algebra `Φ`
whose loop parameter `δ` is `1` is the planar algebra of the inclusion `M ⊆ M` of a factor `M`
of type II₁: the constant tower of `M` in the bounded operators of its Hilbert space, with Jones
projections `1`, is a Jones tower of index `δ ^ 2`, and there are algebra isomorphisms `Ω i` of
its relative commutants, all equal to the centre of `M`, onto the levels of `Φ` with the
properties (i)–(vii) of Jones's theorem. -/
theorem exists_jonesTower_of_loopParameter_eq_one {L : ℕ → Type u} {P : ℕ → Type v}
    [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
    [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} (Φ : Presentation ℂ L P incl)
    (hs : Φ.IsSpherical) (hc : Φ.IsCStar) (δ : ℝ) (hδ : δ = 1)
    (hloop : Φ.loopParameter false = (δ : ℂ)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (Ω : ∀ i, relativeCommutant (T 0) (T i) ≃ₐ[ℂ] P i),
      IsJonesTower N M T e tr ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)) (x' : relativeCommutant (T 0) (T (i + 1))),
        (x' : B) = x → Ω (i + 1) x' = incl i (Ω i x)) ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)), Φ.trace i (Ω i x) = tr x) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ x : relativeCommutant (T 0) (T i),
        (x : B) ∈ relativeCommutant (T 1) (T i) ↔ Ω i x ∈ Φ.straight 1 i) ∧
      (∀ i : ℕ, 1 ≤ i → ∃ x : relativeCommutant (T 0) (T (i + 1)), (x : B) = e i ∧
        Ω (i + 1) x =
          (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i))) ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2) ∧
      (∀ i : ℕ,
        (∃ E : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
          (relativeCommutant (T 0) (T (i + 1))) E) ∧
        ∀ E : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
            (relativeCommutant (T 0) (T (i + 1))) E →
          ∀ (x : relativeCommutant (T 0) (T (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : relativeCommutant (T 0) (T (i + 1)), (x' : B) = E x ∧
              Ω (i + 1) x' =
                (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y)) ∧
      ∀ i : ℕ,
        (∃ E : B → B, IsTraceExpectation tr (T i) (T (i + 1)) E) ∧
        ∀ E : B → B, IsTraceExpectation tr (T i) (T (i + 1)) E →
          ∀ (x : relativeCommutant (T 0) (T (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : relativeCommutant (T 0) (T i), (x' : B) = E x ∧
              Ω i x' = (δ : ℂ)⁻¹ • Φ.toFun i (MonoidAlgebra.mapDomain TangleB.closeRight y) := by
  subst hδ
  rw [Complex.ofReal_one] at hloop
  obtain ⟨H, _, _, _, M, hM⟩ : ∃ (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (M : VonNeumannAlgebra H),
      M.IsIIOneFactor :=
    ⟨_, _, _, _, _, GroupVonNeumann.isIIOneFactor_groupVN_perm_nat⟩
  obtain ⟨tr, hJ⟩ := exists_isJonesTower_const hM
  have hA := hJ.isAlgebraic
  have hcomm : ∀ a ∈ M.toStarSubalgebra, ∀ b ∈ M.toStarSubalgebra, tr (a * b) = tr (b * a) :=
    hA.tr_mul_comm 0
  have hpos : ∀ y ∈ M.toStarSubalgebra, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star y * y) = r :=
    hA.tr_star_mul_self_pos 0
  have hle : relativeCommutant M.toStarSubalgebra M.toStarSubalgebra ≤ M.toStarSubalgebra :=
    inf_le_right
  have hid : ∀ S : StarSubalgebra ℂ (H →L[ℂ] H), S ≤ M.toStarSubalgebra →
      IsTraceExpectation tr S S id := fun S h =>
    ⟨le_rfl, fun _ hx => ⟨hx, fun _ _ => rfl⟩, fun a ha b hb => hcomm a (h ha) b (h hb),
      fun y hy => hpos y (h hy)⟩
  obtain ⟨Ω, hΩ1, hΩ2, hΩ3, hΩ4, hΩ6, hΩ7⟩ :=
    hc.exists_algEquiv_relativeCommutant_of_loopParameter_eq_one hs hloop hA.tr_one
      (Tower.exists_eq_smul_one_of_mem_relativeCommutant_one hJ)
  refine ⟨H, inferInstance, inferInstance, inferInstance, M, M, H →L[ℂ] H, inferInstance,
    inferInstance, inferInstance, inferInstance, fun _ => M.toStarSubalgebra,
    fun k => if k = 0 then 0 else 1, tr, Ω, hJ, fun i x x' h => ?_, hΩ2,
    fun i _ x => ⟨fun _ => hΩ3 i x, fun _ => x.2⟩, fun i hi => ⟨1, (if_neg ?_).symm, ?_⟩, ?_,
    fun i => ⟨⟨id, hid _ hle⟩, fun E hE x y hy => ⟨x, (hE.apply_eq_self x.2).symm, ?_⟩⟩,
    fun i => ⟨⟨id, hid _ le_rfl⟩,
      fun E hE x y hy => ⟨x, (hE.apply_eq_self (hle x.2)).symm, ?_⟩⟩⟩
  · rw [Subtype.ext h]
    exact hΩ1 i x
  · omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [Complex.ofReal_one, inv_one, one_smul]
    exact hΩ4 j
  · rw [jonesIndex_self hM.2.2, one_pow, ENNReal.ofReal_one]
  · rw [Complex.ofReal_one, inv_one, one_smul]
    exact hΩ6 i x y hy
  · rw [Complex.ofReal_one, inv_one, one_smul]
    exact hΩ7 i x y hy

end PlanarAlgebraB
