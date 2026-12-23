import Canon.HomologyCylinder.Surface
import Canon.Published3.Surface.BoundaryAut
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-!
# Tests of the automorphisms that fix the boundary word

The twist about the boundary circle lies in the Torelli group. In genus one, a Dehn twist about a
curve that does not separate fixes the boundary word but not the homology; exchanging the two
generators reverses the boundary word, and conjugation by a generator moves it. On a surface with
standard generators the two groups are the group of the automorphisms that fix the loops in the
boundary and the first term of the Johnson filtration.
-/

namespace Published3.BoundaryAutSanity

open FreeGroup (of)

/-- Conjugation by the boundary word, the Dehn twist about the boundary circle, lies in the Torelli
group. -/
theorem conj_mem_torelli (g : ℕ) :
    MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord g)) ∈ BoundaryAut.torelli g := by
  refine ⟨MulAction.mem_stabilizer_iff.2 ?_, fun x => ?_⟩
  · change MulAut.conj _ _ = _
    rw [MulAut.conj_apply, mul_inv_cancel_right]
  · rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]

/-- The boundary twist of a surface of genus one is not trivial. -/
theorem conj_ne_one : MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord 1)) ≠ 1 := by
  intro h
  have h1 := DFunLike.congr_fun h (of (0, 0))
  revert h1
  decide

/-- The Torelli group is part of the group of the automorphisms that fix the boundary word. -/
theorem torelli_le (g : ℕ) : BoundaryAut.torelli g ≤ BoundaryAut g :=
  fun _ h => h.1

/-- The Dehn twist of genus one with `a ↦ a b` and `b ↦ b`. -/
def twist : MulAut (FreeGroup (Fin 1 × Fin 2)) :=
  (FreeGroup.lift fun x => if x.2 = 0 then of x * of (x.1, 1) else of x).toMulEquiv
    (FreeGroup.lift fun x => if x.2 = 0 then of x * (of (x.1, 1))⁻¹ else of x)
    (FreeGroup.ext_hom _ _ (by decide)) (FreeGroup.ext_hom _ _ (by decide))

/-- The Dehn twist fixes the boundary word `a b a⁻¹ b⁻¹`, but it is not in the Torelli group. -/
theorem twist_mem : twist ∈ BoundaryAut 1 ∧ twist ∉ BoundaryAut.torelli 1 := by
  refine ⟨MulAction.mem_stabilizer_iff.2 (by decide), fun h => ?_⟩
  have h1 := congrArg (Abelianization.lift (FreeGroup.lift fun x : Fin 1 × Fin 2 =>
    Multiplicative.ofAdd (if x.2 = 1 then (1 : ℤ) else 0))) (h.2 (of (0, 0)))
  rw [Abelianization.lift_apply_of, Abelianization.lift_apply_of] at h1
  revert h1
  decide

/-- Exchanging the two generators does not fix the boundary word, and neither does conjugation by a
generator. -/
theorem not_mem :
    FreeGroup.freeGroupCongr (Equiv.prodCongr (Equiv.refl (Fin 1)) (Equiv.swap 0 1)) ∉ BoundaryAut 1 ∧
      MulAut.conj (of (0, 0)) ∉ BoundaryAut 1 := by
  constructor <;> rw [BoundaryAut, MulAction.mem_stabilizer_iff] <;> decide

/-- In genus zero, for a disc, the group is trivial. -/
theorem subsingleton_zero : Subsingleton (BoundaryAut 0) :=
  ⟨fun _ _ => Subtype.ext (MulEquiv.ext fun _ => Subsingleton.elim _ _)⟩

section Surface

variable {g : ℕ} (S : Surface.OneBoundary g)
  (μ : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g × Fin 2))

/-- A surface with one boundary circle: if a loop that generates the fundamental group of the
boundary is the boundary word in standard generators, then the automorphisms that fix the boundary
word are those that fix every loop in the boundary. -/
theorem mem_iff_mem_boundaryStabilizer
    (γ : FundamentalGroup S.boundary ⟨S.basepoint, S.basepoint_mem⟩)
    (hγ : ∀ x, x ∈ Subgroup.zpowers γ)
    (hμ : μ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S.boundary, S.carrier))
        ⟨S.basepoint, S.basepoint_mem⟩ γ) = FreeGroup.mk (FlatConnection.surfaceWord g))
    (φ : MulAut (FundamentalGroup S.carrier S.basepoint)) :
    MulAut.congr μ φ ∈ BoundaryAut g ↔ φ ∈ S.boundaryStabilizer := by
  have h1 (y) : MulAut.congr μ φ • μ y = μ (φ y) :=
    congrArg (fun z => μ (φ z)) (μ.symm_apply_apply y)
  rw [BoundaryAut, MulAction.mem_stabilizer_iff, ← hμ, h1, μ.apply_eq_iff_eq,
    Surface.OneBoundary.boundaryStabilizer, mem_fixingSubgroup_iff]
  refine ⟨?_, fun h => h _ ⟨γ, rfl⟩⟩
  rintro h _ ⟨x, rfl⟩
  obtain ⟨n, rfl⟩ := hγ x
  rw [map_zpow]
  exact (map_zpow φ _ n).trans (congrArg (· ^ n) h)

/-- In this situation the mapping class of a homeomorphism lies in the Torelli group if and only if
it lies in the first term of the Johnson filtration. -/
theorem mem_torelli_iff_inJohnsonTerm
    (γ : FundamentalGroup S.boundary ⟨S.basepoint, S.basepoint_mem⟩)
    (hγ : ∀ x, x ∈ Subgroup.zpowers γ)
    (hμ : μ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S.boundary, S.carrier))
        ⟨S.basepoint, S.basepoint_mem⟩ γ) = FreeGroup.mk (FlatConnection.surfaceWord g))
    (φ : S.homeoGroup) :
    MulAut.congr μ (S.loopAut φ).1 ∈ BoundaryAut.torelli g ↔ S.InJohnsonTerm 1 φ := by
  have h1 : MulAut.congr μ (S.loopAut φ).1 ∈ BoundaryAut g :=
    (mem_iff_mem_boundaryStabilizer S μ γ hγ hμ _).2 (S.loopAut φ).2
  have h2 : S.InJohnsonTerm 1 φ ↔ ∀ x, ((S.loopAut φ).1 x)⁻¹ * x ∈
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 1 := by
    refine ⟨fun h x => QuotientGroup.eq.1 (DFunLike.congr_fun h (QuotientGroup.mk x)),
      fun h => MonoidHom.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact QuotientGroup.eq.2 (h x)
  have h3 (x) : Abelianization.of (MulAut.congr μ (S.loopAut φ).1 (μ x)) =
      Abelianization.of (μ x) ↔ ((S.loopAut φ).1 x)⁻¹ * x ∈ commutator _ := by
    have h4 : MulAut.congr μ (S.loopAut φ).1 (μ x) = μ ((S.loopAut φ).1 x) :=
      congrArg (fun z => μ ((S.loopAut φ).1 z)) (μ.symm_apply_apply x)
    rw [h4, ← abelianizationCongr_of μ, ← abelianizationCongr_of μ, EquivLike.apply_eq_iff_eq]
    exact QuotientGroup.eq
  rw [h2, Subgroup.top_lowerCentralSeries_one]
  exact ⟨fun h x => (h3 x).1 (h.2 (μ x)),
    fun h => ⟨h1, μ.surjective.forall.2 fun x => (h3 x).2 (h x)⟩⟩

end Surface

end Published3.BoundaryAutSanity
