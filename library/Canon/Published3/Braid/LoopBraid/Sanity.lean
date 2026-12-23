/-
Tests for the geometric braid of a loop of configurations.
-/
import Canon.Published3.Braid.LoopBraid
import Canon.Published3.ConfigurationSpace.StrandLoop.Sanity

/-!
# Tests for the geometric braid of a loop of configurations

* The constant loop has the straight braid, and the loop given by the strands of a geometric braid
  has that braid.
* The braid of a half twist turns counterclockwise: of two points that start at `1` and `2` the
  second one rises.
* The homomorphism to the group of geometric braids is bijective: the braid group is the fundamental
  group of the space of unordered configurations.
-/

namespace Published3.LoopBraidSanity

open Function MulOpposite Set unitInterval
open Braid

variable {n : ℕ}

/-- A point at a time lies on the braid of a loop exactly when it belongs to the configuration of
the loop at that time. -/
theorem mem_carrier_loopBraid (γ : Path (planeBase n) (planeBase n)) (z : ℂ) (t : I) :
    (z, t) ∈ (loopBraid γ).carrier ↔ z ∈ configurationPoints (γ t) :=
  Iff.rfl

/-- The constant loop has the straight braid. -/
theorem loopBraid_refl : loopBraid (Path.refl (planeBase n)) = PlaneBraid.straight n :=
  PlaneBraid.ext rfl

/-- The reversed loop has the braid turned upside down. -/
theorem loopBraid_symm (γ : Path (planeBase n) (planeBase n)) :
    loopBraid γ.symm = (loopBraid γ).reverse :=
  PlaneBraid.ext rfl

/-- A configuration with the points `1, …, n` is the base point. -/
theorem mk_eq_planeBase {w : TopCat.configurationSpace (Fin n) ℂ} (h : range w.1 = braidEnds n) :
    UnorderedConfigurationSpace.mk w = planeBase n :=
  StrandLoopSanity.configurationPoints_injective h

/-- Every geometric braid is the braid of the loop given by its strands. -/
theorem exists_loopBraid_eq (β : PlaneBraid n) : ∃ γ, loopBraid γ = β := by
  obtain ⟨f, hf, rfl⟩ := β.exists_eq_ofStrands
  exact ⟨strandLoop (planeBase n) (fun i => ⟨f i, hf.continuous i⟩) hf.injective
    (mk_eq_planeBase hf.range_zero) (mk_eq_planeBase hf.range_one), PlaneBraid.ext rfl⟩

/-- Loops are homotopic exactly when their geometric braids are. -/
theorem homotopic_loopBraid_iff {γ γ' : Path (planeBase n) (planeBase n)} :
    (loopBraid γ).Homotopic (loopBraid γ') ↔ γ.Homotopic γ' := by
  refine ⟨fun ⟨g, hc, hg, h0, h1⟩ => ?_, homotopic_loopBraid⟩
  have key : ∀ (s : I) (γ : Path (planeBase n) (planeBase n)),
      strandGraph (fun i t => g i (s, t)) = (loopBraid γ).carrier → ∀ t,
        UnorderedConfigurationSpace.mk ⟨fun i => g i (s, t), (hg s).injective t⟩ = γ t :=
    fun s γ h t => StrandLoopSanity.configurationPoints_injective
      (Set.ext fun z => Set.ext_iff.1 h (z, t))
  exact ⟨{
    toFun := fun p => UnorderedConfigurationSpace.mk ⟨fun i => g i p, (hg p.1).injective p.2⟩
    continuous_toFun := UnorderedConfigurationSpace.continuous_mk.comp
      (UnorderedConfigurationSpace.continuous_tuple hc)
    map_zero_left := key 0 γ h0
    map_one_left := key 1 γ' h1
    prop' := by
      rintro s t (rfl | rfl)
      · exact (mk_eq_planeBase (hg s).range_zero).trans γ.source.symm
      · exact (mk_eq_planeBase (hg s).range_one).trans γ.target.symm }⟩

/-- The homomorphism sends the class of a loop to the class of its graph. -/
theorem loopBraidHom_class (γ : Path (planeBase n) (planeBase n)) :
    loopBraidHom n (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      PlaneBraidGroup.mk (loopBraid γ) :=
  rfl

/-- The fundamental group of the space of unordered configurations of `n` points of the plane is
the group of geometric braids on `n` strands. -/
theorem bijective_loopBraidHom (n : ℕ) : Bijective (loopBraidHom n) := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    induction x using Quotient.inductionOn with | _ γ
    induction y using Quotient.inductionOn with | _ γ'
    exact congrArg op (Quotient.sound
      (homotopic_loopBraid_iff.1 (PlaneBraidGroup.mk_eq_mk_iff.1 h)))
  · rintro ⟨β⟩
    obtain ⟨γ, rfl⟩ := exists_loopBraid_eq β
    exact ⟨op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)), rfl⟩

/-- After a quarter of the time of the half twist of the points `1` and `2` the point that started
at `2` is above the real line: the braid turns counterclockwise. -/
theorem mem_loopBraid_halfTwistLoop :
    ((3 / 2 : ℂ) + 1 / 2 * Complex.exp (Real.pi / 4 * Complex.I),
      (⟨1 / 4, by norm_num, by norm_num⟩ : I)) ∈ (loopBraid (halfTwistLoop (n := 2) 0)).carrier := by
  refine ⟨1, ?_⟩
  simp only [halfTwistPoints, slot, Fin.val_one, Fin.val_zero, one_ne_zero, if_false, zero_add,
    if_true]
  push_cast
  ring_nf

end Published3.LoopBraidSanity
