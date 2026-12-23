import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDualGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.CharacterDualExists
import Canon.Other.Proofs.Lemmas.StableHomotopy.KillHomotopy
import Canon.Other.Proofs.Lemmas.StableHomotopy.Fractions
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreSequence
import Mathlib.GroupTheory.Divisible
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Existence of the Anderson dual of the sphere spectrum

The connective cover of the spectrum that represents the characters with values in `ℂ` is the
Eilenberg–MacLane spectrum of `ℂ`. The exponential is then a character with values in `ℂ^×`, so a
class of maps to `IC^×`, and this class is an honest map after a change of the source by a stable
equivalence.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy Spectrum

/-- The fibre of a map that removes the stable homotopy in degrees at least zero, and keeps the
negative ones, is an Eilenberg–MacLane spectrum when the source has none in positive degrees. -/
theorem isEilenbergMacLane_homotopyFibre {A : Type} [AddCommGroup A] {K P : Spectrum} (p : K ⟶ P)
    {θ : K.StableHomotopyGroup 0 → A} (hθ : K.IsAdditive 0 θ) (hbij : Function.Bijective θ)
    (hK : ∀ k : ℤ, 0 < k → Subsingleton (K.StableHomotopyGroup k))
    (hP : ∀ k : ℤ, 0 ≤ k → Subsingleton (P.StableHomotopyGroup k))
    (hp : ∀ k : ℤ, k < 0 → Function.Bijective (stableHomotopyMap p k)) :
    IsEilenbergMacLane A (homotopyFibre p) (θ ∘ stableHomotopyMap (fibreProjection p) 0) := by
  let π := AddMonoidHom.mk' (stableHomotopyMap (fibreProjection p) 0) (stableHomotopyMap_add _)
  refine ⟨fun n m h f g => ?_, hbij.comp ⟨?_, fun c => ?_⟩, fun k hk => ?_⟩
  · exact (congrArg (hθ.toAddMonoidHom.comp π) (mk_add_mk h f g).symm).trans
      ((hθ.toAddMonoidHom.comp π).map_add _ _)
  · refine (injective_iff_map_eq_zero π).2 fun c hc => ?_
    obtain ⟨d, rfl⟩ := exists_fibreBoundary_eq p c hc
    have := hP (0 + 1) (by norm_num)
    have := (P.loopHomotopyEquiv 0).subsingleton
    rw [Subsingleton.elim d 0]
    exact stableHomotopyMap_zero _ _
  · exact exists_fibreProjection_eq p (n := 1) (m := 1) c rfl ((hP 0 le_rfl).elim _ _)
  rcases lt_or_gt_of_ne hk with hk | hk
  · refine subsingleton_of_forall_eq 0 fun c => ?_
    obtain ⟨d, rfl⟩ := exists_fibreBoundary_eq p c <| (hp k hk).1 <|
      (stableHomotopyMap_fibreProjection p k c).trans (stableHomotopyMap_zero p k).symm
    rcases lt_or_ge (k + 1) 0 with h | h
    · obtain ⟨x, hx⟩ := (hp _ h).2 (P.loopHomotopyEquiv k d)
      have e := boundaryHom_map p k x
      rw [hx] at e
      exact (congrArg (stableHomotopyMap (fibreBoundary p) k)
        (Equiv.symm_apply_apply _ d)).symm.trans e
    · have := hP _ h
      have := (P.loopHomotopyEquiv k).subsingleton
      rw [Subsingleton.elim d 0]
      exact stableHomotopyMap_zero _ _
  · exact subsingleton_stableHomotopy_homotopyFibre p (hK k hk) (hP _ (by omega))

/-- A stable equivalence into an Eilenberg–MacLane spectrum makes its source one. -/
theorem IsEilenbergMacLane.of_stableEquivalence {A : Type} [AddCommGroup A] {X H : Spectrum}
    {ι : H.StableHomotopyGroup 0 → A} (h : IsEilenbergMacLane A H ι) {s : X ⟶ H}
    (hs : stableEquivalences s) :
    IsEilenbergMacLane A X (ι ∘ stableHomotopyMap s 0) := by
  refine ⟨fun n m hm f g => ?_, h.2.1.comp (hs 0),
    fun k hk => have := h.2.2 k hk; (hs k).1.subsingleton⟩
  exact (congrArg (ι ∘ stableHomotopyMap s 0) (mk_add_mk hm f g).symm).trans
    ((congrArg ι (stableHomotopyMap_add s _ _)).trans (h.1.map_add _ _))

/-- The exponential as a homomorphism onto the non-zero complex numbers. -/
theorem exists_exp_addMonoidHom :
    ∃ f : ℂ →+ Additive ℂˣ, Function.Surjective f ∧
      ∀ z, ((f z).toMul : ℂ) = Complex.exp z :=
  ⟨AddMonoidHom.mk' (fun z => Additive.ofMul (Units.mk0 _ (Complex.exp_ne_zero z)))
      fun a b => Additive.toMul.injective (Units.ext (Complex.exp_add a b)),
    fun x => ⟨Complex.log x.toMul, Additive.toMul.injective
      (Units.ext (Complex.exp_log x.toMul.ne_zero))⟩,
    fun _ => rfl⟩

/-- The Anderson dual of the sphere spectrum exists. -/
theorem exists_isAndersonDual :
    ∃ J : Spectrum, IsAndersonDual J := by
  obtain ⟨f, hf, hexp⟩ := exists_exp_addMonoidHom
  let : DivisibleBy ℂ ℕ := AddGroup.divisibleByNatOfDivisibleByInt ℂ
  let : DivisibleBy (Additive ℂˣ) ℕ := hf.divisibleBy f fun a n => map_nsmul f n a
  obtain ⟨C, θC, hθC, hC⟩ := exists_characterDual ℂ
  obtain ⟨K, θ, hθ, hK⟩ := exists_characterDual (Additive ℂˣ)
  have hH := isEilenbergMacLane_homotopyFibre ((toKillAbove 0).app C) hθC
    (bijective_of_characters hθC hC)
    (fun k hk => subsingleton_of_characters (fun B => (hC B).injOn) hk)
    (fun k hk => subsingleton_killAbove (by exact_mod_cast hk))
    fun k hk => bijective_toKillAbove (by exact_mod_cast hk)
  obtain ⟨u, -, hu⟩ := (hK _).surjOn (show Spectrum.IsAdditive _ 0
      (f ∘ (θC ∘ stableHomotopyMap (fibreProjection ((toKillAbove 0).app C)) 0)) from
    fun n m h a b => (congrArg f (hH.1 n m h a b)).trans (f.map_add _ _))
  obtain ⟨X, s, e, hs, he⟩ := exists_roof u
  refine ⟨homotopyFibre e, X, K, e, _, θ, hH.of_stableEquivalence hs, ⟨hθ, hK⟩, fun c => ?_,
    ⟨Iso.refl _⟩⟩
  have h : θ (stableHomotopyMap e 0 c) = _ :=
    (congrArg θ ((inducedMap_Q e 0 c).symm.trans
      (by rw [← he, inducedMap_comp, inducedMap_Q]))).trans
      (congrFun hu (stableHomotopyMap s 0 c))
  exact (congrArg (fun x : Additive ℂˣ => (x.toMul : ℂ)) h).trans (hexp _)

end StableHomotopy

end Canon

end
