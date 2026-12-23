import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalCoefficients
import Mathlib.Data.ZMod.Basic

/-!
# First homology with coefficients modulo a number

For a path-connected space and `m ≠ 0` reduction mod `m` maps first integral homology onto first
homology over `ZMod m`, and what it kills is divisible by `m`; so its kernel is `m • H₁`.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Canon

open SingularChainsOver (repr repr_simplexChain repr_symm_single)

variable {X : Type} [TopologicalSpace X] {n m : ℕ}

/-- In a path-connected space a chain of points with coefficient sum zero is a boundary. -/
lemma exists_boundary_eq_of_chainAugmentation_eq_zero [PathConnectedSpace X]
    {c : singularChains X 0} (h : chainAugmentation X c = 0) :
    ∃ e, singularBoundary X 0 e = c := by
  let x : X := PathConnectedSpace.nonempty.some
  let pt := SingularSimplex.toChain (ContinuousMap.const _ x : SingularSimplex X 0)
  have key : c - chainAugmentation X c • pt ∈ (singularBoundary X 0).range := by
    refine chainsOf_le (H := (singularBoundary X 0).range.comap
      (AddMonoidHom.id _ - (zmultiplesHom (singularChains X 0) pt).comp (chainAugmentation X)))
      (fun σ _ => ?_) (by rw [chainsOf_true]; exact AddSubgroup.mem_top c)
    let γ := PathConnectedSpace.somePath x (σ (stdSimplex.vertex 0))
    refine ⟨(pathSimplex γ.toContinuousMap).toChain, ?_⟩
    rw [singularBoundary_pathSimplex]
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
      chainAugmentation_toChain, zmultiplesHom_apply, one_zsmul]
    congr 2
    · exact ContinuousMap.ext fun t =>
        γ.target.trans (congrArg σ (Subsingleton.elim _ t))
    · exact ContinuousMap.ext fun t => γ.source
  obtain ⟨e, he⟩ := key
  exact ⟨e, by simpa [h] using he⟩

lemma coeffChain_zmod_surjective [NeZero m] :
    Function.Surjective (coeffChain (X := X) (ZMod m) n) := fun c => by
  rw [← (repr (ZMod m) X n).symm_apply_apply c]
  induction repr (ZMod m) X n c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | single σ r =>
    refine ⟨(ZMod.cast r : ℤ) • SingularSimplex.toChain σ, ?_⟩
    rw [repr_symm_single, map_zsmul, coeffChain, evalChain_toChain,
      ← Int.cast_smul_eq_zsmul (ZMod m),
      ZMod.intCast_zmod_cast]

lemma exists_eq_nsmul_of_coeffChain_eq_zero {c : singularChains X n}
    (h : coeffChain (ZMod m) n c = 0) : ∃ b, c = m • b := by
  classical
  let Q :=
    singularChains X n ⧸ (nsmulAddMonoidHom m : singularChains X n →+ singularChains X n).range
  let q : singularChains X n →+ Q := QuotientAddGroup.mk' _
  have hq : ∀ x : Q, (m : ℤ) • x = 0 := fun x => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    rw [← map_zsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨x, (natCast_zsmul x m).symm⟩
  let g : (SingularSimplex X n →₀ ZMod m) →+ Q :=
    Finsupp.liftAddHom fun σ => ZMod.lift m ⟨zmultiplesHom Q (q σ.toChain), hq _⟩
  have hg : g (repr (ZMod m) X n (coeffChain (ZMod m) n c)) = q c :=
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := g.comp ((repr (ZMod m) X n).toLinearMap.toAddMonoidHom.comp (coeffChain (ZMod m) n)))
      (g := q) fun σ => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
          coeffChain, evalChain_toChain, repr_simplexChain, g, Finsupp.liftAddHom_apply_single]
        rw [← Int.cast_one, ZMod.lift_coe]
        simp) c
  rw [h, map_zero, map_zero] at hg
  obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff c).1 hg.symm
  exact ⟨b, hb.symm⟩

lemma eq_zero_of_nsmul_eq_zero [NeZero m] {c : singularChains X n} (h : m • c = 0) : c = 0 := by
  refine coeffChain_rat_injective ?_
  have h2 : ((m : ℕ) : ℚ) • coeffChain ℚ n c = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, h, map_zero]
  rw [map_zero]
  exact (smul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne m))

/-- Reduction modulo `m` in degree one: onto, with kernel in the multiples of `m`. -/
theorem exists_firstHomology_zmod [PathConnectedSpace X] (m : ℕ) [NeZero m] :
    ∃ φ : singularHomology 1 X →+
        ((singularHomologyFunctor (ModuleCat.{0} (ZMod m)) 1).obj
          (ModuleCat.of (ZMod m) (ZMod m))).obj (TopCat.of X),
      Function.Surjective φ ∧ ∀ a, φ a = 0 → ∃ b, a = m • b := by
  let ψ := (cycleClassOver X (ZMod m) 0).toAddMonoidHom.comp
    (((coeffChain (ZMod m) 1).comp (singularCycles X 0).subtype).codRestrict
      (cyclesOver X (ZMod m) 0) fun z => show _ = (0 : (singularChainsOver (ZMod m) X).X 0) by
        show (singularChainsOver (ZMod m) X).d 1 0 (coeffChain (ZMod m) 1 z.1) = 0
        rw [d_coeffChain, show singularBoundary X 0 z.1 = 0 from z.2, map_zero])
  have hker : (cycleClass X 0).ker ≤ ψ.ker := fun z hz => by
    obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff z).1 hz
    refine (cycleClassOver_eq_zero_iff _).2 ⟨coeffChain (ZMod m) 2 w, ?_⟩
    rw [d_coeffChain, hw]
    rfl
  let φ := (cycleClass X 0).liftOfSurjective cycleClass_surjective ⟨ψ, hker⟩
  have hφ : ∀ z, φ (cycleClass X 0 z) = ψ z :=
    (cycleClass X 0).liftOfRightInverse_comp_apply _
      (Function.rightInverse_surjInv cycleClass_surjective) _
  refine ⟨φ, fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨z, rfl⟩ := cycleClassOver_surjective a
    obtain ⟨c, hc⟩ := coeffChain_zmod_surjective z.1
    obtain ⟨b, hb⟩ := exists_eq_nsmul_of_coeffChain_eq_zero
      (c := singularBoundary X 0 c) (by rw [← d_coeffChain, hc]; exact z.2)
    have haug : chainAugmentation X b = 0 := by
      have h := chainAugmentation_boundary c
      rw [hb, map_nsmul] at h
      simpa [NeZero.ne m] using h
    obtain ⟨e, he⟩ := exists_boundary_eq_of_chainAugmentation_eq_zero haug
    have hz : c - m • e ∈ singularCycles X 0 := by
      show singularBoundary X 0 (c - m • e) = 0
      rw [map_sub, map_nsmul, he, hb, sub_self]
    refine ⟨cycleClass X 0 ⟨_, hz⟩, (hφ _).trans (congrArg (cycleClassOver X (ZMod m) 0)
      (Subtype.ext ?_))⟩
    show coeffChain (ZMod m) 1 (c - m • e) = z.1
    rw [map_sub, map_nsmul, hc, ← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self, zero_smul,
      sub_zero]
  · obtain ⟨z, rfl⟩ := cycleClass_surjective a
    rw [hφ] at ha
    obtain ⟨w, hw⟩ := (cycleClassOver_eq_zero_iff _).1 ha
    obtain ⟨v, rfl⟩ := coeffChain_zmod_surjective w
    obtain ⟨b, hb⟩ := exists_eq_nsmul_of_coeffChain_eq_zero
      (c := z.1 - singularBoundary X 1 v) (by rw [map_sub, ← d_coeffChain, hw]; exact sub_self _)
    have hcyc : b ∈ singularCycles X 0 := eq_zero_of_nsmul_eq_zero (by
      rw [← map_nsmul, ← hb, map_sub, singularBoundary_boundary,
        show singularBoundary X 0 z.1 = 0 from z.2, sub_self])
    refine ⟨cycleClass X 0 ⟨b, hcyc⟩, ?_⟩
    rw [← map_nsmul, ← sub_eq_zero, ← map_sub, cycleClass_eq_zero_iff]
    exact ⟨v, by show _ = z.1 - m • b; rw [← hb, sub_sub_cancel]⟩

end Canon

end
