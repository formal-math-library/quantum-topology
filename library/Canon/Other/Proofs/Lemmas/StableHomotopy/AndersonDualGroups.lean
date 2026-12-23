import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.InducedMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereZero
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistEquiv
import Canon.Other.Proofs.StableHomotopy.AndersonDual

/-!
# Stable homotopy of character duals and of Anderson duals

A spectrum that represents the characters of `π₀` with values in `D` has zeroth stable homotopy
`D` and none in positive degrees. So an Anderson dual has none in positive degrees and torsion
free zeroth stable homotopy, and its twist `Σ^(n+1) IZ(1)^γ` has none above degree `n + 1`, where
only zero is fixed by the involution.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy Spectrum

section Characters

variable {D : Type} [AddCommGroup D] {K : Spectrum} {θ : K.StableHomotopyGroup 0 → D}

omit [AddCommGroup D] in
/-- A spectrum with at most one class of maps to it for each character has no stable homotopy in
positive degrees, as the suspended spheres have no characters. -/
theorem subsingleton_of_characters
    (h : ∀ B : Spectrum, Set.InjOn (fun u : HomotopyClasses B K => θ ∘ inducedMap u 0) Set.univ)
    {k : ℤ} (hk : 0 < k) : Subsingleton (K.StableHomotopyGroup k) := by
  lift k to ℕ using hk.le
  have h₀ : Subsingleton ((sphereSpectrum.shift k).StableHomotopyGroup 0) :=
    have := subsingleton_sphereSpectrum_of_neg (k := 0 - k) (by omega)
    (sphereSpectrum.shiftHomotopyEquiv k 0).subsingleton
  have hX : Subsingleton (HomotopyClasses (sphereSpectrum.shift k) K) := ⟨fun u v =>
    h _ (Set.mem_univ u) (Set.mem_univ v) (funext fun c => congrArg θ (by
      rw [@Subsingleton.elim _ h₀ c 0]
      exact ((inducedHom u 0).map_zero).trans (inducedHom v 0).map_zero.symm))⟩
  exact (Equiv.ofBijective _ (bijective_inducedMap_shiftRepresentative k K)).symm.subsingleton

/-- A spectrum that represents the characters with values in `D` has zeroth stable homotopy `D`,
the characters of the sphere spectrum. -/
theorem bijective_of_characters (hθ : K.IsAdditive 0 θ)
    (h : ∀ B : Spectrum, Set.BijOn (fun u : HomotopyClasses B K => θ ∘ inducedMap u 0) Set.univ
      {χ | B.IsAdditive 0 χ}) : Function.Bijective θ := by
  let g : sphereSpectrum.StableHomotopyGroup 0 := .mk (sphereRepresentative 0)
  have hg : ∀ c, inducedMap ((sphereClassesEquiv K).symm c) 0 g = c := fun c => by
    refine Eq.trans ?_ ((sphereClassesEquiv K).apply_symm_apply c)
    generalize (sphereClassesEquiv K).symm c = u
    show inducedMap u 0 g = inducedMap (stableEquivalences.Q.map (shiftZeroIso sphereSpectrum).hom ≫
      u ≫ 𝟙 _) 0 (.mk (shiftRepresentative 0 0))
    rw [Category.comp_id, inducedMap_comp, inducedMap_Q]
    rfl
  refine ⟨fun c d hcd => ?_, fun z => ?_⟩
  · refine (sphereClassesEquiv K).symm.injective
      ((h sphereSpectrum).injOn (Set.mem_univ _) (Set.mem_univ _) (funext fun x => ?_))
    let χ (u : HomotopyClasses sphereSpectrum K) := hθ.toAddMonoidHom.comp (inducedHom u 0)
    obtain ⟨z, rfl⟩ := exists_zsmul_sphereClass x
    refine ((χ _).map_zsmul z g).trans (Eq.trans ?_ ((χ _).map_zsmul z g).symm)
    exact congrArg (z • ·) ((congrArg θ (hg c)).trans (hcd.trans (congrArg θ (hg d)).symm))
  · let e := AddEquiv.ofBijective _ bijective_zmultiples_sphereClass
    let χ := (zmultiplesHom D z).comp e.symm.toAddMonoidHom
    obtain ⟨u, -, hu⟩ := (h sphereSpectrum).surjOn
      (show sphereSpectrum.IsAdditive 0 χ from fun n m h f g =>
        (congrArg χ (mk_add_mk h f g).symm).trans (χ.map_add _ _))
    refine ⟨inducedMap u 0 g, (congrFun hu g).trans ?_⟩
    exact (congrArg (zmultiplesHom D z) ((AddEquiv.symm_apply_eq e).2 (one_zsmul g).symm)).trans
      (one_zsmul z)

end Characters

/-- On zeroth stable homotopy the projection of a homotopy fibre is one to one when the target
has none in degree one. -/
theorem injective_fibreProjection_zeroth {H K : Spectrum} (e : H ⟶ K)
    (hK : Subsingleton (K.StableHomotopyGroup 1)) :
    Function.Injective (stableHomotopyMap (fibreProjection e) 0) :=
  (injective_iff_map_eq_zero (stableHomotopyHom (fibreProjection e) 0)).2 fun c hc => by
    obtain ⟨d, rfl⟩ := exists_fibreBoundary_eq e c hc
    have : Subsingleton (K.StableHomotopyGroup (0 + 1)) := by rwa [zero_add]
    have := (K.loopHomotopyEquiv 0).subsingleton
    rw [Subsingleton.elim d 0]
    exact stableHomotopyMap_zero _ _

namespace IsAndersonDual

variable {J : Spectrum}

/-- The Anderson dual has no stable homotopy in positive degrees. -/
theorem subsingleton_pos (hJ : IsAndersonDual J) {k : ℤ} (hk : 0 < k) :
    Subsingleton (J.StableHomotopyGroup k) := by
  obtain ⟨H, K, e, ι, θ, hH, hK, -, ⟨i⟩⟩ := hJ
  exact @Equiv.subsingleton _ _ ((stableHomotopyFunctor k).mapIso i).toEquiv
    (subsingleton_stableHomotopy_homotopyFibre e (hH.2.2 k hk.ne')
      (subsingleton_of_characters (fun B => (hK.2 B).injOn) (by omega)))

/-- The zeroth stable homotopy of the Anderson dual is torsion free, as it maps one to one into
the complex numbers. -/
theorem isAddTorsionFree_zeroth (hJ : IsAndersonDual J) :
    IsAddTorsionFree (J.StableHomotopyGroup 0) := by
  obtain ⟨H, K, e, ι, θ, hH, hK, -, ⟨i⟩⟩ := hJ
  let p : (homotopyFibre e).StableHomotopyGroup 0 →+ H.StableHomotopyGroup 0 :=
    stableHomotopyHom (fibreProjection e) _
  have hp : Function.Injective p := injective_fibreProjection_zeroth e
    (subsingleton_of_characters (fun B => (hK.2 B).injOn) one_pos)
  exact Function.Injective.isAddTorsionFree
    ((hH.1.toAddMonoidHom.comp p).comp (inducedHom i.hom 0))
    ((hH.2.1.1.comp hp).comp ((stableHomotopyFunctor 0).mapIso i).toEquiv.injective)

end IsAndersonDual

/-- The stable homotopy of the twist of a shift in degree `k` embeds into that of the spectrum in
degree `k` less the shift. -/
theorem exists_injective_gammaTwist (E : Spectrum) (j : ℕ) (k : ℤ) :
    ∃ f : (gammaTwist (trivialBorel TwoGroup (E.shift j))).V.StableHomotopyGroup k →+
      E.StableHomotopyGroup (k + 1 - (1 : ℕ) - j), Function.Injective f :=
  ⟨(AddMonoidHom.mk' (E.ofShift j _) fun a b => ofShift_add a b).comp
      ((AddMonoidHom.mk' ((E.shift j).ofShift 1 _) fun a b => ofShift_add a b).comp
        (AddMonoidHom.mk' (((E.shift j).shift 1).loopHomotopyEquiv k) fun a b =>
          loopHomotopyEquiv_add a b)),
    (E.shiftHomotopyEquiv j _).injective.comp
      (((E.shift j).shiftHomotopyEquiv 1 _).injective.comp
        (((E.shift j).shift 1).loopHomotopyEquiv k).injective)⟩

/-- On the twist of a spectrum with trivial action the involution is minus one on stable
homotopy. -/
theorem stableHomotopyMap_gammaTwist_trivialBorel (E : Spectrum) {g : TwoGroup} (hg : g ≠ 1)
    {k : ℤ} (c : (gammaTwist (trivialBorel TwoGroup E)).V.StableHomotopyGroup k) :
    stableHomotopyMap ((gammaTwist (trivialBorel TwoGroup E)).ρ g) k c = -c := by
  have e : (gammaTwist (trivialBorel TwoGroup E)).ρ g = (E.shift 1).reverse :=
    (gammaTwist_trivialBorel_ρ E g).trans
      (if_neg fun h => hg (Multiplicative.toAdd.injective h))
  exact (congrFun (congrArg (stableHomotopyMap · k) e) c).trans (stableHomotopyMap_reverse c)

namespace IsAndersonDual

variable {J : Spectrum}

/-- The twist `Σ^(n+1) IZ(1)^γ` has no stable homotopy above degree `n + 1`. -/
theorem subsingleton_gammaTwist (hJ : IsAndersonDual J) {n : ℕ} {k : ℤ} (hk : (n : ℤ) + 1 < k) :
    Subsingleton ((gammaTwist (trivialBorel TwoGroup
      (J.shift (n + 1)))).V.StableHomotopyGroup k) := by
  obtain ⟨f, hf⟩ := exists_injective_gammaTwist J (n + 1) k
  have := hJ.subsingleton_pos (k := k + 1 - (1 : ℕ) - (n + 1 : ℕ)) (by push_cast; omega)
  exact hf.subsingleton

/-- The stable homotopy of the twist in degree `n + 1` is torsion free. -/
theorem isAddTorsionFree_gammaTwist (hJ : IsAndersonDual J) (n : ℕ) :
    IsAddTorsionFree ((gammaTwist (trivialBorel TwoGroup
      (J.shift (n + 1)))).V.StableHomotopyGroup (n + 1)) := by
  obtain ⟨f, hf⟩ := exists_injective_gammaTwist J (n + 1) (n + 1)
  have h₀ : IsAddTorsionFree (J.StableHomotopyGroup ((n : ℤ) + 1 + 1 - (1 : ℕ) - (n + 1 : ℕ))) := by
    rw [show (n : ℤ) + 1 + 1 - (1 : ℕ) - (n + 1 : ℕ) = 0 by push_cast; ring]
    exact hJ.isAddTorsionFree_zeroth
  exact Function.Injective.isAddTorsionFree f hf

/-- In degree `n + 1` only zero is fixed by the involution of the twist. -/
theorem eq_zero_of_invariant (hJ : IsAndersonDual J) {n : ℕ} {g : TwoGroup} (hg : g ≠ 1)
    (c : (gammaTwist (trivialBorel TwoGroup (J.shift (n + 1)))).V.StableHomotopyGroup (n + 1))
    (hc : stableHomotopyMap ((gammaTwist (trivialBorel TwoGroup (J.shift (n + 1)))).ρ g) _ c = c) :
    c = 0 := by
  rw [stableHomotopyMap_gammaTwist_trivialBorel _ hg] at hc
  have := hJ.isAddTorsionFree_gammaTwist n
  refine IsAddTorsionFree.nsmul_right_injective (n := 2) two_ne_zero ?_
  change 2 • c = 2 • 0
  rw [nsmul_zero, two_nsmul]
  exact (congrArg (· + c) hc.symm).trans (neg_add_cancel c)

end IsAndersonDual

end StableHomotopy

end Canon

end
