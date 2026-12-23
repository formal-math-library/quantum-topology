import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Skein.AnnulusCore
import Canon.Published.Skein.SignTwist

/-!
# Tests of the sign twists of a skein algebra
-/

namespace Published.Skein

open _root_.Skein
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]
  [ConnectedSpace F] [IsManifold I ∞ F] (x : F) (ε ε' : FundamentalGroup F x →* ℤˣ)

/-- The sign of a framed link is the product of the values of the class on the components. -/
theorem linkSign_of_hasCores {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {n : ℕ}
    {c : Fin n → C(Circle, F × ℝ)} (hc : L.HasCores c) {γ : Fin n → FundamentalGroup F x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) :
    linkSign x ε L = ∏ i, ε (γ i) := by
  have : PathConnectedSpace (F × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)
  choose δ hδ using fun i => FundamentalGroup.exists_representsLoop (x, (0 : ℝ)) (c i)
  rw [linkSign, hc.characterValue_eq hδ]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact FundamentalGroup.RepresentsLoop.map_eq ε ((hδ i).map ContinuousMap.fst) (hγ i)

variable [FiniteDimensional ℝ E] (o : Manifold.Orientation I F) (R : Type*)
  [CommRing R] (A : Rˣ)

/-- The twist multiplies the class of a framed link by `-1` for every component on which the class
is not trivial. -/
theorem signTwist_mk {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {n : ℕ}
    {c : Fin n → C(Circle, F × ℝ)} (hc : L.HasCores c) {γ : Fin n → FundamentalGroup F x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) :
    signTwist x ε o R A (SkeinModule.mk (thickenedOrientation o) R A L) =
      (∏ i, ε (γ i)) • SkeinModule.mk (thickenedOrientation o) R A L := by
  rw [← linkSign_of_hasCores x ε hc hγ]
  exact signTwistLinear_mk x ε o R A L

/-- The twist by the trivial class is the identity. -/
theorem signTwist_one : signTwist x 1 o R A = AlgEquiv.refl := by
  refine AlgEquiv.toLinearMap_injective (SkeinModule.hom_ext _ R A fun L => ?_)
  refine (signTwistLinear_mk x 1 o R A L).trans ?_
  have h : linkSign x 1 L = 1 := by
    obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop (x, (0 : ℝ))
    rw [linkSign, hc.characterValue_eq hγ]
    exact Finset.prod_eq_one fun i _ => rfl
  rw [h, one_smul]
  rfl

/-- The first cohomology group modulo two acts on the skein algebra. -/
theorem signTwist_mul :
    signTwist x (ε * ε') o R A = (signTwist x ε' o R A).trans (signTwist x ε o R A) := by
  refine AlgEquiv.toLinearMap_injective (SkeinModule.hom_ext _ R A fun L => ?_)
  have h : linkSign x (ε * ε') L = linkSign x ε' L * linkSign x ε L := by
    obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop (x, (0 : ℝ))
    rw [linkSign, linkSign, linkSign, hc.characterValue_eq hγ, hc.characterValue_eq hγ,
      hc.characterValue_eq hγ, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  refine (signTwistLinear_mk x _ o R A L).trans ?_
  rw [h, mul_smul, ← signTwistLinear_mk, Units.smul_def, ← map_zsmul, ← Units.smul_def,
    ← signTwistLinear_mk]
  rfl

/-- Over `ℤ/3` and at `A = -1` the twist of the skein algebra of a surface is the identity only for
the trivial class. -/
theorem signTwist_eq_refl_iff (hE : Module.finrank ℝ E = 2) :
    signTwist x ε o (ZMod 3) (-1) = AlgEquiv.refl ↔ ε = 1 := by
  refine ⟨fun h => MonoidHom.ext fun g => ?_, fun h => h ▸ signTwist_one x o _ _⟩
  have hE' : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  obtain ⟨K, c, hc, hγ⟩ := Homotopy.exists_hasCores_representsLoop (I := I.prod 𝓘(ℝ, ℝ)) hE'
    (x, (0 : ℝ)) fun _ : Fin 1 =>
      FundamentalGroup.map (⟨fun y => (y, 0), by fun_prop⟩ : C(F, F × ℝ)) x g
  have hx : FundamentalGroup.map (ContinuousMap.fst : C(F × ℝ, F)) (x, 0)
      (FundamentalGroup.map (⟨fun y => (y, 0), by fun_prop⟩ : C(F, F × ℝ)) x g) = g :=
    (FundamentalGroup.map_comp_apply ContinuousMap.fst ⟨fun y => (y, 0), by fun_prop⟩ x
      g).symm.trans (FundamentalGroup.map_id_apply x g)
  have hg (i : Fin 1) : FundamentalGroup.RepresentsLoop g (ContinuousMap.fst.comp (c i)) :=
    hx ▸ (hγ i).map ContinuousMap.fst
  obtain ⟨T, hT⟩ := FramedLink.exists_linearMap_characterValue (thickenedOrientation o)
    (x, (0 : ℝ)) 1
  have h1 := congrArg T (DFunLike.congr_fun h (SkeinModule.mk (thickenedOrientation o) _ _ K))
  rw [signTwist_mk x ε o _ _ hc hg, Units.smul_def, map_zsmul, AlgEquiv.coe_refl, id_eq, hT] at h1
  have hK : K.characterValue (x, (0 : ℝ)) 1 = 1 := by
    rw [hc.characterValue_eq hγ]
    exact Finset.prod_eq_one fun i _ => rfl
  rw [hK, Fin.prod_univ_one] at h1
  rcases Int.units_eq_one_or (ε g) with h2 | h2
  · exact h2
  · rw [h2] at h1
    exact absurd h1 (by decide)

/-- The class of the annulus that is not trivial on the core. -/
noncomputable def annulusClass : FundamentalGroup (Circle × ℝ) (1, 0) →* ℤˣ :=
  (zpowersHom ℤˣ (-1)).comp ((Circle.fundamentalGroupEquiv 1).toMonoidHom.comp
    (FundamentalGroup.map ContinuousMap.fst (1, 0)))

/-- On the annulus, the class that is not trivial on the core changes the sign of the core. -/
theorem signTwist_annulusCore (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)) :
    signTwist (1, 0) annulusClass o R A
        (SkeinModule.mk (thickenedOrientation o) R A annulusCore) =
      -SkeinModule.mk (thickenedOrientation o) R A annulusCore := by
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop ((1 : Circle), (0 : ℝ))
    (ContinuousMap.fst.comp annulusCoreLoop)
  rw [signTwist_mk (1, 0) annulusClass o R A hasCores_annulusCore (γ := fun _ => γ) fun _ => hγ]
  have h := (Circle.representsLoop_iff (ContinuousMap.id Circle) _).1 (hγ.map ContinuousMap.fst)
  rw [Circle.degree_id] at h
  have h1 : annulusClass γ = -1 := (congrArg (zpowersHom ℤˣ (-1)) h).trans (zpow_one (-1))
  rw [Fin.prod_univ_one, h1, Units.neg_smul, one_smul]

end Published.Skein
