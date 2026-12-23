import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.NoncentralCores
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SurgeryCores

/-!
# Every closed connected three-manifold has surgery cores

Off finitely many points a closed connected manifold is a surgery on the sphere. The tubes there,
taken off the exceptional points and the north pole and reflected to be positive, are surgery
cores. If a homomorphism to `ℂˣ` takes a value other than `±1`, the tubes can be chosen so that
it is `±1` on no core.

## Main results

* `Canon.Skein.exists_surgeryCores`
* `Canon.Skein.exists_surgeryCores_noncentral`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Skein

open SphereThree (northPole)

/-- Surgery cores from an exchange with the sphere and a homeomorphism off finitely many points,
with the parallels of the cores the images of parallels of the tubes. -/
private theorem exists_surgeryCores_of_exchange {M N : ClosedOrientedManifold 3}
    (φ : M.carrier ≃ₜ N.carrier) {P₀ : Set M.carrier} (hP₀ : P₀.Finite)
    (hd : ∀ x ∉ P₀, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x ∧
      PreservesOrientationAt M.orientation N.orientation φ x)
    {n : ℕ} {T : Fin n → ℝ × ℂ → orientedSphereThree.carrier} {τ : Fin n → ℝ × ℂ → N.carrier}
    {ψ : orientedSphereThree.carrier → N.carrier}
    (g : IsSurgeryExchange orientedSphereThree.orientation N.orientation T τ ψ)
    (hT : ∀ i p, T i p ∉ ({northPole} : Set orientedSphereThree.carrier))
    (hτ : ∀ i p, τ i p ∉ φ '' P₀) :
    ∃ S : SurgeryCores M.orientation, ∀ (i : Fin S.n) (z : ℂ), ∃ j w, ∀ t : ℝ,
      S.τ i (Circle.exp (2 * Real.pi * t), z) = φ.symm (τ j (t, w)) := by
  classical
  obtain ⟨T', τ', g', hpos, hneg, hTq, hτw⟩ := g.exists_positive
  have hne : ∀ i p, T' i p ≠ northPole := fun i p => by
    obtain ⟨q, hq⟩ := hTq i p
    rw [hq]
    exact hT i q
  -- the tubes in space
  set U : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p => ofSphereThree (T' i p)
  have hU : ∀ i p, toSphereThree (U i p) = T' i p := fun i p =>
    toSphereThree_ofSphereThree (hne i p)
  have hUld : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (U i) p := fun i p =>
    (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _).of_comp
      (continuousOn_ofSphereThree.comp_continuous
        (g'.source_tubes.isLocalDiffeomorph i).contMDiff.continuous (hne i)).continuousAt
      (((g'.source_tubes.isLocalDiffeomorph i) p).congr_of_eventuallyEq (.of_forall (hU i)))
  have hUsys : IsTubeSystem U :=
    { isLocalDiffeomorph := hUld
      periodic := fun i t z => congrArg ofSphereThree (g'.source_tubes.periodic i t z)
      eq_imp := fun i j p q e => g'.source_tubes.eq_imp i j p q (by rw [← hU, e, hU]) }
  have hUpos : ∀ i p, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (U i) p := fun i p =>
    PreservesOrientationAt.of_comp_left (g := toSphereThree) (o'' := ManifoldOrientation.sphere 3)
      (preservesOrientationAt_toSphereThree _)
      ((hpos i p).congr (.of_forall (hU i)))
      ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree _).mdifferentiableAt (by simp))
      ((hUld i p).mdifferentiableAt (by simp))
  -- the tubes in the manifold
  set W : Fin n → ℝ × ℂ → N.carrier := fun i => τ' i ∘ discReflection
  have hW : IsTubeSystem W :=
    g'.target_tubes.comp_reflection (fun _ => discReflection) fun _ => .inr (.inr rfl)
  have hWpos : ∀ i p, PreservesOrientationAt SolidTorus.coverManifoldOrientation N.orientation
      (W i) p := fun i p => by
    have h' := preservesOrientationAt_neg_neg_iff.2 (hneg i (discReflection p))
    rw [neg_neg] at h'
    exact h'.comp (preservesOrientationAt_neg_cover det_discReflection_neg p)
      ((g'.target_tubes.isLocalDiffeomorph i _).mdifferentiableAt (by simp))
      (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  have hWX : ∀ i p, W i p ∈ (φ '' P₀)ᶜ := fun i p => by
    obtain ⟨w, hw⟩ := hτw i (discReflection p).2
    change τ' i ((discReflection p).1, (discReflection p).2) ∉ _
    rw [hw]
    exact hτ i _
  have hback : ∀ y ∈ (φ '' P₀)ᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ.symm y ∧
      PreservesOrientationAt N.orientation M.orientation φ.symm y := fun y hy => by
    have hx : φ.symm y ∉ P₀ := fun hm => hy ⟨_, hm, φ.apply_symm_apply y⟩
    have := isLocalDiffeomorphAt_symm_and_preserves φ (hd _ hx).1 (hd _ hx).2
    rwa [φ.apply_symm_apply] at this
  set V : Fin n → ℝ × ℂ → M.carrier := fun i => φ.symm ∘ W i
  have hV : IsTubeSystem V :=
    hW.comp (U := (φ '' P₀)ᶜ) hWX (fun y hy => (hback y hy).1) φ.symm.injective.injOn
  have hVpos : ∀ i p, PreservesOrientationAt SolidTorus.coverManifoldOrientation M.orientation
      (V i) p := fun i p => (hback _ (hWX i p)).2.comp (hWpos i p)
    ((hback _ (hWX i p)).1.mdifferentiableAt (by simp))
    ((hW.isLocalDiffeomorph i p).mdifferentiableAt (by simp))
  set e : EuclideanSpace ℝ (Fin 3) → M.carrier := fun x => φ.symm (ψ (toSphereThree x))
  -- the cores
  have hcoreU : (⋃ i, range fun z : Circle => Link.onSolidTorus (U i) (z, 0)) =
      toSphereThree ⁻¹' tubeCores T' := by
    ext x
    simp only [mem_iUnion, mem_range, mem_preimage, tubeCores]
    constructor
    · rintro ⟨i, z, rfl⟩
      exact ⟨i, _, (hU i _).symm⟩
    · rintro ⟨i, t, ht⟩
      refine ⟨i, Circle.exp (2 * Real.pi * t), toSphereThree_injective ?_⟩
      rw [show (Circle.exp (2 * Real.pi * t), (0 : ℂ)) = Link.tubeCover (t, 0) from rfl,
        Link.onSolidTorus_tubeCover (hUsys.periodic i), hU]
      exact ht
  have hcoreV : (⋃ i, range fun z : Circle => Link.onSolidTorus (V i) (z, 0)) =
      φ ⁻¹' tubeCores τ' := by
    ext x
    simp only [mem_iUnion, mem_range, mem_preimage, tubeCores]
    constructor
    · rintro ⟨i, z, rfl⟩
      exact ⟨i, z.1.arg / (2 * Real.pi), by simp [V, W, Link.onSolidTorus]⟩
    · rintro ⟨i, t, ht⟩
      refine ⟨i, Circle.exp (2 * Real.pi * t), φ.injective ?_⟩
      rw [show (Circle.exp (2 * Real.pi * t), (0 : ℂ)) = Link.tubeCover (t, 0) from rfl,
        Link.onSolidTorus_tubeCover (hV.periodic i)]
      simpa [V, W] using ht
  -- the excepted points
  set X : Set N.carrier := φ '' P₀ ∪ {ψ northPole}
  have hX : X.Finite := (hP₀.image φ).union (finite_singleton _)
  have hXt : ∀ i p, τ' i p ∉ X := fun i p hm => by
    rcases hm with hm | hm
    · obtain ⟨w, hw⟩ := hτw i p.2
      exact hτ i _ (hw p.1 ▸ hm)
    · rw [mem_singleton_iff] at hm
      have hN : northPole ∉ tubeCores T' := fun hc => by
        obtain ⟨j, t, e⟩ := mem_iUnion.1 hc
        exact hne j _ e
      by_cases hp : p.2 = 0
      · exact g'.notMem_tubeCores hN (hm ▸ g'.target_tubes.mem_tubeCores_iff.2 hp)
      · obtain ⟨q, hq, eq'⟩ := g'.exists_eq i hp
        exact hne i q (g'.injOn (mt g'.source_tubes.mem_tubeCores_iff.1 hq) hN (eq'.symm.trans hm))
  have hQf : {x | toSphereThree x ∉ tubeCores T' ∧ ψ (toSphereThree x) ∈ X}.Finite := by
    refine Finite.of_finite_image (f := fun x => ψ (toSphereThree x))
      (hX.subset (image_subset_iff.2 fun x hx => hx.2)) fun a ha b hb e => ?_
    exact toSphereThree_injective (g'.injOn ha.1 hb.1 e)
  have hVdef : ∀ i (a : Circle) w, Link.onSolidTorus (V i) (a, w) =
      φ.symm (τ' i ((a : ℂ).arg / (2 * Real.pi), conj w)) := fun i a w => rfl
  have hin : ∀ x, toSphereThree x ∉ tubeCores T' → ψ (toSphereThree x) ∉ X →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x ∧
        PreservesOrientationAt (standardOrientation 3) M.orientation e x := fun x hx hxX => by
    have h1 := g'.isLocalDiffeomorphAt _ hx
    have h2 := hback _ (fun h => hxX (.inl h))
    exact ⟨((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp _ _ h1).comp _ _ h2.1,
      PreservesOrientationAt.comp (g := φ.symm) (f := ψ ∘ toSphereThree) h2.2
        ((g'.preservesOrientationAt hx).comp (preservesOrientationAt_toSphereThree x)
          (h1.mdifferentiableAt (by simp))
          ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).mdifferentiableAt (by simp)))
        (h2.1.mdifferentiableAt (by simp))
        (((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp _ _ h1).mdifferentiableAt
          (by simp))⟩
  let S : SurgeryCores M.orientation :=
    { n := n
      P := ((hX.image φ.symm)).toFinset
      Q := hQf.toFinset
      τ := fun i => Link.onSolidTorus (V i)
      T := fun i => Link.onSolidTorus (U i)
      e := e
      isLocalDiffeomorph_τ := hV.isLocalDiffeomorph_onSolidTorus
      injective_τ := hV.injective_onSolidTorus
      isOrientationPreserving_τ := fun i =>
        hV.isOrientationPreserving_onSolidTorus (hVpos i)
      disjoint_τ := fun i j hij => disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb⟩ =>
        hij (hV.eq_imp i j _ _ (ha.trans hb.symm)).1
      notMem_P := fun i a => by
        rw [Finite.mem_toFinset, show a = (a.1, a.2) from rfl, hVdef]
        rintro ⟨y, hy, e'⟩
        exact hXt i _ (φ.symm.injective e' ▸ hy)
      isLocalDiffeomorph_T := hUsys.isLocalDiffeomorph_onSolidTorus
      injective_T := hUsys.injective_onSolidTorus
      isOrientationPreserving_T := fun i =>
        hUsys.isOrientationPreserving_onSolidTorus (hUpos i)
      disjoint_T := fun i j hij => disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb⟩ =>
        hij (hUsys.eq_imp i j _ _ (ha.trans hb.symm)).1
      notMem_Q := fun i a => by
        rw [Finite.mem_toFinset]
        rintro ⟨h1, h2⟩
        rw [show Link.onSolidTorus (U i) a = U i (a.1.1.arg / (2 * Real.pi), a.2) from rfl, hU]
          at h1 h2
        have hp : a.2 ≠ 0 := fun h0 => h1 (g'.source_tubes.mem_tubeCores_iff.2 h0)
        obtain ⟨r, u, hr, er⟩ := exists_eq_mul_unitPoint hp
        rw [er, ← g'.exchange i u _ r hr] at h2
        exact hXt i _ h2
      isLocalDiffeomorphAt_e := fun x hx => by
        rw [hcoreU, Finite.coe_toFinset, mem_compl_iff, mem_union, not_or, mem_preimage] at hx
        exact (hin x hx.1 fun h => hx.2 ⟨hx.1, h⟩).1
      preservesOrientationAt_e := fun x hx => by
        rw [hcoreU, Finite.coe_toFinset, mem_compl_iff, mem_union, not_or, mem_preimage] at hx
        exact (hin x hx.1 fun h => hx.2 ⟨hx.1, h⟩).2
      injOn_e := fun a ha b hb h => by
        rw [hcoreU, Finite.coe_toFinset, mem_compl_iff, mem_union, not_or, mem_preimage] at ha hb
        exact toSphereThree_injective (g'.injOn ha.1 hb.1 (φ.symm.injective h))
      image_e := by
        rw [hcoreU, hcoreV, Finite.coe_toFinset, Finite.coe_toFinset]
        ext y
        simp only [mem_image, mem_compl_iff, mem_union, mem_preimage, not_or]
        constructor
        · rintro ⟨x, ⟨hx, hxQ⟩, rfl⟩
          refine ⟨by simpa [e] using g'.notMem_tubeCores hx, fun ⟨z, hz, hze⟩ => hxQ ⟨hx, ?_⟩⟩
          exact φ.symm.injective hze ▸ hz
        · rintro ⟨hy, hyX⟩
          obtain ⟨q, hq, hqy⟩ := g'.image_compl.ge hy
          have hqN : q ≠ northPole := fun h => hyX ⟨ψ q, .inr (by rw [h]; rfl), by
            rw [hqy, φ.symm_apply_apply]⟩
          refine ⟨ofSphereThree q, ?_, ?_⟩
          · rw [mem_ofPred_eq, toSphereThree_ofSphereThree hqN]
            exact ⟨hq, fun h => hyX ⟨ψ q, h.2, by rw [hqy, φ.symm_apply_apply]⟩⟩
          · simp [e, toSphereThree_ofSphereThree hqN, hqy]
      exchange := fun i z w r hr => by
        rw [hVdef]
        refine congrArg φ.symm ?_
        rw [show Link.onSolidTorus (U i) (z, (r : ℂ) * (w : ℂ)) =
          U i ((z : ℂ).arg / (2 * Real.pi), r * (w : ℂ)) from rfl, hU, ← Link.unitPoint_arg w,
          ← g'.exchange i _ _ r hr, Link.unitPoint_arg, Link.unitPoint_arg, map_mul,
          Complex.conj_ofReal, starRingEnd_self_apply] }
  refine ⟨S, fun i z => ?_⟩
  obtain ⟨w, hw⟩ := hτw i (conj z)
  refine ⟨i, w, fun t => ?_⟩
  change Link.onSolidTorus (V i) (Link.tubeCover (t, z)) = _
  rw [Link.onSolidTorus_tubeCover (hV.periodic i)]
  exact congrArg φ.symm (hw t)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Every closed connected oriented three-manifold has surgery cores. -/
theorem exists_surgeryCores (o : ManifoldOrientation (𝓡 3) M) : Nonempty (SurgeryCores o) := by
  let M' : ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace M'.carrier := ‹ConnectedSpace M›
  have : Nonempty orientedSphereThree.carrier := ⟨northPole⟩
  obtain ⟨N, hN, φ, P₀, hP₀, -, hd⟩ := exists_isSurgeryEquivalent_orientedSphereThree M'
  obtain ⟨n, T, τ, ψ, g, hT, hτ⟩ := hN.exists_avoiding (finite_singleton northPole) (hP₀.image φ)
  obtain ⟨S, -⟩ := exists_surgeryCores_of_exchange φ hP₀ hd g hT hτ
  exact ⟨S⟩

/-- If a homomorphism to `ℂˣ` takes a value other than `±1`, some surgery cores have such values
at all parallels of the cores. -/
theorem exists_surgeryCores_noncentral (o : ManifoldOrientation (𝓡 3) M) {x₀ : M}
    (h : FundamentalGroup M x₀ →* ℂˣ) (hh : ∃ g, ¬(h g = 1 ∨ h g = -1)) :
    ∃ S : SurgeryCores o, S.IsNoncentral h := by
  let M' : ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace M'.carrier := ‹ConnectedSpace M›
  obtain ⟨N, hN, φ, P₀, hP₀, -, hd⟩ := exists_isSurgeryEquivalent_orientedSphereThree M'
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : PathConnectedSpace N.carrier :=
    φ.surjective.pathConnectedSpace φ.continuous
  let Φ : C(M, N.carrier) := ⟨φ, φ.continuous⟩
  let Φ' : C(N.carrier, M) := ⟨φ.symm, φ.symm.continuous⟩
  let h' : FundamentalGroup N.carrier (Φ x₀) →* ℂˣ :=
    h.comp (FundamentalGroup.mapOfEq Φ' (φ.symm_apply_apply x₀))
  have hback : ∀ g : FundamentalGroup M x₀, h' (FundamentalGroup.map Φ x₀ g) = h g := by
    intro g
    change h (FundamentalGroup.mapOfEq Φ' _ (FundamentalGroup.map Φ x₀ g)) = h g
    refine congrArg h ?_
    rw [FundamentalGroup.mapOfEq_apply]
    induction g using Path.Homotopic.Quotient.ind with
    | _ γ =>
      exact congrArg Path.Homotopic.Quotient.mk
          (Path.ext (funext fun t => φ.symm_apply_apply (γ t)))
  obtain ⟨g₀, hg₀⟩ := hh
  obtain ⟨n, T, τ, ψ, g, hT, hτ, hval⟩ := hN.exists_noncentral_cores N h'
    ⟨FundamentalGroup.map Φ x₀ g₀, by rwa [hback]⟩ (hP₀.image φ) (finite_singleton northPole)
  obtain ⟨S, hS⟩ := exists_surgeryCores_of_exchange φ hP₀ hd g hT hτ
  refine ⟨S, fun i z x hx => ?_⟩
  obtain ⟨j, w, hjw⟩ := hS i z
  let μ : C(ℝ, N.carrier) := ⟨fun t => τ j (t, w),
    (g.target_tubes.isLocalDiffeomorph j).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
  have hμ : LoopRepresents μ (FundamentalGroup.map Φ x₀ x) := by
    obtain ⟨ℓ, p, hℓ, rfl⟩ := hx
    have e : ∀ t : ℝ, φ (S.τ i (Circle.exp (2 * Real.pi * t), z)) = μ t := fun t => by
      rw [hjw]
      exact φ.apply_symm_apply _
    refine ⟨(ℓ.map Φ.continuous).cast (e 0).symm (e 0).symm,
      (p.map Φ.continuous).cast rfl (e 0).symm, fun t => ?_, ?_⟩
    · change φ (ℓ t) = μ t
      rw [hℓ t, e t]
    · refine congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
        (Path.ext (funext fun t => ?_))
      change φ (((p.trans ℓ).trans p.symm) t) = _
      simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe]
      split_ifs <;> rfl
  rw [← hback, hμ.map_eq_chordValue]
  exact hval j w μ fun _ => rfl

end Canon.Skein
