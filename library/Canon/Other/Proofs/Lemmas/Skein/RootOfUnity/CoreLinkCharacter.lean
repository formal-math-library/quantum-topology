import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoresComplement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.AbelianCharacter
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreLink
import Canon.Other.Proofs.Lemmas.Topology.CurveComplementGroup
import Canon.Other.Proofs.Lemmas.Topology.FiniteComplementSimplyConnected

/-!
# A homomorphism of the group of a surgery seen from the link in space

Off finitely many points the complement of the link of surgery cores in space lies in the
manifold. As space without finitely many points is simply connected, a homomorphism of the group
of the manifold to `ℂˣ` is there a product of powers of its values at the meridians, the
exponents being the linking numbers; the meridians go to parallels of the cores.

## Main results

* `Canon.Skein.SurgeryCores.exists_meridian_values`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

/-- The image of a closed curve represents the image of its class. -/
private lemma LoopRepresents.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {γ : ℝ → X} {g : FundamentalGroup X x} (h : LoopRepresents γ g) (f : C(X, Y)) :
    LoopRepresents (f ∘ γ) (FundamentalGroup.map f x g) := by
  rw [show FundamentalGroup.map f x g = FundamentalGroup.mapOfEq f rfl g by
    rw [FundamentalGroup.mapOfEq_apply]
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm]
  exact h.mapOfEq f rfl

namespace Skein.SurgeryCores

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} (S : SurgeryCores o)

/-- Space without the excepted points. -/
def spacePoints : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨((S.Q : Set (EuclideanSpace ℝ (Fin 3))))ᶜ, S.Q.finite_toSet.isClosed.isOpen_compl⟩

/-- The complement of the link in space. -/
def linkOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨S.coreLink.complement, (show IsClosed S.coreLink.image from
    isClosed_iUnion_of_finite fun i => ((S.coreLink.periodic i).compact_of_continuous one_ne_zero
      (S.coreLink.smooth i).continuous).isClosed).isOpen_compl⟩

/-- Space without the cores and the excepted points. -/
def spaceOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  S.linkOpens ⊓ S.spacePoints

lemma coe_spaceOpens : (S.spaceOpens : Set (EuclideanSpace ℝ (Fin 3))) = S.spaceExcludedᶜ := by
  show S.coreLink.complement ∩ (S.Q : Set (EuclideanSpace ℝ (Fin 3)))ᶜ = _
  rw [spaceExcluded, compl_union, S.complement_coreLink]

/-- The inclusion into the complement of the link. -/
def spaceToLink : C(↥S.spaceOpens, ↥S.coreLink.complement) :=
  ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩

lemma continuousOn_e : ContinuousOn S.e S.spaceExcludedᶜ := fun x hx =>
  (S.isLocalDiffeomorphAt_e x hx).contMDiffAt.continuousAt.continuousWithinAt

/-- The diffeomorphism on space without the cores and the excepted points, into the manifold. -/
def spaceMap : C(↥S.spaceOpens, M) :=
  ⟨fun x => S.e x, S.continuousOn_e.comp_continuous continuous_subtype_val fun x =>
    S.coe_spaceOpens ▸ x.2⟩

lemma pathConnectedSpace_spaceOpens : PathConnectedSpace ↥S.spaceOpens := by
  let γ : Fin S.coreLink.numComponents ⊕ ↥(S.Q : Set (EuclideanSpace ℝ (Fin 3))) →
      ℝ → EuclideanSpace ℝ (Fin 3) :=
    Sum.elim S.coreLink.curve fun q _ => q
  have := isPathConnected_sdiff_curves (γ := γ) (K := univ) (fun i => by
    rcases i with i | q
    exacts [(S.coreLink.smooth i).of_le (by simp), contDiff_const]) convex_univ
    (by rw [interior_univ]; exact univ_nonempty)
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  convert this using 1
  refine Set.ext fun x => ⟨fun ⟨h, h'⟩ => ⟨trivial, fun hx => ?_⟩, fun ⟨_, hx⟩ => ⟨?_, ?_⟩⟩
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hx
    rcases i with i | q
    exacts [h (mem_iUnion.2 ⟨i, t, rfl⟩), h' q.2]
  · intro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    obtain ⟨s, hs, e⟩ := (S.coreLink.periodic i).exists_mem_Ico₀ one_pos t
    exact hx (mem_iUnion.2 ⟨.inl i, s, Ico_subset_Icc_self hs, e.symm⟩)
  · exact fun h => hx (mem_iUnion.2 ⟨.inr ⟨x, h⟩, 0, left_mem_Icc.2 zero_le_one, rfl⟩)

/-- The closed solid torus in space without the excepted points. -/
def closedSolid (i : Fin S.n) (p : SolidTorus) : ↥S.spacePoints :=
  ⟨S.T i (p.1, p.2), fun h => S.notMem_Q i _ h⟩

lemma isClosedEmbedding_closedSolid (i : Fin S.n) : IsClosedEmbedding (S.closedSolid i) :=
  (((S.isLocalDiffeomorph_T i).contMDiff.continuous.comp (by fun_prop)).subtype_mk
    _).isClosedEmbedding fun p q h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (S.injective_T i (congrArg Subtype.val h))
      exact Prod.ext h₁ (Subtype.ext h₂)

lemma eq_of_closedSolid_eq (i j : Fin S.n) (p q : SolidTorus)
    (h : S.closedSolid i p = S.closedSolid j q) : i = j :=
  by_contra fun hij => Set.disjoint_left.1 (S.disjoint_T hij) ⟨_, rfl⟩
    (show S.T i (p.1, p.2) ∈ range (S.T j) from ⟨_, (congrArg Subtype.val h).symm⟩)

lemma isOpen_image_closedSolid (i : Fin S.n) :
    IsOpen (S.closedSolid i '' SolidTorus.openPart) := by
  have e : S.closedSolid i '' SolidTorus.openPart =
      Subtype.val ⁻¹' (S.T i '' (univ ×ˢ Metric.ball (0 : ℂ) 1)) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2), ⟨trivial, mem_ball_zero_iff.2 hp⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, h⟩
      exact ⟨(z, ⟨w, Metric.ball_subset_closedBall hw⟩), mem_ball_zero_iff.1 hw, Subtype.ext h⟩
  rw [e]
  exact ((S.isLocalDiffeomorph_T i).isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)).preimage
    continuous_subtype_val

lemma mem_spaceOpens_of_mem_coresCompl {x : ↥S.spacePoints}
    (hx : x ∈ SolidTorusCore.coresCompl S.closedSolid) : x.1 ∈ S.spaceOpens := by
  refine ⟨fun h => hx ?_, x.2⟩
  obtain ⟨i, t, e⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨i, Circle.exp (2 * Real.pi * t), Subtype.ext e⟩

/-- A homomorphism of the group of the manifold, noncentral on the cores, has at the complement
of the link values of an abelian character with no meridian value `1` or `-1`: at a curve off the
link and the excepted points it is the product of powers of the meridian values whose exponents
are the linking numbers. -/
theorem exists_meridian_values [PathConnectedSpace M] {x₀ : M}
    (h : FundamentalGroup M x₀ →* ℂˣ) (hh : S.IsNoncentral h) :
    ∃ t : Fin S.coreLink.numComponents → ℂˣ, (∀ i, t i ≠ 1 ∧ t i ≠ -1) ∧
      ∀ (c : ℝ → ↥S.spaceOpens), Continuous c → Periodic c 1 →
        ∀ (g : FundamentalGroup M x₀), LoopRepresents (S.spaceMap ∘ c) g →
          ∀ (x : ↥S.coreLink.complement) (g' : FundamentalGroup ↥S.coreLink.complement x),
            LoopRepresents (S.spaceToLink ∘ c) g' →
              ∏ i, t i ^ (S.coreLink.angleHom (S.coreLink.complementMap x)
                (FundamentalGroup.map S.coreLink.complementMap x g')).toAdd i = h g := by
  classical
  have hpc := S.pathConnectedSpace_spaceOpens
  -- the values at the meridians
  have hcirc : ∀ i : Fin S.coreLink.numComponents, ∃ g, LoopRepresents
      (fun t => S.τ i (Circle.exp (2 * Real.pi * t), (1 : ℂ))) g := fun i =>
    exists_loopRepresents ⟨_, (S.isLocalDiffeomorph_τ i).contMDiff.continuous.comp
      (by fun_prop : Continuous fun t : ℝ => (Circle.exp (2 * Real.pi * t), (1 : ℂ)))⟩
      (fun t => by simp [mul_add, Circle.exp_add, Circle.exp_two_pi]) x₀
  choose g₁ hg₁ using hcirc
  choose d hd hlk using S.angleHom_meridian_eq_single
  have hunit : ∀ i, d i * d i = 1 := fun i => by rcases hd i with e | e <;> simp [e]
  refine ⟨fun i => h (g₁ i) ^ d i, fun i => ?_, ?_⟩
  · have h' := not_or.1 (hh i 1 _ (hg₁ i))
    rcases hd i with e | e <;> simp [e, inv_eq_iff_eq_inv, h'.1, h'.2]
  intro c hc hper g hg x g' hg'
  obtain ⟨γ, hγ⟩ := exists_loopRepresents ⟨c, hc⟩ hper (c 0)
  let q : Path (S.spaceMap (c 0)) x₀ := PathConnectedSpace.somePath _ _
  have := isPathConnected_iff_pathConnectedSpace.1 S.coreLink.isPathConnected_complement
  let a : Path (S.spaceToLink (c 0)) x := PathConnectedSpace.somePath _ _
  let φ₁ : FundamentalGroup ↥S.spaceOpens (c 0) →* ℂˣ :=
    h.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom.comp
      (FundamentalGroup.map S.spaceMap (c 0)))
  let θ : FundamentalGroup ↥S.spaceOpens (c 0) →*
      Multiplicative (Fin S.coreLink.numComponents → ℤ) :=
    ((S.coreLink.angleHom (S.coreLink.complementMap x)).comp
      (FundamentalGroup.map S.coreLink.complementMap x)).comp
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath a).toMonoidHom.comp
        (FundamentalGroup.map S.spaceToLink (c 0)))
  let φ₂ : FundamentalGroup ↥S.spaceOpens (c 0) →* ℂˣ :=
    MonoidHom.mk' (fun γ => ∏ i, (h (g₁ i) ^ d i) ^ (θ γ).toAdd i) fun a b => by
      simp only [map_mul, toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  -- the values agree with those at the classes of the image curves
  have h₁ : ∀ {c' : ℝ → ↥S.spaceOpens} {γ' g}, LoopRepresents c' γ' →
      LoopRepresents (S.spaceMap ∘ c') g → φ₁ γ' = h g := fun {c' γ' g} hγ' hg =>
    isConj_iff_eq.1 (MonoidHom.map_isConj h
      (((hγ'.map S.spaceMap).mulEquivOfPath q).isConj hg))
  have h₂ : ∀ {c' : ℝ → ↥S.spaceOpens} {γ' g'}, LoopRepresents c' γ' →
      LoopRepresents (S.spaceToLink ∘ c') g' → θ γ' = S.coreLink.angleHom
        (S.coreLink.complementMap x) (FundamentalGroup.map S.coreLink.complementMap x g') :=
    fun {c' γ' g'} hγ' hg' => isConj_iff_eq.1 (MonoidHom.map_isConj
      ((S.coreLink.angleHom _).comp (FundamentalGroup.map S.coreLink.complementMap x))
      (((hγ'.map S.spaceToLink).mulEquivOfPath a).isConj hg'))
  suffices φ₁ = φ₂ by
    rw [← h₁ hγ hg, this, ← h₂ hγ hg']
    rfl
  -- both homomorphisms take the same values at the meridians
  let ι : C(↥(SolidTorusCore.coresCompl S.closedSolid), ↥S.spaceOpens) :=
    ⟨fun y => ⟨y.1.1, S.mem_spaceOpens_of_mem_coresCompl y.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hinv : ∀ y : ↥S.spaceOpens, (⟨y.1, y.2.2⟩ : ↥S.spacePoints) ∈
      SolidTorusCore.coresCompl S.closedSolid := fun y hy => by
    obtain ⟨i, z, e⟩ := mem_iUnion.1 hy
    have hy' : y.1 ∈ S.coreLink.complement := y.2.1
    rw [S.complement_coreLink] at hy'
    exact hy' (mem_iUnion.2 ⟨i, z, congrArg Subtype.val e⟩)
  let ρ : C(↥S.spaceOpens, ↥(SolidTorusCore.coresCompl S.closedSolid)) :=
    ⟨fun y => ⟨⟨y.1, y.2.2⟩, hinv y⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have : PathConnectedSpace ↥(SolidTorusCore.coresCompl S.closedSolid) :=
    (show Surjective ρ from fun y => ⟨ι y, rfl⟩).pathConnectedSpace ρ.continuous
  have : SimplyConnectedSpace ↥S.spacePoints :=
    isSimplyConnected_compl_finite (by simp) S.Q.finite_toSet
  have : LocallyPathConnectedSpace ↥S.spacePoints :=
    S.spacePoints.isOpen.locallyPathConnectedSpace
  let ψ : FundamentalGroup ↥(SolidTorusCore.coresCompl S.closedSolid) (ρ (c 0)) →* ℂˣ :=
    (φ₁ / φ₂).comp (FundamentalGroup.map ι (ρ (c 0)))
  have hψ : ψ = 1 := by
    refine SolidTorusCore.eq_one_of_meridians S.isClosedEmbedding_closedSolid
      S.eq_of_closedSolid_eq S.isOpen_image_closedSolid (EuclideanSpace ℝ (Fin 3)) ψ
      fun (i : Fin S.coreLink.numComponents) => ?_
    set m := SolidTorusCore.coresMeridian S.isClosedEmbedding_closedSolid S.eq_of_closedSolid_eq i
    let b : Path (ρ (c 0)) (m 1) := PathConnectedSpace.somePath _ _
    refine killsLoopsThrough_of_curve ψ m b ?_
    let G := FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((b.trans (circlePath.map m.continuous)).trans b.symm))
    have hG : LoopRepresents (fun t : ℝ => m (Circle.exp (2 * Real.pi * t))) G :=
      ⟨(circlePath.map m.continuous).cast (by simp) (by simp), b.cast rfl (by simp),
        fun t => rfl,
        congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))⟩
    have hGι := hG.map ι
    have hX₁ : LoopRepresents
        (S.spaceMap ∘ (ι ∘ fun t : ℝ => m (Circle.exp (2 * Real.pi * t))))
        (g₁ i) := by
      convert hg₁ i using 1
      funext t
      show S.e (S.T i (1, (Circle.exp (2 * Real.pi * t) : ℂ))) = _
      simpa using S.exchange i 1 (Circle.exp (2 * Real.pi * t)) 1 one_pos
    have hbase : LoopRepresents
        (S.spaceToLink ∘ (ι ∘ fun t : ℝ => m (Circle.exp (2 * Real.pi * t))))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (S.meridianPath i))) := by
      have hm : (S.spaceToLink ∘ (ι ∘ fun t : ℝ => m (Circle.exp (2 * Real.pi * t)))) 0 =
          S.meridianBase i := Subtype.ext (by
        show S.T i (1, (Circle.exp (2 * Real.pi * 0) : ℂ)) = S.T i (Circle.exp (2 * Real.pi * 0), 1)
        simp)
      refine ⟨(S.meridianPath i).cast hm hm, (Path.refl _).cast rfl hm, fun t => Subtype.ext ?_, ?_⟩
      · show S.T i (Circle.exp (2 * Real.pi * 0), unitPoint t) = _
        simp [ι, m, SolidTorusCore.coresMeridian, closedSolid, SolidTorus.boundaryMap, unitPoint,
          spaceToLink]
      · refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
        refine Path.Homotopic.symm ?_
        exact ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _))
    have e₁ : φ₁ (FundamentalGroup.map ι (ρ (c 0)) G) = h (g₁ i) := h₁ hGι hX₁
    have hg'' := hbase.mulEquivOfPath
      (PathConnectedSpace.somePath (S.meridianBase i) x)
    show φ₁ (FundamentalGroup.map ι (ρ (c 0)) G) / φ₂ (FundamentalGroup.map ι (ρ (c 0)) G) = 1
    rw [div_eq_one, e₁]
    show h (g₁ i) = ∏ k, (h (g₁ k) ^ d k) ^ (θ (FundamentalGroup.map ι (ρ (c 0)) G)).toAdd k
    have hlk' : (θ (FundamentalGroup.map ι (ρ (c 0)) G)).toAdd = Pi.single i (d i) := by
      rw [h₂ hGι hg'', ← hlk i]
      refine congrArg Multiplicative.toAdd ?_
      rw [Link.map_complementMap_conj, Link.angleHom_conj]
    rw [hlk', Finset.prod_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zpow_zero])
      (fun hk => absurd (Finset.mem_univ i) hk), Pi.single_eq_same, ← zpow_mul, hunit, zpow_one]
  refine MonoidHom.ext fun γ' => ?_
  have := DFunLike.congr_fun hψ (FundamentalGroup.map ρ (c 0) γ')
  rw [MonoidHom.comp_apply, MonoidHom.div_apply, MonoidHom.one_apply, div_eq_one] at this
  have e : FundamentalGroup.map ι (ρ (c 0)) (FundamentalGroup.map ρ (c 0) γ') = γ' := by
    obtain ⟨p, rfl⟩ : ∃ p : Path (c 0) (c 0),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = γ' :=
      Quotient.inductionOn γ' fun p => ⟨p, rfl⟩
    exact congrArg (fun r => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))
      (Path.ext rfl)
  rwa [e] at this

end Skein.SurgeryCores

end Canon
