import Canon.Other.Proofs.Knot.SmoothRationalSurgery
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreShift
import Canon.Other.Proofs.Lemmas.Skein.Torus.Spanning
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.FillingTubes
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.PlatAxis
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.ThreeTubes

/-!
# Products of powers of three cores span a filling of the torus knot

In a filling of `T(2, 2n + 1)` every skein comes from the complement of the knot, where skeins of a
tube about the axis span over the meridian. Meridians lie in the new solid torus, so every skein is
a combination of links in the new solid torus and that tube. In three disjoint tubes that hold
both, such a link is a product of skeins of the tubes, each a polynomial in its core.

## Main results

* `Canon.Skein.surjective_coreSkeinOf`
* `Canon.TwoStrandTorusKnot.span_monomialValue_eq_top`
-/

noncomputable section

open Set Function Polynomial
open Canon.SolidTorus (coreComplement coreMeridianAction shearedCurve)
open scoped Manifold ContDiff

namespace Canon.Skein

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Every skein of the solid torus comes from its shell. -/
lemma surjective_shellMap : Surjective (LensSpace.shellMap R A) := by
  intro x
  induction x using SkeinModule.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hadd a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u + v, map_add _ _ _⟩
  | hmk r L =>
    obtain ⟨L', hL'⟩ := SolidTorus.exists_map_isIsotopic (τ := id) contMDiff_id injective_id
      (isOrientationPreserving_id SolidTorus.orientation) L
    have : Nonempty (Torus × openUnitInterval) := ⟨((1, 1), middleHeight)⟩
    obtain ⟨P, hP⟩ := FramedLink.exists_map_eq_of_image_subset SolidTorus.contMDiff_shell
      SolidTorus.shell_injective (fun p => (SolidTorus.isOrientationPreserving_shell p).bijective)
      (L'.map contMDiff_subtype_val Subtype.val_injective
        (SolidTorus.orientation.isOrientationPreserving_restrict _).injective_mfderiv) (by
        rw [FramedLink.image_map, SolidTorus.range_shell]
        rintro _ ⟨x, -, rfl⟩ hx
        exact (SolidTorus.mem_coreComplement continuous_id).1 x.2
          ⟨(x : Circle × ℂ).1, Prod.ext rfl hx.symm⟩)
    refine ⟨r • SkeinAlgebra.mk _ R A P, ?_⟩
    rw [map_smul]
    congr 1
    refine (SkeinModule.map_mk SolidTorus.contMDiff_shell SolidTorus.shell_injective
      SolidTorus.isOrientationPreserving_shell P).trans ?_
    rw [hP]
    exact SkeinModule.mk_eq_mk_of_isIsotopic hL'

/-- Every skein of the solid torus is a polynomial in the core. -/
theorem surjective_coreSkeinOf : Surjective (coreSkeinOf R A) := by
  intro x
  obtain ⟨y, rfl⟩ := surjective_shellMap R A x
  have hy := Torus.top_le_span_threadedFamily A (Submodule.mem_top (x := y))
  refine (Submodule.span_le (p := (LinearMap.range (coreSkeinOf R A)).comap
    (LensSpace.shellMap R A))).2 ?_ hy
  rintro _ ⟨_ | v, rfl⟩
  · exact ⟨1, congrArg (LensSpace.shellMap R A)
      (map_one (aeval (shearedCurve (R := R) A 0 (1, 0))))⟩
  · refine ⟨ProductToSum.curvePolynomial A v.1, ?_⟩
    refine ((SolidTorus.filling_shellMap 0).apply_curve v.1).symm.trans ?_
    simp [shearedCurve]
    rfl

variable {R A} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {T : Fin 3 → Circle × ℂ → M}

namespace ThreeTubes

/-- A link in three tubes is a combination of products of powers of their cores. -/
theorem mk_mem_span_monomialValue (h : IsDisjointTriple SolidTorus.orientation o T)
    (L : FramedLink I M) (hL : L.image ⊆ ⋃ i, range (T i)) :
    SkeinModule.mk o R A L ∈
      Submodule.span R (range (WeightReduction.monomialValue (coreProduct R A h))) := by
  classical
  have hopen : ∀ i, IsOpen (range (T i)) := fun i =>
    (isOpen_range_and_contMDiffOn_invFun (h.smooth i) (h.injective i)
      fun x => (h.oriented i x).bijective).1
  have hc : ∀ c i, L.curve c 0 ∈ range (T i) → ∀ t, L.curve c t ∈ range (T i) := fun c i hi t => by
    have hsub : range (L.curve c) ⊆ range (T i) ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin 3)), range (T j) := by
      rintro _ ⟨s, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hL (L.proj_band_mem_image c s))
      rcases eq_or_ne j i with rfl | hne
      · exact .inl hj
      · exact .inr (mem_biUnion (show j ∈ ({i}ᶜ : Set (Fin 3)) from hne) hj)
    exact (isPreconnected_range (L.continuous_curve c)).subset_left_of_subset_union (hopen i)
      (isOpen_biUnion fun j _ => hopen j)
      (disjoint_iUnion₂_right.2 fun j hj => h.disjoint (Ne.symm hj)) hsub
      ⟨_, ⟨0, rfl⟩, hi⟩ (mem_range_self t)
  let e : ∀ i, Fin (Fintype.card {c // L.curve c 0 ∈ range (T i)}) ↪ Fin L.numComponents :=
    fun i => (Fintype.equivFin _).symm.toEmbedding.trans (Embedding.subtype _)
  choose P hP using fun i => FramedLink.exists_map_eq_of_image_subset (h.smooth i) (h.injective i)
    (fun x => (h.oriented i x).bijective) (L.sublink (e i)) fun x hx => by
      obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx
      exact hc _ i ((Fintype.equivFin {c // L.curve c 0 ∈ range (T i)}).symm j).2 t
  choose f hf using fun i => surjective_coreSkeinOf R A (SkeinModule.mk _ R A (P i))
  have hsupp : L.support = ⋃ i, tangentMap _ I (T i) '' (P i).support := by
    simp only [← FramedLink.support_map (P _) (h.smooth _) (h.injective _)
      (fun x => (h.oriented _ x).bijective.injective), hP]
    ext v
    simp only [FramedLink.support, mem_iUnion, mem_range]
    constructor
    · rintro ⟨c, t, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hL (L.proj_band_mem_image c 0))
      refine ⟨i, Fintype.equivFin {c // L.curve c 0 ∈ range (T i)} ⟨c, hi⟩, t, ?_⟩
      show L.band (e i (Fintype.equivFin {c // L.curve c 0 ∈ range (T i)} ⟨c, hi⟩)) t = _
      simp [e]
    · rintro ⟨i, j, t, rfl⟩
      exact ⟨e i j, t, rfl⟩
  have key : coreProduct R A h (f 0) (f 1) (f 2) = SkeinModule.mk o R A L := by
    simp only [coreProduct, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.lcomp_apply', LinearMap.comp_apply, hf]
    refine h.tripleUnion_mk (hsupp.trans (iUnion_congr fun i => ?_))
    fin_cases i <;> rfl
  rw [← key]
  induction f 0 using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply]; exact add_mem ha hb
  | monomial a x =>
    induction f 1 using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
    | monomial b y =>
      induction f 2 using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | monomial c z =>
        simp only [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨![a, b, c], rfl⟩)))

end ThreeTubes

end Canon.Skein

namespace Canon.TwoStrandTorusKnot

open SphereThree
open SolidTorus (radialShift shell tubeProfile isRadialProfile_tubeProfile)
open KnotPolynomial (coreMeridian)

/-- An operator of the meridian adds a small meridian to a link off the core. -/
lemma exists_coreMeridianAction_mk {τ : Circle × ℂ → SphereThree}
    (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
    (ho : IsOrientationPreserving SolidTorus.orientation (ManifoldOrientation.sphere 3) τ)
    (R : Type*) [CommRing R] (A : Rˣ) (W : FramedLink (𝓡 3) (coreComplement τ)) :
    ∃ U : FramedLink (𝓡 3) (coreComplement τ),
      coreMeridianAction hτ hi ho R A (SkeinModule.mk _ R A W) = SkeinModule.mk _ R A U ∧
      ∀ x ∈ U.image, x ∈ W.image ∨ ∃ p : Circle × ℂ, p.2 ≠ 0 ∧ τ p = x := by
  have hcl : IsClosed (Subtype.val '' W.image) :=
    ((FramedLink.isCompact_image W).image continuous_subtype_val).isClosed
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hcl.isOpen_compl.preimage hτ.continuous) fun p hp => by
      rintro ⟨x, -, hx⟩
      exact (SolidTorus.mem_coreComplement hτ.continuous).1 x.2
        ⟨p.1, by rw [hx, show p = (p.1, 0) from Prod.ext rfl hp.2]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  have hW : ∀ p : Circle × ℂ, ‖p.2‖ < ε → τ p ∉ Subtype.val '' W.image := fun p hp =>
    huv ⟨hu (mem_univ p.1), hball (mem_ball_zero_iff.2 hp)⟩
  set m := coreMeridian hτ hi ho hε
  have hm : ∀ x ∈ m.image, ∃ p : Circle × ℂ, p.2 ≠ 0 ∧ ‖p.2‖ < ε ∧ τ p = x := fun x hx => by
    simp only [m, coreMeridian, FramedLink.image_map] at hx
    obtain ⟨q, -, rfl⟩ := hx
    have hp := isRadialProfile_tubeProfile.const_mul hε
    refine ⟨radialShift (fun r => ε * tubeProfile r) (shell q),
      SolidTorus.radialShift_snd_ne_zero hp (SolidTorus.shell_snd_ne_zero q), ?_, rfl⟩
    obtain ⟨ρ, hρ, e⟩ := SolidTorus.exists_norm_radialShift_shell hp q
    rw [e]
    exact (mul_lt_iff_lt_one_right hε).2 (SolidTorus.tubeProfile_lt_one ρ)
  have hd : Disjoint m.image W.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨p, -, hp, e⟩ := hm x hx
    exact hW p hp ⟨x, hx', e.symm⟩
  refine ⟨m.union W hd, SolidTorus.coreUnion_mk hτ hi ho R A _ hε hW ?_, fun x hx => ?_⟩
  · exact FramedLink.support_union m W hd
  · rw [FramedLink.image_union] at hx
    exact hx.symm.imp id fun h => (hm x h).imp fun p hp => ⟨hp.1, hp.2.2⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {p q : ℤ} {n : ℕ} {τ : Circle × ℂ → SphereThree}
  {σ : Circle × ℂ → M} {ψ : SphereThree → M}

omit [T2Space M] in
/-- Off the core the gluing takes the tube about the knot into the new solid torus. -/
lemma apply_mem_range_newTube (g : IsRationalSurgeryGluing o (knot n) p q τ σ ψ) {x : Circle × ℂ}
    (hx : x.2 ≠ 0) : ψ (τ x) ∈ range σ := by
  obtain ⟨e, f, hdet, hglue⟩ := g.gluing
  set w : Circle := ⟨x.2 / ‖x.2‖, by simp [Submonoid.unitSphere, hx]⟩
  refine ⟨(x.1 ^ p * w ^ (-q), (‖x.2‖ : ℂ) * (x.1 ^ (-f) * w ^ e : Circle)), ?_⟩
  rw [hglue _ _ _ (norm_pos_iff.2 hx)]
  have h1 : (x.1 ^ p * w ^ (-q)) ^ e * (x.1 ^ (-f) * w ^ e) ^ q = x.1 := by
    rw [mul_zpow, mul_zpow, mul_mul_mul_comm, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add, ← zpow_add, show p * e + -f * q = 1 by linear_combination hdet,
      show -q * e + e * q = 0 by ring, zpow_one, zpow_zero, mul_one]
  have h2 : (x.1 ^ p * w ^ (-q)) ^ f * (x.1 ^ (-f) * w ^ e) ^ p = w := by
    rw [mul_zpow, mul_zpow, mul_mul_mul_comm, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add, ← zpow_add, show p * f + -f * p = 0 by ring,
      show -q * f + e * p = 1 by linear_combination hdet, zpow_one, zpow_zero, one_mul]
  rw [h1, h2]
  refine congrArg (ψ ∘ τ) (Prod.ext rfl ?_)
  show (‖x.2‖ : ℂ) * (x.2 / ‖x.2‖) = x.2
  rw [mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Fin 3 → Circle × ℂ → M}
  {α : Circle × ℂ → SphereThree}

/-- **Products of powers of three cores span a filling.** If three disjoint tubes in a filling of
the model of `T(2, 2n + 1)`, the last the new solid torus, hold the image of a tube about the
great circle that the knot winds twice round, the products of powers of their cores span. -/
theorem span_monomialValue_eq_top (g : IsRationalSurgeryGluing o (knot n) p q τ σ ψ)
    (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
    (ho : IsOrientationPreserving SolidTorus.orientation (ManifoldOrientation.sphere 3) τ)
    (h : Skein.IsDisjointTriple SolidTorus.orientation o T) (hσ : T 2 = σ)
    (hα : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ α) (hαi : Injective α)
    (hαo : IsOrientationPreserving SolidTorus.orientation (ManifoldOrientation.sphere 3) α)
    (hαK : ∀ x, α x ∉ knot n)
    (haxis : (range fun z : Circle => swapCoords (standardTubeMap (z, 0))) ⊆ range α)
    (hαT : ∀ x, ψ (α x) ∈ ⋃ i, range (T i)) :
    Submodule.span R
      (range (WeightReduction.monomialValue (Skein.ThreeTubes.coreProduct R A h))) = ⊤ := by
  have hcore : range (fun z : Circle => τ (z, 0)) = knot n := g.tube.1.range_core
  have hmem : ∀ y, y ∈ coreComplement τ ↔ y ∉ knot n := fun y =>
    hcore ▸ SolidTorus.mem_coreComplement hτ.continuous
  have hU : (coreComplement τ : Set SphereThree) = (knot n)ᶜ := Set.ext hmem
  have hψat : ∀ x : coreComplement τ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x =>
    g.contMDiffOn.contMDiffAt (hU ▸ (coreComplement τ).2.mem_nhds x.2)
  set j : coreComplement τ → M := fun x => ψ x
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j := fun x => (hψat x).comp x contMDiff_subtype_val.contMDiffAt
  have hji : Injective j := fun x y e =>
    Subtype.ext (g.injOn ((hmem _).1 x.2) ((hmem _).1 y.2) e)
  have hjo : IsOrientationPreserving ((ManifoldOrientation.sphere 3).restrict (coreComplement τ))
      o j := fun x => PreservesOrientationAt.comp (g.orientation x ((hmem _).1 x.2))
    ((ManifoldOrientation.sphere 3).isOrientationPreserving_restrict _ x)
    ((hψat x).mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  set J := SkeinModule.map R A hj hji hjo
  set S := Submodule.span R
    (range (WeightReduction.monomialValue (Skein.ThreeTubes.coreProduct R A h)))
  have hJ : Surjective J := by
    have hσc : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ := hσ ▸ h.smooth 2
    have hσo : IsOrientationPreserving SolidTorus.orientation o σ := hσ ▸ h.oriented 2
    have : Nonempty (coreComplement τ) :=
      ⟨⟨τ (1, 1), SolidTorus.apply_mem_coreComplement hτ.continuous hi one_ne_zero⟩⟩
    intro y
    induction y using SkeinModule.induction_on with
    | h0 => exact ⟨0, map_zero _⟩
    | hadd a b ha hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      exact ⟨u + v, map_add _ _ _⟩
    | hmk r L =>
      obtain ⟨L', hL'⟩ := SolidTorus.exists_map_isIsotopic hσc (hσ ▸ h.injective 2) hσo L
      obtain ⟨P, hP⟩ := FramedLink.exists_map_eq_of_image_subset hj hji
        (fun x => (hjo x).bijective) (L'.map contMDiff_subtype_val Subtype.val_injective
          (o.isOrientationPreserving_restrict _).injective_mfderiv) (by
          rw [FramedLink.image_map]
          rintro _ ⟨x, -, rfl⟩
          obtain ⟨y, hy, e⟩ :=
            g.image_compl.ge ((SolidTorus.mem_coreComplement hσc.continuous).1 x.2)
          exact ⟨⟨y, (hmem y).2 hy⟩, e⟩)
      exact ⟨r • SkeinModule.mk _ R A P, by
        rw [map_smul, SkeinModule.map_mk, hP, SkeinModule.mk_eq_mk_of_isIsotopic hL']⟩
  -- a link that the gluing takes into the tubes stays so with meridians added
  have hgood : ∀ (k : ℕ) (W : FramedLink (𝓡 3) (coreComplement τ)),
      (∀ x ∈ W.image, j x ∈ ⋃ i, range (T i)) →
      J ((coreMeridianAction hτ hi ho R A ^ k) (SkeinModule.mk _ R A W)) ∈ S := by
    intro k
    induction k with
    | zero =>
      intro W hW
      rw [pow_zero, Module.End.one_apply, SkeinModule.map_mk]
      refine Skein.ThreeTubes.mk_mem_span_monomialValue h _ ?_
      rw [FramedLink.image_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hW x hx
    | succ k ih =>
      intro W hW
      obtain ⟨U, hXU, hUi⟩ := exists_coreMeridianAction_mk hτ hi ho R A W
      rw [pow_succ, Module.End.mul_apply, hXU]
      refine ih U fun x hx => ?_
      obtain hx | ⟨y, hy, e⟩ := hUi x hx
      · exact hW x hx
      · exact mem_iUnion.2 ⟨2, hσ ▸ show ψ (x : SphereThree) ∈ range σ from
          e ▸ apply_mem_range_newTube g hy⟩
  set α' : Circle × ℂ → coreComplement τ := fun x => ⟨α x, (hmem _).2 (hαK x)⟩
  have hα' : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ α' :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 hα
  have hα'i : Injective α' := fun x y e => hαi (congrArg Subtype.val e)
  have hα'o : IsOrientationPreserving SolidTorus.orientation
      ((ManifoldOrientation.sphere 3).restrict (coreComplement τ)) α' :=
    IsOrientationPreserving.codRestrict hα hαo _ _
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨s, rfl⟩ := hJ y
  have hs := (span_pow_map_axisTube_eq_top n hτ hi ho hcore hα' hα'i hα'o haxis (R := R)
    (A := A)).ge (Submodule.mem_top (x := s))
  refine (Submodule.span_le (p := S.comap J)).2 ?_ hs
  rintro _ ⟨⟨k, x⟩, rfl⟩
  show J _ ∈ S
  induction x using SkeinModule.induction_on with
  | h0 => simp only [map_zero]; exact S.zero_mem
  | hadd a b ha hb => simp only [map_add]; exact S.add_mem ha hb
  | hmk r L =>
    simp only [map_smul, SkeinModule.map_mk]
    refine S.smul_mem _ (hgood k _ fun x hx => ?_)
    rw [FramedLink.image_map] at hx
    obtain ⟨z, -, rfl⟩ := hx
    exact hαT z

/-- The thin tube about the second axis misses the model knot. -/
lemma otherAxisTube_notMem_knot (n : ℕ) (x : Circle × ℂ) : otherAxisTube x ∉ knot n := by
  rintro ⟨h₁, h₂⟩
  set y := shrink x
  have he : otherAxisTube x = swapCoords (standardTubeMap y) := by
    show GreatCircle.planeExchange (standardTubeMap y) = _
    refine ext_coord ?_ ?_ <;>
      simp [swapCoords, GreatCircle.planeExchange, GreatCircle.coe_sphereDiffeo,
        GreatCircle.planeExchangeIsometry_apply, firstCoord, secondCoord, ofCoords, mk']
  have hN : (0 : ℝ) < √(1 + Complex.normSq y.2) :=
    Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg y.2])
  have hf : firstCoord (otherAxisTube x) = y.2 / √(1 + Complex.normSq y.2) := by
    rw [he, swapCoords, firstCoord_ofCoords, secondCoord_standardTubeMap]
  have hs : secondCoord (otherAxisTube x) = (y.1 : ℂ) / √(1 + Complex.normSq y.2) := by
    rw [he, swapCoords, secondCoord_ofCoords, firstCoord_standardTubeMap]
  have h := h₁.2.2.antisymm h₂.2.2
  rw [hf, hs, norm_div, norm_div, Circle.norm_coe, Complex.norm_real,
    Real.norm_of_nonneg hN.le, mul_div_assoc', div_left_inj' hN.ne'] at h
  have hy := norm_shrink_snd_lt x
  have hr : radius ≤ 1 := by
    rw [radius, div_le_one (by positivity)]
    exact Real.one_le_sqrt.2 (by norm_num)
  nlinarith [norm_nonneg y.2]

/-- Products of powers of the cores of the three tubes span the skein module of a filling. -/
theorem span_monomialValue_fillingTubes_eq_top
    (g : IsRationalSurgeryGluing o (knot n) p q (modelTubeMap n) σ ψ)
    (h : Skein.IsDisjointTriple SolidTorus.orientation o (fillingTubes ψ σ))
    (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule.span R
      (range (WeightReduction.monomialValue (Skein.ThreeTubes.coreProduct R A h))) = ⊤ :=
  span_monomialValue_eq_top g
    (isOrientedTube_modelTubeMap n).isLocalDiffeomorph.contMDiff
    (isOpenEmbedding_modelTubeMap n).injective
    (SolidTorus.isOrientationPreserving_of_isOrientedTube (isOrientedTube_modelTubeMap n)) h rfl
    otherAxisTube_spec.1 otherAxisTube_spec.2.1 otherAxisTube_spec.2.2
    (otherAxisTube_notMem_knot n) otherAxis_subset_range fun x => mem_iUnion.2 ⟨1, x, rfl⟩

end Canon.TwoStrandTorusKnot

end
