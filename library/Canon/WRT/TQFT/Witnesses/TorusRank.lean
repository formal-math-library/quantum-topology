/-
Values of the quantum invariant of closed extended 3-manifolds on the gluings of two solid tori.
-/
import Canon.Lemmas.Export.TQFT.TorusLevels
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SolidTorus
import Canon.Lemmas.WRT.PointStateSpace.TorusPairs
import Canon.WRT.TQFT.Witnesses.SphereBracket
import Canon.WRT.TQFT.Witnesses.Values

/-!
# Framed links in two solid tori that glue to the 3-sphere

At a primitive `2p`-th root of unity there are `(p - 1) / 2` framed links in each of two solid tori
such that the values of `θ_p` on the gluings, the 3-sphere with the union of two of the links, form
a regular matrix (`WRT.exists_isGluedValue_torus`).  By `WRT.exists_isPairValue_skein` these values
are a multiple of the Hopf pairing of the skeins of the two solid tori, and the space
`WRT.BHMVSpace` of this pairing has the dimension `(p - 1) / 2`.
-/

open scoped Manifold ContDiff
open Set Metric Skein BordismB

noncomputable section

namespace WRT

/-- Finitely many vectors of a family that spans can be chosen independent, as many as there are
independent vectors. -/
theorem exists_linearIndependent_comp {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    {f : ι → V} (hf : Submodule.span ℂ (range f) = ⊤) {n : ℕ} {v : Fin n → V}
    (hv : LinearIndependent ℂ v) : ∃ k : Fin n → ι, LinearIndependent ℂ (f ∘ k) := by
  obtain ⟨b, hb, hspan, hi⟩ := exists_linearIndependent ℂ (range f)
  let B := Module.Basis.mk hi (by rw [Subtype.range_coe, hspan, hf])
  have h := hv.cardinal_lift_le_rank
  rw [← B.mk_eq_rank''] at h
  obtain ⟨g⟩ : Nonempty (Fin n ↪ b) := Cardinal.lift_mk_le'.1 h
  choose k hk using fun i => hb (g i).2
  refine ⟨k, ?_⟩
  rw [show f ∘ k = (fun x : b => (x : V)) ∘ g from funext hk]
  exact hi.comp g g.injective

/-- A splitting of genus one of the 3-sphere with the reversed standard orientation. -/
theorem exists_neg_heegaardSplitting :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1, s.lower = Clifford.lower ∧
      s.upper = Clifford.upper ∧ s.bicollar = Clifford.bicollar ∧
      s.orientation = -Manifold.sphereOrientation 3 :=
  ⟨HeegaardSplitting.ofIsHeegaardSplitting (-Manifold.sphereOrientation 3) Clifford.lower
    Clifford.upper Clifford.bicollar Clifford.isHeegaardSplitting
    Clifford.isLocalDiffeomorph_bicollar Clifford.injective_bicollar
    FurtherTheory.TwistEigenvalue.preserves_neg_bicollar Clifford.image_bicollar_zero
    (fun p t ht => (Clifford.bicollar_mem_lower_iff (p, t)).2 ht)
    (fun p t ht => (Clifford.bicollar_mem_upper_iff (p, t)).2 ht), rfl, rfl, rfl, rfl⟩

/-- A framed link in an open part `U` of the 3-sphere comes from every piece of the extended
3-sphere that contains `U` off its boundary. -/
theorem exists_framedLink_piece
    {U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {oU : Manifold.Orientation (𝓡 3) U}
    {oS : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hU : oU.Preserves oS Subtype.val) {S S' : BordismB.ClosedOrientedManifold 2}
    {M : BordismB S S'} {j : M.carrier → (BordismB.sphere 2).carrier} (hj : Function.Injective j)
    (hloc : ∀ w, w ∉ (𝓡∂ (2 + 1)).boundary M.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j w)
    (hmem : ∀ x ∈ U, ∃ w, w ∉ (𝓡∂ (2 + 1)).boundary M.carrier ∧ j w = CGP.UnitBall.s3Diffeo x)
    (L : FramedLink (𝓡 3) U) : ∃ L' : FramedLink (𝓡∂ (2 + 1)) M.carrier,
      j '' L' = CGP.UnitBall.s3Diffeo '' (Subtype.val '' (L : Set U)) := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have h1 : IsBandFamily (𝓡 3) fun i q => ((b i q : U) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    hb.comp_of_preserves contMDiff_subtype_val Subtype.val_injective hU
  have h2 : IsBandFamily (𝓡∂ (2 + 1)) fun i q => CGP.UnitBall.s3Diffeo (b i q : U) :=
    h1.comp_of_preserves (o := Manifold.sphereOrientation (2 + 1))
      (o' := (BordismB.sphere 2).orientation) CGP.UnitBall.s3Diffeo.contMDiff
      CGP.UnitBall.s3Diffeo.injective (Manifold.ModelChange.preserves_equiv _ _ _)
  obtain ⟨L', hL'⟩ := exists_framedLink_preimage hj hloc h2 fun i q => hmem _ (b i q).2
  refine ⟨L', hL'.trans ?_⟩
  rw [show (L : Set U) = bandSet b from hL]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨_, ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩

/-- Every framed link in the 3-sphere is one in the extended 3-sphere of weight `0`, with the same
values. -/
theorem isExtendedValue_sphere_of_isPairValue {p : ℕ} {A : ℂˣ}
    {Λ : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {v : ℂ}
    (h : IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      Λ v) : ∃ L : FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier,
      (L : Set (BordismB.sphere 2).carrier) =
        CGP.UnitBall.s3Diffeo '' (Λ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      IsExtendedValue p A (extendedSphere 0) L v := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (2 + 1 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (extendedSphere 0).toBordismB.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  let ψ := CGP.UnitBall.s3Diffeo
  have ho : (Manifold.sphereOrientation (2 + 1)).Preserves (BordismB.sphere 2).orientation ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  refine ⟨Λ.map ψ, FramedLink.coe_map ψ.contMDiff ψ.injective ho Λ, ?_⟩
  have h' := IsExtendedValue.of_isPairValue (X := extendedSphere 0) h.overHalfSpace
  have e : kappa p A ^ (0 : ℤ) * v = v := by rw [zpow_zero, one_mul]
  exact e ▸ h'

/-- The solid tori on the two sides of the Clifford torus contain framed links whose unions have
values of `θ_p` that form a regular matrix of size `(p - 1) / 2`. -/
theorem exists_isGluedValue_torus (p : ℕ) (A : ℂˣ) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty)
      (L : Fin ((p - 1) / 2) → FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier)
      (K : Fin ((p - 1) / 2) → FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
      (v : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℂ),
      Function.Injective L ∧ (∀ i k, IsGluedValue p A H (L i) N (K k) (v i k)) ∧ v.det ≠ 0 := by
  obtain ⟨B, rfl⟩ : ∃ B : ℂˣ, A = B⁻¹ := ⟨A⁻¹, (inv_inv A).symm⟩
  have hB : IsPrimitiveRoot (B : ℂ) (2 * p) := by
    rw [IsPrimitiveRoot.coe_units_iff] at hA ⊢
    exact inv_inv B ▸ hA.inv
  obtain ⟨s, hl, hu, hb, ho⟩ := exists_neg_heegaardSplitting
  obtain ⟨e, he⟩ : ∃ e : SkeinModule s.orientation ℂ B ≃ₗ[ℂ] ℂ, ∀ Λ,
      IsPairValue p B⁻¹ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ
        (eta p B⁻¹ * e (SkeinModule.mk _ ℂ B Λ)) := by
    obtain ⟨e, -, he⟩ := exists_isPairValue_skein p B⁻¹
    rw [ho]
    exact ⟨(SkeinModule.negEquiv _ ℂ B).trans e, he⟩
  obtain ⟨H, N, j₁, j₂, hG, -, hr, hbd⟩ := exists_torusGluing
  have hg : BordismB.IsGluing H.toBordismB N.toBordismB (BordismB.sphere 2) j₁ j₂ := hG.1
  have hψ := fun x => CGP.UnitBall.s3Diffeo.symm_apply_apply x
  choose L hL using exists_framedLink_piece s.preserves_lower (BordismB.IsGluing.injective_left hg)
    (fun w hw => (hg.2.2.2.1 w fun h => hw (H.toBordismB.boundary_eq ▸ Or.inr h)).1) fun x hx => by
      rw [hl, Clifford.mem_lower_iff] at hx
      obtain ⟨w, hw⟩ : CGP.UnitBall.s3Diffeo x ∈ range j₁ := by
        rw [hr, mem_ofPred_eq, hψ]
        exact hx.le
      refine ⟨w, fun h => ?_, hw⟩
      have h' := (hbd w).1 h
      rw [hw, hψ] at h'
      exact hx.ne h'
  choose K hK using exists_framedLink_piece s.preserves_upper hg.2.1.2
    (fun w hw => (hg.2.2.2.2.1 w fun h => hw (N.toBordismB.boundary_eq ▸ Or.inl h)).1)
    fun x hx => by
      rw [hu, Clifford.mem_upper_iff] at hx
      have hout : ∀ w, j₁ w ≠ CGP.UnitBall.s3Diffeo x := fun w hw => by
        have hm := mem_range_self (f := j₁) w
        rw [hw, hr, mem_ofPred_eq, hψ] at hm
        exact hx.not_ge hm
      obtain ⟨w, hw⟩ := ((eq_univ_iff_forall.1 hg.2.2.1.1) (CGP.UnitBall.s3Diffeo x)).resolve_left
        fun ⟨w, hw⟩ => hout w hw
      refine ⟨w, fun h => ?_, hw⟩
      rw [N.toBordismB.boundary_eq] at h
      rcases h with ⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, -, -⟩
      · obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext
          (ht.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
        exact hout _ (((hg.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩).trans hw)
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
  -- the values of the unions
  let P := BHMVSpace.hopfPairing s ℂ B
  let c : FramedLink (𝓡 3) s.lower → FramedLink (𝓡 3) s.upper → ℂ := fun Λ Λ' =>
    eta p B⁻¹ * e (P (SkeinModule.mk _ ℂ B Λ) (SkeinModule.mk _ ℂ B Λ'))
  have hc : ∀ Λ Λ', IsGluedValue p B⁻¹ H (L Λ) N (K Λ') (c Λ Λ') := fun Λ Λ' => by
    have hd : Disjoint (range (Subtype.val : s.lower → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (range (Subtype.val : s.upper → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
      rw [Subtype.range_coe, Subtype.range_coe]
      exact s.isSplittingCollar.disjoint
    obtain ⟨M, hM⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
      Subtype.val_injective s.preserves_lower contMDiff_subtype_val Subtype.val_injective
      s.preserves_upper hd Λ Λ'
    obtain ⟨X, hX, hXv⟩ := isExtendedValue_sphere_of_isPairValue (he M)
    rw [← s.isUnionPairing_hopfPairing ℂ B Λ Λ' M hM] at hXv
    exact ⟨extendedSphere 0, X, j₁, j₂, hG, by rw [hX, hM, image_union, ← hL, ← hK], hXv⟩
  -- links of the first solid torus with independent vectors
  obtain ⟨l, hl⟩ := exists_linearIndependent_comp (f := BHMVSpace.ofLink s ℂ B)
    (Submodule.eq_top_iff'.2 fun x => by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      induction u using SkeinModule.induction_on with
      | hmk Λ => exact Submodule.subset_span ⟨Λ, rfl⟩
      | hadd y z hy hz => exact Submodule.add_mem _ hy hz
      | hsmul r y hy => exact Submodule.smul_mem _ r hy)
    (Export.TorusLevels.linearIndependent_colour s hl hb (A := B) (d := (p - 1) / 2)
      fun m h0 hm h => by
        rw [← pow_mul] at h
        exact hB.pow_ne_one_of_pos_of_lt (by omega) (by omega) h)
  -- links of the second solid torus that tell them apart
  obtain ⟨k, hk⟩ := exists_linearIndependent_comp (f := fun Λ' i => c (l i) Λ')
    (by
      by_contra hspan
      obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hspan)
      have hη : eta p B⁻¹ ≠ 0 := by
        have hp : 3 ≤ p := by
          by_contra hp
          have : IsEmpty (Fin ((p - 1) / 2)) := ⟨fun i => by have := i.2; omega⟩
          exact hφ0 (Subsingleton.elim _ _)
        have h4 := hA.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by omega)
        rw [eta]
        refine div_ne_zero (fun h => h4 ?_) (mul_ne_zero Complex.I_ne_zero
          (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))))
        have hinv : ((B⁻¹ : ℂˣ) : ℂ) * ((B⁻¹⁻¹ : ℂˣ) : ℂ) = 1 := (B⁻¹).mul_inv
        linear_combination ((B⁻¹ : ℂˣ) : ℂ) ^ 2 * h +
          (((B⁻¹ : ℂˣ) : ℂ) * ((B⁻¹⁻¹ : ℂˣ) : ℂ) + 1) * hinv
      have hP : P (∑ i, φ (Pi.single i 1) • SkeinModule.mk _ ℂ B (l i)) = 0 := by
        refine SkeinModule.hom_ext _ ℂ B fun Λ' => e.injective ?_
        have h := LinearMap.mem_ker.1 (hφ (Submodule.subset_span ⟨Λ', rfl⟩))
        rw [φ.pi_apply_eq_sum_univ] at h
        rw [LinearMap.zero_apply, map_zero]
        refine (mul_eq_zero.1 ?_).resolve_left hη
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
        rw [show (fun j => if i = j then (1 : ℂ) else 0) = Pi.single i 1 from
          funext fun j => by rw [Pi.single_apply]; exact if_congr eq_comm rfl rfl]
        show _ = c (l i) Λ' • _
        rw [smul_eq_mul]
        ring
      have h0 := Fintype.linearIndependent_iff.1 hl (fun i => φ (Pi.single i 1)) (by
        refine Eq.trans ?_ ((Submodule.Quotient.mk_eq_zero (BHMVSpace.kernel s ℂ B)).2
          (LinearMap.mem_ker.2 hP))
        exact ((map_sum (BHMVSpace.mk s ℂ B) _ _).trans
          (Finset.sum_congr rfl fun i _ => map_smul _ _ _)).symm)
      exact hφ0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring (h0 i)))
    (Pi.basisFun ℂ (Fin ((p - 1) / 2))).linearIndependent
  have hLi : Function.Injective L := fun Λ Λ' h => SetLike.coe_injective
    (Subtype.val_injective.image_injective (CGP.UnitBall.s3Diffeo.injective.image_injective
      ((hL Λ).symm.trans (h ▸ hL Λ'))))
  refine ⟨H, N, L ∘ l, K ∘ k, Matrix.of fun i j => c (l i) (k j),
    hLi.comp hl.injective.of_comp, fun i j => hc _ _, ?_⟩
  rw [← Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hk)).ne_zero

end WRT
