import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.Uniqueness
import Canon.Other.Proofs.Lemmas.Subfactor.RowEquiv
import Canon.Other.Proofs.Lemmas.Subfactor.TowerExistence
import Canon.Other.Proofs.Subfactor.StandardInvariant

/-!
# Transport of subfactors along isomorphisms

A trace-preserving ⋆-isomorphism of II₁ factors carries a subfactor to one of the same index,
with the same towers and hence the same principal graphs. Together with the uniqueness of the
hyperfinite II₁ factor, a subfactor of one hyperfinite II₁ factor gives one of any other.

## Main results

* `Canon.Subfactor.map`
* `Canon.Subfactor.index_map`
* `Canon.Subfactor.exists_transport_of_isHyperfinite`
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexOrder ENNReal

universe u v w w'

namespace Canon

namespace FiniteVonNeumannAlgebra

section L2Congr

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]
  {Q : Type v} [CStarAlgebra Q] [FiniteVonNeumannAlgebra Q]
  (θ : M ≃⋆ₐ[ℂ] Q) (hθ : ∀ x, tr (θ x) = tr x)

include hθ in
/-- A trace-preserving isomorphism is isometric for the norm of the trace. -/
theorem norm_toL2_starAlgEquiv (x : M) : ‖toL2 (θ x)‖ = ‖toL2 x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toL2_sq, norm_toL2_sq, ← map_star,
    ← map_mul, hθ]

include hθ in
/-- A trace-preserving isomorphism induces a unitary of the Hilbert spaces of the traces. -/
theorem exists_l2_linearIsometryEquiv :
    ∃ W : L2 M ≃ₗᵢ[ℂ] L2 Q, ∀ x, W (toL2 x) = toL2 (θ x) := by
  let g : M →ₗ[ℂ] L2 Q := toL2.comp θ.toStarAlgHom.toAlgHom.toLinearMap
  have hg : ∀ x, ‖g x‖ = ‖toL2 x‖ := norm_toL2_starAlgEquiv θ hθ
  have hgd : DenseRange g := by
    refine (denseRange_toL2 (M := Q)).mono ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := EquivLike.surjective θ y
    exact ⟨x, rfl⟩
  let U : L2 M →L[ℂ] L2 Q := g.extendOfNorm (toL2 (M := M))
  let U' : L2 Q →L[ℂ] L2 M := (toL2 (M := M)).extendOfNorm g
  have hU : ∀ z, U (toL2 z) = g z :=
    LinearMap.extendOfNorm_eq denseRange_toL2 ⟨1, fun z => by rw [one_mul, hg]⟩
  have hU' : ∀ z, U' (g z) = toL2 z :=
    LinearMap.extendOfNorm_eq hgd ⟨1, fun z => by rw [one_mul, hg]⟩
  have h1 : ∀ ξ, U' (U ξ) = ξ := congrFun (denseRange_toL2.equalizer
    (U'.continuous.comp U.continuous) continuous_id (funext fun z => by simp [hU, hU']))
  have h2 : ∀ ξ, U (U' ξ) = ξ := congrFun (hgd.equalizer
    (U.continuous.comp U'.continuous) continuous_id (funext fun z => by simp [hU, hU']))
  have h3 : ∀ ξ, ‖U ξ‖ = ‖ξ‖ := congrFun (denseRange_toL2.equalizer U.continuous.norm
    continuous_norm (funext fun z => by simp [hU, hg]))
  exact ⟨{ toFun := U, invFun := U', left_inv := h1, right_inv := h2
           map_add' := map_add U, map_smul' := map_smul U, norm_map' := h3 }, hU⟩

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type w'} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

include hθ in
/-- The coupling constant does not grow along a spatial isomorphism of representations. -/
theorem moduleDim_le_of_equiv {π : M →⋆ₐ[ℂ] (H →L[ℂ] H)} {π' : Q →⋆ₐ[ℂ] (H' →L[ℂ] H')}
    (W : H ≃ₗᵢ[ℂ] H') (hπ : ∀ a ξ, π' (θ a) (W ξ) = W (π a ξ)) :
    moduleDim π' ≤ moduleDim π := by
  obtain ⟨V, hV⟩ := exists_l2_linearIsometryEquiv θ hθ
  have hVmul : ∀ (a : M) ξ, leftMul (θ a) (V ξ) = V (leftMul a ξ) := fun a =>
    congrFun (denseRange_toL2.equalizer ((leftMul (θ a)).continuous.comp V.continuous)
      (V.continuous.comp (leftMul a).continuous) (funext fun x => by simp [hV]))
  refine le_iInf₂ fun s hs => ?_
  let Φ : (L2 M →L[ℂ] H) → (L2 Q →L[ℂ] H') := fun L =>
    (W.toContinuousLinearEquiv : H →L[ℂ] H') ∘L L ∘L
      (V.symm.toContinuousLinearEquiv : L2 Q →L[ℂ] L2 M)
  have hΦinj : Function.Injective Φ := fun L L' h => by
    refine ContinuousLinearMap.ext fun ξ => W.injective ?_
    simpa [Φ] using congrArg (fun T : L2 Q →L[ℂ] H' => T (V ξ)) h
  let F : ℕ × (L2 M →L[ℂ] H) → ℕ × (L2 Q →L[ℂ] H') := fun p => (p.1, Φ p.2)
  have hFinj : Function.Injective F := fun p p' h =>
    Prod.ext (Prod.mk.inj h).1 (hΦinj (Prod.mk.inj h).2)
  let e : s ≃ F '' s := Equiv.Set.image F s hFinj
  refine iInf₂_le_of_le (F '' s) ⟨fun p a => ?_, fun η => ?_⟩ (le_of_eq ?_)
  · obtain ⟨b, rfl⟩ := EquivLike.surjective θ a
    obtain ⟨q, rfl⟩ := e.surjective p
    refine ContinuousLinearMap.ext fun ξ => ?_
    obtain ⟨ζ, rfl⟩ := V.surjective ξ
    show W (q.1.2 (V.symm (leftMul (θ b) (V ζ)))) = π' (θ b) (W (q.1.2 (V.symm (V ζ))))
    rw [hπ, hVmul, V.symm_apply_apply, V.symm_apply_apply]
    exact congrArg W (congrArg (fun T : L2 M →L[ℂ] H => T ζ) (hs.1 q b))
  · refine e.hasSum_iff.1 ?_
    obtain ⟨ξ, rfl⟩ := W.surjective η
    refine ((W.toContinuousLinearEquiv : H →L[ℂ] H').hasSum (hs.2 ξ)).congr_fun fun q => ?_
    have hadj : ContinuousLinearMap.adjoint (Φ q.1.2) (W ξ) =
        V (ContinuousLinearMap.adjoint q.1.2 ξ) := by
      refine ext_inner_left ℂ fun z => ?_
      obtain ⟨ζ, rfl⟩ := V.surjective z
      rw [ContinuousLinearMap.adjoint_inner_right, V.inner_map_map,
        ContinuousLinearMap.adjoint_inner_right]
      show ⟪W (q.1.2 (V.symm (V ζ))), W ξ⟫_ℂ = _
      rw [V.symm_apply_apply, W.inner_map_map]
    show Φ q.1.2 (ContinuousLinearMap.adjoint (Φ q.1.2) (W ξ)) = _
    rw [hadj]
    show W (q.1.2 (V.symm (V _))) = W (q.1.2 _)
    rw [V.symm_apply_apply]
  · rw [← e.tsum_eq]
    refine tsum_congr fun q => ?_
    show ENNReal.ofReal (‖W (q.1.2 (V.symm (toL2 1)))‖ ^ 2) = _
    rw [W.norm_map, ← map_one θ, ← hV, V.symm_apply_apply]

include hθ in
/-- The coupling constant is invariant under spatial isomorphisms of representations. -/
theorem moduleDim_eq_of_equiv {π : M →⋆ₐ[ℂ] (H →L[ℂ] H)} {π' : Q →⋆ₐ[ℂ] (H' →L[ℂ] H')}
    (W : H ≃ₗᵢ[ℂ] H') (hπ : ∀ a ξ, π' (θ a) (W ξ) = W (π a ξ)) :
    moduleDim π' = moduleDim π := by
  refine le_antisymm (moduleDim_le_of_equiv θ hθ W hπ) (moduleDim_le_of_equiv θ.symm (fun x => ?_)
    W.symm fun a ξ => W.injective ?_)
  · rw [← hθ, StarAlgEquiv.apply_symm_apply]
  · rw [← hπ, W.apply_symm_apply, W.apply_symm_apply, StarAlgEquiv.apply_symm_apply]

end L2Congr

end FiniteVonNeumannAlgebra

namespace Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {Q : Type v} [CStarAlgebra Q] [FiniteVonNeumannAlgebra Q] [IIOneFactor Q]

/-- The image of a subfactor under a trace-preserving isomorphism. -/
def map (N : Subfactor M) (θ : M ≃⋆ₐ[ℂ] Q) (hθ : ∀ x, tr (θ x) = tr x) : Subfactor Q where
  toStarSubalgebra := N.toStarSubalgebra.map θ.toStarAlgHom
  isVonNeumannSubalgebra := fun x hx hc => by
    have hnorm : ∀ a : M, ‖θ a‖ = ‖a‖ := StarAlgEquiv.norm_map θ
    have htr : ∀ a : M, tr (star (θ a) * θ a) = tr (star a * a) := fun a => by
      rw [← map_star, ← map_mul, hθ]
    choose y hy hyx using fun n => (StarSubalgebra.mem_map.1 (hx n).1)
    obtain rfl : (fun n => θ (y n)) = x := funext hyx
    obtain ⟨a, ha, ha1, hlim⟩ := N.isVonNeumannSubalgebra y
      (fun n => ⟨hy n, by simpa [hnorm] using (hx n).2⟩) (by
        simpa only [← map_sub, htr] using hc)
    exact ⟨θ a, StarSubalgebra.mem_map.2 ⟨a, ha, rfl⟩, (hnorm a).le.trans ha1, by
      simpa only [← map_sub, htr] using hlim⟩
  center_eq' := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨a, ha, hza⟩ := StarSubalgebra.mem_map.1 z.2
      have hc : (⟨a, ha⟩ : N.toStarSubalgebra) ∈ Set.center N.toStarSubalgebra := by
        refine Semigroup.mem_center_iff.2 fun b => Subtype.ext (θ.injective ?_)
        have h := congrArg Subtype.val (Semigroup.mem_center_iff.1 hz
          ⟨θ (b : M), StarSubalgebra.mem_map.2 ⟨b, b.2, rfl⟩⟩)
        have hza' : θ a = z.1 := hza
        show θ ((b : M) * a) = θ (a * (b : M))
        rw [map_mul, map_mul, hza']
        exact h
      rw [N.center_eq'] at hc
      obtain ⟨c, hc⟩ := hc
      refine ⟨c, Subtype.ext ?_⟩
      rw [← hza, ← show (algebraMap ℂ M c) = a from congrArg Subtype.val hc]
      exact (AlgHomClass.commutes θ c).symm
    · rintro _ ⟨c, rfl⟩
      exact Semigroup.mem_center_iff.2 fun b => (Algebra.commutes c b).symm
  not_finiteDimensional' := fun h => N.not_finiteDimensional' (FiniteDimensional.of_injective
    (V₂ := N.toStarSubalgebra.map θ.toStarAlgHom)
    ({ toFun := fun a => ⟨θ (a : M), StarSubalgebra.mem_map.2 ⟨a, a.2, rfl⟩⟩
       map_add' := fun a b => Subtype.ext (map_add θ (a : M) b)
       map_smul' := fun c a => Subtype.ext (map_smul θ c (a : M)) } :
      N.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra.map θ.toStarAlgHom)
    fun a b hab => Subtype.ext (θ.injective (congrArg Subtype.val hab)))

variable (N : Subfactor M) (θ : M ≃⋆ₐ[ℂ] Q) (hθ : ∀ x, tr (θ x) = tr x)

/-- The isomorphism of a subfactor with its image. -/
def mapEquiv : N ≃⋆ₐ[ℂ] N.map θ hθ :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun a => ⟨θ (a : M), StarSubalgebra.mem_map.2 ⟨a, a.2, rfl⟩⟩
       map_one' := Subtype.ext (map_one θ)
       map_mul' := fun a b => Subtype.ext (map_mul θ (a : M) b)
       map_zero' := Subtype.ext (map_zero θ)
       map_add' := fun a b => Subtype.ext (map_add θ (a : M) b)
       commutes' := fun c => Subtype.ext (AlgHomClass.commutes θ c)
       map_star' := fun a => Subtype.ext (map_star θ (a : M)) } : N →⋆ₐ[ℂ] N.map θ hθ)
    ⟨fun a b h => Subtype.ext (θ.injective (congrArg Subtype.val h)), fun ⟨x, hx⟩ => by
      obtain ⟨a, ha, hax⟩ := StarSubalgebra.mem_map.1 hx
      exact ⟨⟨a, ha⟩, Subtype.ext hax⟩⟩

/-- The isomorphism with the image is the given one. -/
theorem coe_mapEquiv (a : N) : (N.mapEquiv θ hθ a : Q) = θ (a : M) := rfl

/-- The index does not change under isomorphisms. -/
theorem index_map : (N.map θ hθ).index = N.index := by
  obtain ⟨W, hW⟩ := exists_l2_linearIsometryEquiv θ hθ
  refine moduleDim_eq_of_equiv (N.mapEquiv θ hθ) (fun a => hθ (a : M)) W fun a => ?_
  exact congrFun (denseRange_toL2.equalizer
    (((N.map θ hθ).leftAction (N.mapEquiv θ hθ a)).continuous.comp W.continuous)
    (W.continuous.comp (N.leftAction a).continuous) (funext fun x => by
      show leftMul (θ (a : M)) (W (toL2 x)) = W (leftMul (a : M) (toL2 x))
      simp [hW]))

variable {N}

/-- Basic constructions of subfactors that correspond under an isomorphism are isomorphic,
compatibly with the embeddings, the Jones projections and the traces. -/
theorem IsBasicConstruction.exists_equiv_of_equiv {N' : Subfactor Q}
    (θ : M ≃⋆ₐ[ℂ] Q) (hθ : ∀ x, tr (θ x) = tr x) (hN : ∀ x, θ x ∈ N' ↔ x ∈ N)
    {P : Type u} [CStarAlgebra P] [FiniteVonNeumannAlgebra P] [IIOneFactor P]
    {P' : Type v} [CStarAlgebra P'] [FiniteVonNeumannAlgebra P']
    {ι : M →⋆ₐ[ℂ] P} {e : P} (hP : N.IsBasicConstruction ι e)
    {κ : Q →⋆ₐ[ℂ] P'} {f : P'} (hP' : N'.IsBasicConstruction κ f) :
    ∃ Φ : P ≃⋆ₐ[ℂ] P', (∀ x, Φ (ι x) = κ (θ x)) ∧ Φ e = f ∧ ∀ w, tr (Φ w) = tr w := by
  obtain ⟨W, hW⟩ := exists_l2_linearIsometryEquiv θ hθ
  obtain ⟨φ, hφ, hφr, hφι, hφe⟩ := hP
  obtain ⟨ψ, hψ, hψr, hψκ, hψf⟩ := hP'
  let C := W.conjStarAlgEquiv
  have hL : ∀ x, C (leftMul x) = leftMul (θ x) := fun x =>
    ContinuousLinearMap.ext fun ξ => congrFun (denseRange_toL2.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun y => by
        obtain ⟨y, rfl⟩ := EquivLike.surjective θ y
        show W (leftMul x (W.symm (toL2 (θ y)))) = leftMul (θ x) (toL2 (θ y))
        rw [← hW, W.symm_apply_apply, leftMul_toL2, hW, hW, leftMul_toL2, map_mul])) ξ
  have hR : ∀ x, C (rightMul x) = rightMul (θ x) := fun x =>
    ContinuousLinearMap.ext fun ξ => congrFun (denseRange_toL2.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun y => by
        obtain ⟨y, rfl⟩ := EquivLike.surjective θ y
        show W (rightMul x (W.symm (toL2 (θ y)))) = rightMul (θ x) (toL2 (θ y))
        rw [← hW, W.symm_apply_apply, rightMul_toL2, hW, hW, rightMul_toL2, map_mul])) ξ
  have hmem : ∀ T, C T ∈ N'.basicConstruction ↔ T ∈ N.basicConstruction := fun T => by
    rw [mem_basicConstruction_iff_commute_rightMul, mem_basicConstruction_iff_commute_rightMul]
    constructor
    · intro h n
      apply EquivLike.injective C
      rw [map_mul, map_mul, hR]
      exact h ⟨_, (hN n.1).2 n.2⟩
    · intro h n
      obtain ⟨m, hm⟩ := EquivLike.surjective θ (n : Q)
      rw [← hm, ← hR, ← map_mul, ← map_mul, h ⟨m, (hN m).1 (hm ▸ n.2)⟩]
  have himg : ∀ z ∈ N.l2Subspace, W z ∈ N'.l2Subspace := fun z hz => by
    rw [← SetLike.mem_coe, l2Subspace_eq_closure] at hz ⊢
    refine map_mem_closure W.continuous hz ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨_, (hN a.1).2 a.2⟩, (hW a.1).symm⟩
  have himg' : ∀ z ∈ N'.l2Subspace, W.symm z ∈ N.l2Subspace := fun z hz => by
    rw [← SetLike.mem_coe, l2Subspace_eq_closure] at hz ⊢
    refine map_mem_closure W.symm.continuous hz ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨m, hm⟩ := EquivLike.surjective θ (a : Q)
    refine ⟨⟨m, (hN m).1 (hm ▸ a.2)⟩, W.injective ?_⟩
    rw [W.apply_symm_apply]
    exact (hW m).trans (congrArg toL2 hm)
  have hE : C N.jonesProjection = N'.jonesProjection := ContinuousLinearMap.ext fun ξ => by
    show W (N.l2Subspace.starProjection (W.symm ξ)) = N'.l2Subspace.starProjection ξ
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (himg _ (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_).symm
    rw [← W.apply_symm_apply ξ, W.symm_apply_apply, ← map_sub, ← W.apply_symm_apply w,
      W.inner_map_map]
    exact N.l2Subspace.starProjection_inner_eq_zero _ _ (himg' w hw)
  have hex : ∀ w, ∃ z, ψ z = C (φ w) := fun w => by
    have hw : φ w ∈ Set.range φ := ⟨w, rfl⟩
    rw [hφr] at hw
    have h : C (φ w) ∈ Set.range ψ := hψr ▸ (hmem _).2 hw
    exact h
  choose g hg using hex
  have hsurj : Function.Surjective g := fun z => by
    obtain ⟨T, hT⟩ := EquivLike.surjective C (ψ z)
    have h : C T ∈ N'.basicConstruction := by
      have hz : ψ z ∈ Set.range ψ := ⟨z, rfl⟩
      rw [hψr, ← hT] at hz
      exact hz
    have hT' : T ∈ Set.range φ := hφr ▸ (hmem T).1 h
    obtain ⟨w, rfl⟩ := hT'
    exact ⟨w, hψ ((hg w).trans hT)⟩
  let G : P →⋆ₐ[ℂ] P' :=
    { toFun := g
      map_one' := hψ (by rw [hg, map_one, map_one, map_one])
      map_mul' := fun a b => hψ (by rw [hg, map_mul, map_mul, map_mul, hg, hg])
      map_zero' := hψ (by rw [hg, map_zero, map_zero, map_zero])
      map_add' := fun a b => hψ (by rw [hg, map_add, map_add, map_add, hg, hg])
      commutes' := fun c => hψ (by
        rw [hg]
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one])
      map_star' := fun a => hψ (by rw [hg, map_star, map_star, map_star, hg]) }
  have hG : Function.Bijective G :=
    ⟨fun a b hab => hφ (EquivLike.injective C (by rw [← hg, ← hg]; exact congrArg ψ hab)), hsurj⟩
  have hφtr := eq_tr_of_tracial ((tr (M := P')).comp G.toAlgHom.toLinearMap)
    (fun a => by
      show 0 ≤ tr (G (star a * a))
      rw [map_mul, map_star]
      exact tr_star_mul_self_nonneg _)
    (by simp [tr_one]) (fun a b => by
      show tr (G (a * b)) = tr (G (b * a))
      rw [map_mul G, map_mul G, tr_mul_comm])
  exact ⟨StarAlgEquiv.ofBijective G hG, fun x => hψ ((hg _).trans (by rw [hφι, hL, hψκ])),
    hψ ((hg _).trans (by rw [hφe, hE, hψf])), fun w => LinearMap.congr_fun hφtr w⟩

/-- Towers of subfactors that correspond under an isomorphism are isomorphic level by level. -/
theorem JonesTower.exists_compatibleEquiv_map (T : N.JonesTower)
    (T' : (N.map θ hθ).JonesTower) :
    ∃ Φ : ∀ n, T.obj n ≃⋆ₐ[ℂ] T'.obj n,
      (∀ n x, Φ (n + 1) (T.incl n x) = T'.incl n (Φ n x)) ∧
        (∀ n x, tr (Φ n x) = tr x) ∧ ∀ n, Φ (n + 2) (T.proj n) = T'.proj n := by
  let P : ℕ → Type (max u v) := fun n =>
    { Φ : (T.obj n ≃⋆ₐ[ℂ] T'.obj n) × (T.obj (n + 1) ≃⋆ₐ[ℂ] T'.obj (n + 1)) //
      (∀ x, Φ.2 (T.incl n x) = T'.incl n (Φ.1 x)) ∧ ∀ x, tr (Φ.2 x) = tr x }
  have base : P 0 := ⟨((T.iso₀.symm.trans (N.mapEquiv θ hθ)).trans T'.iso₀,
      (T.iso₁.symm.trans θ).trans T'.iso₁), fun x => by
      obtain ⟨a, rfl⟩ := EquivLike.surjective T.iso₀ x
      simp [T.incl_iso₀, T'.incl_iso₀, coe_mapEquiv], fun x => by
      obtain ⟨y, rfl⟩ := EquivLike.surjective T.iso₁ x
      simp [T.tr_iso₁, T'.tr_iso₁, hθ]⟩
  have next_spec : ∀ n (p : P n), ∃ Φ₂ : T.obj (n + 2) ≃⋆ₐ[ℂ] T'.obj (n + 2),
      (∀ x, Φ₂ (T.incl (n + 1) x) = T'.incl (n + 1) (p.1.2 x)) ∧ (∀ w, tr (Φ₂ w) = tr w) ∧
        Φ₂ (T.proj n) = T'.proj n := fun n p => by
    obtain ⟨Φ₂, h1, h2, h3⟩ := (T.isBasicConstruction n).exists_equiv_of_equiv p.1.2 p.2.2
      (fun x => by
        rw [← SetLike.mem_coe, ← SetLike.mem_coe, T.coe_sub, T'.coe_sub]
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨y, rfl⟩ := EquivLike.surjective p.1.1 y
          rw [← p.2.1] at hy
          exact ⟨y, EquivLike.injective p.1.2 hy⟩
        · rintro ⟨y, rfl⟩
          exact ⟨p.1.1 y, (p.2.1 y).symm⟩)
      (T'.isBasicConstruction n)
    exact ⟨Φ₂, h1, h3, h2⟩
  let step : ∀ n, P n → P (n + 1) := fun n p =>
    ⟨(p.1.2, (next_spec n p).choose), (next_spec n p).choose_spec.1,
      (next_spec n p).choose_spec.2.1⟩
  let p : ∀ n, P n := fun n => Nat.rec base step n
  refine ⟨fun n => (p n).1.1, fun n => (p n).2.1, fun n x => ?_,
    fun n => (next_spec n (p n)).choose_spec.2.2⟩
  rw [← T'.tr_incl n ((p n).1.1 x), ← (p n).2.1, (p n).2.2, T.tr_incl]

/-- An isomorphism of towers restricts to the relative commutants. -/
theorem JonesTower.exists_commutantEquiv_of_compatible {T : N.JonesTower} {R : Subfactor Q}
    {T' : R.JonesTower} {Φ : ∀ n, T.obj n ≃⋆ₐ[ℂ] T'.obj n}
    (hΦ : ∀ n x, Φ (n + 1) (T.incl n x) = T'.incl n (Φ n x)) {m n : ℕ} (h : m ≤ n) :
    ∃ η : T.higherRelativeCommutant h ≃⋆ₐ[ℂ] T'.higherRelativeCommutant h,
      ∀ x, (η x : T'.obj n) = Φ n x := by
  have hincl : ∀ {k} (h' : m ≤ k) (x : T.obj m), Φ k (T.inclLE h' x) = T'.inclLE h' (Φ m x) :=
    fun {k} h' x => by
    induction h' with
    | refl => simp
    | step h' ih =>
      rw [T.inclLE_succ h', T'.inclLE_succ h', StarAlgHom.comp_apply, StarAlgHom.comp_apply, hΦ, ih]
  have hmem : ∀ x, Φ n x ∈ T'.higherRelativeCommutant h ↔ x ∈ T.higherRelativeCommutant h :=
    fun x => by
    simp only [mem_higherRelativeCommutant_iff]
    constructor <;> intro hx a
    · refine EquivLike.injective (Φ n) ?_
      rw [map_mul, map_mul, hincl h]
      exact hx _
    · obtain ⟨a, rfl⟩ := EquivLike.surjective (Φ m) a
      rw [← hincl h, ← map_mul, ← map_mul, hx]
  exact ⟨StarAlgEquiv.ofBijective
    ((((Φ n : T.obj n →⋆ₐ[ℂ] T'.obj n).comp (T.higherRelativeCommutant h).subtype).codRestrict
      _ fun x => (hmem x.1).2 x.2))
    ⟨fun x y hxy => Subtype.ext (EquivLike.injective (Φ n) (congrArg Subtype.val hxy)), fun y =>
      ⟨⟨(Φ n).symm y, (hmem _).1 (by rw [(Φ n).apply_symm_apply]; exact y.2)⟩,
        Subtype.ext ((Φ n).apply_symm_apply _)⟩⟩, fun _ => rfl⟩

/-- The principal graphs of the image of a subfactor are those of the subfactor. -/
theorem JonesTower.principalGraphs_map (T : N.JonesTower) (T' : (N.map θ hθ).JonesTower) :
    T.principalGraph.IsIsomorphic T'.principalGraph ∧
      T.dualPrincipalGraph.IsIsomorphic T'.dualPrincipalGraph := by
  obtain ⟨Φ, hΦ, -, he⟩ := exists_compatibleEquiv_map θ hθ T T'
  choose η hη using fun k : ℕ => exists_commutantEquiv_of_compatible hΦ (Nat.zero_le k)
  choose η' hη' using fun k : ℕ => exists_commutantEquiv_of_compatible hΦ (Nat.le_add_left 1 k)
  exact ⟨principalGraph_isIsomorphic_of_equiv η
      (fun k x => Subtype.ext ((hη _ _).trans ((hΦ k _).trans (congrArg _ (hη k x).symm))))
      (fun k => Subtype.ext ((hη _ _).trans (he k)))
      (T.isMinimalProjection_one 0) (T'.isMinimalProjection_one 0),
    principalGraph_isIsomorphic_of_equiv η'
      (fun k x => Subtype.ext ((hη' _ _).trans ((hΦ (k + 1) _).trans (congrArg _ (hη' k x).symm))))
      (fun k => Subtype.ext ((hη' _ _).trans (he (k + 1))))
      (T.isMinimalProjection_one 1) (T'.isMinimalProjection_one 1)⟩

/-- A finite index subfactor of a hyperfinite II₁ factor has a copy in every hyperfinite II₁
factor, with the same index and the same principal graphs. -/
theorem exists_transport_of_isHyperfinite (hM : IsHyperfinite M) (hQ : IsHyperfinite Q)
    (hN : N.HasFiniteIndex) (T : N.JonesTower) :
    ∃ R : Subfactor Q, R.index = N.index ∧ ∃ T' : R.JonesTower,
      T.principalGraph.IsIsomorphic T'.principalGraph ∧
        T.dualPrincipalGraph.IsIsomorphic T'.dualPrincipalGraph := by
  obtain ⟨θ, hθ⟩ := exists_starAlgEquiv_of_isHyperfinite hM hQ
  have hfin : (N.map θ hθ).HasFiniteIndex := by rwa [HasFiniteIndex, index_map]
  obtain ⟨T'⟩ := nonempty_jonesTower (N.map θ hθ) hfin
  exact ⟨N.map θ hθ, index_map N θ hθ, T', JonesTower.principalGraphs_map θ hθ T T'⟩

end Subfactor

end Canon
