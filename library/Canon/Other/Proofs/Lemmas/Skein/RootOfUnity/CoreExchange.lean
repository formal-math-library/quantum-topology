import Canon.Other.Proofs.Lemmas.Skein.MeridianAction.CoreOperator
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.AbelianSupport
import Canon.Other.Proofs.Lemmas.Skein.Torus.LinearAutomorphism
import Canon.Other.Proofs.Lemmas.Skein.Torus.Threaded

/-!
# The skeins next to a core across a surgery

A positive diffeomorphism between the complements of the cores of two solid tori that exchanges
the circle factors of the punctured tori carries the action of a skein of the torus next to one
core to that of its image under the quarter turn next to the other. So a functional that satisfies
the relations of a filling at a core in space gives, beyond a surgery, one that satisfies the
relations at the exchanged slopes.

## Main results

* `Canon.SolidTorus.map_coreUnion_exchange`
* `Canon.Skein.SurgeryCores.relations_transfer`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace Skein.Torus

/-- The quarter turn `(a, b) ↦ (b, a⁻¹)` of the torus moves the threaded curves accordingly. -/
lemma skeinLinearMap_quarterTurn_threaded {R : Type*} [CommRing R] (A : Rˣ) {p q : ℤ}
    (hpq : IsCoprime p q) :
    skeinLinearMap A (a := 0) (b := 1) (c := -1) (d := 0) (by norm_num) (threaded A p q) =
      threaded A (-q) p := by
  rw [threaded_of_isCoprime A p q hpq,
    skeinLinearMap_curve A _ hpq hpq.symm.neg_right (by ring) (by ring),
    ← threaded_of_isCoprime A q (-p), ← threaded_neg A q (-p), neg_neg]

end Skein.Torus

namespace SolidTorus

open Skein (thickeningOrientation)

/-- A radial shift of a point at a positive distance in a given direction. -/
lemma radialShift_mul_circle (ρ : ℝ → ℝ) (z w : Circle) {r : ℝ} (hr : 0 < r) :
    radialShift ρ (z, (r : ℂ) * w) = (z, (ρ r : ℂ) * w) := by
  have hn : ‖(r : ℂ) * w‖ = r := by simp [abs_of_pos hr, Circle.norm_coe]
  simp only [radialShift, hn, Prod.mk.injEq, true_and]
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne']

/-- A point off the core is at a positive distance in some direction. -/
lemma exists_eq_mul_circle {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : Circle, p = (p.1, (r : ℂ) * w) :=
  ⟨‖p.2‖, norm_pos_iff.2 hp, LensGluing.phase p.2,
    Prod.ext rfl ((mul_comm _ _).trans (LensGluing.phase_mul_norm p.2)).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H' M'] [IsManifold J ∞ M']
  {o' : ManifoldOrientation J M'} {τ' : Circle × ℂ → M'}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ)
  (hτ' : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ τ') (hi' : Injective τ')
  (ho' : IsOrientationPreserving orientation o' τ')
  {Φ : coreComplement τ → coreComplement τ'}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E']
  [J.Boundaryless] [IsManifold J ∞ M'] in
/-- The exchange carries a shifted shell to the shifted shell after the quarter turn. -/
lemma exchange_coreShift
    (hex : ∀ (x : coreComplement τ) (z w : Circle) (r : ℝ), 0 < r →
      (x : M) = τ (z, r * (w : ℂ)) → (Φ x : M') = τ' (w, r * starRingEnd ℂ (z : ℂ)))
    {b : ℝ} {ρ : ℝ → ℝ} (h : IsRadialProfile b ρ) :
    Φ ∘ coreShift hτ hi h =
      coreShift hτ' hi' h ∘ Prod.map (Skein.Torus.linearMap 0 1 (-1) 0) id := by
  refine funext fun ⟨⟨a, v⟩, t⟩ => Subtype.ext ?_
  have hR := shellRadius_pos t.2
  have e : (coreShift hτ hi h ((a, v), t) : M) = τ (a, (ρ (shellRadius t) : ℂ) * v) := by
    show τ (radialShift ρ (shell ((a, v), t))) = _
    rw [shell, Complex.real_smul, radialShift_mul_circle ρ a v hR]
  refine (hex _ a v _ (h.pos hR) e).trans ?_
  show _ = τ' (radialShift ρ (shell (Skein.Torus.linearMap 0 1 (-1) 0 (a, v), t)))
  rw [shell, Complex.real_smul, radialShift_mul_circle ρ _ _ hR]
  rw [← Circle.coe_inv_eq_conj]
  simp [Skein.Torus.linearMap]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E']
  [J.Boundaryless] [IsManifold J ∞ M'] in
/-- The exchange commutes with the radial moves. -/
lemma exchange_coreMove (hΦi : Injective Φ)
    (hex : ∀ (x : coreComplement τ) (z w : Circle) (r : ℝ), 0 < r →
      (x : M) = τ (z, r * (w : ℂ)) → (Φ x : M') = τ' (w, r * starRingEnd ℂ (z : ℂ)))
    (s : ℝ) : Φ ∘ coreMove hτ hi s = coreMove hτ' hi' s ∘ Φ := by
  refine funext fun x => Subtype.ext ?_
  by_cases hx : (x : M) ∈ range τ
  · obtain ⟨p, hp⟩ := hx
    have hp0 : p.2 ≠ 0 := fun h0 =>
      (mem_coreComplement hτ.continuous).1 x.2 ⟨p.1, by rw [← hp, ← h0]⟩
    obtain ⟨r, hr, w, ep⟩ := exists_eq_mul_circle hp0
    have hm := (isRadialProfile_moveProfile s).pos hr
    have e : (coreMove hτ hi s x : M) = τ (p.1, (moveProfile s r : ℂ) * w) := by
      show radialMove τ s x = _
      rw [← hp, radialMove_apply hi]
      conv_lhs => rw [ep]
      rw [radialShift_mul_circle _ _ _ hr]
    refine (hex _ _ _ _ hm e).trans ?_
    show _ = radialMove τ' s (Φ x)
    rw [hex x p.1 w r hr (hp.symm.trans (congrArg τ ep)), radialMove_apply hi',
      ← Circle.coe_inv_eq_conj, radialShift_mul_circle _ _ _ hr]
  · have hx' : (Φ x : M') ∉ range τ' := by
      rintro ⟨q, hq⟩
      have hq0 : q.2 ≠ 0 := fun h0 =>
        (mem_coreComplement hτ'.continuous).1 (Φ x).2 ⟨q.1, by rw [← hq, ← h0]⟩
      obtain ⟨r, hr, w, eq⟩ := exists_eq_mul_circle hq0
      have hy : τ (w⁻¹, (r : ℂ) * q.1) ∈ coreComplement τ :=
        apply_mem_coreComplement hτ.continuous hi
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') q.1.coe_ne_zero)
      have he : Φ ⟨_, hy⟩ = Φ x := Subtype.ext <| by
        rw [hex _ w⁻¹ q.1 r hr rfl, ← hq]
        refine congrArg τ' (Eq.trans ?_ eq.symm)
        rw [← Circle.coe_inv_eq_conj, inv_inv]
      exact hx ⟨_, congrArg Subtype.val (hΦi he)⟩
    have e : coreMove hτ hi s x = x := Subtype.ext (if_neg hx)
    show (Φ (coreMove hτ hi s x) : M') = radialMove τ' s (Φ x)
    rw [e, radialMove, if_neg hx']

/-- An exchange of the circle factors carries the action of a skein of the torus next to the core
to the action of its image under the quarter turn. -/
theorem map_coreUnion_exchange (R : Type*) [CommRing R] (A : Rˣ)
    (hΦ : ContMDiff I J ∞ Φ) (hΦi : Injective Φ)
    (hΦo : IsOrientationPreserving (o.restrict (coreComplement τ))
      (o'.restrict (coreComplement τ')) Φ)
    (hex : ∀ (x : coreComplement τ) (z w : Circle) (r : ℝ), 0 < r →
      (x : M) = τ (z, r * (w : ℂ)) → (Φ x : M') = τ' (w, r * starRingEnd ℂ (z : ℂ)))
    (y : SkeinAlgebra Skein.Torus.orientation R A)
    (x : SkeinModule (o.restrict (coreComplement τ)) R A) :
    SkeinModule.map R A hΦ hΦi hΦo (coreUnion hτ hi ho R A y x) =
      coreUnion hτ' hi' ho' R A
        (Skein.Torus.skeinLinearMap A (a := 0) (b := 1) (c := -1) (d := 0) (by norm_num) y)
        (SkeinModule.map R A hΦ hΦi hΦo x) := by
  have h0 : (0 : ℤ) * 0 - 1 * -1 = 1 := by norm_num
  suffices h : (coreUnion hτ hi ho R A).compr₂ (SkeinModule.map R A hΦ hΦi hΦo) =
      ((coreUnion hτ' hi' ho' R A).comp
        (Skein.Torus.skeinLinearMap A h0).toLinearMap).compl₂
          (SkeinModule.map R A hΦ hΦi hΦo) from
    LinearMap.congr_fun (LinearMap.congr_fun h y) x
  refine SkeinModule.hom_ext (o := thickeningOrientation Skein.Torus.orientation) fun L =>
    SkeinModule.hom_ext fun K => ?_
  show SkeinModule.map R A hΦ hΦi hΦo (coreUnion hτ hi ho R A
      (SkeinAlgebra.mk Skein.Torus.orientation R A L) (SkeinModule.mk _ R A K)) =
    coreUnion hτ' hi' ho' R A
      (Skein.Torus.skeinLinearMap A h0 (SkeinAlgebra.mk Skein.Torus.orientation R A L))
      (SkeinModule.map R A hΦ hΦi hΦo (SkeinModule.mk _ R A K))
  rw [Skein.Torus.skeinLinearMap, SkeinAlgebra.inducedMap_mk]
  refine ((congrArg (SkeinModule.map R A hΦ hΦi hΦo)
    (SkeinModule.union₂_mk _ _ _ _ _ _ (disjoint_range_coreShift_coreMove hτ hi) L K)).trans
      (SkeinModule.map_mk hΦ hΦi hΦo _)).trans (Eq.symm ?_)
  refine ((congrArg (coreUnion hτ' hi' ho' R A _) (SkeinModule.map_mk hΦ hΦi hΦo K)).trans
    (SkeinModule.union₂_mk _ _ _ _ _ _ (disjoint_range_coreShift_coreMove hτ' hi') _ _)).trans ?_
  symm
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  simp only [FramedLink.support_map, FramedLink.support_union, image_union, image_image]
  have hsh := exchange_coreShift hτ hi hτ' hi' hex isRadialProfile_tubeProfile
  have hmv := exchange_coreMove hτ hi hτ' hi' hΦi hex 1
  congr 1 <;> refine image_congr fun v _ => ?_
  · rw [← tangentMap_comp_at v (hΦ.mdifferentiableAt (by simp))
      ((contMDiff_coreShift hτ hi _).mdifferentiableAt (by simp)), hsh]
    exact tangentMap_comp_at v ((contMDiff_coreShift hτ' hi' _).mdifferentiableAt (by simp))
      ((Skein.contMDiff_thicken Skein.Torus.contMDiff_linearMap).mdifferentiableAt (by simp))
  · rw [← tangentMap_comp_at v (hΦ.mdifferentiableAt (by simp))
      ((contMDiff_coreMove_member hτ hi ho 1).mdifferentiableAt (by simp)), hmv]
    exact tangentMap_comp_at v ((contMDiff_coreMove_member hτ' hi' ho' 1).mdifferentiableAt
      (by simp)) (hΦ.mdifferentiableAt (by simp))

end SolidTorus

namespace Skein.SurgeryCores

open SolidTorus (coreComplement coreUnion)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} (S : SurgeryCores o) (i : Fin S.n)

/-- Space without the cores and the excepted points, together with the solid torus of a core. -/
def spaceTubeOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  S.spaceOpens ⊔ ⟨range (S.T i), (S.isLocalDiffeomorph_T i).isOpen_range⟩

/-- The manifold without the cores and the excepted points, together with the solid torus of a
core. -/
def manifoldTubeOpens : TopologicalSpace.Opens M :=
  S.manifoldOpens ⊔ ⟨range (S.τ i), (S.isLocalDiffeomorph_τ i).isOpen_range⟩

/-- The solid torus of a core in space, into the open piece around it. -/
def spaceTube (p : Circle × ℂ) : S.spaceTubeOpens i :=
  ⟨S.T i p, .inr (mem_range_self p)⟩

/-- The solid torus of a core in the manifold, into the open piece around it. -/
def manifoldTube (p : Circle × ℂ) : S.manifoldTubeOpens i :=
  ⟨S.τ i p, .inr (mem_range_self p)⟩

omit [T2Space M] in
lemma contMDiff_spaceTube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (S.spaceTube i) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 (S.isLocalDiffeomorph_T i).contMDiff

lemma contMDiff_manifoldTube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (S.manifoldTube i) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 (S.isLocalDiffeomorph_τ i).contMDiff

omit [T2Space M] in
lemma injective_spaceTube : Injective (S.spaceTube i) := fun _ _ e =>
  S.injective_T i (congrArg Subtype.val e)

lemma injective_manifoldTube : Injective (S.manifoldTube i) := fun _ _ e =>
  S.injective_τ i (congrArg Subtype.val e)

omit [T2Space M] in
lemma isOrientationPreserving_spaceTube : IsOrientationPreserving SolidTorus.orientation
    ((standardOrientation 3).restrict (S.spaceTubeOpens i)) (S.spaceTube i) :=
  IsOrientationPreserving.codRestrict (S.isLocalDiffeomorph_T i).contMDiff
    (S.isOrientationPreserving_T i) _ _

lemma isOrientationPreserving_manifoldTube : IsOrientationPreserving SolidTorus.orientation
    (o.restrict (S.manifoldTubeOpens i)) (S.manifoldTube i) :=
  IsOrientationPreserving.codRestrict (S.isLocalDiffeomorph_τ i).contMDiff
    (S.isOrientationPreserving_τ i) _ _

omit [T2Space M] in
/-- Off the core of the solid torus the piece around it is space without the cores. -/
lemma val_mem_spaceOpens (x : coreComplement (S.spaceTube i)) :
    (x.1 : EuclideanSpace ℝ (Fin 3)) ∈ S.spaceOpens := by
  rcases x.1.2 with h | ⟨p, hp⟩
  · exact h
  · rw [← SetLike.mem_coe, S.coe_spaceOpens]
    rintro (h | h)
    · obtain ⟨j, z, hz⟩ := mem_iUnion.1 h
      obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (S.disjoint_T hne) ⟨p, hp⟩ ⟨(z, 0), hz⟩
      exact (SolidTorus.mem_coreComplement (S.contMDiff_spaceTube i).continuous).1 x.2
        ⟨z, Subtype.ext hz⟩
    · exact S.notMem_Q i p (hp.symm ▸ h)

/-- Off the core of the solid torus the piece around it is the manifold without the cores. -/
lemma val_mem_manifoldOpens (x : coreComplement (S.manifoldTube i)) :
    (x.1 : M) ∈ S.manifoldOpens := by
  rcases x.1.2 with h | ⟨p, hp⟩
  · exact h
  · rintro (h | h)
    · obtain ⟨j, z, hz⟩ := mem_iUnion.1 h
      obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (S.disjoint_τ hne) ⟨p, hp⟩ ⟨(z, 0), hz⟩
      exact (SolidTorus.mem_coreComplement (S.contMDiff_manifoldTube i).continuous).1 x.2
        ⟨z, Subtype.ext hz⟩
    · exact S.notMem_P i p (hp.symm ▸ h)

/-- The complement of the core in the piece around it, as space without the cores. -/
def spaceIncl (x : coreComplement (S.spaceTube i)) : S.spaceOpens :=
  ⟨x.1, S.val_mem_spaceOpens i x⟩

/-- The complement of the core in the piece around it, as the manifold without the cores. -/
def manifoldIncl (x : coreComplement (S.manifoldTube i)) : S.manifoldOpens :=
  ⟨x.1, S.val_mem_manifoldOpens i x⟩

omit [T2Space M] in
lemma contMDiff_spaceIncl : ContMDiff (𝓡 3) (𝓡 3) ∞ (S.spaceIncl i) :=
  contMDiff_codRestrictOpens (contMDiff_subtype_val.comp contMDiff_subtype_val) _ _

lemma contMDiff_manifoldIncl : ContMDiff (𝓡 3) (𝓡 3) ∞ (S.manifoldIncl i) :=
  contMDiff_codRestrictOpens (contMDiff_subtype_val.comp contMDiff_subtype_val) _ _

omit [T2Space M] in
lemma injective_spaceIncl : Injective (S.spaceIncl i) := fun _ _ e =>
  Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

lemma injective_manifoldIncl : Injective (S.manifoldIncl i) := fun _ _ e =>
  Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

omit [T2Space M] in
lemma isOrientationPreserving_spaceIncl : IsOrientationPreserving
    (((standardOrientation 3).restrict (S.spaceTubeOpens i)).restrict
      (coreComplement (S.spaceTube i)))
    ((standardOrientation 3).restrict S.spaceOpens) (S.spaceIncl i) :=
  IsOrientationPreserving.codRestrict (contMDiff_subtype_val.comp contMDiff_subtype_val)
    (((standardOrientation 3).isOrientationPreserving_restrict _).comp
      (((standardOrientation 3).restrict _).isOrientationPreserving_restrict _)
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))) _ _

lemma isOrientationPreserving_manifoldIncl : IsOrientationPreserving
    ((o.restrict (S.manifoldTubeOpens i)).restrict (coreComplement (S.manifoldTube i)))
    (o.restrict S.manifoldOpens) (S.manifoldIncl i) :=
  IsOrientationPreserving.codRestrict (contMDiff_subtype_val.comp contMDiff_subtype_val)
    ((o.isOrientationPreserving_restrict _).comp
      ((o.restrict _).isOrientationPreserving_restrict _)
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))) _ _

omit [T2Space M] in
lemma surjective_spaceIncl : Surjective (S.spaceIncl i) := fun y => by
  have hy : (y : EuclideanSpace ℝ (Fin 3)) ∉ S.spaceExcluded := by
    have := y.2
    rwa [← SetLike.mem_coe, S.coe_spaceOpens] at this
  refine ⟨⟨⟨y, .inl y.2⟩, (SolidTorus.mem_coreComplement
    (S.contMDiff_spaceTube i).continuous).2 ?_⟩, rfl⟩
  rintro ⟨z, hz⟩
  exact hy (.inl (mem_iUnion.2 ⟨i, z, congrArg Subtype.val hz⟩))

lemma surjective_manifoldIncl : Surjective (S.manifoldIncl i) := fun y => by
  refine ⟨⟨⟨y, .inl y.2⟩, (SolidTorus.mem_coreComplement
    (S.contMDiff_manifoldTube i).continuous).2 ?_⟩, rfl⟩
  rintro ⟨z, hz⟩
  exact y.2 (.inl (mem_iUnion.2 ⟨i, z, congrArg Subtype.val hz⟩))

/-- The diffeomorphism of the surgery between the complements of a core in the two pieces
around it. -/
def exchangeMap (x : coreComplement (S.spaceTube i)) : coreComplement (S.manifoldTube i) :=
  surjInv (S.surjective_manifoldIncl i) (S.spaceDiffeo (S.spaceIncl i x))

lemma manifoldIncl_exchangeMap (x : coreComplement (S.spaceTube i)) :
    S.manifoldIncl i (S.exchangeMap i x) = S.spaceDiffeo (S.spaceIncl i x) :=
  surjInv_eq (S.surjective_manifoldIncl i) _

lemma val_exchangeMap (x : coreComplement (S.spaceTube i)) :
    ((S.exchangeMap i x).1 : M) = S.e x.1 :=
  congrArg Subtype.val (S.manifoldIncl_exchangeMap i x)

lemma contMDiff_exchangeMap : ContMDiff (𝓡 3) (𝓡 3) ∞ (S.exchangeMap i) := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).1 ((ContMDiff.subtypeVal_comp_iff _ _).1 ?_)
  convert (contMDiff_subtype_val.comp (S.contMDiff_spaceDiffeo.comp (S.contMDiff_spaceIncl i)))
    using 1
  exact funext fun x => congrArg Subtype.val (S.manifoldIncl_exchangeMap i x)

lemma injective_exchangeMap : Injective (S.exchangeMap i) := fun x y e =>
  S.injective_spaceIncl i (S.injective_spaceDiffeo (by
    rw [← S.manifoldIncl_exchangeMap, ← S.manifoldIncl_exchangeMap, e]))

lemma surjective_exchangeMap : Surjective (S.exchangeMap i) := fun y => by
  obtain ⟨u, hu⟩ := S.surjective_spaceDiffeo (S.manifoldIncl i y)
  obtain ⟨x, rfl⟩ := S.surjective_spaceIncl i u
  exact ⟨x, S.injective_manifoldIncl i ((S.manifoldIncl_exchangeMap i x).trans hu)⟩

lemma isOrientationPreserving_exchangeMap : IsOrientationPreserving
    (((standardOrientation 3).restrict (S.spaceTubeOpens i)).restrict
      (coreComplement (S.spaceTube i)))
    ((o.restrict (S.manifoldTubeOpens i)).restrict (coreComplement (S.manifoldTube i)))
    (S.exchangeMap i) := fun x => by
  refine PreservesOrientationAt.of_comp_left (g := S.manifoldIncl i)
    (S.isOrientationPreserving_manifoldIncl i _) ?_
    ((S.contMDiff_manifoldIncl i).mdifferentiableAt (by simp))
    ((S.contMDiff_exchangeMap i).mdifferentiableAt (by simp))
  rw [show S.manifoldIncl i ∘ S.exchangeMap i = S.spaceDiffeo ∘ S.spaceIncl i from
    funext (S.manifoldIncl_exchangeMap i)]
  exact PreservesOrientationAt.comp (S.isOrientationPreserving_spaceDiffeo _)
    (S.isOrientationPreserving_spaceIncl i x)
    (S.contMDiff_spaceDiffeo.mdifferentiableAt (by simp))
    ((S.contMDiff_spaceIncl i).mdifferentiableAt (by simp))

/-- A functional with the relations of a filling at a core in space gives beyond the surgery one
with the relations at the exchanged slopes. -/
theorem relations_transfer {A : ℂˣ} {d e : ℂ}
    (G : SkeinModule ((standardOrientation 3).restrict S.spaceOpens) ℂ A →ₗ[ℂ] ℂ)
    (G' : SkeinModule (o.restrict S.manifoldOpens) ℂ A →ₗ[ℂ] ℂ)
    (hG' : ∀ v, G' (SkeinModule.map ℂ A S.contMDiff_spaceDiffeo S.injective_spaceDiffeo
      S.isOrientationPreserving_spaceDiffeo v) = G v)
    (hG : ∀ x, G (SkeinModule.map ℂ A (S.contMDiff_spaceIncl i) (S.injective_spaceIncl i)
          (S.isOrientationPreserving_spaceIncl i)
          (coreUnion (S.contMDiff_spaceTube i) (S.injective_spaceTube i)
            (S.isOrientationPreserving_spaceTube i) ℂ A (Torus.threaded A 1 0) x)) =
        d * G (SkeinModule.map ℂ A (S.contMDiff_spaceIncl i) (S.injective_spaceIncl i)
          (S.isOrientationPreserving_spaceIncl i) x) ∧
      G (SkeinModule.map ℂ A (S.contMDiff_spaceIncl i) (S.injective_spaceIncl i)
          (S.isOrientationPreserving_spaceIncl i)
          (coreUnion (S.contMDiff_spaceTube i) (S.injective_spaceTube i)
            (S.isOrientationPreserving_spaceTube i) ℂ A (Torus.threaded A 1 (-1)) x)) =
        e * G (SkeinModule.map ℂ A (S.contMDiff_spaceIncl i) (S.injective_spaceIncl i)
          (S.isOrientationPreserving_spaceIncl i)
          (coreUnion (S.contMDiff_spaceTube i) (S.injective_spaceTube i)
            (S.isOrientationPreserving_spaceTube i) ℂ A (Torus.threaded A 0 1) x)))
    (x : SkeinModule ((o.restrict (S.manifoldTubeOpens i)).restrict
      (coreComplement (S.manifoldTube i))) ℂ A) :
    G' (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
        (S.isOrientationPreserving_manifoldIncl i)
        (coreUnion (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
          (S.isOrientationPreserving_manifoldTube i) ℂ A (Torus.threaded A 0 1) x)) =
      d * G' (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
        (S.isOrientationPreserving_manifoldIncl i) x) ∧
    G' (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
        (S.isOrientationPreserving_manifoldIncl i)
        (coreUnion (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
          (S.isOrientationPreserving_manifoldTube i) ℂ A (Torus.threaded A 1 1) x)) =
      e * G' (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
        (S.isOrientationPreserving_manifoldIncl i)
        (coreUnion (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
          (S.isOrientationPreserving_manifoldTube i) ℂ A (Torus.threaded A 1 0) x)) := by
  obtain ⟨u, rfl⟩ := (SkeinModule.bijective_map_of_surjective (R := ℂ) (A := A)
    (S.contMDiff_exchangeMap i) (S.injective_exchangeMap i)
    (S.isOrientationPreserving_exchangeMap i) (S.surjective_exchangeMap i)).2 x
  have hmap : ∀ v, G' (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i)
      (S.injective_manifoldIncl i) (S.isOrientationPreserving_manifoldIncl i)
      (SkeinModule.map ℂ A (S.contMDiff_exchangeMap i) (S.injective_exchangeMap i)
        (S.isOrientationPreserving_exchangeMap i) v)) =
      G (SkeinModule.map ℂ A (S.contMDiff_spaceIncl i) (S.injective_spaceIncl i)
        (S.isOrientationPreserving_spaceIncl i) v) := fun v => by
    have hsm := S.contMDiff_spaceDiffeo.comp (S.contMDiff_spaceIncl i)
    have hji := S.injective_spaceDiffeo.comp (S.injective_spaceIncl i)
    have hjo := S.isOrientationPreserving_spaceDiffeo.comp (S.isOrientationPreserving_spaceIncl i)
      (S.contMDiff_spaceDiffeo.mdifferentiable (by simp))
      ((S.contMDiff_spaceIncl i).mdifferentiable (by simp))
    rw [SkeinModule.map_map_apply (f := S.exchangeMap i) (g := S.manifoldIncl i)
        (k := S.spaceDiffeo ∘ S.spaceIncl i)
        (funext fun x => (S.manifoldIncl_exchangeMap i x).symm) _ _ _ _ _ _ hsm hji hjo,
      ← SkeinModule.map_map_apply rfl (S.contMDiff_spaceIncl i) (S.injective_spaceIncl i)
        (S.isOrientationPreserving_spaceIncl i) S.contMDiff_spaceDiffeo S.injective_spaceDiffeo
        S.isOrientationPreserving_spaceDiffeo hsm hji hjo, hG']
  have hval : ∀ (p q : ℤ), IsCoprime p q →
      G' (SkeinModule.map ℂ A (S.contMDiff_manifoldIncl i) (S.injective_manifoldIncl i)
        (S.isOrientationPreserving_manifoldIncl i)
        (coreUnion (S.contMDiff_manifoldTube i) (S.injective_manifoldTube i)
          (S.isOrientationPreserving_manifoldTube i) ℂ A (Torus.threaded A (-q) p)
          (SkeinModule.map ℂ A (S.contMDiff_exchangeMap i) (S.injective_exchangeMap i)
            (S.isOrientationPreserving_exchangeMap i) u))) =
      G (SkeinModule.map ℂ A (S.contMDiff_spaceIncl i) (S.injective_spaceIncl i)
        (S.isOrientationPreserving_spaceIncl i)
        (coreUnion (S.contMDiff_spaceTube i) (S.injective_spaceTube i)
          (S.isOrientationPreserving_spaceTube i) ℂ A (Torus.threaded A p q) u)) :=
    fun p q hpq => by
      rw [← Torus.skeinLinearMap_quarterTurn_threaded A hpq,
        ← SolidTorus.map_coreUnion_exchange _ _ _ _ _ _ ℂ A (S.contMDiff_exchangeMap i)
          (S.injective_exchangeMap i) (S.isOrientationPreserving_exchangeMap i) ?_, hmap]
      intro x z w r hr hx
      refine Subtype.ext ((S.val_exchangeMap i x).trans ?_)
      rw [show (x.1 : EuclideanSpace ℝ (Fin 3)) = S.T i (z, r * (w : ℂ)) from
        congrArg Subtype.val hx, S.exchange i z w r hr]
      rfl
  have h10 := hval 1 0 isCoprime_one_left
  have h11 := hval 1 (-1) isCoprime_one_left
  have h01 := hval 0 1 isCoprime_one_right
  rw [neg_zero] at h10
  rw [neg_neg] at h11
  rw [show Torus.threaded A (-1) 0 = Torus.threaded A 1 0 by
    simpa using Torus.threaded_neg A 1 0] at h01
  exact ⟨h10.trans ((hG u).1.trans (congrArg (d * ·) (hmap u).symm)),
    h11.trans ((hG u).2.trans (congrArg (e * ·) h01.symm))⟩

end Skein.SurgeryCores

end Canon

end
