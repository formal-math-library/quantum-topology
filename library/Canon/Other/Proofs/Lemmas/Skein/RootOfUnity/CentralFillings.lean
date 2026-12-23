import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreFilling
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Fillings

/-!
# Filling cores at which the relations of the solid torus hold

A functional on the skein module of the complement of the cores of finitely many tubes and of
finitely many points, which at each core satisfies the two relations of the solid torus, descends
to the manifold with its shadow. As the skeins of the complement of all the cores map onto those
of every larger piece, the relations at the other cores persist while one core is filled.

## Main results

* `Canon.SolidTorus.map_coreUnion`
* `Canon.Skein.exists_descent_of_fillings`
* `Canon.Skein.exists_filledFunctional`
* `Canon.Skein.mem_shadowSupport_of_filledFunctional`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H' M'] [IsManifold J ∞ M']

namespace SolidTorus

omit [TopologicalSpace M] [T2Space M] [TopologicalSpace M'] [T2Space M'] in
/-- The moves of a tube are carried to those of its image under an injective map. -/
lemma comp_radialMove {τ : Circle × ℂ → M} {σ : Circle × ℂ → M'} (hi : Injective τ)
    (hσi : Injective σ) {f : M → M'} (hf : Injective f) (hfv : ∀ p, f (τ p) = σ p) (s : ℝ) (x : M) :
    f (radialMove τ s x) = radialMove σ s (f x) := by
  by_cases hx : x ∈ range τ
  · obtain ⟨p, rfl⟩ := hx
    rw [radialMove_apply hi, hfv, hfv, radialMove_apply hσi]
  · rw [radialMove, if_neg hx, radialMove, if_neg]
    rintro ⟨p, hp⟩
    exact hx ⟨p, hf ((hfv p).trans hp)⟩

variable {o : ManifoldOrientation I M} {o' : ManifoldOrientation J M'}
  {τ : Circle × ℂ → M} {σ : Circle × ℂ → M'}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ)
  (hσ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ σ) (hσi : Injective σ)
  (hσo : IsOrientationPreserving orientation o' σ)

/-- Skeins of the torus next to the core are carried to the same next to the image of the core
under an embedding. -/
theorem map_coreUnion {R : Type*} [CommRing R] {A : Rˣ} {f : M → M'} (hf : Injective f)
    (hfv : ∀ p, f (τ p) = σ p) {g : coreComplement τ → coreComplement σ}
    (hgv : ∀ x, (g x : M') = f x) (hgs : ContMDiff I J ∞ g) (hgi : Injective g)
    (hgo : IsOrientationPreserving (o.restrict (coreComplement τ))
      (o'.restrict (coreComplement σ)) g)
    (y : SkeinAlgebra Skein.Torus.orientation R A)
    (x : SkeinModule (o.restrict (coreComplement τ)) R A) :
    SkeinModule.map R A hgs hgi hgo (coreUnion hτ hi ho R A y x) =
      coreUnion hσ hσi hσo R A y (SkeinModule.map R A hgs hgi hgo x) := by
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk r Y =>
  induction x using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r' L =>
  simp only [map_smul, LinearMap.smul_apply, SkeinModule.map_mk]
  congr 2
  rw [coreUnion, coreUnion]
  change SkeinModule.map R A _ _ _ (SkeinModule.union₂ R A _ _ _ _ _ _ _
      (SkeinModule.mk _ R A Y) (SkeinModule.mk _ R A L)) =
    SkeinModule.union₂ R A _ _ _ _ _ _ _ (SkeinModule.mk _ R A Y) (SkeinModule.mk _ R A _)
  rw [SkeinModule.union₂_mk, SkeinModule.union₂_mk, SkeinModule.map_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  have hg := hgs.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have e₁ : g ∘ coreShift hτ hi isRadialProfile_tubeProfile =
      coreShift hσ hσi isRadialProfile_tubeProfile :=
    funext fun q => Subtype.ext ((hgv _).trans (hfv _))
  have e₂ : g ∘ coreMove hτ hi 1 = coreMove hσ hσi 1 ∘ g := funext fun z => Subtype.ext <| by
    show (g (coreMove hτ hi 1 z) : M') = radialMove σ 1 (g z)
    rw [hgv, hgv]
    exact comp_radialMove hi hσi hf hfv 1 z
  simp only [FramedLink.support_union, FramedLink.support_map, image_union, image_image]
  congr 1
  · refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at v (hg _)
      ((contMDiff_coreShift hτ hi _).mdifferentiableAt (by simp)), e₁]
  · refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at v (hg _)
      ((contMDiff_coreMove_member hτ hi ho 1).mdifferentiableAt (by simp)), e₂,
      ← tangentMap_comp_at v ((contMDiff_coreMove_member hσ hσi hσo 1).mdifferentiableAt (by simp))
        (hg _)]

end SolidTorus

namespace Skein

variable {o : ManifoldOrientation I M} {A : ℂˣ} {N : ℕ} {x₀ : M}
  {χ : FundamentalGroup M x₀ → ℂ}

/-- A functional on the complement of the cores which satisfies the relations of the solid torus
at every core descends to the complement of the points alone, with any property that passes from
the piece before to the piece after one core is filled. -/
theorem exists_descent_of_fillings (hA : IsUnit ((A : ℂ) ^ 4 - 1))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : ι → Circle × ℂ → M} (hτ : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (τ i))
    (hi : ∀ i, Injective (τ i))
    (ho : ∀ i, IsOrientationPreserving SolidTorus.orientation o (τ i))
    (hd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))) {P : Finset M}
    (hP : ∀ i p, τ i p ∉ P)
    {φ : SkeinModule (o.restrict (coresComplement τ (fun i => (hτ i).continuous) Finset.univ P))
      ℂ A →ₗ[ℂ] ℂ}
    {V : ι → TopologicalSpace.Opens M} (hV : ∀ i, (V i : Set M) =
        (coresComplement τ (fun i => (hτ i).continuous) Finset.univ P : Set M) ∪ range (τ i))
    {σ : ∀ i, Circle × ℂ → V i} (hσ : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (σ i))
    (hσi : ∀ i, Injective (σ i))
    (hσo : ∀ i, IsOrientationPreserving SolidTorus.orientation (o.restrict (V i)) (σ i))
    (hσv : ∀ i p, (σ i p : M) = τ i p) {j : ∀ i, SolidTorus.coreComplement (σ i) → coresComplement τ
        (fun i => (hτ i).continuous) Finset.univ P}
    (hjv : ∀ i x, (j i x : M) = (x : V i)) (hjs : ∀ i, ContMDiff I I ∞ (j i))
    (hji : ∀ i, Injective (j i))
    (hjo : ∀ i, IsOrientationPreserving ((o.restrict (V i)).restrict
      (SolidTorus.coreComplement (σ i)))
          (o.restrict (coresComplement τ (fun i => (hτ i).continuous) Finset.univ P)) (j i))
    (hrel : ∀ i x,
      φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i)
          (SolidTorus.coreUnion (hσ i) (hσi i) (hσo i) ℂ A (Torus.threaded A 0 1) x)) =
        (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i) x) ∧
      φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i)
          (SolidTorus.coreUnion (hσ i) (hσi i) (hσo i) ℂ A (Torus.threaded A 1 1) x)) =
        -(A : ℂ) ^ 3 * φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i)
          (SolidTorus.coreUnion (hσ i) (hσi i) (hσo i) ℂ A (Torus.threaded A 1 0) x)))
    (Q : ∀ S : Finset ι, (SkeinModule (o.restrict
      (coresComplement τ (fun i => (hτ i).continuous) S P)) ℂ A →ₗ[ℂ] ℂ) → Prop)
    (h : Q Finset.univ φ)
    (hQ : ∀ S i (τ' : Circle × ℂ → coresComplement τ (fun i => (hτ i).continuous) S P)
      (_ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ') (_ : Injective τ')
      (_ : IsOrientationPreserving SolidTorus.orientation (o.restrict _) τ')
      (l : SolidTorus.coreComplement τ' →
        coresComplement τ (fun i => (hτ i).continuous) (insert i S) P)
      (hls : ContMDiff I I ∞ l) (hli : Injective l)
      (hlo : IsOrientationPreserving ((o.restrict _).restrict _) (o.restrict _) l),
      (∀ x, (l x : M) = (x : coresComplement τ (fun i => (hτ i).continuous) S P)) → ∀ ψ ψ',
      ψ'.comp (SkeinModule.map ℂ A contMDiff_subtype_val Subtype.val_injective
          ((o.restrict _).isOrientationPreserving_restrict (SolidTorus.coreComplement τ'))) =
        ψ.comp (SkeinModule.map ℂ A hls hli hlo) →
      Q (insert i S) ψ → Q S ψ') :
    ∃ (ψ : SkeinModule (o.restrict (coresComplement τ (fun i => (hτ i).continuous) ∅ P)) ℂ A
        →ₗ[ℂ] ℂ)
      (k : coresComplement τ (fun i => (hτ i).continuous) Finset.univ P →
        coresComplement τ (fun i => (hτ i).continuous) ∅ P)
      (hks : ContMDiff I I ∞ k) (hki : Injective k)
      (hko : IsOrientationPreserving (o.restrict _) (o.restrict _) k),
      (∀ x, (k x : M) = x) ∧ ψ ∘ₗ SkeinModule.map ℂ A hks hki hko = φ ∧ Q ∅ ψ := by
  have hP' : ∀ i, ∀ p ∈ P, p ∉ range (τ i) := fun i p hp ⟨q, e⟩ => hP i q (e ▸ hp)
  let hc := fun i => (hτ i).continuous
  suffices key : ∀ (S : Finset ι)
      (k : coresComplement τ hc Finset.univ P → coresComplement τ hc S P)
      (hks : ContMDiff I I ∞ k) (hki : Injective k)
      (hko : IsOrientationPreserving (o.restrict _) (o.restrict _) k),
      (∀ x, (k x : M) = x) → Surjective (SkeinModule.map ℂ A hks hki hko) →
      ∀ ψ : SkeinModule (o.restrict (coresComplement τ hc S P)) ℂ A →ₗ[ℂ] ℂ,
      ψ ∘ₗ SkeinModule.map ℂ A hks hki hko = φ → Q S ψ →
      ∃ (ψ : SkeinModule (o.restrict (coresComplement τ hc ∅ P)) ℂ A →ₗ[ℂ] ℂ)
        (k : coresComplement τ hc Finset.univ P → coresComplement τ hc ∅ P)
        (hks : ContMDiff I I ∞ k) (hki : Injective k)
        (hko : IsOrientationPreserving (o.restrict _) (o.restrict _) k),
        (∀ x, (k x : M) = x) ∧ ψ ∘ₗ SkeinModule.map ℂ A hks hki hko = φ ∧ Q ∅ ψ by
    have hid : SkeinModule.map ℂ A (contMDiff_id (I := I) (n := ∞)) injective_id
        (isOrientationPreserving_id (o.restrict (coresComplement τ hc Finset.univ P))) =
          LinearMap.id :=
      SkeinModule.hom_ext fun L => by
        rw [SkeinModule.map_mk]
        exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
          (by rw [FramedLink.support_map, tangentMap_id, image_id]))
    exact key _ id contMDiff_id injective_id (isOrientationPreserving_id _) (fun _ => rfl)
      (by rw [hid]; exact surjective_id) φ (by rw [hid]; rfl) h
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro k hks hki hko hkv _ ψ hψ hψ'
    exact ⟨ψ, k, hks, hki, hko, hkv, hψ, hψ'⟩
  | insert i S hiS ih =>
    intro k hks hki hko hkv hk ψ hψ hψ'
    let U := coresComplement τ hc S P
    have hmem := apply_mem_coresComplement (hτ := hc) hd hP' hiS
    let τ' : Circle × ℂ → U := fun p => ⟨τ i p, hmem p⟩
    have hτ' : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ' :=
      (ContMDiff.subtypeVal_comp_iff _ τ').1 (hτ i)
    have hi' : Injective τ' := fun a b e => hi i (congrArg Subtype.val e :)
    have ho' : IsOrientationPreserving SolidTorus.orientation (o.restrict U) τ' :=
      IsOrientationPreserving.codRestrict (hτ i) (ho i) _ _
    have hmemiff := mem_coreComplement_iff_mem_coresComplement (i := i) hτ'.continuous fun _ => rfl
    obtain ⟨l, hls, hli, hlo, hlv, hlb⟩ := exists_inclusion o A hmemiff
      (fun x hx => mem_coresComplement.2 ⟨fun m hm => (mem_coresComplement.1 hx).1 m
        (Finset.mem_insert_of_mem hm), (mem_coresComplement.1 hx).2⟩)
    -- the piece at the tube is carried into the complement of the other cores filled so far
    have hVU : ∀ x : V i, (x : M) ∈ U := fun x => by
      rcases (hV i).le x.2 with hx | ⟨p, hp⟩
      · exact mem_coresComplement.2 ⟨fun m _ => (mem_coresComplement.1 hx).1 m (Finset.mem_univ m),
          (mem_coresComplement.1 hx).2⟩
      · exact hp ▸ hmem p
    let f : V i → U := fun x => ⟨x, hVU x⟩
    have hfv : ∀ p, f (σ i p) = τ' p := fun p => Subtype.ext (hσv i p)
    have hfi : Injective f := fun a b e => Subtype.ext (congrArg Subtype.val e :)
    have hfs : ContMDiff I I ∞ f := (ContMDiff.subtypeVal_comp_iff _ f).1 contMDiff_subtype_val
    have hfo : IsOrientationPreserving (o.restrict (V i)) (o.restrict U) f :=
      IsOrientationPreserving.codRestrict contMDiff_subtype_val
        (o.isOrientationPreserving_restrict (V i)) _ _
    let q : SolidTorus.coreComplement (σ i) → SolidTorus.coreComplement τ' := fun x =>
      ⟨f x.1, (SolidTorus.mem_coreComplement hτ'.continuous).2 fun ⟨z, hz⟩ =>
        (SolidTorus.mem_coreComplement (hσ i).continuous).1 x.2 ⟨z, hfi ((hfv _).trans hz)⟩⟩
    have hqs : ContMDiff I I ∞ q := (ContMDiff.subtypeVal_comp_iff _ q).1
      (hfs.comp contMDiff_subtype_val)
    have hqi : Injective q := fun a b e => Subtype.ext (hfi (congrArg Subtype.val e :))
    have hqo : IsOrientationPreserving
        ((o.restrict (V i)).restrict (SolidTorus.coreComplement (σ i)))
        ((o.restrict U).restrict (SolidTorus.coreComplement τ')) q :=
      IsOrientationPreserving.codRestrict (hfs.comp contMDiff_subtype_val)
        (fun x => PreservesOrientationAt.comp (hfo x.1)
          ((o.restrict (V i)).isOrientationPreserving_restrict _ x)
          (hfs.mdifferentiableAt (by simp))
          (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))) _ _
    have hlq : l ∘ q = k ∘ j i := funext fun x => Subtype.ext <|
      (hlv _).trans ((hjv i x).symm.trans (hkv _).symm)
    have hsq : ∀ v, SkeinModule.map ℂ A hls hli hlo (SkeinModule.map ℂ A hqs hqi hqo v) =
        SkeinModule.map ℂ A hks hki hko (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i) v) :=
      fun v => by
      have hcs := hls.comp hqs
      have hco : IsOrientationPreserving _ _ (l ∘ q) := fun x => PreservesOrientationAt.comp
        (hlo (q x)) (hqo x) (hls.mdifferentiableAt (by simp)) (hqs.mdifferentiableAt (by simp))
      rw [SkeinModule.map_map_apply rfl hqs hqi hqo hls hli hlo hcs (hli.comp hqi) hco,
        SkeinModule.map_map_apply hlq (hjs i) (hji i) (hjo i) hks hki hko hcs (hli.comp hqi) hco]
    have hjb : Surjective (j i) := fun w => by
      have hw : (w : M) ∈ V i := (hV i).ge (.inl w.2)
      refine ⟨⟨⟨w, hw⟩, (SolidTorus.mem_coreComplement (hσ i).continuous).2 ?_⟩,
        Subtype.ext (hjv i _)⟩
      rintro ⟨z, hz⟩
      exact (mem_coresComplement.1 w.2).1 i (Finset.mem_univ i)
        ⟨z, (hσv i _).symm.trans (congrArg Subtype.val hz)⟩
    have hjm := SkeinModule.bijective_map_of_surjective (R := ℂ) (A := A) (hjs i) (hji i)
      (hjo i) hjb
    have hqsurj : Surjective (SkeinModule.map ℂ A hqs hqi hqo) := fun u => by
      obtain ⟨w, hw⟩ := hk (SkeinModule.map ℂ A hls hli hlo u)
      obtain ⟨v, rfl⟩ := hjm.2 w
      exact ⟨v, hlb.1 ((hsq v).trans hw)⟩
    have hG : ∀ v, ψ (SkeinModule.map ℂ A hls hli hlo (SkeinModule.map ℂ A hqs hqi hqo v)) =
        φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i) v) := fun v => by
      rw [hsq]
      exact LinearMap.congr_fun hψ _
    have hqc := SolidTorus.map_coreUnion (A := A) (hσ i) (hσi i) (hσo i) hτ' hi' ho' hfi hfv
      (g := q) (fun x => rfl) hqs hqi hqo
    obtain ⟨G', hG'⟩ := SolidTorus.exists_extension_of_filling hτ' hi' ho'
      (ψ ∘ₗ SkeinModule.map ℂ A hls hli hlo) hA (fun u => by
        obtain ⟨v, rfl⟩ := hqsurj u
        simp only [LinearMap.comp_apply, ← hqc, hG, Units.val_inv_eq_inv_val, smul_eq_mul]
        exact (hrel i v).1) (fun u => by
        obtain ⟨v, rfl⟩ := hqsurj u
        simp only [LinearMap.comp_apply, ← hqc, hG, smul_eq_mul]
        exact (hrel i v).2)
    let k' : coresComplement τ hc Finset.univ P → U := fun x => ⟨x, mem_coresComplement.2
      ⟨fun m _ => (mem_coresComplement.1 x.2).1 m (Finset.mem_univ m),
        (mem_coresComplement.1 x.2).2⟩⟩
    have hk's : ContMDiff I I ∞ k' := (ContMDiff.subtypeVal_comp_iff _ k').1 contMDiff_subtype_val
    have hk'i : Injective k' := fun a b e => Subtype.ext (congrArg Subtype.val e :)
    have hk'o : IsOrientationPreserving (o.restrict _) (o.restrict U) k' :=
      IsOrientationPreserving.codRestrict contMDiff_subtype_val
        (o.isOrientationPreserving_restrict _) _ _
    have hk'q : ∀ v, SkeinModule.map ℂ A hk's hk'i hk'o
          (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i) v) =
        SkeinModule.map ℂ A contMDiff_subtype_val Subtype.val_injective
          ((o.restrict U).isOrientationPreserving_restrict (SolidTorus.coreComplement τ'))
          (SkeinModule.map ℂ A hqs hqi hqo v) := fun v => by
      have hcs := hk's.comp (hjs i)
      have hco : IsOrientationPreserving _ _ (k' ∘ j i) := fun x => PreservesOrientationAt.comp
        (hk'o (j i x)) (hjo i x) (hk's.mdifferentiableAt (by simp))
        ((hjs i).mdifferentiableAt (by simp))
      rw [SkeinModule.map_map_apply rfl (hjs i) (hji i) (hjo i) hk's hk'i hk'o hcs
          (hk'i.comp (hji i)) hco,
        SkeinModule.map_map_apply (funext fun x => Subtype.ext (hjv i x)) hqs hqi hqo
          contMDiff_subtype_val Subtype.val_injective _ hcs (hk'i.comp (hji i)) hco]
    refine ih k' hk's hk'i hk'o (fun _ => rfl) (fun u => ?_) G' (LinearMap.ext fun w => ?_)
      (hQ S i τ' hτ' hi' ho' l hls hli hlo hlv ψ G' hG' hψ')
    · obtain ⟨u', rfl⟩ := SolidTorus.surjective_map_coreComplement hτ' hi' ho' u
      obtain ⟨v, rfl⟩ := hqsurj u'
      exact ⟨_, hk'q v⟩
    · obtain ⟨v, rfl⟩ := hjm.2 w
      rw [LinearMap.comp_apply, hk'q, ← hG]
      exact LinearMap.congr_fun hG' _


/-- A functional on the skein module of the complement of the cores of tubes and of finitely many
points which satisfies the relations of the solid torus at every core puts its shadow in the
support of the manifold. -/
theorem mem_shadowSupport_of_filledFunctional (hE : Module.finrank ℝ E = 3)
    (hA : IsUnit ((A : ℂ) ^ 4 - 1))
    {ι : Type*} [Fintype ι]
    {τ : ι → Circle × ℂ → M} (hτ : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (τ i))
    (hi : ∀ i, Injective (τ i))
    (ho : ∀ i, IsOrientationPreserving SolidTorus.orientation o (τ i))
    (hd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))) {P : Finset M}
    (hP : ∀ i p, τ i p ∉ P)
    (hχ : χ ∈ CharacterVariety.characterVariety (FundamentalGroup M x₀))
    {W : TopologicalSpace.Opens M}
    (hW : (W : Set M) = ((⋃ i, range fun z : Circle => τ i (z, 0)) ∪ P)ᶜ)
    {φ : SkeinModule (o.restrict W) ℂ A →ₗ[ℂ] ℂ} (hφ : φ ≠ 0)
    (h : HasShadowAlong (Subtype.val : W → M) N χ φ)
    {V : ι → TopologicalSpace.Opens M} (hV : ∀ i, (V i : Set M) = (W : Set M) ∪ range (τ i))
    {σ : ∀ i, Circle × ℂ → V i} (hσ : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (σ i))
    (hσi : ∀ i, Injective (σ i))
    (hσo : ∀ i, IsOrientationPreserving SolidTorus.orientation (o.restrict (V i)) (σ i))
    (hσv : ∀ i p, (σ i p : M) = τ i p) {j : ∀ i, SolidTorus.coreComplement (σ i) → W}
    (hjv : ∀ i x, (j i x : M) = (x : V i)) (hjs : ∀ i, ContMDiff I I ∞ (j i))
    (hji : ∀ i, Injective (j i))
    (hjo : ∀ i, IsOrientationPreserving ((o.restrict (V i)).restrict
      (SolidTorus.coreComplement (σ i))) (o.restrict W) (j i))
    (hrel : ∀ i x,
      φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i)
          (SolidTorus.coreUnion (hσ i) (hσi i) (hσo i) ℂ A (Torus.threaded A 0 1) x)) =
        (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i) x) ∧
      φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i)
          (SolidTorus.coreUnion (hσ i) (hσi i) (hσo i) ℂ A (Torus.threaded A 1 1) x)) =
        -(A : ℂ) ^ 3 * φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i)
          (SolidTorus.coreUnion (hσ i) (hσi i) (hσo i) ℂ A (Torus.threaded A 1 0) x))) :
    χ ∈ shadowSupport o A x₀ N := by
  classical
  obtain rfl : W = coresComplement τ (fun i => (hτ i).continuous) Finset.univ P :=
    SetLike.coe_injective (hW.trans (by simp [coresComplement]))
  obtain ⟨ψ, k, hks, hki, hko, -, hψ, hψ'⟩ := exists_descent_of_fillings hA hτ hi ho hd hP hV hσ
    hσi hσo hσv hjv hjs hji hjo hrel
    (fun S ψ => HasShadowAlong (Subtype.val :
      coresComplement τ (fun i => (hτ i).continuous) S P → M) N χ ψ) h
    (fun _ _ _ hτ' hi' ho' _ hls hli hlo hlv _ _ hG' hψ' => by
      refine hasShadowAlong_of_comp_map hτ' hi' ho' continuous_subtype_val ?_
      rw [hG']
      have := hψ'.comp_map hls hli hlo
      rwa [show (Subtype.val : _ → M) ∘ _ = Subtype.val ∘ Subtype.val from funext hlv] at this)
  exact mem_shadowSupport_of_coresComplement_empty hE hχ
    (fun h0 => hφ (by rw [← hψ, h0, LinearMap.zero_comp])) hψ'

/-- A functional on the complement of the cores of tubes and of finitely many points which
satisfies the relations of the solid torus at every core is the restriction of one on the
manifold. -/
theorem exists_filledFunctional (hE : Module.finrank ℝ E = 3) (hA : IsUnit ((A : ℂ) ^ 4 - 1))
    {ι : Type*} [Fintype ι]
    {τ : ι → Circle × ℂ → M} (hτ : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (τ i))
    (hi : ∀ i, Injective (τ i))
    (ho : ∀ i, IsOrientationPreserving SolidTorus.orientation o (τ i))
    (hd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))) {P : Finset M}
    (hP : ∀ i p, τ i p ∉ P) {W : TopologicalSpace.Opens M}
    (hW : (W : Set M) = ((⋃ i, range fun z : Circle => τ i (z, 0)) ∪ P)ᶜ)
    {φ : SkeinModule (o.restrict W) ℂ A →ₗ[ℂ] ℂ}
    {V : ι → TopologicalSpace.Opens M} (hV : ∀ i, (V i : Set M) = (W : Set M) ∪ range (τ i))
    {σ : ∀ i, Circle × ℂ → V i} (hσ : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (σ i))
    (hσi : ∀ i, Injective (σ i))
    (hσo : ∀ i, IsOrientationPreserving SolidTorus.orientation (o.restrict (V i)) (σ i))
    (hσv : ∀ i p, (σ i p : M) = τ i p) {j : ∀ i, SolidTorus.coreComplement (σ i) → W}
    (hjv : ∀ i x, (j i x : M) = (x : V i)) (hjs : ∀ i, ContMDiff I I ∞ (j i))
    (hji : ∀ i, Injective (j i))
    (hjo : ∀ i, IsOrientationPreserving ((o.restrict (V i)).restrict
      (SolidTorus.coreComplement (σ i))) (o.restrict W) (j i))
    (hrel : ∀ i x,
      φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i)
          (SolidTorus.coreUnion (hσ i) (hσi i) (hσo i) ℂ A (Torus.threaded A 0 1) x)) =
        (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i) x) ∧
      φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i)
          (SolidTorus.coreUnion (hσ i) (hσi i) (hσo i) ℂ A (Torus.threaded A 1 1) x)) =
        -(A : ℂ) ^ 3 * φ (SkeinModule.map ℂ A (hjs i) (hji i) (hjo i)
          (SolidTorus.coreUnion (hσ i) (hσi i) (hσo i) ℂ A (Torus.threaded A 1 0) x))) :
    ∃ Φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ, Φ ∘ₗ SkeinModule.map ℂ A contMDiff_subtype_val
      Subtype.val_injective (o.isOrientationPreserving_restrict W) = φ := by
  classical
  obtain rfl : W = coresComplement τ (fun i => (hτ i).continuous) Finset.univ P :=
    SetLike.coe_injective (hW.trans (by simp [coresComplement]))
  obtain ⟨ψ, k, hks, hki, hko, hkv, hψ, -⟩ := exists_descent_of_fillings hA hτ hi ho hd hP hV hσ
    hσi hσo hσv hjv hjs hji hjo hrel (fun _ _ => True) trivial
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  let U := coresComplement τ (fun i => (hτ i).continuous) ∅ P
  have hU : range (Subtype.val : U → M) = (P : Set M)ᶜ := by
    rw [Subtype.range_coe]
    simp [U, coresComplement]
  have hUs := contMDiff_subtype_val (I := I) (M := M) (U := U) (n := ∞)
  let e := LinearEquiv.ofBijective
    (SkeinModule.map ℂ A hUs Subtype.val_injective (o.isOrientationPreserving_restrict U))
    (SkeinModule.bijective_map_of_range_eq_compl_finite hE hUs Subtype.val_injective _
      P.finite_toSet hU)
  refine ⟨ψ ∘ₗ e.symm.toLinearMap, LinearMap.ext fun v => ?_⟩
  rw [← hψ]
  refine congrArg ψ (e.symm_apply_eq.2 ?_)
  exact (SkeinModule.map_map_apply (funext fun x => (hkv x).symm) hks hki hko hUs
      Subtype.val_injective
    (o.isOrientationPreserving_restrict U) contMDiff_subtype_val Subtype.val_injective
    (o.isOrientationPreserving_restrict _) v).symm

end Skein

end Canon

end
