/-
Skeins separated by pairings are outside the radical; the local detection of mapping classes.
-/
import Canon.Bridge.Proofs.Skein.SpaceBracket
import Canon.Bridge.Proofs.Skein.UnionMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Connected
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.HandlebodyVanishing
import Canon.Other.Proofs.Lemmas.Skein.Height.Interpolation
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FreeAlgebra
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.GenericPairing
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Moved

/-!
# Pairings in space and the radical

A skein of a thickened surface that pairs non-trivially, through a collar of a closed surface in
standard handlebodies, with a link of space outside the handlebodies gives a skein of `F × ℝ`
outside the radical: squeezed in height, the collar is an embedding of `F × ℝ` with a compact
neighbourhood that misses the link.  So a diffeomorphism of a closed surface that moves a skein at
some specialisation of the generic parameter acts non-trivially in the quantum representations at
the primitive roots of unity of all large orders divisible by four.

The comparison of the skein modules of `F × ℝ` in the two parts of the library enters as a linear map that
sends links to their thickenings.

## Main results

* `QuantumRep.AsymptoticFaithfulness.notMem_radical_of_pairing_ne_zero`
* `QuantumRep.AsymptoticFaithfulness.exists_forall_rep_ne_one_of_moved`
* `QuantumRep.AsymptoticFaithfulness.rep_mk_eq_one_of_fixed`
-/

open Set Function
open scoped Manifold ContDiff LaurentPolynomial
open Skein.OtherBridge Canon.Skein.SpaceBracket
open Skein.KauffmanSphere (E3)

noncomputable section

namespace QuantumRep.AsymptoticFaithfulness

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [BoundarylessManifold I F] {o : Manifold.Orientation I F} {a : ℂˣ}
  {hom : Canon.SkeinModule (Skein.thickenedOrientation o).toOther ℂ a →ₗ[ℂ]
    Skein.SkeinModule (Skein.thickenedOrientation o) ℂ a}
  (hhom : ∀ L K, linkClass L = Quotient.mk _ K →
    hom (Canon.SkeinModule.mk _ ℂ a L) = Skein.SkeinModule.mk _ ℂ a K)

/-- The bracket of the other part of the library is our Kauffman bracket of the thickening. -/
theorem bracketEquiv_spaceEquivOther (w : Canon.SkeinModule (Canon.standardOrientation 3) ℂ a) :
    Skein.SkeinModule.bracketEquiv a (spaceEquivOther a w) = spaceBracket a w :=
  (Skein.SkeinModule.bracketEquiv a).apply_symm_apply _

include hhom in
/-- A skein of the thickened surface with a non-zero pairing in space through a collar gives a
skein of `F × ℝ` outside the radical. -/
theorem notMem_radical_of_pairing_ne_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H' G] [IsManifold J ∞ G] [CompactSpace G]
    {oG : Canon.ManifoldOrientation J G} {genera : List ℕ}
    {c : G × Canon.openUnitInterval → Canon.standardHandlebodyUnion genera}
    (hc : Canon.IsBoundaryCollar (Canon.Skein.thickeningOrientation oG)
      (Canon.standardHandlebodyOrientation genera) c)
    {e : F → G} (he : ContMDiff I J ∞ e) (hei : Injective e)
    (heo : Canon.IsOrientationPreserving o.toOther oG e)
    {K : Canon.FramedLink (𝓡 3) E3}
    (hK : Disjoint K.image
      (range (Subtype.val : Canon.standardHandlebodyUnion genera → E3)))
    {z : Canon.SkeinAlgebra o.toOther ℂ a}
    (hz : spaceBracket a (Canon.SkeinModule.unionMap ℂ a
      (contMDiff_subtype_val (I := 𝓡 3) (U := Canon.standardHandlebodyUnion genera))
      Subtype.val_injective (Canon.isOrientationPreserving_standardHandlebodyOrientation genera)
      K hK
      (Canon.SkeinModule.map ℂ a (hc.contMDiff_upperEmbedding he)
        (hc.injective_upperEmbedding hei) (hc.isOrientationPreserving_upperEmbedding he heo) z))
      ≠ 0) :
    hom (thickeningModuleEquiv o ℂ a z) ∉ radical (Skein.thickenedOrientation o) a := by
  intro hrad
  -- squeeze the heights into a compact interval
  set sq : ℝ → ℝ := fun y => 1 / 4 + Real.sigmoid y / 2
  have hsq : ∀ y, sq y ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun y => by
    have h₀ := Real.sigmoid_pos y
    have h₁ := Real.sigmoid_lt_one y
    constructor <;> simp only [sq] <;> linarith
  have hsq' : ∀ y, sq y ∈ Ioo (0 : ℝ) 1 := fun y =>
    ⟨by linarith [(hsq y).1], by linarith [(hsq y).2]⟩
  have hsqs : ContDiff ℝ ∞ sq :=
    contDiff_const.add ((contDiff_sigmoid.of_le le_top).div_const 2)
  have hsqd : ∀ y, 0 < deriv sq y := fun y => by
    have hd : HasDerivAt sq (Real.sigmoid y * (1 - Real.sigmoid y) / 2) y :=
      ((Real.hasDerivAt_sigmoid y).div_const 2).const_add _
    rw [hd.deriv]
    exact half_pos (mul_pos (Real.sigmoid_pos y) (sub_pos.2 (Real.sigmoid_lt_one y)))
  set up := Canon.IsBoundaryCollar.upperEmbedding c e
  have hup := hc.contMDiff_upperEmbedding he
  have hupi := hc.injective_upperEmbedding hei
  have hupo := hc.isOrientationPreserving_upperEmbedding he heo
  set q : F × Canon.openUnitInterval → F × Canon.openUnitInterval :=
    Canon.Skein.reparam sq hsq'
  have hq : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ q :=
    (Canon.Skein.contMDiff_reparam (G := fun _ => sq) (hsqs.comp contDiff_snd)
      fun _ => hsq').comp (contMDiff_const.prodMk contMDiff_id (f := fun _ => (0 : ℝ)))
  have hqi : Injective q :=
    Canon.Skein.injective_reparam hsq' (strictMono_of_deriv_pos hsqd).injective
  have hqo := Canon.Skein.isOrientationPreserving_reparam o.toOther hsqs hsq' hsqd
  have hupqo : Canon.IsOrientationPreserving (Canon.Skein.thickeningOrientation o.toOther)
      (Canon.standardHandlebodyOrientation genera) (up ∘ q) :=
    hupo.comp hqo (hup.mdifferentiable (by simp)) (hq.mdifferentiable (by simp))
  -- the squeezed collar, from `F × ℝ`
  set j : F × ℝ → E3 := (Subtype.val ∘ (up ∘ q)) ∘ toThickening
  have hvq : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ (Subtype.val ∘ (up ∘ q)) :=
    contMDiff_subtype_val.comp (hup.comp hq)
  have hvqo : Canon.IsOrientationPreserving (Canon.Skein.thickeningOrientation o.toOther)
      (Canon.standardOrientation 3) (Subtype.val ∘ (up ∘ q)) :=
    (Canon.isOrientationPreserving_standardHandlebodyOrientation genera).comp hupqo
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      ((hup.comp hq).mdifferentiable (by simp))
  have hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j := hvq.comp contMDiff_toThickening
  have hji : Injective j :=
    (Subtype.val_injective.comp (hupi.comp hqi)).comp toThickening_injective
  have hjo : Canon.IsOrientationPreserving (Skein.thickenedOrientation o).toOther
      (Canon.standardOrientation 3) j :=
    hvqo.comp (isOrientationPreserving_toThickening o) (hvq.mdifferentiable (by simp))
      (contMDiff_toThickening.mdifferentiable (by simp))
  have hrange : range j ⊆ range (Subtype.val : Canon.standardHandlebodyUnion genera → E3) := by
    rintro _ ⟨p, rfl⟩
    exact mem_range_self _
  -- a compact set around its range
  set hs : Set Canon.openUnitInterval := Subtype.val ⁻¹' Icc (5 / 8 : ℝ) (7 / 8)
  have hhs : IsCompact hs := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := (5 / 8 : ℝ)) (b := 7 / 8) using 1
    exact Set.Subset.antisymm (Set.image_subset_iff.2 fun _ h => h) fun x hx =>
      ⟨⟨x, by linarith [hx.1], by linarith [hx.2]⟩, hx, rfl⟩
  set C : Set E3 := (Subtype.val ∘ c) '' ((univ : Set G) ×ˢ hs)
  have hC : IsCompact C :=
    (isCompact_univ.prod hhs).image (continuous_subtype_val.comp hc.contMDiff.continuous)
  have hjC : range j ⊆ C := by
    rintro _ ⟨p, rfl⟩
    refine ⟨Prod.map e id (Canon.Skein.raise (q (toThickening p))), ⟨mem_univ _, ?_⟩, rfl⟩
    show (1 + sq (Canon.Skein.lineHeight (toThickening p).2)) / 2 ∈ Icc (5 / 8 : ℝ) (7 / 8)
    have h := hsq (Canon.Skein.lineHeight (toThickening p).2)
    constructor <;> [linarith [h.1]; linarith [h.2]]
  have hKC : K.image ⊆ Cᶜ := fun x hx hxC => by
    obtain ⟨p, -, rfl⟩ := hxC
    exact hK.notMem_of_mem_left hx (mem_range_self _)
  -- the comparison of the two unions with `K`
  have key : ∀ (oo : Canon.ManifoldOrientation (𝓡 3) E3)
      (_ : (Manifold.Orientation.euclidean 3).toOther = oo)
      (Ψ : Canon.SkeinModule oo ℂ a →ₗ[ℂ] Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ a)
      (_ : ∀ (L : Canon.FramedLink (𝓡 3) E3) (U : Skein.FramedLink (𝓡 3) E3),
        linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) E3) U →
          Ψ (Canon.SkeinModule.mk oo ℂ a L) =
            Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ a U)
      (hjoo : Canon.IsOrientationPreserving (Skein.thickenedOrientation o).toOther oo j),
      ∃ U' : Skein.FramedLink (𝓡 3) E3, Disjoint (range j) (U' : Set E3) ∧
        ∀ y, Ψ (Canon.SkeinModule.unionMap ℂ a hj hji hjoo K (hK.mono_right hrange) y) =
          Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
            (Manifold.Orientation.euclidean 3) ℂ a j U' (hom y) := by
    rintro _ rfl Ψ hΨ hjoo
    exact exists_unionRight_eq_of_hom hom hhom Ψ hΨ hj hji hjoo K _
      hC.isClosed.isOpen_compl hKC (disjoint_compl_right.mono_left hjC)
  obtain ⟨U', hU', hkey⟩ :=
    key _ (Manifold.Orientation.toOther_euclidean 3) (spaceEquivOther a).toLinearMap
      (fun _ _ h => spaceEquivOther_mk a h) hjo
  have hjo' : (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) j :=
    (Manifold.Orientation.preserves_toOther_iff _ _ j).1
      (by rw [Manifold.Orientation.toOther_euclidean]; exact hjo)
  refine hz ?_
  set w := thickeningModuleEquiv o ℂ a z with hw
  have hback : z = Canon.SkeinModule.map ℂ a contMDiff_toThickening toThickening_injective
      (isOrientationPreserving_toThickening o) w :=
    ((thickeningModuleEquiv o ℂ a).symm_apply_apply z).symm
  rw [← Canon.Skein.map_comp_reparam hsqs hsq' hsqd hup hupi hupo hupo.injective_mfderiv
      (hup.comp hq) (hupi.comp hqi) hupqo, hback]
  refine (congrArg (spaceBracket a) ((Canon.SkeinModule.unionMap_map _ _ _ _ _ _ K hK _).trans
    (Canon.SkeinModule.unionMap_map _ _ _ _ _ _ K _ w))).trans ?_
  refine (bracketEquiv_spaceEquivOther _).symm.trans ?_
  refine (congrArg _ ((hkey _).trans (mem_radical_iff.1 hrad j U' hj hji hjo' hU'))).trans ?_
  exact map_zero _

end Pairing

section Detection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [BoundarylessManifold I S] {o : Manifold.Orientation I S}
  {T : Canon.ClosedOrientedManifold 2}
  (hom : ∀ a : ℂˣ, Canon.SkeinModule
      (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)).toOther ℂ a →ₗ[ℂ]
    Skein.SkeinModule
      (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)) ℂ a)
  (hhom : ∀ a L K, linkClass L = Quotient.mk _ K →
    hom a (Canon.SkeinModule.mk _ ℂ a L) = Skein.SkeinModule.mk _ ℂ a K)
  (Φ : S ≃ₘ^∞⟮I, 𝓡 2⟯ T.carrier)
  (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ)
  (f : Surface.diffeoGroup o (∅ : Set S))
  (φ : Canon.markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier))
  (hfφ : ∀ x, (φ : T.carrier ≃ₜ T.carrier) (Φ x) = Φ ((f : S ≃ₜ S) x))

/-- Non-zero generic skeins of connected closed surfaces are separated by pairings. -/
theorem exists_pairing_ne_zero (Y : Canon.ClosedOrientedManifold 2)
    (_ : ConnectedSpace Y.carrier)
    (z : Canon.SkeinAlgebra Y.orientation ℂ[T;T⁻¹] Canon.SkeinAlgebra.genericParameter)
    (hz : z ≠ 0) :
    ∃ (g : ℕ) (c : Y.carrier × Canon.openUnitInterval → Canon.standardHandlebodyUnion [g])
      (hc : Canon.IsBoundaryCollar (Canon.Skein.thickeningOrientation Y.orientation)
        (Canon.standardHandlebodyOrientation [g]) c)
      (K : Canon.FramedLink (𝓡 3) E3)
      (hK : Disjoint K.image
        (range (Subtype.val : Canon.standardHandlebodyUnion [g] → E3))),
      Canon.IsBoundaryCollar.pairing hc K hK z ≠ 0 :=
  Canon.QuantumRep.exists_pairing_ne_zero_of_connected Y
    (fun g =>
      have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2))
        (Canon.HandlebodyProfile.Surface g)
      Canon.SkeinAlgebra.free _ _ _ finrank_euclideanSpace_fin)
    (fun _ => Canon.LoopOperator.traceForm_eq_zero_of_spaceBracket_eq_zero) hz

include hom hhom hΦ hfφ in
/-- A diffeomorphism that moves a skein at some specialisation of the generic parameter acts
non-trivially in the quantum representation at the primitive roots of unity of all large orders
divisible by four. -/
theorem exists_forall_rep_ne_one_of_moved {R : Type*} [CommRing R] (ρ : ℂ →+* R) (B : Rˣ)
    (hmoved : ∃ x, Canon.SkeinAlgebra.inducedMap R B φ.2.1.1
      (φ : T.carrier ≃ₜ T.carrier).injective φ.2.2.1 x ≠ x) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      rep o ∅ A 0 0 (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ≠ 1 := by
  obtain ⟨L, hL⟩ := Canon.SkeinAlgebra.exists_generic_ne_zero_of_moved φ.2.1.1
    (φ : T.carrier ≃ₜ T.carrier).injective φ.2.2.1 ρ B hmoved
  obtain ⟨x, G, genera, c, hc, e, he, hei, heo, K, hK, hx⟩ :=
    Canon.QuantumRep.exists_isPairingSeparated_moved exists_pairing_ne_zero φ
      ⟨_, fun h => hL (sub_eq_zero.2 h)⟩
  obtain ⟨r₀, hr₀⟩ := Canon.exists_forall_coeffMap_notMem_pairingRadical
    (contMDiff_subtype_val (I := 𝓡 3) (U := Canon.standardHandlebodyUnion genera))
    Subtype.val_injective (Canon.isOrientationPreserving_standardHandlebodyOrientation genera)
    hK hx
  refine ⟨r₀, fun r hr A hA hone => hr₀ r hr A (IsPrimitiveRoot.coe_units_iff.2 hA) ?_⟩
  rw [Canon.mem_pairingRadical]
  intro K' hK'
  refine Canon.Skein.SpaceBracket.eq_zero_of_spaceBracket_eq_zero ?_
  by_contra hne
  erw [Canon.SkeinModule.coeffMap_map] at hne
  refine notMem_radical_of_pairing_ne_zero
    (o := Manifold.Orientation.ofOther T.orientation) (hhom A) hc he hei heo hK' hne ?_
  set xa := Canon.SkeinAlgebra.specialize (RingHom.id ℂ) A x
  have hsub : Canon.SkeinAlgebra.specialize (RingHom.id ℂ) A
      (Canon.SkeinAlgebra.inducedMap ℂ[T;T⁻¹] Canon.SkeinAlgebra.genericParameter φ.2.1.1
        (φ : T.carrier ≃ₜ T.carrier).injective φ.2.2.1 x - x) =
      Canon.SkeinAlgebra.inducedMap ℂ A φ.2.1.1
        (φ : T.carrier ≃ₜ T.carrier).injective φ.2.2.1 xa - xa := by
    rw [map_sub, Canon.SkeinAlgebra.specialize_map]
  have hg : (φ : T.carrier ≃ₜ T.carrier) ∈
      Surface.diffeoGroup (Manifold.Orientation.ofOther T.orientation) (∅ : Set T.carrier) :=
    (Surface.mem_diffeoGroup_iff_other _ _).2 φ.2
  have hm := (rep_mk_eq_one_iff_of_diffeomorph Φ hΦ A f (φ : T.carrier ≃ₜ T.carrier) hg hfφ).1
    hone (hom A (thickeningModuleEquiv (Manifold.Orientation.ofOther T.orientation) ℂ A xa))
  rw [← hom_thickeningModuleEquiv_inducedMap (hom A) (hhom A) φ.2.1.1
    (φ : T.carrier ≃ₜ T.carrier).injective φ.2.2.1 xa] at hm
  refine Eq.subst (motive := fun u => u ∈ radical (Skein.thickenedOrientation
    (Manifold.Orientation.ofOther T.orientation)) A) ?_ hm
  exact (((hom A).comp (thickeningModuleEquiv (Manifold.Orientation.ofOther T.orientation) ℂ A
    ).toLinearMap).map_sub _ _).symm.trans (congrArg (fun u => hom A
      (thickeningModuleEquiv (Manifold.Orientation.ofOther T.orientation) ℂ A u)) hsub.symm)

include hom hhom hΦ hfφ in
/-- A diffeomorphism that fixes the skein algebra at `A` acts trivially in the quantum
representation at `A`. -/
theorem rep_mk_eq_one_of_fixed (A : ℂˣ)
    (hfix : ∀ x, Canon.SkeinAlgebra.inducedMap ℂ A φ.2.1.1
      (φ : T.carrier ≃ₜ T.carrier).injective φ.2.2.1 x = x) :
    rep o ∅ A 0 0 (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = 1 := by
  refine (rep_mk_eq_one_iff_of_diffeomorph Φ hΦ A f (φ : T.carrier ≃ₜ T.carrier)
    ((Surface.mem_diffeoGroup_iff_other _ _).2 φ.2) hfφ).2 fun y => ?_
  rw [map_eq_self_of_inducedMap_eq_self (o := Manifold.Orientation.ofOther T.orientation)
    (hom A) (hhom A) φ.2.1.1 (φ : T.carrier ≃ₜ T.carrier).injective φ.2.2.1 hfix, sub_self]
  exact Submodule.zero_mem _

end Detection

end QuantumRep.AsymptoticFaithfulness
