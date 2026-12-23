/-
Genus zero: the sign of a witness decides conjugacy.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.DiscHomeomorph
import Canon.Lemmas.Topology.SphereMappingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Topology.Retract
import Canon.Surface.ConjugacyProblem.Proofs.Double.Closed
import Canon.Surface.ConjugacyProblem.Proofs.Double.Fold
import Canon.Surface.ConjugacyProblem.Proofs.Double.Marking
import Canon.Surface.ConjugacyProblem.Proofs.Double.Surface
import Canon.Surface.ConjugacyProblem.Proofs.Small.SignMeaning

/-!
# Genus zero

When the double of a listed surface has a trivial group, the double is a sphere and the surface a
sphere or a disc.  Each has two mapping classes, told apart by the sign of a witness.

Route: the classifications of simply connected surfaces and of homeomorphisms of sphere and disc.

* `isConj_iff_witnessSign`: in genus zero, conjugate classes are those of equal signs.

This file contains lemmas and auxiliary definitions only.
-/

open Complex Homeomorph Manifold3 OnePoint PLEncoding Set Topology
open scoped ComplexConjugate
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {A : ℕ → GenWord → Bool} {c : ℕ × List (List ℕ)} {z : DoubleCert}

/-- Doubling is defined on homeomorphisms and on their classes. -/
theorem exists_double_homeomorph (hc : IsListedSurface c) :
    ∃ Dbl : (tetrahedraSpace c ≃ₜ tetrahedraSpace c) → (ListedDouble c ≃ₜ ListedDouble c),
      (∀ f k x, Dbl f (sideEmb c k x) = sideEmb c k (f x)) ∧ ∀ f g,
        MappingClassGroup.mk f = MappingClassGroup.mk g →
          MappingClassGroup.mk (Dbl f) = MappingClassGroup.mk (Dbl g) := by
  by_cases h : rimPairs c = []
  · obtain ⟨e, he⟩ := exists_homeomorph_of_rimPairs_eq_nil h
    exact ⟨fun f => (e.symm.trans f).trans e, fun f k x => by simp [he],
      fun f g hfg => mk_congr e hfg⟩
  · have hj := isGluedDouble_sideEmb hc.1 h
    choose Dbl h₁ h₂ using fun f => exists_homeomorph_double hj f
    exact ⟨Dbl, fun f k x => by cases k <;> simp [h₁, h₂],
      fun f g hfg => mk_double_eq_mk hj ⟨h₁ f, h₂ f⟩ ⟨h₁ g, h₂ g⟩ hfg⟩

/-- In genus zero the double is simply connected. -/
theorem simplyConnectedSpace_listedDouble (hA : IsWordTest A) (hc : IsListedSurface c)
    (hz : checksDouble A c z = true) (hG : z.1.1 = 0) :
    SimplyConnectedSpace (ListedDouble c) := by
  obtain ⟨G, hD⟩ := exists_isOfType_listedDouble hc
  have := hD.connectedSpace
  have hp : PathConnectedSpace (ListedDouble c) := pathConnectedSpace_iff_connectedSpace.2 this
  simp only [checksDouble, Bool.and_eq_true] at hz
  obtain ⟨μ, -⟩ := exists_marking hA hz.1
  have h0 : ∀ a : SurfaceGroup z.1.1, a = 1 := fun a => by
    have : IsEmpty (Fin z.1.1 × Fin 2) := by rw [hG]; infer_instance
    exact DFunLike.congr_fun (PresentedGroup.ext (fun x => isEmptyElim x) :
      MonoidHom.id (SurfaceGroup z.1.1) = 1) a
  have : Subsingleton (FundamentalGroup (ListedDouble c) (basePoint c)) :=
    ⟨fun a b => MulOpposite.op_injective (μ.symm.injective ((h0 _).trans (h0 _).symm))⟩
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun y γ => ?_⟩
  have : Subsingleton (FundamentalGroup (ListedDouble c) y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (hp.somePath (basePoint c) y)).toEquiv.symm.subsingleton
  exact Path.Homotopic.Quotient.eq.1
    (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))

/-- The first copy in the sphere, with a vertex at the point at infinity. -/
theorem exists_sphereReading (hc : IsListedSurface c)
    [SimplyConnectedSpace (ListedDouble c)] :
    ∃ e : ListedDouble c ≃ₜ OnePoint ℂ, IsSphereReading c fun x => e (sideEmb c false x) := by
  obtain ⟨G, hD⟩ := exists_isOfType_listedDouble hc
  have := hD.compactSpace
  have hint : Canon.manifoldInterior 2 (ListedDouble c) = Set.univ := by
    rw [← hD.isTopologicalManifold.compl_boundary_eq_other,
      hD.topManifold_boundary_eq_empty_iff.2 rfl, compl_empty]
  obtain ⟨φ⟩ := Canon.nonempty_homeomorph_sphere_of_simplyConnected hint
  obtain ⟨ψ, -⟩ := SphereMappingClass.exists_homeomorph_sphere_onePoint
  obtain ⟨v⟩ := hc.2.1.toNonempty
  obtain ⟨m, hm, hv, h0⟩ := mem_tetrahedraSpace.1 v.2
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hv.2.trans_ne one_ne_zero)
  have hmem : labelPoint c.1 i ∈ tetrahedraSpace c := faceSet_subset hm (List.Subset.refl m)
    (labelPoint_mem (Nat.lt_succ_iff.1 i.2) (by_contra fun h => hi (h0 i h)))
  obtain ⟨h, -, hh⟩ := SphereMappingClass.exists_isotopicB_refl_apply_eq
    (φ (sideEmb c false ⟨_, hmem⟩)) (ψ.symm ∞)
  refine ⟨φ.trans (h.trans ψ), ⟨by fun_prop, fun x y hxy => ?_, fun x hx hinf => ?_⟩⟩
  · exact (sideEmb_eq_iff.1 ((φ.trans (h.trans ψ)).injective hxy)).1
  · have hv : (φ.trans (h.trans ψ)) (sideEmb c false ⟨_, hmem⟩) = ∞ := by simp [hh]
    exact hx i (congrArg Subtype.val
      (sideEmb_eq_iff.1 ((φ.trans (h.trans ψ)).injective (hinf.trans hv.symm))).1)

/-- Two classes of homeomorphisms, read on a homeomorphic space. -/
private theorem isotopicThrough_one_or_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (χ : X ≃ₜ Y) {cj : Y ≃ₜ Y}
    (hY : ∀ g : Y ≃ₜ Y, g.IsotopicB (Homeomorph.refl Y) ∨ g.IsotopicB cj) (k : X ≃ₜ X) :
    IsotopicThrough ⊤ k 1 ∨ IsotopicThrough ⊤ k ((χ.trans cj).trans χ.symm) := by
  have back : ∀ {a b : Y ≃ₜ Y}, a.IsotopicB b →
      ((χ.trans a).trans χ.symm).IsotopicB ((χ.trans b).trans χ.symm) := fun hab =>
    ((IsotopicB.refl χ).trans_homeomorph hab).trans_homeomorph (IsotopicB.refl χ.symm)
  have hk : (χ.trans ((χ.symm.trans k).trans χ)).trans χ.symm = k := by ext x; simp
  rcases hY ((χ.symm.trans k).trans χ) with h | h
  · have := back h
    rw [hk, show (χ.trans (Homeomorph.refl _)).trans χ.symm = 1 by ext x; simp] at this
    exact .inl this.isotopicThrough_top
  · have := back h
    rw [hk] at this
    exact .inr this.isotopicThrough_top

/-- **Two classes.**  Every homeomorphism of the surface is isotopic to the identity or to one
reflection, which is read in a disc as the conjugation. -/
theorem exists_reflection (hc : IsListedSurface c) [SimplyConnectedSpace (ListedDouble c)] :
    ∃ (ρ : tetrahedraSpace c ≃ₜ tetrahedraSpace c) (q : ℂ → tetrahedraSpace c),
      (∀ k, IsotopicThrough ⊤ k 1 ∨ IsotopicThrough ⊤ k ρ) ∧ ContinuousOn q (Metric.ball 0 1) ∧
        InjOn q (Metric.ball 0 1) ∧ ∀ u ∈ Metric.ball (0 : ℂ) 1, ρ (q u) = q (conj u) := by
  obtain ⟨G, hD⟩ := exists_isOfType_listedDouble hc
  have hM := hc.1
  have := compactSpace_tetrahedraSpace (d := c)
  by_cases h : rimPairs c = []
  · obtain ⟨e, -⟩ := exists_homeomorph_of_rimPairs_eq_nil h
    have := hD.compactSpace
    obtain ⟨φ⟩ := Canon.nonempty_homeomorph_sphere_of_simplyConnected
      (hD.isTopologicalManifold.compl_boundary_eq_other.symm.trans
        (by rw [hD.topManifold_boundary_eq_empty_iff.2 rfl, compl_empty]))
    obtain ⟨ψ, -⟩ := SphereMappingClass.exists_homeomorph_sphere_onePoint
    let χ := e.trans (φ.trans ψ)
    let cj := Complex.conjCLE.toHomeomorph.onePointCongr
    exact ⟨(χ.trans cj).trans χ.symm, fun u => χ.symm u,
      isotopicThrough_one_or_of_homeomorph χ isotopicB_refl_or_conj_onePoint,
      (χ.symm.continuous.comp continuous_coe).continuousOn, fun u _ v _ huv =>
        coe_injective (χ.symm.injective huv), fun u _ => by simp [cj]⟩
  · obtain ⟨q, hq, -⟩ := exists_fold (isGluedDouble_sideEmb hM h)
    have : SimplyConnectedSpace (tetrahedraSpace c) :=
      Canon.simplyConnectedSpace_of_retraction (sideEmb c false) q hq
    have hb : (Canon.manifoldBoundary 2 (tetrahedraSpace c)).Nonempty := by
      rw [← hM.boundary_eq_other]
      by_contra hne
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨i, j, -, -, he⟩ := (isRimPair_iff hM).1 (List.mem_filter.1 hp).2
      obtain ⟨h2, t, ht, het⟩ := Canon.TriangleSurface.mem_edges.1
        (Canon.TriangleSurface.boundary_subset_edges he)
      have hi : Canon.unitVertex i ∈ tetrahedraSpace c := space_listComplex c ▸
        (listComplex c).convexHull_subset_space ((Canon.mem_topFaces _).1 ht).1
          (subset_convexHull ℝ _ (het (Finset.mem_insert_self _ _)))
      exact hne ⟨⟨_, hi⟩, (mem_boundary_iff_mem_edge hM _).2
        ⟨_, he, subset_convexHull ℝ _ (Finset.mem_insert_self _ _)⟩⟩
    obtain ⟨χ⟩ := Canon.nonempty_homeomorph_closedBall_of_simplyConnected hM.toOther hb
    let cj : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
      Complex.conjCLE.toHomeomorph.subtype fun u => by simp
    classical
    let q : ℂ → tetrahedraSpace c := fun u =>
      if hu : u ∈ Metric.closedBall (0 : ℂ) 1 then χ.symm ⟨u, hu⟩ else χ.symm ⟨0, by simp⟩
    have hq : ∀ u (hu : u ∈ Metric.closedBall (0 : ℂ) 1), q u = χ.symm ⟨u, hu⟩ := fun u hu =>
      dif_pos hu
    have hsub := Metric.ball_subset_closedBall (x := (0 : ℂ)) (ε := 1)
    refine ⟨(χ.trans cj).trans χ.symm, q, isotopicThrough_one_or_of_homeomorph χ fun g =>
      isotopicB_refl_or_conj_closedBall g cj fun _ => rfl, ?_, fun u hu v hv huv => ?_,
      fun u hu => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (χ.symm.continuous.comp (continuous_subtype_val.subtype_mk fun u => hsub u.2)).congr
        fun u => (hq _ (hsub u.2)).symm
    · rw [hq u (hsub hu), hq v (hsub hv)] at huv
      exact congrArg Subtype.val (χ.symm.injective huv)
    · have hu' : conj u ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using (Metric.mem_ball.1 hu).le
      rw [hq u (hsub hu), hq _ hu']
      simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
      rfl

/-- A homeomorphism of the sphere that is the conjugation in a disc reverses it. -/
theorem not_isotopicB_refl_of_conj (g : OnePoint ℂ ≃ₜ OnePoint ℂ) {Q : ℂ → OnePoint ℂ}
    (hQc : ContinuousOn Q (Metric.ball 0 1)) (hQi : InjOn Q (Metric.ball 0 1))
    (hg : ∀ u ∈ Metric.ball (0 : ℂ) 1, g (Q u) = Q (conj u)) :
    ¬ g.IsotopicB (Homeomorph.refl _) := by
  obtain ⟨t, ht, htf⟩ : ∃ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧ Q t ≠ ∞ := by
    by_contra hno
    push Not at hno
    have h0 : ((0 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
    have h1 : (((1 : ℝ) / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simp; norm_num
    have := hQi h0 h1 ((hno _ h0).trans (hno _ h1).symm)
    norm_num [Complex.ext_iff] at this
  set S := Metric.ball (0 : ℂ) 1 ∩ Q ⁻¹' {∞}ᶜ
  have hS : IsOpen S := hQc.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  set U := S ∩ conj ⁻¹' S
  have hU : IsOpen U := hS.inter (hS.preimage Complex.continuous_conj)
  have htU : (t : ℂ) ∈ U := ⟨⟨ht, htf⟩, by simpa using ⟨ht, htf⟩⟩
  set φ : ℂ → ℂ := fun u => (Q u).elim 0 id
  have hφ : ∀ u ∈ S, (φ u : OnePoint ℂ) = Q u := fun u hu => by
    obtain ⟨a, ha⟩ := ne_infty_iff_exists.1 (hu.2 : Q u ≠ ∞)
    simp only [φ, ← ha]
    rfl
  have hφc : ContinuousOn φ S := fun u hu =>
    ((Homeomorph.continuousAt_elim_zero hu.2).comp
      (hQc.continuousAt (Metric.isOpen_ball.mem_nhds hu.1))).continuousWithinAt
  have hφi : InjOn φ S := fun a ha b hb hab =>
    hQi ha.1 hb.1 ((hφ a ha).symm.trans ((congrArg _ hab).trans (hφ b hb)))
  have hgt : g (φ t) ≠ ∞ := by
    rw [hφ _ htU.1, hg _ ht, Complex.conj_ofReal]
    exact htf
  obtain ⟨hopen, hkc, hki⟩ := Homeomorph.isOpen_continuousOn_injOn_plane g
  rw [Homeomorph.isotopicB_refl_iff_isOrientationPreservingAt g hgt]
  intro hpres
  have hcj : localSign (conj : ℂ → ℂ) (t : ℂ) = -1 :=
    if_neg (not_isOrientationPreservingAt_conj (g := id) (isOrientationPreservingAt_id (t : ℂ)))
  have key := localSign_comp hU (hφc.mono inter_subset_left) (hφi.mono inter_subset_left) hopen
    hkc hki htU hgt
  rw [localSign_congr (g' := φ ∘ conj) (by
    filter_upwards [hU.mem_nhds htU] with u hu
    simp only [Function.comp_apply, hφ u hu.1, hg u hu.1.1]
    rfl)] at key
  rw [localSign_comp hU Complex.continuous_conj.continuousOn
    ((starRingEnd ℂ).injective.injOn) hS hφc hφi htU (by simpa using htU.2), Complex.conj_ofReal,
    hcj, show localSign (fun w : ℂ => (g w).elim 0 id) (φ t) = 1 from if_pos hpres] at key
  rcases localSign_eq_one_or φ (t : ℂ) with h | h <;> rw [h] at key <;> norm_num at key

/-- **Genus zero.**  Two encoded homeomorphisms are conjugate exactly when the signs of witnesses
agree. -/
theorem isConj_iff_witnessSign (hA : IsWordTest A) (hc : IsListedSurface c)
    (hz : checksDouble A c z = true) (hG : z.1.1 = 0)
    {ef eg : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {f g : tetrahedraSpace c ≃ₜ tetrahedraSpace c} (hf : IsEncodingOf c ef f)
    (hg : IsEncodingOf c eg g) {v w : SignWitness} (hv : checksWitness c ef v = true)
    (hw : checksWitness c eg w = true) :
    IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g) ↔
      witnessSign ef v = witnessSign eg w := by
  have := simplyConnectedSpace_listedDouble hA hc hz hG
  obtain ⟨e, hj⟩ := exists_sphereReading hc
  obtain ⟨Dbl, hDbl, hmk⟩ := exists_double_homeomorph hc
  obtain ⟨ρ, q, htwo, hqc, hqi, hρ⟩ := exists_reflection hc
  let S : (tetrahedraSpace c ≃ₜ tetrahedraSpace c) → (OnePoint ℂ ≃ₜ OnePoint ℂ) := fun k =>
    (e.symm.trans (Dbl k)).trans e
  have hS : ∀ k x, S k (e (sideEmb c false x)) = e (sideEmb c false (k x)) := fun k x => by
    simp [S, hDbl]
  let pos : MappingClassGroup (tetrahedraSpace c) → Prop := fun a =>
    ∃ k, MappingClassGroup.mk k = a ∧ (S k).IsotopicB (Homeomorph.refl _)
  have hpos : ∀ k, pos (MappingClassGroup.mk k) ↔ (S k).IsotopicB (Homeomorph.refl _) := by
    refine fun k => ⟨fun ⟨k', hk', hiso⟩ => ?_, fun h => ⟨k, rfl, h⟩⟩
    obtain ⟨F⟩ := mk_eq_mk_iff_isotopicThrough.1
      (hmk _ _ hk'.symm : (QuotientGroup.mk _ : MappingClassGroup _) = _)
    have hD : (Dbl k).IsotopicB (Dbl k') := ⟨{ F with
      prop' := fun t => by
        obtain ⟨m, -, hm⟩ := F.prop' t
        rw [← hm]
        exact m.isHomeomorph }⟩
    exact (((IsotopicB.refl e.symm).trans_homeomorph hD).trans_homeomorph
      (IsotopicB.refl e)).trans hiso
  have hρneg : ¬ pos (MappingClassGroup.mk ρ) := fun h =>
    not_isotopicB_refl_of_conj (S ρ)
      ((e.continuous.comp (sideEmb c false).continuous).comp_continuousOn hqc)
      (fun a ha b hb hab => hqi ha hb (sideEmb_eq_iff.1 (e.injective hab)).1)
      (fun u hu => by rw [Function.comp_apply, Function.comp_apply, hS, hρ u hu]; rfl)
      ((hpos ρ).1 h)
  have hone : pos 1 := by
    refine ⟨1, rfl, ?_⟩
    have : S 1 = Homeomorph.refl _ := Homeomorph.ext fun p => by
      obtain ⟨k, x, hx⟩ := sideEmb_surjective (e.symm p)
      simp [S, ← hx, hDbl]
      rw [hx, e.apply_symm_apply]
    rw [this]
    exact IsotopicB.refl _
  have hcases : ∀ a : MappingClassGroup (tetrahedraSpace c),
      a = 1 ∨ a = MappingClassGroup.mk ρ := by
    intro a
    obtain ⟨⟨k, -⟩, rfl⟩ := QuotientGroup.mk_surjective a
    exact (htwo k).imp (fun h => mk_eq_mk_iff_isotopicThrough.2 h)
      fun h => mk_eq_mk_iff_isotopicThrough.2 h
  have hconj : ∀ a b : MappingClassGroup (tetrahedraSpace c), IsConj a b ↔ (pos a ↔ pos b) := by
    intro a b
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · exact iff_of_true (IsConj.refl _) Iff.rfl
    · refine iff_of_false (fun h => hρneg ?_) fun h => hρneg (h.1 hone)
      rwa [isConj_one_right.1 h]
    · refine iff_of_false (fun h => hρneg ?_) fun h => hρneg (h.2 hone)
      rwa [isConj_one_left.1 h]
    · exact iff_of_true (IsConj.refl _) Iff.rfl
  rw [hconj, hpos, hpos, isotopicB_refl_iff_witnessSign hj hf hv _ (hS f),
    isotopicB_refl_iff_witnessSign hj hg hw _ (hS g)]
  exact Bool.coe_iff_coe

end NormalSurfaces.Conjugacy
