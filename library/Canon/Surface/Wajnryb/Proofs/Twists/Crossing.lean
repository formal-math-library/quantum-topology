/-
Curves crossing once are isotopic to smooth curves crossing once transversely.
-/
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Bridge.Proofs.Surface.CutSystem.SingleCrossing
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Lemmas.Surface.TwistTransvection.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.TransverseIsotopy

/-!
# Smooth representatives of two curves crossing once

Two simple closed curves of a closed oriented surface which cross once, smooth or not, are
isotopic, each by its own isotopy, to smooth curves which meet transversely in one point: smooth
and transverse curves are brought to the intersection number of the classes, which is at most
one, and it is not zero since the dual map of an annulus about the first curve has odd degree
along the second.

## Main results

* `Surface.exists_isTransverse_of_crossOnce`
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A diffeomorphism isotopic to the identity moves every set by an isotopy with compact
support. -/
theorem isotopicWithCompactSupport_image_of_isIsotopicToIdIn {h : F → F} {U : Set F}
    (hh : Canon.IsIsotopicToIdIn (𝓡 2) U h) (K : Set F) :
    IsotopicWithCompactSupport K (h '' K) := by
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hh
  have hc : Continuous fun p : I × F => (Φ (p.1 : ℝ)).toHomeomorph p.2 :=
    hΦ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact IsotopicWithCompactSupport.of_family (fun t => (Φ (t : ℝ)).toHomeomorph) hc
    (Homeomorph.ext h0) isCompact_univ (fun _ y hy => absurd trivial hy) K

/-- A simple closed curve crossing once a smooth curve cannot be isotoped off a curve isotopic to
that curve. -/
theorem not_disjoint_of_crossOnce (o : Manifold.Orientation (𝓡 2) F)
    (a₀ : Canon.SimpleClosedCurve (𝓡 2) F) {d : Set F} (hd : IsSimpleClosedCurve d)
    (h : CrossOnce a₀.range d) {a b : Set F} (ha : IsotopicWithCompactSupport a a₀.range)
    (hb : IsotopicWithCompactSupport d b) : ¬ Disjoint a b := by
  intro hab
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨H, hH, hH0, -, hH1⟩ := ha
  obtain ⟨K, hK, hK0, -, hK1⟩ :=
    hb.trans (IsotopicWithCompactSupport.of_family H hH hH0 isCompact_univ
      (fun _ y hy => absurd trivial hy) b)
  obtain ⟨e, he, hcore, hp⟩ := a₀.exists_band o.toOther Canon.Skein.Torus.planeOrientation
  obtain ⟨ψ, e', f, hemb, hsm, hor, -, hc, -⟩ :=
    exists_isDehnTwist_of_band o (P := (∅ : Set F)) he hp (disjoint_empty _)
  rw [show (range fun t : ℝ => e (t, 0)) = a₀.range from congrArg range (funext hcore)] at hc
  set k : C(Circle × Icc (0 : ℝ) 1, F) := ⟨e', hsm.continuous⟩
  have hkcore : range (core k) = a₀.range := by
    rw [← hc]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      exact ⟨z, congrArg e' (Prod.ext rfl (Subtype.ext ht.symm))⟩
  have hbij := AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨D, hD, hDo⟩ := exists_dualMap hemb hsm hbij
  obtain ⟨η, hη, rfl⟩ := hd
  have hodd := odd_degree_dualMap (e := k) hemb hsm hbij hD hDo ⟨η, hη.continuous⟩ hη.injective
    (by rw [hkcore]; exact h.symm)
  have hzero := degree_dualMap_eq_zero (e := k) hD hDo
    ⟨fun z => K 1 (η z), (K 1).continuous.comp hη.continuous⟩
    (by
      rw [hkcore]
      show Disjoint a₀.range (range (K 1 ∘ η))
      rw [range_comp, hK1, ← hH1]
      exact (disjoint_image_iff (H 1).injective).2 hab)
  refine Int.not_even_iff_odd.2 hodd ?_
  rw [Circle.degree_eq_of_homotopic (g := D.comp ⟨fun z => K 1 (η z),
    (K 1).continuous.comp hη.continuous⟩) ⟨{
      toFun := fun p => D (K p.1 (η p.2))
      continuous_toFun := D.continuous.comp (hK.comp (continuous_fst.prodMk
        (hη.continuous.comp continuous_snd)))
      map_zero_left := fun z => by simp [hK0]
      map_one_left := fun z => rfl }⟩, hzero]
  exact Even.zero

/-- Two simple closed curves crossing once are isotopic to smooth curves meeting transversely in
one point. -/
theorem exists_isTransverse_of_crossOnce [ConnectedSpace F] (o : Manifold.Orientation (𝓡 2) F)
    {c d : Set F} (hc : IsSimpleClosedCurve c) (hd : IsSimpleClosedCurve d) (h : CrossOnce c d) :
    ∃ a b : Canon.SimpleClosedCurve (𝓡 2) F, a.IsTransverse b ∧ (a.range ∩ b.range).ncard = 1 ∧
      IsotopicWithCompactSupport c a.range ∧ IsotopicWithCompactSupport d b.range := by
  obtain ⟨a₀, G, hG, hG0, -, hG1⟩ :=
    exists_isotopy_image_eq_smooth isClosed_empty hc (disjoint_empty c)
  have hiso := fun K : Set F => IsotopicWithCompactSupport.of_family G hG hG0 isCompact_univ
    (fun _ y hy => absurd trivial hy) K
  have hd₁ : IsSimpleClosedCurve (G 1 '' d) := hd.image (G 1).isEmbedding
  have h₁ : CrossOnce a₀.range (G 1 '' d) := hG1 ▸ (crossOnce_image_homeomorph (G 1)).2 h
  obtain ⟨b₀, G', hG', hG'0, -, hG'1⟩ :=
    exists_isotopy_image_eq_smooth isClosed_empty hd₁ (disjoint_empty _)
  obtain ⟨φ, hφ, ht⟩ := Canon.exists_isIsotopicToIdIn_isTransverse o.toOther (fun _ : Unit => a₀)
    (fun _ : Fin 1 => b₀) (fun i j hij => absurd (Subsingleton.elim i j) hij) isOpen_univ
    fun _ => subset_univ _
  set b := b₀.mapDiffeomorph φ with hbdef
  have hdb : IsotopicWithCompactSupport (G 1 '' d) b.range := by
    refine (IsotopicWithCompactSupport.of_family G' hG' hG'0 isCompact_univ
      (fun _ y hy => absurd trivial hy) _).trans ?_
    rw [hG'1, hbdef, Canon.SimpleClosedCurve.range_mapDiffeomorph]
    exact isotopicWithCompactSupport_image_of_isIsotopicToIdIn hφ _
  have hna : IsPreconnected a₀.rangeᶜ := isPreconnected_compl_of_crossOnce
    (fun x => let ⟨Φ, hx⟩ := Canon.exists_complexChart x; ⟨Φ.toOpenPartialHomeomorph, hx⟩)
    (Canon.SimpleClosedCurve.isSimpleClosedCurve_range a₀) hd₁ h₁
  obtain ⟨a, -, hcl, -, hab, hle⟩ := Canon.exists_curveClass_eq_ncard_le o.toOther isOpen_univ
    (subset_univ b.range) a₀ (subset_univ _) (ht () 0) hna
  have ha : IsotopicWithCompactSupport a.range a₀.range := CurveClass.mk_eq_mk_iff.1 hcl
  refine ⟨a, b, hab, le_antisymm ?_ ?_, (hG1 ▸ hiso c).trans ha.symm, (hiso d).trans hdb⟩
  · have h1 : a₀.curveClass.intersection b.curveClass ≤ 1 :=
      (geometricIntersection_le_encard_inter (IsotopicWithCompactSupport.refl _) hdb.symm).trans
        h₁.encard_inter.le
    exact_mod_cast hle.trans h1
  · by_contra hlt
    refine not_disjoint_of_crossOnce o a₀ hd₁ h₁ ha hdb (disjoint_iff_inter_eq_empty.2 ?_)
    exact (ncard_eq_zero (Canon.finite_inter_range o.toOther hab)).1 (by omega)

end Surface
