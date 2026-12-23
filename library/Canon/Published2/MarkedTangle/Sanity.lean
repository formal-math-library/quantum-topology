import Canon.Published2.MarkedTangle
import Canon.Skein.BoundaryTangle.Sanity
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# Tests for the isotopy of `P`-tangles

* It is an equivalence relation, and its classes are the isotopy classes that span the skein module
  of `P`-tangles.  In a Hausdorff surface one smooth family of `P`-tangles is enough.
* Without marked points it is the isotopy of framed links.
* A change of heights is an isotopy, and it may move the end points along their vertical lines.
* The end points stay over the same marked points, and only the empty tangle is isotopic to the
  empty one.
* In the half-plane with three marked points an arc which joins the first two is not isotopic to one
  which joins the last two, although an isotopy with free end points would slide one to the other.
-/

namespace Published2.MarkedTangleSanity

open Set Skein MarkedTangle
open scoped Manifold ContDiff

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {P : Set S} {T T' : Skein.MarkedTangle I P}

/-- Isotopy is an equivalence relation. -/
theorem isIsotopic_equivalence : Equivalence (IsIsotopic (I := I) (P := P)) :=
  Relation.EqvGen.is_equivalence _

/-- Two `P`-tangles are isotopic exactly when they have the same isotopy class. -/
theorem isIsotopic_iff_class_eq : IsIsotopic T T' ↔
    (Quot.mk _ T : StatedTangle.Class I P Unit) = Quot.mk _ T' :=
  Quot.eq.symm

/-- **One smooth family is enough** in a Hausdorff surface: there is no need of a chain. -/
theorem isIsotopic_iff_isotopicB [T2Space S] : IsIsotopic T T' ↔ T.IsotopicB T' :=
  KRel.isotopicB_equivalence.eqvGen_iff

/-- **The end points stay over the same marked points.** -/
theorem image_fst_ends_eq [T1Space S] (hP : P.Finite) (h : IsIsotopic T T') :
    Prod.fst '' (T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) =
      Prod.fst '' (T'.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) := by
  have hP' : IsTotallyDisconnected P := fun t ht htc => by
    by_contra hn
    exact IsPreconnected.infinite_of_nontrivial htc (not_subsingleton_iff.1 hn) (hP.subset ht)
  simp only [← BoundaryTangleSanity.markedTangle_ends_eq_inter_boundary]
  induction h with
  | rel x y h => exact BoundaryTangleSanity.IsotopicB.image_fst_ends_eq hP' h ()
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Isotopic `P`-tangles are empty together. -/
theorem eq_empty_iff (h : IsIsotopic T T') : T.1.1 = ∅ ↔ T'.1.1 = ∅ :=
  BoundaryTangleSanity.bands_eq_empty_iff_of_class_eq (isIsotopic_iff_class_eq.1 h)

/-- **A change of heights is an isotopy.** -/
theorem isIsotopic_of_heights {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t)
    (hT : T'.1.1 = Prod.map id h '' T.1.1) : IsIsotopic T T' := by
  refine .rel _ _ (BoundaryTangleSanity.isotopic_of_push hh hd (Prod.ext hT (funext fun _ => ?_)))
  change T'.1.2 () = Prod.map id h '' T.1.2 ()
  rw [BoundaryTangleSanity.markedTangle_ends_eq_inter_boundary,
    BoundaryTangleSanity.markedTangle_ends_eq_inter_boundary, hT]
  have hb : ∀ q : S × ℝ, Prod.map id h q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun q => by
    rw [TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff]
    rfl
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    exact ⟨q, ⟨hq, (hb q).1 hp⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hp⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, (hb q).2 hp⟩

/-- **Framed links.** Without marked points isotopy is the isotopy of framed links. -/
theorem isIsotopic_iff_framedLink_isotopicB [T2Space S] {T T' : Skein.MarkedTangle I (∅ : Set S)}
    {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hK : (K : Set (S × ℝ)) = T.1.1)
    (hK' : (K' : Set (S × ℝ)) = T'.1.1) : IsIsotopic T T' ↔ K.IsotopicB K' := by
  constructor
  · intro h
    rw [isIsotopic_iff_isotopicB] at h
    obtain ⟨n, m, c, a, σ, hs, ht, e, e'⟩ := h
    have hm : m = 0 := by
      by_contra hm
      exact ((ht 0 ⟨le_rfl, zero_le_one⟩).2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (Or.inl rfl) 0
        ⟨by norm_num, by norm_num⟩).1
    subst hm
    exact (show K.BandIsotopic K' from ⟨n, c, hs.1, fun u hu => (ht u hu).1.1,
      hK.trans ((congrArg Prod.fst e).trans (bandSystemSet_fin_zero_right _ _)),
      hK'.trans ((congrArg Prod.fst e').trans (bandSystemSet_fin_zero_right _ _))⟩).isotopic
  · intro h
    induction h generalizing T T' with
    | rel K K' h =>
      obtain ⟨n, F, hF, hb, e, e'⟩ := h
      refine .rel _ _ ⟨n, 0, F, fun _ j => j.elim0, fun j => j.elim0, ⟨hF, fun j => j.elim0⟩,
        fun u hu => isTangleParam_of_isBandFamily (hb u hu) _, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
      · exact hK.symm.trans (e.trans (bandSystemSet_fin_zero_right _ _).symm)
      · exact funext fun l => (BoundaryTangleSanity.ends_eq_empty_of_locus_eq_empty T l).trans
          (bandEnds_fin_zero _ _ l).symm
      · exact hK'.symm.trans (e'.trans (bandSystemSet_fin_zero_right _ _).symm)
      · exact funext fun l => (BoundaryTangleSanity.ends_eq_empty_of_locus_eq_empty T' l).trans
          (bandEnds_fin_zero _ _ l).symm
    | refl K =>
      rw [BoundaryTangleSanity.markedTangle_eq_of_bands_eq (hK.symm.trans hK')]
      exact .refl _
    | symm _ _ _ ih => exact (ih hK' hK).symm
    | trans K₁ K₂ K₃ _ _ ih₁ ih₂ =>
      obtain ⟨U, hU, -⟩ := BoundaryTangleSanity.exists_markedTangle_bands_eq_framedLink (P := ∅) K₂
      exact (ih₁ hK hU.symm).trans _ _ _ (ih₂ hU.symm hK')

end General

section HalfPlane

open HalfPlaneBand

/-- The half-turn over the arc `t ↦ (t (1 - t), t + d)`, which leaves the boundary point `(0, d)`
around the height `k` and reaches `(0, d + 1)` around the height `k - 2`, is a `P`-tangle when both
points are marked. -/
theorem exists_halfTurn {P : Set (EuclideanHalfSpace 2)} (d k : ℝ) (h₀ : pt 0 d ∈ P)
    (h₁ : pt 0 (d + 1) ∈ P) :
    ∃ T : Skein.MarkedTangle (𝓡∂ 2) P, T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1,
      q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t + d ∧ |q.2 - (k - 2 * t)| ≤ 1 / 2} := by
  have hd : deriv (fun t : ℝ => t + d) (1 / 2) ≠ 0 := by
    simp
  have h := isTangleParam_arch (g := fun t : ℝ => t + d) (h₀ := k) (h₁ := k - 2) (by fun_prop) hd
    one_half_pos (by norm_num) (fun t ht t' ht' e => Or.inl (by
      simpa using ((arch_eq_iff ht ht').1 e).2)) (fun i : Fin 0 => i.elim0)
  have ha : ∀ t ∈ ({0, 1} : Set ℝ), arch (fun t : ℝ => t + d) t ∈ P := by
    rintro t (rfl | rfl)
    · rwa [← (eq_arch_iff _ ⟨le_rfl, zero_le_one⟩ (pt 0 d)).2
        ⟨by simp [pt_val_zero], by simp [pt_val_one]⟩]
    · rwa [← (eq_arch_iff _ ⟨zero_le_one, le_rfl⟩ (pt 0 (d + 1))).2
        ⟨by simp [pt_val_zero], by simp [pt_val_one, add_comm]⟩]
  have h' : IsTangleParam (𝓡∂ 2) P (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch fun t : ℝ => t + d) (fun t => k + (k - 2 - k) * t)
        (1 / 2)) := by
    refine ⟨h.1, fun j t ht s hs => ⟨ha t ht, rfl⟩, h.2.2.1, fun p hp q hq hpb hqb hc he => ?_⟩
    refine h.2.2.2 p hp q hq hpb hqb ?_ he
    rw [isPreconnected_boundary_halfPlane.connectedComponentIn
      (TangleStack.mem_boundary_prod_real_iff.1 hpb),
      isPreconnected_boundary_halfPlane.connectedComponentIn
      (TangleStack.mem_boundary_prod_real_iff.1 hqb)]
  refine ⟨arcTangle h' () (), ?_⟩
  rw [arcTangle_bands, image_verticalBand_bandRect _ _ one_half_pos]
  ext q
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [eq_arch_iff _ ht, and_assoc, show k + (k - 2 - k) * t = k - 2 * t by ring]

/-- **The end points cannot slide along the boundary.**  In the half-plane with the marked points
`(0, 0)`, `(0, 1)` and `(0, 2)`, the half-turn from the first to the second and its translate from
the second to the third are not isotopic. -/
theorem exists_not_isIsotopic : ∃ T T' : Skein.MarkedTangle (𝓡∂ 2) {pt 0 0, pt 0 1, pt 0 2},
    T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t ∧
      |q.2 - (2 - 2 * t)| ≤ 1 / 2} ∧
    T'.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t + 1 ∧
      |q.2 - (2 - 2 * t)| ≤ 1 / 2} ∧ ¬ IsIsotopic T T' := by
  obtain ⟨T, hT⟩ := exists_halfTurn (P := {pt 0 0, pt 0 1, pt 0 2}) 0 2 (by simp) (by simp)
  obtain ⟨T', hT'⟩ := exists_halfTurn (P := {pt 0 0, pt 0 1, pt 0 2}) 1 2 (by simp)
    (by norm_num)
  simp only [add_zero] at hT
  refine ⟨T, T', hT, hT', fun h => ?_⟩
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  have e := image_fst_ends_eq (Set.toFinite _) h
  have h0 : pt 0 0 ∈ Prod.fst '' (T.1.1 ∩
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) := by
    refine ⟨(pt 0 0, 2), ⟨?_, TangleStack.mem_boundary_prod_real_iff.2
      (pt_mem_boundary_iff.2 le_rfl)⟩, rfl⟩
    rw [hT]
    exact ⟨0, by simp, by simp [pt_val_zero], by simp [pt_val_one], by norm_num⟩
  rw [e, hT'] at h0
  obtain ⟨q, ⟨⟨t, ht, -, h1, -⟩, -⟩, hq⟩ := h0
  rw [hq, pt_val_one] at h1
  linarith [ht.1]

/-- **End points may slide along their vertical lines.**  In the half-plane with the marked points
`(0, 0)`, `(0, 1)` and `(0, 2)` there are two isotopic tangles with different end points. -/
theorem exists_isIsotopic_ends_ne :
    ∃ T T' : Skein.MarkedTangle (𝓡∂ 2) {pt 0 0, pt 0 1, pt 0 2}, IsIsotopic T T' ∧
      T.1.1 ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ≠
        T'.1.1 ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
  obtain ⟨T, hT⟩ := exists_halfTurn (P := {pt 0 0, pt 0 1, pt 0 2}) 0 2 (by simp) (by simp)
  obtain ⟨T', hT'⟩ := exists_halfTurn (P := {pt 0 0, pt 0 1, pt 0 2}) 0 3 (by simp) (by simp)
  refine ⟨T, T', isIsotopic_of_heights (h := fun t => t + 1) (by fun_prop) (by simp) ?_,
    fun e => ?_⟩
  · rw [BoundaryTangleSanity.image_prodMap_add, hT, hT']
    ext q
    refine exists_congr fun t => ?_
    change _ ↔ _ ∧ _ ∧ _ ∧ |q.2 - 1 - (2 - 2 * t)| ≤ 1 / 2
    rw [show q.2 - 1 - (2 - 2 * t) = q.2 - (3 - 2 * t) by ring]
  · have h0 : (pt 0 0, (3 / 2 : ℝ)) ∈ T.1.1 ∩
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
      refine ⟨?_, TangleStack.mem_boundary_prod_real_iff.2 (pt_mem_boundary_iff.2 le_rfl)⟩
      rw [hT]
      exact ⟨0, by simp, by simp [pt_val_zero], by simp [pt_val_one], by norm_num⟩
    rw [e, hT'] at h0
    obtain ⟨⟨t, ht, -, h1, h2⟩, -⟩ := h0
    rw [pt_val_one, add_zero] at h1
    subst h1
    norm_num at h2

end HalfPlane

end

end Published2.MarkedTangleSanity
