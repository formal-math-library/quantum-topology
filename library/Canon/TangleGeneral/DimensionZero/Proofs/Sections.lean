import Canon.TangleGeneral.DimensionZero.Proofs.Sections.Lift
import Canon.Lemmas.Tangle.Higher.Configuration

/-!
# A tangle of dimension zero is a finite set of sections

A simplex of the tangles of dimension zero is the same as its intervals and a finite set of
pairwise disjoint smooth sections that stay in the box and avoid the intervals; the framing is
unique.  Whether a section lies above an interval does not depend on the parameter.

## Main definitions

* `TangleGeneral.DimensionZero.sections`: the sections of a tangle of dimension zero.
* `TangleGeneral.DimensionZero.ofSections`: the tangle with given intervals and sections.

## Main results

* `TangleGeneral.DimensionZero.mem_iff_exists_sections`: the points are those of the sections.
* `TangleGeneral.DimensionZero.eq_of_sections_eq`: intervals and sections determine the tangle.
* `TangleGeneral.DimensionZero.sections_spatial`: restriction along a map of simplices.
-/

open Set Filter Topology HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionZero

variable {k l m : ℕ} {K : Fin (k + 0) → ℕ}

/-- The sections of a tangle of dimension zero: those whose points all lie in it. -/
def sections (σ : TangSimplex 0 k 0 K l) : Finset (ExtCurve (k + 0) l) :=
  (finite_liesIn σ.toPBordSimplex).toFinset

/-- A section of a tangle is one that lies in it. -/
@[simp]
theorem mem_sections {σ : TangSimplex 0 k 0 K l} {p : ExtCurve (k + 0) l} :
    p ∈ sections σ ↔ p.LiesIn σ.M :=
  Set.Finite.mem_toFinset _

/-- The points of a tangle of dimension zero are the points of its sections. -/
theorem mem_iff_exists_sections {σ : TangSimplex 0 k 0 K l} {x : Total 0 (k + 0) l} :
    x ∈ σ.M ↔ ∃ p ∈ sections σ, x.2.1 = p.toFun x.2.2 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨p, ⟨hp, hpx⟩, -⟩ := existsUnique_liesIn σ.toPBordSimplex hx
    exact ⟨p, mem_sections.2 hp, (congrArg (fun y : Total 0 (k + 0) l ↦ y.2.1) hpx).symm⟩
  · rintro ⟨p, hp, hpx⟩
    exact ExtCurve.point_eq hpx ▸ mem_sections.1 hp _

variable {σ τ : TangSimplex 0 k 0 K l}

/-- A section of a tangle stays in its box. -/
theorem mem_boxFamily_of_mem_sections {p : ExtCurve (k + 0) l} (hp : p ∈ sections σ)
    (s : ExtSimplex l) : (p.toFun s, s) ∈ boxFamily σ.I :=
  σ.subset_box _ (mem_sections.1 hp s)

/-- Two sections of a tangle that meet are equal. -/
theorem eq_of_meet {p q : ExtCurve (k + 0) l} (hp : p ∈ sections σ) (hq : q ∈ sections σ)
    {s : ExtSimplex l} (e : p.toFun s = q.toFun s) : p = q :=
  liesIn_eq σ.toPBordSimplex (mem_sections.1 hp) (mem_sections.1 hq) e

/-- The sections of a tangle avoid its intervals. -/
theorem lt_or_lt {p : ExtCurve (k + 0) l} (hp : p ∈ sections σ) (i : Fin (k + 0))
    (j : Fin (K i + 1)) (s : ExtSimplex l) :
    p.toFun s i < (σ.I i).a j s ∨ (σ.I i).b j s < p.toFun s i := by
  have := σ.not_mem_interval i i.2 j (mem_sections.1 hp s)
  rwa [not_and_or, not_le, not_le] at this

/-- A section of a tangle lies above the first interval. -/
theorem b_zero_lt {p : ExtCurve (k + 0) l} (hp : p ∈ sections σ) (i : Fin (k + 0))
    (s : ExtSimplex l) : (σ.I i).b 0 s < p.toFun s i :=
  (lt_or_lt hp i 0 s).resolve_left (mem_boxFamily_of_mem_sections hp s i).1.not_gt

/-- A section of a tangle lies below the last interval. -/
theorem lt_a_last {p : ExtCurve (k + 0) l} (hp : p ∈ sections σ) (i : Fin (k + 0))
    (s : ExtSimplex l) : p.toFun s i < (σ.I i).a (Fin.last (K i)) s :=
  (lt_or_lt hp i _ s).resolve_right (mem_boxFamily_of_mem_sections hp s i).2.not_gt

/-- Whether a section lies above an interval does not depend on the parameter. -/
theorem b_lt_iff {p : ExtCurve (k + 0) l} (hp : p ∈ sections σ) (i : Fin (k + 0))
    (j : Fin (K i + 1)) (s s' : ExtSimplex l) :
    (σ.I i).b j s < p.toFun s i ↔ (σ.I i).b j s' < p.toFun s' i := by
  have := ExtSimplex.preconnectedSpace l
  have hc : Continuous fun s ↦ p.toFun s i := (continuous_apply i).comp p.continuous
  have h : IsClopen {s | (σ.I i).b j s < p.toFun s i} := by
    refine ⟨?_, isOpen_lt ((σ.I i).continuous_b j) hc⟩
    have e : {s | (σ.I i).b j s < p.toFun s i} = {s | (σ.I i).a j s ≤ p.toFun s i} := by
      ext s
      exact ⟨fun hs ↦ (((σ.I i).lt j s).trans hs).le,
        fun hs ↦ (lt_or_lt hp i j s).resolve_left hs.not_gt⟩
    rw [e]
    exact isClosed_le ((σ.I i).continuous_a j) hc
  rcases isClopen_iff.1 h with e | e <;>
    simp only [Set.ext_iff, mem_ofPred_eq, mem_empty_iff_false, mem_univ, iff_false,
      iff_true] at e
  · exact iff_of_false (e s) (e s')
  · exact iff_of_true (e s) (e s')

/-- A tangle of dimension zero is determined by its intervals and its sections. -/
theorem eq_of_sections_eq (hI : σ.I = τ.I) (hT : sections σ = sections τ) : σ = τ := by
  refine TangSimplex.eq_of_toPBordSimplex_eq (PBordSimplex.ext hI ?_)
  ext x
  rw [mem_iff_exists_sections, mem_iff_exists_sections, hT]

section OfSections

variable (T : Finset (ExtCurve (k + 0) l))

/-- The union of the graphs of a set of sections. -/
def graphs : Set (Total 0 (k + 0) l) :=
  {x | ∃ p ∈ T, x.2.1 = p.toFun x.2.2}

/-- The union of the graphs of finitely many sections is closed. -/
theorem isClosed_graphs : IsClosed (graphs T) := by
  have h : graphs T = ⋃ p ∈ T, {x : Total 0 (k + 0) l | x.2.1 = p.toFun x.2.2} := by
    ext x
    simp [graphs]
  rw [h]
  exact isClosed_biUnion_finset fun p _ ↦ isClosed_eq (continuous_fst.comp continuous_snd)
    (p.continuous.comp (continuous_snd.comp continuous_snd))

variable {T}

/-- Away from the other sections the union of the graphs is the graph of one of them. -/
theorem toAmbient_graphs_inter {p : ExtCurve (k + 0) l} (hp : p ∈ T)
    (P : ExtCurve (k + 0) l → (Fin (l + 1) → ℝ) → Fin (k + 0) → ℝ)
    (hPf : ∀ q (s : ExtSimplex l), P q s.1 = q.toFun s) :
    Total.toAmbient '' graphs T ∩
        ⋂ q ∈ (T : Set (ExtCurve (k + 0) l)) \ {p}, {z | z.2.1 ≠ P q z.2.2} =
      {z : Ambient 0 (k + 0) l | ∑ j, z.2.2 j = 1 ∧ z.2.1 = P p z.2.2} ∩
        ⋂ q ∈ (T : Set (ExtCurve (k + 0) l)) \ {p}, {z | z.2.1 ≠ P q z.2.2} := by
  ext z
  constructor
  · rintro ⟨⟨y, ⟨q, hq, hyq⟩, rfl⟩, hzW⟩
    refine ⟨?_, hzW⟩
    obtain rfl : q = p := by
      by_contra hne
      exact mem_iInter₂.1 hzW q ⟨hq, hne⟩ (hyq.trans (hPf q y.2.2).symm)
    exact ⟨y.2.2.2, hyq.trans (hPf q y.2.2).symm⟩
  · rintro ⟨⟨h0, h1⟩, hzW⟩
    exact ⟨⟨(0, z.2.1, ⟨z.2.2, h0⟩), ⟨p, hp, h1.trans (hPf p ⟨z.2.2, h0⟩)⟩,
      Prod.ext (Subsingleton.elim _ _) rfl⟩, hzW⟩

/-- The graph of a smooth section over the hyperplane of the simplex is cut out by smooth
functions, with the derivative of the section. -/
theorem exists_graphCut {P : (Fin (l + 1) → ℝ) → Fin (k + 0) → ℝ} (hP : ContDiff ℝ ∞ P)
    (z₀ : Ambient 0 (k + 0) l) :
    ∃ G : Ambient 0 (k + 0) l → Fin (k + 0 + 1) → ℝ, ContDiff ℝ ∞ G ∧
      G ⁻¹' {0} = {z | ∑ j, z.2.2 j = 1 ∧ z.2.1 = P z.2.2} ∧
      ∀ v, fderiv ℝ G z₀ v = Fin.cons (∑ j, v.2.2 j) (v.2.1 - fderiv ℝ P z₀.2.2 v.2.2) := by
  let total : Ambient 0 (k + 0) l →L[ℝ] ℝ :=
    (∑ j, ContinuousLinearMap.proj (φ := fun _ ↦ ℝ) j).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have htotal : ∀ v : Ambient 0 (k + 0) l, total v = ∑ j, v.2.2 j := fun v ↦ by simp [total]
  let G : Ambient 0 (k + 0) l → Fin (k + 0 + 1) → ℝ :=
    fun z ↦ Fin.cons (total z - 1) (z.2.1 - P z.2.2)
  let L : Ambient 0 (k + 0) l →L[ℝ] Fin (k + 0) → ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) -
      (fderiv ℝ P z₀.2.2).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hd : HasFDerivAt G (total.finCons L) z₀ :=
    HasFDerivAt.finCons (total.hasFDerivAt.sub_const 1)
      (((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt.sub
          ((hP.differentiable (by simp) z₀.2.2).hasFDerivAt.comp z₀
            ((ContinuousLinearMap.snd ℝ _ _).comp
              (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt))
  refine ⟨G, contDiff_pi.2 fun j ↦ ?_, ?_, fun v ↦ ?_⟩
  · induction j using Fin.cases with
    | zero => simpa [G] using total.contDiff.sub contDiff_const
    | succ i =>
      simpa [G] using ((contDiff_apply ℝ ℝ i).comp contDiff_snd.fst).sub
        ((contDiff_pi.1 hP i).comp contDiff_snd.snd)
  · ext z
    simp [G, htotal, funext_iff, Fin.forall_fin_succ, sub_eq_zero]
  · rw [hd.fderiv, ← htotal]
    rfl

/-- Near each of its points a union of disjoint graphs is the graph of one section, which is
submersive over the simplex. -/
theorem isSubmersiveOnAt_graphs
    (hdisj : ∀ p ∈ T, ∀ q ∈ T, ∀ s, p.toFun s = q.toFun s → p = q)
    {x : Total 0 (k + 0) l} (hx : x ∈ graphs T) :
    IsSubmersiveOnAt (0 + l) (Total.toAmbient '' graphs T) (simplexProj 0 (k + 0) l)
      (simplexDirection l) x.toAmbient := by
  obtain ⟨p, hp, hxp⟩ := hx
  choose E hE hEf using fun (q : ExtCurve (k + 0) l) (i : Fin (k + 0)) ↦ q.isSmooth_apply i
  let P : ExtCurve (k + 0) l → (Fin (l + 1) → ℝ) → Fin (k + 0) → ℝ := fun q v i ↦ E q i v
  have hP : ∀ q, ContDiff ℝ ∞ (P q) := fun q ↦ contDiff_pi.2 (hE q)
  have hPf : ∀ q (s : ExtSimplex l), P q s.1 = q.toFun s := fun q s ↦ funext fun i ↦ hEf q i s
  obtain ⟨G, hG, hG₀, happly⟩ := exists_graphCut (hP p) x.toAmbient
  replace happly : ∀ v, fderiv ℝ G x.toAmbient v =
      Fin.cons (∑ j, v.2.2 j) (v.2.1 - fderiv ℝ (P p) x.2.2.1 v.2.2) := happly
  let W : Set (Ambient 0 (k + 0) l) :=
    ⋂ q ∈ (T : Set (ExtCurve (k + 0) l)) \ {p}, {z | z.2.1 ≠ P q z.2.2}
  have hW : IsOpen W := T.finite_toSet.sdiff.isOpen_biInter fun q _ ↦
    isOpen_ne_fun (continuous_fst.comp continuous_snd)
      ((hP q).continuous.comp (continuous_snd.comp continuous_snd))
  have hxW : x.toAmbient ∈ W := by
    simp only [W, mem_iInter, mem_ofPred_eq]
    rintro q ⟨hq, hqp⟩ h
    exact hqp (hdisj q hq p hp x.2.2 ((hPf q x.2.2).symm.trans (h.symm.trans hxp)))
  have hMW : Total.toAmbient '' graphs T ∩ W = G ⁻¹' {0} ∩ W := by
    rw [toAmbient_graphs_inter hp P hPf, hG₀]
  refine ⟨⟨x, ⟨p, hp, hxp⟩, rfl⟩, k + 0 + 1, G, by rw [finrank_ambient]; omega,
    ⟨hG, fun y ↦ ?_, W, hW, hxW, hMW⟩, fun v hv ↦ ?_, fun h hh ↦ ?_⟩
  · refine ⟨(0, Fin.tail y + fderiv ℝ (P p) x.2.2.1 (Pi.single 0 (y 0)), Pi.single 0 (y 0)), ?_⟩
    rw [happly]
    simp
  · rw [happly] at hv
    exact (mem_simplexDirection v.2.2).2 (by simpa using congrFun hv 0)
  · refine ⟨(0, fderiv ℝ (P p) x.2.2.1 h, h), ?_, rfl⟩
    rw [happly, (mem_simplexDirection h).1 hh]
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp

/-- The identity of the space in which the fibres live. -/
abbrev fibreId : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)) →L[ℝ]
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)) :=
  ContinuousLinearMap.id ℝ _

/-- Near each of its points a fibre of finitely many graphs is that point. -/
theorem exists_isOpen_fibre_graphs (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))) (hv : v ∈ fibre (graphs T) s) :
    ∃ U, IsOpen U ∧ v ∈ U ∧ fibre (graphs T) s ∩ U = {w | fibreId w = v} ∩ U := by
  have hfin : (fibre (graphs T) s).Finite :=
    (T.finite_toSet.image fun p ↦
      (WithLp.toLp 2 (Sum.elim 0 (p.toFun s)) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))).subset
      fun w ⟨p, hp, hw⟩ ↦ ⟨p, hp, by
        ext (a | b)
        · exact a.elim0
        · exact (congrFun hw b).symm⟩
  refine ⟨(fibre (graphs T) s \ {v})ᶜ, (hfin.sdiff).isClosed.isOpen_compl, fun h ↦ h.2 rfl, ?_⟩
  ext w
  constructor
  · exact fun ⟨hw, hwU⟩ ↦ ⟨by by_contra hne; exact hwU ⟨hw, hne⟩, hwU⟩
  · rintro ⟨rfl : w = v, hwU⟩
    exact ⟨hv, hwU⟩

variable (I : ∀ i, IntSimplex (K i) l) (hbox : ∀ p ∈ T, ∀ s, (p.toFun s, s) ∈ boxFamily I)
  (havoid : ∀ p ∈ T, ∀ i j s, p.toFun s i < (I i).a j s ∨ (I i).b j s < p.toFun s i)
  (hdisj : ∀ p ∈ T, ∀ q ∈ T, ∀ s, p.toFun s = q.toFun s → p = q)

/-- The tangle of dimension zero with given intervals and given disjoint sections, which stay in
the box and avoid the intervals, with its only framing. -/
def ofSections : TangSimplex 0 k 0 K l where
  I := I
  M := graphs T
  subset_box := fun x ⟨p, hp, hx⟩ ↦ by
    rw [show x.2 = (p.toFun x.2.2, x.2.2) from Prod.ext hx rfl]
    exact hbox p hp x.2.2
  isBounded := (Set.toFinite _).isBounded
  isClosed x hx _ := (isClosed_graphs T).closure_subset hx
  proper Q _ hQc := by
    refine ((Set.toFinite (univ : Set (Fin 0 → ℝ))).isCompact.prod hQc).of_isClosed_subset
      ((isClosed_graphs T).inter (hQc.isClosed.preimage continuous_snd))
      fun x hx ↦ ⟨trivial, hx.2⟩
  submersion x hx := isSubmersiveOnAt_graphs hdisj hx
  cut_submersive i j x hx h₁ h₂ := by
    obtain ⟨p, hp, hx⟩ := hx
    rcases havoid p hp i j x.2.2 with h | h
    · exact absurd (hx ▸ h₁) h.not_ge
    · exact absurd (hx ▸ h₂) h.not_ge
  framing s := Framing.ofEuclidean
    (fun v hv ↦ by
      obtain ⟨U, hU, hvU, hMU⟩ := exists_isOpen_fibre_graphs s v hv
      obtain ⟨F, hF, -⟩ := exists_isLocalEquation_of_linear (c := 0 + k) (by simp)
        fibreId Function.surjective_id _ hU hMU hvU
      exact ⟨F, hF⟩)
    (fun _ _ ↦ basePoint 0 k 0) continuous_const
    (fun v ↦ by
      obtain ⟨U, hU, hvU, hMU⟩ := exists_isOpen_fibre_graphs s v.1 v.2
      rw [tangentSpace_eq_ker_of_linear fibreId Function.surjective_id _ hU hMU hvU v.2]
      refine (Submodule.range_starProjection _).trans ?_
      simp only [ContinuousLinearMap.coe_id, LinearMap.ker_id, Submodule.bot_orthogonal_eq_top]
      exact eq_top_iff.2 fun w _ j ↦ j.elim0)
    fun _ ↦ Submodule.range_starProjection _
  continuous_framing := continuous_const

/-- The tangle with given sections has these sections. -/
theorem sections_ofSections : sections (ofSections I hbox havoid hdisj) = T := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ mem_sections.2 fun s ↦ ⟨p, hp, rfl⟩⟩
  obtain ⟨q, hq, e⟩ := mem_sections.1 hp (ExtSimplex.vertex 0)
  have hq' : q ∈ sections (ofSections I hbox havoid hdisj) :=
    mem_sections.2 fun s ↦ ⟨q, hq, rfl⟩
  exact eq_of_meet hp hq' e ▸ hq

end OfSections

open scoped Classical in
/-- The sections of a restriction along a map of simplices are the restricted sections. -/
theorem sections_spatial (σ : TangSimplex 0 k 0 K l) (f : Fin (m + 1) → Fin (l + 1)) :
    sections (σ.spatial f) = (sections σ).image (ExtCurve.spatial f) := by
  have hmem : ∀ {p : ExtCurve (k + 0) l}, p ∈ sections σ →
      p.spatial f ∈ sections (σ.spatial f) := fun {p} hp ↦
    mem_sections.2 fun s ↦ mem_sections.1 hp (ExtSimplex.map f s)
  ext q
  refine ⟨fun hq ↦ Finset.mem_image.2 ?_, fun hq ↦ ?_⟩
  · have h : Total.map f (q.point (ExtSimplex.vertex 0)) ∈ σ.M :=
      mem_sections.1 hq (ExtSimplex.vertex 0)
    obtain ⟨p, hp, e⟩ := mem_iff_exists_sections.1 h
    exact ⟨p, hp, eq_of_meet (hmem hp) hq e.symm⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact hmem hp

end TangleGeneral.DimensionZero
