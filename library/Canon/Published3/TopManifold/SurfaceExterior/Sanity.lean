/-
Tests for tubular neighbourhoods and exteriors of surfaces.
-/
import Canon.Knot.Exterior
import Canon.Lemmas.Surface.RegularNeighbourhood
import Canon.Published3.TopManifold.SliceDiscExterior
import Canon.Published3.TopManifold.SurfaceExterior
import Canon.Published3.TopManifold.SurfaceExterior.Witnesses.SolidKleinBottle

/-!
# Exteriors of surfaces: tests

Surfaces with a product neighbourhood, knots in the 3-sphere, slice discs and the core of a solid
Klein bottle, whose normal bundle is not trivial.  An exterior is closed, and it is a deformation
retract of the complement of the surface.
-/

namespace Published3.SurfaceExteriorSanity

open Set Topology ComplexConjugate

variable {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]

/-! ### Tubular neighbourhoods -/

section Atlas

variable {K : Set X} {V : K → TopologicalSpace.Opens K} {e : ∀ k, ℂ × V k → X}

/-- Property. The charts agree about the distance from the surface. -/
theorem norm_eq_of_eq (h : IsTubularAtlas V e) {k l : K} {p : ℂ × V k} {q : ℂ × V l}
    (hpq : e k p = e l q) : ‖p.1‖ = ‖q.1‖ := by
  obtain ⟨A, hA⟩ := h.exists_isometry k l _ _ (h.eq_of_eq k l p q hpq)
  rw [← A.norm_map, ← show A p.1 = q.1 from
    congrArg Prod.fst ((h.isOpenEmbedding l).injective ((hA p.1).symm.trans hpq))]

/-- Property. The points of the surface are the centres of the planes. -/
theorem mem_iff (h : IsTubularAtlas V e) (k : K) (p : ℂ × V k) : e k p ∈ K ↔ p.1 = 0 := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have h0 := h.apply_zero ⟨_, hp⟩ ⟨_, h.mem ⟨_, hp⟩⟩
    rw [← norm_eq_zero, norm_eq_of_eq h h0.symm, norm_zero]
  · obtain ⟨z, v⟩ := p
    obtain rfl : z = 0 := hp
    exact h.apply_zero k v ▸ v.1.2

end Atlas

/-! ### Exteriors -/

/-- Property. For a surface that is given by an embedding `s : B → X`, charts over open subsets of
`B` are enough. -/
theorem isSurfaceExterior_of_isEmbedding {B : Type*} [TopologicalSpace B] [CompactSpace B]
    {s : B → X} (hs : IsEmbedding s) {V : B → TopologicalSpace.Opens B} {e : ∀ b, ℂ × V b → X}
    (mem : ∀ b, b ∈ V b) (he : ∀ b, IsOpenEmbedding (e b)) (h0 : ∀ b v, e b (0, v) = s v)
    (heq : ∀ b c (p : ℂ × V b) (q : ℂ × V c), e b p = e c q → p.2.1 = q.2.1)
    (hA : ∀ b c (v : V b) (w : V c), v.1 = w.1 → ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z, e b (z, v) = e c (A z, w)) :
    IsSurfaceExterior (range s) (⋃ b, e b '' {q | ‖q.1‖ < 1})ᶜ := by
  let h : range s ≃ₜ B := hs.toHomeomorph.symm
  refine ⟨isCompact_range hs.continuous, fun k => (V (h k)).comap ⟨h, h.continuous⟩,
    fun k q => e (h k) (q.1, ⟨h q.2.1, q.2.2⟩), ⟨fun k => mem _, fun k => ?_, fun k v => ?_,
    fun k l p q hpq => h.injective (heq _ _ _ _ hpq),
    fun k l v w hvw => hA _ _ ⟨h v.1, v.2⟩ ⟨h w.1, w.2⟩ (congrArg h hvw)⟩, ?_⟩
  · exact (he _).comp ((Homeomorph.refl ℂ).prodCongr
      (h.subtype fun _ => Iff.rfl)).isOpenEmbedding
  · exact (h0 _ _).trans (congrArg Subtype.val (h.symm_apply_apply v.1))
  · congr 1
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨b, ⟨z, v⟩, hz, rfl⟩
      obtain ⟨k, rfl⟩ := h.surjective b
      obtain ⟨v, hv⟩ := v
      obtain ⟨v, rfl⟩ := h.surjective v
      exact ⟨k, (z, ⟨v, hv⟩), hz, rfl⟩
    · rintro ⟨k, ⟨z, v⟩, hz, rfl⟩
      exact ⟨h k, _, hz, rfl⟩

/-- Example. If a compact surface `F × 0` has a product neighbourhood `F × ℂ` in `X`, the complement
of `F × {|w| < 1}` is an exterior of it. -/
theorem isSurfaceExterior_of_isOpenEmbedding [CompactSpace F] {ν : F × ℂ → X}
    (hν : IsOpenEmbedding ν) :
    IsSurfaceExterior (ν '' {p | p.2 = 0}) (ν '' {p | ‖p.2‖ < 1})ᶜ := by
  convert isSurfaceExterior_of_isEmbedding (hν.isEmbedding.comp (isEmbedding_prodMkLeft 0))
    (V := fun _ => ⊤) (e := fun _ q => ν (q.2, q.1)) (fun _ => trivial)
    (fun _ => hν.comp (((Homeomorph.prodComm _ _).trans
      ((Homeomorph.Set.univ F).prodCongr (Homeomorph.refl ℂ))).isOpenEmbedding)) (fun _ _ => rfl)
    (fun _ _ p q hpq => congrArg Prod.fst (hν.injective hpq))
    (fun _ _ v w hvw => ⟨.refl ℝ ℂ, fun z => by rw [hvw]; rfl⟩) using 1
  · ext x
    constructor
    · rintro ⟨⟨u, w⟩, rfl, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(u, 0), rfl, rfl⟩
  · congr 1
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨u, w⟩, hw, rfl⟩
      exact ⟨u, (w, ⟨u, trivial⟩), hw, rfl⟩
    · rintro ⟨-, ⟨w, v⟩, hw, rfl⟩
      exact ⟨_, hw, rfl⟩

/-- Link. An exterior of a knot in the 3-sphere is one in this sense. -/
theorem isSurfaceExterior_of_isExterior {K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Knot.IsExterior K E) : IsSurfaceExterior K E := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  exact isSurfaceExterior_of_isOpenEmbedding hν

/-- Link. An exterior of a slice disc in a 4-manifold is one in this sense. -/
theorem isSurfaceExterior_of_isSliceDiscExterior {D W : Set X} (h : IsSliceDiscExterior D W) :
    IsSurfaceExterior D W := by
  obtain ⟨ν, hν, rfl, rfl⟩ := h
  let e := Complex.orthonormalBasisOneI.repr
  let φ := (Homeomorph.refl (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).prodCongr
    e.toHomeomorph
  have key {P : ℂ → Prop} {Q : EuclideanSpace ℝ (Fin 2) → Prop} (h : ∀ z, P z ↔ Q (e z)) :
      (ν ∘ φ) '' {p | P p.2} = ν '' {p | Q p.2} := by
    ext x
    constructor
    · rintro ⟨⟨u, z⟩, hz, rfl⟩
      exact ⟨(u, e z), (h z).1 hz, rfl⟩
    · rintro ⟨⟨u, v⟩, hv, rfl⟩
      exact ⟨(u, e.symm v), (h _).2 (by simpa using hv), by simp [φ]⟩
  have h := isSurfaceExterior_of_isOpenEmbedding (hν.comp φ.isOpenEmbedding)
  rwa [key (P := (· = 0)) (Q := (· = 0)) (by simp),
    key (P := (‖·‖ < 1)) (Q := (‖·‖ < 1)) (by simp)] at h

/-- Property. An exterior is closed. -/
theorem isClosed_of_isSurfaceExterior {K W : Set X} (h : IsSurfaceExterior K W) : IsClosed W := by
  obtain ⟨-, V, e, he, rfl⟩ := h
  exact (isOpen_iUnion fun k => (he.isOpenEmbedding k).isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl

/-- Property. An exterior does not meet the surface. -/
theorem disjoint_of_isSurfaceExterior {K W : Set X} (h : IsSurfaceExterior K W) : Disjoint K W := by
  obtain ⟨-, V, e, he, rfl⟩ := h
  refine disjoint_compl_right_iff_subset.2 fun k hk => mem_iUnion.2
    ⟨⟨k, hk⟩, (0, ⟨_, he.mem _⟩), ?_, he.apply_zero _ _⟩
  simp

/-- Non-example. The complement of a surface that is not empty is too large to be an exterior of
it. -/
theorem not_isSurfaceExterior_compl {K : Set X} (hK : K.Nonempty) : ¬ IsSurfaceExterior K Kᶜ := by
  rintro ⟨-, V, e, he, hW⟩
  obtain ⟨k, hk⟩ := hK
  have h1 := (compl_injective hW).superset (mem_iUnion.2
    ⟨⟨k, hk⟩, (1 / 2, ⟨_, he.mem _⟩), by norm_num [mem_ofPred_eq], rfl⟩)
  rw [mem_iff he] at h1
  norm_num at h1

/-! ### A normal bundle that is not trivial -/

/-- Example. The core circle of the solid Klein bottle has the exterior `|w|² + t² ≥ 1`.  Its bundle
of planes has no frame, by `exists_linearDependent`. -/
theorem isSurfaceExterior_solidKleinBottle :
    IsSurfaceExterior {x : solidKleinBottle | x.1.2 = 0}
      {x | 1 ≤ ‖x.1.2.1‖ ^ 2 + x.1.2.2 ^ 2} := by
  have ha (k : Circle) : ∃ a : ℂ, a + k * conj a ≠ 0 := by
    by_contra! h
    have h1 : (k : ℂ) = -1 := by linear_combination (by simpa using h 1 : 1 + (k : ℂ) = 0)
    have h2 := h Complex.I
    rw [h1, Complex.conj_I] at h2
    norm_num [Complex.ext_iff] at h2
  choose a ha using ha
  let s : Circle → solidKleinBottle := fun u => ⟨(u, 0), by simp [solidKleinBottle]⟩
  have hs : IsEmbedding s :=
    Function.LeftInverse.isEmbedding (f := fun x => x.1.1) (fun _ => rfl) (by fun_prop)
      (by fun_prop)
  have ho (k : Circle) : IsOpen {u : Circle | a k + u * conj (a k) ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  convert isSurfaceExterior_of_isEmbedding hs (V := fun k => ⟨_, ho k⟩)
    (e := fun k q => (kleinChart (a k) q).1) ha
    (fun k => ((ho k).preimage (by fun_prop : Continuous fun x : solidKleinBottle => x.1.1)
      ).isOpenEmbedding_subtypeVal.comp (kleinChart (a k)).isOpenEmbedding)
    (fun k v => Subtype.ext (Prod.ext rfl (Prod.ext (by simp [kleinChart, s]) rfl)))
    (fun k l p q hpq => congrArg (fun x => x.1.1) hpq)
    (by rintro k l ⟨u, hk⟩ ⟨-, hl⟩ rfl; exact exists_isometry_kleinChart hk hl) using 1
  · ext x
    exact ⟨fun hx => ⟨x.1.1, Subtype.ext (Prod.ext rfl hx.symm)⟩, by rintro ⟨u, rfl⟩; rfl⟩
  · rw [← compl_inj_iff, compl_compl]
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨q, hq⟩ := (kleinChart _).surjective ⟨x, ha x.1.1⟩
      have h := norm_sq_kleinChart _ q
      rw [hq] at h
      exact ⟨x.1.1, q, (sq_lt_one_iff₀ (norm_nonneg _)).1 (h ▸ hx), congrArg Subtype.val hq⟩
    · rintro ⟨k, q, hq, rfl⟩
      rw [norm_sq_kleinChart, sq_lt_one_iff₀ (norm_nonneg _)]
      exact hq

/-! ### The exterior as a deformation retract -/

section Retract

variable {K : Set X} {V : K → TopologicalSpace.Opens K} {e : ∀ k, ℂ × V k → X}

/-- The closed disc bundle of a compact surface is compact. -/
theorem isCompact_discBundle [T2Space X] (hK : IsCompact K) (h : IsTubularAtlas V e) :
    IsCompact (⋃ k, e k '' {q | ‖q.1‖ ≤ 1}) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  choose C hC hk hV using fun k : K => exists_compact_subset (V k).isOpen (h.mem k)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun k => interior (C k))
    (fun _ => isOpen_interior) fun k _ => mem_iUnion.2 ⟨k, hk k⟩
  have hE : ⋃ k, e k '' {q | ‖q.1‖ ≤ 1} =
      ⋃ k ∈ t, e k '' (Metric.closedBall 0 1 ×ˢ (Subtype.val ⁻¹' C k)) := by
    refine Subset.antisymm (iUnion_subset fun l => ?_) (iUnion₂_subset fun k _ => ?_)
    · rintro _ ⟨⟨z, v⟩, hz, rfl⟩
      obtain ⟨k, hkt, hv⟩ := mem_iUnion₂.1 (ht (mem_univ v.1))
      have hvC := interior_subset hv
      obtain ⟨A, hA⟩ := h.exists_isometry l k v ⟨v.1, hV k hvC⟩ rfl
      refine mem_iUnion₂.2 ⟨k, hkt, (A z, ⟨v.1, hV k hvC⟩), ⟨?_, hvC⟩, (hA z).symm⟩
      simpa using hz
    · refine (image_mono fun q hq => ?_).trans (subset_iUnion_of_subset k Subset.rfl)
      simpa using hq.1
  rw [hE]
  refine t.finite_toSet.isCompact_biUnion fun k _ =>
    IsCompact.image ?_ (h.isOpenEmbedding k).continuous
  refine (isCompact_closedBall 0 1).prod ?_
  rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun x hx => ⟨⟨x, hV k hx⟩, rfl⟩]
  exact hC k

/-- The charts agree about multiples. -/
theorem apply_mul_eq (h : IsTubularAtlas V e) {k l : K} {p : ℂ × V k} {q : ℂ × V l}
    (hpq : e k p = e l q) (c : ℝ) : e k (c * p.1, p.2) = e l (c * q.1, q.2) := by
  obtain ⟨A, hA⟩ := h.exists_isometry k l _ _ (h.eq_of_eq k l p q hpq)
  rw [hA, ← show A p.1 = q.1 from
    congrArg Prod.fst ((h.isOpenEmbedding l).injective ((hA p.1).symm.trans hpq)),
    ← Complex.real_smul, ← Complex.real_smul, A.map_smul]

/-- The factor by which a vector of length `r` is stretched at the time `t`, when the punctured unit
disc is pushed to its boundary. -/
noncomputable def stretch (t r : ℝ) : ℝ := max 1 (1 - t + t / r)

/-- Vectors of length at least one are not stretched. -/
theorem stretch_eq_one {t r : ℝ} (ht : 0 ≤ t) (hr : 1 ≤ r) : stretch t r = 1 :=
  max_eq_left (by linarith [div_le_self ht hr])

open Classical in
/-- The points of the planes, pushed away from the surface. -/
noncomputable def push (e : ∀ k, ℂ × V k → X) (q : ℝ × X) : X :=
  if h : ∃ (k : K) (p : ℂ × V k), e k p = q.2 then
    e h.choose (stretch q.1 ‖h.choose_spec.choose.1‖ * h.choose_spec.choose.1,
      h.choose_spec.choose.2)
  else q.2

/-- The points are pushed along the rays of the planes. -/
theorem push_apply (h : IsTubularAtlas V e) (t : ℝ) (k : K) (p : ℂ × V k) :
    push e (t, e k p) = e k (stretch t ‖p.1‖ * p.1, p.2) := by
  have hx : ∃ (l : K) (q : ℂ × V l), e l q = e k p := ⟨k, p, rfl⟩
  rw [push, dif_pos hx, norm_eq_of_eq h hx.choose_spec.choose_spec]
  exact apply_mul_eq h hx.choose_spec.choose_spec _

/-- Outside the planes nothing moves. -/
theorem push_of_forall_ne {x : X} (hx : ∀ k p, e k p ≠ x) (t : ℝ) : push e (t, x) = x :=
  dif_neg fun ⟨k, p, h⟩ => hx k p h

/-- Outside the open unit discs nothing moves. -/
theorem push_eq_self (h : IsTubularAtlas V e) {x : X} (hx : x ∉ ⋃ k, e k '' {q | ‖q.1‖ < 1}) {t : ℝ}
    (ht : 0 ≤ t) : push e (t, x) = x := by
  by_cases hN : ∃ k p, e k p = x
  · obtain ⟨k, p, rfl⟩ := hN
    have hp : 1 ≤ ‖p.1‖ := not_lt.1 fun hp => hx (mem_iUnion.2 ⟨k, p, hp, rfl⟩)
    rw [push_apply h, stretch_eq_one ht hp, Complex.ofReal_one, one_mul]
  · push Not at hN
    exact push_of_forall_ne hN t

/-- Property. An exterior of a surface is a deformation retract of the complement. -/
theorem isDeformationRetract_of_isSurfaceExterior [T2Space X] {K W : Set X}
    (h : IsSurfaceExterior K W) : IsDeformationRetract (Subtype.val ⁻¹' W : Set ↥Kᶜ) := by
  obtain ⟨hK, V, e, he, rfl⟩ := h
  have hsub : ⋃ k, e k '' {q | ‖q.1‖ < 1} ⊆ ⋃ k, e k '' {q | ‖q.1‖ ≤ 1} :=
    iUnion_mono fun k => image_mono fun q (hq : ‖q.1‖ < 1) => hq.le
  refine Surface.NeighbourhoodExamples.isDeformationRetract_of_deformation (push e) ?_
    (fun t ht x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    fun t ht x _ hx => push_eq_self he hx ht.1
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    by_cases hxD : x ∈ ⋃ k, e k '' {q | ‖q.1‖ ≤ 1}
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hxD
      have hp0 : p.1 ≠ 0 := fun h0 => hx ((mem_iff he k p).2 h0)
      have hi : IsOpenEmbedding (Prod.map id (e k) : ℝ × ℂ × V k → ℝ × X) :=
        .prodMap .id (he.isOpenEmbedding k)
      refine (hi.continuousAt_iff.1 (?_ : ContinuousAt _ (t, p))).continuousWithinAt
      rw [show push e ∘ Prod.map id (e k) = fun q => e k (stretch q.1 ‖q.2.1‖ * q.2.1, q.2.2) from
        funext fun q => push_apply he _ _ _]
      refine (he.isOpenEmbedding k).continuous.continuousAt.comp ?_
      unfold stretch
      fun_prop (disch := simpa using hp0)
    · have hc := (isCompact_discBundle hK he).isClosed.isOpen_compl.mem_nhds hxD
      refine continuousWithinAt_snd.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuous_snd.continuousAt hc)]
          with q hq hqD
        exact push_eq_self he (fun h => hqD (hsub h)) hq.1.1
      · exact push_eq_self he (fun h => hxD (hsub h)) ht.1
  · by_cases hN : ∃ k p, e k p = x
    · obtain ⟨k, p, rfl⟩ := hN
      rw [mem_compl_iff, mem_iff he] at hx
      rw [push_apply he, mem_compl_iff, mem_iff he, mul_eq_zero, Complex.ofReal_eq_zero]
      exact not_or.2 ⟨(one_pos.trans_le (le_max_left _ _)).ne', hx⟩
    · push Not at hN
      exact (push_of_forall_ne hN t).symm ▸ hx
  · by_cases hN : ∃ k p, e k p = x
    · obtain ⟨k, p, rfl⟩ := hN
      rw [push_apply he, stretch, sub_zero, zero_div, add_zero, max_self, Complex.ofReal_one,
        one_mul]
    · push Not at hN
      exact push_of_forall_ne hN 0
  · by_cases hN : ∃ k p, e k p = x
    · obtain ⟨k, p, rfl⟩ := hN
      rw [mem_compl_iff, mem_iff he] at hx
      rintro h
      obtain ⟨l, q, hq, hqp⟩ := mem_iUnion.1 h
      rw [push_apply he] at hqp
      have h1 := norm_eq_of_eq he hqp
      have h2 : 1 / ‖p.1‖ ≤ stretch 1 ‖p.1‖ := by simp [stretch]
      rw [div_le_iff₀ (norm_pos_iff.2 hx)] at h2
      rw [norm_mul, Complex.norm_real] at h1
      exact absurd hq (not_lt.2 (h2.trans (by rw [h1]; gcongr; exact Real.le_norm_self _)))
    · push Not at hN
      rw [push_of_forall_ne hN]
      rintro h
      obtain ⟨l, q, -, hq⟩ := mem_iUnion.1 h
      exact hN l q hq

end Retract

end Published3.SurfaceExteriorSanity
