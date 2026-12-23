import Canon.Published5.CassonIntersection
import Canon.Casson.Heegaard.Sanity
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold3.ProjectiveSplitting
import Canon.Lemmas.Published5.CassonConventions
import Canon.Lemmas.Published5.CassonCrossing
import Canon.Lemmas.Published5.Coincidence.Generic
import Canon.Lemmas.Published5.Coincidence.Isotopy
import Canon.Lemmas.Published5.PerfectLocus
import Canon.Lemmas.Published5.ProperRestriction

/-!
# Tests for Casson's intersection number of a Heegaard splitting
-/

namespace Published5.Casson.Sanity

open Module
open scoped Manifold ContDiff
open FarTopology.SkeinFloer.Splitting
open _root_.Casson (IsCassonOrientation)
open _root_.Casson.HeegaardSanity (PieceOrientation SurfaceOrientation)

section Restriction

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M} {x₀ : M}

/-- Property: representations of the first piece restrict to the surface: there is exactly one
restriction map from `R*(H₁)` to `R*(Σ)`. -/
theorem existsUnique_isRestriction_left (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) :
    ∃! r : Locus H₁ hx₀.1 → Locus (H₁ ∩ H₂) hx₀, IsRestriction Set.inter_subset_left hx₀ r := by
  obtain ⟨r, hr⟩ := SU2Rep.exists_isRestriction_of_surjective
    (surjective_map_surface_fst hs ⟨x₀, hx₀⟩)
  refine ⟨r, hr, fun r' hr' => funext fun c => Subtype.ext ?_⟩
  exact (SU2Rep.RepSpace.existsUnique_isRestriction _ c.1).unique (hr' c) (hr c)

/-- Property: representations of the second piece restrict to the surface: there is exactly one
restriction map from `R*(H₂)` to `R*(Σ)`. -/
theorem existsUnique_isRestriction_right (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) :
    ∃! r : Locus H₂ hx₀.2 → Locus (H₁ ∩ H₂) hx₀, IsRestriction Set.inter_subset_right hx₀ r := by
  obtain ⟨r, hr⟩ := SU2Rep.exists_isRestriction_of_surjective
    (surjective_map_surface_snd hs ⟨x₀, hx₀⟩)
  refine ⟨r, hr, fun r' hr' => funext fun c => Subtype.ext ?_⟩
  exact (SU2Rep.RepSpace.existsUnique_isRestriction _ c.1).unique (hr' c) (hr c)

/-- Property: the restriction maps of both pieces are injective, because the group of the surface
maps onto the groups of the pieces. -/
theorem injective_of_isRestriction (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) {r₁ : Locus H₁ hx₀.1 → Locus (H₁ ∩ H₂) hx₀}
    {r₂ : Locus H₂ hx₀.2 → Locus (H₁ ∩ H₂) hx₀}
    (h₁ : IsRestriction Set.inter_subset_left hx₀ r₁)
    (h₂ : IsRestriction Set.inter_subset_right hx₀ r₂) :
    Function.Injective r₁ ∧ Function.Injective r₂ := by
  refine ⟨fun c c' h => Subtype.ext ?_, fun c c' h => Subtype.ext ?_⟩
  · exact (h₁ c).eq_of_surjective
      (surjective_map_surface_fst hs ⟨x₀, hx₀⟩) (h ▸ h₁ c')
  · exact (h₂ c).eq_of_surjective
      (surjective_map_surface_snd hs ⟨x₀, hx₀⟩) (h ▸ h₂ c')

/-- Property: the images of `R*(H₁)` and `R*(H₂)` in `R*(Σ)` meet in the restrictions of the
irreducible representations of the fundamental group of `M`. -/
theorem mem_range_inter_range_iff (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) {r₁ : Locus H₁ hx₀.1 → Locus (H₁ ∩ H₂) hx₀}
    {r₂ : Locus H₂ hx₀.2 → Locus (H₁ ∩ H₂) hx₀}
    (h₁ : IsRestriction Set.inter_subset_left hx₀ r₁)
    (h₂ : IsRestriction Set.inter_subset_right hx₀ r₂) (q : Locus (H₁ ∩ H₂) hx₀) :
    q ∈ Set.range r₁ ∩ Set.range r₂ ↔
      ∃ c ∈ SU2Rep.irreducibleLocus (FundamentalGroup M x₀), SU2Rep.RepSpace.IsRestriction
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀⟩) c q.1 :=
  hs.mem_range_restriction_iff h₁ h₂ q

/-- Property: for an integral homology sphere the images of `R*(H₁)` and `R*(H₂)` meet in a compact
set. -/
theorem isCompact_range_inter_range [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hx₀ : x₀ ∈ H₁ ∩ H₂)
    {r₁ : Locus H₁ hx₀.1 → Locus (H₁ ∩ H₂) hx₀} {r₂ : Locus H₂ hx₀.2 → Locus (H₁ ∩ H₂) hx₀}
    (h₁ : IsRestriction Set.inter_subset_left hx₀ r₁)
    (h₂ : IsRestriction Set.inter_subset_right hx₀ r₂) :
    IsCompact (Set.range r₁ ∩ Set.range r₂) := by
  have hπ := InstantonFloer.Closed.commutator_eq_top_of_isIntegralHomologySphere hM x₀
  obtain ⟨-, -, hc, -, hcc, -⟩ := hM
  have := ChartedSpace.fundamentalGroup_fg (EuclideanSpace ℝ (Fin 3)) M x₀
  obtain ⟨r, hr⟩ := SU2Rep.exists_isRestriction_of_surjective (surjective_map_surface hs ⟨x₀, hx₀⟩)
  have : CompactSpace (SU2Rep.irreducibleLocus (FundamentalGroup M x₀)) :=
    isCompact_iff_compactSpace.1 (isCompact_irreducibleLocus_of_perfect hπ)
  convert isCompact_range (SU2Rep.continuous_of_isRestriction hr)
  ext q
  rw [hs.mem_range_restriction_iff h₁ h₂ q]
  constructor
  · rintro ⟨c, hc, hq⟩
    exact ⟨⟨c, hc⟩, Subtype.ext
      ((SU2Rep.RepSpace.existsUnique_isRestriction _ c).unique (hr ⟨c, hc⟩) hq)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c.1, c.2, hr c⟩

end Restriction

section Sum

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

omit [FiniteDimensional ℝ EN] in
/-- Property: for two injective maps the intersection number is a sum over the common points of
their images. -/
theorem intersectionNumber_eq_sum_of_injective (oA : Manifold.Orientation IA A)
    (oB : Manifold.Orientation IB B) (oN : Manifold.Orientation IN N) {f : A → N} {g : B → N}
    (hf : Function.Injective f) (hg : Function.Injective g) {s : Finset N}
    (hs : (s : Set N) = Set.range f ∩ Set.range g) {ε : N → ℤ}
    (hε : ∀ a b, f a = g b → Manifold.intersectionSign oA oB oN f g a b = ε (g b)) :
    Manifold.intersectionNumber oA oB oN f g = ∑ q ∈ s, ε q := by
  let i : {p : A × B // f p.1 = g p.2} → N := fun p => g p.1.2
  have hi : Function.Injective i := fun p p' h => Subtype.ext
    (Prod.ext (hf (p.2.trans (h.trans p'.2.symm))) (hg h))
  have hr : (s : Set N) = Set.range i := by
    rw [hs]
    ext q
    constructor
    · rintro ⟨⟨a, ha⟩, b, rfl⟩
      exact ⟨⟨(a, b), ha⟩, rfl⟩
    · rintro ⟨⟨⟨a, b⟩, h⟩, rfl⟩
      exact ⟨⟨a, h⟩, b, rfl⟩
  rw [← finsum_mem_coe_finset, hr, finsum_mem_range hi, Manifold.intersectionNumber]
  trans ∑ᶠ p : {p : A × B // f p.1 = g p.2}, Manifold.intersectionSign oA oB oN f g p.1.1 p.1.2
  · rw [finsum_subtype_eq_finsum_cond (fun p : A × B => f p.1 = g p.2)
      (f := fun p : A × B => Manifold.intersectionSign oA oB oN f g p.1 p.2)]
    refine finsum_congr fun p => ?_
    by_cases hp : f p.1 = g p.2
    · simp [hp]
    · simp [hp, Manifold.intersectionSign_of_ne hp]
  · exact finsum_congr fun p => hε _ _ p.2

end Sum

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ} {H₁ H₂ : Set M} {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂} {o : Manifold.Orientation (𝓡 3) M}
  {hs : Manifold3.IsHeegaardSplitting g H₁ H₂}

section Sign

variable {φ : Locus (H₁ ∩ H₂) hx₀ → Locus (H₁ ∩ H₂) hx₀} {q : Locus (H₁ ∩ H₂) hx₀} {ε : ℤ}

/-- Property: a local sign is `1` or `-1`. -/
theorem eq_one_or_of_hasLocalSign (h : HasLocalSign o hs hx₀ φ q ε) : ε = 1 ∨ ε = -1 := by
  have t₁ := hs.hasTraceCharts_fst hx₀.1
  have t₂ := hs.hasTraceCharts_snd hx₀.2
  have tS := hs.hasTraceCharts_inter hx₀
  obtain ⟨o₁, o₂, oS, r₁, r₂, x₁, x₂, -, -, -, -, -, rfl, hε⟩ := h
  rcases Manifold.intersectionSign_mem o₁ o₂ oS (φ ∘ r₁) r₂ x₁ x₂ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hε h).elim

/-- Property: only an integral homology sphere has local signs. -/
theorem isIntegralHomologySphere_of_hasLocalSign (h : HasLocalSign o hs hx₀ φ q ε) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨o₁, o₂, oS, r₁, r₂, x₁, x₂, h, -⟩ := h
  exact h.1

end Sign

section Number

variable {n n' : ℤ}

/-- Property: at most one integer is the intersection number.  It depends neither on the isotopy
that makes the two images transverse nor on the choice of the orientations. -/
theorem eq_of_hasIntersectionNumber (h : HasIntersectionNumber o hs hx₀ n)
    (h' : HasIntersectionNumber o hs hx₀ n') : n = n' := by
  have := hs.hasTraceCharts_fst hx₀.1
  have := hs.hasTraceCharts_snd hx₀.2
  have := hs.hasTraceCharts_inter hx₀
  have := SU2Rep.t2Space_repSpace (Γ := FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)
  have := SU2Rep.t2Space_repSpace (Γ := FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)
  have := SU2Rep.t2Space_repSpace (Γ := FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)
  obtain ⟨o₁, o₂, oS, r₁, r₂, ψ, hc, h₁, h₂, hψ, ht, hf, rfl⟩ := h
  obtain ⟨o₁', o₂', oS', r₁', r₂', ψ', hc', h₁', h₂', hψ', ht', -, rfl⟩ := h'
  obtain rfl := (existsUnique_isRestriction_left hs hx₀).unique h₁ h₁'
  obtain rfl := (existsUnique_isRestriction_right hs hx₀).unique h₂ h₂'
  obtain ⟨i₁, i₂⟩ := injective_of_isRestriction hs hx₀ h₁ h₂
  rw [_root_.Casson.HeegaardSanity.IsCassonOrientation.intersectionNumber_eq hc hc']
  refine intersectionNumber_eq_of_isotopies (by simp only [finrank_euclideanSpace_fin]; omega)
    hψ hψ' (SU2Rep.contMDiff_of_isRestriction h₁) (SU2Rep.contMDiff_of_isRestriction h₂)
    (isProperMap_of_isRestriction (surjective_map_surface_fst hs ⟨x₀, hx₀⟩) h₁)
    (isProperMap_of_isRestriction (surjective_map_surface_snd hs ⟨x₀, hx₀⟩) h₂) ?_ ht ht'
  have hm : Set.MapsTo (fun p => r₂ p.2) {p : _ × _ | ψ 1 (r₁ p.1) = r₂ p.2}
      (Set.range (ψ 1 ∘ r₁) ∩ Set.range r₂) := fun p hp => ⟨⟨p.1, hp⟩, p.2, rfl⟩
  refine (Set.Finite.of_injOn hm (fun p hp p' hp' he => ?_) hf).isCompact
  have e : r₂ p.2 = r₂ p'.2 := he
  exact Prod.ext (i₁ ((ψ 1).injective (hp.trans (e.trans hp'.symm)))) (i₂ e)

/-- Property: the intersection number is the integer that qualifies, as soon as there is one. -/
theorem intersectionNumber_eq (h : HasIntersectionNumber o hs hx₀ n) :
    intersectionNumber o hs hx₀ = n := by
  have hu : ∃! n, HasIntersectionNumber o hs hx₀ n :=
    ⟨n, h, fun _ h' => eq_of_hasIntersectionNumber h' h⟩
  rw [intersectionNumber, dif_pos hu]
  exact eq_of_hasIntersectionNumber hu.choose_spec.1 h

/-- Property: only an integral homology sphere has an intersection number. -/
theorem isIntegralHomologySphere_of_hasIntersectionNumber (h : HasIntersectionNumber o hs hx₀ n) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨o₁, o₂, oS, r₁, r₂, ψ, h, -⟩ := h
  exact h.1

end Number

variable
  [t₁ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
  [t₂ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
  [tS : SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)]
  {o₁ : PieceOrientation g H₁ x₀ hx₀.1} {o₂ : PieceOrientation g H₂ x₀ hx₀.2}
  {oS : SurfaceOrientation g (H₁ ∩ H₂) x₀ hx₀}
  {r₁ : Locus H₁ hx₀.1 → Locus (H₁ ∩ H₂) hx₀} {r₂ : Locus H₂ hx₀.2 → Locus (H₁ ∩ H₂) hx₀}
  {φ : Locus (H₁ ∩ H₂) hx₀ → Locus (H₁ ∩ H₂) hx₀} {q : Locus (H₁ ∩ H₂) hx₀} {ε : ℤ}

/-- Property: the local sign may be computed with any orientations that follow Casson's
conventions. -/
theorem hasLocalSign_iff (hφ : Function.Injective φ)
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS)
    (h₁ : IsRestriction Set.inter_subset_left hx₀ r₁)
    (h₂ : IsRestriction Set.inter_subset_right hx₀ r₂) {c₁ : Locus H₁ hx₀.1}
    {c₂ : Locus H₂ hx₀.2} (hc : φ (r₁ c₁) = r₂ c₂) :
    HasLocalSign o hs hx₀ φ (r₂ c₂) ε ↔
      Manifold.intersectionSign o₁ o₂ oS (φ ∘ r₁) r₂ c₁ c₂ = ε ∧ ε ≠ 0 := by
  constructor
  · rintro ⟨o₁', o₂', oS', r₁', r₂', x₁, x₂, h', h₁', h₂', e₁, e₂, e₃, hε⟩
    obtain rfl := (existsUnique_isRestriction_left hs hx₀).unique h₁ h₁'
    obtain rfl := (existsUnique_isRestriction_right hs hx₀).unique h₂ h₂'
    obtain rfl := (injective_of_isRestriction hs hx₀ h₁ h₂).2 e₂
    obtain rfl := (injective_of_isRestriction hs hx₀ h₁ h₂).1 (hφ (e₁.trans hc.symm))
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      _root_.Casson.HeegaardSanity.IsCassonOrientation.eq_or_eq_neg h h'
    · exact ⟨e₃, hε⟩
    · rw [Manifold.intersectionSign_neg_left, Manifold.intersectionSign_neg_right, neg_neg] at e₃
      exact ⟨e₃, hε⟩
  · rintro ⟨rfl, hε⟩
    exact ⟨o₁, o₂, oS, r₁, r₂, c₁, c₂, h, h₁, h₂, hc, rfl, rfl, hε⟩

/-- Value: let `u`, `v` and `w` be positive bases of the tangent spaces of `R*(H₁)`, `R*(H₂)` and
`R*(Σ)` at an intersection point.  The sign of the point is the sign of the determinant whose
columns are the coordinates, in the basis `w`, of the images of `u` followed by those of `v`. -/
theorem hasLocalSign_iff_sign_det (hφ : Function.Injective φ)
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS)
    (h₁ : IsRestriction Set.inter_subset_left hx₀ r₁)
    (h₂ : IsRestriction Set.inter_subset_right hx₀ r₂) {c₁ : Locus H₁ hx₀.1}
    {c₂ : Locus H₂ hx₀.2} (hc : φ (r₁ c₁) = r₂ c₂)
    {u : Basis (Fin _) ℝ (TangentSpace (𝓡 (3 * g - 3)) c₁)} (hu : u.orientation = o₁.toFun c₁)
    {v : Basis (Fin _) ℝ (TangentSpace (𝓡 (3 * g - 3)) c₂)} (hv : v.orientation = o₂.toFun c₂)
    {w : Basis (Fin _) ℝ (TangentSpace (𝓡 (6 * g - 6)) (r₂ c₂))}
    (hw : w.orientation = oS.toFun (r₂ c₂)) :
    HasLocalSign o hs hx₀ φ (r₂ c₂) ε ↔ SignType.sign (w.toMatrix fun i => Fin.append
      (fun j => mfderiv (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (φ ∘ r₁) c₁ (u j))
      (fun j => mfderiv (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₂ c₂ (v j))
      (i.cast (by simp only [finrank_euclideanSpace_fin]; omega))).det = ε ∧ ε ≠ 0 := by
  rw [hasLocalSign_iff hφ h h₁ h₂ hc, FurtherTheory.intersectionSign_eq_sign_det o₁ o₂ oS
    (by simp only [finrank_euclideanSpace_fin]; omega) hc hu hv (bN := w)
    (by rw [show (φ ∘ r₁) c₁ = r₂ c₂ from hc]; exact hw)]
  rfl

/-- Property: an intersection point has at most one sign, and it has one exactly if the two images
are transverse there. -/
theorem existsUnique_hasLocalSign_iff (hφ : Function.Injective φ)
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS)
    (h₁ : IsRestriction Set.inter_subset_left hx₀ r₁)
    (h₂ : IsRestriction Set.inter_subset_right hx₀ r₂) {c₁ : Locus H₁ hx₀.1}
    {c₂ : Locus H₂ hx₀.2} (hc : φ (r₁ c₁) = r₂ c₂) :
    (∃! ε, HasLocalSign o hs hx₀ φ (r₂ c₂) ε) ↔
      Function.Bijective (Manifold.sumDeriv (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6))
        (φ ∘ r₁) r₂ c₁ c₂) := by
  simp_rw [hasLocalSign_iff hφ h h₁ h₂ hc]
  constructor
  · rintro ⟨ε, ⟨rfl, hε⟩, -⟩
    exact (Manifold.intersectionSign_ne_zero_iff.1 hε).2
  · intro hb
    exact ⟨_, ⟨rfl, Manifold.intersectionSign_ne_zero_iff.2 ⟨hc, hb⟩⟩, fun ε hε => hε.1.symm⟩

/-- Property: the intersection number is the sum of the local signs of the intersection points,
after a compactly supported isotopy that leaves finitely many of them, each with a sign. -/
theorem hasIntersectionNumber_iff_sum (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS)
    (h₁ : IsRestriction Set.inter_subset_left hx₀ r₁)
    (h₂ : IsRestriction Set.inter_subset_right hx₀ r₂) {n : ℤ} :
    HasIntersectionNumber o hs hx₀ n ↔
      ∃ (ψ : ℝ → Locus (H₁ ∩ H₂) hx₀ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ Locus (H₁ ∩ H₂) hx₀)
        (s : Finset (Locus (H₁ ∩ H₂) hx₀)) (ε : Locus (H₁ ∩ H₂) hx₀ → ℤ),
        Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
          (s : Set (Locus (H₁ ∩ H₂) hx₀)) = ψ 1 '' Set.range r₁ ∩ Set.range r₂ ∧
            (∀ q ∈ s, HasLocalSign o hs hx₀ (ψ 1) q (ε q)) ∧ ∑ q ∈ s, ε q = n := by
  obtain ⟨i₁, i₂⟩ := injective_of_isRestriction hs hx₀ h₁ h₂
  constructor
  · rintro ⟨o₁', o₂', oS', r₁', r₂', ψ, h', h₁', h₂', hψ, ht, hf, rfl⟩
    obtain rfl := (existsUnique_isRestriction_left hs hx₀).unique h₁ h₁'
    obtain rfl := (existsUnique_isRestriction_right hs hx₀).unique h₂ h₂'
    have hε : ∀ q, ∃ ε : ℤ, q ∈ Set.range (ψ 1 ∘ r₁) ∩ Set.range r₂ →
        HasLocalSign o hs hx₀ (ψ 1) q ε := by
      intro q
      by_cases hq : q ∈ Set.range (ψ 1 ∘ r₁) ∩ Set.range r₂
      · obtain ⟨⟨a, ha⟩, b, rfl⟩ := hq
        refine ⟨_, fun _ => (hasLocalSign_iff (ψ 1).injective h h₁ h₂ ha).2 ⟨rfl, ?_⟩⟩
        rcases ht.intersectionSign_eq_one_or o₁ o₂ oS (by simp; omega) ha with e | e <;>
          simp [e]
      · exact ⟨0, fun h => (hq h).elim⟩
    choose ε hε using hε
    refine ⟨ψ, hf.toFinset, ε, hψ, ?_, fun q hq => hε q (hf.mem_toFinset.1 hq), ?_⟩
    · rw [hf.coe_toFinset, Set.range_comp]
    · rw [_root_.Casson.HeegaardSanity.IsCassonOrientation.intersectionNumber_eq h h']
      refine (intersectionNumber_eq_sum_of_injective o₁ o₂ oS ((ψ 1).injective.comp i₁) i₂
        hf.coe_toFinset fun a b hab => ?_).symm
      exact ((hasLocalSign_iff (ψ 1).injective h h₁ h₂ hab).1 (hε _ ⟨⟨a, hab⟩, b, rfl⟩)).1
  · rintro ⟨ψ, s, ε, hψ, hs', hε, rfl⟩
    rw [← Set.range_comp] at hs'
    have hsign : ∀ a b, (ψ 1 ∘ r₁) a = r₂ b →
        Manifold.intersectionSign o₁ o₂ oS (ψ 1 ∘ r₁) r₂ a b = ε (r₂ b) ∧ ε (r₂ b) ≠ 0 :=
      fun a b hab => (hasLocalSign_iff (ψ 1).injective h h₁ h₂ hab).1
        (hε _ (Finset.mem_coe.1 (hs' ▸ ⟨⟨a, hab⟩, b, rfl⟩)))
    refine ⟨o₁, o₂, oS, r₁, r₂, ψ, h, h₁, h₂, hψ, fun a b hab => ?_, hs' ▸ s.finite_toSet,
      intersectionNumber_eq_sum_of_injective o₁ o₂ oS ((ψ 1).injective.comp i₁) i₂ hs'
        fun a b hab => (hsign a b hab).1⟩
    obtain ⟨e, he⟩ := hsign a b hab
    exact (Manifold.intersectionSign_ne_zero_iff.1 (e ▸ he)).2.2

/-- Property: Casson's conventions determine the intersection number: some compactly supported
isotopy makes the images of `R*(H₁)` and `R*(H₂)` transverse, and the number does not depend on
it. -/
theorem existsUnique_hasIntersectionNumber
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) :
    ∃! n, HasIntersectionNumber o hs hx₀ n := by
  have := SU2Rep.t2Space_repSpace (Γ := FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)
  have := SU2Rep.t2Space_repSpace (Γ := FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)
  have := SU2Rep.t2Space_repSpace (Γ := FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩)
  obtain ⟨r₁, h₁, -⟩ := existsUnique_isRestriction_left hs hx₀
  obtain ⟨r₂, h₂, -⟩ := existsUnique_isRestriction_right hs hx₀
  have p₁ := isProperMap_of_isRestriction (surjective_map_surface_fst hs ⟨x₀, hx₀⟩) h₁
  have p₂ := isProperMap_of_isRestriction (surjective_map_surface_snd hs ⟨x₀, hx₀⟩) h₂
  have hQ := isCompact_range_inter_range h.1 hs hx₀ h₁ h₂
  have hc : IsCompact {p : _ × _ | r₁ p.1 = r₂ p.2} :=
    ((p₁.isCompact_preimage hQ).prod (p₂.isCompact_preimage hQ)).of_isClosed_subset
      (isClosed_eq (p₁.continuous.comp continuous_fst) (p₂.continuous.comp continuous_snd))
      fun p hp => ⟨⟨⟨p.1, rfl⟩, p.2, Eq.symm hp⟩, ⟨p.1, hp⟩, p.2, rfl⟩
  obtain ⟨ψ, hψ, ht, hf⟩ := exists_isotopy_transverse o₁ o₂ oS
    (by simp only [finrank_euclideanSpace_fin]; omega) (SU2Rep.contMDiff_of_isRestriction h₁)
    (SU2Rep.contMDiff_of_isRestriction h₂) p₁ p₂ hc
  have hn : HasIntersectionNumber o hs hx₀
      (Manifold.intersectionNumber o₁ o₂ oS (ψ 1 ∘ r₁) r₂) := by
    refine ⟨o₁, o₂, oS, r₁, r₂, ψ, h, h₁, h₂, hψ, ht, (hf.image fun p => r₂ p.2).subset ?_, rfl⟩
    rintro _ ⟨⟨a, ha⟩, b, rfl⟩
    exact ⟨(a, b), ha, rfl⟩
  exact ⟨_, hn, fun _ h' => eq_of_hasIntersectionNumber h' hn⟩

omit t₁ t₂ tS in
/-- Property: every Heegaard splitting of an integral homology sphere whose surface is covered by
adapted charts has exactly one intersection number. -/
theorem existsUnique_hasIntersectionNumber_of_charts
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hcov : ∀ x ∈ H₁ ∩ H₂, ∃ χ : EuclideanSpace ℝ (Fin 3) → M,
      IsCassonOrientation.IsDiscChart o H₁ H₂ χ ∧ x ∈ Set.range χ) :
    ∃! n, HasIntersectionNumber o hs hx₀ n := by
  have := hs.hasTraceCharts_fst hx₀.1
  have := hs.hasTraceCharts_snd hx₀.2
  have := hs.hasTraceCharts_inter hx₀
  obtain ⟨o₁, o₂, oS, h⟩ := exists_isCassonOrientation hM hs hx₀ hcov
  exact existsUnique_hasIntersectionNumber h

/-- Value: the intersection number of a splitting of a simply connected manifold is zero, because
the images of `R*(H₁)` and `R*(H₂)` are disjoint. -/
theorem hasIntersectionNumber_zero [SimplyConnectedSpace M]
    (h : IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS) : HasIntersectionNumber o hs hx₀ 0 := by
  obtain ⟨r₁, h₁, -⟩ := existsUnique_isRestriction_left hs hx₀
  obtain ⟨r₂, h₂, -⟩ := existsUnique_isRestriction_right hs hx₀
  have hd : ∀ a b, r₁ a ≠ r₂ b := by
    intro a b hab
    obtain ⟨c, hc, -⟩ := (mem_range_inter_range_iff hs hx₀ h₁ h₂ _).1 ⟨⟨a, hab⟩, b, rfl⟩
    exact (SU2Rep.isEmpty_irreducibleLocus_of_subsingleton (FundamentalGroup M x₀)).false ⟨c, hc⟩
  refine ⟨o₁, o₂, oS, r₁, r₂, fun _ => Diffeomorph.refl _ _ _, h, h₁, h₂,
    ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, fun a b hab => (hd a b hab).elim,
    ?_, Manifold.intersectionNumber_eq_zero_of_forall_ne o₁ o₂ oS hd⟩
  convert Set.finite_empty
  exact Set.eq_empty_of_forall_notMem fun q ⟨⟨a, ha⟩, b, hb⟩ => hd a b (ha.trans hb.symm)

/-- Real example: the 3-sphere has a splitting of genus two in which permutations of `R*(Σ)` move
`R*(H₁)` to an intersection point with `R*(H₂)` of either sign. -/
theorem exists_hasLocalSign_genus_two :
    ∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx₀ : x₀ ∈ H₁ ∩ H₂)
      (hs : Manifold3.IsHeegaardSplitting 2 H₁ H₂), ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
        ∃ (φ : Equiv.Perm (Locus (H₁ ∩ H₂) hx₀)) (q : Locus (H₁ ∩ H₂) hx₀),
          ∀ ε', HasLocalSign (Manifold.sphereOrientation 3) hs hx₀ φ q ε' ↔ ε' = ε := by
  obtain ⟨H₁, H₂, x₀, hx₀, hs, t₁, t₂, tS, o₁, o₂, oS, r₁, r₂, c₁, c₂, h, h₁, h₂, hφ⟩ :=
    _root_.Casson.exists_crossing_genus_two
  refine ⟨H₁, H₂, x₀, hx₀, hs, fun ε hε => ?_⟩
  obtain ⟨φ, hc, hs⟩ := hφ ε hε
  refine ⟨φ, r₂ c₂, fun ε' => ?_⟩
  rw [hasLocalSign_iff φ.injective h h₁ h₂ hc, hs]
  rcases hε with rfl | rfl <;> aesop

/-- Real example: the 3-sphere has a splitting of genus two, for which none of the loci is empty,
and its intersection number is zero, in accordance with the value zero of the Casson invariant. -/
theorem intersectionNumber_genus_two :
    ∃ (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx₀ : x₀ ∈ H₁ ∩ H₂)
      (hs : Manifold3.IsHeegaardSplitting 2 H₁ H₂),
      Nonempty (Locus H₁ hx₀.1) ∧ Nonempty (Locus H₂ hx₀.2) ∧
        HasIntersectionNumber (Manifold.sphereOrientation 3) hs hx₀ 0 ∧
          intersectionNumber (Manifold.sphereOrientation 3) hs hx₀ = 0 := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨H₁, H₂, x₀, hx₀, t₁, t₂, tS, o₁, o₂, oS, hs, h, -, -, -, n₁, n₂⟩ :=
    _root_.Casson.HeegaardSanity.exists_isCassonOrientation_genus_two
  have h0 := hasIntersectionNumber_zero h
  exact ⟨H₁, H₂, x₀, hx₀, hs, n₁.to_subtype, n₂.to_subtype, h0, intersectionNumber_eq h0⟩

/-- Non-example: real projective 3-space, which is not an integral homology sphere, has a splitting
without intersection number and without local signs.  The number is zero by default. -/
theorem not_hasIntersectionNumber_projectiveSpace :
    ∃ (H₁ H₂ : Set (Manifold3.SphereQuotient Quaternion.signSubgroup))
      (hs : Manifold3.IsHeegaardSplitting 1 H₁ H₂), ∀ o x₀ (hx₀ : x₀ ∈ H₁ ∩ H₂),
        (∀ n, ¬ HasIntersectionNumber o hs hx₀ n) ∧ (∀ φ q ε, ¬ HasLocalSign o hs hx₀ φ q ε) ∧
          intersectionNumber o hs hx₀ = 0 := by
  refine ⟨_, _, Manifold3.isHeegaardSplitting_projectiveCover, fun o x₀ hx₀ => ?_⟩
  have h : ∀ n, ¬ HasIntersectionNumber o Manifold3.isHeegaardSplitting_projectiveCover hx₀ n :=
    fun n h => Manifold3.not_isIntegralHomologySphere_projectiveSpace
      (isIntegralHomologySphere_of_hasIntersectionNumber h)
  exact ⟨h, fun φ q ε h => Manifold3.not_isIntegralHomologySphere_projectiveSpace
    (isIntegralHomologySphere_of_hasLocalSign h), dif_neg fun ⟨n, hn, _⟩ => h n hn⟩

end Published5.Casson.Sanity
