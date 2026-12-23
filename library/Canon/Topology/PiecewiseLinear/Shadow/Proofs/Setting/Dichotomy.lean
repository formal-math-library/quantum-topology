/-
Maps of connected manifolds preserve or reverse orientations as a whole.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.AdjacentVolumes
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Sign
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineSubdivision

/-!
# Bijections of connected pieces preserve or reverse orientations as a whole

A piecewise affine bijection between connected pieces of oriented complexes, the pieces being
combinatorial manifolds of the top dimension, has a sign `1` or `-1`; one small simplex with
nonzero volumes decides which.  On finite complexes of bounded dimension the signs of composites
multiply.

## Main results

* `HandleCalculus.exists_hasSign`: the dichotomy.
* `HandleCalculus.hasSign_one_of_witness`: one simplex decides.
* `HandleCalculus.HasSign.comp_bijOn`: composites.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation
open Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [DecidableEq G]
  [FiniteDimensional ℝ G] {m : ℕ} {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F}

omit [FiniteDimensional ℝ E] in
/-- A top simplex of a finer complex lies in a top simplex of the coarser. -/
theorem exists_coarse_top {n : ℕ} (hKc : ∀ s ∈ K.faces, s.card ≤ n) {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hsc : s.card = n)
    (h : ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    ∃ t ∈ K.faces, t.card = n ∧ ∀ x ∈ s, x ∈ convexHull ℝ (t : Set E) := by
  obtain ⟨t, ht, hst⟩ := h
  refine ⟨t, ht, le_antisymm (hKc t ht) ?_, hst⟩
  exact hsc ▸ card_le_of_cover (finite_singleton t) (by simp) hs
    (by simpa using convexHull_min hst (convex_convexHull ℝ _))

omit [FiniteDimensional ℝ F] in
/-- On a simplicial bijection of a connected manifold into oriented complexes the products of the
two signed volumes of the top simplices have one sign. -/
private theorem exists_sign_top {T : SimplicialComplex ℝ E} {T' : SimplicialComplex ℝ F}
    (hT : T.IsCombinatorialManifoldWithBoundary (m + 1)) (hconn : IsPreconnected T.space)
    (hne : T.space.Nonempty) (ω : K.Orientation (m + 1)) (ω' : K'.Orientation (m + 1))
    (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2) (hK'c : ∀ s ∈ K'.faces, s.card ≤ m + 2)
    (hTK : ∀ s ∈ T.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E))
    (hT'K : ∀ s ∈ T'.faces, ∃ t ∈ K'.faces, (s : Set F) ⊆ convexHull ℝ (t : Set F))
    {g : E → F} (hfaces : T'.faces = Finset.image g '' T.faces) (hinj : InjOn g T.space) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ u : Fin (m + 2) → E, T.IsOrderedFace u →
      ∃ d d', ω.HasSignedVolume u d ∧ ω'.HasSignedVolume (g ∘ u) d' ∧ 0 < ε * (d * d') := by
  have hvol : ∀ u : Fin (m + 2) → E, T.IsOrderedFace u → T'.IsOrderedFace (g ∘ u) ∧
      ∃ d d', ω.HasSignedVolume u d ∧ ω'.HasSignedVolume (g ∘ u) d' ∧ d * d' ≠ 0 := by
    intro u hu
    have hgu : T'.IsOrderedFace (g ∘ u) := by
      refine ⟨fun i j h ↦ hu.1 (hinj ?_ ?_ h), ?_⟩
      · exact T.convexHull_subset_space hu.2 (subset_convexHull ℝ _ (by simp))
      · exact T.convexHull_subset_space hu.2 (subset_convexHull ℝ _ (by simp))
      · rw [hfaces, ← Finset.image_image]
        exact ⟨_, hu.2, rfl⟩
    obtain ⟨t, ht, htc, htu⟩ := exists_coarse_top hKc (T.indep hu.2)
      (by rw [Finset.card_image_of_injective _ hu.1, Finset.card_fin]) (hTK _ hu.2)
    obtain ⟨t', ht', ht'c, htu'⟩ := exists_coarse_top hK'c (T'.indep hgu.2)
      (by rw [Finset.card_image_of_injective _ hgu.1, Finset.card_fin]) (hT'K _ hgu.2)
    obtain ⟨d, hd⟩ := exists_hasSignedVolume ω ht htc fun i ↦
      htu _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
    obtain ⟨d', hd'⟩ := exists_hasSignedVolume ω' ht' ht'c fun i ↦
      htu' _ (Finset.mem_image_of_mem (g ∘ u) (Finset.mem_univ i))
    exact ⟨hgu, d, d', hd, hd', mul_ne_zero
      ((hd).ne_zero_iff.2 (affineIndependent_of_isOrderedFace' hu))
      ((hd').ne_zero_iff.2 (affineIndependent_of_isOrderedFace' hgu))⟩
  -- the property of a set of vertices that every listing of it has the sign `ε`
  let P : ℝ → Finset E → Prop := fun ε s ↦ ∀ (u : Fin (m + 2) → E) (d d' : ℝ),
    T.IsOrderedFace u → Finset.univ.image u = s → ω.HasSignedVolume u d →
      ω'.HasSignedVolume (g ∘ u) d' → 0 < ε * (d * d')
  have hperm : ∀ {ε : ℝ} {u : Fin (m + 2) → E} {d d' : ℝ}, T.IsOrderedFace u →
      ω.HasSignedVolume u d → ω'.HasSignedVolume (g ∘ u) d' → 0 < ε * (d * d') →
      P ε (Finset.univ.image u) := by
    intro ε u d d' hu hd hd' h v e e' hv himg he he'
    have hrange : Set.range v = Set.range u := by
      simpa using congrArg (fun s : Finset E ↦ (s : Set E)) himg
    choose π hπ using fun j ↦ (hrange.subset (mem_range_self j) : v j ∈ Set.range u)
    set σ : Equiv.Perm (Fin (m + 2)) := Equiv.ofBijective π (Finite.injective_iff_bijective.1
      fun i j e ↦ hv.1 (by rw [← hπ, ← hπ, e]))
    have hσ : v = u ∘ σ := funext fun j ↦ (hπ j).symm
    rw [hσ] at he he'
    rw [Orientation.HasSignedVolume.unique he (hasSignedVolume_comp_perm hd σ),
      Orientation.HasSignedVolume.unique he' (hasSignedVolume_comp_perm hd' σ)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e, h]
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, -⟩ := mem_space_iff.1 hx
  obtain ⟨s₀, hs₀, -, hs₀c⟩ := exists_topFace hT hr
  obtain ⟨u₀, hu₀inj, hu₀img⟩ : ∃ u : Fin (m + 2) → E, Function.Injective u ∧
      Finset.univ.image u = s₀ := by
    refine ⟨fun i ↦ ((s₀.equivFinOfCardEq hs₀c).symm i : E),
      Subtype.val_injective.comp (Equiv.injective _), ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((s₀.equivFinOfCardEq hs₀c).symm i).2,
      fun hy ↦ ⟨s₀.equivFinOfCardEq hs₀c ⟨y, hy⟩, by simp⟩⟩
  have hu₀ : T.IsOrderedFace u₀ := ⟨hu₀inj, hu₀img.symm ▸ hs₀⟩
  obtain ⟨-, d₀, d₀', hd₀, hd₀', hne₀⟩ := hvol u₀ hu₀
  obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * (d₀ * d₀') := by
    rcases hne₀.lt_or_gt with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  have hP₀ : P ε s₀ := hu₀img ▸ hperm hu₀ hd₀ hd₀' hpos
  refine ⟨ε, hε, fun u hu ↦ ?_⟩
  have hcard : (Finset.univ.image u).card = m + 2 := by
    rw [Finset.card_image_of_injective _ hu.1, Finset.card_fin]
  suffices hP : P ε (Finset.univ.image u) by
    obtain ⟨-, d, d', hd, hd', -⟩ := hvol u hu
    exact ⟨d, d', hd, hd', hP u d d' hu rfl hd hd'⟩
  have key : ∀ {s t : Finset E}, Relation.ReflTransGen (ShareFacet T (m + 1)) s t →
      P ε s → P ε t := by
    intro s t h hP
    induction h with
    | refl => exact hP
    | @tail a b _ hab ih =>
      obtain ⟨ha, hb, hac, hbc, hc⟩ := hab
      -- list both simplices from their common facet
      obtain ⟨x, hxa, hxb⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show (a ∩ b).card < a.card by omega)
      obtain ⟨y, hyb, hya⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show (a ∩ b).card < b.card by omega)
      let e := (a ∩ b).equivFinOfCardEq hc
      let h : Fin (m + 1) → E := fun i ↦ (e.symm i : E)
      have hh : Function.Injective h := Subtype.val_injective.comp e.symm.injective
      have hmem : ∀ i, h i ∈ a ∩ b := fun i ↦ (e.symm i).2
      have key' : ∀ (z : E) (c : Finset E), c ∈ T.faces → c.card = m + 2 → a ∩ b ⊆ c → z ∈ c →
          z ∉ a ∩ b → T.IsOrderedFace (Fin.cons z h : Fin (m + 2) → E) ∧
            Finset.univ.image (Fin.cons z h : Fin (m + 2) → E) = c := by
        intro z c hcf hcc hsub hz hz'
        have hinj' : Function.Injective (Fin.cons z h : Fin (m + 2) → E) :=
          Fin.cons_injective_iff.2 ⟨by rintro ⟨i, rfl⟩; exact hz' (hmem i), hh⟩
        have himg : Finset.univ.image (Fin.cons z h : Fin (m + 2) → E) = c := by
          refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ ↦ ?_)
            (by rw [Finset.card_image_of_injective _ hinj', Finset.card_fin, hcc])
          exact Fin.cases (by simpa using hz) (fun j ↦ by simpa using hsub (hmem j)) i
        exact ⟨⟨hinj', himg.symm ▸ hcf⟩, himg⟩
      obtain ⟨hua, hia⟩ := key' x a ha hac Finset.inter_subset_left hxa hxb
      obtain ⟨hub, hib⟩ := key' y b hb hbc Finset.inter_subset_right hyb hya
      obtain ⟨hga, d, d', hd, hd', hdd⟩ := hvol _ hua
      obtain ⟨hgb, e, e', he, he', hee⟩ := hvol _ hub
      have hpos := ih _ d d' hua hia hd hd'
      rw [Fin.comp_cons] at hga hgb hd' he'
      have hxy : x ≠ y := fun e ↦ hxb (Finset.mem_inter.2 ⟨hxa, e ▸ hyb⟩)
      have h₁ := signedVolume_mul_neg hua hub hxy hd he
      have h₂ := signedVolume_mul_neg hga hgb (fun e ↦ hxy (hinj
        (T.convexHull_subset_space ha (subset_convexHull ℝ _ hxa))
        (T.convexHull_subset_space hb (subset_convexHull ℝ _ hyb)) e)) hd' he'
      rw [← hib]
      refine hperm hub he (by rwa [Fin.comp_cons]) ?_
      by_contra hle
      push Not at hle
      nlinarith [mul_pos_of_neg_of_neg h₁ h₂, mul_nonpos_of_nonneg_of_nonpos hpos.le hle,
        (show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num)]
  exact key (reflTransGen_shareFacet hT hconn hs₀ hs₀c hu.2 hcard) hP₀

/-- **Dichotomy.**  A piecewise affine bijection of a connected piece of `K`, a combinatorial
manifold of the top dimension, onto one of `K'` has a sign, shown by one simplex in the piece. -/
theorem exists_hasSign (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2) (hK'c : ∀ s ∈ K'.faces, s.card ≤ m + 2)
    (ω : K.Orientation (m + 1)) (ω' : K'.Orientation (m + 1)) {P₀ : SimplicialComplex ℝ E}
    (hP₀ : P₀.IsCombinatorialManifoldWithBoundary (m + 1)) (hconn : IsConnected P₀.space)
    (hPK : P₀.space ⊆ K.space) {P₁ : SimplicialComplex ℝ F} (hP₁ : P₁.faces.Finite)
    (hP₁K' : P₁.space ⊆ K'.space) {g : E → F}
    (hg : IsPiecewiseAffineBijOn g P₀.space P₁.space) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ HasSign ω ω' g P₀.space ε ∧
      ∃ (p : Fin (m + 2) → E) (c c' : ℝ), convexHull ℝ (Set.range p) ⊆ P₀.space ∧
        (∀ w ∈ _root_.stdSimplex ℝ (Fin (m + 2)),
          g (∑ i, w i • p i) = ∑ i, w i • g (p i)) ∧
          ω.HasSignedVolume p c ∧ ω'.HasSignedVolume (g ∘ p) c' ∧ 0 < ε * (c * c') := by
  obtain ⟨K₀, hK₀, hsub₀, hfull₀, hres₀⟩ := exists_subdivision_restrict hK hP₀.1 hPK
  obtain ⟨K₀', hK₀', hsub₀', hfull₀', -⟩ := exists_subdivision_restrict hK' hP₁ hP₁K'
  obtain ⟨T, T', hT, -, hsubT, hsubT', hfaces, haff⟩ := exists_common_subdivisions
    (hK₀.subset fun s hs ↦ hs.1 : (restrict K₀ P₀.space).faces.Finite)
    (hK₀'.subset fun s hs ↦ hs.1 : (restrict K₀' P₁.space).faces.Finite)
    (show IsPiecewiseAffineBijOn g (restrict K₀ P₀.space).space (restrict K₀' P₁.space).space by
      rwa [space_restrict, space_restrict, hfull₀, hfull₀'])
  have hsp : T.space = P₀.space := hsubT.space_eq.trans (space_restrict.trans hfull₀)
  have hTK : ∀ s ∈ T.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E) := fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hsubT.exists_face s hs
    obtain ⟨r, hr, htr⟩ := hsub₀.exists_face t ht.1
    exact ⟨r, hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩
  have hT'K : ∀ s ∈ T'.faces, ∃ t ∈ K'.faces, (s : Set F) ⊆ convexHull ℝ (t : Set F) :=
    fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hsubT'.exists_face s hs
    obtain ⟨r, hr, htr⟩ := hsub₀'.exists_face t ht.1
    exact ⟨r, hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩
  have hTm : T.IsCombinatorialManifoldWithBoundary (m + 1) :=
    isCombinatorialManifoldWithBoundary_of_bijOn hP₀ hT (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hsp ▸ bijOn_id _⟩
  obtain ⟨ε, hε, hε'⟩ := exists_sign_top hTm (hsp ▸ hconn.2)
    (hsp ▸ hconn.1) ω ω' hKc hK'c hTK hT'K hfaces (hsp ▸ hg.bijOn.injOn)
  have hcard : ∀ s ∈ T.faces, s.card ≤ m + 2 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary hTm hs
  have hlist : ∀ s ∈ T.faces, s.card = m + 2 →
      ∃ u : Fin (m + 2) → E, T.IsOrderedFace u ∧ Finset.univ.image u = s := by
    intro s hs hsc
    let e := s.equivFinOfCardEq hsc
    have hinj : Function.Injective fun i ↦ (e.symm i : E) :=
      Subtype.val_injective.comp e.symm.injective
    have himg : Finset.univ.image (fun i ↦ (e.symm i : E)) = s :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ ↦ (e.symm i).2)
        (by rw [Finset.card_image_of_injective _ hinj]; simp [hsc])
    exact ⟨_, ⟨hinj, himg.symm ▸ hs⟩, himg⟩
  refine ⟨ε, hε, ?_, ?_⟩
  · refine hasSign_of_cover hT hcard (hsp ▸ fun x hx ↦ ?_) fun s hs hsc ↦ ?_
    · obtain ⟨r, hr, hxr⟩ := mem_space_iff.1 hx
      exact mem_iUnion₂.2 ⟨r, hr, hxr⟩
    · obtain ⟨u, hu, rfl⟩ := hlist s hs hsc
      obtain ⟨d, d', hd, hd', hdd⟩ := hε' u hu
      obtain ⟨a, ha⟩ := haff _ hu.2
      exact hasSign_of_top ha hd hd' hdd.le
  · obtain ⟨x, hx⟩ := hsp ▸ hconn.1
    obtain ⟨r, hr, -⟩ := mem_space_iff.1 hx
    obtain ⟨s, hs, -, hsc⟩ := exists_topFace hTm hr
    obtain ⟨u, hu, rfl⟩ := hlist s hs hsc
    obtain ⟨d, d', hd, hd', hdd⟩ := hε' u hu
    obtain ⟨a, ha⟩ := haff _ hu.2
    refine ⟨u, d, d', ?_, affineOn_of_eqOn (convex_convexHull ℝ _)
      (fun i ↦ subset_convexHull ℝ _ (by simp)) ha, hd, hd', hdd⟩
    exact hsp ▸ (convexHull_mono (by simp)).trans (T.convexHull_subset_space hs)

/-- One simplex with positive product shows that the orientation is kept on the whole piece. -/
theorem hasSign_one_of_witness (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2) (hK'c : ∀ s ∈ K'.faces, s.card ≤ m + 2)
    (ω : K.Orientation (m + 1)) (ω' : K'.Orientation (m + 1)) {P₀ : SimplicialComplex ℝ E}
    (hP₀ : P₀.IsCombinatorialManifoldWithBoundary (m + 1)) (hconn : IsConnected P₀.space)
    (hPK : P₀.space ⊆ K.space) {P₁ : SimplicialComplex ℝ F} (hP₁ : P₁.faces.Finite)
    (hP₁K' : P₁.space ⊆ K'.space) {g : E → F}
    (hg : IsPiecewiseAffineBijOn g P₀.space P₁.space) {p : Fin (m + 2) → E} {c c' : ℝ}
    (hp : convexHull ℝ (Set.range p) ⊆ P₀.space)
    (haff : ∀ w ∈ _root_.stdSimplex ℝ (Fin (m + 2)),
      g (∑ i, w i • p i) = ∑ i, w i • g (p i))
    (hc : ω.HasSignedVolume p c) (hc' : ω'.HasSignedVolume (g ∘ p) c') (h : 0 < c * c') :
    HasSign ω ω' g P₀.space 1 := by
  obtain ⟨ε, hε, hsign, -⟩ := exists_hasSign hK hK' hKc hK'c ω ω' hP₀ hconn hPK hP₁ hP₁K' hg
  obtain rfl := hsign.eq_of_ne_zero hε (.inl rfl) hp haff hc hc' (by rwa [one_mul])
  exact hsign

omit [DecidableEq G] in
/-- A polyhedron in an oriented complex is covered by finitely many simplices of bounded
dimension, each in a simplex of the complex, on which a given piecewise affine map is affine. -/
private theorem exists_affine_cover {R : SimplicialComplex ℝ E} {f : E → G} {n : ℕ}
    (hL : K.faces.Finite) (hR : R.faces.Finite) (hRL : R.space ⊆ K.space)
    (hf : IsPiecewiseAffineOn f R.space) (hLc : ∀ s ∈ K.faces, s.card ≤ n) :
    ∃ C : Set (Finset E), C.Finite ∧ (∀ s ∈ C, s.card ≤ n) ∧
      R.space ⊆ (⋃ s ∈ C, convexHull ℝ (s : Set E)) ∧
      (∀ s ∈ C, ∃ b : E →ᴬ[ℝ] G, EqOn f b (convexHull ℝ (s : Set E))) ∧
      ∀ s ∈ C, ∃ t ∈ K.faces, t.card ≤ n ∧ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  obtain ⟨K₀, hK₀, hsub₀, hfull₀, -⟩ := exists_subdivision_restrict hL hR hRL
  obtain ⟨R₁, hR₁, hsub₁, haff⟩ := exists_subdivision_affineOn
    (hK₀.subset fun s hs ↦ hs.1 : (restrict K₀ R.space).faces.Finite)
    (by rwa [space_restrict, hfull₀] : IsPiecewiseAffineOn f (restrict K₀ R.space).space)
  have hin : ∀ s ∈ R₁.faces, ∃ t ∈ K.faces, t.card ≤ n ∧
      (s : Set E) ⊆ convexHull ℝ (t : Set E) := fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hsub₁.exists_face s hs
    obtain ⟨r, hr, htr⟩ := hsub₀.exists_face t ht.1
    exact ⟨r, hr, hLc r hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩
  refine ⟨R₁.faces, hR₁, fun s hs ↦ ?_, ?_, haff, hin⟩
  · obtain ⟨t, -, htc, hst⟩ := hin s hs
    exact card_le_of_cover (finite_singleton t) (by simpa using htc) (R₁.indep hs)
      (by simpa using convexHull_min hst (convex_convexHull ℝ _))
  · have hsp : R₁.space = R.space := hsub₁.space_eq.trans (space_restrict.trans hfull₀)
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hsp.symm ▸ hx : x ∈ R₁.space)
    exact mem_iUnion₂.2 ⟨s, hs, hxs⟩

/-- **Composites.**  Signs of piecewise affine bijections of finite polyhedra multiply. -/
theorem HasSign.comp_bijOn {K'' : SimplicialComplex ℝ G} {ω : K.Orientation (m + 1)}
    {ω' : K'.Orientation (m + 1)} {ω'' : K''.Orientation (m + 1)} {g : E → F} {h : F → G}
    {ε δ : ℝ} {P : SimplicialComplex ℝ E} {Q : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hK' : K'.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2)
    (hK'c : ∀ s ∈ K'.faces, s.card ≤ m + 2) (hP : P.faces.Finite) (hQ : Q.faces.Finite)
    (hPK : P.space ⊆ K.space) (hQK' : Q.space ⊆ K'.space)
    (hg : IsPiecewiseAffineBijOn g P.space Q.space) (hh : IsPiecewiseAffineOn h Q.space)
    (hsg : HasSign ω ω' g P.space ε) (hsh : HasSign ω' ω'' h Q.space δ) :
    HasSign ω ω'' (h ∘ g) P.space (ε * δ) := by
  obtain ⟨D, hD, hDc, hDS, hDa, hDK⟩ := exists_affine_cover hK' hQ hQK' hh hK'c
  obtain ⟨P₁, hP₁, hsub₁, haff⟩ := exists_subdivision_affineOn hP hg.isPiecewiseAffineOn
  obtain ⟨C, hC, hCc, hCS, -, -⟩ := exists_affine_cover hK hP hPK
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : G)) P.space) hKc
  refine hsg.comp hsh hg.bijOn.mapsTo hg.bijOn.injOn hP₁ (fun s hs ↦ ?_) ?_ haff hD hDc hDS hDa hDK
  · exact card_le_of_cover hC hCc (P₁.indep hs)
      ((P₁.convexHull_subset_space hs).trans (hsub₁.space_eq.subset.trans hCS))
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hsub₁.space_eq.symm ▸ hx : x ∈ P₁.space)
    exact mem_iUnion₂.2 ⟨s, hs, hxs⟩

end HandleCalculus
