import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Lemmas.SimplicialComplex.ConvexInFace
import Canon.Lemmas.SimplicialComplex.SplitEdge
import Canon.Bridge.Proofs.PL.FaceHull
import Mathlib.Data.Set.Countable

/-!
# Subdividing a locally finite complex along functions given face by face

A function that is affine on each face of a complex and non-zero at finitely many vertices only is
made of one sign on each face by splitting finitely many edges, and this changes nothing within
the faces on which it vanishes. Countably many such functions of which each face sees finitely
many are treated in turn; within each face the sequence of subdivisions becomes constant, so it
has a limit. Hence a countable locally finite complex has a subdivision on whose faces finitely
many given affine functions on each face keep one sign.

## Main results

* `Geometry.SimplicialComplex.exists_subdivision_sign_locallyFinite`
-/

open Set Filter Canon
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- The mean of a non-empty finite set is an inner point of its simplex. -/
theorem mean_mem_openFace {s : Finset E} (hs : s.Nonempty) :
    ∑ y ∈ s, (s.card : ℝ)⁻¹ • y ∈ openFace s := by
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  exact ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hpos, by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'], rfl⟩

/-- A vertex in the hull of a face is a vertex of that face. -/
theorem mem_of_singleton_mem_faces {v : E} {t : Finset E} (hv : {v} ∈ K.faces)
    (ht : t ∈ K.faces) (h : v ∈ convexHull ℝ (t : Set E)) : v ∈ t := by
  by_contra hvt
  have := K.inter_subset_convexHull hv ht ⟨subset_convexHull ℝ _ (by simp), h⟩
  have hempty : (({v} : Finset E) : Set E) ∩ (t : Set E) = ∅ := by simpa using hvt
  rw [hempty, convexHull_empty] at this
  exact this

/-- A face inside the hull of another is a face of it. -/
theorem subset_of_convexHull_subset {σ t : Finset E} (hσ : σ ∈ K.faces) (ht : t ∈ K.faces)
    (h : convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E)) : σ ⊆ t := fun v hv =>
  mem_of_singleton_mem_faces
    (K.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)) ht
    (h (subset_convexHull ℝ _ hv))

/-- A face that does not contain the split edge is a face of the split complex. -/
theorem mem_faces_splitEdge_of_not_subset [DecidableEq E] {a b : E} {θ : ℝ} (hab : a ≠ b)
    (h0 : 0 < θ) (h1 : θ < 1) {s : Finset E} (hs : s ∈ K.faces) (hsab : ¬ ({a, b} ⊆ s)) :
    s ∈ (K.splitEdge hab h0 h1).faces := by
  have he : Finset.eraseNone (s.map Function.Embedding.some) = s := Finset.eraseNone_map_some s
  refine ⟨_, ⟨s.map Function.Embedding.some, ⟨(K.nonempty_of_mem_faces hs).map, ?_,
    fun hn => ?_, fun _ => ?_⟩, rfl⟩, ?_⟩
  · rwa [he]
  · simp at hn
  · rw [he]
    exact hs
  · ext x
    simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.some_apply,
      exists_exists_and_eq_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [LinearMap.comp_apply, weightedSum_splitMap_single_some]
      exact hv
    · exact fun hx => ⟨x, hx, by rw [LinearMap.comp_apply, weightedSum_splitMap_single_some]⟩

/-- A function that is affine on each face and non-zero at finitely many vertices only is of one
sign on each face after finitely many edges are split; each face holds finitely many new ones,
and nothing changes within a face on which the function vanishes. -/
theorem exists_subdivision_sign_step (K : SimplicialComplex ℝ E) {ψ : E → ℝ}
    (haff : ∀ s ∈ K.faces, ∃ a : E →ᵃ[ℝ] ℝ, EqOn ψ a (convexHull ℝ (s : Set E)))
    (hfin : {v ∈ K.vertices | ψ v ≠ 0}.Finite) :
    ∃ K' : SimplicialComplex ℝ E, K'.space = K.space ∧
      (∀ σ ∈ K'.faces, ∃ s ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      (∀ t ∈ K.faces,
        {σ ∈ K'.faces | convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E)}.Finite) ∧
      (∀ t ∈ K.faces, (∀ x ∈ convexHull ℝ (t : Set E), ψ x = 0) → ∀ σ : Finset E,
        convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E) → (σ ∈ K'.faces ↔ σ ∈ K.faces)) ∧
      ∀ σ ∈ K'.faces, (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ψ x) ∨
        (∀ x ∈ convexHull ℝ (σ : Set E), ψ x ≤ 0) := by
  classical
  -- the edges on which the function changes its sign
  let B : SimplicialComplex ℝ E → Set (E × E) := fun K =>
    {xy | ∃ s ∈ K.faces, xy.1 ∈ s ∧ xy.2 ∈ s ∧ ψ xy.1 < 0 ∧ 0 < ψ xy.2}
  obtain ⟨n, hn⟩ : ∃ n, (B K).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    have hBfin : (B K).Finite := (hfin.prod hfin).subset fun ⟨x, y⟩ ⟨s, hs, hx, hy, h1, h2⟩ =>
      ⟨⟨K.down_closed hs (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x), h1.ne⟩,
        ⟨K.down_closed hs (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y),
          h2.ne'⟩⟩
    by_cases hB : B K = ∅
    · refine ⟨K, rfl, fun σ hσ => ⟨σ, hσ, subset_rfl⟩, fun t ht => ?_, fun _ _ _ σ _ => Iff.rfl,
        fun σ hσ => ?_⟩
      · exact t.powerset.finite_toSet.subset fun σ hσ =>
          Finset.mem_powerset.2 (subset_of_convexHull_subset hσ.1 ht hσ.2)
      obtain ⟨a, ha⟩ := haff σ hσ
      have hsign : (∀ x ∈ σ, 0 ≤ a x) ∨ (∀ x ∈ σ, a x ≤ 0) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hcon
        rw [← ha (subset_convexHull ℝ _ hx)] at hx'
        rw [← ha (subset_convexHull ℝ _ hy)] at hy'
        exact (hB.subset (⟨σ, hσ, hx, hy, hx', hy'⟩ : (x, y) ∈ B K)).elim
      refine hsign.imp (fun h x hx => ?_) fun h x hx => ?_
      · rw [ha hx]
        exact convexHull_min (fun z hz => h z hz) ((convex_Ici (0 : ℝ)).affine_preimage a) hx
      · rw [ha hx]
        exact convexHull_min (fun z hz => h z hz) ((convex_Iic (0 : ℝ)).affine_preimage a) hx
    obtain ⟨⟨a, b⟩, s₀, hs₀, ha, hb, hla, hlb⟩ := Set.nonempty_iff_ne_empty.2 hB
    dsimp only at ha hb hla hlb
    have hab : a ≠ b := by
      rintro rfl
      exact lt_asymm hla hlb
    have hden : ψ a - ψ b < 0 := by linarith
    set θ := ψ a / (ψ a - ψ b) with hθ
    have h0 : 0 < θ := div_pos_of_neg_of_neg hla hden
    have h1 : θ < 1 := by
      rw [hθ, div_lt_one_of_neg hden]
      linarith
    have hseg : AffineMap.lineMap a b θ ∈ segment ℝ a b := by
      rw [segment_eq_image_lineMap]
      exact ⟨θ, ⟨h0.le, h1.le⟩, rfl⟩
    have hp : ψ (AffineMap.lineMap a b θ) = 0 := by
      obtain ⟨g, hg⟩ := haff s₀ hs₀
      rw [hg ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ha)
          (subset_convexHull ℝ _ hb) hseg), AffineMap.apply_lineMap,
        ← hg (subset_convexHull ℝ _ ha), ← hg (subset_convexHull ℝ _ hb),
        AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul, hθ]
      field_simp [hden.ne]
      ring
    set K₁ := K.splitEdge hab h0 h1
    have hrefine : ∀ σ ∈ K₁.faces, ∃ s ∈ K.faces,
        convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) := fun σ hσ =>
      exists_convexHull_subset_of_mem_faces_splitEdge hab h0 h1 hσ
    have hold : ∀ σ ∈ K₁.faces, ∀ v ∈ σ, v ≠ AffineMap.lineMap a b θ →
        ({v} : Finset E) ∈ K.faces := by
      intro σ hσ v hv hvp
      obtain ⟨s, hs, t, hts, -, hcase⟩ := exists_of_mem_faces_splitEdge hab h0 h1 hσ
      have hvt : v ∈ t := by
        rcases hcase with rfl | ⟨rfl, -, -⟩
        · exact hv
        · exact (Finset.mem_insert.1 hv).resolve_left hvp
      exact K.down_closed hs (Finset.singleton_subset_iff.2 (hts hvt))
        (Finset.singleton_nonempty v)
    have hsub : B K₁ ⊆ B K \ {(a, b)} := by
      rintro ⟨x, y⟩ ⟨σ, hσ, hx, hy, hlx, hly⟩
      obtain ⟨s', hs', t, hts, hnab, hcase⟩ := exists_of_mem_faces_splitEdge hab h0 h1 hσ
      have hxy : x ∈ t ∧ y ∈ t := by
        rcases hcase with rfl | ⟨rfl, -, -⟩
        · exact ⟨hx, hy⟩
        · exact ⟨(Finset.mem_insert.1 hx).resolve_left fun h => hlx.ne (h ▸ hp),
            (Finset.mem_insert.1 hy).resolve_left fun h => hly.ne' (h ▸ hp)⟩
      refine ⟨⟨s', hs', hts hxy.1, hts hxy.2, hlx, hly⟩, fun h => ?_⟩
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hnab (by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact hxy)
    have hlt : (B K₁).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (hsub.trans Set.sdiff_subset)).2
        ⟨(a, b), ⟨s₀, hs₀, ha, hb, hla, hlb⟩, fun h => (hsub h).2 rfl⟩) hBfin
    obtain ⟨K', hsp, href, hper, hkeep, hsign⟩ := ih _ hlt K₁
      (fun σ hσ => by
        obtain ⟨s, hs, hσs⟩ := hrefine σ hσ
        obtain ⟨g, hg⟩ := haff s hs
        exact ⟨g, hg.mono hσs⟩)
      (hfin.subset fun v hv => ⟨hold {v} hv.1 v (Finset.mem_singleton_self v) fun h =>
        hv.2 (h ▸ hp), hv.2⟩)
      rfl
    refine ⟨K', hsp.trans (space_splitEdge hab h0 h1), fun σ hσ => ?_, fun t ht => ?_,
      fun t ht hzero σ hσt => ?_, hsign⟩
    · obtain ⟨τ, hτ, hστ⟩ := href σ hσ
      obtain ⟨s, hs, hτs⟩ := hrefine τ hτ
      exact ⟨s, hs, hστ.trans hτs⟩
    · have hfin₁ : {τ ∈ K₁.faces | convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (t : Set E)}.Finite := by
        refine (insert (AffineMap.lineMap a b θ) t).powerset.finite_toSet.subset fun τ hτ =>
          Finset.mem_powerset.2 fun v hv => ?_
        by_cases hvp : v = AffineMap.lineMap a b θ
        · exact Finset.mem_insert.2 (Or.inl hvp)
        · exact Finset.mem_insert_of_mem (mem_of_singleton_mem_faces (hold τ hτ.1 v hv hvp) ht
            (hτ.2 (subset_convexHull ℝ _ hv)))
      refine (hfin₁.biUnion fun τ hτ => hper τ hτ.1).subset fun σ hσ => ?_
      obtain ⟨r, hr, hσr⟩ := href σ hσ.1
      have hc := mean_mem_openFace (K'.nonempty_of_mem_faces hσ.1)
      obtain ⟨τ, hτ, hcτ⟩ := exists_face_mem_openFace K₁
        (K₁.convexHull_subset_space hr (hσr (openFace_subset_convexHull σ hc)))
      refine mem_iUnion₂.2 ⟨τ, ⟨hτ, ?_⟩, hσ.1, convexHull_subset_of_openFace_mem hr hτ
        ((subset_convexHull ℝ _).trans hσr) hc (openFace_subset_convexHull τ hcτ)⟩
      obtain ⟨r', hr', hτr'⟩ := hrefine τ hτ
      exact convexHull_subset_of_openFace_mem hr' ht ((subset_convexHull ℝ _).trans hτr') hcτ
        (hσ.2 (openFace_subset_convexHull σ hc))
    · have hat : a ∉ t := fun h => hla.ne (hzero a (subset_convexHull ℝ _ h))
      have hbt : b ∉ t := fun h => hlb.ne' (hzero b (subset_convexHull ℝ _ h))
      have ht₁ : t ∈ K₁.faces := mem_faces_splitEdge_of_not_subset hab h0 h1 ht fun h =>
        hat (h (Finset.mem_insert_self a _))
      rw [hkeep t ht₁ hzero σ hσt]
      refine ⟨fun hσ => ?_, fun hσ => mem_faces_splitEdge_of_not_subset hab h0 h1 hσ fun h =>
        hat (subset_of_convexHull_subset hσ ht hσt (h (Finset.mem_insert_self a _)))⟩
      obtain ⟨s, hs, u, hus, -, hcase⟩ := exists_of_mem_faces_splitEdge hab h0 h1 hσ
      rcases hcase with rfl | ⟨rfl, has, hbs⟩
      · exact K.down_closed hs hus (K₁.nonempty_of_mem_faces hσ)
      · exfalso
        have hab' : ({a, b} : Finset E) ∈ K.faces :=
          K.down_closed hs (by simp [Finset.insert_subset_iff, has, hbs])
            (Finset.insert_nonempty a _)
        have hmem := K.inter_subset_convexHull hab' ht
          ⟨by simpa [convexHull_pair] using hseg,
            hσt (subset_convexHull ℝ _ (Finset.mem_insert_self _ u))⟩
        have hempty : (({a, b} : Finset E) : Set E) ∩ (t : Set E) = ∅ := by
          ext z
          simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
            mem_singleton_iff, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        rw [hempty, convexHull_empty] at hmem
        exact hmem

/-- A countable locally finite complex has a subdivision on whose faces finitely many affine
functions given on each face keep one sign. -/
theorem exists_subdivision_sign_locallyFinite (K : SimplicialComplex ℝ E) (hK : K.IsStarFinite)
    (hcount : K.faces.Countable) (H : Finset E → Set (E →ᵃ[ℝ] ℝ))
    (hH : ∀ s ∈ K.faces, (H s).Finite) :
    ∃ T : SimplicialComplex ℝ E, T.IsStarFinite ∧ T.IsSubdivisionOf K ∧
      ∀ σ ∈ T.faces, ∀ s ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) →
        ∀ ℓ ∈ H s, (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∨
          (∀ x ∈ convexHull ℝ (σ : Set E), ℓ x ≤ 0) := by
  classical
  -- the functions, extended by zero from the vertices of their face
  let Ψ : Finset E × (E →ᵃ[ℝ] ℝ) → E → ℝ := fun p =>
    vertexMap K fun v => if v ∈ p.1 then p.2 v else 0
  have hΨaff : ∀ p, ∀ t ∈ K.faces, ∃ a : E →ᵃ[ℝ] ℝ, (∀ v ∈ t, a v = if v ∈ p.1 then p.2 v else 0) ∧
      EqOn (Ψ p) a (convexHull ℝ (t : Set E)) := by
    intro p t ht
    obtain ⟨c, hc⟩ := exists_affineMap_weights K ht
    set a : E →ᵃ[ℝ] ℝ := (Finsupp.linearCombination ℝ
      fun v => if v ∈ p.1 then p.2 v else 0).toAffineMap.comp c
    have hav : ∀ v ∈ t, a v = if v ∈ p.1 then p.2 v else 0 := fun v hv => by
      have h := hc (Finsupp.single v 1)
        (subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hv))
      rw [weightedSum_single, one_smul] at h
      simp [a, h]
    refine ⟨a, hav, fun x hx => ?_⟩
    obtain ⟨-, -, hsum, hx'⟩ := bary_spec (K := K) ht hx
    have hax : a x = ∑ v ∈ t, bary K v x * a v := by
      conv_lhs => rw [← hx']
      exact affineMap_apply_sum_smul a t _ hsum
    simp only [Ψ]
    rw [vertexMap_eq_sum ht hx, hax]
    exact Finset.sum_congr rfl fun v hv => by rw [hav v hv, smul_eq_mul]
  -- enumerate the pairs
  set P : Set (Finset E × (E →ᵃ[ℝ] ℝ)) := {p | p.1 ∈ K.faces ∧ p.2 ∈ H p.1}
  have hP : P.Countable := Set.Countable.mono (s₂ := ⋃ s ∈ K.faces, Prod.mk s '' H s)
    (fun p hp => mem_iUnion₂.2 ⟨p.1, hp.1, p.2, hp.2, rfl⟩)
    (hcount.biUnion fun s hs => ((hH s hs).image _).countable)
  have := hP.to_subtype
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat P
  let ψ : ℕ → E → ℝ := fun n => if h : ∃ p : P, code p = n then Ψ h.choose else 0
  have hψcode : ∀ p : P, ψ (code p) = Ψ p := fun p => by
    have h : ∃ q : P, code q = code p := ⟨p, rfl⟩
    simp only [ψ, dif_pos h, hcode h.choose_spec]
  have hψaff : ∀ n, ∀ t ∈ K.faces, ∃ a : E →ᵃ[ℝ] ℝ, EqOn (ψ n) a (convexHull ℝ (t : Set E)) := by
    intro n t ht
    simp only [ψ]
    split_ifs with h
    · exact (hΨaff _ t ht).imp fun a ha => ha.2
    · exact ⟨0, fun x _ => rfl⟩
  have hΨzero : ∀ p, ∀ t ∈ K.faces, Disjoint p.1 t → ∀ x ∈ convexHull ℝ (t : Set E), Ψ p x = 0 :=
    fun p t ht hd x hx => by
      simp only [Ψ]
      rw [vertexMap_eq_sum ht hx]
      exact Finset.sum_eq_zero fun v hv => by simp [Finset.disjoint_right.1 hd hv]
  -- faces with a vertex in a given finite set
  have hstar : ∀ s ∈ K.faces, {t ∈ K.faces | ¬ Disjoint s t}.Finite := fun s hs =>
    (s.finite_toSet.biUnion fun v hv => hK v
      (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))).subset
      fun t ht => by
        obtain ⟨v, hvs, hvt⟩ := Finset.not_disjoint_iff.1 ht.2
        exact mem_iUnion₂.2 ⟨v, hvs, ht.1, hvt⟩
  have hψloc : ∀ t ∈ K.faces, {n | ∃ x ∈ convexHull ℝ (t : Set E), ψ n x ≠ 0}.Finite := by
    intro t ht
    have hfin : {p : P | ¬ Disjoint p.1.1 t}.Finite := by
      refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
      refine ((hstar t ht).biUnion fun s hs => (hH s hs.1).image (Prod.mk s)).subset ?_
      rintro _ ⟨p, hp, rfl⟩
      exact mem_iUnion₂.2 ⟨p.1.1, ⟨p.2.1, fun h => hp h.symm⟩, p.1.2, p.2.2, rfl⟩
    refine (hfin.image code).subset fun n ⟨x, hx, hne⟩ => ?_
    simp only [ψ] at hne
    split_ifs at hne with h
    · exact ⟨h.choose, fun hd => hne (hΨzero _ t ht hd x hx), h.choose_spec⟩
    · exact absurd rfl hne
  -- one step
  have step : ∀ (n : ℕ) (T : {T : SimplicialComplex ℝ E // T.IsSubdivisionOf K}),
      ∃ T' : {T : SimplicialComplex ℝ E // T.IsSubdivisionOf K},
        (∀ σ ∈ T'.1.faces, ∃ s ∈ T.1.faces,
          convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
        (∀ t ∈ K.faces, (∀ x ∈ convexHull ℝ (t : Set E), ψ n x = 0) → ∀ σ : Finset E,
          convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E) →
            (σ ∈ T'.1.faces ↔ σ ∈ T.1.faces)) ∧
        ∀ σ ∈ T'.1.faces, (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ψ n x) ∨
          (∀ x ∈ convexHull ℝ (σ : Set E), ψ n x ≤ 0) := by
    rintro n ⟨T, hsp, href, hper⟩
    obtain ⟨T', hsp', href', hper', hkeep, hsign⟩ := exists_subdivision_sign_step T (ψ := ψ n)
      (fun s hs => by
        obtain ⟨t, ht, hst⟩ := href s hs
        obtain ⟨a, ha⟩ := hψaff n t ht
        exact ⟨a, ha.mono hst⟩)
      (by
        by_cases h : ∃ p : P, code p = n
        · refine ((((hstar h.choose.1.1 h.choose.2.1).biUnion fun t ht => hper t ht.1).biUnion
            fun σ _ => σ.finite_toSet)).subset fun v hv => ?_
          obtain ⟨t, ht, hvt⟩ := href {v} hv.1
          have hne : ψ n v ≠ 0 := hv.2
          simp only [ψ, dif_pos h] at hne
          exact mem_iUnion₂.2 ⟨{v}, mem_iUnion₂.2 ⟨t, ⟨ht, fun hd =>
            hne (hΨzero _ t ht hd v (hvt (subset_convexHull ℝ _ (by simp))))⟩, hv.1, hvt⟩,
            by simp⟩
        · exact finite_empty.subset fun v hv => hv.2 (by simp only [ψ, dif_neg h]; rfl))
    have hsub : ∀ t ∈ K.faces, ∀ σ, σ ∈ T'.faces →
        convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E) → ∃ τ ∈ T.faces,
          convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (t : Set E) ∧
          convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (τ : Set E) := by
      intro t ht σ hσ hσt
      obtain ⟨r, hr, hσr⟩ := href' σ hσ
      have hc := mean_mem_openFace (T'.nonempty_of_mem_faces hσ)
      obtain ⟨τ, hτ, hcτ⟩ := exists_face_mem_openFace T
        (T.convexHull_subset_space hr (hσr (openFace_subset_convexHull σ hc)))
      obtain ⟨r', hr', hτr'⟩ := href τ hτ
      exact ⟨τ, hτ, convexHull_subset_of_openFace_mem hr' ht ((subset_convexHull ℝ _).trans hτr')
        hcτ (hσt (openFace_subset_convexHull σ hc)), convexHull_subset_of_openFace_mem hr hτ
        ((subset_convexHull ℝ _).trans hσr) hc (openFace_subset_convexHull τ hcτ)⟩
    refine ⟨⟨T', hsp'.trans hsp, fun σ hσ => ?_, fun t ht => ?_⟩, href', fun t ht hzero σ hσt => ?_,
      hsign⟩
    · obtain ⟨s, hs, hσs⟩ := href' σ hσ
      obtain ⟨t, ht, hst⟩ := href s hs
      exact ⟨t, ht, hσs.trans hst⟩
    · refine ((hper t ht).biUnion fun τ hτ => hper' τ hτ.1).subset fun σ hσ => ?_
      obtain ⟨τ, hτ, hτt, hστ⟩ := hsub t ht σ hσ.1 hσ.2
      exact mem_iUnion₂.2 ⟨τ, ⟨hτ, hτt⟩, hσ.1, hστ⟩
    · constructor
      · intro hσ
        obtain ⟨τ, hτ, hτt, hστ⟩ := hsub t ht σ hσ hσt
        exact (hkeep τ hτ (fun x hx => hzero x (hτt hx)) σ hστ).1 hσ
      · exact fun hσ => (hkeep σ hσ (fun x hx => hzero x (hσt hx)) σ subset_rfl).2 hσ
  choose next hnext₁ hnext₂ hnext₃ using step
  have hK₀ : K.IsSubdivisionOf K := ⟨rfl, fun s hs => ⟨s, hs, subset_rfl⟩, fun t ht =>
    t.powerset.finite_toSet.subset fun σ hσ =>
      Finset.mem_powerset.2 (subset_of_convexHull_subset hσ.1 ht hσ.2)⟩
  let T : ℕ → {T : SimplicialComplex ℝ E // T.IsSubdivisionOf K} :=
    fun n => Nat.rec ⟨K, hK₀⟩ next n
  -- within each face the sequence becomes constant
  have hstable : ∀ t ∈ K.faces, ∀ᶠ N in atTop, ∀ n ≥ N, ∀ σ : Finset E,
      convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E) →
        (σ ∈ (T n).1.faces ↔ σ ∈ (T N).1.faces) := by
    intro t ht
    obtain ⟨N₀, hN₀⟩ := (hψloc t ht).bddAbove
    filter_upwards [eventually_gt_atTop N₀] with N hN n hn σ hσ
    induction n, hn using Nat.le_induction with
    | base => exact Iff.rfl
    | succ n hNn ih =>
      rw [← ih]
      exact hnext₂ n (T n) t ht (fun x hx => by_contra fun hne =>
        absurd (hN₀ ⟨x, hx, hne⟩) (by omega)) σ hσ
  have hrefN : ∀ n m, n ≤ m → ∀ σ ∈ (T m).1.faces, ∃ s ∈ (T n).1.faces,
      convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun σ hσ => ⟨σ, hσ, subset_rfl⟩
    | succ m _ ih =>
      intro σ hσ
      obtain ⟨s, hs, hσs⟩ := hnext₁ m (T m) σ hσ
      obtain ⟨r, hr, hsr⟩ := ih s hs
      exact ⟨r, hr, hσs.trans hsr⟩
  let F : Set (Finset E) := {σ | ∀ᶠ n in atTop, σ ∈ (T n).1.faces}
  let L : SimplicialComplex ℝ E :=
    { faces := F
      isRelLowerSet_faces := fun σ hσ => by
        obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, σ ∈ (T n).1.faces from hσ).exists
        exact ⟨((T n).1.isRelLowerSet_faces hn).1, fun u hu hne =>
          (show ∀ᶠ n in atTop, σ ∈ (T n).1.faces from hσ).mono fun m hm =>
            (T m).1.down_closed hm hu hne⟩
      indep := fun hσ => by
        obtain ⟨n, hn⟩ := (hσ : ∀ᶠ n in atTop, _ ∈ (T n).1.faces).exists
        exact (T n).1.indep hn
      inter_subset_convexHull := fun hσ hτ => by
        obtain ⟨n, hn, hn'⟩ := ((hσ : ∀ᶠ n in atTop, _ ∈ (T n).1.faces).and hτ).exists
        exact (T n).1.inter_subset_convexHull hn hn' }
  have hsubL : ∀ σ ∈ L.faces, ∃ t ∈ K.faces,
      convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E) := fun σ hσ => by
    obtain ⟨n, hn⟩ := (hσ : ∀ᶠ n in atTop, σ ∈ (T n).1.faces).exists
    exact (T n).2.2.1 σ hn
  have hperL : ∀ t ∈ K.faces,
      {σ ∈ L.faces | convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set E)}.Finite := fun t ht => by
    obtain ⟨N, hN⟩ := (hstable t ht).exists
    refine ((T N).2.2.2 t ht).subset fun σ hσ => ⟨?_, hσ.2⟩
    obtain ⟨n, hn, hn'⟩ :=
      ((hσ.1 : ∀ᶠ n in atTop, σ ∈ (T n).1.faces).and (eventually_ge_atTop N)).exists
    exact (hN n hn' σ hσ.2).1 hn
  refine ⟨L, fun v hv => ?_, ⟨?_, hsubL, hperL⟩, fun σ hσ s hs hσs ℓ hℓ => ?_⟩
  · obtain ⟨r, hr, hvr⟩ := hsubL {v} hv
    have hvK : v ∈ K.space := K.convexHull_subset_space hr (hvr (subset_convexHull ℝ _ (by simp)))
    obtain ⟨u, hu, hvu⟩ := exists_face_mem_openFace K hvK
    obtain ⟨x₀, hx₀⟩ := K.nonempty_of_mem_faces hu
    have hfin := hK x₀
      (K.down_closed hu (Finset.singleton_subset_iff.2 hx₀) (Finset.singleton_nonempty x₀))
    refine (hfin.biUnion fun t ht => hperL t ht.1).subset fun σ hσ => ?_
    obtain ⟨t, ht, hσt⟩ := hsubL σ hσ.1
    exact mem_iUnion₂.2 ⟨t, ⟨ht, face_subset_of_mem hu ht hvu
      (hσt (subset_convexHull ℝ _ hσ.2)) hx₀⟩, hσ.1, hσt⟩
  · ext x
    simp only [mem_space_iff]
    constructor
    · rintro ⟨σ, hσ, hx⟩
      obtain ⟨t, ht, hσt⟩ := hsubL σ hσ
      exact ⟨t, ht, hσt hx⟩
    · rintro ⟨t, ht, hx⟩
      obtain ⟨N, hN⟩ := (hstable t ht).exists
      have hxN : x ∈ (T N).1.space := by
        rw [(T N).2.1]
        exact K.convexHull_subset_space ht hx
      obtain ⟨τ, hτ, hxτ⟩ := exists_face_mem_openFace (T N).1 hxN
      obtain ⟨r, hr, hτr⟩ := (T N).2.2.1 τ hτ
      have hτt := convexHull_subset_of_openFace_mem hr ht ((subset_convexHull ℝ _).trans hτr)
        hxτ hx
      exact ⟨τ, eventually_atTop.2 ⟨N, fun n hn => (hN n hn τ hτt).2 hτ⟩,
        openFace_subset_convexHull τ hxτ⟩
  · set p : P := ⟨(s, ℓ), hs, hℓ⟩
    obtain ⟨n, hn, hn'⟩ := ((hσ : ∀ᶠ n in atTop, σ ∈ (T n).1.faces).and
      (eventually_ge_atTop (code p + 1))).exists
    obtain ⟨τ, hτ, hστ⟩ := hrefN _ n hn' σ hn
    have heq : EqOn (ψ (code p)) ℓ (convexHull ℝ (s : Set E)) := by
      rw [hψcode p]
      obtain ⟨a, hav, ha⟩ := hΨaff p s hs
      intro x hx
      rw [ha hx]
      obtain ⟨-, -, hsum, hx'⟩ := bary_spec (K := K) hs hx
      rw [← hx', affineMap_apply_sum_smul a s _ hsum, affineMap_apply_sum_smul ℓ s _ hsum]
      exact Finset.sum_congr rfl fun v hv => by rw [hav v hv]; simp [p, hv]
    refine (hnext₃ _ _ τ hτ).imp (fun h x hx => ?_) fun h x hx => ?_
    · exact heq (hσs hx) ▸ h x (hστ hx)
    · exact heq (hσs hx) ▸ h x (hστ hx)

end Geometry.SimplicialComplex
