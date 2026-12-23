/-
Houses on the maximal faces of a complex in a four-manifold.
-/
import Canon.Lemmas.SimplicialComplex.ConvexInFace
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.DerivedCollapse
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.Gadget
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SignedSubdivision
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces

/-!
# Houses on maximal faces

Let `TV` be a full subcomplex of dimension at most two of a triangulation `T` and let each maximal
face of `TV` be the first of a chain of faces of `T`, one of each size up to four.  The simplices
spanned by the maximal faces and the centres of the faces around them meet `TV` and each other in
`TV` only; a neighbourhood of `TV` collapses onto their union with `TV`, and each of them onto a
house.

* `HandleCalculus.Shadow.exists_flag_four`: the chains.
* `HandleCalculus.Shadow.IsConeData.exists_house`: the house on a maximal face.
* `HandleCalculus.Shadow.IsConeData.polyhedronCollapses_flagCones`: the collapse onto the simplices.
* `HandleCalculus.Shadow.IsConeData.exists_houses`: the houses, with their signs.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Metric

namespace HandleCalculus.Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T TV : SimplicialComplex ℝ E} {c : Finset E → E} {V : Set E}

omit [DecidableEq E] in
/-- A combination of points of a face, one inner point among them with positive weight, is inner. -/
theorem mem_openFace_of_pos {τ : Finset E} {ι : Type*} (s : Finset ι) {w : ι → ℝ} {p : ι → E}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, p i ∈ convexHull ℝ (τ : Set E)) {i₀ : ι} (h₀ : i₀ ∈ s) (hpos : 0 < w i₀)
    (hopen : p i₀ ∈ openFace τ) : ∑ i ∈ s, w i • p i ∈ openFace τ := by
  classical
  choose! a ha ha1 hae using fun i hi => Finset.mem_convexHull'.1 (hp i hi)
  obtain ⟨b, hb, hb1, hbe⟩ := hopen
  let a' : ι → E → ℝ := fun i => if i = i₀ then b else a i
  have h0 : ∀ i ∈ s, ∀ v ∈ τ, 0 ≤ a' i v := fun i hi v hv => by
    by_cases h : i = i₀
    · simpa [a', h] using (hb v hv).le
    · simpa [a', h] using ha i hi v hv
  have h1 : ∀ i ∈ s, ∑ v ∈ τ, a' i v = 1 ∧ ∑ v ∈ τ, a' i v • v = p i := fun i hi => by
    by_cases h : i = i₀
    · subst h; simp [a', hb1, hbe]
    · simp [a', h, ha1 i hi, hae i hi]
  refine ⟨fun v => ∑ i ∈ s, w i * a' i v, fun v hv => ?_, ?_, ?_⟩
  · exact Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (h0 i hi v hv))
      ⟨i₀, h₀, mul_pos hpos (by simpa [a'] using hb v hv)⟩
  · rw [Finset.sum_comm, ← hw1]
    exact Finset.sum_congr rfl fun i hi => by rw [← Finset.mul_sum, (h1 i hi).1, mul_one]
  · simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => by rw [← Finset.smul_sum, (h1 i hi).2]

/-- A face with at most three vertices of a four-manifold is below a chain of faces, one of each
size up to four. -/
theorem exists_flag_four [FiniteDimensional ℝ E] (hT : T.IsCombinatorialManifoldWithBoundary 4)
    {t : Finset E} (ht : t ∈ T.faces) (h3 : t.card ≤ 3) :
    ∃ C, IsFaceChain T C ∧ (∀ s ∈ C, t ⊂ s) ∧ C.card + t.card = 4 := by
  obtain ⟨u, hu, htu, hu5⟩ := exists_topFace hT ht
  induction hn : 3 - t.card generalizing t with
  | zero =>
    obtain ⟨z, hz, hzt⟩ := Finset.exists_mem_notMem_of_card_lt_card (show t.card < u.card by omega)
    have hT' := T.down_closed hu (Finset.insert_subset hz htu) (Finset.insert_nonempty z t)
    refine ⟨{insert z t}, ⟨by simpa using hT', by simp⟩, by simpa using Finset.ssubset_insert hzt,
      ?_⟩
    rw [Finset.card_singleton]
    omega
  | succ n ih =>
    obtain ⟨z, hz, hzt⟩ := Finset.exists_mem_notMem_of_card_lt_card (show t.card < u.card by omega)
    have hc := Finset.card_insert_of_notMem hzt
    have hT' : insert z t ∈ T.faces :=
      T.down_closed hu (Finset.insert_subset hz htu) (Finset.insert_nonempty _ _)
    obtain ⟨C, hC, hlt, hcard⟩ := ih hT' (by omega) (Finset.insert_subset hz htu) (by omega)
    refine ⟨insert (insert z t) C, ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hT', hC.1⟩, ?_⟩,
      (Finset.forall_mem_insert _ _ _).2 ⟨Finset.ssubset_insert hzt,
        fun s hs => (Finset.ssubset_insert hzt).trans (hlt s hs)⟩, ?_⟩
    · intro s hs r hr
      rcases Finset.mem_insert.1 hs with rfl | hs <;> rcases Finset.mem_insert.1 hr with rfl | hr
      exacts [Or.inl subset_rfl, Or.inl (hlt r hr).subset, Or.inr (hlt s hs).subset, hC.2 s hs r hr]
    · rw [Finset.card_insert_of_notMem fun h => (hlt _ h).ne rfl]
      omega

/-- The vertices of a face and the centres of a chain of larger faces are independent. -/
theorem affineIndependent_union_image [FiniteDimensional ℝ E] (hc : IsCentreMap T c) {t : Finset E}
    (ht : t ∈ T.faces) {C : Finset (Finset E)} (hC : IsFaceChain T C) (htC : ∀ s ∈ C, t ⊂ s) :
    AffineIndependent ℝ ((↑) : ↥(t ∪ C.image c) → E) ∧
      (t ∪ C.image c).card = C.card + t.card := by
  induction hn : C.card generalizing C with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    rw [Finset.image_empty, Finset.union_empty]
    exact ⟨T.indep ht, by simp⟩
  | succ n ih =>
    obtain ⟨τ, hτ, hle⟩ := hC.exists_top (Finset.card_pos.1 (by omega))
    obtain ⟨hind, hcard⟩ := ih (C := C.erase τ) (hC.mono (Finset.erase_subset _ _))
      (fun s hs => htC s (Finset.mem_of_mem_erase hs)) (by rw [Finset.card_erase_of_mem hτ]; omega)
    -- a vertex of the largest face in none of the others
    have hchain : IsFaceChain T (insert t (C.erase τ)) := by
      refine ⟨(Finset.forall_mem_insert _ _ _).2
        ⟨ht, fun s hs => hC.1 s (Finset.mem_of_mem_erase hs)⟩, fun s hs r hr => ?_⟩
      rcases Finset.mem_insert.1 hs with h | h <;> rcases Finset.mem_insert.1 hr with h' | h'
      · exact Or.inl (h.trans h'.symm).subset
      · exact Or.inl (h ▸ (htC r (Finset.mem_of_mem_erase h')).subset)
      · exact Or.inr (h' ▸ (htC s (Finset.mem_of_mem_erase h)).subset)
      · exact hC.2 s (Finset.mem_of_mem_erase h) r (Finset.mem_of_mem_erase h')
    obtain ⟨σ, hσ, hσle⟩ := hchain.exists_top (Finset.insert_nonempty _ _)
    obtain ⟨z, hzτ, hzσ⟩ : ∃ z ∈ τ, z ∉ σ := Finset.exists_of_ssubset (by
      rcases Finset.mem_insert.1 hσ with rfl | hσ
      · exact htC τ hτ
      · exact (hle σ (Finset.mem_of_mem_erase hσ)).ssubset_of_ne (Finset.ne_of_mem_erase hσ))
    have hστ : σ ⊆ τ := by
      rcases Finset.mem_insert.1 hσ with rfl | hσ
      exacts [(htC τ hτ).subset, hle σ (Finset.mem_of_mem_erase hσ)]
    obtain ⟨g, hg⟩ := exists_affine_interpolation (T.indep (hC.1 τ hτ))
      fun v => if v = z then (1 : ℝ) else 0
    let Z : AffineSubspace ℝ E := (affineSpan ℝ {(0 : ℝ)}).comap g.toAffineMap
    have hZ : ∀ y, y ∈ Z ↔ g y = 0 := fun y => by
      simp [Z, AffineSubspace.mem_comap]
    have hσZ : convexHull ℝ (σ : Set E) ⊆ Z := convexHull_min (fun v hv => (hZ v).2 (by
      rw [hg v (hστ hv), if_neg fun e : v = z => hzσ (e ▸ hv)])) Z.convex
    have hsub : ((t ∪ (C.erase τ).image c : Finset E) : Set E) ⊆ Z := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hy
      rcases hy with hy | ⟨s, hs, rfl⟩
      · exact hσZ (subset_convexHull ℝ _ (hσle t (Finset.mem_insert_self _ _) hy))
      · exact hσZ (convexHull_mono (Finset.coe_subset.2 (hσle s (Finset.mem_insert_of_mem hs)))
          (openFace_subset_convexHull s (hc s (hC.1 s (Finset.mem_of_mem_erase hs)))))
    have hpos : c τ ∉ Z := by
      obtain ⟨w, hw, hw1, hwe⟩ := hc τ (hC.1 τ hτ)
      rw [hZ, ← hwe]
      have := affineMap_apply_sum_smul g.toAffineMap τ w hw1
      rw [show g (∑ v ∈ τ, w v • v) = ∑ v ∈ τ, w v * g v from this,
        Finset.sum_congr rfl fun v hv => by rw [hg v hv]]
      simpa [hzτ] using (hw z hzτ).ne'
    have hnot : c τ ∉ t ∪ (C.erase τ).image c := fun h => hpos (hsub h)
    have heq : t ∪ C.image c = insert (c τ) (t ∪ (C.erase τ).image c) := by
      rw [← Finset.union_insert, ← Finset.image_insert, Finset.insert_erase hτ]
    rw [heq]
    refine ⟨?_, by rw [Finset.card_insert_of_notMem hnot, hcard]; omega⟩
    refine AffineIndependent.affineIndependent_of_notMem_span
      (i := (⟨c τ, Finset.mem_insert_self _ _⟩ : ↥(insert (c τ) (t ∪ (C.erase τ).image c)))) ?_ ?_
    · exact hind.comp_embedding ⟨fun y : { y : ↥(insert (c τ) (t ∪ (C.erase τ).image c)) //
          y ≠ ⟨c τ, Finset.mem_insert_self _ _⟩ } =>
        (⟨y.1.1, (Finset.mem_insert.1 y.1.2).resolve_left fun h => y.2 (Subtype.ext h)⟩ :
          ↥(t ∪ (C.erase τ).image c)),
        fun y z h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))⟩
    · refine fun h => hpos (affineSpan_le.2 ?_ h)
      rintro _ ⟨y, hy, rfl⟩
      exact hsub ((Finset.mem_insert.1 y.2).resolve_left fun e => hy (Subtype.ext e))

/-- The cone of a face and a chain of larger faces: the simplex of the vertices and the centres. -/
def flagCone (c : Finset E → E) (C : Finset (Finset E)) (t : Finset E) : Set E :=
  convexHull ℝ ((t ∪ C.image c : Finset E) : Set E)

/-- A full subcomplex of dimension at most two with a chain of larger faces, one of each size up to
four, around each of its maximal faces. -/
structure IsConeData (T TV : SimplicialComplex ℝ E) (c : Finset E → E) (V : Set E)
    (F : Finset E → Finset (Finset E)) : Prop where
  finite : T.faces.Finite
  centres : IsCentreMap T c
  mem_iff : ∀ s, s ∈ TV.faces ↔ s ∈ T.faces ∧ ↑s ⊆ V
  card_le : ∀ s ∈ TV.faces, s.card ≤ 3
  flag : ∀ t, Maximal (· ∈ TV.faces) t →
    IsFaceChain T (F t) ∧ (∀ s ∈ F t, t ⊂ s) ∧ (F t).card + t.card = 4

variable {F : Finset E → Finset (Finset E)} {t : Finset E}

omit [DecidableEq E] in
/-- There are faces around a maximal one. -/
theorem IsConeData.nonempty_flag (h : IsConeData T TV c V F) (ht : Maximal (· ∈ TV.faces) t) :
    (F t).Nonempty := by
  have h3 := h.card_le t ht.prop
  have h4 := (h.flag t ht).2.2
  exact Finset.card_pos.1 (by omega)

/-- The maximal face is what the faces around it have in `V`. -/
theorem IsConeData.mem_of_mem_V (h : IsConeData T TV c V F) (ht : Maximal (· ∈ TV.faces) t)
    {s : Finset E} (hs : s ∈ F t) {z : E} (hz : z ∈ s) (hzV : z ∈ V) : z ∈ t := by
  obtain ⟨hC, hlt, -⟩ := h.flag t ht
  refine ht.le_of_ge ((h.mem_iff (insert z t)).2 ⟨T.down_closed (hC.1 s hs)
    (Finset.insert_subset hz (hlt s hs).subset) (Finset.insert_nonempty _ _), ?_⟩)
    (Finset.subset_insert z t) (Finset.mem_insert_self z t)
  rw [Finset.coe_insert]
  exact insert_subset hzV ((h.mem_iff t).1 ht.prop).2

/-- An inner point of a face around a maximal one is off the subcomplex. -/
theorem IsConeData.notMem_space (h : IsConeData T TV c V F) (ht : Maximal (· ∈ TV.faces) t)
    {s : Finset E} (hs : s ∈ F t) {x : E} (hx : x ∈ openFace s) : x ∉ TV.space := fun hx' => by
  obtain ⟨hC, hlt, -⟩ := h.flag t ht
  obtain ⟨r, hr, hxr⟩ := mem_space_iff.1 hx'
  have hsub := face_subset_of_mem (hC.1 s hs) ((h.mem_iff r).1 hr).1 hx hxr
  exact (hlt s hs).not_subset fun z hz => h.mem_of_mem_V ht hs hz (((h.mem_iff r).1 hr).2 (hsub hz))

/-- Different maximal faces have different faces around them. -/
theorem IsConeData.eq_of_mem_openFace (h : IsConeData T TV c V F) {u : Finset E}
    (ht : Maximal (· ∈ TV.faces) t) (hu : Maximal (· ∈ TV.faces) u) {s r : Finset E}
    (hs : s ∈ F t) (hr : r ∈ F u) {x : E} (hxs : x ∈ openFace s) (hxr : x ∈ openFace r) :
    t = u := by
  have he := face_eq_of_mem_openFace ((h.flag t ht).1.1 s hs) ((h.flag u hu).1.1 r hr) hxs hxr
  subst he
  exact Finset.Subset.antisymm
    (fun z hz => h.mem_of_mem_V hu hr (((h.flag t ht).2.1 s hs).subset hz)
      (((h.mem_iff t).1 ht.prop).2 hz))
    fun z hz => h.mem_of_mem_V ht hs (((h.flag u hu).2.1 s hr).subset hz)
      (((h.mem_iff u).1 hu.prop).2 hz)

/-- A point of a cone is in its face or inside one of the faces around it. -/
theorem IsConeData.mem_flagCone (h : IsConeData T TV c V F) (ht : Maximal (· ∈ TV.faces) t) {x : E}
    (hx : x ∈ flagCone c (F t) t) :
    x ∈ convexHull ℝ (t : Set E) ∨ ∃ s ∈ F t, x ∈ openFace s := by
  obtain ⟨hC, hlt, -⟩ := h.flag t ht
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  set P := t ∪ (F t).image c
  have hfilter : ∑ v ∈ P with w v ≠ 0, w v • v = ∑ v ∈ P, w v • v :=
    Finset.sum_filter_of_ne fun v _ hv hv0 => hv (by rw [hv0, zero_smul])
  have hfilter1 : ∑ v ∈ P with w v ≠ 0, w v = 1 := hw1 ▸ Finset.sum_filter_ne_zero P
  have hw' : ∀ v ∈ P.filter (w · ≠ 0), 0 ≤ w v := fun v hv => hw v (Finset.mem_filter.1 hv).1
  rw [← hfilter]
  rcases ((F t).filter fun s => w (c s) ≠ 0).eq_empty_or_nonempty with he | hne
  · refine Or.inl ((convex_convexHull ℝ _).sum_mem hw' hfilter1 fun v hv => ?_)
    obtain ⟨hv, hv0⟩ := Finset.mem_filter.1 hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact subset_convexHull ℝ _ hv
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
      exact absurd (Finset.mem_filter.2 ⟨hs, hv0⟩) (he ▸ Finset.notMem_empty s)
  · obtain ⟨s, hs, hle⟩ := (hC.mono (Finset.filter_subset _ _)).exists_top hne
    obtain ⟨hs, hs0⟩ := Finset.mem_filter.1 hs
    have hcP : c s ∈ P := Finset.mem_union_right _ (Finset.mem_image_of_mem c hs)
    refine Or.inr ⟨s, hs, mem_openFace_of_pos _ hw' hfilter1 (fun v hv => ?_)
      (Finset.mem_filter.2 ⟨hcP, hs0⟩) ((hw _ hcP).lt_of_ne' hs0) (h.centres s (hC.1 s hs))⟩
    obtain ⟨hv, hv0⟩ := Finset.mem_filter.1 hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact subset_convexHull ℝ _ ((hlt s hs).subset hv)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hv
      exact convexHull_mono (Finset.coe_subset.2 (hle r (Finset.mem_filter.2 ⟨hr, hv0⟩)))
        (openFace_subset_convexHull r (h.centres r (hC.1 r hr)))

/-- A cone meets the subcomplex in its face. -/
theorem IsConeData.mem_of_mem_space (h : IsConeData T TV c V F) (ht : Maximal (· ∈ TV.faces) t)
    {x : E} (hx : x ∈ flagCone c (F t) t) (hxX : x ∈ TV.space) : x ∈ convexHull ℝ (t : Set E) :=
  (h.mem_flagCone ht hx).resolve_right fun ⟨_, hs, ho⟩ => h.notMem_space ht hs ho hxX

/-- Two cones meet in the subcomplex. -/
theorem IsConeData.mem_space_of_mem (h : IsConeData T TV c V F) {u : Finset E}
    (ht : Maximal (· ∈ TV.faces) t) (hu : Maximal (· ∈ TV.faces) u) (htu : t ≠ u) {x : E}
    (hxt : x ∈ flagCone c (F t) t) (hxu : x ∈ flagCone c (F u) u) : x ∈ TV.space := by
  rcases h.mem_flagCone ht hxt with hx | ⟨s, hs, hxs⟩
  · exact TV.convexHull_subset_space ht.prop hx
  rcases h.mem_flagCone hu hxu with hx | ⟨r, hr, hxr⟩
  · exact TV.convexHull_subset_space hu.prop hx
  · exact absurd (h.eq_of_mem_openFace ht hu hs hr hxs hxr) htu

/-- A cone collapses onto a signed complex with its face, of which each face meets the subcomplex
in a face of that face. -/
theorem IsConeData.exists_house [FiniteDimensional ℝ E] (h : IsConeData T TV c V F)
    (ht : Maximal (· ∈ TV.faces) t) :
    ∃ H : SimplicialComplex ℝ E, H.faces.Finite ∧ IsSignedCore H ∧
      PolyhedronCollapses (flagCone c (F t) t) H.space ∧ t ∈ H.faces ∧
      ∀ a ∈ H.faces, ∀ x ∈ convexHull ℝ (a : Set E), x ∈ TV.space →
        x ∈ convexHull ℝ ((a ∩ t : Finset E) : Set E) := by
  obtain ⟨hC, hlt, hcard⟩ := h.flag t ht
  obtain ⟨s, hs⟩ := h.nonempty_flag ht
  have h3 := h.card_le t ht.prop
  obtain ⟨hind, hP⟩ :=
    affineIndependent_union_image h.centres ((h.mem_iff t).1 ht.prop).1 hC hlt
  set P := t ∪ (F t).image c with hPdef
  have hsP : c s ∈ P := Finset.mem_union_right _ (Finset.mem_image_of_mem c hs)
  have hst : c s ∉ t := fun hst =>
    h.notMem_space ht hs (h.centres s (hC.1 s hs)) (TV.subset_space ht.prop hst)
  obtain ⟨p, hp, hpP⟩ := exists_listing (t := P.erase (c s)) (by
    rw [Finset.card_erase_of_mem hsP]
    omega)
  have hpe : ∀ i, p i ≠ c s ∧ p i ∈ P := fun i =>
    Finset.mem_erase.1 (hpP ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
  let q : Fin 4 → E := ![p 0, p 1, p 2, c s]
  have hq3 : ({q 0, q 1, q 2} : Finset E) = P.erase (c s) := by
    rw [← hpP]
    ext z
    simp [q, Fin.exists_fin_succ, eq_comm]
  have hqP : ∀ i, q i ∈ P := by
    simp [Fin.forall_fin_succ, q, hpe, hsP]
  have hqi : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [q, hp.eq_iff, (hpe _).1, fun i => ((hpe i).1).symm]
  have hrange : range q = P := by
    rw [← Finset.insert_erase hsP, ← hpP]
    ext z
    simp [q, Fin.exists_fin_succ, eq_comm]
    tauto
  have hq : AffineIndependent ℝ q := hind.comp_embedding
    (⟨fun i => ⟨q i, hqP i⟩, fun i j hij => hqi (congrArg Subtype.val hij)⟩ : Fin 4 ↪ ↥P)
  obtain ⟨H, hH, hcore, hcol, hbot, hvert⟩ := Shadow.exists_house hq
  rw [hrange] at hcol
  refine ⟨H, hH, hcore, hcol, H.down_closed hbot ?_ (TV.nonempty_of_mem_faces ht.prop), ?_⟩
  · rw [hq3]
    exact fun z hz => Finset.mem_erase.2 ⟨fun e => hst (e ▸ hz), Finset.mem_union_left _ hz⟩
  -- a function that vanishes on the face alone
  obtain ⟨g, hg⟩ := exists_affine_interpolation hind fun v => if v ∈ t then (0 : ℝ) else 1
  have hsum : ∀ (A : Finset E) (w : E → ℝ), ∑ v ∈ A, w v = 1 →
      g (∑ v ∈ A, w v • v) = ∑ v ∈ A, w v * g v := fun A w hw =>
    affineMap_apply_sum_smul g.toAffineMap A w hw
  have hge : ∀ y ∈ convexHull ℝ (P : Set E), 0 ≤ g y := fun y hy => by
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
    rw [hsum P w hw1]
    exact Finset.sum_nonneg fun v hv => mul_nonneg (hw v hv) (by rw [hg v hv]; split_ifs <;> simp)
  intro a ha x hx hxX
  have haP : ∀ v ∈ a, v ∈ convexHull ℝ (P : Set E) := fun v hv =>
    subset_of_polyhedronCollapses hcol (H.subset_space ha hv)
  have hpos : ∀ v ∈ a, v ∉ t → 0 < g v := fun v hva hvt => by
    rcases hvert a ha v hva with hv | ⟨w, hw, hw1, hw3, rfl⟩
    · rw [hq3] at hv
      rw [hg v (Finset.mem_of_mem_erase hv), if_neg hvt]
      exact one_pos
    · have hv := Finset.univ.map_affineCombination q w hw1 g.toAffineMap
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
        Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hv
      refine lt_of_lt_of_eq (Finset.sum_pos' (fun m _ => mul_nonneg (hw m)
        (hge _ (subset_convexHull ℝ _ (hqP m)))) ⟨3, Finset.mem_univ _, mul_pos hw3 ?_⟩) hv.symm
      rw [show q 3 = c s from rfl, hg _ hsP, if_neg hst]
      exact one_pos
  have hgx : g x = 0 := by
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 (h.mem_of_mem_space ht
      (subset_of_polyhedronCollapses hcol (H.convexHull_subset_space ha hx)) hxX)
    rw [hsum t w hw1]
    exact Finset.sum_eq_zero fun v hv => by
      rw [hg v (Finset.mem_union_left _ hv), if_pos hv, mul_zero]
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  rw [hsum a w hw1, Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
    mul_nonneg (hw v hv) (hge v (haP v hv))] at hgx
  have hzero : ∀ v ∈ a, v ∉ a ∩ t → w v = 0 := fun v hva hvt =>
    (mul_eq_zero.1 (hgx v hva)).resolve_right
      (hpos v hva fun hv => hvt (Finset.mem_inter.2 ⟨hva, hv⟩)).ne'
  refine Finset.mem_convexHull'.2 ⟨w, fun v hv => hw v (Finset.mem_inter.1 hv).1, ?_, ?_⟩
  · rw [← hw1]
    exact Finset.sum_subset Finset.inter_subset_left hzero
  · exact Finset.sum_subset Finset.inter_subset_left fun v hv hv' => by
      rw [hzero v hv hv', zero_smul]

/-- **The collapse onto the cones.** If the triangulation collapses onto the subcomplex, its space
collapses onto the union of the subcomplex and the cones on its triangles. -/
theorem IsConeData.polyhedronCollapses_flagCones (h : IsConeData T TV c V F)
    (hcol : Relation.ReflTransGen IsElementaryCollapse T TV) :
    PolyhedronCollapses T.space (TV.space ∪ ⋃ t : {t // Maximal (· ∈ TV.faces) t},
      flagCone c (F t) t) := by
  classical
  have hc := h.centres
  let P : Finset E → Prop := fun x => (∀ s ∈ T.faces, c s ∈ x → ↑s ⊆ V) ∨
    ∃ t, Maximal (· ∈ TV.faces) t ∧ ∀ s ∈ T.faces, c s ∈ x → s ⊆ t ∨ s ∈ F t
  let A : SimplicialComplex ℝ E := restrictFaces (derived T c hc) P
    fun _ _ hts hp => hp.imp (fun hp s hs hx => hp s hs (hts hx))
      fun ⟨t, h1, hp⟩ => ⟨t, h1, fun s hs hx => hp s hs (hts hx)⟩
  have hmemA : ∀ C, IsFaceChain T C → C.Nonempty → (C.image c ∈ A.faces ↔
      ((∀ s ∈ C, ↑s ⊆ V) ∨
        ∃ t, Maximal (· ∈ TV.faces) t ∧ ∀ s ∈ C, s ⊆ t ∨ s ∈ F t)) := fun C hC hne =>
    ⟨fun hx => hx.2.imp (fun hp s hs => hp s (hC.1 s hs) (Finset.mem_image_of_mem c hs))
      fun ⟨t, h1, hp⟩ => ⟨t, h1, fun s hs => hp s (hC.1 s hs) (Finset.mem_image_of_mem c hs)⟩,
    fun hp => ⟨⟨C, hC, hne, rfl⟩, hp.imp
      (fun hp s hs hx => hp s ((centre_mem_image_iff hc hC hs).1 hx))
      fun ⟨t, h1, hp⟩ => ⟨t, h1, fun s hs hx => hp s ((centre_mem_image_iff hc hC hs).1 hx)⟩⟩⟩
  have hmeet : ∀ t, Maximal (· ∈ TV.faces) t → ∀ s, s ∈ T.faces → s ⊆ t ∨ s ∈ F t →
      ∃ y ∈ s, y ∈ V := by
    intro t ht s hs hst
    rcases hst with hst | hst
    · obtain ⟨y, hy⟩ := T.nonempty_of_mem_faces hs
      exact ⟨y, hy, ((h.mem_iff t).1 ht.prop).2 (hst hy)⟩
    · obtain ⟨y, hy⟩ := TV.nonempty_of_mem_faces ht.prop
      exact ⟨y, ((h.flag t ht).2.1 s hst).subset hy, ((h.mem_iff t).1 ht.prop).2 hy⟩
  have hAN : A.faces ⊆ (derivedKept T TV c hc V).faces := by
    rintro x hx
    obtain ⟨C, hC, hne, rfl⟩ := id hx.1
    refine (mem_derivedKept hc).2 ⟨C, hC, hne, rfl, ?_⟩
    rcases (hmemA C hC hne).1 hx with hp | ⟨t, ht, hp⟩
    · exact Or.inl fun s hs => (h.mem_iff s).2 ⟨hC.1 s hs, hp s hs⟩
    · exact Or.inr fun s hs => hmeet t ht s (hC.1 s hs) (hp s hs)
  -- the chains to remove
  let Good : Finset (Finset E) → Prop := fun C => IsFaceChain T C ∧ (∀ s ∈ C, ∃ y ∈ s, y ∈ V) ∧
    (∃ s ∈ C, ¬ ↑s ⊆ V) ∧ ∀ t, Maximal (· ∈ TV.faces) t → ∃ s ∈ C, ¬ s ⊆ t ∧ s ∉ F t
  let IsFirst : Finset (Finset E) → Finset E → Prop := fun C r =>
    r ∈ C ∧ ¬ ↑r ⊆ V ∧ ∀ s ∈ C, ¬ ↑s ⊆ V → r ⊆ s
  let r : Finset (Finset E) → Finset E := fun C => if hr : ∃ r, IsFirst C r then hr.choose else ∅
  let e : Finset (Finset E) → Finset E := fun C => (r C).filter (· ∈ V)
  let B : ℕ := h.finite.toFinset.sup Finset.card
  let ℓ : Finset (Finset E) → ℕ := fun C => B - (r C).card
  have hr : ∀ C, Good C → IsFirst C (r C) := fun C hC => by
    have hex : ∃ r, IsFirst C r := by
      obtain ⟨s, hs, hsV⟩ := hC.2.2.1
      obtain ⟨m, hm, hmin⟩ := (C.filter fun s : Finset E => ¬ (s : Set E) ⊆ V).exists_min_image
        Finset.card ⟨s, Finset.mem_filter.2 ⟨hs, hsV⟩⟩
      obtain ⟨hmC, hmV⟩ := Finset.mem_filter.1 hm
      exact ⟨m, hmC, hmV, fun u hu huV => (hC.1.2 m hmC u hu).elim id fun hum =>
        (Finset.eq_of_subset_of_card_le hum (hmin u (Finset.mem_filter.2 ⟨hu, huV⟩))).ge⟩
    simp only [r, dif_pos hex]
    exact hex.choose_spec
  have hrB : ∀ C, Good C → (r C).card ≤ B := fun C hC =>
    Finset.le_sup (h.finite.mem_toFinset.2 (hC.1.1 _ (hr C hC).1))
  have hruniq : ∀ C D, Good C → Good D → (∀ s : Finset E, ¬ ↑s ⊆ V → (s ∈ C ↔ s ∈ D)) →
      e C = e D ∧ ℓ C = ℓ D := by
    intro C D hC hD hiff
    obtain ⟨h1, h2, h3⟩ := hr C hC
    obtain ⟨k1, k2, k3⟩ := hr D hD
    have he : r C = r D := (h3 _ ((hiff _ k2).2 k1) k2).antisymm (k3 _ ((hiff _ h2).1 h1) h2)
    simp [e, ℓ, he]
  have hface : ∀ C, Good C → e C ∈ T.faces ∧ ↑(e C) ⊆ V ∧ (e C).Nonempty ∧
      ∀ s ∈ C, s ⊆ e C ∨ e C ⊆ s := by
    intro C hC
    obtain ⟨h1, h2, h3⟩ := hr C hC
    obtain ⟨y, hy, hyV⟩ := hC.2.1 _ h1
    have hne : (e C).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hyV⟩⟩
    refine ⟨T.down_closed (hC.1.1 _ h1) (Finset.filter_subset _ _) hne,
      fun z hz => (Finset.mem_filter.1 hz).2, hne, fun s hs => ?_⟩
    by_cases hsV : ↑s ⊆ V
    · refine Or.inl fun z hz => Finset.mem_filter.2 ⟨?_, hsV hz⟩
      exact ((hC.1.2 s hs _ h1).resolve_right fun hrs =>
        h2 ((Finset.coe_subset.2 hrs).trans hsV)) hz
    · exact Or.inr ((Finset.filter_subset _ _).trans (h3 s hs hsV))
  have hins : ∀ C, Good C →
      Good (insert (e C) C) ∧ e (insert (e C) C) = e C ∧ ℓ (insert (e C) C) = ℓ C := by
    intro C hC
    obtain ⟨hef, heV, ⟨z, hz⟩, hcomp⟩ := hface C hC
    have hG : Good (insert (e C) C) := by
      refine ⟨⟨(Finset.forall_mem_insert _ _ _).2 ⟨hef, hC.1.1⟩, fun s hs u hu => ?_⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨⟨z, hz, heV hz⟩, hC.2.1⟩,
        hC.2.2.1.imp fun s hs => ⟨Finset.mem_insert_of_mem hs.1, hs.2⟩,
        fun t ht => (hC.2.2.2 t ht).imp fun s hs => ⟨Finset.mem_insert_of_mem hs.1, hs.2⟩⟩
      rcases Finset.mem_insert.1 hs with rfl | hs <;> rcases Finset.mem_insert.1 hu with rfl | hu
      exacts [Or.inl subset_rfl, (hcomp u hu).symm, hcomp s hs, hC.1.2 s hs u hu]
    exact ⟨hG, hruniq _ _ hG hC fun s hsV => by
      rw [Finset.mem_insert]; exact or_iff_right fun hse : s = e C => hsV (hse ▸ heV)⟩
  have hdel : ∀ C, Good C → e C ∈ C →
      Good (C.erase (e C)) ∧ e (C.erase (e C)) = e C ∧ ℓ (C.erase (e C)) = ℓ C := by
    intro C hC heC
    obtain ⟨hef, heV, -, -⟩ := hface C hC
    obtain ⟨h1, h2, h3⟩ := hr C hC
    have hrC : r C ∈ C.erase (e C) := Finset.mem_erase.2 ⟨fun he => h2 (he ▸ heV), h1⟩
    have hG : Good (C.erase (e C)) := by
      refine ⟨hC.1.mono (Finset.erase_subset _ _),
        fun s hs => hC.2.1 s (Finset.mem_of_mem_erase hs),
        ⟨r C, hrC, h2⟩, fun t ht => ?_⟩
      obtain ⟨s, hs, hst, hsF⟩ := hC.2.2.2 t ht
      by_cases hse : s = e C
      · refine ⟨r C, hrC, fun hrt => h2 ((Finset.coe_subset.2 hrt).trans
          ((h.mem_iff t).1 ht.prop).2), fun hrF => hst (hse ▸ fun z hz => ?_)⟩
        obtain ⟨hzr, hzV⟩ := Finset.mem_filter.1 hz
        exact h.mem_of_mem_V ht hrF hzr hzV
      · exact ⟨s, Finset.mem_erase.2 ⟨hse, hs⟩, hst, hsF⟩
    exact ⟨hG, hruniq _ _ hG hC fun s hsV => by
      rw [Finset.mem_erase]; exact and_iff_right fun hse : s = e C => hsV (hse ▸ heV)⟩
  let ch : Finset E → Finset (Finset E) := fun x => h.finite.toFinset.filter (c · ∈ x)
  have hch : ∀ C, IsFaceChain T C → ch (C.image c) = C := fun C hC => by
    ext s
    simp only [ch, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h' => (centre_mem_image_iff hc hC h'.1).1 h'.2,
      fun h' => ⟨hC.1 s h', Finset.mem_image_of_mem c h'⟩⟩
  have hout : ∀ C, IsFaceChain T C → C.Nonempty →
      C.image c ∈ (derivedKept T TV c hc V).faces → C.image c ∉ A.faces → Good C := by
    intro C hC hne hN hA
    rw [hmemA C hC hne, not_or] at hA
    obtain ⟨hA1, hA2⟩ := hA
    push Not at hA1 hA2
    obtain ⟨D, hD, -, hDC, hkept⟩ := (mem_derivedKept hc).1 hN
    obtain rfl : D = C := by rw [← hch C hC, ← hch D hD, hDC]
    refine ⟨hC, ?_, hA1, hA2⟩
    rcases hkept with hk | hk
    · obtain ⟨s, hs, hsV⟩ := hA1
      exact absurd ((h.mem_iff s).1 (hk s hs)).2 hsV
    · exact hk
  have htoggle : Relation.ReflTransGen IsElementaryCollapse (derivedKept T TV c hc V) A := by
    refine reflTransGen_collapse_of_toggle _ A ((finite_derived h.finite).subset fun _ hx => hx.1)
      hAN (fun x => c (e (ch x))) (fun x => ℓ (ch x)) ?_ ?_ ?_
    · intro x hx hxA
      obtain ⟨C, hC, hne, rfl, -⟩ := (mem_derivedKept hc).1 hx
      have hG := hout C hC hne hx hxA
      obtain ⟨hG', he, hℓ⟩ := hins C hG
      rw [hch C hC, ← Finset.image_insert, hch _ hG'.1, he, hℓ]
      exact ⟨(mem_derivedKept hc).2 ⟨_, hG'.1, Finset.insert_nonempty _ _, rfl, Or.inr hG'.2.1⟩,
        rfl, rfl⟩
    · intro x hx hxA hmem
      obtain ⟨C, hC, hne, rfl, -⟩ := (mem_derivedKept hc).1 hx
      have hG := hout C hC hne hx hxA
      rw [hch C hC] at hmem ⊢
      obtain ⟨hef, -, -, -⟩ := hface C hG
      have heC : e C ∈ C := (centre_mem_image_iff hc hC hef).1 hmem
      obtain ⟨hG', he, hℓ⟩ := hdel C hG heC
      obtain ⟨s, hs, -⟩ := hG'.2.2.1
      have himage : (C.image c).erase (c (e C)) = (C.erase (e C)).image c := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hy, s, hs, rfl⟩
          exact ⟨s, ⟨fun h' => hy (h' ▸ rfl), hs⟩, rfl⟩
        · rintro ⟨s, ⟨hse, hs⟩, rfl⟩
          exact ⟨fun h' => hse (hc.injOn (hC.1 s hs) (hC.1 _ heC) h'), s, hs, rfl⟩
      rw [himage, hch _ hG'.1, he, hℓ]
      refine ⟨(mem_derivedKept hc).2 ⟨_, hG'.1, ⟨s, hs⟩, rfl, Or.inr hG'.2.1⟩, ?_, rfl, rfl⟩
      rw [hmemA _ hG'.1 ⟨s, hs⟩, not_or]
      push Not
      exact ⟨hG'.2.2.1, hG'.2.2.2⟩
    · intro x hx y hy hxA hyA hxy
      obtain ⟨C, hC, hne, rfl, -⟩ := (mem_derivedKept hc).1 hx
      obtain ⟨D, hD, hne', rfl, -⟩ := (mem_derivedKept hc).1 hy
      have hGC := hout C hC hne hx hxA
      have hGD := hout D hD hne' hy hyA
      rw [hch C hC, hch D hD]
      have hCD : C ⊆ D := fun s hs =>
        (centre_mem_image_iff hc hD (hC.1 s hs)).1 (hxy (Finset.mem_image_of_mem c hs))
      obtain ⟨h1, h2, -⟩ := hr C hGC
      obtain ⟨-, -, k3⟩ := hr D hGD
      have hsub : r D ⊆ r C := k3 _ (hCD h1) h2
      have hcard := Finset.card_le_card hsub
      have hBC := hrB C hGC
      refine ⟨by simp only [ℓ]; omega, fun he => ?_⟩
      simp only [ℓ] at he
      simp only [e, Finset.eq_of_subset_of_card_le hsub (by omega)]
  refine ⟨derived T c hc, A, finite_derived h.finite, (isSubdivision_derived hc).space_eq, ?_,
    (reflTransGen_derivedKept hcol h.finite hc fun s hs hsV => (h.mem_iff s).2 ⟨hs, hsV⟩).trans
      htoggle⟩
  -- the space of the cones
  have hchain : ∀ u ∈ T.faces, ∀ y ∈ convexHull ℝ (u : Set E),
      ∃ C, IsFaceChain T C ∧ C.Nonempty ∧ (∀ s ∈ C, s ⊆ u) ∧
        y ∈ convexHull ℝ ((C.image c : Finset E) : Set E) := fun u hu y hy => by
    obtain ⟨s, hsu, hs, hys⟩ := exists_mem_openFace hy
    obtain ⟨C, hC, hne, hle, hyC⟩ :=
      exists_chain_mem_convexHull hc (T.down_closed hu hsu hs) hys
    exact ⟨C, hC, hne, fun r hr => (hle r hr).trans hsu, hyC⟩
  refine Subset.antisymm (fun y hy => ?_) (union_subset (fun y hy => ?_) (iUnion_subset ?_))
  · obtain ⟨x, hx, hyx⟩ := mem_space_iff.1 hy
    obtain ⟨C, hC, hne, rfl⟩ := id hx.1
    rcases (hmemA C hC hne).1 hx with hp | ⟨t, ht, hp⟩
    · refine Or.inl ?_
      obtain ⟨u, hu, hle⟩ := hC.exists_top hne
      refine TV.convexHull_subset_space ((h.mem_iff u).2 ⟨hC.1 u hu, hp u hu⟩)
        (convexHull_min ?_ (convex_convexHull ℝ _) hyx)
      intro z hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
      exact convexHull_mono (Finset.coe_subset.2 (hle s hs))
        (openFace_subset_convexHull s (hc s (hC.1 s hs)))
    · refine Or.inr (mem_iUnion.2 ⟨⟨t, ht⟩, convexHull_min ?_ (convex_convexHull ℝ _) hyx⟩)
      intro z hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
      rcases hp s hs with hst | hsF
      · exact convexHull_mono (Finset.coe_subset.2 (hst.trans Finset.subset_union_left))
          (openFace_subset_convexHull s (hc s (hC.1 s hs)))
      · exact subset_convexHull ℝ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem c hsF))
  · obtain ⟨u, hu, hyu⟩ := mem_space_iff.1 hy
    obtain ⟨hu', huV⟩ := (h.mem_iff u).1 hu
    obtain ⟨C, hC, hne, hle, hyC⟩ := hchain u hu' y hyu
    exact mem_space_iff.2 ⟨_, (hmemA C hC hne).2 (Or.inl fun s hs =>
      (Finset.coe_subset.2 (hle s hs)).trans huV), hyC⟩
  · rintro ⟨t, ht⟩ x hx
    obtain ⟨hCF, hlt, -⟩ := h.flag t ht
    have ht' := ((h.mem_iff t).1 ht.prop).1
    rw [flagCone, Finset.coe_union, convexHull_union
      (Finset.coe_nonempty.2 (T.nonempty_of_mem_faces ht'))
      (Finset.coe_nonempty.2 ((h.nonempty_flag ht).image c))] at hx
    obtain ⟨y, hy, z, hz, hxyz⟩ := mem_convexJoin.1 hx
    obtain ⟨C, hC, hne, hle, hyC⟩ := hchain t ht' y hy
    have hle' : ∀ s ∈ C, ∀ u ∈ F t, s ⊆ u := fun s hs u hu => (hle s hs).trans (hlt u hu).subset
    have hC' : IsFaceChain T (C ∪ F t) := by
      refine ⟨fun s hs => (Finset.mem_union.1 hs).elim (hC.1 s) (hCF.1 s), fun s hs u hu => ?_⟩
      rcases Finset.mem_union.1 hs with hs | hs <;> rcases Finset.mem_union.1 hu with hu | hu
      exacts [hC.2 s hs u hu, Or.inl (hle' s hs u hu), Or.inr (hle' u hu s hs), hCF.2 s hs u hu]
    refine mem_space_iff.2 ⟨_, (hmemA _ hC' (hne.mono Finset.subset_union_left)).2 (Or.inr ⟨t, ht,
      fun s hs => (Finset.mem_union.1 hs).imp_left (hle s)⟩), ?_⟩
    have himage : ∀ {D}, D ⊆ C ∪ F t →
        convexHull ℝ ((D.image c : Finset E) : Set E) ⊆
          convexHull ℝ (((C ∪ F t).image c : Finset E) : Set E) := fun hD =>
      convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hD))
    exact (convex_convexHull ℝ _).segment_subset (himage Finset.subset_union_left hyC)
      (himage Finset.subset_union_right hz) hxyz

/-- **The houses.** The union of the subcomplex and the cones collapses onto a signed complex. -/
theorem IsConeData.exists_houses [FiniteDimensional ℝ E] (h : IsConeData T TV c V F) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ IsSignedCore L ∧
      PolyhedronCollapses (TV.space ∪ ⋃ t : {t // Maximal (· ∈ TV.faces) t},
        flagCone c (F t) t) L.space := by
  classical
  let ι := {t : Finset E // Maximal (· ∈ TV.faces) t}
  have hTV : TV.faces.Finite := h.finite.subset fun s hs => ((h.mem_iff s).1 hs).1
  have : Finite ι := (hTV.subset fun t (ht : Maximal (· ∈ TV.faces) t) => ht.prop).to_subtype
  choose H hH hcore hcol hbase key using fun i : ι => h.exists_house i.2
  have hmeet : ∀ i j : ι, i ≠ j → ∀ x ∈ (H i).space, x ∈ (H j).space → x ∈ TV.space :=
    fun i j hij x hi hj => h.mem_space_of_mem i.2 j.2 (fun e => hij (Subtype.ext e))
      (subset_of_polyhedronCollapses (hcol i) hi) (subset_of_polyhedronCollapses (hcol j) hj)
  -- the complex
  let L : SimplicialComplex ℝ E :=
    { faces := ⋃ i, (H i).faces
      indep := fun {s} hs =>
        let ⟨i, hi⟩ := mem_iUnion.1 hs
        (H i).indep hi
      isRelLowerSet_faces := fun s hs => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hs
        exact ⟨(H i).nonempty_of_mem_faces hi,
          fun u hus hu => mem_iUnion.2 ⟨i, (H i).down_closed hi hus hu⟩⟩
      inter_subset_convexHull := fun {a b} ha hb => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 ha
        obtain ⟨j, hj⟩ := mem_iUnion.1 hb
        by_cases hij : i = j
        · subst hij
          exact (H i).inter_subset_convexHull hi hj
        · rintro x ⟨hxa, hxb⟩
          have hX := hmeet i j hij x ((H i).convexHull_subset_space hi hxa)
            ((H j).convexHull_subset_space hj hxb)
          have ha' := key i a hi x hxa hX
          have hb' := key j b hj x hxb hX
          refine convexHull_mono (inter_subset_inter
            (Finset.coe_subset.2 Finset.inter_subset_left)
            (Finset.coe_subset.2 Finset.inter_subset_left)) (TV.inter_subset_convexHull
              (TV.down_closed i.2.prop Finset.inter_subset_right ?_)
              (TV.down_closed j.2.prop Finset.inter_subset_right ?_) ⟨ha', hb'⟩)
          exacts [Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, ha'⟩),
            Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hb'⟩)] }
  have hHL : ∀ i, (H i).faces ⊆ L.faces := fun i s hs => mem_iUnion.2 ⟨i, hs⟩
  have hfin : L.faces.Finite := finite_iUnion hH
  have hspace : L.space = TV.space ∪ ⋃ i, (H i).space := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨s, hs, hx⟩ := mem_space_iff.1 hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hs
      exact Or.inr ⟨i, (H i).convexHull_subset_space hi hx⟩
    · rintro (hx | ⟨i, hx⟩)
      · obtain ⟨s, hs, hx⟩ := mem_space_iff.1 hx
        obtain ⟨t, hst, ht⟩ := hTV.exists_le_maximal hs
        exact L.convexHull_subset_space (hHL ⟨t, ht⟩ (hbase ⟨t, ht⟩))
          (convexHull_mono (Finset.coe_subset.2 hst) hx)
      · obtain ⟨s, hs, hx⟩ := mem_space_iff.1 hx
        exact L.convexHull_subset_space (hHL i hs) hx
  -- a triangle belongs to one house
  have hown : ∀ i j : ι, ∀ a, a ∈ (H i).faces → a ∈ (H j).faces → a.card = 3 → i = j := by
    intro i j a hi hj h3
    by_contra hij
    have hv : ∀ k : ι, a ∈ (H k).faces → (∀ v ∈ a, v ∈ TV.space) → a = k.1 := fun k hk hX => by
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (h3 ▸ h.card_le k.1 k.2.prop)
      obtain ⟨z, hz⟩ := convexHull_nonempty_iff.1 ⟨v, key k {v} ((H k).down_closed hk
        (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)) v (by simp) (hX v hv)⟩
      obtain ⟨hzv, hzk⟩ := Finset.mem_inter.1 hz
      exact Finset.mem_singleton.1 hzv ▸ hzk
    have hX : ∀ v ∈ a, v ∈ TV.space := fun v hv =>
      hmeet i j hij v ((H i).subset_space hi hv) ((H j).subset_space hj hv)
    exact hij (Subtype.ext ((hv i hi hX).symm.trans (hv j hj hX)))
  have hcount : ∀ (i : ι) (x y : E), {t | t ∈ (H i).faces ∧ t.card = 3 ∧ x ∈ t ∧ y ∈ t}.ncard ≤
      {t | t ∈ L.faces ∧ t.card = 3 ∧ x ∈ t ∧ y ∈ t}.ncard := fun i x y =>
    Set.ncard_le_ncard (fun t ht => ⟨hHL i ht.1, ht.2⟩) (hfin.subset fun t ht => ht.1)
  have horder : ∀ v : Fin 3 → E, L.IsOrderedFace v → ∃ i, (H i).IsOrderedFace v := fun v hv =>
    (mem_iUnion.1 hv.2).imp fun i hi => ⟨hv.1, hi⟩
  have hunique : ∀ v : Fin 3 → E, ∀ i j, (H i).IsOrderedFace v → (H j).IsOrderedFace v → i = j :=
    fun v i j hi hj => hown i j _ hi.2 hj.2
      (by rw [Finset.card_image_of_injective _ hi.1]; simp)
  let O := fun i => (hcore i).orientable.some
  let f : (Fin 3 → E) → ℤ := fun v =>
    if hv : ∃ i, (H i).IsOrderedFace v then (O hv.choose).toFun v else 0
  have hf : ∀ v i, (H i).IsOrderedFace v → f v = (O i).toFun v := fun v i hi => by
    simp only [f, dif_pos (⟨i, hi⟩ : ∃ i, (H i).IsOrderedFace v)]
    rw [hunique v _ i (Exists.choose_spec (⟨i, hi⟩ : ∃ i, (H i).IsOrderedFace v)) hi]
  have hperm : ∀ (v : Fin 3 → E) (π : Equiv.Perm (Fin 3)) i,
      (H i).IsOrderedFace (v ∘ π) ↔ (H i).IsOrderedFace v := fun v π i => by
    have himg : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    exact ⟨fun hv => ⟨(Function.Injective.of_comp_iff' v π.bijective).1 hv.1, himg ▸ hv.2⟩,
      fun hv => ⟨hv.1.comp π.injective, himg.symm ▸ hv.2⟩⟩
  refine ⟨L, hfin, ⟨fun a ha => ?_, fun a ha => ?_, fun a b hab hmem => ?_, ⟨{
    toFun := f
    toFun_eq_zero := fun v hv => dif_neg fun ⟨i, hi⟩ => hv ⟨hi.1, hHL i hi.2⟩
    toFun_eq_one_or := fun v hv => ?_
    toFun_comp_perm := fun v π => ?_
    opposite := fun a b x y hab hns ha hb => ?_ }⟩⟩, hspace ▸ ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    exact (hcore i).card_le a hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    obtain ⟨t, ht, h3, hat⟩ := (hcore i).exists_triangle a hi
    exact ⟨t, hHL i ht, h3, hat⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    exact ((hcore i).two_le a b hab hi).trans (hcount i a b)
  · obtain ⟨i, hi⟩ := horder v hv
    exact hf v i hi ▸ (O i).toFun_eq_one_or v hi
  · by_cases hv : ∃ i, (H i).IsOrderedFace v
    · obtain ⟨i, hi⟩ := hv
      rw [hf v i hi, hf _ i ((hperm v π i).2 hi), (O i).toFun_comp_perm]
    · simp [f, hv, show ¬ ∃ i, (H i).IsOrderedFace (v ∘ π) from
        fun ⟨i, hi⟩ => hv ⟨i, (hperm v π i).1 hi⟩]
  · obtain ⟨i, hi⟩ := horder _ ha
    obtain ⟨j, hj⟩ := horder _ hb
    rw [hf _ i hi, hf _ j hj]
    have hxy : x ≠ y := fun e =>
      absurd (ha.1 (show ![a, x, y] 1 = ![a, x, y] 2 from e)) (by decide)
    have mkedge : ∀ (k : ι) a, (H k).IsOrderedFace ![a, x, y] →
        ({x, y} : Finset E) ∈ (H k).faces := fun k a hk =>
      (H k).down_closed hk.2 (by simp [Finset.insert_subset_iff, Fin.exists_fin_succ])
        (Finset.insert_nonempty _ _)
    by_cases hij : i = j
    · subst hij
      exact (O i).opposite a b x y hab (fun hs => hns ⟨hs.1, hs.2.trans
        (Set.encard_le_encard fun t ht => ⟨hHL i ht.1, ht.2⟩)⟩) hi hj
    · -- an edge of two houses is singular
      let A := fun k : ι => {t | t ∈ (H k).faces ∧ t.card = 3 ∧ x ∈ t ∧ y ∈ t}
      have hA : ∀ k, (A k).Finite := fun k => (hH k).subset fun t ht => ht.1
      refine absurd ⟨hxy, ?_⟩ hns
      refine le_trans ?_ (Set.encard_le_encard (s := A i ∪ A j)
        (union_subset (fun t ht => ⟨hHL i ht.1, ht.2⟩) fun t ht => ⟨hHL j ht.1, ht.2⟩))
      rw [← ((hA i).union (hA j)).cast_ncard_eq, Set.ncard_union_eq
        (disjoint_left.2 fun t hi hj => hij (hown i j t hi.1 hj.1 hi.2.1)) (hA i) (hA j)]
      exact_mod_cast (by norm_num : 3 ≤ 2 + 2).trans (add_le_add
        ((hcore i).two_le x y hxy (mkedge i a hi)) ((hcore j).two_le x y hxy (mkedge j b hj)))
  · exact polyhedronCollapses_iUnion hcol ⟨TV, hTV, rfl⟩
      (fun i x hx => (H i).convexHull_subset_space (hbase i) (h.mem_of_mem_space i.2 hx.1 hx.2))
      fun i j hij x hx => (H i).convexHull_subset_space (hbase i) (h.mem_of_mem_space i.2 hx.1
        (h.mem_space_of_mem i.2 j.2 (fun e => hij (Subtype.ext e)) hx.1 hx.2))

end HandleCalculus.Shadow
