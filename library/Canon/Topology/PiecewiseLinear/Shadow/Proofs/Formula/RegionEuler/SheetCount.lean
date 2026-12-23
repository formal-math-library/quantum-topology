/-
The Euler characteristic of a sheet cut open.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SheetManifold
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.EulerChar

/-!
# Counting the faces of a sheet cut open

Cut open, a sheet keeps its triangles, its edges in two triangles and its vertices off the
singular set; a singular edge gets a copy in each of its triangles of the sheet and a singular
vertex one in each arc.  An arc has two ends, so the copies of singular edges are as many as those
of singular vertices and cancel in the Euler characteristic.

## Main definitions

* `HandleCalculus.LineField.sheetEdges`, `HandleCalculus.LineField.sheetInner`: the edges in two
  triangles and the vertices off the singular set of a sheet.

## Main results

* `HandleCalculus.LineField.eulerChar_sheetSurface`
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} (hS : IsSpineComplex L) (t₀ : Finset E)

/-- The edges in just two triangles of the triangles of a sheet. -/
def sheetEdges : Finset (Finset E) :=
  ((sheet hS t₀).biUnion (Finset.powersetCard 2)).filter
    fun e => (trianglesAt hS.finite e).card = 2

/-- The vertices off the singular set of the triangles of a sheet. -/
def sheetInner : Finset E := by
  classical exact ((sheet hS t₀).biUnion id).filter (· ∉ singularSet hS.finite)

variable {hS t₀}

/-- Membership in the edges of a sheet. -/
theorem mem_sheetEdges {e : Finset E} :
    e ∈ sheetEdges hS t₀ ↔
      (∃ t ∈ sheet hS t₀, e ⊆ t) ∧ e.card = 2 ∧ (trianglesAt hS.finite e).card = 2 := by
  simp [sheetEdges, Finset.mem_powersetCard]
  tauto

/-- Membership in the inner vertices of a sheet. -/
theorem mem_sheetInner {v : E} :
    v ∈ sheetInner hS t₀ ↔ (∃ t ∈ sheet hS t₀, v ∈ t) ∧ v ∉ singularSet hS.finite := by
  simp [sheetInner]

/-- A branch vertex of a link is the other end of a singular edge. -/
theorem mem_branchVertices_linkEdges (hS : IsSpineComplex L) {v a : E} :
    a ∈ branchVertices (linkEdges hS.finite v) ↔
      a ≠ v ∧ ({v, a} : Finset E) ∈ L.faces ∧ (trianglesAt hS.finite {v, a}).card = 3 := by
  simp only [branchVertices, Finset.mem_filter, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨⟨f, hf, haf⟩, h2⟩
    obtain ⟨hvf, -, hff⟩ := (mem_linkEdges _).1 hf
    have hav : a ≠ v := fun e => hvf (e ▸ haf)
    obtain ⟨hef, hec⟩ := pair_mem_faces hff (Finset.mem_insert_self v f)
      (Finset.mem_insert_of_mem haf) hav
    rw [card_filter_linkEdges _ hav] at h2
    exact ⟨hav, hef,
      (IsSpineComplex.card_trianglesAt hS.finite hS hef hec).resolve_left h2⟩
  · rintro ⟨hav, hef, h3⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (trianglesAt hS.finite {v, a}).card)
    obtain ⟨⟨htf, ht3⟩, hsub⟩ := (mem_trianglesAt _).1 ht
    exact ⟨⟨t.erase v, erase_mem_linkEdges _ htf ht3 (hsub (by simp)),
      Finset.mem_erase.2 ⟨hav, hsub (by simp)⟩⟩, by rw [card_filter_linkEdges _ hav, h3]; omega⟩

/-- The two triangles at a corner on one singular edge are one. -/
theorem eq_of_corner_eq {t t' : Finset E} (ht : t ∈ sheet hS t₀) (ht' : t' ∈ sheet hS t₀) {v a : E}
    (hv : v ∈ t) (hv' : v ∈ t') (ha : a ∈ t) (ha' : a ∈ t') (hav : a ≠ v)
    (h3 : (trianglesAt hS.finite {v, a}).card = 3) (hc : corner hS t v = corner hS t' v) :
    t = t' := by
  obtain ⟨⟨htf, htc⟩, -⟩ := mem_sheet.1 ht
  obtain ⟨⟨htf', htc'⟩, -⟩ := mem_sheet.1 ht'
  obtain ⟨n, hn⟩ := hS.link v (L.down_closed htf (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v))
  have hb := (mem_branchVertices_linkEdges hS).2 ⟨hav, (pair_mem_faces htf hv ha hav).1, h3⟩
  have hn0 : n ≠ 0 := fun h0 => by
    have := Finset.card_pos.2 ⟨a, hb⟩
    rw [hn.card_branch, h0] at this
    omega
  have := hn.eq_of_linked_at hn0 hb (erase_mem_linkEdges _ htf htc hv)
    (Finset.mem_erase.2 ⟨hav, ha⟩) (Finset.mem_erase.2 ⟨hav, ha'⟩)
    ((corner_eq_iff htf' htc' hv').1 hc)
  rw [← Finset.insert_erase hv, this, Finset.insert_erase hv']

open scoped Classical in
/-- **An arc has two ends**: the singular corners are as many as the singular sides. -/
theorem card_singular_corners :
    ((sheetCorners hS t₀).filter fun c =>
        ∃ a, ({c.1, a} : Finset E) ∈ L.faces ∧ a ≠ c.1 ∧
          (trianglesAt hS.finite {c.1, a}).card = 3).card =
      (((sheet hS t₀).sigma fun t => t.powersetCard 2).filter
        fun q => (trianglesAt hS.finite q.2).card = 3).card := by
  classical
  set Q := ((sheet hS t₀).sigma fun t => t.powersetCard 2).filter
    fun q => (trianglesAt hS.finite q.2).card = 3
  set C := (sheetCorners hS t₀).filter fun c =>
    ∃ a, ({c.1, a} : Finset E) ∈ L.faces ∧ a ≠ c.1 ∧ (trianglesAt hS.finite {c.1, a}).card = 3
  have hQ : ∀ q ∈ Q, q.1 ∈ sheet hS t₀ ∧ q.2 ⊆ q.1 ∧ q.2.card = 2 ∧
      (trianglesAt hS.finite q.2).card = 3 := fun q hq => by
    obtain ⟨hq, h3⟩ := Finset.mem_filter.1 hq
    obtain ⟨ht, he⟩ := Finset.mem_sigma.1 hq
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.1 he
    exact ⟨ht, hs, hc, h3⟩
  set R := Q.sigma fun q => q.2
  have hR : R.card = 2 * Q.card := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun q hq => (hQ q hq).2.2.1, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hmaps : ∀ x ∈ R, corner hS x.1.1 x.2 ∈ C := fun x hx => by
    obtain ⟨hq, hv⟩ := Finset.mem_sigma.1 hx
    obtain ⟨ht, hsub, hc, h3⟩ := hQ _ hq
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hc
    have hef := L.down_closed (mem_sheet.1 ht).1.1 hsub (Finset.card_pos.1 (by omega))
    refine Finset.mem_filter.2 ⟨corner_mem ht (hsub hv), ?_⟩
    rw [he, Finset.mem_insert, Finset.mem_singleton] at hv
    rw [he] at hef h3
    rcases hv with hv | hv
    · exact ⟨b, by simpa [corner, hv] using hef, by simpa [corner, hv] using hab.symm,
        by simpa [corner, hv] using h3⟩
    · exact ⟨a, by simpa [corner, hv, Finset.pair_comm b a] using hef,
        by simpa [corner, hv] using hab, by simpa [corner, hv, Finset.pair_comm b a] using h3⟩
  have hfib : ∀ c ∈ C, (R.filter fun x => corner hS x.1.1 x.2 = c).card = 2 := by
    intro c hc
    obtain ⟨hc, a₀, ha₀f, ha₀, ha₀3⟩ := Finset.mem_filter.1 hc
    simp only [sheetCorners, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨t, ht, v, hv, rfl⟩ := hc
    simp only [corner] at ha₀f ha₀ ha₀3
    obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht
    set Γ := linkEdges hS.finite v with hΓ
    obtain ⟨n, hn⟩ := hS.link v (L.down_closed htf (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))
    have hn0 : n ≠ 0 := fun h0 => by
      have := Finset.card_pos.2 ⟨a₀, (mem_branchVertices_linkEdges hS).2 ⟨ha₀, ha₀f, ha₀3⟩⟩
      rw [hn.card_branch, h0] at this
      omega
    obtain ⟨a, b, hab, hends⟩ := hn.ends hn0 _ (erase_mem_linkEdges _ htf ht3 hv)
    rw [← Finset.card_pair hab]
    -- the other ends of the sides at this corner are the ends of the arc
    have key : ∀ x ∈ R.filter fun x => corner hS x.1.1 x.2 = corner hS t v,
        x.2 = v ∧ ∃ z ∈ ({a, b} : Finset E), z ≠ v ∧ x.1.2 = {v, z} := by
      intro x hx
      obtain ⟨hx, hxc⟩ := Finset.mem_filter.1 hx
      obtain ⟨hq, hxv⟩ := Finset.mem_sigma.1 hx
      obtain ⟨hs, hsub, hc2, h3⟩ := hQ _ hq
      have hv' : x.2 = v := congrArg Prod.fst hxc
      rw [hv'] at hxc hxv
      obtain ⟨z, hz, hzv⟩ := Finset.exists_mem_ne (show 1 < x.1.2.card by omega) v
      have he : x.1.2 = {v, z} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hxv (Finset.singleton_subset_iff.2 hz))
        (by rw [Finset.card_pair hzv.symm, hc2])).symm
      refine ⟨hv', z, ?_, hzv, he⟩
      obtain ⟨⟨hsf, hs3⟩, -⟩ := mem_sheet.1 hs
      have : z ∈ arcEnds Γ (t.erase v) :=
        ⟨(mem_branchVertices_linkEdges hS).2 ⟨hzv, (pair_mem_faces hsf (hsub hxv) (hsub hz) hzv).1,
          he ▸ h3⟩, x.1.1.erase v, ((corner_eq_iff hsf hs3 (hsub hxv)).1 hxc.symm),
          Finset.mem_erase.2 ⟨hzv, hsub hz⟩⟩
      rw [hends] at this
      simpa using this
    have hlift : ∀ z ∈ ({a, b} : Finset E), ∃ x ∈ R.filter fun x =>
        corner hS x.1.1 x.2 = corner hS t v, x.1.2 = {v, z} := by
      intro z hz
      have hz' : z ∈ arcEnds Γ (t.erase v) := hends ▸ by simpa using hz
      obtain ⟨hbz, f, harc, hzf⟩ := hz'
      obtain ⟨hzv, -, h3⟩ := (mem_branchVertices_linkEdges hS).1 hbz
      have hfΓ := ArcLinked.mem harc (erase_mem_linkEdges _ htf ht3 hv)
      obtain ⟨hvf, hfc, hff⟩ := (mem_linkEdges _).1 hfΓ
      obtain ⟨hsheet, -⟩ := insert_mem_sheet ht hv (mem_linkArc.2 ⟨hfΓ, harc⟩)
      refine ⟨⟨⟨insert v f, {v, z}⟩, v⟩, Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨
        Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hsheet, Finset.mem_powersetCard.2
          ⟨Finset.insert_subset_insert v (Finset.singleton_subset_iff.2 hzf),
            Finset.card_pair hzv.symm⟩⟩, h3⟩, by simp⟩, ?_⟩, rfl⟩
      refine ((corner_eq_iff hff (by rw [Finset.card_insert_of_notMem hvf, hfc])
        (Finset.mem_insert_self v f)).2 ?_).symm
      rwa [Finset.erase_insert hvf]
    choose! other hother using fun x hx => (key x hx).2
    refine Finset.card_nbij other (fun x hx => (hother x hx).1) (fun x hx y hy e => ?_)
      fun z hz => ?_
    · obtain ⟨hxv, -⟩ := key x hx
      obtain ⟨hyv, -⟩ := key y hy
      obtain ⟨-, hzv, hxe⟩ := hother x hx
      obtain ⟨-, -, hye⟩ := hother y hy
      rw [← e] at hye
      obtain ⟨hx, hxc⟩ := Finset.mem_filter.1 hx
      obtain ⟨hy, hyc⟩ := Finset.mem_filter.1 hy
      obtain ⟨hxs, hxsub, -, h3⟩ := hQ _ (Finset.mem_sigma.1 hx).1
      obtain ⟨hys, hysub, -, -⟩ := hQ _ (Finset.mem_sigma.1 hy).1
      rw [hxe] at hxsub h3
      rw [hye] at hysub
      rw [hxv] at hxc
      rw [hyv] at hyc
      have ht' := eq_of_corner_eq hxs hys (hxsub (by simp)) (hysub (by simp))
        (hxsub (by simp)) (hysub (by simp)) hzv h3 (hxc.trans hyc.symm)
      exact Sigma.ext (Sigma.ext ht' (heq_of_eq (hxe.trans hye.symm)))
        (heq_of_eq (hxv.trans hyv.symm))
    · obtain ⟨x, hx, he⟩ := hlift z hz
      obtain ⟨-, hzv, hxe⟩ := hother x hx
      refine ⟨x, hx, ?_⟩
      have : other x ∈ ({v, z} : Finset E) := he ▸ hxe ▸ by simp
      simpa [hzv] using this
  have hsum : R.card = ∑ c ∈ C, (R.filter fun x => corner hS x.1.1 x.2 = c).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hR] at hsum
  omega

/-- The faces of a sheet cut open with a given number of vertices. -/
private def cutFaces (hS : IsSpineComplex L) (t₀ : Finset E) (j : ℕ) :
    Finset (Finset (SheetSpace hS t₀)) := by
  classical
  exact ((sheet hS t₀).sigma fun t => t.powersetCard j).image
    fun q => q.2.image (cornerLift hS t₀ q.1)

/-- The sides of the triangles of a sheet in three triangles. -/
private def singularSides (hS : IsSpineComplex L) (t₀ : Finset E) :
    Finset (Σ _ : Finset E, Finset E) :=
  ((sheet hS t₀).sigma fun t => t.powersetCard 2).filter
    fun q => (trianglesAt hS.finite q.2).card = 3

open scoped Classical in
private theorem card_image_cornerLift {t : Finset E} (ht : t ∈ sheet hS t₀) {u : Finset E}
    (hu : u ⊆ t) : (u.image (cornerLift hS t₀ t)).card = u.card :=
  Finset.card_image_of_injOn ((injOn_cornerLift ht).mono (Finset.coe_subset.2 hu))

open scoped Classical in
private theorem mem_cutFaces {j : ℕ} {s : Finset (SheetSpace hS t₀)} :
    s ∈ cutFaces hS t₀ (j + 1) ↔ s ∈ (sheetSurface hS t₀).faces ∧ s.card = j + 1 := by
  simp only [cutFaces, Finset.mem_image, Finset.mem_sigma, Finset.mem_powersetCard, Sigma.exists]
  constructor
  · rintro ⟨t, u, ⟨ht, hu, hc⟩, rfl⟩
    exact ⟨mem_sheetSurface.2 ⟨t, ht, u, hu, Finset.card_pos.1 (by omega), rfl⟩,
      (card_image_cornerLift ht hu).trans hc⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨t, ht, u, hu, -, rfl⟩ := mem_sheetSurface.1 hs
    exact ⟨t, u, ⟨ht, hu, (card_image_cornerLift ht hu).symm.trans hc⟩, rfl⟩

private theorem eulerChar_eq_card_cutFaces : (sheetSurface hS t₀).eulerChar =
    ((cutFaces hS t₀ 1).card : ℤ) - (cutFaces hS t₀ 2).card + (cutFaces hS t₀ 3).card := by
  classical
  have hfin : (sheetSurface hS t₀).faces.Finite := finite_sheetSurface
  have hcard : ∀ s ∈ (sheetSurface hS t₀).faces, s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by
    intro s hs
    obtain ⟨t, ht, u, hu, hne, rfl⟩ := mem_sheetSurface.1 hs
    rw [card_image_cornerLift ht hu]
    have := (Finset.card_le_card hu).trans (mem_sheet.1 ht).1.2.le
    have := hne.card_pos
    omega
  have hF : hfin.toFinset = cutFaces hS t₀ 1 ∪ cutFaces hS t₀ 2 ∪ cutFaces hS t₀ 3 := by
    ext s
    simp only [Finite.mem_toFinset, Finset.mem_union, mem_cutFaces (j := 0),
      mem_cutFaces (j := 1), mem_cutFaces (j := 2)]
    refine ⟨fun hs => ?_, by tauto⟩
    rcases hcard s hs with h | h | h <;> simp [hs, h]
  have hd : ∀ {i j}, i ≠ j → Disjoint (cutFaces hS t₀ (i + 1)) (cutFaces hS t₀ (j + 1)) :=
    fun hij => Finset.disjoint_left.2 fun s h h' =>
      hij (Nat.succ_injective ((mem_cutFaces.1 h).2.symm.trans (mem_cutFaces.1 h').2))
  have hc : ∀ j, ∑ s ∈ cutFaces hS t₀ (j + 1), (-1 : ℤ) ^ (s.card + 1) =
      (-1) ^ j * (cutFaces hS t₀ (j + 1)).card := fun j => by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ) ^ j) fun s hs => by
      rw [(mem_cutFaces.1 hs).2]; ring, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [eulerChar_eq_sum _ hfin, hF, Finset.sum_union (Finset.disjoint_union_left.2
    ⟨hd (i := 0) (j := 2) (by norm_num), hd (i := 1) (j := 2) (by norm_num)⟩),
    Finset.sum_union (hd (i := 0) (j := 1) (by norm_num)), hc 0, hc 1, hc 2]
  ring

open scoped Classical in
private theorem card_cutFaces_three : (cutFaces hS t₀ 3).card = (sheet hS t₀).card := by
  refine (Finset.card_nbij (fun t => t.image (cornerLift hS t₀ t)) (fun t ht => ?_) ?_ ?_).symm
  · exact mem_cutFaces.2 ⟨mem_sheetSurface.2 ⟨t, ht, t, subset_rfl,
      Finset.card_pos.1 (by rw [(mem_sheet.1 ht).1.2]; omega), rfl⟩,
      (card_image_cornerLift ht subset_rfl).trans (mem_sheet.1 ht).1.2⟩
  · intro t ht t' ht' e
    have := congrArg (Finset.image (sheetProj hS t₀)) e
    simpa only [image_sheetProj_image ht subset_rfl,
      image_sheetProj_image ht' subset_rfl] using this
  · intro s hs
    obtain ⟨hs, hc⟩ := mem_cutFaces.1 hs
    obtain ⟨t, ht, u, hu, -, rfl⟩ := mem_sheetSurface.1 hs
    obtain rfl := Finset.eq_of_subset_of_card_le hu
      (by rw [(mem_sheet.1 ht).1.2, ← card_image_cornerLift ht hu, hc])
    exact ⟨u, ht, rfl⟩

open scoped Classical in
private theorem card_cutFaces_two :
    (cutFaces hS t₀ 2).card = (sheetEdges hS t₀).card + (singularSides hS t₀).card := by
  unfold cutFaces singularSides
  have hproj : ∀ q ∈ (sheet hS t₀).sigma fun t => t.powersetCard 2,
      (q.2.image (cornerLift hS t₀ q.1)).image (sheetProj hS t₀) = q.2 := fun q hq =>
    image_sheetProj_image (Finset.mem_sigma.1 hq).1
      (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hq).2).1
  rw [← Finset.card_filter_add_card_filter_not
    (p := fun s => (trianglesAt hS.finite (s.image (sheetProj hS t₀))).card = 2)]
  congr 1
  · refine Finset.card_nbij (Finset.image (sheetProj hS t₀)) (fun s hs => ?_) ?_ ?_
    · obtain ⟨hs, h2⟩ := Finset.mem_filter.1 hs
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
      rw [hproj q hq] at h2 ⊢
      exact mem_sheetEdges.2 ⟨⟨q.1, (Finset.mem_sigma.1 hq).1,
        (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hq).2).1⟩,
        (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hq).2).2, h2⟩
    · intro s hs s' hs' e
      obtain ⟨hs, h2⟩ := Finset.mem_filter.1 hs
      obtain ⟨hs', -⟩ := Finset.mem_filter.1 hs'
      obtain ⟨⟨t, u⟩, hq, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨⟨t', u'⟩, hq', rfl⟩ := Finset.mem_image.1 hs'
      rw [hproj _ hq] at e h2
      rw [hproj _ hq'] at e
      subst e
      obtain ⟨ht, hu⟩ := Finset.mem_sigma.1 hq
      obtain ⟨ht', hu'⟩ := Finset.mem_sigma.1 hq'
      obtain ⟨hu, hc⟩ := Finset.mem_powersetCard.1 hu
      obtain ⟨hu', -⟩ := Finset.mem_powersetCard.1 hu'
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
      obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht
      obtain ⟨⟨htf', ht3'⟩, -⟩ := mem_sheet.1 ht'
      have harc := arcLinked_of_card_two hS (t := t) (t' := t') (v := a) (x := b)
        ((mem_trianglesAt _).2 ⟨⟨htf, ht3⟩, hu⟩)
        ((mem_trianglesAt _).2 ⟨⟨htf', ht3'⟩, hu'⟩) hab.symm h2
      have ha : a ∈ ({a, b} : Finset E) := Finset.mem_insert_self a _
      refine Finset.image_congr fun x hx => ?_
      have hx' : x ∈ ({a, b} : Finset E) := Finset.mem_coe.1 hx
      exact lift_eq_of_arcLinked htf ht3 htf' ht3' (hu ha) (hu' ha) harc (hu hx') (hu' hx')
    · intro e he
      obtain ⟨⟨t, ht, hsub⟩, hc, h2⟩ := mem_sheetEdges.1 he
      have hq : (⟨t, e⟩ : Σ _ : Finset E, Finset E) ∈
          (sheet hS t₀).sigma fun t => t.powersetCard 2 :=
        Finset.mem_sigma.2 ⟨ht, Finset.mem_powersetCard.2 ⟨hsub, hc⟩⟩
      have hp := hproj _ hq
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
      refine ⟨_, ⟨⟨⟨t, e⟩, hq, rfl⟩, ?_⟩, hp⟩
      rw [hp]
      exact h2
  · symm
    refine Finset.card_nbij (fun q => q.2.image (cornerLift hS t₀ q.1)) (fun q hq => ?_) ?_ ?_
    · obtain ⟨hq, h3⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨q, hq, rfl⟩, by
        rw [hproj q hq, h3]; omega⟩
    · rintro ⟨t, u⟩ hq ⟨t', u'⟩ hq' e
      obtain ⟨hq, h3⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq', -⟩ := Finset.mem_filter.1 hq'
      have he := congrArg (Finset.image (sheetProj hS t₀)) e
      rw [hproj _ hq, hproj _ hq'] at he
      subst he
      obtain ⟨ht, hu⟩ := Finset.mem_sigma.1 hq
      obtain ⟨ht', hu'⟩ := Finset.mem_sigma.1 hq'
      obtain ⟨hu, hc⟩ := Finset.mem_powersetCard.1 hu
      obtain ⟨hu', -⟩ := Finset.mem_powersetCard.1 hu'
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
      dsimp only at e
      have hmem : cornerLift hS t₀ t a ∈ ({a, b} : Finset E).image (cornerLift hS t₀ t') := by
        rw [← e]
        exact Finset.mem_image_of_mem _ (by simp)
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hmem
      obtain rfl : x = a := by
        rw [← sheetProj_cornerLift ht' (hu' hx), hxe,
          sheetProj_cornerLift ht (hu (by simp))]
      obtain rfl := eq_of_corner_eq ht ht' (hu (by simp)) (hu' (by simp)) (hu (by simp))
        (hu' (by simp)) hab.symm h3
        ((cornerLift_eq_iff ht (hu (by simp)) ht' (hu' hx)).1 hxe.symm)
      rfl
    · intro s hs
      obtain ⟨hs, hn⟩ := Finset.mem_filter.1 hs
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
      rw [hproj q hq] at hn
      obtain ⟨ht, hu⟩ := Finset.mem_sigma.1 hq
      obtain ⟨hu, hc⟩ := Finset.mem_powersetCard.1 hu
      exact ⟨q, Finset.mem_filter.2 ⟨hq, (IsSpineComplex.card_trianglesAt hS.finite hS
        (L.down_closed (mem_sheet.1 ht).1.1 hu (Finset.card_pos.1 (by omega))) hc).resolve_left
          hn⟩, rfl⟩

open scoped Classical in
private theorem card_cutFaces_one :
    (cutFaces hS t₀ 1).card = (sheetInner hS t₀).card + (singularSides hS t₀).card := by
  have hS1 : (cutFaces hS t₀ 1).card = (sheetCorners hS t₀).card := by
    refine (Finset.card_nbij (fun c => {cornerPoint hS t₀ c}) (fun c hc => ?_) ?_ ?_).symm
    · simp only [sheetCorners, Finset.mem_biUnion, Finset.mem_image, Finset.mem_coe] at hc
      obtain ⟨t, ht, v, hv, rfl⟩ := hc
      exact Finset.mem_image.2 ⟨⟨t, {v}⟩, Finset.mem_sigma.2 ⟨ht, Finset.mem_powersetCard.2
        ⟨Finset.singleton_subset_iff.2 hv, Finset.card_singleton v⟩⟩,
        Finset.image_singleton _ _⟩
    · intro c hc c' hc' e
      simp only [sheetCorners, Finset.coe_biUnion, Finset.coe_image, mem_iUnion, mem_image]
        at hc hc'
      obtain ⟨t, ht, v, hv, rfl⟩ := hc
      obtain ⟨t', ht', v', hv', rfl⟩ := hc'
      exact (cornerLift_eq_iff ht hv ht' hv').1 (Finset.singleton_inj.1 e)
    · intro s hs
      obtain ⟨⟨t, u⟩, hq, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨ht, hu⟩ := Finset.mem_sigma.1 hq
      obtain ⟨hu, hc⟩ := Finset.mem_powersetCard.1 hu
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
      exact ⟨corner hS t v, corner_mem ht (hu (by simp)), (Finset.image_singleton _ _).symm⟩
  rw [hS1, singularSides, ← card_singular_corners, add_comm,
    ← Finset.card_filter_add_card_filter_not
    (s := sheetCorners hS t₀) (p := fun c => ∃ a, ({c.1, a} : Finset E) ∈ L.faces ∧ a ≠ c.1 ∧
      (trianglesAt hS.finite {c.1, a}).card = 3)]
  congr 1
  have hsing : ∀ {t v}, t ∈ sheet hS t₀ → v ∈ t → (v ∈ singularSet hS.finite ↔
      ∃ a, ({v, a} : Finset E) ∈ L.faces ∧ a ≠ v ∧
        (trianglesAt hS.finite {v, a}).card = 3) := by
    intro t v ht hv
    have hvf : ({v} : Finset E) ∈ L.faces := L.down_closed (mem_sheet.1 ht).1.1
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    obtain ⟨n, hn⟩ := hS.link v hvf
    rw [mem_singularSet_iff_ne_zero hS.finite hvf hn, ← hn.card_branch, ← Nat.pos_iff_ne_zero,
      Finset.card_pos]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, ((mem_branchVertices_linkEdges hS).1 ha).2.1,
        ((mem_branchVertices_linkEdges hS).1 ha).1, ((mem_branchVertices_linkEdges hS).1 ha).2.2⟩,
      fun ⟨a, hf, hne, h3⟩ => ⟨a, (mem_branchVertices_linkEdges hS).2 ⟨hne, hf, h3⟩⟩⟩
  refine Finset.card_nbij Prod.fst (fun c hc => ?_) ?_ ?_
  · obtain ⟨hc, hn⟩ := Finset.mem_filter.1 hc
    simp only [sheetCorners, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨t, ht, v, hv, rfl⟩ := hc
    exact mem_sheetInner.2 ⟨⟨t, ht, hv⟩, fun h => hn ((hsing ht hv).1 h)⟩
  · intro c hc c' hc' e
    obtain ⟨hc, hn⟩ := Finset.mem_filter.1 hc
    obtain ⟨hc', -⟩ := Finset.mem_filter.1 hc'
    simp only [sheetCorners, Finset.mem_biUnion, Finset.mem_image] at hc hc'
    obtain ⟨t, ht, v, hv, rfl⟩ := hc
    obtain ⟨t', ht', v', hv', rfl⟩ := hc'
    obtain rfl : v = v' := e
    obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht
    obtain ⟨⟨htf', ht3'⟩, -⟩ := mem_sheet.1 ht'
    have hvf : ({v} : Finset E) ∈ L.faces :=
      L.down_closed htf (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    obtain ⟨n, hnl⟩ := hS.link v hvf
    have hn0 : n = 0 := by_contra fun h0 =>
      hn ((hsing ht hv).1 ((mem_singularSet_iff_ne_zero hS.finite hvf hnl).2 h0))
    exact (corner_eq_iff htf' ht3' hv').2 (hnl.linked_of_count_zero hn0
      (erase_mem_linkEdges _ htf ht3 hv) (erase_mem_linkEdges _ htf' ht3' hv'))
  · intro v hv
    obtain ⟨⟨t, ht, hvt⟩, hns⟩ := mem_sheetInner.1 hv
    exact ⟨corner hS t v,
      Finset.mem_filter.2 ⟨corner_mem ht hvt, fun h => hns ((hsing ht hvt).2 h)⟩, rfl⟩

/-- **The Euler characteristic of a sheet cut open**: triangles less edges in two triangles plus
vertices off the singular set. -/
theorem eulerChar_sheetSurface :
    (sheetSurface hS t₀).eulerChar =
      ((sheet hS t₀).card : ℤ) - (sheetEdges hS t₀).card + (sheetInner hS t₀).card := by
  rw [eulerChar_eq_card_cutFaces, card_cutFaces_one, card_cutFaces_two,
    card_cutFaces_three]
  push_cast
  ring

end HandleCalculus.LineField

end
