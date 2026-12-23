/-
An elementary collapse seen by derived neighbourhoods.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereNhd
import Canon.Topology.PiecewiseLinear.Collapse

/-!
# An elementary collapse seen by derived neighbourhoods

In a derived complex an elementary collapse takes away the centres of two faces, and with either
of them put back the earlier centres in its link are cone ordered.  So, inside a manifold, the
derived neighbourhood of the complex before the collapse is carried onto the one after, fixing
what is left of the complex.

## Main results

* `HandleCalculus.exists_bijOn_insert`: one vertex more.
* `HandleCalculus.isConeOrdered_centres`: the orders.
* `HandleCalculus.exists_bijOn_collapse_step`: the collapse.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {T : SimplicialComplex ℝ E} {c : Finset E → E} {v : E} {m : ℕ}

/-- On the cell dual to a vertex the coordinate at the vertex is positive. -/
theorem bary_pos_of_mem_dualCell (hc : IsCentreMap T c) {y : E} (hy : y ∈ dualCell T c {v}) :
    0 < bary T v y := by
  obtain ⟨C, hC, hne, hCv, hyC⟩ := mem_dualCell.1 hy
  obtain ⟨l, hl, -, hl1, rfl⟩ := hc.exists_weights hC.1 hyC
  obtain ⟨t, ht, hle⟩ := hC.exists_top hne
  rw [bary_eq_vertexMap v (T.convexHull_subset_space (hC.1 t ht)
    (hc.bary_sum (hC.1 t ht) (fun s hs ↦ ⟨hC.1 s hs, hle s hs⟩) (fun s _ ↦ hl s) hl1).1),
    vertexMap_centre_sum hc hC hne (fun s _ ↦ hl s) hl1]
  have hpos : ∀ r ∈ C, 0 < vertexMap T (fun w ↦ if w = v then (1 : ℝ) else 0) (c r) := fun r hr ↦ by
    rw [← bary_eq_vertexMap v (openFace_subset_space (hC.1 r hr) (hc r (hC.1 r hr)))]
    exact (bary_pos_iff (hC.1 r hr) (hc r (hC.1 r hr)) v).2
      (Finset.singleton_subset_iff.1 (hCv r hr))
  by_contra hle0
  have hzero : ∀ r ∈ C, l r = 0 := fun r hr ↦ le_antisymm (not_lt.1 fun hlr ↦ hle0
    (Finset.sum_pos' (fun s hs ↦ mul_nonneg (hl s) (hpos s hs).le) ⟨r, hr, mul_pos hlr (hpos r hr)⟩))
    (hl r)
  rw [Finset.sum_eq_zero hzero] at hl1
  exact zero_ne_one hl1

/-- In a manifold an interior vertex whose link meets a set in a cone-ordered set is absorbed by
the neighbourhood of the set, fixing what lies off the open star of the vertex. -/
theorem exists_bijOn_insert (hT : T.IsCombinatorialManifoldWithBoundary (m + 2))
    (hc : IsCentreMap T c) (hv : {v} ∈ T.faces) (hint : v ∉ plBoundary (m + 2) T.space) {V : Set E}
    (hvV : v ∉ V)
    (hord : IsConeOrdered (T.link {v}) {w | w ∈ V ∧ {w} ∈ (T.link {v}).faces}) :
    ∀ Y : Set E, IsClosed Y → Y ⊆ derivedNhd T c V → Disjoint Y (dualCell T c {v}) →
      ∃ g : E → E, IsPiecewiseAffineBijOn g (derivedNhd T c (insert v V)) (derivedNhd T c V) ∧
        EqOn g id Y := by
  intro Y hYc hYV hY0
  obtain ⟨φ, hφ⟩ := exists_link_sphere hT hv hint
  have hlk := finite_link hT.1 {v}
  obtain ⟨d, hd⟩ := GluingSpines.exists_isCentreMap (T.link {v})
  obtain ⟨g, hg, hgN⟩ := exists_bijOn_meet hT.1 hc hd
  set L := T.link {v}
  let V₀ : Set E := {w | w ∈ V ∧ {w} ∈ L.faces}
  have hV₀ : derivedNhd L d V = derivedNhd L d V₀ :=
    derivedNhd_congr fun w hw ↦ ⟨fun h ↦ ⟨h, hw⟩, fun h ↦ h.1⟩
  have hV₀c : derivedNhd L d (insert v V)ᶜ = derivedNhd L d V₀ᶜ := derivedNhd_congr fun w hw ↦ by
    have hwv : w ≠ v := fun h ↦ by
      have := hw.2.1
      rw [h] at this
      exact Finset.disjoint_singleton.1 this rfl
    simp [V₀, hwv, hw]
  obtain ⟨hB₁, hB₂⟩ := isPLCell_derivedNhd hlk hφ hd hord
  rw [← hV₀, ← hV₀c] at hB₁ hB₂
  have hres : ∀ {S : Set E}, S ⊆ L.space → IsPiecewiseAffineBijOn g S (g '' S) := fun hS ↦
    ⟨hg.isPiecewiseAffineOn.mono hS, (hg.bijOn.injOn.mono hS).bijOn_image⟩
  have hins : v ∉ (insert v V)ᶜ := fun h ↦ h (mem_insert v V)
  set H := dualCell T c {v}
  have hA := hB₁.image (hres (derivedNhd_subset_space hd))
  have hA' := hB₂.image (hres (derivedNhd_subset_space hd))
  rw [hgN V hvV] at hA
  rw [hgN _ hins] at hA'
  set A := H ∩ derivedNhd T c V
  set A' := H ∩ derivedNhd T c (insert v V)ᶜ
  set R := g '' (derivedNhd L d V ∩ derivedNhd L d (insert v V)ᶜ)
  have hAA' : A ∩ A' = R := by
    rw [show A = g '' derivedNhd L d V from (hgN V hvV).symm,
      show A' = g '' derivedNhd L d (insert v V)ᶜ from (hgN _ hins).symm]
    exact (hg.bijOn.injOn.image_inter (derivedNhd_subset_space hd)
      (derivedNhd_subset_space hd)).symm
  have hW : IsPLCell (m + 1) H (A ∪ A') := by
    have h := isPLCell_dualCell hT.1 hc hv hφ
    rwa [show (upperLink T c hc {v}).space = A ∪ A' by
      rw [← hg.bijOn.image_eq, ← derivedNhd_union_compl hd (V := V₀), image_union, ← hV₀, ← hV₀c,
        hgN V hvV, hgN _ hins]] at h
  obtain ⟨K, hK, hKs⟩ := isCompactPolyhedron_derivedNhd (c := c) (V := V) hT.1
  have hAX : A ⊆ plBoundary (m + 2) K.space := hKs.symm ▸ fun y hy ↦
    (inter_subset_plBoundary_derivedNhd hT.1 hc (isPLManifoldSet_space hT)).1
      ⟨hy.2, subset_biUnion_of_mem (u := fun w ↦ dualCell T c {w}) (show v ∈ Vᶜ from hvV) hy.1⟩
  have hAY : A ⊆ Yᶜ := fun y hy hyY ↦ disjoint_left.1 hY0 hyY hy.1
  obtain ⟨k, -, hk, -, -, -, -, -, hfix⟩ := exists_absorb hK hW hA hA' hAA'
    (by rw [hKs, inter_comm]) hAX hYc.isOpen_compl hAY
  rw [hKs, union_comm, ← derivedNhd_insert] at hk
  exact ⟨k, hk, fun y hy ↦ hfix y ⟨hKs.symm ▸ hYV hy, fun h ↦ h hy⟩⟩

omit [FiniteDimensional ℝ E] in
/-- In the link of the centre of a simplex, a set of centres of proper faces is cone ordered when
it has that of a vertex and with each face that of the face spanned with the vertex. -/
theorem isConeOrdered_centres (hc : IsCentreMap T c) {σ : Finset E} (hσ : σ ∈ T.faces) {a : E}
    (S : Finset (Finset E)) (hS : ∀ r ∈ S, r ⊂ σ ∧ r.Nonempty) (haS : {a} ∈ S)
    (hins : ∀ r ∈ S, a ∉ r → insert a r ∈ S) :
    IsConeOrdered ((derived T c hc).link {c σ}) (c '' (S : Set (Finset E))) := by
  classical
  have hface : ∀ r ∈ S, r ∈ T.faces := fun r hr ↦
    T.down_closed hσ (hS r hr).1.subset (hS r hr).2
  -- chains of proper faces as faces of the link
  have hlink : ∀ {C : Finset (Finset E)}, C.Nonempty → IsFaceChain T C → (∀ r ∈ C, r ⊂ σ) →
      C.image c ∈ ((derived T c hc).link {c σ}).faces := fun {C} hne hC hlt ↦ by
    refine ⟨mem_derived.2 ⟨C, hC, hne, rfl⟩, Finset.disjoint_singleton_left.2 fun hm ↦ ?_,
      mem_derived.2 ⟨insert σ C, ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hσ, hC.1⟩, ?_⟩,
        Finset.insert_nonempty σ C, by rw [Finset.image_insert, Finset.insert_eq]⟩⟩
    · obtain ⟨r, hr, he⟩ := Finset.mem_image.1 hm
      exact (hlt r hr).ne (hc.injOn (hC.1 r hr) hσ he)
    · intro x hx y hy
      rcases Finset.mem_insert.1 hx with hx' | hx' <;> rcases Finset.mem_insert.1 hy with hy' | hy'
      · exact .inl (hx'.trans hy'.symm).le
      · exact .inr (hx'.symm ▸ (hlt y hy').subset)
      · exact .inl (hy'.symm ▸ (hlt x hx').subset)
      · exact hC.2 x hx' y hy'
  have hsing : ∀ r ∈ S, ({c r} : Finset E) ∈ ((derived T c hc).link {c σ}).faces := fun r hr ↦ by
    simpa using hlink (C := {r}) (Finset.singleton_nonempty r) ⟨by simpa using hface r hr, by simp⟩
      (by simpa using (hS r hr).1)
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  by_cases hone : S = {{a}}
  · rw [hone, Finset.coe_singleton, image_singleton]
    exact .single (hsing {a} haS)
  -- the face put down last, and the apex
  obtain ⟨r, hr, q, hq, hra, hrq, hins'⟩ : ∃ r ∈ S, ∃ q ∈ S.erase r, r ≠ {a} ∧
      (r ⊆ q ∨ q ⊆ r) ∧ (∀ s ∈ S.erase r, (s ⊆ r ∨ r ⊆ s) → (s ⊆ q ∨ q ⊆ s)) ∧
      ∀ s ∈ S.erase r, a ∉ s → insert a s ∈ S.erase r := by
    rcases (S.filter (a ∉ ·)).eq_empty_or_nonempty with he | he
    · have hall : ∀ s ∈ S, a ∈ s := fun s hs ↦ by_contra fun h ↦
        (Finset.notMem_empty s) (he ▸ (Finset.mem_filter.2 ⟨hs, h⟩ : s ∈ S.filter (a ∉ ·)))
      obtain ⟨r, hr, hne⟩ : ∃ r ∈ S, r ≠ {a} := by
        by_contra! h
        exact hone (Finset.eq_singleton_iff_unique_mem.2 ⟨haS, h⟩)
      refine ⟨r, hr, {a}, Finset.mem_erase.2 ⟨Ne.symm hne, haS⟩, hne,
        .inr (Finset.singleton_subset_iff.2 (hall r hr)), fun s hs _ ↦
          .inr (Finset.singleton_subset_iff.2 (hall s (Finset.mem_of_mem_erase hs))),
        fun s hs h ↦ absurd (hall s (Finset.mem_of_mem_erase hs)) h⟩
    · obtain ⟨r, hr, hmax⟩ := (S.filter (a ∉ ·)).exists_max_image Finset.card he
      obtain ⟨hrS, har⟩ := Finset.mem_filter.1 hr
      have hqr : insert a r ≠ r := fun h ↦ har (h ▸ Finset.mem_insert_self a r)
      refine ⟨r, hrS, insert a r, Finset.mem_erase.2 ⟨hqr, hins r hrS har⟩,
        fun h ↦ har (h ▸ Finset.mem_singleton_self a), .inl (Finset.subset_insert a r),
        fun s hs hsr ↦ ?_, fun s hs has ↦ Finset.mem_erase.2
          ⟨fun h ↦ har (h ▸ Finset.mem_insert_self a s), hins s (Finset.mem_of_mem_erase hs) has⟩⟩
      obtain ⟨hsne, hsS⟩ := Finset.mem_erase.1 hs
      by_cases has : a ∈ s
      · exact .inr (Finset.insert_subset has
          (hsr.resolve_left fun h ↦ har (h has)))
      · refine .inl ((hsr.resolve_right fun h ↦ hsne ?_).trans (Finset.subset_insert a r))
        exact (Finset.eq_of_subset_of_card_le h (hmax s (Finset.mem_filter.2 ⟨hsS, has⟩))).symm
  have ihS := ih (S.erase r).card (hn ▸ Finset.card_erase_lt_of_mem hr) (S.erase r)
    (fun s hs ↦ hS s (Finset.mem_of_mem_erase hs)) (Finset.mem_erase.2 ⟨Ne.symm hra, haS⟩)
    hins'.2 (fun s hs ↦ hface s (Finset.mem_of_mem_erase hs))
    (fun s hs ↦ hsing s (Finset.mem_of_mem_erase hs)) rfl
  have hqS := Finset.mem_of_mem_erase hq
  rw [← Finset.insert_erase hr, Finset.coe_insert, image_insert_eq]
  have hchain : ∀ {C : Finset (Finset E)}, C ⊆ S.erase r → IsFaceChain T (insert r C) →
      IsFaceChain T (insert r (insert q C)) := fun {C} hCS hC ↦ by
    refine ⟨fun s hs ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact hface _ hr
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact hface _ hqS
      · exact hC.1 s (Finset.mem_insert_of_mem hs)
    · have hqs : ∀ s ∈ C, s ⊆ q ∨ q ⊆ s := fun s hs ↦ hins'.1 s (hCS hs)
        (hC.2 s (Finset.mem_insert_of_mem hs) r (Finset.mem_insert_self r C))
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · exact .inl subset_rfl
      · exact hrq
      · exact hC.2 _ (Finset.mem_insert_self _ C) _ (Finset.mem_insert_of_mem hy)
      · exact hrq.symm
      · exact .inl subset_rfl
      · exact (hqs y hy).symm
      · exact hC.2 _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_self _ C)
      · exact hqs x hx
      · exact hC.2 _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_of_mem hy)
  have hmk : ∀ {C : Finset (Finset E)}, C.Nonempty → C ⊆ S.erase r → IsFaceChain T (insert r C) →
      C.image c ∈ (((derived T c hc).link {c σ}).link {c r}).faces := fun {C} hne hCS hC ↦ by
    refine ⟨hlink hne (hC.mono (Finset.subset_insert r C))
      (fun s hs ↦ (hS s (Finset.mem_of_mem_erase (hCS hs))).1),
      Finset.disjoint_singleton_left.2 fun hm ↦ ?_, ?_⟩
    · obtain ⟨s, hs, he⟩ := Finset.mem_image.1 hm
      have hsS := hCS hs
      rw [hc.injOn (hface s (Finset.mem_of_mem_erase hsS)) (hface r hr) he] at hsS
      exact Finset.notMem_erase r S hsS
    · rw [← Finset.insert_eq, ← Finset.image_insert]
      exact hlink (Finset.insert_nonempty r C) hC (fun s hs ↦ by
        rcases Finset.mem_insert.1 hs with rfl | hs
        exacts [(hS _ hr).1, (hS s (Finset.mem_of_mem_erase (hCS hs))).1])
  have hpair : IsFaceChain T (insert r (insert q ∅)) :=
    hchain (C := ∅) (Finset.empty_subset _) ⟨by simpa using hface r hr, by simp⟩
  refine .insert (a := c q) ihS (hsing r hr) ?_ (mem_image_of_mem c hq) ?_ fun u hu huS ↦ ?_
  · rintro ⟨s, hs, he⟩
    obtain ⟨hne, hsS⟩ := Finset.mem_erase.1 hs
    exact hne (hc.injOn (hface s hsS) (hface r hr) he)
  · simpa using hmk (C := {q}) (Finset.singleton_nonempty q) (Finset.singleton_subset_iff.2 hq)
      (by simpa using hpair)
  · obtain ⟨C, hC, hne, hCe⟩ := mem_derived.1 hu.2.2.1
    have hrC : c r ∈ C.image c := hCe ▸ Finset.mem_union_left u (Finset.mem_singleton_self _)
    have hrC' : r ∈ C := by
      obtain ⟨s, hs, he⟩ := Finset.mem_image.1 hrC
      exact hc.injOn (hC.1 s hs) (hface r hr) he ▸ hs
    have hru : c r ∉ u := Finset.disjoint_singleton_left.1 hu.2.1
    have hue : (C.erase r).image c = u := by
      ext z
      constructor
      · intro hz
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨hsr, hsC⟩ := Finset.mem_erase.1 hs
        have h : c s ∈ ({c r} : Finset E) ∪ u := hCe.symm ▸ Finset.mem_image_of_mem c hsC
        exact (Finset.mem_union.1 h).resolve_left fun h ↦
          hsr (hc.injOn (hC.1 s hsC) (hface r hr) (Finset.mem_singleton.1 h))
      · intro hz
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hCe ▸ Finset.mem_union_right _ hz)
        exact Finset.mem_image_of_mem c (Finset.mem_erase.2 ⟨fun h ↦ hru (h ▸ hz), hs⟩)
    have hCS : C.erase r ⊆ S.erase r := fun s hs ↦ by
      obtain ⟨s', hs', he⟩ := huS (hue ▸ Finset.mem_image_of_mem c hs : c s ∈ u)
      rwa [← hc.injOn (hface s' (Finset.mem_of_mem_erase hs'))
        (hC.1 s (Finset.mem_of_mem_erase hs)) he]
    rw [← hue, ← Finset.image_insert]
    exact hmk (Finset.insert_nonempty q _) (Finset.insert_subset hq hCS)
      (hchain hCS (by rwa [Finset.insert_erase hrC']))

/-- An elementary collapse inside a manifold carries the derived neighbourhood onto that of what
is left, fixing the latter complex and any closed part of the latter neighbourhood away from those
of the other vertices. -/
theorem exists_bijOn_collapse_step (hT : T.IsCombinatorialManifoldWithBoundary (m + 2))
    (hc : IsCentreMap T c) {e : Finset E → E} (he : IsCentreMap (derived T c hc) e)
    {M M₁ : SimplicialComplex ℝ E} (hM : M.faces ⊆ T.faces) (hstep : IsElementaryCollapse M M₁)
    (hint : Disjoint M.space (plBoundary (m + 2) T.space)) {B : Set E} (hB : IsClosed B)
    (hBsub : B ⊆ derivedNhd (derived T c hc) e (c '' M₁.faces))
    (hBoff : Disjoint B (derivedNhd (derived T c hc) e (c '' M₁.faces)ᶜ)) :
    ∃ g : E → E, IsPiecewiseAffineBijOn g (derivedNhd (derived T c hc) e (c '' M.faces))
        (derivedNhd (derived T c hc) e (c '' M₁.faces)) ∧ EqOn g id (M₁.space ∪ B) := by
  classical
  obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hM₁⟩ := hstep
  obtain ⟨a, ha⟩ : ∃ a, σ \ τ = {a} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hτσ, hcard, Nat.add_sub_cancel_left])
  obtain ⟨haσ, haτ⟩ := Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)
  have hτne := M.nonempty_of_mem_faces hτ
  have hlt : τ ⊂ σ := hτσ.ssubset_of_ne fun h ↦ haτ (h ▸ haσ)
  have hM₁sub : M₁.faces ⊆ T.faces := fun r hr ↦ hM (hM₁ ▸ hr).1
  set D := derived T c hc with hD
  have hDf : D.faces.Finite := finite_derived hT.1
  have hDs : D.space = T.space := (isSubdivision_derived hc).space_eq
  have hDm : D.IsCombinatorialManifoldWithBoundary (m + 2) :=
    isCombinatorialManifoldWithBoundary_of_bijOn hT hDf
      (f := ContinuousAffineMap.id ℝ E) (.of_affine _ (by rw [hDs]; exact bijOn_id _))
  have hvert : ∀ {r}, r ∈ M.faces → {c r} ∈ D.faces ∧ c r ∉ plBoundary (m + 2) D.space :=
    fun {r} hr ↦ ⟨singleton_mem_derived.2 ⟨r, hM hr, rfl⟩, fun h ↦ Set.disjoint_left.1 hint
      (M.convexHull_subset_space hr (openFace_subset_convexHull r (hc r (hM hr)))) (hDs ▸ h)⟩
  have hnotin : ∀ {r}, r ∈ M.faces → r ∉ M₁.faces → c r ∉ c '' M₁.faces := fun hr hr₁ ⟨s, hs, h⟩ ↦
    hr₁ (hc.injOn (hM₁sub hs) (hM hr) h ▸ hs)
  have hσ₁ : σ ∉ M₁.faces := fun h ↦ (hM₁ ▸ h).2 (.inl rfl)
  have hτ₁ : τ ∉ M₁.faces := fun h ↦ (hM₁ ▸ h).2 (.inr rfl)
  have hmem₁ : ∀ {r}, r ∈ M.faces → r ≠ σ → r ≠ τ → r ∈ M₁.faces := fun hr h h' ↦
    hM₁ ▸ ⟨hr, by simp [h, h']⟩
  -- comparable faces from edges of the derived complex
  have hcomp : ∀ {s} {w}, s ∈ T.faces → {w} ∈ (D.link {c s}).faces → ∀ r ∈ T.faces, c r = w →
      r ≠ s ∧ (r ⊆ s ∨ s ⊆ r) := fun {s w} hs hw r hr hrw ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · subst h hrw
      exact Finset.disjoint_singleton.1 hw.2.1 rfl
    · obtain ⟨C, hC, -, hCe⟩ := mem_derived.1 hw.2.2
      have hin : ∀ {q}, q ∈ T.faces → c q ∈ ({c s} : Finset E) ∪ {w} → q ∈ C := fun {q} hq hm ↦ by
        obtain ⟨q', hq', he'⟩ := Finset.mem_image.1 (hCe.symm ▸ hm)
        exact hc.injOn (hC.1 q' hq') hq he' ▸ hq'
      exact hC.2 r (hin hr (by simp [hrw])) s (hin hs (by simp))
  -- first the centre of the simplex
  let S : Finset (Finset E) := σ.powerset.filter fun r ↦ r.Nonempty ∧ r ≠ σ ∧ r ≠ τ
  have hSmem : ∀ r ∈ S, r ⊂ σ ∧ r.Nonempty ∧ r ∈ M₁.faces := fun r hr ↦ by
    obtain ⟨hr1, hne, hrσ, hrτ⟩ := Finset.mem_filter.1 hr
    exact ⟨(Finset.mem_powerset.1 hr1).ssubset_of_ne hrσ, hne,
      hmem₁ (M.down_closed hσ (Finset.mem_powerset.1 hr1) hne) hrσ hrτ⟩
  have haS : {a} ∈ S := Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    (Finset.singleton_subset_iff.2 haσ), Finset.singleton_nonempty a, fun h ↦ by
      rw [← h, Finset.card_singleton] at hcard
      exact hτne.ne_empty (Finset.card_eq_zero.1 (by omega)),
    fun h ↦ haτ (h ▸ Finset.mem_singleton_self a)⟩
  have hins : ∀ r ∈ S, a ∉ r → insert a r ∈ S := fun r hr har ↦ by
    obtain ⟨hrσ, -, hrτ⟩ : r ⊂ σ ∧ r.Nonempty ∧ r ≠ τ :=
      ⟨(hSmem r hr).1, (hSmem r hr).2.1, (Finset.mem_filter.1 hr).2.2.2⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset haσ hrσ.subset),
      Finset.insert_nonempty a r, fun h ↦ hrτ ?_, fun h ↦ haτ (h ▸ Finset.mem_insert_self a r)⟩
    rw [← Finset.erase_insert har, h, Finset.erase_eq, ← ha, Finset.sdiff_sdiff_eq_self hτσ]
  have hsing : ∀ {s r}, s ∈ T.faces → r ∈ T.faces → r ≠ s → (r ⊆ s ∨ s ⊆ r) →
      {c r} ∈ (D.link {c s}).faces := fun {s r} hs hr hne hsr ↦
    ⟨singleton_mem_derived.2 ⟨r, hr, rfl⟩,
      Finset.disjoint_singleton.2 fun h ↦ hne (hc.injOn hs hr h).symm,
      mem_derived.2 ⟨{s, r}, ⟨by simp [hs, hr], by simp [hsr, hsr.symm]⟩,
        Finset.insert_nonempty _ _, by
          rw [Finset.insert_eq, Finset.image_union, Finset.image_singleton, Finset.image_singleton]⟩⟩
  have htrace : {w | w ∈ c '' M₁.faces ∧ {w} ∈ (D.link {c σ}).faces} = c '' (S : Set _) := by
    ext w
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, hw⟩
      obtain ⟨hne, hor⟩ := hcomp (hM hσ) hw r (hM₁sub hr) rfl
      refine mem_image_of_mem c (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hor.elim id ?_),
        M₁.nonempty_of_mem_faces hr, hne, fun h ↦ hτ₁ (h ▸ hr)⟩)
      exact fun h ↦ (hfree r (hM₁ ▸ hr).1 (hτσ.trans h)).elim (fun he ↦ he ▸ hτσ)
        fun he ↦ (hne he).elim
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨hrσ, -, hr₁⟩ := hSmem r hr
      exact ⟨mem_image_of_mem c hr₁, hsing (hM hσ) (hM₁sub hr₁) hrσ.ne (.inl hrσ.subset)⟩
  have hk := exists_bijOn_insert hDm he (hvert hσ).1 (hvert hσ).2 (hnotin hσ hσ₁)
    (htrace ▸ isConeOrdered_centres hc (hM hσ) S
      (fun r hr ↦ ⟨(hSmem r hr).1, (hSmem r hr).2.1⟩) haS hins)
  -- then that of the free face
  have hσins : c σ ∈ insert (c σ) (c '' M₁.faces) := mem_insert _ _
  have hord₂ : IsConeOrdered (D.link {c τ})
      {w | w ∈ insert (c σ) (c '' M₁.faces) ∧ {w} ∈ (D.link {c τ}).faces} := by
    refine isConeOrdered_of_cone (finite_link hDf _) hσins
      (hsing (hM hτ) (hM hσ) hlt.ne' (.inr hτσ)) fun u hu huS ↦ ?_
    have hnotu : c τ ∉ u := Finset.disjoint_singleton_left.1 hu.2.1
    obtain ⟨C, hC, hne, hCe⟩ := mem_derived.1 hu.2.2
    have hτC : τ ∈ C := by
      obtain ⟨q, hq, he'⟩ := Finset.mem_image.1
        (hCe ▸ Finset.mem_union_left u (Finset.mem_singleton_self (c τ)))
      exact hc.injOn (hC.1 q hq) (hM hτ) he' ▸ hq
    have hle : ∀ r ∈ C, r ⊆ σ := fun r hr ↦ by
      rcases hC.2 r hr τ hτC with h | h
      · exact h.trans hτσ
      by_cases hrτ : r = τ
      · exact hrτ ▸ hτσ
      have hm : c r ∈ ({c τ} : Finset E) ∪ u := hCe.symm ▸ Finset.mem_image_of_mem c hr
      rcases huS ((Finset.mem_union.1 hm).resolve_left fun h' ↦
          hrτ (hc.injOn (hC.1 r hr) (hM hτ) (Finset.mem_singleton.1 h'))) with h' | ⟨q, hq, h'⟩
      · exact (hc.injOn (hC.1 r hr) (hM hσ) h').le
      · rw [hc.injOn (hM₁sub hq) (hC.1 r hr) h'] at hq
        exact (hfree r (hM₁ ▸ hq).1 h).elim (fun he' ↦ (hrτ he').elim) fun he' ↦ he'.le
    have hC' : IsFaceChain T (insert σ C) := by
      refine ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hM hσ, hC.1⟩, fun x hx y hy ↦ ?_⟩
      rcases Finset.mem_insert.1 hx with hx' | hx' <;> rcases Finset.mem_insert.1 hy with hy' | hy'
      · exact .inl (hx'.trans hy'.symm).le
      · exact .inr (hx'.symm ▸ hle y hy')
      · exact .inl (hy'.symm ▸ hle x hx')
      · exact hC.2 x hx' y hy'
    have hD' : {c τ} ∪ insert (c σ) u ∈ D.faces := by
      rw [Finset.union_insert, ← hCe, ← Finset.image_insert]
      exact mem_derived.2 ⟨_, hC', Finset.insert_nonempty _ _, rfl⟩
    refine ⟨D.down_closed hD' Finset.subset_union_right (Finset.insert_nonempty _ _),
      Finset.disjoint_singleton_left.2 fun h ↦ ?_, hD'⟩
    rcases Finset.mem_insert.1 h with h' | h'
    · exact hlt.ne (hc.injOn (hM hτ) (hM hσ) h')
    · exact hnotu h'
  have hτnot : c τ ∉ insert (c σ) (c '' M₁.faces) := fun h ↦ h.elim
    (fun h ↦ hlt.ne (hc.injOn (hM hτ) (hM hσ) h)) (hnotin hτ hτ₁)
  have hk₂ := exists_bijOn_insert hDm he (hvert hτ).1 (hvert hτ).2 hτnot hord₂
  -- what is left lies in the neighbourhood, off the two stars
  have hY : M₁.space ⊆ derivedNhd D e (c '' M₁.faces) ∧
      ∀ r ∈ M.faces, r ∉ M₁.faces → ∀ y ∈ M₁.space, bary D (c r) y = 0 := by
    refine ⟨fun y hy ↦ ?_, fun r hr hr₁ y hy ↦ ?_⟩
    · obtain ⟨u, hu, hyu⟩ := mem_space_iff.1 hy
      obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace T (T.convexHull_subset_space (hM₁sub hu) hyu)
      obtain ⟨C, hC, hne, hCt, hyC⟩ := exists_chain_mem_convexHull hc ht hyt
      have hut := face_subset_of_mem ht (hM₁sub hu) hyt hyu
      have hDC : C.image c ∈ D.faces := mem_derived.2 ⟨C, hC, hne, rfl⟩
      obtain ⟨w, hw, hyw⟩ := exists_face_mem_openFace D (D.convexHull_subset_space hDC hyC)
      obtain ⟨C', hC', hne', hC'w, hyC'⟩ := exists_chain_mem_convexHull he hw hyw
      obtain ⟨x, hx, hmin⟩ := C'.exists_min_image Finset.card hne'
      obtain ⟨z, hz⟩ := D.nonempty_of_mem_faces (hC'.1 x hx)
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1
        (face_subset_of_mem hw hDC hyw hyC (hC'w x hx hz))
      refine mem_derivedNhd.2 ⟨C', hC', hne', ⟨c r, mem_image_of_mem c
        (M₁.down_closed hu ((hCt r hr).trans hut) (T.nonempty_of_mem_faces (hC.1 r hr))),
        fun q hq ↦ ?_⟩, hyC'⟩
      exact (hC'.2 x hx q hq).elim (fun h ↦ h hz) fun h ↦
        (Finset.eq_of_subset_of_card_le h (hmin q hq)).symm ▸ hz
    · obtain ⟨u, hu, hyu⟩ := mem_space_iff.1 hy
      obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace T (T.convexHull_subset_space (hM₁sub hu) hyu)
      obtain ⟨C, hC, hne, hCt, hyC⟩ := exists_chain_mem_convexHull hc ht hyt
      have hut := face_subset_of_mem ht (hM₁sub hu) hyt hyu
      refine (bary_spec (mem_derived.2 ⟨C, hC, hne, rfl⟩ : C.image c ∈ D.faces) hyC).2.1 _
        fun hm ↦ ?_
      obtain ⟨q, hq, he'⟩ := Finset.mem_image.1 hm
      rw [hc.injOn (hC.1 q hq) (hM hr) he'] at hq
      exact hr₁ (M₁.down_closed hu ((hCt r hq).trans hut) (M.nonempty_of_mem_faces hr))
  have hclosed : IsClosed M₁.space := (hT.1.subset hM₁sub).isClosed_biUnion fun s _ ↦
    s.finite_toSet.isClosed_convexHull ℝ
  have hoff : ∀ r ∈ M.faces, r ∉ M₁.faces →
      Disjoint (M₁.space ∪ B) (dualCell D e {c r}) := fun r hr hr₁ ↦ disjoint_union_left.2
    ⟨disjoint_left.2 fun y hy hyd ↦ (bary_pos_of_mem_dualCell he hyd).ne' (hY.2 r hr hr₁ y hy),
      hBoff.mono_right
        (subset_biUnion_of_mem (u := fun v ↦ dualCell D e {v}) (hnotin hr hr₁))⟩
  have hYB := union_subset hY.1 hBsub
  obtain ⟨g₁, hg₁, hfix₁⟩ := hk _ (hclosed.union hB) hYB (hoff σ hσ hσ₁)
  obtain ⟨g₂, hg₂, hfix₂⟩ := hk₂ _ (hclosed.union hB)
    (hYB.trans (derivedNhd_mono (subset_insert _ _))) (hoff τ hτ hτ₁)
  have hMe : insert (c τ) (insert (c σ) (c '' M₁.faces)) = c '' M.faces := by
    rw [← image_insert_eq, ← image_insert_eq]
    congr 1
    ext r
    rw [hM₁]
    by_cases hrσ : r = σ <;> by_cases hrτ : r = τ <;> simp [hrσ, hrτ, hσ, hτ]
  rw [hMe] at hg₂
  exact ⟨g₁ ∘ g₂, hg₁.comp hg₂, fun y hy ↦ by
    rw [Function.comp_apply, hfix₂ hy]
    exact hfix₁ hy⟩

end HandleCalculus
