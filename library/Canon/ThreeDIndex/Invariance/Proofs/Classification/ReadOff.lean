/-
A filled triangulation as a filling of the cells at infinity.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Solid
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Subordinate
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Pairing

/-!
# Reading off a filling

A triangulation whose lifts fill the canonical cells gives, on the pairing of its development, a
filling of the cells at infinity: for any choice of one bridge on each two-dimensional cell, from
the cell below to the cell above, every lifted tetrahedron is solid or in one of these bridges.
So two bridges of one two-dimensional cell have the same members.

## Main results

* `SpineCalculus.exists_isBridge_of_isFilled`: bridges below to above exist.
* `SpineCalculus.isFilledBy_cuspShape`: **the filling**.
* `SpineCalculus.subset_of_isBridge`: bridges of one two-dimensional cell have the same members.
* `SpineCalculus.mul_mem_cuspSolid`: translates of solid tetrahedra are solid.
-/

noncomputable section

open Set Function TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.CompleteStructure
  Hyperbolic.SiteCells
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

namespace PolygonFlips.IsLaid

variable {Λ ι : Type*} [DecidableEq ι] {vert : Λ → Fin 4 → ι} {nb : Λ × Fin 4 → Λ × Fin 4}
  {F : Finset ι} {X Y : Set (Λ × Fin 4)} {l : List Λ}

/-- What closes under crossing the sides on the polygon contains the laid tetrahedra. -/
theorem forall_mem (hl : IsLaid vert nb F X l Y) (hnn : ∀ s, nb (nb s) = s) {U : Set Λ}
    (hU : ∀ s : Λ × Fin 4, s.1 ∈ U → sideVerts vert s ⊆ F → (nb s).1 ∈ U)
    (hX : ∀ x ∈ X, x.1 ∈ U ∧ sideVerts vert x ⊆ F) : ∀ L ∈ l, L ∈ U := by
  induction hl with
  | nil => simp
  | @cons X Y L l a a' ha _ _ hLF _ ih =>
    have hL : L ∈ U := by simpa only [hnn] using hU _ (hX _ ha).1 (hX _ ha).2
    refine List.forall_mem_cons.2 ⟨hL, ih fun x hx => ?_⟩
    obtain ⟨hx, -⟩ | ⟨hx, -⟩ := hx
    · exact hX x hx
    · exact ⟨hx ▸ hL,
        (Finset.image_subset_image (Finset.erase_subset _ _)).trans (hx.symm ▸ hLF)⟩

/-- A side exposed at the start or of a member is glued to a member, to a side exposed at the start,
or stays exposed. -/
theorem nb_cases (hl : IsLaid vert nb F X l Y) (hnn : ∀ s, nb (nb s) = s) :
    ∀ s, s ∈ X ∨ s.1 ∈ l → (nb s).1 ∈ l ∨ nb s ∈ X ∨ s ∈ Y := by
  induction hl with
  | nil => exact fun s hs => .inr (.inr (hs.resolve_right (by simp)))
  | @cons X Y L l a a' ha ha' _ _ _ ih =>
    intro s hs
    have next : ∀ s, (s ∈ nextSides nb X L a a' ∨ s.1 ∈ l) →
        (nb s).1 ∈ L :: l ∨ nb s ∈ X ∨ s ∈ Y := by
      intro s hs
      obtain h | h | h := ih s hs
      · exact .inl (List.mem_cons_of_mem _ h)
      · obtain ⟨h, -⟩ | ⟨h, -⟩ := h
        exacts [.inr (.inl h), .inl (h ▸ List.mem_cons_self)]
      · exact .inr (.inr h)
    by_cases h1 : nb s = (L, a) ∨ nb s = (L, a')
    · obtain h1 | h1 := h1 <;> exact .inl (h1 ▸ List.mem_cons_self)
    rw [not_or] at h1
    obtain hs | hs := hs
    · refine next s (.inl (.inl ⟨hs, ?_⟩))
      rintro (rfl | rfl)
      exacts [h1.1 (hnn _), h1.2 (hnn _)]
    obtain hsL | hs := List.mem_cons.1 hs
    · by_cases h2 : s.2 = a
      · exact .inr (.inl ((Prod.ext hsL h2 : s = (L, a)) ▸ ha))
      by_cases h3 : s.2 = a'
      · exact .inr (.inl ((Prod.ext hsL h3 : s = (L, a')) ▸ ha'))
      exact next s (.inl (.inr ⟨hsL, h2, h3⟩))
    · exact next s (.inr hs)

end PolygonFlips.IsLaid

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  [CompactSpace M] {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k} {v : T.Lift S → Fin 4 → OnePoint ℂ}
  (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
  (hp : ∀ L i, IsParabolicFixedPoint S.Γ (v L i))
  (hg : S.IsEqualVolumeSystem g) (hfill : IsFilled v {P | S.IsCanonicalCell g P})

omit [T2Space M] [CompactSpace M] in
include hg in
/-- The points of two cells are different and meet in those of their common sites. -/
theorem image_cuspPoint_inter {A B : Finset (CuspSite hS g)}
    (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A)
    (hB : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) B) (hne : A ≠ B) :
    S.IsCanonicalCell g (cuspPoint hS g '' A) ∧ S.IsCanonicalCell g (cuspPoint hS g '' B) ∧
      cuspPoint hS g '' A ≠ cuspPoint hS g '' B ∧
      cuspPoint hS g '' A ∩ cuspPoint hS g '' B = cuspPoint hS g '' (A ∩ B : Finset _) ∧
      (cuspPoint hS g '' A ∩ cuspPoint hS g '' B).ncard = (A ∩ B).card := by
  have hinj := EpsteinPenner.cuspPoint_injective (hΓ := hS) h
  have e : cuspPoint hS g '' A ∩ cuspPoint hS g '' B = cuspPoint hS g '' (A ∩ B : Finset _) := by
    rw [Finset.coe_inter, image_inter hinj]
  refine ⟨isCanonicalCell_image hg hA, isCanonicalCell_image hg hB,
    fun he => hne (Finset.coe_injective (hinj.image_injective he)), e, ?_⟩
  rw [e, ncard_image_of_injective _ hinj, ncard_coe_finset]

omit [T2Space M] [CompactSpace M] in
include hg hfill in
/-- **Every two-dimensional cell has a bridge from the cell below to the cell above.** -/
theorem exists_isBridge_of_isFilled {below above : Finset (CuspSite hS g) → Finset (CuspSite hS g)}
    (hba : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F →
      Filling.IsCellSet (cuspSites (hΓ := hS) hk h) (below F) ∧
        Filling.IsCellSet (cuspSites (hΓ := hS) hk h) (above F) ∧
          below F ≠ above F ∧ below F ∩ above F = F) :
    ∃ list : Finset (CuspSite hS g) → List (T.Lift S),
      ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F →
        IsBridge v (cuspPoint hS g '' below F) (cuspPoint hS g '' above F) (list F) := by
  refine ⟨fun F => if hb : ∃ l, IsBridge v (cuspPoint hS g '' below F) (cuspPoint hS g '' above F) l
    then hb.choose else [], fun F hF => ?_⟩
  obtain ⟨h1, h2, hne, hi⟩ := hba F hF
  obtain ⟨c1, c2, hne', -, hcard⟩ := image_cuspPoint_inter hg h1 h2 hne
  rw [hi] at hcard
  have hb := hfill.2.1 _ c1 _ c2 hne' (hcard ▸ by obtain ⟨_, _, -, -, -, -, h3⟩ := hF; exact h3)
  simp only [dif_pos hb]
  exact hb.choose_spec

omit [T2Space M] [CompactSpace M] in
include hg in
/-- The members of a bridge between two cells are flat, so solid in no cell. -/
theorem notMem_cuspSolid_of_isBridge {Λ : Type*} {e : Λ → T.Lift S}
    {A B : Finset (CuspSite hS g)} (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A)
    (hB : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) B) (hne : A ≠ B)
    {list : List (T.Lift S)}
    (hl : IsBridge v (cuspPoint hS g '' A) (cuspPoint hS g '' B) list) {L : Λ}
    (hL : e L ∈ list) (P : Finset S.Cusp) : L ∉ cuspSolid hS v h hk e P := by
  rintro ⟨C, -, -, -, hpos⟩
  obtain ⟨hinj, hsub⟩ := injective_and_range_subset_of_isLayered hl _ hL
  obtain ⟨c1, c2, hne', -, -⟩ := image_cuspPoint_inter hg hA hB hne
  exact (isPositiveTetrahedron_iff_im_pos.1 hpos).2.ne'
    (im_edgeShape_eq_zero_of_subset_inter (cellsSeparated_isCanonicalCell hS g) c1 c2 hne' hinj
        hsub)

include hfill in
/-- The lifted tetrahedra are glued in pairs. -/
theorem isPairing_cuspDevelopment :
    letI := cuspAction hS
    IsPairing (Lift.cuspDevelopment hS v hv hp).liftVert
      (Lift.cuspDevelopment hS v hv hp).liftNb := by
  let _ := cuspAction hS
  refine (Lift.cuspDevelopment hS v hv hp).isPairing_lift fun t i j hij => ?_
  exact (injective_and_im_nonneg_of_isFilled (cellsSeparated_isCanonicalCell hS g) hfill
    (Lift.base t)).1 (congrArg Subtype.val hij :)

/-- Layered lifts are laid in the pairing, to sides glued to the last triangulation. -/
theorem isLaid_of_isLayered (hfill : IsFilled v {P | S.IsCanonicalCell g P}) {F : Finset S.Cusp}
    {P : Set (OnePoint ℂ)} (hFP : ∀ x : S.Cusp, x ∈ F ↔ x.1 ∈ P)
    {X Y : Set (T.Lift S × Fin 4)} {list : List (T.Lift S)} (hl : IsLayered v P X list Y) :
    letI := cuspAction hS
    ∃ Z : Set (T.Lift S × Fin 4),
      IsLaid (Lift.cuspDevelopment hS v hv hp).liftVert (Lift.cuspDevelopment hS v hv hp).liftNb F
        {s | (Lift.pairEquiv s.1, s.2) ∈ X} (list.map Lift.pairEquiv.symm)
        {s | (Lift.pairEquiv s.1, s.2) ∈ Z} ∧
      ∀ z ∈ Z, ∃ y ∈ Y, IsGluedSide v z y := by
  let _ := cuspAction hS
  have hP := isPairing_cuspDevelopment (hS := hS) hv hp hfill
  have hback : ∀ {s : T.Lift S × Fin 4} {L : T.Lift S} {a : Fin 4}, s.1.IsGlued s.2 L →
      (T.neighbourSide s.1.tet s.2).2 = a →
        (Lift.cuspDevelopment hS v hv hp).liftNb (Lift.pairEquiv.symm L, a) = (Lift.pairEquiv.symm
            s.1, s.2) := by
    intro s L a hg ha
    have e : (Lift.cuspDevelopment hS v hv hp).liftNb (Lift.pairEquiv.symm s.1, s.2) =
        (Lift.pairEquiv.symm L, a) := by
      refine Prod.ext ?_ ?_
      · rw [Equiv.eq_symm_apply]
        exact Lift.pairEquiv_liftNb_eq hS v hv hp (by rwa [Equiv.apply_symm_apply])
      · show (T.neighbourSide (Lift.pairEquiv.symm s.1).2 s.2).2 = a
        rw [← Lift.pairEquiv_tet, Equiv.apply_symm_apply, ha]
    rw [← e, hP.nb_nb]
  induction hl with
  | @nil X Y _ _ hglue => exact ⟨X, .nil _, hglue⟩
  | @cons X Y L list s s' a a' hX hs hs' haa hg hg' _ ih =>
    obtain ⟨Z, ih, hZ⟩ := ih
    refine ⟨Z, ?_, hZ⟩
    rw [List.map_cons]
    refine .cons (a := a) (a' := a') ?_ ?_ haa ?_ ?_
    · rw [hback hg.1 hg.2.1]
      simpa using hs
    · rw [hback hg'.1 hg'.2.1]
      simpa using hs'
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      refine (hFP _).2 ?_
      rw [Lift.liftVert_cuspDevelopment, Equiv.apply_symm_apply]
      exact (injective_and_range_subset_of_isGluedSide hX hs hs' haa hg hg').2 ⟨i, rfl⟩
    · convert ih using 1
      ext y
      simp only [nextSides, hback hg.1 hg.2.1, hback hg'.1 hg'.2.1]
      simp [Prod.ext_iff, Equiv.eq_symm_apply]

variable {below above : Finset (CuspSite hS g) → Finset (CuspSite hS g)}
  (hba : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F →
    Filling.IsCellSet (cuspSites (hΓ := hS) hk h) (below F) ∧
      Filling.IsCellSet (cuspSites (hΓ := hS) hk h) (above F) ∧
        below F ≠ above F ∧ below F ∩ above F = F)

include hg hfill hba in
/-- The two cells at a two-dimensional cell cut trees on it. -/
theorem exists_fronts_cuspSolid
    (i : {F // Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F}) :
    letI := cuspAction hS
    ∃ (e : ℕ → S.Cusp) (n : ℕ) (t u : PolygonTree), InjOn e (Iic n) ∧ t.leaves = n ∧ u.leaves = n ∧
      IsFront (Lift.cuspDevelopment hS v hv hp).liftVert (Lift.cuspDevelopment hS v hv hp).liftNb
        ((cuspShape h hk below above).face i)
        (cuspSolid hS v h hk Lift.pairEquiv ((cuspShape h hk below above).fst i))
        (sidesOn (Lift.cuspDevelopment hS v hv hp).liftVert (cuspSolid hS v h hk Lift.pairEquiv
          ((cuspShape h hk below above).fst i)) ((cuspShape h hk below above).face i))
        (t.tris e 0) ∧
      IsFront (Lift.cuspDevelopment hS v hv hp).liftVert (Lift.cuspDevelopment hS v hv hp).liftNb
        ((cuspShape h hk below above).face i)
        (cuspSolid hS v h hk Lift.pairEquiv ((cuspShape h hk below above).snd i))
        (sidesOn (Lift.cuspDevelopment hS v hv hp).liftVert (cuspSolid hS v h hk Lift.pairEquiv
          ((cuspShape h hk below above).snd i)) ((cuspShape h hk below above).face i))
        (u.tris e 0) := by
  let _ := cuspAction hS
  obtain ⟨e, n, t, u, he, ht, hu, htt, huu⟩ := exists_trees (hΓ := hS) hba
    (R := solidQuadruples (hΓ := hS) v h hk)
    (fun x hx => isQuadrupleTriangulation_solidQuadruples h hk hg hfill hx) i
  obtain ⟨h1, h2, hne, hi⟩ := hba i.1 i.2
  have h3 : 3 ≤ i.1.card := by
    obtain ⟨_, _, -, -, -, -, h3⟩ := i.2
    exact h3
  have hvert := Lift.liftVert_cuspDevelopment hS v hv hp
  have hP := isPairing_cuspDevelopment (hS := hS) hv hp hfill
  refine ⟨e, n, t, u, he, ht, hu, ?_, ?_⟩
  · rw [htt, face_cuspShape hba]
    exact isFront_cuspSolid hvert hg hfill hP Lift.pairEquiv.bijective h1 h2 hne hi h3
  · rw [huu, face_cuspShape hba]
    exact isFront_cuspSolid hvert hg hfill hP Lift.pairEquiv.bijective h2 h1 hne.symm
      ((Finset.inter_comm _ _).trans hi) h3

include hba hfill in
/-- A bridge is laid from the front below to sides capped by the front above. -/
theorem exists_laid_of_isBridge {i : {F // Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F}}
    {A B : Finset (CuspSite hS g)}
    (hAB : A = below i.1 ∧ B = above i.1 ∨ A = above i.1 ∧ B = below i.1)
    {list : List (T.Lift S)}
    (hl : IsBridge v (cuspPoint hS g '' A) (cuspPoint hS g '' B) list) :
    letI := cuspAction hS
    ∃ Y, IsLaid (Lift.cuspDevelopment hS v hv hp).liftVert (Lift.cuspDevelopment hS v hv hp).liftNb
        ((cuspShape h hk below above).face i)
      (sidesOn (Lift.cuspDevelopment hS v hv hp).liftVert (cuspSolid hS v h hk Lift.pairEquiv
          (A.image (cuspOf h)))
        ((cuspShape h hk below above).face i)) (list.map Lift.pairEquiv.symm) Y ∧
      ∀ y ∈ Y, ((Lift.cuspDevelopment hS v hv hp).liftNb y).1 ∈ cuspSolid hS v h hk Lift.pairEquiv
          (B.image (cuspOf h)) := by
  let _ := cuspAction hS
  obtain ⟨h1, h2, -, hi⟩ := hba i.1 i.2
  obtain ⟨hA, hB, hAB'⟩ : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A ∧
      Filling.IsCellSet (cuspSites (hΓ := hS) hk h) B ∧ A ∩ B = i.1 := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h1, h2, hi⟩, ⟨h2, h1, (Finset.inter_comm _ _).trans hi⟩]
  have hinj := EpsteinPenner.cuspPoint_injective (hΓ := hS) h
  have hvert := Lift.liftVert_cuspDevelopment hS v hv hp
  have hmem : ∀ (C : Finset (CuspSite hS g)) (x : S.Cusp),
      x ∈ C.image (cuspOf h) ↔ x.1 ∈ cuspPoint hS g '' C := fun C x => by
    simp [Finset.mem_image, Subtype.ext_iff, cuspOf]
  have hFP : ∀ x : S.Cusp, x ∈ (cuspShape h hk below above).face i ↔
      x.1 ∈ cuspPoint hS g '' A ∩ cuspPoint hS g '' B := fun x => by
    rw [face_cuspShape hba, hmem, ← image_inter hinj, ← Finset.coe_inter, hAB']
  obtain ⟨Y, hlay, hcap⟩ := isLaid_of_isLayered hv hp hfill hFP hl
  refine ⟨{s | (Lift.pairEquiv s.1, s.2) ∈ Y}, ?_, fun y hy => ?_⟩
  · convert hlay using 1
    ext ⟨L, c⟩
    show L ∈ _ ∧ _ ↔ IsSolidIn v _ (Lift.pairEquiv L) ∧ _
    rw [mem_cuspSolid_image hA]
    refine and_congr_right fun hL => ⟨fun hsub j hj => ?_, fun hall x hx => ?_⟩
    · have := (hFP _).1 (hsub (Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩,
        rfl⟩))
      rw [hvert] at this
      exact this.2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact (hFP _).2 ((hvert L j).symm ▸ ⟨hL.1 ⟨j, rfl⟩, hall j (Finset.ne_of_mem_erase hj)⟩)
  · obtain ⟨z, hz, hg'⟩ := hcap _ hy
    rw [mem_cuspSolid_image hB, Lift.pairEquiv_liftNb_eq hS v hv hp hg'.1]
    exact hz.1

include hv hp hg hfill hba in
/-- **A bridge of a two-dimensional cell, in either direction, has no members beside those of a
bridge from below to above.** -/
theorem subset_of_isBridge {i : {F // Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F}}
    {list list' : List (T.Lift S)}
    (hl : IsBridge v (cuspPoint hS g '' below i.1) (cuspPoint hS g '' above i.1) list)
    {A B : Finset (CuspSite hS g)}
    (hAB : A = below i.1 ∧ B = above i.1 ∨ A = above i.1 ∧ B = below i.1)
    (hl' : IsBridge v (cuspPoint hS g '' A) (cuspPoint hS g '' B) list') :
    ∀ L ∈ list', L ∈ list := by
  let _ := cuspAction hS
  obtain ⟨h1, h2, hne, hi⟩ := hba i.1 i.2
  set U : Set (S.Γ × T.Tet) := cuspSolid hS v h hk Lift.pairEquiv ((below i.1).image (cuspOf h)) ∪
    cuspSolid hS v h hk Lift.pairEquiv ((above i.1).image (cuspOf h)) ∪
    {L | L ∈ list.map Lift.pairEquiv.symm}
  obtain ⟨Y, hlaid, hcap⟩ := exists_laid_of_isBridge hv hp hfill hba (.inl ⟨rfl, rfl⟩) hl
  obtain ⟨e, n, t, u, he, ht, hu, hX, hU'⟩ := exists_fronts_cuspSolid hv hp hg hfill hba i
  have hP := isPairing_cuspDevelopment (hS := hS) hv hp hfill
  have hU : ∀ s : (S.Γ × T.Tet) × Fin 4, s.1 ∈ U →
      sideVerts (Lift.cuspDevelopment hS v hv hp).liftVert s ⊆ (cuspShape h hk below above).face i
          → ((Lift.cuspDevelopment hS v hv hp).liftNb s).1 ∈ U := by
    intro s hs hsub
    have hout : ((Lift.cuspDevelopment hS v hv hp).liftNb s).1 ∈ list.map Lift.pairEquiv.symm ∨
        (Lift.cuspDevelopment hS v hv hp).liftNb s ∈
          sidesOn (Lift.cuspDevelopment hS v hv hp).liftVert
            (cuspSolid hS v h hk Lift.pairEquiv ((below i.1).image (cuspOf h)))
            ((cuspShape h hk below above).face i) ∨ s ∈ Y →
        ((Lift.cuspDevelopment hS v hv hp).liftNb s).1 ∈ U := by
      rintro (h' | h' | h')
      exacts [.inr h', .inl (.inl h'.1), .inl (.inr (hcap s h'))]
    obtain (hs | hs) | hs := hs
    · exact hout (hlaid.nb_cases hP.nb_nb s (.inl ⟨hs, hsub⟩))
    · have := hlaid.exists_finish hP he ht hu hX hU' hcap s ⟨hs, hsub⟩
      obtain h' | h' := hlaid.mem_start_or_mem _ this
      exacts [.inl (.inl h'.1), .inr h']
    · exact hout (hlaid.nb_cases hP.nb_nb s (.inr hs))
  obtain ⟨Y', hlaid', -⟩ := exists_laid_of_isBridge hv hp hfill hba hAB hl'
  intro L hL
  have hmem := hlaid'.forall_mem hP.nb_nb (U := U) hU (fun x hx => ⟨?_, hx.2⟩)
    (Lift.pairEquiv.symm L) (List.mem_map_of_mem hL)
  · have hnot := notMem_cuspSolid_of_isBridge (e := Lift.pairEquiv) hg
      (A := A) (B := B) (by rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      (by rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
      (by rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hne, hne.symm]) hl'
      (L := Lift.pairEquiv.symm L) (by rwa [Equiv.apply_symm_apply])
    obtain (h' | h') | h' := hmem
    · exact absurd h' (hnot _)
    · exact absurd h' (hnot _)
    · obtain ⟨L', hL', e⟩ := List.mem_map.1 h'
      rwa [← Lift.pairEquiv.symm.injective e]
  · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl (.inl hx.1), .inl (.inr hx.1)]

include hv hp hg hfill hba in
/-- **The filling read off a filled triangulation**, for any choice of bridges from below to
above. -/
theorem isFilledBy_cuspShape {list : Finset (CuspSite hS g) → List (T.Lift S)}
    (hlist : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F →
      IsBridge v (cuspPoint hS g '' below F) (cuspPoint hS g '' above F) (list F)) :
    letI := cuspAction hS
    IsFilledBy (cuspShape h hk below above) (Lift.cuspDevelopment hS v hv hp).liftVert
        (Lift.cuspDevelopment hS v hv hp).liftNb
      (cuspSolid hS v h hk Lift.pairEquiv)
      fun i => (list i.1).map Lift.pairEquiv.symm := by
  let _ := cuspAction hS
  have hvert := Lift.liftVert_cuspDevelopment hS v hv hp
  refine
    { pairing := isPairing_cuspDevelopment (hS := hS) hv hp hfill
      solid_subset := ?_
      solid_unique := ?_
      solid_injOn := injOn_tetVerts_cuspSolid hvert hg hfill Lift.pairEquiv.injective
      two_sided := two_sided_cuspSolid hvert hg hfill Lift.pairEquiv.injective
      fronts := exists_fronts_cuspSolid hv hp hg hfill hba
      laid := fun i => exists_laid_of_isBridge hv hp hfill hba (.inl ⟨rfl, rfl⟩) (hlist i.1 i.2)
      list_not_solid := fun i L hL P => ?_
      cover := fun L => ?_ }
  · rintro P L ⟨A, hA, rfl, hL⟩
    refine ⟨⟨A, hA, rfl⟩, fun x hx => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨u, hu, e⟩ := hL.1 ⟨j, rfl⟩
    exact Finset.mem_image.2 ⟨u, hu, Subtype.ext (e.trans (hvert L j).symm)⟩
  · rintro P Q L ⟨A, hA, rfl, hLA⟩ ⟨B, hB, rfl, hLB⟩
    obtain ⟨x, -, huniq⟩ := existsUnique_cell_of_isSolidIn (hΓ := hS) h hk hg hfill
      (isCanonicalCell_image hg hA) hLA
    have key : ∀ {C : Finset (CuspSite hS g)}, Filling.IsCellSet (cuspSites (hΓ := hS) hk h) C →
        IsSolidIn v (cuspPoint hS g '' C) (Lift.pairEquiv L) →
          Filling.centre (cuspSites (hΓ := hS) hk h) C = x := fun {C} hC hLC => by
      rw [cuspPoint_image_eq hC] at hLC
      exact huniq _ ⟨hC.centre_spec.1, exists_mem_solidQuadruples hC.centre_spec.1 hLC⟩
    have : A = B := Finset.coe_injective (by
      rw [← hA.centre_spec.2, ← hB.centre_spec.2, key hA hLA, key hB hLB])
    rw [this]
  · obtain ⟨h1, h2, hne, -⟩ := hba i.1 i.2
    obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hL
    exact notMem_cuspSolid_of_isBridge hg h1 h2 hne (hlist i.1 i.2)
      (by rwa [Equiv.apply_symm_apply]) P
  · obtain ⟨P, hP, hL⟩ | ⟨P, hP, P', hP', hne, hcard, list', hbr, hL⟩ :=
      hfill.2.2 (Lift.pairEquiv L)
    · obtain ⟨A, hA, rfl⟩ := exists_isCellSet_of_isCanonicalCell (hS := hS) (h := h) (hk := hk) hP
      exact .inl ⟨_, (mem_cuspSolid_image hA).2 hL⟩
    · obtain ⟨A, hA, rfl⟩ := exists_isCellSet_of_isCanonicalCell (hS := hS) (h := h) (hk := hk) hP
      obtain ⟨B, hB, rfl⟩ := exists_isCellSet_of_isCanonicalCell (hS := hS) (h := h) (hk := hk) hP'
      have hne' : A ≠ B := fun e => hne (e ▸ rfl)
      obtain ⟨-, -, -, -, hc⟩ := image_cuspPoint_inter hg hA hB hne'
      rw [hc] at hcard
      have hF : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) (A ∩ B) :=
        ⟨A, B, hA, hB, hne', rfl, hcard⟩
      obtain ⟨h1, h2, hne'', hi⟩ := hba _ hF
      have hnull := quad_site_cuspSites (hΓ := hS) h hk
      have hor : A = below (A ∩ B) ∧ B = above (A ∩ B) ∨
          A = above (A ∩ B) ∧ B = below (A ∩ B) := by
        have h3 : 3 ≤ (below (A ∩ B) ∩ above (A ∩ B)).card := hi.symm ▸ hcard
        rcases Filling.eq_or_eq_of_subset hnull h1 h2 hne'' h3 hA
          (hi.symm ▸ Finset.inter_subset_left) with e | e <;>
        rcases Filling.eq_or_eq_of_subset hnull h1 h2 hne'' h3 hB
          (hi.symm ▸ Finset.inter_subset_right) with e' | e'
        exacts [absurd (e.trans e'.symm) hne', .inl ⟨e, e'⟩, .inr ⟨e, e'⟩,
          absurd (e.trans e'.symm) hne']
      refine .inr ⟨⟨A ∩ B, hF⟩, List.mem_map.2 ⟨_, ?_, Equiv.symm_apply_apply _ L⟩⟩
      exact subset_of_isBridge hv hp hg hfill hba (i := ⟨A ∩ B, hF⟩) (hlist _ hF) hor hbr _ hL

include hv in
/-- **Translates of solid tetrahedra are solid in the translated cells.** -/
theorem mul_mem_cuspSolid (γ : S.Γ) (P : Finset S.Cusp) {L : S.Γ × T.Tet}
    (hL : L ∈ cuspSolid hS v h hk Lift.pairEquiv P) :
    letI := cuspAction hS
    (γ * L.1, L.2) ∈ cuspSolid hS v h hk Lift.pairEquiv (P.image (γ • ·)) := by
  let _ := cuspAction hS
  obtain ⟨A, hA, rfl, hsub, hpos⟩ := hL
  refine ⟨A.image (γ • ·), (isCellSet_image_smul h hk hA γ).1, ?_, ?_, ?_⟩
  · rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun u _ =>
      Subtype.ext (cuspPoint_smul (moebius_lift hS γ) u).symm
  · rw [Lift.pairEquiv_mul, Lift.vertex_smul hS hv]
    rintro _ ⟨j, rfl⟩
    obtain ⟨u, hu, e⟩ := hsub ⟨j, rfl⟩
    exact ⟨γ • u, Finset.mem_image_of_mem _ hu,
      (cuspPoint_smul (moebius_lift hS γ) u).trans (congrArg (moebiusAtInfinity _) e)⟩
  · rw [Lift.pairEquiv_mul, Lift.vertex_smul hS hv]
    exact (isPositiveTetrahedron_moebius_iff _ _).2 hpos

include hv hp in
/-- Solid tetrahedra are positive. -/
theorem isPositiveTetrahedron_of_mem_cuspSolid {P : Finset S.Cusp} {L : S.Γ × T.Tet}
    (hL : L ∈ cuspSolid hS v h hk Lift.pairEquiv P) :
    letI := cuspAction hS
    IsPositiveTetrahedron (Subtype.val ∘ (Lift.cuspDevelopment hS v hv hp).liftVert L) := by
  let _ := cuspAction hS
  obtain ⟨A, -, -, -, hpos⟩ := hL
  rwa [show Subtype.val ∘ (Lift.cuspDevelopment hS v hv hp).liftVert L = v (Lift.pairEquiv L) from
    funext (Lift.liftVert_cuspDevelopment hS v hv hp L)]

end SpineCalculus

end
