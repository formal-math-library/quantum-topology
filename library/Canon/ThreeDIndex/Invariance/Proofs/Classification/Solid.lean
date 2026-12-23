/-
Solid lifts in the cells at infinity and their sides on the faces.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Shape
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Layouts

/-!
# Solid tetrahedra of a filled triangulation

Tetrahedra in bijection with the lifts, with the same vertices at infinity, are solid in a cell as
the lifts are.  A triangle is a side of at most two solid tetrahedra of a cell, of one only on a
face, and on a face these sides are the triangulation cut by the cell.

## Main definitions

* `SpineCalculus.cuspSolid`: the solid tetrahedra of a cell at infinity.

## Main results

* `SpineCalculus.isFront_cuspSolid`: their sides on a face are a front.
* `SpineCalculus.IsRealised.image_tetVerts_cuspSolid`: in a realisation they are the chosen ones.
-/

noncomputable section

open Set Function TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.CompleteStructure
  Hyperbolic.SiteCells
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

-- equality of points is decided as in the files on regular triangulations
attribute [local instance 2000] decEqPoint

/-- Quadruples with the same sets of Klein points have the same sets of sites. -/
theorem exists_image_eq_of_quadruplePoints {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {k : ℕ} {g : Fin k → SL(2, ℂ)}
    {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
    (h : S.IsCuspCoordinates m l g a b) {Q Q' : Finset (Fin 4 → CuspSite hΓ g)}
    (hQ : quadruplePoints Q = quadruplePoints Q') :
    ∀ q ∈ Q, ∃ q' ∈ Q', Finset.univ.image q' = Finset.univ.image q := by
  intro q hq
  unfold quadruplePoints at hQ
  obtain ⟨q', hq', hqq⟩ :=
    Finset.mem_image.1 ((Finset.ext_iff.1 hQ _).1 (Finset.mem_image.2 ⟨q, hq, rfl⟩))
  refine ⟨q', hq', Finset.ext fun u => ?_⟩
  have := Finset.ext_iff.1 hqq (sitePoint u)
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, (sitePoint_injective h).eq_iff] using
      this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}

variable (v : T.Lift S → Fin 4 → OnePoint ℂ) (hS) (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- The tetrahedra whose lifts are solid in the cell with the points `P`. -/
def cuspSolid {Λ : Type*} (e : Λ → T.Lift S) (P : Finset S.Cusp) : Set Λ :=
  {L | ∃ A : Finset (CuspSite hS g), Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A ∧
    P = A.image (cuspOf h) ∧ IsSolidIn v (cuspPoint hS g '' A) (e L)}

variable {v hS h hk} {A B F : Finset (CuspSite hS g)}

/-- The points of a cell are those of its vector. -/
theorem cuspPoint_image_eq (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A) :
    cuspPoint hS g '' A =
      cellPoints (hΓ := hS) h hk (Filling.centre (cuspSites (hΓ := hS) hk h) A) :=
  congrArg (image (cuspPoint hS g)) hA.centre_spec.2.symm

/-- The points of a cell form a canonical cell. -/
theorem isCanonicalCell_image (hg : S.IsEqualVolumeSystem g)
    (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A) :
    S.IsCanonicalCell g (cuspPoint hS g '' A) :=
  (isCanonicalCell_iff_exists_isVertex (hΓ := hS) h hk hg _).2
    ⟨_, hA.centre_spec.1, cuspPoint_image_eq hA⟩

/-- Canonical cells are the points of cells. -/
theorem exists_isCellSet_of_isCanonicalCell {P : Set (OnePoint ℂ)}
    (hP : S.IsCanonicalCell g P) : ∃ A : Finset (CuspSite hS g),
      Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A ∧ P = cuspPoint hS g '' A := by
  obtain ⟨x, hx, rfl⟩ := exists_eq_cellPoints hS hP h hk
  refine ⟨hx.1.finite_contact.toFinset, ⟨x, hx, by simp⟩, ?_⟩
  rw [Finite.coe_toFinset]
  rfl

/-- A translate of the points of sites is the points of the translates. -/
theorem moebius_image_cuspPoint (γ : S.Γ) (A : Finset (CuspSite hS g)) :
    moebiusAtInfinity (deckMatrix hS γ) '' (cuspPoint hS g '' A) =
      cuspPoint hS g '' (A.image (γ • ·) : Finset (CuspSite hS g)) := by
  rw [Finset.coe_image, image_image, image_image]
  exact image_congr fun u _ => (cuspPoint_smul (moebius_lift hS γ) u).symm

variable (hS h) in
/-- The points at infinity of translated sites are the translated points. -/
theorem cuspOf_smul (γ : S.Γ) (u : CuspSite hS g) :
    letI := cuspAction hS
    cuspOf (hΓ := hS) h (γ • u) = γ • cuspOf (hΓ := hS) h u :=
  Subtype.ext (EpsteinPenner.cuspPoint_smul (moebius_lift hS γ) u)

variable {Λ : Type*} {e : Λ → T.Lift S}

/-- The solid tetrahedra of a cell are those with solid lifts there. -/
theorem mem_cuspSolid_image (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A) {L : Λ} :
    L ∈ cuspSolid hS v h hk e (A.image (cuspOf h)) ↔ IsSolidIn v (cuspPoint hS g '' A) (e L) :=
  ⟨fun ⟨_, _, hAB, hL⟩ => Finset.image_injective (cuspOf_injective h) hAB ▸ hL,
    fun hL => ⟨A, hA, rfl, hL⟩⟩

variable {vert : Λ → Fin 4 → S.Cusp} (hvert : ∀ L i, (vert L i).1 = v (e L) i)
  (hg : S.IsEqualVolumeSystem g) (hfill : IsFilled v {P | S.IsCanonicalCell g P})

include hvert hg hfill

/-- A solid tetrahedron has the points of a simplex of the triangulation of its cell. -/
theorem exists_quadruple_of_mem_cuspSolid (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A)
    {L : Λ} (hL : IsSolidIn v (cuspPoint hS g '' A) (e L)) :
    ∃ q ∈ solidQuadruples (hΓ := hS) v h hk (Filling.centre (cuspSites (hΓ := hS) hk h) A),
      vert L = cuspOf h ∘ q ∧ Injective q ∧ Finset.univ.image q ⊆ A := by
  have hx := hA.centre_spec.1
  rw [cuspPoint_image_eq hA] at hL
  obtain ⟨q, hq, hqL⟩ := exists_mem_solidQuadruples hx hL
  have hQ := isQuadrupleTriangulation_solidQuadruples h hk hg hfill hx
  refine ⟨q, hq, funext fun i => Subtype.ext ((hvert L i).trans (hqL i).symm), hQ.injective hq, ?_⟩
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  have := hQ.mem q hq i
  rwa [hA.centre_spec.2] at this

/-- The vertices of a solid tetrahedron span and are a simplex of the cell. -/
theorem exists_simplex_of_mem_cuspSolid (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A)
    {L : Λ} (hL : IsSolidIn v (cuspPoint hS g '' A) (e L)) :
    ∃ q : Fin 4 → CuspSite hS g, vert L = cuspOf h ∘ q ∧ Injective q ∧
      ∃ Q : Finset (Finset (CuspSite hS g)),
        Filling.IsConeTriangulation (cuspSites (hΓ := hS) hk h).site A Q ∧
        Finset.univ.image q ∈ Q ∧
        Submodule.span ℝ ((cuspSites (hΓ := hS) hk h).site '' (Finset.univ.image q : Finset _)) =
          ⊤ := by
  obtain ⟨q, hq, hqv, hqi, -⟩ := exists_quadruple_of_mem_cuspSolid hvert hg hfill hA hL
  have hx := hA.centre_spec.1
  have hQ := (isQuadrupleTriangulation_solidQuadruples h hk hg hfill hx).isConeTriangulation hx
  rw [show hx.1.finite_contact.toFinset = A from
    Finset.coe_injective (by simpa using hA.centre_spec.2)] at hQ
  exact ⟨q, hqv, hqi, _, hQ, Finset.mem_image_of_mem _ hq,
    (hQ.span_eq _ (Finset.mem_image_of_mem _ hq)).trans hA.span_eq_top⟩

/-- Solid tetrahedra of a cell with the same vertices are equal. -/
theorem injOn_tetVerts_cuspSolid (he : Injective e) (P : Finset S.Cusp) :
    InjOn (tetVerts vert) (cuspSolid hS v h hk e P) := by
  rintro L hL L' ⟨A, hA, rfl, hL'⟩ heq
  rw [mem_cuspSolid_image hA] at hL
  refine he ((hfill.1 _ (isCanonicalCell_image hg hA)).2 hL hL' ?_)
  have := congrArg (fun s : Finset S.Cusp => Subtype.val '' (s : Set S.Cusp)) heq
  simpa [tetVerts, ← range_comp, Function.comp_def, hvert] using this

/-- Two solid tetrahedra of a cell with a common triangle, on one side of it, are equal. -/
theorem side_eq_of_form (he : Injective e) (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A)
    {s s' : Λ × Fin 4} (hs : IsSolidIn v (cuspPoint hS g '' A) (e s.1))
    (hs' : IsSolidIn v (cuspPoint hS g '' A) (e s'.1))
    (heq : sideVerts vert s = sideVerts vert s') {t : Finset (CuspSite hS g)}
    (ht : t.image (cuspOf h) = sideVerts vert s) {φ : Space →ₗ[ℝ] ℝ}
    (hφ : ∀ u ∈ t, φ (cuspSites (hΓ := hS) hk h |>.site u) = 0)
    (hpos : ∀ r : Λ × Fin 4, r = s ∨ r = s' → ∀ u, cuspOf h u = vert r.1 r.2 →
      0 < φ ((cuspSites (hΓ := hS) hk h).site u)) : s = s' := by
  obtain ⟨q, hqv, hqi, Q, hQ, hqQ, -⟩ := exists_simplex_of_mem_cuspSolid hvert hg hfill hA hs
  obtain ⟨q', hqv', hqi', Q', hQ', hqQ', -⟩ := exists_simplex_of_mem_cuspSolid hvert hg hfill hA hs'
  obtain ⟨q'', hq'', hqv'', -, -⟩ := exists_quadruple_of_mem_cuspSolid hvert hg hfill hA hs
  obtain ⟨r', hr', hrv', -, -⟩ := exists_quadruple_of_mem_cuspSolid hvert hg hfill hA hs'
  have hcomp := (cuspOf_injective (hΓ := hS) h).comp_left (α := Fin 4)
  obtain rfl : q'' = q := hcomp (hqv''.symm.trans hqv)
  obtain rfl : r' = q' := hcomp (hrv'.symm.trans hqv')
  have hx := hA.centre_spec.1
  have hT := (isQuadrupleTriangulation_solidQuadruples h hk hg hfill hx).isConeTriangulation hx
  have hside : ∀ {r : Λ × Fin 4} {p : Fin 4 → CuspSite hS g}, vert r.1 = cuspOf h ∘ p →
      sideVerts vert r = ((Finset.univ.erase r.2).image p).image (cuspOf h) := fun {r p} hp => by
    rw [sideVerts, hp, Finset.image_image]
  have ht₁ : t = (Finset.univ.erase s.2).image q'' :=
    Finset.image_injective (cuspOf_injective h) (ht.trans (hside hqv))
  have ht₂ : t = (Finset.univ.erase s'.2).image r' :=
    Finset.image_injective (cuspOf_injective h) ((ht.trans heq).trans (hside hqv'))
  have hsplit : ∀ {r : Fin 4} {p : Fin 4 → CuspSite hS g}, Injective p →
      insert (p r) ((Finset.univ.erase r).image p) = Finset.univ.image p ∧
        p r ∉ (Finset.univ.erase r).image p := fun {r p} hp => by
    rw [← Finset.image_insert, Finset.insert_erase (Finset.mem_univ r)]
    exact ⟨rfl, fun hm => by
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 hm
      exact Finset.ne_of_mem_erase hj (hp hje)⟩
  have h1 := hsplit (r := s.2) hqi
  have h2 := hsplit (r := s'.2) hqi'
  rw [← ht₁] at h1
  rw [← ht₂] at h2
  have hab : q'' s.2 = r' s'.2 := hT.eq_of_same_side h1.2 h2.2
    (h1.1.symm ▸ Finset.mem_image_of_mem _ hq'') (h2.1.symm ▸ Finset.mem_image_of_mem _ hr') hφ
    (hpos s (.inl rfl) _ (by rw [hqv]; rfl)) (hpos s' (.inr rfl) _ (by rw [hqv']; rfl))
  have hL : s.1 = s'.1 := injOn_tetVerts_cuspSolid hvert hg hfill he _
    ((mem_cuspSolid_image hA).2 hs) ((mem_cuspSolid_image hA).2 hs') (by
      rw [tetVerts, tetVerts, hqv, hqv', ← Finset.image_image, ← Finset.image_image, ← h1.1,
        ← h2.1, hab])
  refine Prod.ext hL (hqi ?_)
  have : cuspOf h ∘ q'' = cuspOf h ∘ r' := by rw [← hqv, ← hqv', hL]
  rw [hab, hcomp this]

/-- A triangle is a side of at most two solid tetrahedra of a cell. -/
theorem two_sided_cuspSolid (he : Injective e) (P : Finset S.Cusp) (s s' s'' : Λ × Fin 4)
    (hs : s.1 ∈ cuspSolid hS v h hk e P) (hs' : s'.1 ∈ cuspSolid hS v h hk e P)
    (hs'' : s''.1 ∈ cuspSolid hS v h hk e P) (hne : s ≠ s')
    (heq : sideVerts vert s = sideVerts vert s') (heq' : sideVerts vert s = sideVerts vert s'') :
    s'' = s ∨ s'' = s' := by
  obtain ⟨A, hA, rfl, hsA⟩ := hs
  rw [mem_cuspSolid_image hA] at hs' hs''
  obtain ⟨q, hqv, hqi, Q, hQ, hqQ, hspan⟩ := exists_simplex_of_mem_cuspSolid hvert hg hfill hA hsA
  set t := (Finset.univ.erase s.2).image q with ht
  have htop : Submodule.span ℝ ((cuspSites (hΓ := hS) hk h).site '' t) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 := finrank_span_finset_le_card (R := ℝ) (t.image (cuspSites (hΓ := hS) hk h).site)
    rw [Set.finrank, Finset.coe_image, htop, finrank_top, finrank_space] at h1
    have h2 : t.card ≤ 3 := Finset.card_image_le.trans
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)
    have := h1.trans (Finset.card_image_le.trans h2)
    omega
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ htop
  have hφt : ∀ u ∈ t, φ ((cuspSites (hΓ := hS) hk h).site u) = 0 := fun u hu =>
    LinearMap.mem_ker.1 (hφ (Submodule.subset_span ⟨u, hu, rfl⟩))
  have ht' : t.image (cuspOf h) = sideVerts vert s := by
    rw [sideVerts, hqv, ht, Finset.image_image]
  have hne0 : ∀ {r : Λ × Fin 4}, IsSolidIn v (cuspPoint hS g '' A) (e r.1) →
      sideVerts vert s = sideVerts vert r → ∀ u, cuspOf h u = vert r.1 r.2 →
        φ ((cuspSites (hΓ := hS) hk h).site u) ≠ 0 := by
    intro r hr hside u hu h0
    obtain ⟨p, hpv, hpi, -, -, -, hspan'⟩ := exists_simplex_of_mem_cuspSolid hvert hg hfill hA hr
    obtain rfl : u = p r.2 := cuspOf_injective h (by rw [hu, hpv]; rfl)
    refine hφ0 (LinearMap.ker_eq_top.1 (top_le_iff.1 (hspan' ▸ Submodule.span_le.2 ?_)))
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    by_cases hj : j = r.2
    · exact LinearMap.mem_ker.2 (hj ▸ h0)
    · refine LinearMap.mem_ker.2 (hφt _ ((cuspOf_injective h).mem_finset_image.1 ?_))
      rw [ht', hside, sideVerts, hpv]
      exact Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, rfl⟩
  have key : ∀ {r r' : Λ × Fin 4}, IsSolidIn v (cuspPoint hS g '' A) (e r.1) →
      IsSolidIn v (cuspPoint hS g '' A) (e r'.1) → sideVerts vert s = sideVerts vert r →
      sideVerts vert s = sideVerts vert r' → ∀ u u', cuspOf h u = vert r.1 r.2 →
      cuspOf h u' = vert r'.1 r'.2 →
      0 < φ ((cuspSites (hΓ := hS) hk h).site u) * φ ((cuspSites (hΓ := hS) hk h).site u') →
      r = r' := by
    intro r r' hr hr' e₁ e₂ u u' hu hu' hmul
    have hsame : ∀ r₀ : Λ × Fin 4, r₀ = r ∨ r₀ = r' → ∀ w, cuspOf h w = vert r₀.1 r₀.2 →
        0 < φ ((cuspSites (hΓ := hS) hk h).site u) * φ ((cuspSites (hΓ := hS) hk h).site w) := by
      rintro r₀ (rfl | rfl) w hw
      · rw [cuspOf_injective h (hw.trans hu.symm)]
        exact mul_self_pos.2 (hne0 hr e₁ u hu)
      · rwa [cuspOf_injective h (hw.trans hu'.symm)]
    exact side_eq_of_form hvert hg hfill he hA hr hr' (e₁.symm.trans e₂) (ht'.trans e₁)
      (φ := φ ((cuspSites (hΓ := hS) hk h).site u) • φ) (fun w hw => by simp [hφt w hw])
      (fun r₀ hr₀ w hw => by simpa using hsame r₀ hr₀ w hw)
  have hlift : ∀ {r : Λ × Fin 4}, IsSolidIn v (cuspPoint hS g '' A) (e r.1) →
      ∃ u, cuspOf h u = vert r.1 r.2 := fun {r} hr => by
    obtain ⟨u, -, hu⟩ := hr.1 ⟨r.2, rfl⟩
    exact ⟨u, Subtype.ext (hu.trans (hvert _ _).symm)⟩
  obtain ⟨u, hu⟩ := hlift hsA
  obtain ⟨u', hu'⟩ := hlift hs'
  obtain ⟨u'', hu''⟩ := hlift hs''
  have n1 := hne0 hsA rfl u hu
  have n2 := hne0 hs' heq u' hu'
  have n3 := hne0 hs'' heq' u'' hu''
  rcases lt_or_gt_of_ne (mul_ne_zero n1 n2) with h12 | h12
  · rcases lt_or_gt_of_ne (mul_ne_zero n3 n1) with h31 | h31
    · right
      refine key hs'' hs' heq' heq u'' u' hu'' hu' ?_
      have := mul_pos_of_neg_of_neg h31 h12
      nlinarith [mul_self_pos.2 n1]
    · exact .inl (key hs'' hsA heq' rfl u'' u hu'' hu h31)
  · exact absurd (key hsA hs' rfl heq u u' hu hu' h12) hne

/-- **The sides of the solid tetrahedra of a cell on a face are a front.** -/
theorem isFront_cuspSolid {nb : Λ × Fin 4 → Λ × Fin 4} (hP : IsPairing vert nb) (he : Bijective e)
    (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A)
    (hB : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) B) (hne : A ≠ B) (hAB : A ∩ B = F)
    (h3 : 3 ≤ F.card) :
    IsFront vert nb (F.image (cuspOf h)) (cuspSolid hS v h hk e (A.image (cuspOf h)))
      (sidesOn vert (cuspSolid hS v h hk e (A.image (cuspOf h))) (F.image (cuspOf h)))
      ((Filling.faceTrace (fun u : CuspSite hS g => u.vec) F
        ((solidQuadruples (hΓ := hS) v h hk
          (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image
            fun q => Finset.univ.image q)).image (Finset.image (cuspOf h))) := by
  have hinj := cuspOf_injective (hΓ := hS) h
  have hnull := quad_site_cuspSites (hΓ := hS) h hk
  have hF : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F := ⟨A, B, hA, hB, hne, hAB, h3⟩
  subst hAB
  set φ := Filling.facetForm (cuspSites (hΓ := hS) hk h) A B
  obtain ⟨hker, hfin⟩ := Filling.span_inter_eq_ker hnull hA hB hne h3
  have hinjOn : InjOn (sideVerts vert)
      (sidesOn vert (cuspSolid hS v h hk e (A.image (cuspOf h))) ((A ∩ B).image (cuspOf h))) := by
    rintro s ⟨hs, hsF⟩ s' ⟨hs', -⟩ heq
    rw [mem_cuspSolid_image hA] at hs hs'
    obtain ⟨t, htF, ht⟩ := Finset.subset_image_iff.1 hsF
    refine side_eq_of_form hvert hg hfill he.1 hA hs hs' heq ht (φ := φ) (fun u hu => ?_) ?_
    · obtain ⟨huA, huB⟩ := Finset.mem_inter.1 (htF hu)
      exact (hA.facetForm_nonneg hB huA).2.2 huB
    · intro r hr u hu
      have hrA : IsSolidIn v (cuspPoint hS g '' A) (e r.1) := by
        rcases hr with rfl | rfl <;> assumption
      have hrF : sideVerts vert r ⊆ (A ∩ B).image (cuspOf h) := by
        rcases hr with rfl | rfl
        exacts [hsF, heq ▸ hsF]
      obtain ⟨p, hpv, -, -, -, -, hspan⟩ := exists_simplex_of_mem_cuspSolid hvert hg hfill hA hrA
      obtain rfl : u = p r.2 := hinj (by rw [hu, hpv]; rfl)
      obtain ⟨p', hp', hpv', -, hpA⟩ := exists_quadruple_of_mem_cuspSolid hvert hg hfill hA hrA
      obtain rfl : p' = p := hinj.comp_left (hpv'.symm.trans hpv)
      obtain ⟨h0, h0'⟩ := hA.facetForm_nonneg hB
        (hpA (Finset.mem_image_of_mem p' (Finset.mem_univ r.2)))
      refine lt_of_le_of_ne h0 fun e0 => ?_
      have hle : Submodule.span ℝ ((cuspSites (hΓ := hS) hk h).site ''
          (Finset.univ.image p' : Finset _)) ≤ LinearMap.ker φ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
        by_cases hj : j = r.2
        · exact LinearMap.mem_ker.2 (hj ▸ e0.symm)
        · have hjF : p' j ∈ A ∩ B := hinj.mem_finset_image.1 (hrF (by
            rw [sideVerts, hpv]
            exact Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, rfl⟩))
          exact LinearMap.mem_ker.2 ((hA.facetForm_nonneg hB (Finset.mem_inter.1 hjF).1).2.2
            (Finset.mem_inter.1 hjF).2)
      rw [hspan, ← hker] at hle
      have := Submodule.finrank_mono hle
      rw [finrank_top, finrank_space, hfin] at this
      omega
  refine ⟨fun s hs => hs.1, fun s hs hn => hP.nb_ne s ?_, ?_, hinjOn,
    fun L hL i hi => .inr ⟨hL, hi⟩⟩
  · exact hinjOn ⟨hn, (hP.verts_nb s).trans_subset hs.2⟩ hs (hP.verts_nb s)
  · ext G
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Filling.faceTrace,
      Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨s, ⟨hs, hsF⟩, rfl⟩
      rw [mem_cuspSolid_image hA] at hs
      obtain ⟨q, hq, hqv, hqi, -⟩ := exists_quadruple_of_mem_cuspSolid hvert hg hfill hA hs
      obtain ⟨t, htF, ht⟩ := Finset.subset_image_iff.1 hsF
      have hts : t = (Finset.univ.erase s.2).image q := by
        apply Finset.image_injective hinj
        rw [ht, sideVerts, hqv, Finset.image_image]
      have htF' : t ⊆ A ∩ B := Finset.coe_subset.1 htF
      have h3t : t.card = 3 := by
        rw [hts, Finset.card_image_of_injective _ hqi,
          Finset.card_erase_of_mem (Finset.mem_univ _)]
        rfl
      have hsub : t ⊆ Finset.univ.image q ∩ (A ∩ B) :=
        Finset.subset_inter (hts ▸ Finset.image_subset_image (Finset.erase_subset _ _)) htF'
      obtain rfl : t = Finset.univ.image q ∩ (A ∩ B) := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        by_contra! hlt
        have hle : Finset.univ.image q ⊆ A ∩ B := fun w hw => by
          have : Finset.univ.image q ∩ (A ∩ B) = Finset.univ.image q :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
              rw [Finset.card_image_of_injective _ hqi]
              simp
              omega)
          exact (Finset.mem_inter.1 (this.symm ▸ hw)).2
        obtain ⟨q', hqv', -, -, -, -, hspan⟩ := exists_simplex_of_mem_cuspSolid hvert hg hfill hA hs
        obtain rfl : q' = q := hinj.comp_left (hqv'.symm.trans hqv)
        have := Submodule.finrank_mono (Submodule.span_mono (R := ℝ)
          (image_mono (f := (cuspSites (hΓ := hS) hk h).site) (Finset.coe_subset.2 hle)))
        rw [hspan, finrank_top, finrank_space, hfin] at this
        omega
      exact ⟨_, ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hF.span_eq_of_three hnull h3t htF'⟩, ht⟩
    · rintro ⟨_, ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hspan⟩, rfl⟩
      have hx := hA.centre_spec.1
      obtain ⟨L', ⟨hL', hqL'⟩, -⟩ :=
        existsUnique_lift_of_mem_solidQuadruples h hk hg hfill hx hq
      obtain ⟨L, rfl⟩ := he.2 L'
      rw [← cuspPoint_image_eq hA] at hL'
      have hqv : vert L = cuspOf h ∘ q :=
        funext fun i => Subtype.ext ((hvert L i).trans (hqL' i).symm)
      have hQ := (isQuadrupleTriangulation_solidQuadruples h hk hg hfill hx).isConeTriangulation hx
      have hqQ := Finset.mem_image_of_mem (fun q => Finset.univ.image q) hq
      have hcard : (Finset.univ.image q ∩ (A ∩ B)).card = 3 := by
        have := finrank_span_eq_card
          ((hQ.indep _ hqQ).mono (Finset.coe_subset.2 Finset.inter_subset_left :
            ((Finset.univ.image q ∩ (A ∩ B) : Finset _) : Set _) ⊆ _)).linearIndependent
        rw [← Set.image_eq_range, hspan] at this
        simpa only [Finset.coe_sort_coe, Fintype.card_coe] using this.symm.trans hfin
      have hmem : (Finset.univ.image q ∩ (A ∩ B)).image (cuspOf h) ∈
          (tetVerts vert L).powersetCard 3 := by
        rw [Finset.mem_powersetCard, Finset.card_image_of_injective _ hinj, hcard, tetVerts, hqv,
          ← Finset.image_image]
        exact ⟨Finset.image_subset_image Finset.inter_subset_left, rfl⟩
      obtain ⟨i, hi⟩ := (mem_powersetCard_tetVerts (hP.injective L)).1 hmem
      exact ⟨(L, i), ⟨(mem_cuspSolid_image hA).2 hL',
        hi.trans_subset (Finset.image_subset_image Finset.inter_subset_right)⟩, hi⟩

omit hg hfill in
/-- **In a realisation the solid tetrahedra have the vertices of the chosen simplices.** -/
theorem IsRealised.image_tetVerts_cuspSolid {R : Space → Finset (Fin 4 → CuspSite hS g)}
    (hT : IsRealised h hk R T v) (hg : S.IsEqualVolumeSystem g) (he : Surjective e)
    (P : Finset S.Cusp) :
    tetVerts vert '' cuspSolid hS v h hk e P =
      {s | ∃ A, Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A ∧ P = A.image (cuspOf h) ∧
        ∃ q ∈ R (Filling.centre (cuspSites (hΓ := hS) hk h) A),
          s = Finset.univ.image (cuspOf h ∘ q)} := by
  ext s
  constructor
  · rintro ⟨L, ⟨A, hA, rfl, hL⟩, rfl⟩
    obtain ⟨q, hq, hqv, -⟩ := exists_quadruple_of_mem_cuspSolid hvert hg hT.isFilled hA hL
    obtain ⟨q', hq', hqq⟩ :=
      exists_image_eq_of_quadruplePoints h (hT.solid _ hA.centre_spec.1) q hq
    exact ⟨A, hA, rfl, q', hq',
      by rw [tetVerts, hqv, ← Finset.image_image, ← hqq, Finset.image_image]⟩
  · rintro ⟨A, hA, rfl, q, hq, rfl⟩
    obtain ⟨q', hq', hqq⟩ :=
      exists_image_eq_of_quadruplePoints h (hT.solid _ hA.centre_spec.1).symm q hq
    obtain ⟨L', ⟨hL', hqL'⟩, -⟩ :=
      existsUnique_lift_of_mem_solidQuadruples h hk hg hT.isFilled hA.centre_spec.1 hq'
    obtain ⟨L, rfl⟩ := he L'
    rw [← cuspPoint_image_eq hA] at hL'
    refine ⟨L, (mem_cuspSolid_image hA).2 hL', ?_⟩
    rw [tetVerts, show vert L = cuspOf h ∘ q' from funext fun i => Subtype.ext
      ((hvert L i).trans (hqL' i).symm), ← Finset.image_image, hqq, Finset.image_image]

end SpineCalculus

end
