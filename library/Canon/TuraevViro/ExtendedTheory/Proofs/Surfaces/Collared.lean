/-
Glued triangulations of surfaces with a collar along the seam.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.Gluing
import Canon.DefectTQFT.Orbifold.Proofs.Family.Transport
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.CollaredUniqueness
import Canon.Lemmas.Bordism.Cylinder

/-!
# Gluing triangulations along a band

A triangulation with full ends of a bordism is pushed off its incoming end, and the prism over
the triangulation of the end fills the collar.  Glued to a triangulation of a bordism in front,
this gives a triangulation of the gluing in which the seam is followed by a band of prism
simplices, and in which the vertices of the pushed part come before those of the front part.

## Main results

* `DefectTQFT.FullEndsTriangulation.exists_collaredIn`: the collared triangulation.
* `DefectTQFT.FullEndsTriangulation.exists_glued_collared`: **gluing along a band**.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FullEndsTriangulation

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m}

/-- A point of the incoming collar at height zero is on the bottom of the cylinder. -/
theorem cylinder_inEnd (x : M.carrier) :
    (BordismB.cylinder M).inEnd x =
      toPrismSpace m M.carrier ((0 : Icc (0 : ℝ) 1), x) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  refine ((BordismB.cylinderInCollar_fst_eq_zero_iff _).2 ?_).trans rfl
  show halfLineCoord (halfLineMk 0) = 0
  simp

/-- A point of the outgoing collar at height zero is on the top of the cylinder. -/
theorem cylinder_outEnd (x : M.carrier) :
    (BordismB.cylinder M).outEnd x =
      toPrismSpace m M.carrier ((1 : Icc (0 : ℝ) 1), x) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  refine ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2 ?_).trans rfl
  show halfLineCoord (halfLineMk 0) = 0
  simp

variable {W : BordismB M N} {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier}

open Classical in
/-- **The collared triangulation.**  A triangulation with full ends is pushed off the incoming
end as a subcomplex, and the simplices left are those of the prism over the triangulation of that
end, whose bottom is the new end and whose top is the old one. -/
theorem exists_collaredIn (B₀ : FullEndsTriangulation W T₀ T₁) (h₀ : T₀.IsOfClass (𝓡 m) 1) :
    ∃ (B : FullEndsTriangulation W T₀ T₁) (e : Fin B₀.T.numVertices → Fin B.T.numVertices)
      (j : W.carrier → W.carrier),
      StrictMono e ∧ B.ι₁ = e ∘ B₀.ι₁ ∧ (∀ v, v ∈ range e ∨ v ∈ range B.ι₀) ∧
      (∀ x u, e x ≠ B.ι₀ u) ∧ (∀ s ∈ B₀.T.faces, s.image e ∈ B.T.faces) ∧
      (∀ s ∈ T₀.prismFaces, s.image (Fin.addCases B.ι₀ (e ∘ B₀.ι₀)) ∈ B.T.faces) ∧
      (∀ s ∈ B.T.faces, (∃ t ∈ B₀.T.faces, t.image e = s) ∨
        ∃ t ∈ T₀.prismFaces, t.image (Fin.addCases B.ι₀ (e ∘ B₀.ι₀)) = s) ∧
      (∀ (y : B₀.T.complex.stdRealization) (y' : B.T.complex.stdRealization),
        (∀ v, (y' : Fin B.T.numVertices → ℝ) (e v) = (y : Fin B₀.T.numVertices → ℝ) v) →
          B.T.toHomeomorph y' = j (B₀.T.toHomeomorph y)) ∧
      ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w → MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j w ∧
        W.orientation.PreservesAt W.orientation j w := by
  obtain ⟨j₁, j₂, hG⟩ := BordismB.exists_isGluing_cylinder_self W
  let Q : TriangulationB (BordismB.cylinder M).carrier := prismCylinder (m := m) T₀
  have hQ : Q.IsOfClass (𝓡∂ (m + 1)) 1 := isOfClass_prismCylinder h₀
  have hpoint : ∀ (p : Q.complex.stdRealization) (q : B₀.T.complex.stdRealization),
      j₁ (Q.toHomeomorph p) = j₂ (B₀.T.toHomeomorph q) ↔ ∃ z : Fin T₀.numVertices → ℝ,
        (p : Fin Q.numVertices → ℝ) = extend (Fin.natAdd T₀.numVertices) z 0 ∧
          (q : Fin B₀.T.numVertices → ℝ) = extend B₀.ι₀ z 0 := by
    intro p q
    have key : ∀ y : T₀.complex.stdRealization, ∃ q' : B₀.T.complex.stdRealization,
        (q' : Fin B₀.T.numVertices → ℝ) = extend B₀.ι₀ (y : _ → ℝ) 0 ∧
          B₀.T.toHomeomorph q' = W.inEnd (T₀.toHomeomorph y) := fun y => by
      obtain ⟨q', hq'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
        B₀.strictMono₀.injective (fun s hs => (B₀.mem_iff₀ s).2 hs) y
      exact ⟨q', hq', B₀.apply₀ y q' fun v =>
        (congrFun hq' _).trans (B₀.strictMono₀.injective.extend_apply _ _ v)⟩
    constructor
    · intro h
      obtain ⟨x, hp, hq⟩ := (hG.eq_iff _ _).1 h
      obtain ⟨y, rfl⟩ := T₀.toHomeomorph.surjective x
      obtain ⟨q', hq', hq''⟩ := key y
      refine ⟨y, congrArg Subtype.val (Q.toHomeomorph.injective
        (hp.trans ((cylinder_outEnd _).trans (prismCylinder_natAdd T₀ y).symm))), ?_⟩
      rw [← hq', B₀.T.toHomeomorph.injective (hq.trans hq''.symm)]
    · rintro ⟨z, hp, hq⟩
      have hz : z ∈ T₀.complex.stdRealization := by
        have h := (T₀.prismMap p).1.2
        rwa [show ((T₀.prismMap p).1 : Fin T₀.numVertices → ℝ) = z from
          (congrArg prismBase hp).trans (prismBase_extend_natAdd z)] at h
      obtain ⟨q', hq', hq''⟩ := key ⟨z, hz⟩
      refine (hG.eq_iff _ _).2 ⟨T₀.toHomeomorph ⟨z, hz⟩, ?_, ?_⟩
      · rw [show p = ⟨_, extend_natAdd_mem T₀ ⟨z, hz⟩⟩ from Subtype.ext hp]
        exact (prismCylinder_natAdd T₀ ⟨z, hz⟩).trans (cylinder_outEnd _).symm
      · rw [show q = q' from Subtype.ext (hq.trans hq'.symm)]
        exact hq''
  obtain ⟨T, g₀, g₁, hA⟩ := TriangulationB.exists_isAmalgam (T₀ := Q) hG.continuous_left
    hG.continuous_right
    hG.injective_left hG.injective_right
    (fun y => (Set.mem_union _ _ _).1 (hG.range_union.symm ▸ Set.mem_univ y))
    (Fin.natAdd T₀.numVertices) B₀.ι₀ (Fin.natAdd_injective _ _) B₀.strictMono₀.injective
    (fun u v => (Fin.strictMono_natAdd _).lt_iff_lt.trans B₀.strictMono₀.lt_iff_lt.symm) hpoint
  have hband : (Fin.addCases (g₀ ∘ Fin.castAdd T₀.numVertices) (g₁ ∘ B₀.ι₀) :
      Fin (T₀.numVertices + T₀.numVertices) → Fin T.numVertices) = g₀ := funext fun v => by
    induction v using Fin.addCases with
    | left u => rw [Fin.addCases_left]; rfl
    | right u => rw [Fin.addCases_right]; exact (hA.comm u).symm
  have hl : ∀ a b, g₀ (Fin.castAdd _ a) ≠ g₁ b := fun a b h => by
    obtain ⟨u, hu, -⟩ := hA.inter _ _ h
    exact castAdd_ne_natAdd a u hu.symm
  have hr : ∀ a b, g₀ a ≠ g₁ (B₀.ι₁ b) := fun a b h => by
    obtain ⟨u, -, hu⟩ := hA.inter _ _ h
    exact B₀.ne u b hu
  refine ⟨{
    T := T
    isOfClass := hA.isOfClass hQ B₀.isOfClass (hG.contMDiff_left.of_le (by simp))
      hG.injective_mfderiv_left (hG.contMDiff_right.of_le (by simp)) hG.injective_mfderiv_right
    ι₀ := g₀ ∘ Fin.castAdd _
    ι₁ := g₁ ∘ B₀.ι₁
    strictMono₀ := hA.strictMono₀.comp (Fin.strictMono_castAdd _)
    strictMono₁ := hA.strictMono₁.comp B₀.strictMono₁
    mem_iff₀ := fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    mem_iff₁ := fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    ne := fun a b => hl a _
    notMem := fun a b h => ?_
    apply₀ := fun y y' h => ?_
    apply₁ := fun y y' h => ?_ }, g₁, j₂, hA.strictMono₁, rfl,
    fun v => ?_, fun x u h => hl u x h.symm, hA.mem₁,
    fun s hs => ?_, fun s hs => ?_, hA.apply₁, fun w hw => ?_⟩
  · rw [← Finset.image_image] at hs
    rcases hA.exists_mem _ hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · have hts := Finset.image_injective hA.strictMono₀.injective h
      have h1 : (s.image (Fin.castAdd T₀.numVertices)).image (prismProj _) ∈ T₀.faces :=
        hts ▸ ht.1
      rwa [Finset.image_image, show prismProj T₀.numVertices ∘ Fin.castAdd _ = id from
        funext (prismProj_castAdd _), Finset.image_id] at h1
    · obtain ⟨v, hv⟩ := B₀.T.nonempty_of_mem t ht
      obtain ⟨a, ha, ha'⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem g₁ hv)
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ha
      exact absurd ha' (hl a v)
  · rw [← Finset.image_image]
    refine hA.mem₀ _ ?_
    have h := map_castAdd_mem_prismFaces T₀ hs
    rwa [Finset.map_eq_image] at h
  · rcases hA.exists_mem _ hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · obtain ⟨v, hv⟩ := Q.nonempty_of_mem t ht
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem g₀ hv)
      exact absurd hb.symm (hr v b)
    · rw [← Finset.image_image] at h
      exact (B₀.mem_iff₁ s).1 (Finset.image_injective hA.strictMono₁.injective h ▸ ht)
  · rw [← Finset.image_image]
    exact hA.mem₁ _ ((B₀.mem_iff₁ s).2 hs)
  · rcases hA.exists_mem _ h with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · obtain ⟨v, -, hv⟩ := Finset.mem_image.1
        (ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hr v b hv
    · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_insert_self _ _)
      exact hl a v hv.symm
  · rw [hA.apply₀ ⟨_, extend_castAdd_mem T₀ y⟩ y' (TriangulationB.apply_eq_of_comp_eq
      hA.strictMono₀.injective (Fin.castAdd_injective _ _) y ⟨_, extend_castAdd_mem T₀ y⟩ y'
      (fun v => (Fin.castAdd_injective _ _).extend_apply _ _ v) h)]
    refine (congrArg j₁ ((prismCylinder_castAdd T₀ y).trans (cylinder_inEnd _).symm)).trans ?_
    obtain ⟨ε, hε, he⟩ := hG.exists_inCollar
    exact he _ (by rw [(BordismB.halfLine_coord_eq_zero_iff _).2 rfl]; exact hε)
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization B₀.strictMono₁.injective
      (fun s hs => (B₀.mem_iff₁ s).2 hs) y
    have hval : ∀ v, (w : _ → ℝ) (B₀.ι₁ v) = (y : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (B₀.strictMono₁.injective.extend_apply _ _ v)
    rw [hA.apply₁ w y' (TriangulationB.apply_eq_of_comp_eq hA.strictMono₁.injective
      B₀.strictMono₁.injective y w y' hval h), B₀.apply₁ y w hval]
    obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
    exact he _ (by rw [(BordismB.halfLine_coord_eq_zero_iff _).2 rfl]; exact hε)
  · rcases hA.cover v with ⟨a, rfl⟩ | hv
    · induction a using Fin.addCases with
      | left u => exact Or.inr ⟨u, rfl⟩
      | right u => exact Or.inl ⟨B₀.ι₀ u, (hA.comm u).symm⟩
    · exact Or.inl hv
  · rw [hband]
    exact hA.mem₀ s hs
  · rw [hband]
    exact (hA.exists_mem s hs).symm
  · have hw' : w ∉ W.inCollar '' {p | p.1.1 0 = 0} := fun h =>
      (𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint w |>.1 hw
        (show w ∈ (𝓡∂ (m + 1)).boundary _ from W.boundary_eq ▸ Or.inl h)
    exact ⟨(hG.isLocalDiffeomorphAt_right w hw').mdifferentiableAt (by simp),
      hG.preservesAt_right w hw'⟩

variable {X : BordismB M P} {f : BordismB M N} {h : BordismB N P} {j₁ : f.carrier → X.carrier}
  {j₂ : h.carrier → X.carrier} {T₂ : TriangulationB P.carrier}

open Classical in
/-- **Gluing along a band.**  Triangulations with full ends of two bordisms, agreeing on the
common end, give one of a gluing: the first, a copy of the second pushed off the seam, whose
vertices come first, and between them the prism over the triangulation of the seam. -/
theorem exists_glued_collared (hG : BordismB.IsGluing f h X j₁ j₂)
    (A : FullEndsTriangulation f T₀ T₁) (B₀ : FullEndsTriangulation h T₁ T₂)
    (h₁ : T₁.IsOfClass (𝓡 m) 1) :
    ∃ (C : FullEndsTriangulation X T₀ T₂) (gA : Fin A.T.numVertices → Fin C.T.numVertices)
      (gR : Fin B₀.T.numVertices → Fin C.T.numVertices) (k : h.carrier → X.carrier),
      StrictMono gA ∧ StrictMono gR ∧ (∀ x y, gR x < gA y) ∧
      (∀ v, v ∈ range gA ∨ v ∈ range gR) ∧ C.ι₀ = gA ∘ A.ι₀ ∧ C.ι₁ = gR ∘ B₀.ι₁ ∧
      (∀ s ∈ A.T.faces, s.image gA ∈ C.T.faces) ∧ (∀ s ∈ B₀.T.faces, s.image gR ∈ C.T.faces) ∧
      (∀ s ∈ T₁.prismFaces, s.image (Fin.addCases (gA ∘ A.ι₁) (gR ∘ B₀.ι₀)) ∈ C.T.faces) ∧
      (∀ s ∈ C.T.faces, (∃ t ∈ A.T.faces, t.image gA = s) ∨
        (∃ t ∈ B₀.T.faces, t.image gR = s) ∨
        ∃ t ∈ T₁.prismFaces, t.image (Fin.addCases (gA ∘ A.ι₁) (gR ∘ B₀.ι₀)) = s) ∧
      (∀ (y : A.T.complex.stdRealization) (y' : C.T.complex.stdRealization),
        (∀ v, (y' : Fin C.T.numVertices → ℝ) (gA v) = (y : Fin A.T.numVertices → ℝ) v) →
          C.T.toHomeomorph y' = j₁ (A.T.toHomeomorph y)) ∧
      (∀ (y : B₀.T.complex.stdRealization) (y' : C.T.complex.stdRealization),
        (∀ v, (y' : Fin C.T.numVertices → ℝ) (gR v) = (y : Fin B₀.T.numVertices → ℝ) v) →
          C.T.toHomeomorph y' = k (B₀.T.toHomeomorph y)) ∧
      ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w → MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) k w ∧
        h.orientation.PreservesAt X.orientation k w := by
  obtain ⟨B, e, j, he, hB₁, hcov, hne, hmem, hband, hfaces, happly, hj⟩ :=
    exists_collaredIn B₀ h₁
  obtain ⟨C₀, g₁, g₂, hA, hι₀, hι₁⟩ := exists_gluing hG A B
  have hlr : ∀ a x, g₁ a ≠ g₂ (e x) := fun a x hax => by
    obtain ⟨u, -, hu⟩ := hA.inter _ _ hax
    exact hne x u hu.symm
  let c : Fin C₀.T.numVertices → ℕ := fun v => if v ∈ range (g₂ ∘ e) then 0 else 1
  have hc₀ : ∀ x, c (g₂ (e x)) = 0 := fun x => if_pos ⟨x, rfl⟩
  have hc₁ : ∀ a, c (g₁ a) = 1 := fun a => if_neg fun ⟨x, hx⟩ => hlr a x hx.symm
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono (fun v => toLex (c v, v))
    fun a b hab => (Prod.ext_iff.1 (toLex.injective hab)).2
  have hlt : ∀ a b, c a < c b → σ a < σ b := fun a b hab =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inl hab))
  have hA' : StrictMono (σ ∘ g₁) := fun a b hab =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [hc₁], hA.strictMono₀ hab⟩))
  have hR' : StrictMono (σ ∘ g₂ ∘ e) := fun a b hab =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [hc₀], hA.strictMono₁ (he hab)⟩))
  let C := C₀.transport (Diffeomorph.refl _ _ _) (EndIso.refl T₀ fun x => rfl)
    (EndIso.refl T₂ fun x => rfl) (fun x => rfl) (fun x => rfl) σ
    (by rw [hι₀]; exact hA'.comp A.strictMono₀)
    (by rw [hι₁, hB₁]; exact hR'.comp B₀.strictMono₁)
  have hb : σ ∘ g₂ ∘ Fin.addCases B.ι₀ (e ∘ B₀.ι₀) =
      Fin.addCases ((σ ∘ g₁) ∘ A.ι₁) ((σ ∘ g₂ ∘ e) ∘ B₀.ι₀) := funext fun v => by
    induction v using Fin.addCases with
    | left u => simp only [Function.comp_apply, Fin.addCases_left, hA.comm]
    | right u => simp only [Function.comp_apply, Fin.addCases_right]
  have hC : ∀ {t}, t ∈ C₀.T.faces → t.image σ ∈ C.T.faces := fun ht =>
    (mem_reindex_faces C₀.T σ).2 ht
  have hpt : ∀ (y : C₀.T.complex.stdRealization) (y' : C.T.complex.stdRealization),
      (∀ v, (y' : Fin C.T.numVertices → ℝ) (σ v) = (y : Fin C₀.T.numVertices → ℝ) v) →
        C.T.toHomeomorph y' = C₀.T.toHomeomorph y := fun y y' hy =>
    reindex_apply C₀.T σ y y' hy
  refine ⟨C, σ ∘ g₁, σ ∘ g₂ ∘ e, j₂ ∘ j, hA', hR', fun x y => hlt _ _ ?_, fun v => ?_, ?_, ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun y y' hy => ?_,
    fun y y' hy => ?_, fun w hw => ?_⟩
  · rw [Function.comp_apply, hc₀, hc₁]
    exact one_pos
  · obtain ⟨v, rfl⟩ := σ.surjective v
    rcases hA.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · rcases hcov b with ⟨x, rfl⟩ | ⟨u, rfl⟩
      · exact Or.inr ⟨x, rfl⟩
      · exact Or.inl ⟨A.ι₁ u, congrArg σ (hA.comm u)⟩
  · exact funext fun v => congrArg σ (congrFun hι₀ v)
  · exact funext fun v => congrArg σ ((congrFun hι₁ v).trans (congrArg g₂ (congrFun hB₁ v)))
  · have h' := hC (hA.mem₀ s hs)
    rwa [Finset.image_image] at h'
  · have h' := hC (hA.mem₁ _ (hmem s hs))
    rwa [Finset.image_image, Finset.image_image] at h'
  · have h' := hC (hA.mem₁ _ (hband s hs))
    rw [Finset.image_image, Finset.image_image] at h'
    exact hb ▸ h'
  · obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces C₀.T σ hs
    rcases hA.exists_mem t ht with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact Or.inl ⟨r, hr, (Finset.image_image (f := g₁) (g := σ)).symm⟩
    · rcases hfaces r hr with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inr (Or.inl ⟨q, hq,
          ((Finset.image_image (f := g₂) (g := σ)).trans
            (Finset.image_image (f := e) (g := σ ∘ g₂))).symm⟩)
      · refine Or.inr (Or.inr ⟨q, hq, hb ▸ ?_⟩)
        exact ((Finset.image_image (f := g₂) (g := σ)).trans
          (Finset.image_image (g := σ ∘ g₂))).symm
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hA.strictMono₀.injective
      hA.mem₀ y
    have hval : ∀ v, (w : _ → ℝ) (g₁ v) = (y : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (hA.strictMono₀.injective.extend_apply _ _ v)
    rw [hpt w y' (TriangulationB.apply_eq_of_comp_eq (T := C.T)
      σ.injective hA.strictMono₀.injective y w y'
      hval hy), hA.apply₀ y w hval]
  · obtain ⟨v, hv⟩ := HQFT.StateSum.exists_extend_mem_stdRealization he.injective hmem y
    have hval : ∀ x, (v : _ → ℝ) (e x) = (y : _ → ℝ) x := fun x =>
      (congrFun hv _).trans (he.injective.extend_apply _ _ x)
    obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hA.strictMono₁.injective
      hA.mem₁ v
    have hval' : ∀ x, (w : _ → ℝ) (g₂ x) = (v : _ → ℝ) x := fun x =>
      (congrFun hw _).trans (hA.strictMono₁.injective.extend_apply _ _ x)
    have hwy : ∀ x, (w : _ → ℝ) (g₂ (e x)) = (y : _ → ℝ) x := fun x =>
      (hval' _).trans (hval x)
    rw [hpt w y' (TriangulationB.apply_eq_of_comp_eq (T := C.T)
      σ.injective (hA.strictMono₁.injective.comp he.injective) y w y' hwy hy), hA.apply₁ v w hval',
      happly y v hval]
    rfl
  · obtain ⟨hjd, hjo⟩ := hj w hw
    obtain ⟨L, hL, -⟩ := id hjo
    have hint : (𝓡∂ (m + 1)).IsInteriorPoint (j w) :=
      MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv hjd
        (fun x => ⟨L.symm x, (hL _).symm.trans (L.apply_symm_apply x)⟩) hw
    have hw' : j w ∉ h.inCollar '' {p | p.1.1 0 = 0} := fun hb =>
      (𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint (j w) |>.1 hint
        (show j w ∈ (𝓡∂ (m + 1)).boundary _ from h.boundary_eq ▸ Or.inl hb)
    have hd := (hG.isLocalDiffeomorphAt_right _ hw').mdifferentiableAt (by simp)
    exact ⟨hd.comp w hjd, (hG.preservesAt_right _ hw').comp hjo hd hjd⟩

end DefectTQFT.FullEndsTriangulation
