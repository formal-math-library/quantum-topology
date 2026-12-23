/-
Gluing onto a kept triangulation with its incoming end numbered last.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.Gluing
import Canon.DefectTQFT.Orbifold.Proofs.Family.SumVertices
import Canon.DefectTQFT.Orbifold.Proofs.Family.Transport
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Collared

/-!
# Exact gluing onto one kept triangulation

A collared triangulation of a bordism can be numbered with its incoming end last.  It is then
glued to any triangulation of a bordism in front by increasing maps on both sides, exact on
points, and the vertices outside the front part come first.  So one triangulation of the second
bordism is kept through all the gluings.

## Main results

* `DefectTQFT.FullEndsTriangulation.exists_collaredIn_last`: a collar whose bottom is last.
* `DefectTQFT.FullEndsTriangulation.exists_glued_kept`: **gluing onto a kept triangulation**.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FullEndsTriangulation

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m} {T₀ : TriangulationB M.carrier}
  {T₁ : TriangulationB N.carrier} {T₂ : TriangulationB P.carrier}

open Classical in
/-- **A collar whose bottom is last.**  A triangulation with full ends has an embedded copy in
one with a band of prism simplices at the incoming end, whose bottom comes after all other
vertices; the copy moves the points by a map preserving the orientation on the interior. -/
theorem exists_collaredIn_last {W : BordismB M N} (B₀ : FullEndsTriangulation W T₀ T₁)
    (h₀ : T₀.IsOfClass (𝓡 m) 1) :
    ∃ (B : FullEndsTriangulation W T₀ T₁) (e : Fin B₀.T.numVertices → Fin B.T.numVertices)
      (j : W.carrier → W.carrier),
      StrictMono e ∧ B.ι₁ = e ∘ B₀.ι₁ ∧ (∀ v, v ∈ range e ∨ v ∈ range B.ι₀) ∧
      (∀ x u, e x < B.ι₀ u) ∧ (∀ s ∈ B₀.T.faces, s.image e ∈ B.T.faces) ∧
      (∀ s ∈ T₀.prismFaces, s.image (Fin.addCases B.ι₀ (e ∘ B₀.ι₀)) ∈ B.T.faces) ∧
      (∀ s ∈ B.T.faces, (∃ t ∈ B₀.T.faces, t.image e = s) ∨
        ∃ t ∈ T₀.prismFaces, t.image (Fin.addCases B.ι₀ (e ∘ B₀.ι₀)) = s) ∧
      (∀ (y : B₀.T.complex.stdRealization) (y' : B.T.complex.stdRealization),
        (∀ v, (y' : Fin B.T.numVertices → ℝ) (e v) = (y : Fin B₀.T.numVertices → ℝ) v) →
          B.T.toHomeomorph y' = j (B₀.T.toHomeomorph y)) ∧
      ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w → MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j w ∧
        W.orientation.PreservesAt W.orientation j w := by
  obtain ⟨B, e, j, he, hB₁, hcov, hne, hmem, hband, hfaces, happly, hj⟩ :=
    exists_collaredIn B₀ h₀
  let c : Fin B.T.numVertices → ℕ := fun v => if v ∈ range B.ι₀ then 1 else 0
  have hce : ∀ x, c (e x) = 0 := fun x => if_neg fun ⟨u, hu⟩ => hne x u hu.symm
  have hc₁ : ∀ u, c (B.ι₀ u) = 1 := fun u => if_pos ⟨u, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono (fun v => toLex (c v, v))
    fun a b hab => (Prod.ext_iff.1 (toLex.injective hab)).2
  have he' : StrictMono (σ ∘ e) := fun a b hab =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [hce], he hab⟩))
  let B' := B.transport (Diffeomorph.refl _ _ _) (EndIso.refl T₀ fun x => rfl)
    (EndIso.refl T₁ fun x => rfl) (fun x => rfl) (fun x => rfl) σ
    (fun a b hab => hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr
      ⟨by simp [EndIso.refl, hc₁], B.strictMono₀ hab⟩)))
    (by rw [hB₁]; exact he'.comp B₀.strictMono₁)
  have hb : σ ∘ Fin.addCases B.ι₀ (e ∘ B₀.ι₀) =
      Fin.addCases (σ ∘ B.ι₀) ((σ ∘ e) ∘ B₀.ι₀) := funext fun v => by
    induction v using Fin.addCases with
    | left u => simp only [Function.comp_apply, Fin.addCases_left]
    | right u => simp only [Function.comp_apply, Fin.addCases_right]
  have hC : ∀ {t}, t ∈ B.T.faces → t.image σ ∈ B'.T.faces := fun ht =>
    (mem_reindex_faces B.T σ).2 ht
  refine ⟨B', σ ∘ e, j, he', funext fun v => congrArg σ (congrFun hB₁ v), fun v => ?_,
    fun x u => hσ _ _ (Prod.Lex.lt_iff.2 (Or.inl ?_)), fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun y y' hy => ?_, hj⟩
  · obtain ⟨v, rfl⟩ := σ.surjective v
    rcases hcov v with ⟨x, rfl⟩ | ⟨u, rfl⟩
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨u, rfl⟩]
  · simp [EndIso.refl, hce, hc₁]
  · have h' := hC (hmem s hs)
    rwa [Finset.image_image] at h'
  · have h' := hC (hband s hs)
    rw [Finset.image_image] at h'
    exact hb ▸ h'
  · obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces B.T σ hs
    rcases hfaces t ht with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl ⟨q, hq, (Finset.image_image (f := e) (g := σ)).symm⟩
    · exact Or.inr ⟨q, hq, hb ▸ (Finset.image_image (g := σ)).symm⟩
  · obtain ⟨v, hv⟩ := HQFT.StateSum.exists_extend_mem_stdRealization he.injective hmem y
    have hval : ∀ x, (v : _ → ℝ) (e x) = (y : _ → ℝ) x := fun x =>
      (congrFun hv _).trans (he.injective.extend_apply _ _ x)
    refine (reindex_apply B.T σ v y' ?_).trans (happly y v hval)
    exact TriangulationB.apply_eq_of_comp_eq (T := B'.T) σ.injective he.injective y v y' hval hy

variable {f : BordismB M N} {h : BordismB N P} {X : BordismB M P} {j₁ : f.carrier → X.carrier}
  {j₂ : h.carrier → X.carrier}

open Classical in
/-- **Gluing onto a kept triangulation.**  If the incoming end of `B` comes last, `A` and `B` are
embedded by increasing maps, exactly on points, `A` as a full subcomplex, and the vertices of `B`
outside `A` come before those of `A`. -/
theorem exists_glued_kept (hG : BordismB.IsGluing f h X j₁ j₂)
    (A : FullEndsTriangulation f T₀ T₁) (B : FullEndsTriangulation h T₁ T₂)
    (hlast : ∀ v, v ∉ range B.ι₀ → ∀ u, v < B.ι₀ u) :
    ∃ (C : FullEndsTriangulation X T₀ T₂) (gA : Fin A.T.numVertices → Fin C.T.numVertices)
      (gB : Fin B.T.numVertices → Fin C.T.numVertices),
      StrictMono gA ∧ StrictMono gB ∧ gA ∘ A.ι₁ = gB ∘ B.ι₀ ∧
      (∀ v, v ∈ range gA ∨ v ∈ range gB) ∧ (∀ x, gB x ∈ range gA → x ∈ range B.ι₀) ∧
      (∀ x, gB x ∉ range gA → ∀ z, gB x < gA z) ∧ C.ι₀ = gA ∘ A.ι₀ ∧ C.ι₁ = gB ∘ B.ι₁ ∧
      (∀ s ∈ A.T.faces, s.image gA ∈ C.T.faces) ∧ (∀ s ∈ B.T.faces, s.image gB ∈ C.T.faces) ∧
      (∀ s ∈ C.T.faces, (∃ t ∈ A.T.faces, t.image gA = s) ∨ ∃ t ∈ B.T.faces, t.image gB = s) ∧
      (∀ u, u.image gA ∈ C.T.faces → u ∈ A.T.faces) ∧
      (∀ (y : A.T.complex.stdRealization) (y' : C.T.complex.stdRealization),
        (∀ v, (y' : Fin C.T.numVertices → ℝ) (gA v) = (y : Fin A.T.numVertices → ℝ) v) →
          C.T.toHomeomorph y' = j₁ (A.T.toHomeomorph y)) ∧
      ∀ (y : B.T.complex.stdRealization) (y' : C.T.complex.stdRealization),
        (∀ v, (y' : Fin C.T.numVertices → ℝ) (gB v) = (y : Fin B.T.numVertices → ℝ) v) →
          C.T.toHomeomorph y' = j₂ (B.T.toHomeomorph y) := by
  obtain ⟨C₀, g₁, g₂, hA, hι₀, hι₁⟩ := exists_gluing hG A B
  let c : Fin C₀.T.numVertices → ℕ := fun v => if v ∈ range g₁ then 1 else 0
  have hc₁ : ∀ a, c (g₁ a) = 1 := fun a => if_pos ⟨a, rfl⟩
  have hmid : ∀ {x}, g₂ x ∈ range g₁ → x ∈ range B.ι₀ := fun ⟨a, ha⟩ => by
    obtain ⟨u, -, hu⟩ := hA.inter _ _ ha
    exact ⟨u, hu⟩
  have hc₂ : ∀ u, c (g₂ (B.ι₀ u)) = 1 := fun u => hA.comm u ▸ hc₁ _
  have hc₀ : ∀ {x}, x ∉ range B.ι₀ → c (g₂ x) = 0 := fun hx => if_neg fun h' => hx (hmid h')
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono (fun v => toLex (c v, v))
    fun a b hab => (Prod.ext_iff.1 (toLex.injective hab)).2
  have hlt : ∀ a b, c a < c b → σ a < σ b := fun a b hab =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inl hab))
  have hA' : StrictMono (σ ∘ g₁) := fun a b hab =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [hc₁], hA.strictMono₀ hab⟩))
  have hB' : StrictMono (σ ∘ g₂) := fun a b hab => by
    by_cases ha : a ∈ range B.ι₀
    · have hb : b ∈ range B.ι₀ := by
        by_contra hb
        obtain ⟨u, rfl⟩ := ha
        exact (hlast b hb u).not_gt hab
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      exact hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [hc₂], hA.strictMono₁ hab⟩))
    · by_cases hb : b ∈ range B.ι₀
      · obtain ⟨w, rfl⟩ := hb
        exact hlt _ _ (by rw [hc₀ ha, hc₂]; exact one_pos)
      · exact hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [hc₀ ha, hc₀ hb], hA.strictMono₁ hab⟩))
  let C := C₀.transport (Diffeomorph.refl _ _ _) (EndIso.refl T₀ fun x => rfl)
    (EndIso.refl T₂ fun x => rfl) (fun x => rfl) (fun x => rfl) σ
    (by rw [hι₀]; exact hA'.comp A.strictMono₀)
    (by rw [hι₁]; exact hB'.comp B.strictMono₁)
  have hC : ∀ {t}, t ∈ C₀.T.faces → t.image σ ∈ C.T.faces := fun ht =>
    (mem_reindex_faces C₀.T σ).2 ht
  refine ⟨C, σ ∘ g₁, σ ∘ g₂, hA', hB', funext fun u => congrArg σ (hA.comm u), fun v => ?_,
    fun x ⟨a, ha⟩ => hmid ⟨a, σ.injective ha⟩, fun x hx z => hlt _ _ ?_,
    funext fun v => congrArg σ (congrFun hι₀ v), funext fun v => congrArg σ (congrFun hι₁ v),
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun u hu => ?_, fun y y' hy => ?_,
    fun y y' hy => ?_⟩
  · obtain ⟨v, rfl⟩ := σ.surjective v
    rcases hA.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]
  · rw [hc₁, hc₀ fun ⟨u, hu⟩ => hx ⟨A.ι₁ u, congrArg σ (hu ▸ hA.comm u)⟩]
    exact one_pos
  · have h' := hC (hA.mem₀ s hs)
    rwa [Finset.image_image] at h'
  · have h' := hC (hA.mem₁ s hs)
    rwa [Finset.image_image] at h'
  · obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces C₀.T σ hs
    rcases hA.exists_mem t ht with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    exacts [Or.inl ⟨r, hr, (Finset.image_image (g := σ)).symm⟩,
      Or.inr ⟨r, hr, (Finset.image_image (g := σ)).symm⟩]
  · have hu' : (u.image g₁).image σ ∈ C.T.faces := by rwa [Finset.image_image]
    rcases hA.exists_mem _ ((mem_reindex_faces C₀.T σ).1 hu') with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · exact Finset.image_injective hA.strictMono₀.injective he ▸ ht
    · -- such a simplex lies on the middle end
      have hsub : ∀ x ∈ t, ∃ w, B.ι₀ w = x := fun x hx => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem g₂ hx)
        exact hmid ⟨a, ha⟩
      obtain ⟨w, rfl⟩ : ∃ w : Finset (Fin T₁.numVertices), t = w.image B.ι₀ :=
        ⟨_, eq_image_filter _ hsub⟩
      have hw : (w.image A.ι₁).image g₁ = u.image g₁ := by
        rw [← he, Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun x _ => hA.comm x
      exact Finset.image_injective hA.strictMono₀.injective hw ▸
        (A.mem_iff₁ w).2 ((B.mem_iff₀ w).1 ht)
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hA.strictMono₀.injective
      hA.mem₀ y
    have hval : ∀ v, (w : _ → ℝ) (g₁ v) = (y : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (hA.strictMono₀.injective.extend_apply _ _ v)
    refine (reindex_apply C₀.T σ w y' ?_).trans (hA.apply₀ y w hval)
    exact TriangulationB.apply_eq_of_comp_eq (T := C.T) σ.injective hA.strictMono₀.injective y w y'
      hval hy
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hA.strictMono₁.injective
      hA.mem₁ y
    have hval : ∀ v, (w : _ → ℝ) (g₂ v) = (y : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (hA.strictMono₁.injective.extend_apply _ _ v)
    refine (reindex_apply C₀.T σ w y' ?_).trans (hA.apply₁ y w hval)
    exact TriangulationB.apply_eq_of_comp_eq (T := C.T) σ.injective hA.strictMono₁.injective y w y'
      hval hy

end DefectTQFT.FullEndsTriangulation
