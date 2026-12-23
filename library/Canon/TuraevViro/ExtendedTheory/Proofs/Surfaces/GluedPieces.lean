/-
Triangulations of two bordisms glued exactly with a cylinder between them.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.Gluing
import Canon.DefectTQFT.Orbifold.Proofs.Family.Transport
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Collared

/-!
# Gluing with a cylinder between

Triangulations with full ends of two bordisms with a cylinder glued between them give one of the
glued bordism: both are embedded exactly, the vertices of the second before those of the first,
and the simplices left are those of the prism over the common end.

## Main results

* `DefectTQFT.FullEndsTriangulation.exists_collaredOut`: a cylinder glued to the outgoing end.
* `DefectTQFT.FullEndsTriangulation.exists_glued_cylinder`: **two bordisms and the cylinder.**
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FullEndsTriangulation

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {Y : BordismB M N} {V : BordismB N P} {X : BordismB M P}
  {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier} {T₂ : TriangulationB P.carrier}
  {i₁ : W.carrier → Y.carrier} {i₂ : (BordismB.cylinder N).carrier → Y.carrier}
  {j₁ : Y.carrier → X.carrier} {j₂ : V.carrier → X.carrier}

open Classical in
/-- **A cylinder at the outgoing end.**  The bordism is embedded exactly, and the simplices left
are those of the prism over the end, whose bottom is the old end and whose top is the new one. -/
theorem exists_collaredOut (hG : BordismB.IsGluing W (BordismB.cylinder N) Y i₁ i₂)
    (A : FullEndsTriangulation W T₀ T₁) (h₁ : T₁.IsOfClass (𝓡 m) 1) :
    ∃ (B : FullEndsTriangulation Y T₀ T₁) (e : Fin A.T.numVertices → Fin B.T.numVertices),
      StrictMono e ∧ B.ι₀ = e ∘ A.ι₀ ∧ (∀ v, v ∈ range e ∨ v ∈ range B.ι₁) ∧
      (∀ x u, e x ≠ B.ι₁ u) ∧ (∀ s ∈ A.T.faces, s.image e ∈ B.T.faces) ∧
      (∀ s ∈ T₁.prismFaces, s.image (Fin.addCases (e ∘ A.ι₁) B.ι₁) ∈ B.T.faces) ∧
      (∀ s ∈ B.T.faces, (∃ t ∈ A.T.faces, t.image e = s) ∨
        ∃ t ∈ T₁.prismFaces, t.image (Fin.addCases (e ∘ A.ι₁) B.ι₁) = s) ∧
      (∀ (y : A.T.complex.stdRealization) (y' : B.T.complex.stdRealization),
        (∀ v, (y' : Fin B.T.numVertices → ℝ) (e v) = (y : Fin A.T.numVertices → ℝ) v) →
          B.T.toHomeomorph y' = i₁ (A.T.toHomeomorph y)) ∧
      ∀ (y : (prismCylinder (m := m) T₁).complex.stdRealization) (y' : B.T.complex.stdRealization),
        (∀ v, (y' : Fin B.T.numVertices → ℝ) (Fin.addCases (e ∘ A.ι₁) B.ι₁ v) =
            (y : Fin (T₁.numVertices + T₁.numVertices) → ℝ) v) →
          B.T.toHomeomorph y' = i₂ ((prismCylinder (m := m) T₁).toHomeomorph y) := by
  let Q : TriangulationB (BordismB.cylinder N).carrier := prismCylinder (m := m) T₁
  have hQ : Q.IsOfClass (𝓡∂ (m + 1)) 1 := isOfClass_prismCylinder h₁
  have hpoint : ∀ (p : A.T.complex.stdRealization) (q : Q.complex.stdRealization),
      i₁ (A.T.toHomeomorph p) = i₂ (Q.toHomeomorph q) ↔ ∃ z : Fin T₁.numVertices → ℝ,
        (p : Fin A.T.numVertices → ℝ) = extend A.ι₁ z 0 ∧
          (q : Fin Q.numVertices → ℝ) = extend (Fin.castAdd T₁.numVertices) z 0 := by
    intro p q
    have key : ∀ y : T₁.complex.stdRealization, ∃ p' : A.T.complex.stdRealization,
        (p' : Fin A.T.numVertices → ℝ) = extend A.ι₁ (y : _ → ℝ) 0 ∧
          A.T.toHomeomorph p' = W.outEnd (T₁.toHomeomorph y) := fun y => by
      obtain ⟨p', hp'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
        A.strictMono₁.injective (fun s hs => (A.mem_iff₁ s).2 hs) y
      exact ⟨p', hp', A.apply₁ y p' fun v =>
        (congrFun hp' _).trans (A.strictMono₁.injective.extend_apply _ _ v)⟩
    constructor
    · intro h
      obtain ⟨x, hp, hq⟩ := (hG.eq_iff _ _).1 h
      obtain ⟨y, rfl⟩ := T₁.toHomeomorph.surjective x
      obtain ⟨p', hp', hp''⟩ := key y
      refine ⟨y, ?_, congrArg Subtype.val (Q.toHomeomorph.injective
        (hq.trans ((cylinder_inEnd _).trans (prismCylinder_castAdd T₁ y).symm)))⟩
      rw [← hp', A.T.toHomeomorph.injective (hp.trans hp''.symm)]
    · rintro ⟨z, hp, hq⟩
      have hz : z ∈ T₁.complex.stdRealization := by
        have h := (T₁.prismMap q).1.2
        rwa [show ((T₁.prismMap q).1 : Fin T₁.numVertices → ℝ) = z from
          (congrArg prismBase hq).trans (prismBase_extend_castAdd z)] at h
      obtain ⟨p', hp', hp''⟩ := key ⟨z, hz⟩
      refine (hG.eq_iff _ _).2 ⟨T₁.toHomeomorph ⟨z, hz⟩, ?_, ?_⟩
      · rw [show p = p' from Subtype.ext (hp.trans hp'.symm)]
        exact hp''
      · rw [show q = ⟨_, extend_castAdd_mem T₁ ⟨z, hz⟩⟩ from Subtype.ext hq]
        exact (prismCylinder_castAdd T₁ ⟨z, hz⟩).trans (cylinder_inEnd _).symm
  obtain ⟨T, g₀, g₁, hA⟩ := TriangulationB.exists_isAmalgam (T₁ := Q) hG.continuous_left
    hG.continuous_right
    hG.injective_left hG.injective_right
    (fun y => (Set.mem_union _ _ _).1 (hG.range_union.symm ▸ Set.mem_univ y))
    A.ι₁ (Fin.castAdd T₁.numVertices) A.strictMono₁.injective (Fin.castAdd_injective _ _)
    (fun u v => A.strictMono₁.lt_iff_lt.trans (Fin.strictMono_castAdd _).lt_iff_lt.symm) hpoint
  have hband : (Fin.addCases (g₀ ∘ A.ι₁) (g₁ ∘ Fin.natAdd T₁.numVertices) :
      Fin (T₁.numVertices + T₁.numVertices) → Fin T.numVertices) = g₁ := funext fun v => by
    induction v using Fin.addCases with
    | left u => rw [Fin.addCases_left]; exact hA.comm u
    | right u => rw [Fin.addCases_right]; rfl
  have hl : ∀ a b, g₀ a ≠ g₁ (Fin.natAdd _ b) := fun a b h => by
    obtain ⟨u, -, hu⟩ := hA.inter _ _ h
    exact castAdd_ne_natAdd u b hu
  have hr : ∀ a b, g₀ (A.ι₀ a) ≠ g₁ b := fun a b h => by
    obtain ⟨u, hu, -⟩ := hA.inter _ _ h
    exact A.ne a u hu.symm
  refine ⟨{
    T := T
    isOfClass := hA.isOfClass A.isOfClass hQ (hG.contMDiff_left.of_le (by simp))
      hG.injective_mfderiv_left (hG.contMDiff_right.of_le (by simp)) hG.injective_mfderiv_right
    ι₀ := g₀ ∘ A.ι₀
    ι₁ := g₁ ∘ Fin.natAdd _
    strictMono₀ := hA.strictMono₀.comp A.strictMono₀
    strictMono₁ := hA.strictMono₁.comp (Fin.strictMono_natAdd _)
    mem_iff₀ := fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    mem_iff₁ := fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    ne := fun a b => hl _ b
    notMem := fun a b h => ?_
    apply₀ := fun y y' h => ?_
    apply₁ := fun y y' h => ?_ }, g₀, hA.strictMono₀, rfl,
    fun v => ?_, hl, hA.mem₀, fun s hs => ?_, fun s hs => ?_, hA.apply₀, fun y y' h => ?_⟩
  · rw [← Finset.image_image] at hs
    rcases hA.exists_mem _ hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · exact (A.mem_iff₀ s).1 (Finset.image_injective hA.strictMono₀.injective h ▸ ht)
    · obtain ⟨v, hv⟩ := Q.nonempty_of_mem t ht
      obtain ⟨a, ha, ha'⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem g₁ hv)
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ha
      exact absurd ha' (hr a v)
  · rw [← Finset.image_image]
    exact hA.mem₀ _ ((A.mem_iff₀ s).2 hs)
  · rw [← Finset.image_image] at hs
    rcases hA.exists_mem _ hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · obtain ⟨v, hv⟩ := A.T.nonempty_of_mem t ht
      obtain ⟨b, hb, hb'⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem g₀ hv)
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb
      exact absurd hb'.symm (hl v b)
    · have hts := Finset.image_injective hA.strictMono₁.injective h
      have h1 : (s.image (Fin.natAdd T₁.numVertices)).image (prismProj _) ∈ T₁.faces :=
        hts ▸ ht.1
      rwa [Finset.image_image, show prismProj T₁.numVertices ∘ Fin.natAdd _ = id from
        funext (prismProj_natAdd _), Finset.image_id] at h1
  · rw [← Finset.image_image]
    refine hA.mem₁ _ ?_
    have h := map_natAdd_mem_prismFaces T₁ hs
    rwa [Finset.map_eq_image] at h
  · rcases hA.exists_mem _ h with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · obtain ⟨v, -, hv⟩ := Finset.mem_image.1
        (ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hl v b hv
    · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_insert_self _ _)
      exact hr a v hv.symm
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization A.strictMono₀.injective
      (fun s hs => (A.mem_iff₀ s).2 hs) y
    have hval : ∀ v, (w : _ → ℝ) (A.ι₀ v) = (y : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (A.strictMono₀.injective.extend_apply _ _ v)
    rw [hA.apply₀ w y' (TriangulationB.apply_eq_of_comp_eq hA.strictMono₀.injective
      A.strictMono₀.injective y w y' hval h), A.apply₀ y w hval]
    obtain ⟨ε, hε, he⟩ := hG.exists_inCollar
    exact he _ (by rw [(BordismB.halfLine_coord_eq_zero_iff _).2 rfl]; exact hε)
  · rw [hA.apply₁ ⟨_, extend_natAdd_mem T₁ y⟩ y' (TriangulationB.apply_eq_of_comp_eq
      hA.strictMono₁.injective (Fin.natAdd_injective _ _) y ⟨_, extend_natAdd_mem T₁ y⟩ y'
      (fun v => (Fin.natAdd_injective _ _).extend_apply _ _ v) h)]
    refine (congrArg i₂ ((prismCylinder_natAdd T₁ y).trans (cylinder_outEnd _).symm)).trans ?_
    obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
    exact he _ (by rw [(BordismB.halfLine_coord_eq_zero_iff _).2 rfl]; exact hε)
  · rcases hA.cover v with hv | ⟨a, rfl⟩
    · exact Or.inl hv
    · induction a using Fin.addCases with
      | left u => exact Or.inl ⟨A.ι₁ u, hA.comm u⟩
      | right u => exact Or.inr ⟨u, rfl⟩
  · rw [hband]
    exact hA.mem₁ s hs
  · rw [hband]
    exact hA.exists_mem s hs
  · exact hA.apply₁ y y' fun v =>
      (congrArg (fun u => (y' : Fin T.numVertices → ℝ) u) (congrFun hband v)).symm.trans (h v)

open Classical in
/-- **Two bordisms and a cylinder between them.**  The two triangulations are embedded exactly,
the second before the first, and the prism over the common end fills the cylinder. -/
theorem exists_glued_cylinder (hG₁ : BordismB.IsGluing W (BordismB.cylinder N) Y i₁ i₂)
    (hG₂ : BordismB.IsGluing Y V X j₁ j₂) (A : FullEndsTriangulation W T₀ T₁)
    (B : FullEndsTriangulation V T₁ T₂) (h₁ : T₁.IsOfClass (𝓡 m) 1) :
    ∃ (C : FullEndsTriangulation X T₀ T₂) (gA : Fin A.T.numVertices → Fin C.T.numVertices)
      (gR : Fin B.T.numVertices → Fin C.T.numVertices),
      StrictMono gA ∧ StrictMono gR ∧ (∀ x y, gR x < gA y) ∧
      (∀ v, v ∈ range gA ∨ v ∈ range gR) ∧ C.ι₀ = gA ∘ A.ι₀ ∧ C.ι₁ = gR ∘ B.ι₁ ∧
      (∀ s ∈ A.T.faces, s.image gA ∈ C.T.faces) ∧ (∀ s ∈ B.T.faces, s.image gR ∈ C.T.faces) ∧
      (∀ s ∈ T₁.prismFaces, s.image (Fin.addCases (gA ∘ A.ι₁) (gR ∘ B.ι₀)) ∈ C.T.faces) ∧
      (∀ s ∈ C.T.faces, (∃ t ∈ A.T.faces, t.image gA = s) ∨
        (∃ t ∈ B.T.faces, t.image gR = s) ∨
        ∃ t ∈ T₁.prismFaces, t.image (Fin.addCases (gA ∘ A.ι₁) (gR ∘ B.ι₀)) = s) ∧
      (∀ (y : A.T.complex.stdRealization) (y' : C.T.complex.stdRealization),
        (∀ v, (y' : Fin C.T.numVertices → ℝ) (gA v) = (y : Fin A.T.numVertices → ℝ) v) →
          C.T.toHomeomorph y' = j₁ (i₁ (A.T.toHomeomorph y))) ∧
      (∀ (y : B.T.complex.stdRealization) (y' : C.T.complex.stdRealization),
        (∀ v, (y' : Fin C.T.numVertices → ℝ) (gR v) = (y : Fin B.T.numVertices → ℝ) v) →
          C.T.toHomeomorph y' = j₂ (B.T.toHomeomorph y)) ∧
      ∀ (y : (prismCylinder (m := m) T₁).complex.stdRealization) (y' : C.T.complex.stdRealization),
        (∀ v, (y' : Fin C.T.numVertices → ℝ) (Fin.addCases (gA ∘ A.ι₁) (gR ∘ B.ι₀) v) =
            (y : Fin (T₁.numVertices + T₁.numVertices) → ℝ) v) →
          C.T.toHomeomorph y' = j₁ (i₂ ((prismCylinder (m := m) T₁).toHomeomorph y)) := by
  obtain ⟨D, e, he, hD₀, hcov, hne, hmem, hband, hfaces, happly, hprism⟩ :=
    exists_collaredOut hG₁ A h₁
  obtain ⟨C₀, g₁, g₂, hA, hι₀, hι₁⟩ := exists_gluing hG₂ D B
  have hlr : ∀ a x, g₁ (e a) ≠ g₂ x := fun a x hax => by
    obtain ⟨u, hu, -⟩ := hA.inter _ _ hax
    exact hne a u hu.symm
  let c : Fin C₀.T.numVertices → ℕ := fun v => if v ∈ range g₂ then 0 else 1
  have hc₀ : ∀ x, c (g₂ x) = 0 := fun x => if_pos ⟨x, rfl⟩
  have hc₁ : ∀ a, c (g₁ (e a)) = 1 := fun a => if_neg fun ⟨x, hx⟩ => hlr a x hx.symm
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono (fun v => toLex (c v, v))
    fun a b hab => (Prod.ext_iff.1 (toLex.injective hab)).2
  have hlt : ∀ a b, c a < c b → σ a < σ b := fun a b hab =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inl hab))
  have hA' : StrictMono (σ ∘ g₁ ∘ e) := fun a b hab =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [hc₁], hA.strictMono₀ (he hab)⟩))
  have hR' : StrictMono (σ ∘ g₂) := fun a b hab =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [hc₀], hA.strictMono₁ hab⟩))
  let C := C₀.transport (Diffeomorph.refl _ _ _) (EndIso.refl T₀ fun x => rfl)
    (EndIso.refl T₂ fun x => rfl) (fun x => rfl) (fun x => rfl) σ
    (by rw [hι₀, hD₀]; exact hA'.comp A.strictMono₀)
    (by rw [hι₁]; exact hR'.comp B.strictMono₁)
  have hb : σ ∘ g₁ ∘ Fin.addCases (e ∘ A.ι₁) D.ι₁ =
      Fin.addCases ((σ ∘ g₁ ∘ e) ∘ A.ι₁) ((σ ∘ g₂) ∘ B.ι₀) := funext fun v => by
    induction v using Fin.addCases with
    | left u => simp only [Function.comp_apply, Fin.addCases_left]
    | right u => simp only [Function.comp_apply, Fin.addCases_right, hA.comm]
  have hC : ∀ {t}, t ∈ C₀.T.faces → t.image σ ∈ C.T.faces := fun ht =>
    (mem_reindex_faces C₀.T σ).2 ht
  have hpt : ∀ (y : C₀.T.complex.stdRealization) (y' : C.T.complex.stdRealization),
      (∀ v, (y' : Fin C.T.numVertices → ℝ) (σ v) = (y : Fin C₀.T.numVertices → ℝ) v) →
        C.T.toHomeomorph y' = C₀.T.toHomeomorph y := fun y y' hy =>
    reindex_apply C₀.T σ y y' hy
  refine ⟨C, σ ∘ g₁ ∘ e, σ ∘ g₂, hA', hR', fun x y => hlt _ _ ?_, fun v => ?_, ?_, ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun y y' hy => ?_,
    fun y y' hy => ?_, fun y y' hy => ?_⟩
  · rw [Function.comp_apply, hc₀, hc₁]
    exact one_pos
  · obtain ⟨v, rfl⟩ := σ.surjective v
    rcases hA.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rcases hcov a with ⟨x, rfl⟩ | ⟨u, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨B.ι₀ u, congrArg σ (hA.comm u).symm⟩
    · exact Or.inr ⟨b, rfl⟩
  · exact funext fun v => congrArg σ ((congrFun hι₀ v).trans (congrArg g₁ (congrFun hD₀ v)))
  · exact funext fun v => congrArg σ (congrFun hι₁ v)
  · have h' := hC (hA.mem₀ _ (hmem s hs))
    rwa [Finset.image_image, Finset.image_image] at h'
  · have h' := hC (hA.mem₁ s hs)
    rwa [Finset.image_image] at h'
  · have h' := hC (hA.mem₀ _ (hband s hs))
    rw [Finset.image_image, Finset.image_image] at h'
    exact hb ▸ h'
  · obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces C₀.T σ hs
    rcases hA.exists_mem t ht with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · rcases hfaces r hr with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨q, hq,
          ((Finset.image_image (f := g₁) (g := σ)).trans
            (Finset.image_image (f := e) (g := σ ∘ g₁))).symm⟩
      · refine Or.inr (Or.inr ⟨q, hq, hb ▸ ?_⟩)
        exact ((Finset.image_image (f := g₁) (g := σ)).trans
          (Finset.image_image (g := σ ∘ g₁))).symm
    · exact Or.inr (Or.inl ⟨r, hr, (Finset.image_image (f := g₂) (g := σ)).symm⟩)
  · obtain ⟨v, hv⟩ := HQFT.StateSum.exists_extend_mem_stdRealization he.injective hmem y
    have hval : ∀ x, (v : _ → ℝ) (e x) = (y : _ → ℝ) x := fun x =>
      (congrFun hv _).trans (he.injective.extend_apply _ _ x)
    obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hA.strictMono₀.injective
      hA.mem₀ v
    have hval' : ∀ x, (w : _ → ℝ) (g₁ x) = (v : _ → ℝ) x := fun x =>
      (congrFun hw _).trans (hA.strictMono₀.injective.extend_apply _ _ x)
    have hwy : ∀ x, (w : _ → ℝ) (g₁ (e x)) = (y : _ → ℝ) x := fun x =>
      (hval' _).trans (hval x)
    rw [hpt w y' (TriangulationB.apply_eq_of_comp_eq (T := C.T)
      σ.injective (hA.strictMono₀.injective.comp he.injective) y w y' hwy hy), hA.apply₀ v w hval',
      happly y v hval]
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hA.strictMono₁.injective
      hA.mem₁ y
    have hval : ∀ v, (w : _ → ℝ) (g₂ v) = (y : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (hA.strictMono₁.injective.extend_apply _ _ v)
    rw [hpt w y' (TriangulationB.apply_eq_of_comp_eq (T := C.T)
      σ.injective hA.strictMono₁.injective y w y' hval hy), hA.apply₁ y w hval]
  · have hbi : Injective (Fin.addCases (e ∘ A.ι₁) D.ι₁ :
        Fin (T₁.numVertices + T₁.numVertices) → Fin D.T.numVertices) := fun u x hux => by
      induction u using Fin.addCases <;> induction x using Fin.addCases <;>
        simp only [Fin.addCases_left, Fin.addCases_right, Function.comp_apply] at hux
      · exact congrArg _ (A.strictMono₁.injective (he.injective hux))
      · exact absurd hux (hne _ _)
      · exact absurd hux.symm (hne _ _)
      · exact congrArg _ (D.strictMono₁.injective hux)
    obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T := prismCylinder (m := m) T₁) hbi hband y
    have hval : ∀ x, (z : Fin D.T.numVertices → ℝ) (Fin.addCases (e ∘ A.ι₁) D.ι₁ x) =
        (y : Fin (T₁.numVertices + T₁.numVertices) → ℝ) x := fun x =>
      (congrFun hz _).trans (hbi.extend_apply _ _ x)
    obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hA.strictMono₀.injective
      hA.mem₀ z
    have hwz : ∀ x, (w : _ → ℝ) (g₁ x) = (z : _ → ℝ) x := fun x =>
      (congrFun hw _).trans (hA.strictMono₀.injective.extend_apply _ _ x)
    rw [hpt w y' (TriangulationB.apply_eq_of_comp_eq (T := C.T) σ.injective
      (hA.strictMono₀.injective.comp hbi) y w y' (fun x => (hwz _).trans (hval x))
      fun x => (congrArg (y' : Fin C.T.numVertices → ℝ) (congrFun hb x)).trans (hy x)),
      hA.apply₀ z w hwz, hprism y z hval]

end DefectTQFT.FullEndsTriangulation
