import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.LoopCentral
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.NarrowRealisation

/-!
# A loop round a bunch of strands of a row

Above any tangle realised at a flat row a loop round a bunch of consecutive strands of the row, in
a smaller window of the upper half of the box, acts on the value of the row by an element of the
algebra of these strands between straight ones, whose coefficient of the identity is the
eigenvalue of the loop, and by the eigenvalue of a loop round `c` strands on what comes through a
clasp of `c` strands.

## Main results

* `Canon.Skein.BoxAlgebra.IsFlatRow.exists_encircled`
-/

noncomputable section

open Set Function Bundle Module CategoryTheory
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling TL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {W : FibreWindow I o p}

variable [T2Space F] [T2Space M] [SecondCountableTopology M] {s : F → M} {K : Type*} [Field K]
  {A : Kˣ} {δ : K} {C : Set (TangentBundle J M)} {k n m : ℕ} {x : Fin (k + n + m) → ℝ}
  (hE : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
  (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)

include hE hps hδA hδ

/-- **A loop round a bunch of strands.** There are an interval holding just the `n` strands after
the first `k` and an element `ℓ` with the eigenvalue of a loop round `n` strands at the identity,
and that of a loop round `c` strands on what comes through a clasp of `c` strands, such that every
matching is realised by a link, straight over the upper half of the window, beside which the loop
round the interval, high in the box, gives the value of the matching followed by `ℓ` between
straight strands. -/
theorem IsFlatRow.exists_encircled (h : IsFlatRow W C x)
    {val : TemperleyLieb δ (k + n + m) →ₗ[K] SkeinModule o K A} (hval : IsRowValue W C x val) :
    ∃ (f : ℝ → ℝ) (ℓ : TemperleyLieb δ n), ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
      (∀ j, x (Fin.castAdd m (Fin.natAdd k j)) ∈ f '' Ioo (-(3 / 4)) (3 / 4)) ∧
      (∀ t, |f t| < 1 ∧ (∀ j, x (Fin.castAdd m (Fin.castAdd n j)) < f t) ∧
        ∀ j, f t < x (Fin.natAdd (k + n) j)) ∧
      idCoeff ℓ = loopEigen A n ∧
      (∀ (c : ℕ) (P : TemperleyLieb δ c), IsInternalClasp P →
        ∀ (G : TLCat.of δ n ⟶ TLCat.of δ c) (e : TLCat.of δ c ⟶ TLCat.of δ n)
          (D : PlanarMatching (k + n + m) (k + n + m)),
          val (diagram δ D ≫ tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ k))
              (G ≫ P.asHom ≫ e ≫ ℓ.asHom)) (𝟙 (TLCat.of δ m))) =
            loopEigen A c • val (diagram δ D ≫ tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ k))
              (G ≫ P.asHom ≫ e)) (𝟙 (TLCat.of δ m)))) ∧
      ∀ D, ∃ (W' : FibreWindow I o p) (c : ℕ) (L X : FramedLink J M),
        IsSubWindow W W' (Prod.map f upperLevel) ∧ Realises W C x D c L ∧
        X.support = L.support ∪ framed J W'.space '' axisMeridian 0 ∧
        (∀ S, IsFlatOver W L S → ∀ z ∈ S, 0 < z.2 → ∃ i, z.1 = x i) ∧
        SkeinModule.mk o K A L = δ ^ c • val (diagram δ D) ∧
        SkeinModule.mk o K A X = δ ^ c • val (diagram δ D ≫
          tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ k)) ℓ.asHom) (𝟙 (TLCat.of δ m))) := by
  have hp := hps.isLineFibred
  obtain ⟨f, y, hf, hf', hy, hy', hfy, hrange⟩ := h.exists_middle_chart (η := 1 / 16) (by norm_num)
  obtain ⟨ℓ, hℓ⟩ := exists_isLoopElement A hp hy' hy (o := o) (δ := δ) (K := K)
  have hyN : ∀ j, |y j| < 3 / 4 := fun j => (hy j).trans (by norm_num)
  let ctx : TemperleyLieb δ n →ₗ[K] TemperleyLieb δ (k + n + m) :=
    (tensorHomBilin (δ := δ)).flip (𝟙 (TLCat.of δ m)) ∘ₗ tensorHomBilin (𝟙 (TLCat.of δ k))
  have hctx : ∀ z : TLCat.of δ n ⟶ TLCat.of δ n,
      ctx z = tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ k)) z) (𝟙 (TLCat.of δ m)) := fun z => by
    simp only [ctx, LinearMap.comp_apply, LinearMap.flip_apply, tensorHom_eq]
  -- the window of the bunch above a realisation
  have key : ∀ D, ∃ (W₂ : FibreWindow I o p) (C₂ : Set (TangentBundle J M))
      (W' : FibreWindow I o p) (C' : Set (TangentBundle J M)) (c : ℕ)
      (val' : TemperleyLieb δ n →ₗ[K] SkeinModule o K A),
      IsSubWindow W W₂ (Prod.map id upperLevel) ∧ IsSubWindow W₂ W' (Prod.map f id) ∧
      IsFlatRow W' C' y ∧
      (∀ L S, IsFlatOver W' L S → outsideBox W' L = C' → IsFlatOver W₂ L
        (rowLines x \ Prod.map f id '' square ∪ Prod.map f id '' (S ∩ square))) ∧
      (∀ L', Realises W' C' y (PlanarMatching.id n) 0 L' → Realises W C x D c L') ∧
      IsRowValue W' C' y val' ∧
      ∀ z : TLCat.of δ n ⟶ TLCat.of δ n, val' z = δ ^ c • val (diagram δ D ≫
        tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ k)) z) (𝟙 (TLCat.of δ m))) := fun D => by
    obtain ⟨W₁, C₁, L₀, -, hrow₁, -, -, H⟩ := h.exists_stack_halves hp
    obtain ⟨c, L, hL⟩ := hrow₁.exists_realises hp D
    obtain ⟨W₂, C₂, hW₂, hrow₂, -, H₂⟩ := H D c L hL
    obtain ⟨val₂, hval₂⟩ := hrow₂.exists_isRowValue (A := A) hE hps hδA hδ
    have e₂ : val₂ = δ ^ c • val ∘ₗ Linear.leftComp K _ (diagram δ D) :=
      (basis δ _ _).ext fun G => by
        obtain ⟨c₂, L₂, hr₂⟩ := hrow₂.exists_realises hp G
        have h1 := (hval₂ G c₂ L₂ hr₂).symm.trans (hval _ _ L₂ (H₂ G c₂ L₂ hr₂))
        rw [basis_apply]
        refine smul_right_injective _ (pow_ne_zero c₂ hδ) ?_
        show δ ^ c₂ • val₂ (diagram δ G) = δ ^ c₂ • δ ^ c • val (diagram δ D ≫ diagram δ G)
        rw [h1, diagram_comp, map_smul, smul_smul, smul_smul]
        congr 1
        ring
    obtain ⟨W', C', hrow', hW', hglue, hbeside⟩ := hrow₂.exists_beside hp hf hf'
      (fun j => (hy j).trans (by norm_num)) hy' hfy hrange
    obtain ⟨val', hval'⟩ := hrow'.exists_isRowValue (A := A) hE hps hδA hδ
    have e' : val' = val₂ ∘ₗ ctx :=
      (basis δ n n).ext fun G => by
        obtain ⟨c', L', hr'⟩ := hrow'.exists_realises hp G
        have h1 := (hval' G c' L' hr').symm.trans (hval₂ _ c' L' (hbeside G c' L' hr'))
        rw [basis_apply]
        refine smul_right_injective _ (pow_ne_zero c' hδ) (h1.trans ?_)
        rw [LinearMap.comp_apply, hctx, ← diagram_id, ← diagram_id, tensorHom_eq, tensorHom_eq,
          tensorHomBilin_diagram, tensorHomBilin_diagram]
    refine ⟨W₂, C₂, W', C', c, val', hW₂, hW', hrow', hglue, fun L' hL' => ?_, hval', fun z => ?_⟩
    · have h1 := hbeside _ _ _ hL'
      rw [PlanarMatching.tensor_id, PlanarMatching.tensor_id] at h1
      have := H₂ _ _ _ h1
      rwa [PlanarMatching.comp_id, PlanarMatching.loopCount_id_right, add_zero, add_zero] at this
    · rw [e', e₂, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, hctx]
      rfl
  refine ⟨f, ℓ, hf, hf', fun j => ⟨y j, _root_.abs_lt.1 (hyN j), hfy j⟩, hrange, hℓ.1,
    fun c P hP G e D => ?_, fun D => ?_⟩
  · obtain ⟨-, -, W', C', c', val', -, -, hrow', -, -, hval', he⟩ := key D
    have h1 := hrow'.val_comp_clasp_comp_loop hE hps hδA hδ hP hy hval' hℓ G e
    rw [he, he, smul_comm] at h1
    exact smul_right_injective _ (pow_ne_zero c' hδ) h1
  obtain ⟨W₂, C₂, W', C', c, val', hW₂, hW', hrow', hglue, hreal, hval', he⟩ := key D
  -- the straight link of the smaller window realises the matching
  obtain ⟨L', -, hflat', hout'⟩ := hrow'.exists_isFlatOver hp
  have hLbox : HoldsInBox W'.space C' (planarLift (rowLines y)) L' := hout' ▸ hflat'.holdsInBox
  have hline : IsFlatOver W₂ L' (rowLines x) := by
    have h1 := hglue L' _ hflat' hout'
    rwa [show rowLines x \ Prod.map f id '' square ∪
        Prod.map f id '' (rowLines y ∩ square) = rowLines x by
      ext z
      constructor
      · rintro (hz | ⟨v, ⟨⟨j, hj⟩, -⟩, rfl⟩)
        · exact hz.1
        · exact ⟨_, (congrArg f hj).trans (hfy j)⟩
      · rintro ⟨i, hi⟩
        by_cases hz : z ∈ Prod.map f id '' square
        · obtain ⟨v, hv, rfl⟩ := hz
          refine .inr ⟨v, ⟨?_, hv⟩, rfl⟩
          induction i using Fin.addCases with
          | left i =>
            induction i using Fin.addCases with
            | left i => exact absurd hi ((hrange v.1).2.1 i).ne'
            | right i =>
              exact ⟨i, (strictMono_of_deriv_pos hf').injective (hi.trans (hfy i).symm)⟩
          | right i => exact absurd hi ((hrange v.1).2.2 i).ne
        · exact .inl ⟨⟨i, hi⟩, hz⟩] at h1
  have hLid : Realises W' C' y (PlanarMatching.id n) 0 L' := by
    refine ⟨_, isPlanarTangle_segments hy'.injective (by norm_num : (-1 : ℝ) < 1), fun z hz => ?_,
      hLbox.congr ?_⟩
    · obtain ⟨-, i, hi⟩ := mem_segments.1 hz
      exact hi ▸ hrow'.abs_lt i
    · exact inBox_planarLift_congr fun z _ hz =>
        ⟨fun hm => mem_segments.2 ⟨abs_le.1 hz.le, hm⟩, fun hm => (mem_segments.1 hm).2⟩
  have hLD : Realises W C x D c L' := hreal L' hLid
  obtain ⟨X, Xr, hX, hXr, heq⟩ := hLbox.exists_loops A W'.isPositiveEmbedding hyN (T := {0})
    (by simp) (o := o) (R := K)
  refine ⟨W', c, L', X, ?_, hLD, ?_, fun S hS z hz hz' => ?_, hval _ _ _ hLD, ?_⟩
  · have := hW₂.trans hW'
    rwa [show Prod.map id upperLevel ∘ Prod.map f id = Prod.map f upperLevel from rfl] at this
  · rw [hX.2, hLbox.2, Finset.set_biUnion_singleton, inBox_union, image_union,
      show inBox (axisMeridian 0) = axisMeridian 0 from sep_eq_self_iff_mem_true.2 (by
        rintro _ ⟨t, rfl⟩; exact graphPt_polarPt_mem (by norm_num) t), union_assoc]
  · -- the straight link is seen in the upper half
    have hpre : (z.1, Real.log z.2 + 1) ∈ Prod.map id upperLevel ⁻¹' S := by
      show (z.1, Real.exp (Real.log z.2 + 1 - 1)) ∈ S
      rwa [add_sub_cancel_right, Real.exp_log hz']
    rw [(hS.sub hW₂).unique hline] at hpre
    exact ⟨_, hpre.choose_spec⟩
  · exact heq.trans ((hℓ.2 W' C' hrow' val' hval' Xr hXr).trans (he ℓ.asHom))

end Canon.Skein.BoxAlgebra
