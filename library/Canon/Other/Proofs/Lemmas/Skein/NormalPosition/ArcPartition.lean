import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CrossingWord
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FaceArcs

/-!
# The pieces of an arc of a normal diagram

An arc of a normal diagram meets the edges at finitely many times; between two successive ones it
follows one of the arcs in a face, and at each of them it passes to the other side of the edge.
So it runs through the faces side by side, turning at corners where the colouring is positive.

## Main results

* `Canon.IdealTriangulation.IsNormalWithColour.exists_arcPartition`: the successive face arcs.
* `Canon.IdealTriangulation.IsNormalWithColour.exists_crossesAlong`: the path through the faces.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein

variable {S : MarkedSurface}

/-- The shadow of an arc of a tangle on the surface. -/
def Skein.Tangle.arcShadow (α : Tangle S.punctured) (i : Fin α.numArcs) (t : ℝ) : S.carrier :=
  ((α.arc i t).proj.1 : S.carrier)

/-- The shadow of an arc is continuous. -/
lemma Skein.Tangle.continuousOn_arcShadow (α : Tangle S.punctured) (i : Fin α.numArcs) :
    ContinuousOn (α.arcShadow i) (Icc 0 1) :=
  (continuous_subtype_val.comp continuous_fst).comp_continuousOn
    (α.contMDiffOn_arcCurve i).continuousOn

/-- The shadow of an arc lies in the shadow of the tangle. -/
lemma Skein.Tangle.arcShadow_mem (α : Tangle S.punctured) (i : Fin α.numArcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : α.arcShadow i t ∈ α.surfaceShadow :=
  ⟨_, ⟨α.arc i t, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩), rfl⟩, rfl⟩

/-- A face arc approaches the side of one of its ends in the sector along it. -/
lemma IsFaceArc.eventually_mem_sector {u : ℝ → EuclideanPlane} (hu : IsFaceArc u) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {k : Fin 3} (hk : u s ∈ stdTriangleSide k) :
    ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1] s, u x ∈ stdTriangleSector k := by
  have hcoord : stdTriangleCoord (k + 2) (u s) < stdTriangleCoord k (u s) ∧
      stdTriangleCoord (k + 2) (u s) < stdTriangleCoord (k + 1) (u s) := by
    rw [← sidePath_image] at hk
    obtain ⟨r, ⟨hr₀, hr₁⟩, hr⟩ := hk
    have e : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by decide
    rw [← hr, stdTriangleCoord_sidePath, stdTriangleCoord_sidePath, stdTriangleCoord_sidePath,
      if_neg (e k).2.1, if_neg (e k).2.2, if_pos rfl, if_neg (e k).1, if_pos rfl]
    exact ⟨by linarith, hr₀⟩
  have hc : ∀ j, Tendsto (fun x => stdTriangleCoord j (u x)) (𝓝[Ioo (0 : ℝ) 1] s)
      (𝓝 (stdTriangleCoord j (u s))) := fun j =>
    ((continuous_stdTriangleCoord j).tendsto _).comp
      ((hu.continuousOn s hs).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
  filter_upwards [(hc _).eventually_lt (hc _) hcoord.1, (hc _).eventually_lt (hc _) hcoord.2,
    eventually_mem_nhdsWithin] with x h₁ h₂ hx
  exact ⟨hu.mapsTo hx, h₁, h₂⟩

namespace IdealTriangulation.IsNormalWithColour

variable {T : IdealTriangulation S} {α : Tangle S.punctured} {c : Fin T.numFaces × Fin 3 → ℕ}
  {N : Fin T.numFaces → ℕ} {u : ∀ f, Fin (N f) → ℝ → EuclideanPlane}

/-- **The successive face arcs of an arc of a normal diagram.** -/
theorem exists_arcPartition (hn : T.IsNormalWithColour α c)
    (hu : ∀ f k, IsFaceArc (u f k))
    (hd : ∀ f, Pairwise (Disjoint on fun k => u f k '' Icc 0 1))
    (hcov : ∀ f, stdTriangle ∩ T.face f ⁻¹' α.surfaceShadow = ⋃ k, u f k '' Icc 0 1)
    (i : Fin α.numArcs) :
    ∃ (m : ℕ) (t : ℕ → ℝ) (f : ℕ → Fin T.numFaces) (w : ℕ → ℝ → EuclideanPlane),
      0 < m ∧ t 0 = 0 ∧ t m = 1 ∧ (∀ j < m, t j < t (j + 1)) ∧
      (∀ j ≤ m, t j ∈ Icc (0 : ℝ) 1) ∧
      ∀ j < m, IsFaceArc (w j) ∧ (∃ k, w j '' Icc 0 1 = u (f j) k '' Icc 0 1) ∧
        ∀ x ∈ Icc (0 : ℝ) 1,
          T.face (f j) (w j x) = α.arcShadow i (t j + x * (t (j + 1) - t j)) := by
  classical
  set γ := α.arcShadow i
  have hγ : ContinuousOn γ (Icc 0 1) := α.continuousOn_arcShadow i
  have hinj : InjOn γ (Icc 0 1) := fun s hs t ht e =>
    (hn.isEmbeddedDiagram.2.2.2.2 i i s hs t ht (Subtype.ext e)).2
  have hnm : ∀ t, γ t ∉ S.marked := fun t => (α.arc i t).proj.1.2
  set P := {t ∈ Icc (0 : ℝ) 1 | ∃ e, γ t ∈ (T.edge e).inner}
  -- the ends of the face arcs are all the crossings
  have hPfin : P.Finite := by
    refine Set.Finite.of_finite_image (f := γ) ?_ (hinj.mono fun t ht => ht.1)
    refine (finite_range fun p : (Σ f, Fin (N f)) × Bool =>
      T.face p.1.1 (u p.1.1 p.1.2 (endTime p.2))).subset ?_
    rintro _ ⟨t, ⟨ht, e, he⟩, rfl⟩
    obtain ⟨⟨f, k⟩, hk⟩ := T.exists_side_eq e
    subst hk
    obtain ⟨z, hz, hzt⟩ := (T.face_side f k).surjOn he
    obtain ⟨l, s, hs, rfl⟩ := mem_iUnion.1 ((hcov f).subset
      ⟨stdTriangleSide_subset k hz, show T.face f z ∈ α.surfaceShadow by
        rw [hzt]; exact α.arcShadow_mem i ht⟩)
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
    · exact ⟨(⟨f, l⟩, false), hzt⟩
    · exact ⟨(⟨f, l⟩, true), hzt⟩
    · exact absurd ((hu f l).mapsTo h) (stdTriangleSide_subset_boundary k hz).2
  have hendP : ∀ b, endTime b ∈ P := fun b => by
    refine ⟨endTime_mem b, ?_⟩
    rcases T.cover (γ (endTime b)) with h | ⟨e, h⟩ | ⟨f, h⟩
    · exact absurd h (hnm _)
    · exact ⟨e, h⟩
    · exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
        (α.isTangleBand.end_boundary i b))
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (T.isInteriorPoint_of_mem_openFace h))
  -- between two successive crossings
  have piece : ∀ a ∈ P, ∀ b ∈ P, a < b → (∀ x ∈ P, x ∉ Ioo a b) →
      ∃ (f : Fin T.numFaces) (w : ℝ → EuclideanPlane), IsFaceArc w ∧
        (∃ k, w '' Icc 0 1 = u f k '' Icc 0 1) ∧
          ∀ x ∈ Icc (0 : ℝ) 1, T.face f (w x) = γ (a + x * (b - a)) := by
    intro a ha b hb hab hfree
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1.1 hb.1.2
    have hsub' : Ioo a b ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self.trans hsub
    have hpre : IsPreconnected (γ '' Ioo a b) := isPreconnected_Ioo.image _ (hγ.mono hsub')
    have hopen : γ '' Ioo a b ⊆ ⋃ f, T.openFace f := by
      rintro _ ⟨x, hx, rfl⟩
      rcases T.cover (γ x) with h | ⟨e, h⟩ | ⟨f, h⟩
      · exact absurd h (hnm x)
      · exact absurd hx (hfree x ⟨hsub' hx, e, h⟩)
      · exact mem_iUnion.2 ⟨f, h⟩
    obtain ⟨x₀, hx₀⟩ := nonempty_Ioo.2 hab
    obtain ⟨f, hf⟩ := mem_iUnion.1 (hopen (mem_image_of_mem γ hx₀))
    have hin : γ '' Ioo a b ⊆ T.openFace f := by
      refine hpre.subset_left_of_subset_union (T.isOpen_openFace f)
        (isOpen_biUnion (s := {g | g ≠ f}) fun g _ => T.isOpen_openFace g) ?_ ?_
        ⟨_, mem_image_of_mem γ hx₀, hf⟩
      · refine disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 hy'
        obtain ⟨z, hz, rfl⟩ := hy
        obtain ⟨z', hz', e⟩ := hyg
        exact hg (T.eq_of_face_eq_interior (stdTriangleInterior_subset hz') hz e).1
      · intro y hy
        obtain ⟨g, hg⟩ := mem_iUnion.1 (hopen hy)
        by_cases h : g = f
        exacts [.inl (h ▸ hg), .inr (mem_iUnion₂.2 ⟨g, h, hg⟩)]
    -- inside the face it follows one arc
    set Q : Fin (N f) → Set S.carrier := fun k => T.face f '' (u f k '' Icc 0 1)
    have hQc : ∀ k, IsClosed (Q k) := fun k =>
      ((isCompact_Icc.image_of_continuousOn (hu f k).continuousOn).image_of_continuousOn
        ((T.face_continuousOn f).mono
          (image_subset_iff.2 fun x hx => (hu f k).mapsTo_stdTriangle hx))).isClosed
    have hQ : ∀ y ∈ γ '' Ioo a b, ∃ k, y ∈ Q k := by
      rintro y hy
      obtain ⟨z, hz, rfl⟩ := hin hy
      obtain ⟨x, hx, e⟩ := hy
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((hcov f).subset ⟨stdTriangleInterior_subset hz,
        show T.face f z ∈ α.surfaceShadow by rw [← e]; exact α.arcShadow_mem i (hsub' hx)⟩)
      exact ⟨k, mem_image_of_mem _ hk⟩
    obtain ⟨k, hk⟩ := hQ _ (mem_image_of_mem γ hx₀)
    have hall : γ '' Ioo a b ⊆ Q k := by
      intro y hy
      by_contra hne
      obtain ⟨k', hk'⟩ := hQ y hy
      obtain ⟨v, hv, hvk, hvo⟩ := isPreconnected_closed_iff.1 hpre (Q k)
        (⋃ l : {l // l ≠ k}, Q l) (hQc k) (isClosed_iUnion_of_finite fun l => hQc l)
        (fun v hv => by
          obtain ⟨l, hl⟩ := hQ v hv
          by_cases h : l = k
          exacts [.inl (h ▸ hl), .inr (mem_iUnion.2 ⟨⟨l, h⟩, hl⟩)])
        ⟨_, mem_image_of_mem γ hx₀, hk⟩
        ⟨y, hy, mem_iUnion.2 ⟨⟨k', fun e => hne (e ▸ hk')⟩, hk'⟩⟩
      obtain ⟨⟨l, hl⟩, hvl⟩ := mem_iUnion.1 hvo
      obtain ⟨z, hz, rfl⟩ := hin hv
      obtain ⟨z₁, hz₁, e₁⟩ := hvk
      obtain ⟨z₂, hz₂, e₂⟩ := hvl
      have hmem : ∀ {k}, ∀ z ∈ u f k '' Icc 0 1, z ∈ stdTriangle := by
        rintro k _ ⟨s, hs, rfl⟩
        exact (hu f k).mapsTo_stdTriangle hs
      obtain ⟨-, rfl⟩ := T.eq_of_face_eq_interior (hmem z₁ hz₁) hz e₁
      obtain ⟨-, rfl⟩ := T.eq_of_face_eq_interior (hmem z₂ hz₂) hz e₂
      exact (hd f hl).notMem_of_mem_left hz₂ hz₁
    set q : ℝ → S.carrier := fun s => T.face f (u f k s)
    have hq : ContinuousOn q (Icc 0 1) :=
      (T.face_continuousOn f).comp (hu f k).continuousOn (hu f k).mapsTo_stdTriangle
    have hQeq : Q k = q '' Icc 0 1 := image_image _ _ _
    have hclos : ∀ x ∈ Icc a b, γ x ∈ q '' Icc 0 1 := by
      intro x hx
      rw [← hQeq]
      exact (hQc k).closure_subset_iff.2 hall
        (((hγ.mono hsub).mono (closure_Ioo hab.ne).subset).image_closure
          ⟨x, (closure_Ioo hab.ne).symm.subset hx, rfl⟩)
    have hedge : ∀ x ∈ P, x ∈ Icc a b → γ x = q 0 ∨ γ x = q 1 := by
      intro x hx hxab
      obtain ⟨-, e, he⟩ := hx
      obtain ⟨s, hs, hs'⟩ := hclos x hxab
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
      · exact .inl hs'.symm
      · exact .inr hs'.symm
      · exact absurd (show q s ∈ T.skeleton from .inr (mem_iUnion.2 ⟨e, hs' ▸ he⟩))
          ((T.disjoint_openFace_skeleton f).notMem_of_mem_left
            (mem_image_of_mem _ ((hu f k).mapsTo h)))
    have hab' : γ a ≠ γ b := fun e =>
      hab.ne (hinj (hsub (left_mem_Icc.2 hab.le)) (hsub (right_mem_Icc.2 hab.le)) e)
    have hqe : q 0 ≠ q 1 := fun e => hab' <| by
      rcases hedge a ha (left_mem_Icc.2 hab.le) with h | h <;>
        rcases hedge b hb (right_mem_Icc.2 hab.le) with h' | h' <;> simp [h, h', e]
    have hqi : InjOn q (Icc 0 1) := by
      intro s hs r hr e
      rcases mem_Icc.1 hs |>.1.eq_or_lt with h | h <;> rcases mem_Icc.1 hr |>.1.eq_or_lt with h' |
          h'
      · exact h.symm.trans h'
      all_goals
        rcases (mem_Icc.1 hs).2.eq_or_lt with g | g <;> rcases (mem_Icc.1 hr).2.eq_or_lt with g' |
            g'
      all_goals first
        | linarith
        | exact g.trans g'.symm
        | (subst h; subst g'; exact absurd e hqe)
        | (subst g; subst h'; exact absurd e.symm hqe)
        | exact (hu f k).injOn hs hr (T.eq_of_face_eq_interior ((hu f k).mapsTo_stdTriangle hs)
            ((hu f k).mapsTo ⟨h', g'⟩) e).2
        | exact ((hu f k).injOn hr hs (T.eq_of_face_eq_interior ((hu f k).mapsTo_stdTriangle hr)
            ((hu f k).mapsTo ⟨h, g⟩) e.symm).2).symm
    set θ : ℝ → ℝ := fun x => invFunOn q (Icc 0 1) (γ (a + x * (b - a)))
    have haff : ∀ x ∈ Icc (0 : ℝ) 1, a + x * (b - a) ∈ Icc a b := fun x hx =>
      ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    have hθm : ∀ x ∈ Icc (0 : ℝ) 1, θ x ∈ Icc (0 : ℝ) 1 := fun x hx =>
      invFunOn_mem (hclos _ (haff x hx))
    have hθe : ∀ x ∈ Icc (0 : ℝ) 1, q (θ x) = γ (a + x * (b - a)) := fun x hx =>
      invFunOn_eq (hclos _ (haff x hx))
    have hinv : ContinuousOn (invFunOn q (Icc 0 1)) (q '' Icc 0 1) := by
      refine continuousOn_iff_isClosed.2 fun C hC => ⟨q '' (Icc 0 1 ∩ C),
        ((isCompact_Icc.inter_right hC).image_of_continuousOn
          (hq.mono inter_subset_left)).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, s, hs, rfl⟩
        rw [mem_preimage, hqi.leftInvOn_invFunOn hs] at hy
        exact ⟨⟨s, ⟨hs, hy⟩, rfl⟩, s, hs, rfl⟩
      · rintro ⟨⟨s, ⟨hs, hC'⟩, rfl⟩, hy⟩
        exact ⟨by rwa [mem_preimage, hqi.leftInvOn_invFunOn hs], hy⟩
    have hθc : ContinuousOn θ (Icc 0 1) := hinv.comp
      (hγ.comp (by fun_prop) fun x hx => hsub (haff x hx)) fun x hx => hclos _ (haff x hx)
    have hθi : InjOn θ (Icc 0 1) := fun x hx y hy e => by
      have := hinj (hsub (haff x hx)) (hsub (haff y hy)) (by rw [← hθe x hx, e, hθe y hy])
      exact mul_right_cancel₀ (sub_ne_zero.2 hab.ne') (add_left_cancel this)
    have h01 : (θ 0 = 0 ∧ θ 1 = 1) ∨ (θ 0 = 1 ∧ θ 1 = 0) := by
      have key : ∀ x ∈ Icc (0 : ℝ) 1, a + x * (b - a) ∈ P → θ x = 0 ∨ θ x = 1 := fun x hx hxP =>
        (hedge _ hxP (haff x hx)).imp
          (fun h => hqi (hθm x hx) (by simp) ((hθe x hx).trans h))
          fun h => hqi (hθm x hx) (by simp) ((hθe x hx).trans h)
      have hne : θ 0 ≠ θ 1 := fun e => zero_ne_one (hθi (by simp) (by simp) e)
      rcases key 0 (by simp) (by simpa using ha) with h | h <;>
        rcases key 1 (by simp) (by simpa using hb) with h' | h'
      exacts [absurd (h.trans h'.symm) hne, .inl ⟨h, h'⟩, .inr ⟨h, h'⟩,
        absurd (h.trans h'.symm) hne]
    have hθs : θ '' Icc 0 1 = Icc 0 1 := by
      refine Subset.antisymm (image_subset_iff.2 hθm) ?_
      rcases h01 with ⟨e, e'⟩ | ⟨e, e'⟩
      · simpa [e, e'] using intermediate_value_Icc zero_le_one hθc
      · simpa [e, e'] using intermediate_value_Icc' zero_le_one hθc
    refine ⟨f, fun x => u f k (θ x), ⟨(hu f k).continuousOn.comp hθc hθm,
      fun x hx y hy e => hθi hx hy ((hu f k).injOn (hθm x hx) (hθm y hy) e), fun x hx => ?_, ?_⟩,
      ⟨k, by rw [show (fun x => u f k (θ x)) '' Icc 0 1 = u f k '' (θ '' Icc 0 1) from
        (image_image _ _ _).symm, hθs]⟩, hθe⟩
    · have hx' := Ioo_subset_Icc_self hx
      refine (hu f k).mapsTo ⟨(hθm x hx').1.lt_of_ne ?_, (hθm x hx').2.lt_of_ne ?_⟩ <;> intro e <;>
        rcases h01 with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
      · exact hx.1.ne' (hθi hx' (by simp) (e.symm.trans e₀.symm))
      · exact hx.2.ne (hθi hx' (by simp) (e.symm.trans e₁.symm))
      · exact hx.2.ne (hθi hx' (by simp) (e.trans e₁.symm))
      · exact hx.1.ne' (hθi hx' (by simp) (e.trans e₀.symm))
    · obtain ⟨l, l', hne, h0, h1⟩ := (hu f k).exists_sides
      rcases h01 with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact ⟨l, l', hne, by simpa [e] using h0, by simpa [e'] using h1⟩
      · exact ⟨l', l, hne.symm, by simpa [e] using h1, by simpa [e'] using h0⟩
  -- the crossings in order
  set F := hPfin.toFinset with hFdef
  have h0F : (0 : ℝ) ∈ F := hPfin.mem_toFinset.2 (hendP false)
  have h1F : (1 : ℝ) ∈ F := hPfin.mem_toFinset.2 (hendP true)
  have hcard : 1 < F.card := Finset.one_lt_card.2 ⟨0, h0F, 1, h1F, zero_ne_one⟩
  set e := F.orderIsoOfFin rfl
  set t : ℕ → ℝ := fun j => if h : j < F.card then (e ⟨j, h⟩ : ℝ) else 1
  have htP : ∀ j ≤ F.card - 1, t j ∈ P := fun j hj => by
    simp only [t, dif_pos (show j < F.card by omega)]
    exact hPfin.mem_toFinset.1 (e ⟨j, _⟩).2
  have hts : ∀ j < F.card - 1, t j < t (j + 1) := fun j hj => by
    simp only [t, dif_pos (show j < F.card by omega), dif_pos (show j + 1 < F.card by omega)]
    exact e.strictMono (show (⟨j, _⟩ : Fin F.card) < ⟨j + 1, _⟩ from j.lt_succ_self)
  have hfree : ∀ j < F.card - 1, ∀ x ∈ P, x ∉ Ioo (t j) (t (j + 1)) := by
    intro j hj x hx hxI
    obtain ⟨l, hl⟩ := e.surjective ⟨x, hPfin.mem_toFinset.2 hx⟩
    simp only [t, dif_pos (show j < F.card by omega), dif_pos (show j + 1 < F.card by omega)] at hxI
    rw [show x = (e l : ℝ) by rw [hl]] at hxI
    have h1 : (⟨j, by omega⟩ : Fin F.card) < l := e.lt_iff_lt.1 hxI.1
    have h2 : l < (⟨j + 1, by omega⟩ : Fin F.card) := e.lt_iff_lt.1 hxI.2
    simp only [Fin.lt_def] at h1 h2
    omega
  have ht0 : t 0 = 0 := by
    obtain ⟨l, hl⟩ := e.surjective ⟨0, h0F⟩
    refine le_antisymm ?_ (htP 0 (Nat.zero_le _)).1.1
    simp only [t, dif_pos (show 0 < F.card by omega)]
    have h : e ⟨0, by omega⟩ ≤ e l := e.monotone (Nat.zero_le _)
    exact (Subtype.coe_le_coe.2 h).trans_eq (congrArg Subtype.val hl)
  have ht1 : t (F.card - 1) = 1 := by
    obtain ⟨l, hl⟩ := e.surjective ⟨1, h1F⟩
    refine le_antisymm (htP _ le_rfl).1.2 ?_
    simp only [t, dif_pos (show F.card - 1 < F.card by omega)]
    have h : e l ≤ e ⟨F.card - 1, by omega⟩ := e.monotone (Nat.le_sub_one_of_lt l.2)
    exact (congrArg Subtype.val hl).symm.trans_le (Subtype.coe_le_coe.2 h)
  choose g w hw using fun j (hj : j < F.card - 1) =>
    piece _ (htP j hj.le) _ (htP (j + 1) hj) (hts j hj) (hfree j hj)
  refine ⟨F.card - 1, t, fun j => if h : j < F.card - 1 then g j h else g 0 (by omega),
    fun j => if h : j < F.card - 1 then w j h else fun _ => 0, by omega, ht0, ht1, hts,
    fun j hj => (htP j hj).1, fun j hj => ?_⟩
  beta_reduce
  rw [dif_pos hj, dif_pos hj]
  exact hw j hj

/-- **An arc of a normal diagram runs through the faces side by side**, turning at corners where
the colouring is positive, from a boundary edge to a boundary edge. -/
theorem exists_crossesAlong (hn : T.IsNormalWithColour α c) (i : Fin α.numArcs) :
    ∃ s H t, T.CrossesAlong (α.arcShadow i) c 0 s H 1 t := by
  choose N u hu hd hcov hcount using hn.exists_faceArcs
  obtain ⟨m, t, f, w, hm, ht0, htm, hts, htI, hw⟩ := hn.exists_arcPartition hu hd hcov i
  set γ := α.arcShadow i with hγdef
  have hinj : InjOn γ (Icc 0 1) := fun s hs t ht e =>
    (hn.isEmbeddedDiagram.2.2.2.2 i i s hs t ht (Subtype.ext e)).2
  choose k k' hk using fun j (hj : j < m) => (hw j hj).1.exists_sides
  have hw0 : ∀ j hj, T.face (f j) (w j 0) = γ (t j) ∧ T.face (f j) (w j 1) = γ (t (j + 1)) :=
    fun j hj => ⟨by simpa using (hw j hj).2.2 0 (by simp), by simpa using (hw j hj).2.2 1 (by simp)⟩
  -- one piece
  have hrun : ∀ j hj, T.TurnsAcross γ (t j) (t (j + 1)) (f j, k j hj) (f j, k' j hj) ∧
      0 < c (T.turnCorner (f j, k j hj) (f j, k' j hj)) := by
    intro j hj
    obtain ⟨hne, h0, h1⟩ := hk j hj
    obtain ⟨hwj, ⟨l, hl⟩, hwe⟩ := hw j hj
    have hlt := hts j hj
    have hd' : 0 < t (j + 1) - t j := sub_pos.2 hlt
    set p : ℝ → ℝ := fun x => (x - t j) / (t (j + 1) - t j)
    have hp : ∀ x ∈ Ioo (t j) (t (j + 1)), p x ∈ Ioo (0 : ℝ) 1 ∧ γ x = T.face (f j) (w j (p x)) :=
      fun x hx => by
        have hx' : p x ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.2 hx.1) hd',
          (div_lt_one hd').2 (by linarith [hx.2])⟩
        refine ⟨hx', ?_⟩
        rw [hwe _ (Ioo_subset_Icc_self hx'), div_mul_cancel₀ _ hd'.ne', add_sub_cancel]
    have hsec : ∀ x₀ q, p x₀ ∈ Icc (0 : ℝ) 1 → w j (p x₀) ∈ stdTriangleSide q →
        ∀ᶠ x in 𝓝[Ioo (t j) (t (j + 1))] x₀, γ x ∈ T.face (f j) '' stdTriangleSector q := by
      intro x₀ q hx₀ hq
      have htend : Tendsto p (𝓝[Ioo (t j) (t (j + 1))] x₀) (𝓝[Ioo (0 : ℝ) 1] p x₀) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).div_const _).tendsto x₀
          |>.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x hx => (hp x hx).1⟩
      filter_upwards [htend.eventually (hwj.eventually_mem_sector hx₀ hq),
        eventually_mem_nhdsWithin] with x hx hxI
      rw [(hp x hxI).2]
      exact mem_image_of_mem _ hx
    refine ⟨⟨hlt, rfl, fun e => hne (congrArg Prod.snd e), ?_, ?_, fun x hx => ?_, ?_, ?_⟩, ?_⟩
    · exact (hw0 j hj).1 ▸ (T.face_side _ _).mapsTo h0
    · exact (hw0 j hj).2 ▸ (T.face_side _ _).mapsTo h1
    · exact ⟨_, hwj.mapsTo (hp x hx).1, (hp x hx).2.symm⟩
    · rw [← nhdsWithin_Ioo_eq_nhdsGT hlt]
      exact hsec _ _ (by simp [p]) (by simpa [p] using h0)
    · rw [← nhdsWithin_Ioo_eq_nhdsLT hlt]
      exact hsec _ _ (by simp [p, div_self hd'.ne']) (by simpa [p, div_self hd'.ne'] using h1)
    · -- the corner between the two sides has this arc
      have hends : u (f j) l 0 ∈ w j '' ({0, 1} : Set ℝ) ∧ u (f j) l 1 ∈ w j '' ({0, 1} : Set ℝ) :=
        by
        have key : ∀ s : ℝ, (s = 0 ∨ s = 1) → u (f j) l s ∈ w j '' ({0, 1} : Set ℝ) := by
          intro s hs
          obtain ⟨x, hx, hxs⟩ := hl.superset (mem_image_of_mem _ (show s ∈ Icc (0 : ℝ) 1 by
            rcases hs with rfl | rfl <;> simp))
          refine ⟨x, ?_, hxs⟩
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | h
          · exact .inl rfl
          · exact .inr rfl
          · obtain ⟨q, q', -, g0, g1⟩ := (hu (f j) l).exists_sides
            rcases hs with rfl | rfl
            · exact absurd (hxs ▸ hwj.mapsTo h) (stdTriangleSide_subset_boundary q g0).2
            · exact absurd (hxs ▸ hwj.mapsTo h) (stdTriangleSide_subset_boundary q' g1).2
        exact ⟨key 0 (.inl rfl), key 1 (.inr rfl)⟩
      rw [image_pair] at hends
      have hne' : u (f j) l 0 ≠ u (f j) l 1 := fun e =>
        zero_ne_one ((hu (f j) l).injOn (by simp) (by simp) e)
      have hsides : (u (f j) l 0 ∈ stdTriangleSide (k j hj) ∧
            u (f j) l 1 ∈ stdTriangleSide (k' j hj)) ∨
          (u (f j) l 0 ∈ stdTriangleSide (k' j hj) ∧ u (f j) l 1 ∈ stdTriangleSide (k j hj)) := by
        rcases hends.1 with e | e <;> rcases hends.2 with e' | e' <;>
          rw [show _ = _ from e, show _ = _ from e']
        exacts [absurd (e.trans e'.symm) hne', .inl ⟨h0, h1⟩, .inr ⟨h1, h0⟩,
          absurd (e.trans e'.symm) hne']
      have key : ∀ a b : Fin 3, a ≠ b →
          b + 1 = a ∨ (b + 1 ≠ a ∧ a + 1 = b) := by decide
      rw [IdealTriangulation.turnCorner]
      rcases key _ _ hne with e | ⟨e, e'⟩
      · rw [if_pos e, hcount, cornerArcCount]
        refine (ncard_pos).2 ⟨l, ?_⟩
        show _ ∨ _
        simp only [e]
        exact hsides.symm
      · rw [if_neg e, hcount, cornerArcCount]
        refine (ncard_pos).2 ⟨l, ?_⟩
        show _ ∨ _
        simp only [e']
        exact hsides
  -- from the last piece backwards
  suffices ∀ n j (hj : j < m), j + n + 1 = m →
      ∃ H t', T.CrossesAlong γ c (t j) (f j, k j hj) H 1 t' by
    obtain ⟨H, t', h⟩ := this (m - 1) 0 hm (by omega)
    rw [ht0] at h
    exact ⟨_, H, t', h⟩
  intro n
  induction n with
  | zero =>
    intro j hj e
    refine ⟨[], (f j, k' j hj), ?_⟩
    rw [show (1 : ℝ) = t (j + 1) by rw [← htm, show j + 1 = m by omega]]
    exact .last (hrun j hj).1 (hrun j hj).2
  | succ n ih =>
    intro j hj e
    obtain ⟨H, t', h⟩ := ih (j + 1) (by omega) (by omega)
    have hj' : j + 1 < m := by omega
    refine ⟨_, t', .cross (hrun j hj).1 (hrun j hj).2 ?_ ?_ h⟩
    · by_contra he
      exact disjoint_left.1 (T.edge_disjoint he)
        ((hw0 (j + 1) hj').1 ▸ (T.face_side _ _).mapsTo (hk (j + 1) hj').2.1)
        ((hw0 j hj).2 ▸ (T.face_side _ _).mapsTo (hk j hj).2.2)
    · intro he
      obtain ⟨hff, hkk⟩ := Prod.mk.inj he
      -- the same side twice: the two pieces would cover the same points
      obtain ⟨-, ⟨l, hl⟩, hwe⟩ := hw j hj
      obtain ⟨-, ⟨l', hl'⟩, hwe'⟩ := hw (j + 1) hj'
      have hz : w (j + 1) 0 = w j 1 := by
        refine (T.face_side (f j) (k' j hj)).injOn ?_ (hk j hj).2.2 ?_
        · exact hkk ▸ (hk (j + 1) hj').2.1
        · rw [(hw0 j hj).2, ← hff, (hw0 (j + 1) hj').1]
      have key : ∀ g (l : Fin (N g)) (l' : Fin (N (f j))), g = f j →
          w (j + 1) '' Icc 0 1 = u g l '' Icc 0 1 → w j '' Icc 0 1 = u (f j) l' '' Icc 0 1 →
          w (j + 1) '' Icc 0 1 = w j '' Icc 0 1 := by
        rintro g l l' rfl hg hl'
        obtain rfl : l = l' := by
          by_contra hne
          exact (hd (f j) hne).notMem_of_mem_left (hg.subset (mem_image_of_mem _ (by simp)))
            (hz ▸ hl'.subset (mem_image_of_mem _ (by simp)))
        rw [hg, hl']
      obtain ⟨x, hx, hxe⟩ := (key _ l' l hff hl' hl).subset
        (mem_image_of_mem (w (j + 1)) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp))
      have h1 := congrArg (T.face (f j)) hxe
      rw [hwe x hx, ← hff, (hw0 (j + 1) hj').2] at h1
      have hsub : t j + x * (t (j + 1) - t j) ∈ Icc (t j) (t (j + 1)) :=
        ⟨by nlinarith [hx.1, hts j hj], by nlinarith [hx.2, hts j hj]⟩
      have := hinj (Icc_subset_Icc (htI j hj.le).1 (htI (j + 1) hj).2 hsub)
        (htI (j + 2) (by omega)) h1
      linarith [hsub.2, hts (j + 1) hj']

end IdealTriangulation.IsNormalWithColour

end Canon

end
