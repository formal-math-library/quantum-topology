import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.BoundaryMatch
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Sheeted.Basic

/-!
# Rigidity of polygon surfaces rel free rim

Let the free sides of two polygons be matched, with lifts to the covering with free shifts. An
equivariant homeomorphism of the coverings that carries every free side of the first onto its
match descends to a homeomorphism of the polygon surfaces that extends the one of the free rims
and induces the given correspondence of path classes, the covering of the second being simply
connected.

## Main results

* `Canon.PolygonScheme.IsSeparated.exists_side_of_mem_freeRim`: free rim points lie on free sides;
* `Canon.PolygonScheme.SideMatch.SheetLift.exists_homeomorph`: descent.
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic (Quotient)

namespace Canon.PolygonScheme

variable {α β B : Type} {G : Type*} [Group G]

theorem smul_sidePt (P : PolygonScheme Unit α G) (g h : G) (a : α × Bool) (s : ℝ) :
    g • P.sidePt h a s = P.sidePt (g * h) a s :=
  rfl

/-- A point at a side is the point of the disc at the place of the side. -/
theorem IsSeparated.sidePt_eq {P : PolygonScheme Unit α G} (hP : P.IsSeparated) {k : ℕ}
    {a : α × Bool} (hk : P.IsSide () k a) (g : G) (s : ℝ) :
    P.sidePt g a s = P.pt g () (polygonPoint (P.word ()).length (k + s)) := by
  classical
  have hl := List.idxOf_lt_length_iff.2 hk.mem
  have : (P.word ()).idxOf a = k := hP.eq_of_isSide
    (show P.IsSide () _ a by rw [IsSide, List.getElem?_eq_getElem hl, List.getElem_idxOf]) hk
  subst this
  rw [sidePt]

/-- A point of the free rim lies on a free side. -/
theorem IsSeparated.exists_side_of_mem_freeRim {P : PolygonScheme Unit α PUnit} (hP : P.IsSeparated)
    (u : P.freeRim) : ∃ a, a ∈ P.word () ∧ flipSide a ∉ P.word () ∧
      ∃ s ∈ Icc (0 : ℝ) 1, P.rimIncl u = P.unshift.sidePt 1 a s := by
  obtain ⟨_, k, hk, t, ht, rfl⟩ := u
  have hlt : k % (P.word ()).length < (P.word ()).length := Nat.mod_lt _ hP.length_pos
  have hside : P.IsSide () (k % (P.word ()).length) (P.word ())[k % (P.word ()).length] :=
    List.getElem?_eq_getElem hlt
  refine ⟨_, hside.mem, fun h => hk ⟨_, hside, h⟩, t - k,
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  refine Eq.trans ?_ (IsSeparated.sidePt_eq ?_ (k := k % (P.word ()).length) ?_ 1 _).symm
  rotate_left
  · exact ⟨hP.nodup, hP.two_le, hP.separated⟩
  · exact hside
  refine congrArg (fun z => P.unshift.pt 1 () z) ((polygonPoint_eq_polygonPoint_iff
    hP.length_pos.ne').2 ⟨(k / (P.word ()).length : ℕ), ?_⟩)
  have h : (k : ℝ) = ((k % (P.word ()).length : ℕ) : ℝ) +
      ((k / (P.word ()).length : ℕ) : ℝ) * (P.word ()).length := by
    exact_mod_cast (Nat.mod_add_div' k _).symm
  rw [Int.cast_natCast]
  linarith

namespace SideMatch.SheetLift

variable {P : PolygonScheme Unit α PUnit} {T : PolygonScheme Unit β PUnit}
  {b : P.freeRim ≃ₜ T.freeRim} {M : SideMatch P T b B}
  {Θ : BoundaryPathIso P.rimIncl T.rimIncl (b : C(P.freeRim, T.freeRim))}

/-- An equivariant homeomorphism of the coverings that carries the free sides onto their matches
descends to one of the surfaces that induces the correspondence of path classes. -/
theorem exists_homeomorph (S : M.SheetLift Θ) (hP : P.IsSeparated) (hT : T.IsSeparated)
    (E : Iso (P.withShift S.shift) T.freeShift)
    (hE : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1,
      E.toHomeomorph ((P.withShift S.shift).sidePt 1 (M.fstSide x) s) =
        M.target S.sheet 1 x s) :
    ∃ (g : P.unshift.Realisation ≃ₜ T.unshift.Realisation)
      (hg : ∀ u, g (P.rimIncl u) = T.rimIncl (b u)),
      ∀ u v γ, Θ.toEquiv u v γ = quotientHomeomorphEquiv g (hg u) (hg v) γ := by
  have hW : (P.withShift S.shift).IsSeparated := ⟨hP.nodup, hP.two_le, hP.separated⟩
  have := hT.simplyConnectedSpace_freeShift
  let g : P.unshift.Realisation ≃ₜ T.unshift.Realisation := E.base
  have hgproj : ∀ z, g ((P.withShift S.shift).proj z) = T.freeShift.proj (E.toHomeomorph z) :=
    E.base_proj
  -- the homeomorphism of the coverings carries the free sides of all sheets
  have hE' : ∀ h x, ∀ s ∈ Icc (0 : ℝ) 1,
      E.toHomeomorph ((P.withShift S.shift).sidePt h (M.fstSide x) s) =
        M.target S.sheet h x s := fun h x s hs => by
    calc E.toHomeomorph ((P.withShift S.shift).sidePt h (M.fstSide x) s)
        = E.toHomeomorph (h • (P.withShift S.shift).sidePt 1 (M.fstSide x) s) := by
          rw [smul_sidePt, mul_one]
      _ = h • E.toHomeomorph ((P.withShift S.shift).sidePt 1 (M.fstSide x) s) := E.map_smul h _
      _ = M.target S.sheet h x s := by
        rw [hE x s hs, target, target, smul_sidePt, one_mul]
  have hside : ∀ u, ∃ x, ∃ s ∈ Icc (0 : ℝ) 1, P.rimIncl u =
      (P.withShift S.shift).proj ((P.withShift S.shift).sidePt 1 (M.fstSide x) s) := fun u => by
    obtain ⟨a, ha, ha', s, hs, hu⟩ := hP.exists_side_of_mem_freeRim u
    obtain ⟨x, rfl⟩ : a ∈ range M.fstSide := M.range_fst.ge ⟨ha, ha'⟩
    exact ⟨x, s, hs, hu⟩
  have hg : ∀ u, g (P.rimIncl u) = T.rimIncl (b u) := fun u => by
    obtain ⟨x, s, hs, hu⟩ := hside u
    rw [M.apply_side x s hs u hu]
    refine (congrArg g hu).trans ((hgproj _).trans ?_)
    rw [hE' 1 x s hs, target, one_mul]
    rfl
  refine ⟨g, hg, fun u v γ => ?_⟩
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  obtain ⟨x, s, hs, hu⟩ := hside u
  obtain ⟨x', s', hs', hv⟩ := hside v
  have hp : p.toContinuousMap 0 = (P.withShift S.shift).proj
      ((P.withShift S.shift).sidePt 1 (M.fstSide x) s) := p.source.trans hu
  obtain ⟨L, hL, hL0⟩ := hW.isCoveringMap_proj.exists_path_lifts p.toContinuousMap _ hp
  obtain ⟨g', hg'⟩ := hW.proj_eq_proj_iff.1 (((congrFun hL 1).trans p.target).trans hv)
  rw [smul_sidePt, mul_one] at hg'
  let Γ : Path ((P.withShift S.shift).sidePt 1 (M.fstSide x) s)
      ((P.withShift S.shift).sidePt g' (M.fstSide x') s') := ⟨L, hL0, hg'.symm⟩
  have hv₂ : P.rimIncl v =
      (P.withShift S.shift).proj ((P.withShift S.shift).sidePt g' (M.fstSide x') s') :=
    p.target.symm.trans ((congrFun hL 1).symm.trans
      (congrArg (P.withShift S.shift).proj hg'.symm))
  obtain ⟨Δ, hu', hv', hΘ⟩ := S.induces 1 g' x x' s hs s' hs' Γ u v hu hv₂
  have hpΓ : Path.Homotopic.Quotient.mk p = ((Path.Homotopic.Quotient.mk Γ).map
      (⟨_, (P.withShift S.shift).continuous_proj⟩ : C(_, _))).cast hu hv₂ :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (congrFun hL t).symm))
  refine (congrArg (Θ.toEquiv u v) hpΓ).trans (hΘ.trans ?_)
  let EΓ : Path (M.target S.sheet 1 x s) (M.target S.sheet g' x' s') :=
    (Γ.map E.toHomeomorph.continuous).cast (hE' 1 x s hs).symm (hE' g' x' s' hs').symm
  rw [Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic Δ EΓ)]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
    (hgproj (L t)).symm.trans (congrArg g (congrFun hL t))))

/-- The same from an isomorphism in two steps, through a scheme with marked sides. -/
theorem exists_homeomorph_of_carries (S : M.SheetLift Θ) (hP : P.IsSeparated) (hT : T.IsSeparated)
    {ι α' : Type*} {Q : PolygonScheme ι α' (FreeGroup T.GluedLabel)} {p : B → α' × Bool}
    (E₀ : Iso (P.withShift S.shift) Q) (h₀ : CarriesPieces E₀ M.fstSide p 1)
    (E₁ : Iso Q T.freeShift)
    (h₁ : ∀ x i k, Q.IsSide i k (p x) → ∃ l, T.freeShift.IsSide () l (M.sndSide x) ∧
      E₁.Carries i k () l (S.sheet x) (fun s => if M.turned x then 1 - s else s)) :
    ∃ (g : P.unshift.Realisation ≃ₜ T.unshift.Realisation)
      (hg : ∀ u, g (P.rimIncl u) = T.rimIncl (b u)),
      ∀ u v γ, Θ.toEquiv u v γ = quotientHomeomorphEquiv g (hg u) (hg v) γ := by
  refine S.exists_homeomorph hP hT (E₀.trans E₁) fun x s hs => ?_
  have hmem : M.fstSide x ∈ (P.withShift S.shift).word () :=
    (M.range_fst.le (mem_range_self x)).1
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hmem
  obtain ⟨i', k', hk', e₀⟩ := h₀ x () k hk
  obtain ⟨l, hl, e₁⟩ := h₁ x i' k' hk'
  have hW : (P.withShift S.shift).IsSeparated := ⟨hP.nodup, hP.two_le, hP.separated⟩
  rw [hW.sidePt_eq hk, target, hT.freeShift.sidePt_eq hl]
  exact e₀.trans e₁ (mapsTo_id _) s hs

end SideMatch.SheetLift

end Canon.PolygonScheme
