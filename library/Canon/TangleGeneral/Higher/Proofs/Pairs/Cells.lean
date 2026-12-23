import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth
import Canon.TangleGeneral.Higher.Proofs.Members.Frame
import Canon.TangleGeneral.Higher.Proofs.Members.Sheet
import Canon.TangleGeneral.Local.Proofs.Subdiagram
import Canon.HigherCat.Cell
import Canon.Tangle.Higher.Tang

/-!
# Maps from families of members

A family of members, natural in the simplices of parameters at the points of the extended
simplices, gives a map of any diagram over a multi-index times the parameters into framed tangles,
as soon as its sheets are placed over the intervals selected by the faces.  This is the map of a
configuration as well as that of a moving cell.

## Main definitions

* `TangleGeneral.Higher.Member.SameOn`: members with the same data over the extended simplex.
* `TangleGeneral.Higher.MemberFamily`: natural families of members.
* `TangleGeneral.Higher.MemberFamily.toTang`: their maps into framed tangles.
* `TangleGeneral.Higher.MemberFamily.ofFrames`: the family of frames with smooth starts and of
  heights.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Diagram Sub)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

namespace Member

/-- Two members have the same data at the points of the extended simplex. -/
structure SameOn (M M' : Member k n l) : Prop where
  /-- The same frames. -/
  dir : ∀ s : ExtSimplex l, M.dir s.1 = M'.dir s.1
  /-- The same coordinates along the planes. -/
  along : ∀ s : ExtSimplex l, M.along s.1 = M'.along s.1
  /-- The same heights. -/
  height : ∀ τ (s : ExtSimplex l), M.height (τ, s.1) = M'.height (τ, s.1)
  /-- The same turns. -/
  turn : M.turn = M'.turn

variable {M M' : Member k n l}

/-- A member has the same data as itself. -/
theorem SameOn.refl (M : Member k n l) : M.SameOn M :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- The differential of the height along the plane sees the height over one point only. -/
theorem SameOn.slope (h : M.SameOn M') (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    M.slope (τ, s.1) = M'.slope (τ, s.1) := by
  have hd : ∀ N : Member k n l,
      HasFDerivAt (fun τ ↦ N.height (τ, s.1)) (N.slope (τ, s.1)) τ := fun N ↦
    (N.smooth_height.differentiable (by simp) _).hasFDerivAt.comp τ
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ))
  exact (hd M).unique ((funext fun τ ↦ h.height τ s) ▸ hd M')

/-- The points of such members over the extended simplex agree. -/
theorem SameOn.point (h : M.SameOn M') (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    M.sheet.path (τ, s.1) = M'.sheet.path (τ, s.1) := by
  show horizontalIncl k n (M.dir s.1 τ) + M.height (τ, s.1) • lastUnit k n =
    horizontalIncl k n (M'.dir s.1 τ) + M'.height (τ, s.1) • lastUnit k n
  rw [h.dir, h.height]

/-- The sheared turns of such members agree. -/
theorem SameOn.frame (h : M.SameOn M') : M.sheet.frame = M'.sheet.frame :=
  funext fun q ↦ by
    show M.lineAt _ = M'.lineAt _
    simp only [lineAt, h.slope, h.along, h.turn]

/-- **Such members have the same tangles.** -/
theorem SameOn.tangle_eq (h : M.SameOn M') {kk : Fin (k + (n + 1)) → ℕ}
    {I I' : ∀ i, IntSimplex (kk i) l} (hII : I = I') (hI : M.sheet.IsPlaced I)
    (hI' : M'.sheet.IsPlaced I') : M.sheet.tangle hI = M'.sheet.tangle hI' := by
  subst hII
  exact Higher.Sheet.tangle_congr M.sheet h.point h.frame hI hI'

/-- **Members from turning frames** have the same data as soon as frames, heights and turns
agree over the extended simplex. -/
theorem sameOn_ofFrame_spatial {m : ℕ}
    {dir : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {dir' : (Fin (m + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {hdir : ContDiff ℝ ∞ dir} {hdir' : ContDiff ℝ ∞ dir'}
    {height : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {height' : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    {hh : ContDiff ℝ ∞ height} {hh' : ContDiff ℝ ∞ height'}
    {turn : C(ExtSimplex l × unitInterval, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))}
    {turn' : C(ExtSimplex m × unitInterval, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))}
    {hinj : ∀ q, Function.Injective (turn q)} {hinj' : ∀ q, Function.Injective (turn' q)}
    {h0 : ∀ s : ExtSimplex l, turn (s, 0) = (horizontalIncl k n).comp (dir s.1)}
    {h0' : ∀ s : ExtSimplex m, turn' (s, 0) = (horizontalIncl k n).comp (dir' s.1)}
    {h1 : ∀ s : ExtSimplex l, turn (s, 1) = lastFrame k n}
    {h1' : ∀ s : ExtSimplex m, turn' (s, 1) = lastFrame k n} (f : Fin (m + 1) → Fin (l + 1))
    (hd : ∀ s : ExtSimplex m, dir' s.1 = dir (ExtSimplex.map f s).1)
    (hg : ∀ τ (s : ExtSimplex m), height' (τ, s.1) = height (τ, (ExtSimplex.map f s).1))
    (ht : ∀ q, turn' q = turn (ExtSimplex.map f q.1, q.2)) :
    (ofFrame dir' hdir' height' hh' turn' hinj' h0' h1').SameOn
      ((ofFrame dir hdir height hh turn hinj h0 h1).spatial f) where
  dir := hd
  along s := by
    show leftInverse (dir' (toSimplex s.1).1) =
      leftInverse (dir (toSimplex (ExtSimplex.map f s).1).1)
    rw [toSimplex_val, toSimplex_val, hd]
  height := hg
  turn := funext ht

end Member

/-- **A family of members**, natural in the simplices of parameters at the points of the
extended simplices. -/
structure MemberFamily (k n : ℕ) (S : SSet.{0}) where
  /-- The member of a simplex of parameters. -/
  member : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → Member k n L.unop.len
  /-- The members commute with the structure maps. -/
  member_map : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L),
    (member (S.map φ z)).SameOn ((member z).spatial φ.unop.toOrderHom)

namespace MemberFamily

/-- **The family of frames with smooth starts and of heights**, natural over the points of the
extended simplices. -/
def ofFrames {S : SSet.{0}} (ι : S ⟶ (smoothFrameSet k n : SSet.{0}))
    (height : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L →
      (Fin (n + 1) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (smooth : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (height z))
    (height_map : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
      (τ : Fin (n + 1) → ℝ) (s : ExtSimplex L'.unop.len), height (S.map φ z) (τ, s.1) =
        height z (τ, (ExtSimplex.map φ.unop.toOrderHom s).1)) :
    MemberFamily k n S where
  member {L} z := Member.ofFrame (frameDir (ι.app L z).1) (contDiff_frameDir (ι.app L z))
    (height z) (smooth z) (frameTurn (ι.app L z).1) (injective_frameTurn _) (frameTurn_zero _)
    (frameTurn_one _)
  member_map {L L'} φ z := by
    have e : ∀ s, (show C(ExtSimplex L'.unop.len, CapFrames k n) from
          (ι.app L' (S.map φ z)).1) s =
        (show C(ExtSimplex L.unop.len, CapFrames k n) from (ι.app L z).1)
          (ExtSimplex.map φ.unop.toOrderHom s) := fun s ↦ by
      rw [NatTrans.naturality_apply ι φ z]
      rfl
    refine Member.sameOn_ofFrame_spatial _ (fun s ↦ ?_) (height_map φ z) fun q ↦ ?_
    · simp only [frameDir, toSimplex_val, e]
    · exact congrArg (fun f : CapFrames k n ↦ f.1 q.2) (e q.1)

variable {S : SSet.{0}} (E : MemberFamily k n S) {a : Fin (k + (n + 1)) → SimplexCategory}
  (J : ∀ l i, IntSimplex (a i).len l)

/-- The intervals selected on a face. -/
abbrev faceInterval {K : Fin (k + (n + 1)) → SimplexCategory} (g : K ⟶ a) (l : ℕ)
    (i : Fin (k + (n + 1))) : IntSimplex (K i).len l :=
  (J l i).reindex (g i).toOrderHom

/-- The members are placed over the faces of a diagram over the multi-index. -/
def IsPlacedOver {X : Diagram (k + (n + 1))} (ρ : X ⟶ HigherCat.representable.{0} a) : Prop :=
  ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (x : (X.obj K).obj L) (z : S.obj L),
      (E.member z).sheet.IsPlaced (faceInterval J ((ρ.app K).app L x).down L.unop.len)

variable {J} (hJ : ∀ {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) i, (J l i).spatial f = J m i)
  {X : Diagram (k + (n + 1))} {ρ : X ⟶ HigherCat.representable.{0} a}
  (hρ : E.IsPlacedOver J ρ)

/-- **The map of a family of members** into framed tangles. -/
def toTang : X ⋙ tensorRight S ⟶ Tang 0 k (n + 1) where
  app K :=
    { app := fun _ ↦ TypeCat.ofHom fun z ↦ (E.member z.2).sheet.tangle (hρ z.1 z.2)
      naturality := fun L L' φ ↦ by
        ext ⟨x, z⟩
        change (E.member (S.map φ z)).sheet.tangle _ =
          ((E.member z).sheet.tangle (hρ x z)).spatial φ.unop.toOrderHom
        rw [Higher.Sheet.tangle_spatial]
        have e : (ρ.app K).app L' ((X.obj K).map φ x) = (ρ.app K).app L x :=
          NatTrans.naturality_apply (ρ.app K) φ x
        have hd : (fun i ↦ (faceInterval J ((ρ.app K).app L x).down L.unop.len i).spatial
              φ.unop.toOrderHom) =
            faceInterval J ((ρ.app K).app L' ((X.obj K).map φ x)).down L'.unop.len :=
          funext fun i ↦ by
            rw [e]
            show ((J L.unop.len i).spatial φ.unop.toOrderHom).reindex _ = _
            rw [hJ]
        exact ((E.member_map φ z).tangle_eq hd.symm _
            ((hρ x z).spatial _ φ.unop.toOrderHom)).trans
          (Higher.Sheet.tangle_congr ((E.member z).spatial φ.unop.toOrderHom).sheet
            (C' := (E.member z).sheet.spatial φ.unop.toOrderHom) (fun _ _ ↦ rfl) (funext fun q ↦
            (E.member z).lineAt_spatial φ.unop.toOrderHom (q.1.1, q.1.2, q.2)) _ _) }
  naturality K K' b := by
    ext L ⟨x, z⟩
    change (E.member z).sheet.tangle _ = TangSimplex.reindex
      (fun i ↦ (b.unop i).toOrderHom) ((E.member z).sheet.tangle (hρ x z))
    rw [Higher.Sheet.tangle_reindex]
    have e : (ρ.app K').app L ((X.map b).app L x) =
        ((HigherCat.representable.{0} a).map b).app L ((ρ.app K).app L x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ρ.naturality b) L) x
    refine (Member.SameOn.refl _).tangle_eq (funext fun i ↦ ?_) _ _
    exact congrArg (fun g : ((HigherCat.representable.{0} a).obj K').obj L ↦
      faceInterval J g.down L.unop.len i) e

/-- **It restricts along maps of diagrams.** -/
theorem whiskerRight_toTang {Y : Diagram (k + (n + 1))} (φ : X ⟶ Y)
    {ρ' : Y ⟶ HigherCat.representable.{0} a} (e : ρ = φ ≫ ρ') (hρ' : E.IsPlacedOver J ρ') :
    Functor.whiskerRight φ (tensorRight S) ≫ E.toTang hJ hρ' = E.toTang hJ hρ := by
  subst e
  rfl

end MemberFamily

end TangleGeneral.Higher
