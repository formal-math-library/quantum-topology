import Canon.TangleGeneral.Higher.Proofs.Birth.DualProducer
import Canon.TangleGeneral.Higher.Proofs.Birth.DualValueData

/-!
# The covectors of dual moves over the simplices

Margins are chosen over simplices rather than data.  The covectors of the moving values of data
along given slopes depend on the simplices alone, so chosen data give them over the simplices: they
are continuous, natural, and with them second derivatives zero are allowed at all times.

## Main definitions

* `TangleGeneral.Higher.DualBase.covectorsAt`: **the covectors of a simplex.**

## Main results

* `TangleGeneral.Higher.DualBase.covectorsAt_toSimplex`: they are those of any data.
* `TangleGeneral.Higher.DualBase.covectorsAt_map`: **they are natural.**
* `TangleGeneral.Higher.DualBase.zero_mem_dualBoundSet_covectorsAt`: **zero is allowed.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismGeneral.Generation (rowDir)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ax : Fin (k + n)}
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}

/-- **Equal data at a parameter give the covectors of the moving values there.** -/
theorem DualEnds.sourceCovectors_congr {l : ℕ} {kk : Fin (k + (n + 1)) → ℕ}
    {ρ ρ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk l}
    {o o' : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    {ho : ∀ s, o s ∈ fibre ρ.M s} {ho' : ∀ s, o' s ∈ fibre ρ'.M s}
    {m₁ m₁' : C(ExtSimplex l, Mark k n)} {a a' : ExtSimplex l → ℝ} {D D' : DualEnds k n i l}
    {s : ExtSimplex l} (hρ : ρ = ρ') (hs : o s = o' s) (hm : m₁ s = m₁' s) (ha : a s = a' s)
    (hD : D.fixed s.1 = D'.fixed s.1) :
    D.sourceCovectors R₀ a₀ ax ho m₁ a s = D'.sourceCovectors R₀ a₀ ax ho' m₁' a' s := by
  subst hρ
  funext t
  have hq : ρ.label ⟨(o s, s), ho s⟩ = ρ.label ⟨(o' s, s), ho' s⟩ :=
    congrArg ρ.label (Subtype.ext (Prod.ext hs rfl))
  have key : ∀ (Q Q' : Plane k (n + 1)) (μ μ' : Mark k n), Q = Q' → μ = μ' →
      D.liftCovectors R₀ a₀ (fun _ ↦ t) ax (a s) Q s.1 μ (m₁ s) =
        D'.liftCovectors R₀ a₀ (fun _ ↦ t) ax (a' s) Q' s.1 μ' (m₁' s) := fun Q Q' μ μ' e e' ↦ by
    rw [e, e', hm, ha]
    exact DualEnds.liftCovectors_congr D hD rfl
  exact key _ _ _ _ (congrArg (pathStart (markProj π (Mark k n))) hq)
    (congrArg (fun z ↦ z.1.1.2) hq)

/-- **The covectors of the moving values allow second derivatives zero** where the slopes read
the rows of the matrices. -/
theorem IsDualEnds.zero_mem_boundSet_sourceCovectors {l : ℕ} {kk : Fin (k + (n + 1)) → ℕ}
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk l}
    {o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    {D : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D) (hi : i ≤ n) (hn : 0 < n)
    (hax : (ax : ℕ) + 1 = k + n) {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (ho : ∀ s, o s ∈ fibre ρ.M s) (m₁ : C(ExtSimplex l, Mark k n)) {a : ExtSimplex l → ℝ}
    {s : ExtSimplex l} (hslope : ∀ a y b, D.plane s.1 y = y → (R₀ a *ᵥ y) b =
      (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ y) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ) (rowDir b))
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, D.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax (a s) *ᵥ x) = v)
    (τ : ℝ) :
    (s, (0 : ℝ)) ∈ (D.unitFactor.fieldsAt (fun _ ↦ τ) R₀ a₀).frame.boundSet ax g
      (fun u ↦ D.sourceCovectors R₀ a₀ ax ho m₁ a u τ) fun _ ↦ 0 := by
  have hF := h.unitFactor.isDualFields_fieldsAt (fun _ : Fin (l + 1) → ℝ ↦ τ) contDiff_const
  refine hF.isStraightFrame_frame.mem_boundSet_zero hi a₀ (fun x ↦ ?_) (e := fun _ ↦ 1)
    (fun _ ↦ one_pos) (fun b ↦ ?_) fun b x e _ hx ↦ ?_
  · rw [DualFields.readSlopes, ← mulVec_mulVec]
    exact (hR₀ (Fin.last i) ax (by simp; omega) (by simp; omega) _).symm
  · rw [inv_one, one_smul]
    exact h.unitFactor.rowProjection_liftCovectors contDiff_const hi hsrc b
  · rw [one_mul, DualFields.readSlopes, ← mulVec_mulVec]
    refine (hslope b _ e hx).trans ?_
    simp

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)}

namespace DualBase

variable (G : DualBase S ax R₀ a₀) (a : ∀ {L}, S.Data L → ExtSimplex L.unop.len → ℝ)

/-- **The covectors of the moving values of a simplex**, at its chosen data. -/
def covectorsAt ⦃L : SimplexCategoryᵒᵖ⦄ (x : (Z : SSet).obj L) :
    ExtSimplex L.unop.len → ℝ → Fin (n + 1) → Fin (k + n) → ℝ :=
  (G.ends (S.choose x)).sourceCovectors R₀ a₀ ax (G.point_mem (S.choose x))
    (G.endMark (S.choose x)) (a (S.choose x))

/-- They are continuous. -/
theorem continuous_covectorsAt (ha : ∀ {L} (D : S.Data L), Continuous (a D))
    ⦃L : SimplexCategoryᵒᵖ⦄ (x : (Z : SSet).obj L) :
    Continuous fun q : ExtSimplex L.unop.len × ℝ ↦ G.covectorsAt a x q.1 q.2 :=
  (G.isDualEnds _).continuous_sourceCovectors _ _
    (fun s ↦ (G.isSource (S.choose x) s).apply_vertical) (ha _)

/-- **They see the ends without their factors**, the families, points and marks at the end. -/
theorem covectorsAt_congr (G' : DualBase S ax R₀ a₀)
    (hE : ∀ {L} (D : S.Data L), (G'.ends D).unitFactor = (G.ends D).unitFactor)
    (hf : ∀ {L} (D : S.Data L), G'.family D = G.family D)
    (hp : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      G'.point D s = G.point D s ∧ G'.endMark D s = G.endMark D s)
    ⦃L : SimplexCategoryᵒᵖ⦄ (x : (Z : SSet).obj L) : G'.covectorsAt a x = G.covectorsAt a x :=
  funext fun s ↦ show (G'.ends (S.choose x)).unitFactor.sourceCovectors R₀ a₀ ax _ _ _ s =
      (G.ends (S.choose x)).unitFactor.sourceCovectors R₀ a₀ ax _ _ _ s from
    DualEnds.sourceCovectors_congr (hf _) (hp _ s).1 (hp _ s).2 rfl
      (congrArg (fun E ↦ E.fixed s.1) (hE _))

variable (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → a D = a D')

include hcongr in
/-- **They are those of any data** of the simplex and any ends with the same values. -/
theorem covectorsAt_toSimplex {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    {E : DualEnds k n i L.unop.len}
    (hE : ∀ s : ExtSimplex L.unop.len, E.fixed s.1 = (G.ends D).fixed s.1) :
    G.covectorsAt a (S.toSimplex D) =
      E.sourceCovectors R₀ a₀ ax (G.point_mem D) (G.endMark D) (a D) := by
  have e := S.toSimplex_choose (S.toSimplex D)
  obtain ⟨-, hf, hp⟩ := G.congr e
  exact funext fun s ↦ DualEnds.sourceCovectors_congr hf (hp s).1 (hp s).2.1
    (congrFun (hcongr e) s) ((hp s).2.2.trans (hE s).symm)

include hcongr in
/-- **They are natural.** -/
theorem covectorsAt_map
    (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      a (S.comap f D) s = a D (ExtSimplex.map f.unop.toOrderHom s))
    ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (Z : SSet).obj L) (s : ExtSimplex L'.unop.len) :
    G.covectorsAt a ((Z : SSet).map f x) s =
      G.covectorsAt a x (ExtSimplex.map f.unop.toOrderHom s) := by
  have e : S.toSimplex (S.comap f (S.choose x)) = (Z : SSet).map f x := by
    rw [S.toSimplex_comap, S.toSimplex_choose]
  obtain ⟨-, hf, hp⟩ := G.natural f (S.choose x)
  have ho : ∀ s, G.point (S.comap f (S.choose x)) s ∈
      fibre ((G.family (S.choose x)).spatial f.unop.toOrderHom).M s :=
    fun s ↦ hf ▸ G.point_mem (S.comap f (S.choose x)) s
  rw [← e, G.covectorsAt_toSimplex a hcongr _ fun _ ↦ rfl]
  exact (DualEnds.sourceCovectors_congr (ho' := ho) hf rfl rfl rfl rfl).trans
    (DualEnds.sourceCovectors_spatial (G.point_mem (S.choose x)) (G.endMark (S.choose x))
      f.unop.toOrderHom ho (fun s ↦ (hp s).1) (fun s ↦ (hp s).2.2) (fun s ↦ (hp s).2.1)
      (fun s ↦ hnat f _ s) s)

include hcongr in
/-- **Zero is allowed at all times** over ends with the values of those of the data, where the
sources lie along the slopes. -/
theorem zero_mem_dualBoundSet_covectorsAt
    {E : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (Z : SSet).obj L → DualEnds k n i L.unop.len}
    (hE : ∀ ⦃L⦄ (x : (Z : SSet).obj L), IsDualEnds R₀ a₀ (E x))
    (hfix : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      (E (S.toSimplex D)).fixed s.1 = (G.ends D).fixed s.1)
    (hi : i ≤ n) (hn : 0 < n) (hax : (ax : ℕ) + 1 = k + n)
    {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hslope : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) a y b,
      (G.ends D).plane s.1 y = y → (R₀ a *ᵥ y) b =
        (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ y) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ) (rowDir b))
    (hsrc : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) v,
      (pathStart (markProj π (Mark k n))
          ((G.family D).label ⟨(G.point D s, s), G.point_mem D s⟩)).1 v = 0 ↔
        ∃ x, (G.ends D).plane s.1 x = x ∧
          euclidVectorL (k + (n + 1)) (slopeLift ax (a D s) *ᵥ x) = v)
    ⦃L : SimplexCategoryᵒᵖ⦄ (x : (Z : SSet).obj L) (s : ExtSimplex L.unop.len)
    (τ : ℝ) :
    ((s, τ), (0 : ℝ)) ∈ dualBoundSet R₀ a₀ ax g E (G.covectorsAt a) x := by
  obtain ⟨D, rfl⟩ := S.exists_eq x
  have hP : (E (S.toSimplex D)).plane s.1 = (G.ends D).plane s.1 :=
    congrArg (fun E ↦ E.plane 0) (hfix D s)
  show (s, (0 : ℝ)) ∈ ((E _).unitFactor.fieldsAt (fun _ ↦ τ) R₀ a₀).frame.boundSet ax g
    (fun u ↦ G.covectorsAt a (S.toSimplex D) u τ) fun _ ↦ 0
  rw [G.covectorsAt_toSimplex a hcongr D (hfix D)]
  exact (hE _).zero_mem_boundSet_sourceCovectors hi hn hax hR₀ (G.point_mem D) (G.endMark D)
    (fun b y e hy ↦ hslope D s b y e (hP ▸ hy)) (fun v ↦ by rw [hP]; exact hsrc D s v) τ

end DualBase

end TangleGeneral.Higher

end
