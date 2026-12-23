import Canon.TangleGeneral.Higher.Proofs.Birth.DualValues

/-!
# Moves of framings from one family

Natural ends of moves of dual framings, intervals, a family with a point over the planes and marks
for the end give a choice of moves: the labels are those of the family with the values moved by the
clock, so the planes at the point stay, and where the graphs are placed and stay in the part the
move is natural.

## Main definitions

* `TangleGeneral.Higher.DualBase S ax R₀ a₀`: the data of such moves.
* `TangleGeneral.Higher.DualBase.toDualChoice`: **the choice.**
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n i : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {ι : Type} [Fintype ι]

/-- Equal families, points, marks and data give equal changed families. -/
theorem changeValues_valueMap_congr {l : ℕ} {kk : Fin (k + (n + 1)) → ℕ}
    {ρ ρ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk l}
    (hρ : ρ = ρ') {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
    {D D' : DualEnds k n i l} (h : IsDualEnds R₀ a₀ D) (h' : IsDualEnds R₀ a₀ D')
    {o o' : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    (ho : ∀ s, o s ∈ fibre ρ.M s) (ho' : ∀ s, o' s ∈ fibre ρ'.M s)
    (hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k n) ≠ 0)
    (hv' : ∀ s, (sourcePlanes ho' s).1 (verticalVector k n) ≠ 0)
    (m m' : C(ExtSimplex l, Mark k n)) (w : Fin (l + 1) → ℝ) (hoo : ∀ s, o s = o' s)
    (hm : ∀ s, m s = m' s) (hD : ∀ s : ExtSimplex l, D.fixed s.1 = D'.fixed s.1) :
    changeValues (D.valueMap h ho hv m w) ρ = changeValues (D'.valueMap h' ho' hv' m' w) ρ' := by
  subst hρ
  obtain rfl : o = o' := ContinuousMap.ext hoo
  refine congrArg (changeValues · ρ) (ContinuousMap.ext fun q ↦ ?_)
  obtain ⟨s, v⟩ := q
  rw [DualEnds.valueMap_apply, DualEnds.valueMap_apply, hm]
  exact D.valueAt_congr R₀ a₀ _ (hD s) rfl _ _ _

/-- **The data of moves of framings from one family**: ends, intervals, the family with a point
over the planes at each parameter and the marks at the end, natural and depending on the simplices
alone. -/
structure DualBase (S : SimplexData (Z : SSet)) (ax : Fin (k + n))
    (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι) where
  /-- The ends. -/
  ends : ∀ {L}, S.Data L → DualEnds k n i L.unop.len
  /-- The hypotheses on the ends. -/
  isDualEnds : ∀ {L} (D : S.Data L), IsDualEnds R₀ a₀ (ends D)
  /-- The intervals. -/
  intervals : ∀ {L}, S.Data L → ∀ a, IntSimplex (d.unop a).len L.unop.len
  /-- The family. -/
  family : ∀ {L}, S.Data L → LabelledSimplex (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n))) (fun a ↦ (d.unop a).len) L.unop.len
  /-- Its point at each parameter. -/
  point : ∀ {L}, S.Data L →
    C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))
  /-- It is a point of the family. -/
  point_mem : ∀ {L} (D : S.Data L) s, point D s ∈ fibre (family D).M s
  /-- Its planes lie over the planes of the ends. -/
  isSource : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    IsSourcePlane ((ends D).plane s.1) ax
      (pathStart (markProj π (Mark k n)) ((family D).label ⟨(point D s, s), point_mem D s⟩))
  /-- The marks at the end. -/
  endMark : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Mark k n)
  /-- The choices depend on the simplices alone. -/
  congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    intervals D = intervals D' ∧ family D = family D' ∧ ∀ s : ExtSimplex L.unop.len,
      point D s = point D' s ∧ endMark D s = endMark D' s ∧
        (ends D).fixed s.1 = (ends D').fixed s.1
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    intervals (S.comap f D) = (fun a ↦ (intervals D a).spatial f.unop.toOrderHom) ∧
      family (S.comap f D) = (family D).spatial f.unop.toOrderHom ∧
        ∀ s : ExtSimplex L'.unop.len,
          point (S.comap f D) s = point D (ExtSimplex.map f.unop.toOrderHom s) ∧
          endMark (S.comap f D) s = endMark D (ExtSimplex.map f.unop.toOrderHom s) ∧
            (ends (S.comap f D)).fixed s.1 =
              (ends D).fixed (ExtSimplex.map f.unop.toOrderHom s).1

namespace DualBase

variable {S : SimplexData (Z : SSet)} {ax : Fin (k + n)}
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} (G : DualBase S ax R₀ a₀)
  {L L' : SimplexCategoryᵒᵖ}

/-- The family with the values moved by the clock at times of the vertices. -/
def source (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun a ↦ (d.unop a).len) L.unop.len :=
  changeValues ((G.ends D).valueMap (G.isDualEnds D) (G.point_mem D)
    (fun s ↦ (G.isSource D s).apply_vertical) (G.endMark D) w) (G.family D)

/-- Its point is that of the family. -/
theorem point_mem_source (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L.unop.len) : G.point D s ∈ fibre (G.source w D).M s :=
  G.point_mem D s

/-- Its planes are those of the family. -/
theorem isSource_source (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L.unop.len) :
    IsSourcePlane ((G.ends D).plane s.1) ax (pathStart (markProj π (Mark k n))
      ((G.source w D).label ⟨(G.point D s, s), G.point_mem_source w D s⟩)) :=
  G.isSource D s

/-- It depends on the simplices alone. -/
theorem source_congr {D D' : S.Data L} (h : S.toSimplex D = S.toSimplex D')
    (w : Fin (L.unop.len + 1) → ℝ) : G.source w D = G.source w D' := by
  obtain ⟨-, hf, hp⟩ := G.congr h
  exact changeValues_valueMap_congr hf (G.isDualEnds D) (G.isDualEnds D') (G.point_mem D)
    (G.point_mem D') _ _ (G.endMark D) (G.endMark D') w (fun s ↦ (hp s).1) (fun s ↦ (hp s).2.1)
    fun s ↦ (hp s).2.2

/-- It commutes with maps of vertices. -/
theorem source_natural (f : L ⟶ L') (D : S.Data L) (w : Fin (L.unop.len + 1) → ℝ) :
    G.source (w ∘ f.unop.toOrderHom) (S.comap f D) =
      (G.source w D).spatial f.unop.toOrderHom := by
  obtain ⟨-, hf, hp⟩ := G.natural f D
  have ho : ∀ s, G.point (S.comap f D) s ∈
      fibre ((G.family D).spatial f.unop.toOrderHom).M s :=
    fun s ↦ hf ▸ G.point_mem (S.comap f D) s
  have hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k n) ≠ 0 := fun s ↦ by
    have e : ∀ {ρ ρ' : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π (Mark k n))) (fun a ↦ (d.unop a).len) L'.unop.len} (_ : ρ = ρ')
        {o} (h₁ : o ∈ fibre ρ.M s) (h₂ : o ∈ fibre ρ'.M s),
        pathStart (markProj π (Mark k n)) (ρ.label ⟨(o, s), h₁⟩) =
          pathStart (markProj π (Mark k n)) (ρ'.label ⟨(o, s), h₂⟩) := by
      rintro _ _ rfl _ _ _
      rfl
    exact fun h₀ ↦ (G.isSource (S.comap f D) s).apply_vertical
      ((congrArg (fun Q : Plane k (n + 1) ↦ Q.1 (verticalVector k n))
        (e hf (G.point_mem (S.comap f D) s) (ho s))).trans h₀)
  refine (changeValues_valueMap_congr hf (G.isDualEnds (S.comap f D)) (G.isDualEnds (S.comap f D))
    (G.point_mem (S.comap f D)) ho _ hv (G.endMark (S.comap f D)) (G.endMark (S.comap f D)) _
    (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl).trans ?_
  exact changeValues_valueMap_spatial f.unop.toOrderHom (G.isDualEnds D) (G.point_mem D)
    (fun s ↦ (G.isSource D s).apply_vertical) (G.endMark D) w (G.isDualEnds (S.comap f D)) ho hv
    (G.endMark (S.comap f D)) (fun s ↦ (hp s).1) (fun s ↦ (hp s).2.2) fun s ↦ (hp s).2.1

/-- **The choice of moves**, when the graphs are placed and stay in the part. -/
def toDualChoice
    (placed : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      IsPlanePlaced ((G.ends D).timedFrame R₀ a₀ w).centre ((G.ends D).timedFrame R₀ a₀ w).plane
        (((G.ends D).timedFrame R₀ a₀ w).timedHeight ax fun _ ↦ 0) (G.intervals D))
    (mem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      dualGraph (G.isDualEnds D) (markTwistAction k n) (placed w D) (G.source w D) (G.point D)
        (G.point_mem_source w D) (G.isSource_source w D) ∈ Z.obj L) :
    DualChoice S ax R₀ a₀ where
  ends := G.ends
  intervals := G.intervals
  source := G.source
  point := G.point
  point_mem := G.point_mem_source
  isDualEnds := G.isDualEnds
  action := markTwistAction k n
  isSource := G.isSource_source
  placed := placed
  mem := mem
  congr h := ⟨(G.congr h).1, G.source_congr h,
    fun s ↦ ⟨((G.congr h).2.2 s).1, ((G.congr h).2.2 s).2.2⟩⟩
  natural f D := ⟨(G.natural f D).1, fun w ↦ G.source_natural f D w,
    fun s ↦ ⟨((G.natural f D).2.2 s).1, ((G.natural f D).2.2 s).2.2⟩⟩

end DualBase

end TangleGeneral.Higher

end
