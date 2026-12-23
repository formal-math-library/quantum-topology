import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.IsNormalCell
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.VertexPaths
import Canon.TangleGeneral.Continuous.Proofs.PushLabel
import Canon.TangleGeneral.Labels.Proofs.LabelMargin
import Canon.TangleGeneral.Labels.Proofs.LabelModel

/-!
# Labelled members moved by changes of the times

A change of all times pulls a member with labels back to a new box.  The path of planes of a label
is pushed along a path of linear maps that ends at the identity and starts at the map of tangent
spaces; it depends on the time and on the plane at the start of the path.  A member is normal when
it is the same, labels included, at times which are related as for normal cells of bordisms.

## Main definitions

* `TangleGeneral.Free.turnLabel`: a label pushed along a path of linear maps.
* `TangleGeneral.Free.changeMember`: a member pulled back along a change of the times.
* `TangleGeneral.Free.changeStarts`: the times and starting planes met by such a change.
* `TangleGeneral.Free.IsMemberChange`: changes along which families pull back.
* `TangleGeneral.Free.IsNormalMember`: normal members.
* `TangleGeneral.Free.IsWideMember`, `HasSamePoints`, `HasSameLabels`: steps towards these.
* `TangleGeneral.Free.vertex`: a member as a point of its level.
-/

open CategoryTheory Simplicial Opposite Set HigherBord Canon.Bordism
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace labelModel)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

/-- The vectors of the times, as a Euclidean space. -/
abbrev TimeSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin 0 ⊕ Fin d)

/-- A vector of times as one of the Euclidean space. -/
def timeVector (d : ℕ) : (Fin d → ℝ) →L[ℝ] TimeSpace d :=
  (toEuclid d).comp (ContinuousLinearMap.inr ℝ (ℕ → ℝ) (Fin d → ℝ))

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' K'' : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P]

open Classical in
/-- A label pushed along maps that depend on the plane at the start of its path; kept unless they
form a path of injective maps ending at the identity. -/
def turnLabel (L : Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n)) (z : PathSpace π) :
    PathSpace π :=
  if h : Continuous (L (z.1.2 0)) ∧ (∀ τ v, L (z.1.2 0) τ v = 0 → v = 0) ∧ L (z.1.2 0) 1 = 1 then
    pushLabel ⟨L (z.1.2 0), h.1⟩ h.2.1 h.2.2 z
  else z

/-- For such a path of maps the turned label is the pushed one. -/
theorem turnLabel_eq_pushLabel {L : Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n)}
    {z : PathSpace π} (hc : Continuous (L (z.1.2 0)))
    (hi : ∀ τ v, L (z.1.2 0) τ v = 0 → v = 0) (h₁ : L (z.1.2 0) 1 = 1) :
    turnLabel L z = pushLabel ⟨L (z.1.2 0), hc⟩ hi h₁ z :=
  dif_pos ⟨hc, hi, h₁⟩

/-- A turn by identities changes nothing. -/
theorem turnLabel_of_fixed {L : Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n)}
    {z : PathSpace π} (h : ∀ τ, L (z.1.2 0) τ = 1) : turnLabel L z = z := by
  have hc : Continuous (L (z.1.2 0)) := (funext h : L (z.1.2 0) = _) ▸ continuous_const
  exact (turnLabel_eq_pushLabel hc (fun τ v hv ↦ by simpa [h τ] using hv) (h 1)).trans
    (pushLabel_of_fixed h z)

open Classical in
/-- A member pulled back along a change `F` of the times to the box of new intervals, with the
labels turned by `L`. -/
def changeMember (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (F : (Fin (k + n) → ℝ) → Fin (k + n) → ℝ)
    (L : (Fin (k + n) → ℝ) → Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n))
    (μ : TangMember π K) : TangMember π K' :=
  ⟨⟨lo, hi, fun β ↦ {e | e ∈ timesInside lo hi ∧ (e.1, F e.2) ∈ μ.base.part β}⟩,
    fun e ↦ if e ∈ timesInside lo hi then (μ.label (e.1, F e.2)).map (turnLabel (L e.2))
      else none⟩

/-- The points of a changed member. -/
theorem mem_union_changeMember {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    {F : (Fin (k + n) → ℝ) → Fin (k + n) → ℝ}
    {L : (Fin (k + n) → ℝ) → Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n)}
    {μ : TangMember π K} {e : Ambient (k + n)} :
    e ∈ (changeMember lo hi F L μ).base.union ↔
      e ∈ timesInside lo hi ∧ (e.1, F e.2) ∈ μ.base.union := by
  simp [FamilyMember.union, changeMember]

/-- A changed member in a smaller box is the member changed to that box. -/
theorem regridLabels_changeMember {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    {lo' hi' : ∀ i, Fin (K'' i + 1) → ℝ} (F : (Fin (k + n) → ℝ) → Fin (k + n) → ℝ)
    (L : (Fin (k + n) → ℝ) → Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n))
    (μ : TangMember π K) (h : timesInside lo' hi' ⊆ timesInside lo hi) :
    Labels.regridLabels lo' hi' (changeMember lo hi F L μ) = changeMember lo' hi' F L μ := by
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ ?_))
    (funext fun e ↦ ?_)
  · exact ⟨fun he ↦ ⟨he.2, he.1.2⟩, fun he ↦ ⟨⟨h he.1, he.2⟩, he.1⟩⟩
  · by_cases he : e ∈ timesInside lo' hi'
    · rw [Labels.label_regridLabels_of_mem _ he]
      simp [changeMember, he, h he]
    · rw [Labels.label_regridLabels_of_notMem _ he]
      simp [changeMember, he]

/-- Changes that agree on the box, as far as the member sees, give the same member. -/
theorem changeMember_congr {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    {F F' : (Fin (k + n) → ℝ) → Fin (k + n) → ℝ}
    {L L' : (Fin (k + n) → ℝ) → Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n)}
    {μ : TangMember π K}
    (hpart : ∀ e ∈ timesInside lo hi, ∀ β, ((e.1, F e.2) ∈ μ.base.part β ↔
      (e.1, F' e.2) ∈ μ.base.part β))
    (hlabel : ∀ e ∈ timesInside lo hi, μ.label (e.1, F e.2) = μ.label (e.1, F' e.2))
    (hL : ∀ e ∈ timesInside lo hi, L e.2 = L' e.2) :
    changeMember lo hi F L μ = changeMember lo hi F' L' μ := by
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦
    and_congr_right fun he ↦ hpart e he β)) (funext fun e ↦ ?_)
  by_cases he : e ∈ timesInside lo hi
  · simp [changeMember, he, hlabel e he, hL e he]
  · simp [changeMember, he]

/-- The times of a change, with the parameter, and the planes at the starts of the labels met
there. -/
def changeStarts (v : P → TangMember π K) (J : ParamGrid K' P)
    (F : (Fin (k + n) → ℝ) × P → Fin (k + n) → ℝ) :
    Set (((Fin (k + n) → ℝ) × P) × Plane k n) :=
  {q | q.1 ∈ J.box ∧ ∃ z, (v q.1.2).label (0, F q.1) = some z ∧ z.1.2 0 = q.2}

/-- A change of times along which a family of labelled members pulls back: transverse to the
members, submersive over the new intervals, and with turns of vectors from the old tangent spaces
onto the new ones. -/
structure IsMemberChange (v : P → TangMember π K) (J : ParamGrid K' P)
    (F : (Fin (k + n) → ℝ) × P → Fin (k + n) → ℝ)
    (L : (Fin (k + n) → ℝ) × P → Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n)) :
    Prop where
  /-- It is smooth in the times, continuously in the parameter. -/
  smooth : IsSmoothAlongFibres F univ
  /-- It carries the new boxes into the old ones. -/
  mapsTo : ∀ x ∈ J.box, ∀ i, F x i ∈ Ioo ((v x.2).base.lo i 0)
    ((v x.2).base.hi i (Fin.last _))
  /-- It is transverse to the members. -/
  transverse : ∀ q ∈ changeStarts v J F, ∀ w : Fin (k + n) → ℝ,
    ∃ a u, q.2.1 (timeVector (k + n) a) = 0 ∧ a + fibreDeriv F q.1 u = w
  /-- Over the intervals the new tangent spaces surject onto the later times. -/
  submersive : ∀ q ∈ changeStarts v J F, ∀ i j, q.1.1 i ∈ Icc (J.lo i j q.1.2) (J.hi i j q.1.2) →
    ∀ w : Fin (k + n) → ℝ, ∃ u, q.2.1 (timeVector (k + n) (fibreDeriv F q.1 u)) = 0 ∧
      ∀ m, i ≤ m → u m = w m
  /-- The turns are injective. -/
  injective : ∀ q ∈ changeStarts v J F, ∀ τ, Function.Injective (L q.1 q.2 τ)
  /-- The turns end at the identity. -/
  turn_one : ∀ q ∈ changeStarts v J F, L q.1 q.2 1 = ContinuousLinearMap.id ℝ _
  /-- The turns start from the old tangent spaces onto the new ones. -/
  turn_zero : ∀ q ∈ changeStarts v J F, ∀ u : Fin (k + n) → ℝ,
    q.2.1 (timeVector (k + n) (fibreDeriv F q.1 u)) = 0 ↔
      ∃ w, q.2.1 w = 0 ∧ L q.1 q.2 0 w = timeVector (k + n) u
  /-- The turns are jointly continuous. -/
  continuousOn : ContinuousOn
    (fun q : (((Fin (k + n) → ℝ) × P) × Plane k n) × I ↦ L q.1.1 q.1.2 q.2)
    (changeStarts v J F ×ˢ univ)

/-- A member alone forms a family. -/
abbrev IsMember (μ : TangMember π K) : Prop :=
  IsTangFamily fun _ : Canon.TopologicalSimplex 0 ↦ μ

/-- A member with labels at level `L` is normal: it is cut by the bands and is the same at related
times. -/
structure IsNormalMember (L : ℕ) (μ : TangMember π K) : Prop where
  /-- It is a member of families. -/
  isMember : IsMember μ
  /-- Its intervals start as the bands do. -/
  lo_eq : ∀ i j, μ.base.lo i j = if j = 0 then 0 else 3 / 4
  /-- Its intervals end as the bands do. -/
  hi_eq : ∀ i j, μ.base.hi i j = if j = 0 ∧ K i ≠ 0 then 1 / 4 else 1
  /-- It has the same points at related times. -/
  mem_of_rel : ∀ (x : ℕ → ℝ) t u, NormalRel L t u → (x, t) ∈ μ.base.union →
    (x, u) ∈ μ.base.union
  /-- It has the same labels at related times. -/
  label_eq_of_rel : ∀ (x : ℕ → ℝ) t u, NormalRel L t u → μ.label (x, t) = μ.label (x, u)

/-- The outer intervals of a member are wide bands at the ends of the unit cube. -/
structure IsWideMember (q : ℝ) (μ : TangMember π K) : Prop where
  /-- The cube starts at zero. -/
  lo_zero : ∀ i, μ.base.lo i 0 = 0
  /-- The cube ends at one. -/
  hi_last : ∀ i, μ.base.hi i (Fin.last _) = 1
  /-- The first band is wide. -/
  le_hi_zero : ∀ i, q ≤ μ.base.hi i 0
  /-- The last band is wide. -/
  lo_last_le : ∀ i, μ.base.lo i (Fin.last _) ≤ 1 - q

/-- A member has the same points at related times. -/
def HasSamePoints (R : (Fin (k + n) → ℝ) → (Fin (k + n) → ℝ) → Prop) (μ : TangMember π K) : Prop :=
  ∀ (x : ℕ → ℝ) t u, R t u → (x, t) ∈ μ.base.union → (x, u) ∈ μ.base.union

/-- A member has the same labels at related times. -/
def HasSameLabels (R : (Fin (k + n) → ℝ) → (Fin (k + n) → ℝ) → Prop) (μ : TangMember π K) : Prop :=
  ∀ (x : ℕ → ℝ) t u, R t u → μ.label (x, t) = μ.label (x, u)

/-- A member as a point of its level. -/
def vertex (μ : TangMember π K) (h : IsMember μ) : ((labelModel π).level K) _⦋0⦌ :=
  ⟨fun _ ↦ μ, h⟩

/-- The two ends of a family over the interval lie in one component. -/
theorem π₀_mk_vertex_eq {v : I → TangMember π K} (hv : IsTangFamily v)
    (h₀ : IsMember (v 0)) (h₁ : IsMember (v 1)) :
    SSet.π₀.mk (vertex (v 0) h₀) = SSet.π₀.mk (vertex (v 1) h₁) := by
  refine SSet.π₀.sound (SSet.Edge.mk
    (⟨v ∘ edgeTime, hv.comp edgeTime⟩ : ((labelModel π).level K).obj (op ⦋1⦌)) ?_ ?_)
  · refine Subtype.ext (funext fun s ↦ ?_)
    exact congrArg v (edgeTime_δ_one s)
  · refine Subtype.ext (funext fun s ↦ ?_)
    exact congrArg v (edgeTime_δ_zero s)

end TangleGeneral.Free
