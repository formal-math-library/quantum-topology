import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Skein.Stated.LocalModel
import Canon.Other.Proofs.Skein.Stated.TangleMonoid

/-!
# The relations of stated skein algebras

The crossing relation and the trivial loop are supported in a column over a disc of the interior
of the surface, the two boundary relations in a column over a half disc at a boundary edge. The
tangles in a relation agree outside the column, and the framing inside is vertical.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The column over the plane chart read by `π`, at middle height `c` with half height `r`. -/
def column (π : EuclideanSpace ℝ (Fin 3) → F) (c r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : F × ℝ :=
  (π p, c + r * p 2)

/-- The framed points of a model in a column, with vertical framing. -/
def columnPiece (π : EuclideanSpace ℝ (Fin 3) → F) (c r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 3))) : Set (FramedPoint F) :=
  (fun p => (⟨column π c r p, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ : FramedPoint F)) '' S

/-- The signed ends of a model, moved into a column. -/
def columnEnds (π : EuclideanSpace ℝ (Fin 3) → F) (c r : ℝ)
    (e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)) : Set ((F × ℝ) × ℤˣ) :=
  (fun q => (column π c r q.1, q.2)) '' e

/-- The column over `box` lies within the heights `(0,1)` and misses the framed points `K`. -/
def IsColumn (π : EuclideanSpace ℝ (Fin 3) → F) (box : Set (EuclideanSpace ℝ (Fin 3))) (c r : ℝ)
    (K : Set (FramedPoint F)) : Prop :=
  0 < r ∧ 0 ≤ c - r ∧ c + r ≤ 1 ∧
    Disjoint (Bundle.TotalSpace.proj '' K) (column π c r '' box)

/-- No framed point of `K` over the boundary edge of `x` has height between `c - r` and `c + r`,
so that the ends in the column are consecutive in height on that edge. -/
def IsHeightGap (x : F) (c r : ℝ) (K : Set (FramedPoint F)) : Prop :=
  ∀ k ∈ K, SameBoundaryEdge x k.proj.1 → k.height ∉ Ioo (c - r) (c + r)

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The stated tangle `α` consists of the fixed framed points `K` with signed ends `E` and of a
model `S` with signed ends `e` in the column over `box`. -/
def AgreesInColumn (π : EuclideanSpace ℝ (Fin 3) → F) (box : Set (EuclideanSpace ℝ (Fin 3)))
    (c r : ℝ) (K : Set (FramedPoint F)) (E : Set ((F × ℝ) × ℤˣ))
    (S : Set (EuclideanSpace ℝ (Fin 3))) (e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ))
    (α : StatedTangle F) : Prop :=
  α.support = K ∪ columnPiece π c r (S ∩ box) ∧ α.statedEnds = E ∪ columnEnds π c r e

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma heightMap_image_columnPiece (π : EuclideanSpace ℝ (Fin 3) → F) (a b c r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    heightMap a b '' columnPiece π c r S = columnPiece π (a * c + b) (a * r) S := by
  rw [columnPiece, image_image]
  refine image_congr fun p _ => framedPoint_ext (Prod.ext rfl ?_) (Prod.ext rfl rfl)
  show a * (c + r * p 2) + b = a * c + b + a * r * p 2
  ring

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
lemma heightEnd_image_columnEnds (π : EuclideanSpace ℝ (Fin 3) → F) (a b c r : ℝ)
    (e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)) :
    StatedTangle.heightEnd a b '' columnEnds π c r e = columnEnds π (a * c + b) (a * r) e := by
  rw [columnEnds, image_image]
  refine image_congr fun q _ => Prod.ext (Prod.ext rfl ?_) rfl
  show a * (c + r * q.1 2) + b = a * c + b + a * r * q.1 2
  ring

lemma Tangle.height_mem_of_mem_support (T : Tangle F) {k : FramedPoint F} (hk : k ∈ T.support) :
    k.height ∈ Ioo (0 : ℝ) 1 := by
  simp only [Tangle.support, mem_union, mem_iUnion, mem_range, mem_image] at hk
  rcases hk with ⟨i, t, rfl⟩ | ⟨i, t, ht, rfl⟩
  exacts [T.isTangleBand.loop_height i t, T.isTangleBand.arc_height i t ht]

/-- The parts of the upper and of the lower factor of a product. -/
def stackPoints (K L : Set (FramedPoint F)) : Set (FramedPoint F) :=
  heightMap (1/2) (1/2) '' K ∪ heightMap (1/2) 0 '' L

/-- The signed ends of the upper and of the lower factor of a product. -/
def stackEnds (E E' : Set ((F × ℝ) × ℤˣ)) : Set ((F × ℝ) × ℤˣ) :=
  StatedTangle.heightEnd (1/2) (1/2) '' E ∪ StatedTangle.heightEnd (1/2) 0 '' E'

section Stack

variable {π : EuclideanSpace ℝ (Fin 3) → F} {box : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ}
  {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)} {S : Set (EuclideanSpace ℝ (Fin 3))}
  {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {α : StatedTangle F}

lemma AgreesInColumn.stack_left (h : AgreesInColumn π box c r K E S e α) (γ : StatedTangle F) :
    AgreesInColumn π box (1/2 * c + 0) (1/2 * r) (stackPoints γ.support K)
      (stackEnds γ.statedEnds E) S e (γ.stack α) := by
  constructor
  · rw [StatedTangle.support_stack, h.1, image_union, heightMap_image_columnPiece, ← union_assoc]
    rfl
  · rw [StatedTangle.statedEnds_stack, h.2, image_union, heightEnd_image_columnEnds, ← union_assoc]
    rfl

lemma AgreesInColumn.stack_right (h : AgreesInColumn π box c r K E S e α) (γ : StatedTangle F) :
    AgreesInColumn π box (1/2 * c + 1/2) (1/2 * r) (stackPoints K γ.support)
      (stackEnds E γ.statedEnds) S e (α.stack γ) := by
  constructor
  · rw [StatedTangle.support_stack, h.1, image_union, heightMap_image_columnPiece,
      union_right_comm]
    rfl
  · rw [StatedTangle.statedEnds_stack, h.2, image_union, heightEnd_image_columnEnds,
      union_right_comm]
    rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma isColumn_heightMap (hbox : ∀ p ∈ box, |p 2| < 1) (h : IsColumn π box c r K) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b ≤ 1) {L : Set (FramedPoint F)}
    (hL : ∀ k ∈ L, k.height < b ∨ a + b < k.height) :
    IsColumn π box (a * c + b) (a * r) (heightMap a b '' K ∪ L) := by
  obtain ⟨hr, h0, h1, hd⟩ := h
  refine ⟨mul_pos ha hr, by nlinarith, by nlinarith, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨k, hk, rfl⟩ ⟨p, hp, e⟩
  have e1 : π p = k.proj.1 := congrArg Prod.fst e
  have e2 : a * c + b + a * r * p 2 = FramedPoint.height k := congrArg Prod.snd e
  obtain ⟨hp1, hp2⟩ := abs_lt.1 (hbox p hp)
  rcases hk with ⟨k', hk', rfl⟩ | hk
  · refine Set.disjoint_left.1 hd ⟨k', hk', rfl⟩ ⟨p, hp, Prod.ext e1 ?_⟩
    have e3 : a * c + b + a * r * p 2 = a * k'.proj.2 + b := e2
    show c + r * p 2 = k'.proj.2
    nlinarith [mul_left_cancel₀ ha.ne' (show a * (c + r * p 2) = a * k'.proj.2 by linarith)]
  · have u1 : a * r * p 2 < a * r := mul_lt_of_lt_one_right (mul_pos ha hr) hp2
    have u2 : -(a * r) < a * r * p 2 := by
      nlinarith [mul_pos (mul_pos ha hr) (show 0 < 1 + p 2 by linarith)]
    rcases hL k hk with hlt | hlt <;>
      nlinarith [mul_nonneg ha.le h0, mul_nonneg ha.le (sub_nonneg.2 h1)]

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma isHeightGap_heightMap {x : F} (h : IsHeightGap x c r K) (h0 : 0 ≤ c - r) (h1 : c + r ≤ 1)
    {a b : ℝ} (ha : 0 < a) {L : Set (FramedPoint F)}
    (hL : ∀ k ∈ L, k.height < b ∨ a + b < k.height) :
    IsHeightGap x (a * c + b) (a * r) (heightMap a b '' K ∪ L) := by
  rintro k (⟨k', hk', rfl⟩ | hk) hx ⟨hlo, hhi⟩
  · refine h k' hk' hx ⟨?_, ?_⟩ <;>
      simp only [FramedPoint.height, heightMap] at hlo hhi ⊢ <;> nlinarith
  · rcases hL k hk with hlt | hlt <;>
      nlinarith [mul_nonneg ha.le h0, mul_nonneg ha.le (sub_nonneg.2 h1)]

lemma upper_height_gt {γ : StatedTangle F} :
    ∀ k ∈ heightMap (1/2) (1/2) '' γ.support, k.height < 0 ∨ 1/2 + 0 < k.height := by
  rintro _ ⟨k, hk, rfl⟩
  have : 0 < k.proj.2 := (γ.height_mem_of_mem_support hk).1
  exact .inr (show _ < 1/2 * k.proj.2 + 1/2 by linarith)

lemma lower_height_lt {γ : StatedTangle F} :
    ∀ k ∈ heightMap (1/2) 0 '' γ.support, k.height < 1/2 ∨ 1/2 + 1/2 < k.height := by
  rintro _ ⟨k, hk, rfl⟩
  have : k.proj.2 < 1 := (γ.height_mem_of_mem_support hk).2
  exact .inl (show 1/2 * k.proj.2 + 0 < _ by linarith)

lemma IsColumn.stack_left (h : IsColumn π box c r K) (hbox : ∀ p ∈ box, |p 2| < 1)
    (γ : StatedTangle F) :
    IsColumn π box (1/2 * c + 0) (1/2 * r) (stackPoints γ.support K) := by
  rw [stackPoints, union_comm]
  exact isColumn_heightMap hbox h one_half_pos le_rfl (by norm_num) upper_height_gt

lemma IsColumn.stack_right (h : IsColumn π box c r K) (hbox : ∀ p ∈ box, |p 2| < 1)
    (γ : StatedTangle F) :
    IsColumn π box (1/2 * c + 1/2) (1/2 * r) (stackPoints K γ.support) :=
  isColumn_heightMap hbox h one_half_pos one_half_pos.le (by norm_num) lower_height_lt

lemma IsHeightGap.stack_left {x : F} (h : IsHeightGap x c r K) (hc : IsColumn π box c r K)
    (γ : StatedTangle F) :
    IsHeightGap x (1/2 * c + 0) (1/2 * r) (stackPoints γ.support K) := by
  rw [stackPoints, union_comm]
  exact isHeightGap_heightMap h hc.2.1 hc.2.2.1 one_half_pos upper_height_gt

lemma IsHeightGap.stack_right {x : F} (h : IsHeightGap x c r K) (hc : IsColumn π box c r K)
    (γ : StatedTangle F) :
    IsHeightGap x (1/2 * c + 1/2) (1/2 * r) (stackPoints K γ.support) :=
  isHeightGap_heightMap h hc.2.1 hc.2.2.1 one_half_pos lower_height_lt

end Stack

variable (o : ManifoldOrientation (𝓡∂ 2) F)

/-- A smooth open embedding of the plane in an oriented surface which makes the standard frame
positive at every point. -/
def IsPositivePlaneChart (ψ : EuclideanSpace ℝ (Fin 2) → F) : Prop :=
  Topology.IsOpenEmbedding ψ ∧ ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ ∧
    ∀ p, IsPositiveFrame (o.orient (ψ p)) fun i =>
      differential (𝓡 2) (𝓡∂ 2) ψ p
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ))

/-- A smooth open embedding of the closed half plane in an oriented surface which makes the
standard frame positive at every point. It carries the edge of the half plane into the boundary,
and the induced orientation of the boundary is then that of decreasing second coordinate. -/
def IsPositiveHalfPlaneChart (ψ : EuclideanHalfSpace 2 → F) : Prop :=
  Topology.IsOpenEmbedding ψ ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ ∧
    ∀ p, IsPositiveFrame (o.orient (ψ p)) fun i =>
      differential (𝓡∂ 2) (𝓡∂ 2) ψ p
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ))

/-- A Kauffman triple of stated tangles: they differ only above a small disc, where the first has
a crossing and the others its two smoothings, all with vertical framing.

-/
def IsStatedKauffmanTriple (α αA αB : StatedTangle F) : Prop :=
  ∃ (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (K : Set (FramedPoint F))
    (E : Set ((F × ℝ) × ℤˣ)),
    IsPositivePlaneChart o ψ ∧ IsColumn (ψ ∘ planePoint) modelBox c r K ∧
    AgreesInColumn (ψ ∘ planePoint) modelBox c r K E crossingModel ∅ α ∧
    AgreesInColumn (ψ ∘ planePoint) modelBox c r K E smoothingModelA ∅ αA ∧
    AgreesInColumn (ψ ∘ planePoint) modelBox c r K E smoothingModelB ∅ αB

/-- The stated tangle `α` is `β` with a trivial loop added: a vertically framed circle bounding a
disc that misses `β`.
-/
def IsStatedTrivialLoop (β α : StatedTangle F) : Prop :=
  ∃ (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ),
    IsPositivePlaneChart o ψ ∧ IsColumn (ψ ∘ planePoint) modelBox c r β.support ∧
    AgreesInColumn (ψ ∘ planePoint) modelBox c r β.support β.statedEnds unknotModel ∅ α

/-- The stated tangle `α` is `β` with a small arc added at a boundary edge, whose two ends are
consecutive in height, the higher with sign `ε` and later on the edge, the lower with sign `ε'`.

-/
def IsCapExtension (ε ε' : ℤˣ) (β α : StatedTangle F) : Prop :=
  ∃ (ψ : EuclideanHalfSpace 2 → F) (c r : ℝ),
    IsPositiveHalfPlaneChart o ψ ∧ IsColumn (ψ ∘ halfPlanePoint) halfBox c r β.support ∧
    IsHeightGap (ψ (halfPlanePoint 0)) c r β.support ∧
    AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r β.support β.statedEnds capModel
      {(capHighEnd, ε), (capLowEnd, ε')} α

/-- A boundary triple: the tangles differ only above a small half disc at a boundary edge; `α`
and `α'` have two strands ending there at consecutive heights, the higher end later on the edge,
signed `(-,+)` in `α` and `(+,-)` in `α'`, higher end first; in `β` the two strands turn back.

-/
def IsBoundaryTriple (α α' β : StatedTangle F) : Prop :=
  ∃ (ψ : EuclideanHalfSpace 2 → F) (c r : ℝ) (K : Set (FramedPoint F))
    (E : Set ((F × ℝ) × ℤˣ)),
    IsPositiveHalfPlaneChart o ψ ∧ IsColumn (ψ ∘ halfPlanePoint) halfBox c r K ∧
    IsHeightGap (ψ (halfPlanePoint 0)) c r K ∧
    AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E strandsModel
      {(strandHighEnd, -1), (strandLowEnd, 1)} α ∧
    AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E strandsModel
      {(strandHighEnd, 1), (strandLowEnd, -1)} α' ∧
    AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E turnbackModel ∅ β

lemma abs_lt_of_mem_modelBox : ∀ p ∈ modelBox, |p 2| < 1 := fun _ hp => hp 2

lemma abs_lt_of_mem_halfBox : ∀ p ∈ halfBox, |p 2| < 1 := fun _ hp => hp.2 2

section StackRelations

variable {o} {α α' αA αB β : StatedTangle F} (γ : StatedTangle F)

lemma IsStatedKauffmanTriple.stack_left (h : IsStatedKauffmanTriple o α αA αB) :
    IsStatedKauffmanTriple o (γ.stack α) (γ.stack αA) (γ.stack αB) :=
  let ⟨ψ, _, _, _, _, hψ, hc, h₁, h₂, h₃⟩ := h
  ⟨ψ, _, _, _, _, hψ, hc.stack_left abs_lt_of_mem_modelBox γ, h₁.stack_left γ, h₂.stack_left γ,
    h₃.stack_left γ⟩

lemma IsStatedKauffmanTriple.stack_right (h : IsStatedKauffmanTriple o α αA αB) :
    IsStatedKauffmanTriple o (α.stack γ) (αA.stack γ) (αB.stack γ) :=
  let ⟨ψ, _, _, _, _, hψ, hc, h₁, h₂, h₃⟩ := h
  ⟨ψ, _, _, _, _, hψ, hc.stack_right abs_lt_of_mem_modelBox γ, h₁.stack_right γ,
    h₂.stack_right γ, h₃.stack_right γ⟩

lemma IsStatedTrivialLoop.stack_left (h : IsStatedTrivialLoop o β α) :
    IsStatedTrivialLoop o (γ.stack β) (γ.stack α) := by
  obtain ⟨ψ, c, r, hψ, hc, hα⟩ := h
  refine ⟨ψ, 1/2 * c + 0, 1/2 * r, hψ, ?_, ?_⟩
  · rw [StatedTangle.support_stack]
    exact hc.stack_left abs_lt_of_mem_modelBox γ
  · rw [StatedTangle.support_stack, StatedTangle.statedEnds_stack]
    exact hα.stack_left γ

lemma IsStatedTrivialLoop.stack_right (h : IsStatedTrivialLoop o β α) :
    IsStatedTrivialLoop o (β.stack γ) (α.stack γ) := by
  obtain ⟨ψ, c, r, hψ, hc, hα⟩ := h
  refine ⟨ψ, 1/2 * c + 1/2, 1/2 * r, hψ, ?_, ?_⟩
  · rw [StatedTangle.support_stack]
    exact hc.stack_right abs_lt_of_mem_modelBox γ
  · rw [StatedTangle.support_stack, StatedTangle.statedEnds_stack]
    exact hα.stack_right γ

lemma IsCapExtension.stack_left {ε ε' : ℤˣ} (h : IsCapExtension o ε ε' β α) :
    IsCapExtension o ε ε' (γ.stack β) (γ.stack α) := by
  obtain ⟨ψ, c, r, hψ, hc, hg, hα⟩ := h
  refine ⟨ψ, 1/2 * c + 0, 1/2 * r, hψ, ?_, ?_, ?_⟩
  · rw [StatedTangle.support_stack]
    exact hc.stack_left abs_lt_of_mem_halfBox γ
  · rw [StatedTangle.support_stack]
    exact hg.stack_left hc γ
  · rw [StatedTangle.support_stack, StatedTangle.statedEnds_stack]
    exact hα.stack_left γ

lemma IsCapExtension.stack_right {ε ε' : ℤˣ} (h : IsCapExtension o ε ε' β α) :
    IsCapExtension o ε ε' (β.stack γ) (α.stack γ) := by
  obtain ⟨ψ, c, r, hψ, hc, hg, hα⟩ := h
  refine ⟨ψ, 1/2 * c + 1/2, 1/2 * r, hψ, ?_, ?_, ?_⟩
  · rw [StatedTangle.support_stack]
    exact hc.stack_right abs_lt_of_mem_halfBox γ
  · rw [StatedTangle.support_stack]
    exact hg.stack_right hc γ
  · rw [StatedTangle.support_stack, StatedTangle.statedEnds_stack]
    exact hα.stack_right γ

lemma IsBoundaryTriple.stack_left (h : IsBoundaryTriple o α α' β) :
    IsBoundaryTriple o (γ.stack α) (γ.stack α') (γ.stack β) :=
  let ⟨ψ, _, _, _, _, hψ, hc, hg, h₁, h₂, h₃⟩ := h
  ⟨ψ, _, _, _, _, hψ, hc.stack_left abs_lt_of_mem_halfBox γ, hg.stack_left hc γ,
    h₁.stack_left γ, h₂.stack_left γ, h₃.stack_left γ⟩

lemma IsBoundaryTriple.stack_right (h : IsBoundaryTriple o α α' β) :
    IsBoundaryTriple o (α.stack γ) (α'.stack γ) (β.stack γ) :=
  let ⟨ψ, _, _, _, _, hψ, hc, hg, h₁, h₂, h₃⟩ := h
  ⟨ψ, _, _, _, _, hψ, hc.stack_right abs_lt_of_mem_halfBox γ, hg.stack_right hc γ,
    h₁.stack_right γ, h₂.stack_right γ, h₃.stack_right γ⟩

end StackRelations

end Canon.Skein
